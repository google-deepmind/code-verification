/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import VerifiedLibraries.Musl.Proofs.Pure.Math
public import VerifiedLibraries.Musl.Proofs.Math.RodataAtoms
public import VerifiedLibraries.Musl.Proofs.Math.Specialcase
public import Arm64.Trusted.ISA.Float
import ProofLib.Core.V5.Helpers

/-!
# Pure FP, Bit-Level, and `.rodata` Table Helpers for `pow` (`VerifiedLibraries.Musl.Proofs.Math.PowTables`)

Provides verified `.rodata` table bounds for `__pow_log_data` and `__exp_data`, exact-value
`binary64` lemmas (`fpFma64_finite_props`, `evalIntToFp64_32_exact`, special-case ops),
bit-level `checkint` / `zeroinfnan` equivalences, and pure summaries for musl `pow`'s
`log_inline` and `exp_inline` phases.
-/

set_option autoImplicit false

namespace VerifiedLibraries.Musl.Math

open VerifiedLibraries.Musl.Pure

/-! ## 1. `.rodata` Table Readers & Verified Bounds -/

public section

/-- Assemble 8 little-endian bytes into a 64-bit word. -/
@[expose] def packU64LE (b0 b1 b2 b3 b4 b5 b6 b7 : BitVec 8) : BitVec 64 :=
  BitVec.ofNat 64
    (b0.toNat + b1.toNat * 2 ^ 8 + b2.toNat * 2 ^ 16 + b3.toNat * 2 ^ 24 +
     b4.toNat * 2 ^ 32 + b5.toNat * 2 ^ 40 + b6.toNat * 2 ^ 48 + b7.toNat * 2 ^ 56)

/-- Read a little-endian 64-bit word from a byte list at byte offset `off`. -/
@[expose] def readU64LE (bs : List (BitVec 8)) (off : Nat) : BitVec 64 :=
  packU64LE
    (bs.getD (off + 0) 0#8) (bs.getD (off + 1) 0#8)
    (bs.getD (off + 2) 0#8) (bs.getD (off + 3) 0#8)
    (bs.getD (off + 4) 0#8) (bs.getD (off + 5) 0#8)
    (bs.getD (off + 6) 0#8) (bs.getD (off + 7) 0#8)

/-- `__pow_log_data` header constants (`0x00 .. 0x40`). -/
@[expose] def powLogLn2Hi : BitVec 64 := readU64LE powLogDataCanonAtom.bytes 0x00
@[expose] def powLogLn2Lo : BitVec 64 := readU64LE powLogDataCanonAtom.bytes 0x08
@[expose] def powLogPoly0 : BitVec 64 := readU64LE powLogDataCanonAtom.bytes 0x10
@[expose] def powLogPoly1 : BitVec 64 := readU64LE powLogDataCanonAtom.bytes 0x18
@[expose] def powLogPoly2 : BitVec 64 := readU64LE powLogDataCanonAtom.bytes 0x20
@[expose] def powLogPoly3 : BitVec 64 := readU64LE powLogDataCanonAtom.bytes 0x28
@[expose] def powLogPoly4 : BitVec 64 := readU64LE powLogDataCanonAtom.bytes 0x30
@[expose] def powLogPoly5 : BitVec 64 := readU64LE powLogDataCanonAtom.bytes 0x38
@[expose] def powLogPoly6 : BitVec 64 := readU64LE powLogDataCanonAtom.bytes 0x40

/-- `__pow_log_data` table entry `i ∈ 0..127` (`invc`, `logc`, `logctail`). -/
@[expose] def powLogInvc (i : Nat) : BitVec 64 := readU64LE powLogDataCanonAtom.bytes (0x48 + 32 * i)
@[expose] def powLogC (i : Nat) : BitVec 64 := readU64LE powLogDataCanonAtom.bytes (0x58 + 32 * i)
@[expose] def powLogTail (i : Nat) : BitVec 64 := readU64LE powLogDataCanonAtom.bytes (0x60 + 32 * i)

/-- `__exp_data` header constants (`0x00 .. 0x38`). -/
@[expose] def expInvLn2N : BitVec 64 := readU64LE expDataCanonAtom.bytes 0x00
@[expose] def expShift : BitVec 64 := readU64LE expDataCanonAtom.bytes 0x08
@[expose] def expNegLn2HiN : BitVec 64 := readU64LE expDataCanonAtom.bytes 0x10
@[expose] def expNegLn2LoN : BitVec 64 := readU64LE expDataCanonAtom.bytes 0x18
@[expose] def expPoly0 : BitVec 64 := readU64LE expDataCanonAtom.bytes 0x20
@[expose] def expPoly1 : BitVec 64 := readU64LE expDataCanonAtom.bytes 0x28
@[expose] def expPoly2 : BitVec 64 := readU64LE expDataCanonAtom.bytes 0x30
@[expose] def expPoly3 : BitVec 64 := readU64LE expDataCanonAtom.bytes 0x38

/-- `__exp_data` table entry `idx ∈ 0..127` (`tail`, `sbits`). -/
@[expose] def expTabTail (idx : Nat) : BitVec 64 := readU64LE expDataCanonAtom.bytes (0x70 + 16 * idx)
@[expose] def expTabSbits (idx : Nat) : BitVec 64 := readU64LE expDataCanonAtom.bytes (0x78 + 16 * idx)

/-- Bin lower endpoint `z_lo(i)` for `log_inline`. -/
@[expose] def powLogZLo (i : Nat) : BitVec 64 :=
  0x3fe6955500000000#64 + (BitVec.ofNat 64 i <<< 45)

/-- Bin upper endpoint `z_hi(i)` for `log_inline`. -/
@[expose] def powLogZHi (i : Nat) : BitVec 64 :=
  0x3fe6955500000000#64 + (BitVec.ofNat 64 (i + 1) <<< 45)

end

/-- Exact `f64Val x / 2^900` for normal doubles with `901 ≤ exp < 2047` (and `0` for `±0`),
    keeping all exponents `< 200` for fast kernel `decide`. -/
private def f64Val900 (x : BitVec 64) : Int :=
  let exp := (x.toNat >>> 52) % 2048
  let frac := x.toNat % 2 ^ 52
  if exp == 0 && frac == 0 then 0
  else if 901 ≤ exp && exp < 2047 then
    let mag : Nat := (2 ^ 52 + frac) * 2 ^ (exp - 901)
    if x.msb then -Int.ofNat mag else Int.ofNat mag
  else 0

private def f64Val900Ok (x : BitVec 64) : Bool :=
  let exp := (x.toNat >>> 52) % 2048
  let frac := x.toNat % 2 ^ 52
  (exp == 0 && frac == 0) || (901 ≤ exp && exp < 2047)

private theorem f64IsFinite_of_val900Ok {x : BitVec 64} (h : f64Val900Ok x = true) :
    f64IsFinite x := by
  unfold f64Val900Ok at h
  unfold f64IsFinite f64Abs f64PosInf
  simp only [Bool.or_eq_true, Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at h
  simp only [BitVec.lt_def, BitVec.toNat_and]
  have hm : (0x7fff_ffff_ffff_ffff#64).toNat = 2 ^ 63 - 1 := by decide
  have hi : (0x7ff0_0000_0000_0000#64).toNat = 2047 * 2 ^ 52 := by decide
  rw [hm, hi, Nat.and_two_pow_sub_one_eq_mod]
  have hlt := x.isLt
  simp only [Nat.shiftRight_eq_div_pow] at h
  rcases h with ⟨he, hf⟩ | ⟨_, he⟩ <;> omega

private theorem f64Val_eq_val900_mul {x : BitVec 64} (h : f64Val900Ok x = true) :
    f64Val x = f64Val900 x * Int.ofNat (2 ^ 900) := by
  have hFin := f64IsFinite_of_val900Ok h
  have hParts := f64Val_eq_parts hFin
  dsimp only at hParts
  unfold f64Val900Ok at h
  unfold f64Val900
  dsimp only
  simp only [Bool.or_eq_true, Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at h
  rw [f64Sign_eq_msb] at hParts
  have hExpEq : x.toNat / 2 ^ 52 % 2 ^ 11 = (x.toNat >>> 52) % 2048 := by
    simp [Nat.shiftRight_eq_div_pow]
  rw [hExpEq] at hParts
  rcases h with ⟨he0, hf0⟩ | ⟨h901, hLt⟩
  · simp only [he0, hf0, beq_self_eq_true, Bool.and_self, ↓reduceIte, Int.zero_mul, hParts]
    cases x.msb <;> rfl
  · have hNe0 : (x.toNat >>> 52) % 2048 ≠ 0 := by omega
    have hC1 : ((x.toNat >>> 52) % 2048 == 0 && x.toNat % 2 ^ 52 == 0) = false := by
      simp [hNe0]
    have hC2 : (decide (901 ≤ (x.toNat >>> 52) % 2048) &&
        decide ((x.toNat >>> 52) % 2048 < 2047)) = true := by
      simp [h901, hLt]
    simp only [hC1, Bool.false_eq_true, ↓reduceIte, hC2, hParts, hNe0]
    have hSub : (x.toNat >>> 52) % 2048 - 1 = ((x.toNat >>> 52) % 2048 - 901) + 900 := by omega
    have hPow : 2 ^ ((x.toNat >>> 52) % 2048 - 1) =
        2 ^ ((x.toNat >>> 52) % 2048 - 901) * 2 ^ 900 := by
      rw [hSub, Nat.pow_add]
    rw [hPow, ← Nat.mul_assoc]
    cases x.msb
    · simp only [Bool.false_eq_true, ↓reduceIte]; rfl
    · simp only [↓reduceIte, Int.neg_mul]; rfl

private theorem readU64LE_drop (bs : List (BitVec 8)) (d off : Nat) :
    readU64LE (bs.drop d) off = readU64LE bs (d + off) := by
  unfold readU64LE
  have hget : ∀ k, (bs.drop d).getD (off + k) 0#8 = bs.getD (d + off + k) 0#8 := fun k => by
    simp only [List.getD_eq_getElem?_getD, List.getElem?_drop, Nat.add_assoc]
  simp only [hget]

private theorem readU64LE_cons8 (b0 b1 b2 b3 b4 b5 b6 b7 : BitVec 8) (rest : List (BitVec 8)) :
    readU64LE (b0 :: b1 :: b2 :: b3 :: b4 :: b5 :: b6 :: b7 :: rest) 0 =
      packU64LE b0 b1 b2 b3 b4 b5 b6 b7 := rfl

private def powLogEntryCheck (i : Nat) (invc logc tail : BitVec 64) : Bool :=
  let zlo := powLogZLo i
  let zhi := powLogZHi i
  let u174 : Int := Int.ofNat (2 ^ 174)
  let rlo := f64Val900 zlo * f64Val900 invc - u174 * u174
  let rhi := f64Val900 zhi * f64Val900 invc - u174 * u174
  let llo := f64Val900 logc * u174 + rlo
  let lhi := f64Val900 logc * u174 + rhi
  let rLim : Nat := 2 ^ 167 * 2 ^ 174
  let lMin : Int := 5 * Int.ofNat (2 ^ 164) * u174
  f64Val900Ok invc &&
  f64Val900Ok logc &&
  f64Val900Ok tail &&
  f64Val900Ok zlo &&
  f64Val900Ok zhi &&
  (0 < f64Val900 invc) &&
  (rlo.natAbs < rLim) &&
  (rhi.natAbs < rLim) &&
  ((f64Val900 logc).natAbs < 2 ^ 173) &&
  ((f64Val900 tail).natAbs < 2 ^ 130) &&
  if i == 74 || i == 75 then
    (invc == 0x3ff0000000000000#64) && (logc == 0#64) && (tail == 0#64)
  else
    ((llo ≤ -lMin && lhi ≤ -lMin) || (lMin ≤ llo && lMin ≤ lhi))

private def checkPowLogTab (i : Nat) : List (BitVec 8) → Bool
  | b0 :: b1 :: b2 :: b3 :: b4 :: b5 :: b6 :: b7 ::
    _ :: _ :: _ :: _ :: _ :: _ :: _ :: _ ::
    c0 :: c1 :: c2 :: c3 :: c4 :: c5 :: c6 :: c7 ::
    t0 :: t1 :: t2 :: t3 :: t4 :: t5 :: t6 :: t7 :: rest =>
      powLogEntryCheck i
        (packU64LE b0 b1 b2 b3 b4 b5 b6 b7)
        (packU64LE c0 c1 c2 c3 c4 c5 c6 c7)
        (packU64LE t0 t1 t2 t3 t4 t5 t6 t7) &&
      checkPowLogTab (i + 1) rest
  | [] => i == 128
  | _ => false

private theorem checkPowLogTab_ok :
    checkPowLogTab 0 (powLogDataCanonAtom.bytes.drop 0x48) = true := by
  decide

private theorem checkPowLogTab_spec :
    ∀ (k i : Nat) (bs : List (BitVec 8)),
      checkPowLogTab i bs = true → i + k < 128 →
      powLogEntryCheck (i + k)
        (readU64LE bs (32 * k))
        (readU64LE bs (32 * k + 16))
        (readU64LE bs (32 * k + 24)) = true
  | 0, i, bs, hOk, hLt => by
    match bs with
    | b0 :: b1 :: b2 :: b3 :: b4 :: b5 :: b6 :: b7 ::
      p0 :: p1 :: p2 :: p3 :: p4 :: p5 :: p6 :: p7 ::
      c0 :: c1 :: c2 :: c3 :: c4 :: c5 :: c6 :: c7 ::
      t0 :: t1 :: t2 :: t3 :: t4 :: t5 :: t6 :: t7 :: rest =>
      unfold checkPowLogTab at hOk
      simp only [Bool.and_eq_true] at hOk
      simpa [readU64LE] using hOk.1
    | [] =>
      unfold checkPowLogTab at hOk
      simp only [beq_iff_eq] at hOk; omega
    | [_] | [_, _] | [_, _, _] | [_, _, _, _] | [_, _, _, _, _] | [_, _, _, _, _, _]
    | [_, _, _, _, _, _, _] | [_, _, _, _, _, _, _, _] | [_, _, _, _, _, _, _, _, _]
    | [_, _, _, _, _, _, _, _, _, _] | [_, _, _, _, _, _, _, _, _, _, _]
    | [_, _, _, _, _, _, _, _, _, _, _, _] | [_, _, _, _, _, _, _, _, _, _, _, _, _]
    | [_, _, _, _, _, _, _, _, _, _, _, _, _, _] | [_, _, _, _, _, _, _, _, _, _, _, _, _, _, _]
    | [_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _]
    | [_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _]
    | [_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _]
    | [_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _]
    | [_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _]
    | [_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _]
    | [_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _]
    | [_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _]
    | [_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _]
    | [_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _]
    | [_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _]
    | [_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _]
    | [_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _]
    | [_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _]
    | [_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _]
    | [_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _] =>
      unfold checkPowLogTab at hOk; cases hOk
  | k + 1, i, bs, hOk, hLt => by
    match bs with
    | b0 :: b1 :: b2 :: b3 :: b4 :: b5 :: b6 :: b7 ::
      p0 :: p1 :: p2 :: p3 :: p4 :: p5 :: p6 :: p7 ::
      c0 :: c1 :: c2 :: c3 :: c4 :: c5 :: c6 :: c7 ::
      t0 :: t1 :: t2 :: t3 :: t4 :: t5 :: t6 :: t7 :: rest =>
      unfold checkPowLogTab at hOk
      simp only [Bool.and_eq_true] at hOk
      have ih := checkPowLogTab_spec k (i + 1) rest hOk.2 (by omega)
      have hIdx : i + 1 + k = i + (k + 1) := by omega
      rw [hIdx] at ih
      have hDrop : ∀ off, readU64LE rest off =
          readU64LE (b0 :: b1 :: b2 :: b3 :: b4 :: b5 :: b6 :: b7 ::
            p0 :: p1 :: p2 :: p3 :: p4 :: p5 :: p6 :: p7 ::
            c0 :: c1 :: c2 :: c3 :: c4 :: c5 :: c6 :: c7 ::
            t0 :: t1 :: t2 :: t3 :: t4 :: t5 :: t6 :: t7 :: rest) (32 + off) := fun off => by
        simpa using readU64LE_drop
          (b0 :: b1 :: b2 :: b3 :: b4 :: b5 :: b6 :: b7 ::
            p0 :: p1 :: p2 :: p3 :: p4 :: p5 :: p6 :: p7 ::
            c0 :: c1 :: c2 :: c3 :: c4 :: c5 :: c6 :: c7 ::
            t0 :: t1 :: t2 :: t3 :: t4 :: t5 :: t6 :: t7 :: rest) 32 off
      rw [hDrop, hDrop, hDrop] at ih
      have h1 : 32 + 32 * k = 32 * (k + 1) := by omega
      have h2 : 32 + (32 * k + 16) = 32 * (k + 1) + 16 := by omega
      have h3 : 32 + (32 * k + 24) = 32 * (k + 1) + 24 := by omega
      rw [h1, h2, h3] at ih
      exact ih
    | [] =>
      unfold checkPowLogTab at hOk
      simp only [beq_iff_eq] at hOk; omega
    | [_] | [_, _] | [_, _, _] | [_, _, _, _] | [_, _, _, _, _] | [_, _, _, _, _, _]
    | [_, _, _, _, _, _, _] | [_, _, _, _, _, _, _, _] | [_, _, _, _, _, _, _, _, _]
    | [_, _, _, _, _, _, _, _, _, _] | [_, _, _, _, _, _, _, _, _, _, _]
    | [_, _, _, _, _, _, _, _, _, _, _, _] | [_, _, _, _, _, _, _, _, _, _, _, _, _]
    | [_, _, _, _, _, _, _, _, _, _, _, _, _, _] | [_, _, _, _, _, _, _, _, _, _, _, _, _, _, _]
    | [_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _]
    | [_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _]
    | [_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _]
    | [_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _]
    | [_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _]
    | [_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _]
    | [_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _]
    | [_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _]
    | [_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _]
    | [_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _]
    | [_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _]
    | [_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _]
    | [_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _]
    | [_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _]
    | [_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _]
    | [_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _] =>
      unfold checkPowLogTab at hOk; cases hOk

private def expEntryCheck (idx : Nat) (t sb : BitVec 64) : Bool :=
  let base := sb + (BitVec.ofNat 64 idx <<< 45)
  f64Val900Ok t &&
  ((f64Val900 t).natAbs < 2 ^ 124) &&
  (0x3ff0000000000000#64 ≤ base) &&
  (base < 0x4000000000000000#64)

private def checkExpTab (idx : Nat) : List (BitVec 8) → Bool
  | t0 :: t1 :: t2 :: t3 :: t4 :: t5 :: t6 :: t7 ::
    s0 :: s1 :: s2 :: s3 :: s4 :: s5 :: s6 :: s7 :: rest =>
      expEntryCheck idx
        (packU64LE t0 t1 t2 t3 t4 t5 t6 t7)
        (packU64LE s0 s1 s2 s3 s4 s5 s6 s7) &&
      checkExpTab (idx + 1) rest
  | [] => idx == 128
  | _ => false

private theorem checkExpTab_ok :
    checkExpTab 0 (expDataCanonAtom.bytes.drop 0x70) = true := by
  decide

private theorem checkExpTab_spec :
    ∀ (k idx : Nat) (bs : List (BitVec 8)),
      checkExpTab idx bs = true → idx + k < 128 →
      expEntryCheck (idx + k) (readU64LE bs (16 * k)) (readU64LE bs (16 * k + 8)) = true
  | 0, idx, bs, hOk, hLt => by
    match bs with
    | t0 :: t1 :: t2 :: t3 :: t4 :: t5 :: t6 :: t7 ::
      s0 :: s1 :: s2 :: s3 :: s4 :: s5 :: s6 :: s7 :: rest =>
      unfold checkExpTab at hOk
      simp only [Bool.and_eq_true] at hOk
      simpa [readU64LE] using hOk.1
    | [] =>
      unfold checkExpTab at hOk
      simp only [beq_iff_eq] at hOk; omega
    | [_] | [_, _] | [_, _, _] | [_, _, _, _] | [_, _, _, _, _] | [_, _, _, _, _, _]
    | [_, _, _, _, _, _, _] | [_, _, _, _, _, _, _, _] | [_, _, _, _, _, _, _, _, _]
    | [_, _, _, _, _, _, _, _, _, _] | [_, _, _, _, _, _, _, _, _, _, _]
    | [_, _, _, _, _, _, _, _, _, _, _, _] | [_, _, _, _, _, _, _, _, _, _, _, _, _]
    | [_, _, _, _, _, _, _, _, _, _, _, _, _, _] | [_, _, _, _, _, _, _, _, _, _, _, _, _, _, _] =>
      unfold checkExpTab at hOk; cases hOk
  | k + 1, idx, bs, hOk, hLt => by
    match bs with
    | t0 :: t1 :: t2 :: t3 :: t4 :: t5 :: t6 :: t7 ::
      s0 :: s1 :: s2 :: s3 :: s4 :: s5 :: s6 :: s7 :: rest =>
      unfold checkExpTab at hOk
      simp only [Bool.and_eq_true] at hOk
      have ih := checkExpTab_spec k (idx + 1) rest hOk.2 (by omega)
      have hIdx : idx + 1 + k = idx + (k + 1) := by omega
      rw [hIdx] at ih
      have hDrop : ∀ off, readU64LE rest off =
          readU64LE (t0 :: t1 :: t2 :: t3 :: t4 :: t5 :: t6 :: t7 ::
            s0 :: s1 :: s2 :: s3 :: s4 :: s5 :: s6 :: s7 :: rest) (16 + off) := fun off => by
        simpa using readU64LE_drop
          (t0 :: t1 :: t2 :: t3 :: t4 :: t5 :: t6 :: t7 ::
            s0 :: s1 :: s2 :: s3 :: s4 :: s5 :: s6 :: s7 :: rest) 16 off
      rw [hDrop, hDrop] at ih
      have h1 : 16 + 16 * k = 16 * (k + 1) := by omega
      have h2 : 16 + (16 * k + 8) = 16 * (k + 1) + 8 := by omega
      rw [h1, h2] at ih
      exact ih
    | [] =>
      unfold checkExpTab at hOk
      simp only [beq_iff_eq] at hOk; omega
    | [_] | [_, _] | [_, _, _] | [_, _, _, _] | [_, _, _, _, _] | [_, _, _, _, _, _]
    | [_, _, _, _, _, _, _] | [_, _, _, _, _, _, _, _] | [_, _, _, _, _, _, _, _, _]
    | [_, _, _, _, _, _, _, _, _, _] | [_, _, _, _, _, _, _, _, _, _, _]
    | [_, _, _, _, _, _, _, _, _, _, _, _] | [_, _, _, _, _, _, _, _, _, _, _, _, _]
    | [_, _, _, _, _, _, _, _, _, _, _, _, _, _] | [_, _, _, _, _, _, _, _, _, _, _, _, _, _, _] =>
      unfold checkExpTab at hOk; cases hOk

private theorem int_pow_eq_ofNat (b n : Nat) :
    (Int.ofNat b) ^ n = Int.ofNat (b ^ n) := by
  induction n with
  | zero => rfl
  | succ k ih =>
    rw [Int.pow_succ, ih, Nat.pow_succ]
    rfl

private theorem int_mul_scale_sub (a b c s : Int) :
    (a * s) * (b * s) - (c * c) * (s * s) = (a * b - c * c) * (s * s) := by
  have h1 : (a * s) * (b * s) = (a * b) * (s * s) := by
    rw [Int.mul_assoc, Int.mul_left_comm s b s, ← Int.mul_assoc]
  rw [h1, ← Int.sub_mul]

private theorem int_mul_scale_add (d c s r : Int) :
    (d * s) * (c * s) + r * (s * s) = (d * c + r) * (s * s) := by
  have h1 : (d * s) * (c * s) = (d * c) * (s * s) := by
    rw [Int.mul_assoc, Int.mul_left_comm s c s, ← Int.mul_assoc]
  rw [h1, ← Int.add_mul]

private theorem pow_natAbs_mul (a : Int) (n : Nat) :
    (a * Int.ofNat n).natAbs = a.natAbs * n := by
  rw [Int.natAbs_mul]; rfl

private theorem int_ofNat_mul_eq (a b : Nat) :
    Int.ofNat (a * b) = Int.ofNat a * Int.ofNat b := rfl

private theorem int_mul_congr {a b c d : Int} (h1 : a = b) (h2 : c = d) : a * c = b * d := by
  rw [h1, h2]

private theorem two_pow_split (n a b : Nat) (h : n = a + b := by rfl) :
    2 ^ n = 2 ^ a * 2 ^ b := by
  rw [h, Nat.pow_add]

private theorem two_pow_split4 (n a b c d : Nat) (h : n = (a + b) + (c + d) := by rfl) :
    2 ^ n = (2 ^ a * 2 ^ b) * (2 ^ c * 2 ^ d) := by
  rw [h, Nat.pow_add, Nat.pow_add, Nat.pow_add]

public section

theorem powLogEntry_props {i : Nat} (hi : i < 128) :
    let invc := powLogInvc i
    let logc := powLogC i
    let tail := powLogTail i
    let rlo := f64Val (powLogZLo i) * f64Val invc - Int.ofNat (2 ^ 2148)
    let rhi := f64Val (powLogZHi i) * f64Val invc - Int.ofNat (2 ^ 2148)
    let llo := f64Val logc * Int.ofNat (2 ^ 1074) + rlo
    let lhi := f64Val logc * Int.ofNat (2 ^ 1074) + rhi
    f64IsFinite invc ∧ f64IsFinite logc ∧ f64IsFinite tail ∧
    0 < f64Val invc ∧
    rlo.natAbs < 2 ^ 2141 ∧ rhi.natAbs < 2 ^ 2141 ∧
    (f64Val logc).natAbs < 2 ^ 1073 ∧ (f64Val tail).natAbs < 2 ^ 1030 ∧
    ((i = 74 ∨ i = 75) →
      invc = 0x3ff0000000000000#64 ∧ logc = 0#64 ∧ tail = 0#64) ∧
    ((i ≠ 74 ∧ i ≠ 75) →
      (llo ≤ -Int.ofNat (5 * 2 ^ 1064 * 2 ^ 1074) ∧
       lhi ≤ -Int.ofNat (5 * 2 ^ 1064 * 2 ^ 1074)) ∨
      (Int.ofNat (5 * 2 ^ 1064 * 2 ^ 1074) ≤ llo ∧
       Int.ofNat (5 * 2 ^ 1064 * 2 ^ 1074) ≤ lhi)) := by
  have hOk := checkPowLogTab_spec i 0 (powLogDataCanonAtom.bytes.drop 0x48) checkPowLogTab_ok (by omega)
  rw [Nat.zero_add, readU64LE_drop, readU64LE_drop, readU64LE_drop] at hOk
  have hOff2 : 0x48 + (32 * i + 16) = 0x58 + 32 * i := by omega
  have hOff3 : 0x48 + (32 * i + 24) = 0x60 + 32 * i := by omega
  rw [hOff2, hOff3] at hOk
  change powLogEntryCheck i (powLogInvc i) (powLogC i) (powLogTail i) = true at hOk
  unfold powLogEntryCheck at hOk
  simp only [Bool.and_eq_true, decide_eq_true_eq] at hOk
  obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨h1, h2⟩, h3⟩, h4⟩, h5⟩, hPos⟩, hRlo⟩, hRhi⟩, hLogc⟩, hTail⟩, hCase⟩ := hOk
  have hvInvc := f64Val_eq_val900_mul h1
  have hvLogc := f64Val_eq_val900_mul h2
  have hvTail := f64Val_eq_val900_mul h3
  have hvZlo := f64Val_eq_val900_mul h4
  have hvZhi := f64Val_eq_val900_mul h5
  have hPow1074N : 2 ^ 1074 = 2 ^ 174 * 2 ^ 900 := two_pow_split 1074 174 900
  have hPow2148N : 2 ^ 2148 = (2 ^ 174 * 2 ^ 174) * (2 ^ 900 * 2 ^ 900) :=
    two_pow_split4 2148 174 174 900 900
  have hPow2141 : (2 ^ 2141 : Nat) = (2 ^ 167 * 2 ^ 174) * (2 ^ 900 * 2 ^ 900) :=
    two_pow_split4 2141 167 174 900 900
  have hPow1073 : (2 ^ 1073 : Nat) = 2 ^ 173 * 2 ^ 900 := two_pow_split 1073 173 900
  have hPow1030 : (2 ^ 1030 : Nat) = 2 ^ 130 * 2 ^ 900 := two_pow_split 1030 130 900
  have hPow1064N : 2 ^ 1064 = 2 ^ 164 * 2 ^ 900 := two_pow_split 1064 164 900
  have hPos900N : 0 < 2 ^ 900 := Nat.two_pow_pos 900
  rw [hPow2148N, hPow1074N, hPow2141, hPow1073, hPow1030, hPow1064N]
  generalize (2 ^ 900 : Nat) = P900 at hPos900N hvInvc hvLogc hvTail hvZlo hvZhi ⊢
  have hPow1074 : Int.ofNat (2 ^ 174 * P900) = Int.ofNat (2 ^ 174) * Int.ofNat P900 := rfl
  have hPow2148 : Int.ofNat ((2 ^ 174 * 2 ^ 174) * (P900 * P900)) =
      (Int.ofNat (2 ^ 174) * Int.ofNat (2 ^ 174)) * (Int.ofNat P900 * Int.ofNat P900) := rfl
  have hScaleRlo : f64Val (powLogZLo i) * f64Val (powLogInvc i) -
        Int.ofNat ((2 ^ 174 * 2 ^ 174) * (P900 * P900)) =
      (f64Val900 (powLogZLo i) * f64Val900 (powLogInvc i) -
        Int.ofNat (2 ^ 174) * Int.ofNat (2 ^ 174)) *
        (Int.ofNat P900 * Int.ofNat P900) := by
    rw [hvZlo, hvInvc, hPow2148]; exact int_mul_scale_sub _ _ _ _
  have hScaleRhi : f64Val (powLogZHi i) * f64Val (powLogInvc i) -
        Int.ofNat ((2 ^ 174 * 2 ^ 174) * (P900 * P900)) =
      (f64Val900 (powLogZHi i) * f64Val900 (powLogInvc i) -
        Int.ofNat (2 ^ 174) * Int.ofNat (2 ^ 174)) *
        (Int.ofNat P900 * Int.ofNat P900) := by
    rw [hvZhi, hvInvc, hPow2148]; exact int_mul_scale_sub _ _ _ _
  have hScaleLlo : f64Val (powLogC i) * Int.ofNat (2 ^ 174 * P900) +
        (f64Val (powLogZLo i) * f64Val (powLogInvc i) -
          Int.ofNat ((2 ^ 174 * 2 ^ 174) * (P900 * P900))) =
      (f64Val900 (powLogC i) * Int.ofNat (2 ^ 174) +
        (f64Val900 (powLogZLo i) * f64Val900 (powLogInvc i) -
          Int.ofNat (2 ^ 174) * Int.ofNat (2 ^ 174))) *
        (Int.ofNat P900 * Int.ofNat P900) := by
    rw [hvLogc, hPow1074, hScaleRlo]; exact int_mul_scale_add _ _ _ _
  have hScaleLhi : f64Val (powLogC i) * Int.ofNat (2 ^ 174 * P900) +
        (f64Val (powLogZHi i) * f64Val (powLogInvc i) -
          Int.ofNat ((2 ^ 174 * 2 ^ 174) * (P900 * P900))) =
      (f64Val900 (powLogC i) * Int.ofNat (2 ^ 174) +
        (f64Val900 (powLogZHi i) * f64Val900 (powLogInvc i) -
          Int.ofNat (2 ^ 174) * Int.ofNat (2 ^ 174))) *
        (Int.ofNat P900 * Int.ofNat P900) := by
    rw [hvLogc, hPow1074, hScaleRhi]; exact int_mul_scale_add _ _ _ _
  have hPos1800N : 0 < P900 * P900 := Nat.mul_pos hPos900N hPos900N
  have hPos900 : (0 : Int) < Int.ofNat P900 := Int.ofNat_lt.mpr hPos900N
  have hNonneg1800 : (0 : Int) ≤ Int.ofNat P900 * Int.ofNat P900 :=
    Int.mul_nonneg (Int.le_of_lt hPos900) (Int.le_of_lt hPos900)
  have hPowMinN : 5 * (2 ^ 164 * P900) * (2 ^ 174 * P900) =
      (5 * 2 ^ 164 * 2 ^ 174) * (P900 * P900) := by
    rw [Nat.mul_assoc 5, Nat.mul_assoc 5, Nat.mul_assoc (2 ^ 164),
      Nat.mul_left_comm P900 (2 ^ 174) P900, ← Nat.mul_assoc (2 ^ 164),
      ← Nat.mul_assoc 5]
  have hPowMin : Int.ofNat (5 * (2 ^ 164 * P900) * (2 ^ 174 * P900)) =
      (5 * Int.ofNat (2 ^ 164) * Int.ofNat (2 ^ 174)) *
        (Int.ofNat P900 * Int.ofNat P900) := by
    rw [hPowMinN]; rfl
  have hScale1800 : Int.ofNat P900 * Int.ofNat P900 = Int.ofNat (P900 * P900) := rfl
  refine ⟨f64IsFinite_of_val900Ok h1, f64IsFinite_of_val900Ok h2, f64IsFinite_of_val900Ok h3,
    ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [hvInvc]; exact Int.mul_pos hPos hPos900
  · rw [hScaleRlo, hScale1800, pow_natAbs_mul]
    exact Nat.mul_lt_mul_of_pos_right hRlo hPos1800N
  · rw [hScaleRhi, hScale1800, pow_natAbs_mul]
    exact Nat.mul_lt_mul_of_pos_right hRhi hPos1800N
  · rw [hvLogc, pow_natAbs_mul]
    exact Nat.mul_lt_mul_of_pos_right hLogc hPos900N
  · rw [hvTail, pow_natAbs_mul]
    exact Nat.mul_lt_mul_of_pos_right hTail hPos900N
  · intro h7475
    have hb : (i == 74 || i == 75) = true := by rcases h7475 with rfl | rfl <;> rfl
    rw [hb] at hCase
    simp only [↓reduceIte, Bool.and_eq_true, beq_iff_eq] at hCase
    exact ⟨hCase.1.1, hCase.1.2, hCase.2⟩
  · intro hne
    have hb : (i == 74 || i == 75) = false := by simp [hne.1, hne.2]
    rw [hb] at hCase
    simp only [Bool.false_eq_true, ↓reduceIte, Bool.or_eq_true, Bool.and_eq_true,
      decide_eq_true_eq] at hCase
    rw [hScaleLlo, hScaleLhi, hPowMin]
    rcases hCase with ⟨hA, hB⟩ | ⟨hA, hB⟩
    · left
      rw [← Int.neg_mul]
      exact ⟨Int.mul_le_mul_of_nonneg_right hA hNonneg1800,
        Int.mul_le_mul_of_nonneg_right hB hNonneg1800⟩
    · right
      exact ⟨Int.mul_le_mul_of_nonneg_right hA hNonneg1800,
        Int.mul_le_mul_of_nonneg_right hB hNonneg1800⟩

theorem expEntry_props {idx : Nat} (hidx : idx < 128) :
    f64IsFinite (expTabTail idx) ∧
    (f64Val (expTabTail idx)).natAbs < 2 ^ 1024 ∧
    0x3ff0000000000000#64 ≤ expTabSbits idx + (BitVec.ofNat 64 idx <<< 45) ∧
    expTabSbits idx + (BitVec.ofNat 64 idx <<< 45) < 0x4000000000000000#64 := by
  have hOk := checkExpTab_spec idx 0 (expDataCanonAtom.bytes.drop 0x70) checkExpTab_ok (by omega)
  rw [Nat.zero_add, readU64LE_drop, readU64LE_drop] at hOk
  have hOff2 : 0x70 + (16 * idx + 8) = 0x78 + 16 * idx := by omega
  rw [hOff2] at hOk
  change expEntryCheck idx (expTabTail idx) (expTabSbits idx) = true at hOk
  unfold expEntryCheck at hOk
  simp only [Bool.and_eq_true, decide_eq_true_eq] at hOk
  obtain ⟨⟨⟨h1, h2⟩, h3⟩, h4⟩ := hOk
  have hv := f64Val_eq_val900_mul h1
  refine ⟨f64IsFinite_of_val900Ok h1, ?_, h3, h4⟩
  have hPos900N : 0 < 2 ^ 900 := Nat.two_pow_pos 900
  have hPow : (2 ^ 1024 : Nat) = 2 ^ 124 * 2 ^ 900 := two_pow_split 1024 124 900
  rw [hPow]
  generalize (2 ^ 900 : Nat) = P900 at hPos900N hv ⊢
  rw [hv, pow_natAbs_mul]
  exact Nat.mul_lt_mul_of_pos_right h2 hPos900N

/-! ## 2. Special-Case & Small-Value `binary64` Lemmas -/

theorem evalFpCvt32To64_posInf :
    Arm64.evalFpCvt32To64 0x7f800000#32 = 0x7ff0000000000000#64 := by decide

theorem evalIntToFp64_32_one :
    Arm64.evalIntToFp64_32 false 1#32 = 0x3ff0000000000000#64 := by decide

theorem fpMul64_posZero_self : Arm64.fpMul64 f64PosZero f64PosZero = f64PosZero := by decide
theorem fpMul64_negZero_self : Arm64.fpMul64 f64NegZero f64NegZero = f64PosZero := by decide
theorem fpMul64_posInf_self : Arm64.fpMul64 f64PosInf f64PosInf = f64PosInf := by decide
theorem fpMul64_negInf_self : Arm64.fpMul64 f64NegInf f64NegInf = f64PosInf := by decide
theorem fpDiv64_one_posZero : Arm64.fpDiv64 f64One f64PosZero = f64PosInf := by decide
theorem fpDiv64_one_negZero : Arm64.fpDiv64 f64One f64NegZero = f64NegInf := by decide
theorem fpDiv64_one_posInf : Arm64.fpDiv64 f64One f64PosInf = f64PosZero := by decide
theorem fpDiv64_one_negInf : Arm64.fpDiv64 f64One f64NegInf = f64NegZero := by decide

theorem f64IsNaN_iff_fpIsNaN64 (x : BitVec 64) :
    f64IsNaN x = Arm64.fpIsNaN64 x := by
  unfold f64IsNaN Arm64.fpIsNaN64 Arm64.fpIsNaN f64Abs Arm64.fpAbs f64PosInf
  rfl

private theorem unpackFp64_eq (x : BitVec 64) :
    Arm64.fpFormat64.unpackFp x =
      let exp := (x.toNat / 2 ^ 52) % 2048
      let frac := x.toNat % 2 ^ 52
      if exp == 2047 then
        if frac == 0 then .inf (x.toNat / 2 ^ 63 &&& 1 != 0)
        else .nan (frac / 2 ^ 51 &&& 1 == 0)
      else if exp == 0 && frac == 0 then .zero (x.toNat / 2 ^ 63 &&& 1 != 0)
      else
        let u := Arm64.fpFormat64.unpackFinite x.toNat
        .finite u.1 u.2.1 u.2.2 := by
  unfold AsmCore.FpFormat.unpackFp AsmCore.FpFormat.unpackRaw
  have hMax : Arm64.fpFormat64.maxExp = 2047 := rfl
  rw [hMax]
  simp only [Arm64.fpFormat64, AsmCore.fpFormat64, Nat.shiftRight_eq_div_pow, Nat.shiftLeft_eq,
    Nat.one_mul, Nat.and_two_pow_sub_one_eq_mod]
  rfl

theorem f64IsNaN_of_unpackFp_nan {x : BitVec 64} {s : Bool}
    (h : Arm64.fpFormat64.unpackFp x = .nan s) : f64IsNaN x = true := by
  rw [unpackFp64_eq] at h
  dsimp only at h
  cases hExp : ((x.toNat / 2 ^ 52) % 2048 == 2047)
  · simp only [hExp, Bool.false_eq_true, ↓reduceIte] at h
    split at h <;> cases h
  · simp only [hExp, ↓reduceIte] at h
    cases hFrac : (x.toNat % 2 ^ 52 == 0)
    · simp only [beq_iff_eq] at hExp
      simp only [beq_eq_false_iff_ne] at hFrac
      unfold f64IsNaN f64Abs f64PosInf
      simp only [gt_iff_lt, BitVec.lt_def, BitVec.toNat_and, decide_eq_true_eq]
      have h1 : (0x7fff_ffff_ffff_ffff#64).toNat = 2 ^ 63 - 1 := by decide
      have h2 : (0x7ff0_0000_0000_0000#64).toNat = 2047 * 2 ^ 52 := by decide
      rw [h1, h2, Nat.and_two_pow_sub_one_eq_mod]
      have hlt := x.isLt
      omega
    · simp only [hFrac, ↓reduceIte] at h; cases h

theorem unpackFp_nan_of_f64IsNaN {x : BitVec 64} (h : f64IsNaN x = true) :
    ∃ s : Bool, Arm64.fpFormat64.unpackFp x = .nan s := by
  unfold f64IsNaN f64Abs f64PosInf at h
  simp only [gt_iff_lt, BitVec.lt_def, BitVec.toNat_and, decide_eq_true_eq] at h
  have h1 : (0x7fff_ffff_ffff_ffff#64).toNat = 2 ^ 63 - 1 := by decide
  have h2 : (0x7ff0_0000_0000_0000#64).toNat = 2047 * 2 ^ 52 := by decide
  rw [h1, h2, Nat.and_two_pow_sub_one_eq_mod] at h
  have hlt := x.isLt
  have hExp : (x.toNat / 2 ^ 52) % 2048 = 2047 := by omega
  have hFrac : x.toNat % 2 ^ 52 ≠ 0 := by omega
  refine ⟨(x.toNat % 2 ^ 52 / 2 ^ 51 &&& 1 == 0), ?_⟩
  rw [unpackFp64_eq]
  dsimp only
  simp [hExp, hFrac]

private theorem f64IsNaN_or_quietBit {x : BitVec 64} (h : f64IsNaN x = true) :
    f64IsNaN (x ||| BitVec.ofNat 64 (1 <<< 51)) = true := by
  unfold f64IsNaN f64Abs f64PosInf at h ⊢
  simp only [gt_iff_lt, BitVec.lt_def, BitVec.toNat_and, BitVec.toNat_or, decide_eq_true_eq] at h ⊢
  have h1 : (0x7fff_ffff_ffff_ffff#64).toNat = 2 ^ 63 - 1 := by decide
  have h2 : (0x7ff0_0000_0000_0000#64).toNat = 2047 * 2 ^ 52 := by decide
  have h3 : (BitVec.ofNat 64 (1 <<< 51)).toNat = 2 ^ 51 := by decide
  rw [h1, h2, Nat.and_two_pow_sub_one_eq_mod] at h ⊢
  rw [h3]
  have hOr : (x.toNat ||| 2 ^ 51) % 2 ^ 63 = (x.toNat % 2 ^ 63) ||| 2 ^ 51 := by
    apply Nat.eq_of_testBit_eq; intro k
    simp only [Nat.testBit_mod_two_pow, Nat.testBit_or, Nat.testBit_two_pow]
    by_cases hk : k < 63
    · simp [hk]
    · have hne : 51 ≠ k := by omega
      simp [hk, hne]
  rw [hOr]
  have hDivOr : ((x.toNat % 2 ^ 63) ||| 2 ^ 51) / 2 ^ 52 = (x.toNat % 2 ^ 63) / 2 ^ 52 := by
    apply Nat.eq_of_testBit_eq; intro k
    have h1 : ∀ n, (n / 2 ^ 52).testBit k = n.testBit (k + 52) := fun n => by
      simp only [Nat.testBit, Nat.shiftRight_eq_div_pow, Nat.div_div_eq_div_mul]
      rw [← Nat.pow_add, Nat.add_comm 52 k]
    rw [h1, h1, Nat.testBit_or, Nat.testBit_two_pow]
    have hne : decide (51 = k + 52) = false := decide_eq_false (by omega)
    rw [hne, Bool.or_false]
  have hModOr : ((x.toNat % 2 ^ 63) ||| 2 ^ 51) % 2 ^ 52 ≥ 2 ^ 51 := by
    have hBit : (((x.toNat % 2 ^ 63) ||| 2 ^ 51) % 2 ^ 52).testBit 51 = true := by
      rw [Nat.testBit_mod_two_pow]
      have h51 : (2 ^ 51 : Nat).testBit 51 = true := by decide
      simp [Nat.testBit_or, h51]
    simp only [Nat.testBit, Nat.shiftRight_eq_div_pow, Nat.one_and_eq_mod_two, bne_iff_ne,
      ne_eq] at hBit
    have hLt52 : ((x.toNat % 2 ^ 63) ||| 2 ^ 51) % 2 ^ 52 < 2 ^ 52 := Nat.mod_lt _ (by decide)
    omega
  omega

theorem f64IsNaN_fpAdd64_of_nan {a b : BitVec 64} (h : f64IsNaN a = true ∨ f64IsNaN b = true) :
    f64IsNaN (Arm64.fpAdd64 a b) = true := by
  unfold Arm64.fpAdd64 Arm64.fpAdd Arm64.processNaNs2
  rcases h with ha | hb
  · obtain ⟨sa, hua⟩ := unpackFp_nan_of_f64IsNaN ha
    rw [hua]
    cases sa
    · cases hbu : Arm64.fpFormat64.unpackFp b with
      | nan sb =>
        cases sb
        · simp [ha]
        · exact f64IsNaN_or_quietBit (f64IsNaN_of_unpackFp_nan hbu)
      | _ => simp [ha]
    · exact f64IsNaN_or_quietBit ha
  · obtain ⟨sb, hub⟩ := unpackFp_nan_of_f64IsNaN hb
    cases hau : Arm64.fpFormat64.unpackFp a with
    | nan sa =>
      cases sa
      · rw [hub]
        cases sb
        · exact f64IsNaN_of_unpackFp_nan hau
        · exact f64IsNaN_or_quietBit hb
      · exact f64IsNaN_or_quietBit (f64IsNaN_of_unpackFp_nan hau)
    | _ =>
      rw [hub]
      cases sb
      · simp [hb]
      · exact f64IsNaN_or_quietBit hb

theorem f64IsNaN_fpMul64_of_nan {a b : BitVec 64} (h : f64IsNaN a = true ∨ f64IsNaN b = true) :
    f64IsNaN (Arm64.fpMul64 a b) = true := by
  unfold Arm64.fpMul64 Arm64.fpMul Arm64.processNaNs2
  rcases h with ha | hb
  · obtain ⟨sa, hua⟩ := unpackFp_nan_of_f64IsNaN ha
    rw [hua]
    cases sa
    · cases hbu : Arm64.fpFormat64.unpackFp b with
      | nan sb =>
        cases sb
        · simp [ha]
        · exact f64IsNaN_or_quietBit (f64IsNaN_of_unpackFp_nan hbu)
      | _ => simp [ha]
    · exact f64IsNaN_or_quietBit ha
  · obtain ⟨sb, hub⟩ := unpackFp_nan_of_f64IsNaN hb
    cases hau : Arm64.fpFormat64.unpackFp a with
    | nan sa =>
      cases sa
      · rw [hub]
        cases sb
        · exact f64IsNaN_of_unpackFp_nan hau
        · exact f64IsNaN_or_quietBit hb
      · exact f64IsNaN_or_quietBit (f64IsNaN_of_unpackFp_nan hau)
    | _ =>
      rw [hub]
      cases sb
      · simp [hb]
      · exact f64IsNaN_or_quietBit hb

theorem f64IsNaN_fpDiv64_of_nan {a b : BitVec 64} (h : f64IsNaN a = true ∨ f64IsNaN b = true) :
    f64IsNaN (Arm64.fpDiv64 a b) = true := by
  unfold Arm64.fpDiv64 Arm64.fpDiv Arm64.processNaNs2
  rcases h with ha | hb
  · obtain ⟨sa, hua⟩ := unpackFp_nan_of_f64IsNaN ha
    rw [hua]
    cases sa
    · cases hbu : Arm64.fpFormat64.unpackFp b with
      | nan sb =>
        cases sb
        · simp [ha]
        · exact f64IsNaN_or_quietBit (f64IsNaN_of_unpackFp_nan hbu)
      | _ => simp [ha]
    · exact f64IsNaN_or_quietBit ha
  · obtain ⟨sb, hub⟩ := unpackFp_nan_of_f64IsNaN hb
    cases hau : Arm64.fpFormat64.unpackFp a with
    | nan sa =>
      cases sa
      · rw [hub]
        cases sb
        · exact f64IsNaN_of_unpackFp_nan hau
        · exact f64IsNaN_or_quietBit hb
      · exact f64IsNaN_or_quietBit (f64IsNaN_of_unpackFp_nan hau)
    | _ =>
      rw [hub]
      cases sb
      · simp [hb]
      · exact f64IsNaN_or_quietBit hb

theorem f64IsNaN_neg {x : BitVec 64} : f64IsNaN (f64Neg x) = f64IsNaN x := by
  unfold f64IsNaN
  rw [f64Abs_neg]

theorem f64Sign_neg (x : BitVec 64) : f64Sign (f64Neg x) = !f64Sign x := by
  rw [f64Sign_eq_msb, f64Sign_eq_msb, f64Neg_eq_xor, BitVec.msb_xor]
  have h : (0x8000_0000_0000_0000#64).msb = true := by decide
  rw [h]; cases x.msb <;> rfl

theorem f64IsFinite_one : f64IsFinite f64One := by
  unfold f64IsFinite f64Abs f64One f64PosInf; decide

theorem f64Val_one : f64Val f64One = Int.ofNat (2 ^ 1074) := by
  have h := f64Val_eq_parts f64IsFinite_one
  dsimp only at h
  have hExp : f64One.toNat / 2 ^ 52 % 2 ^ 11 = 1023 := by decide
  have hFrac : f64One.toNat % 2 ^ 52 = 0 := by decide
  have hSign : f64Sign f64One = false := by decide
  rw [h, hExp, hFrac, hSign]
  have hNe : (1023 : Nat) ≠ 0 := by decide
  have hSub : (1023 - 1 : Nat) = 1022 := rfl
  simp only [hNe, ↓reduceIte, Nat.add_zero, Bool.false_eq_true, hSub]
  exact congrArg Int.ofNat (two_pow_split 1074 52 1022).symm

private theorem int_neg_le_natAbs (z : Int) : -z ≤ Int.ofNat z.natAbs := by
  cases z with
  | ofNat n =>
    change -(Int.ofNat n) ≤ Int.ofNat n
    exact Int.le_trans (Int.neg_nonpos_of_nonneg (Int.natCast_nonneg n)) (Int.natCast_nonneg n)
  | negSucc n =>
    change Int.ofNat (n + 1) ≤ Int.ofNat (n + 1)
    exact Int.le_refl _

private theorem int_le_natAbs (z : Int) : z ≤ Int.ofNat z.natAbs := by
  cases z with
  | ofNat n => exact Int.le_refl _
  | negSucc n =>
    exact Int.le_trans (Int.le_of_lt (Int.negSucc_lt_zero n)) (Int.natCast_nonneg _)

private theorem two_pow_lt_of_lt (m n : Nat) (h : m < n) : 2 ^ m < 2 ^ n := by
  have hAdd : n = m + (n - m) := by omega
  have hSub : 1 ≤ n - m := by omega
  have hPow2 : 2 ≤ 2 ^ (n - m) := by
    have h1 : n - m = (n - m - 1) + 1 := by omega
    rw [h1, Nat.pow_succ]
    have hPos := Nat.two_pow_pos (n - m - 1)
    omega
  rw [hAdd, Nat.pow_add]
  have hPos := Nat.two_pow_pos m
  have hMul : 2 ^ m * 1 < 2 ^ m * 2 ^ (n - m) := Nat.mul_lt_mul_of_pos_left (by omega) hPos
  simpa using hMul

theorem fpAdd64_one_small_pos {d : BitVec 64} (hd : f64IsFinite d)
    (hSmall : (f64Val d).natAbs < 2 ^ 1073) :
    f64IsNaN (Arm64.fpAdd64 f64One d) = false ∧
    f64Sign (Arm64.fpAdd64 f64One d) = false := by
  have hProps := fpAdd64_finite_props f64IsFinite_one hd
  rw [f64Val_one] at hProps
  have hGt : Int.ofNat (f64Val d).natAbs < Int.ofNat (2 ^ 1074) :=
    Int.ofNat_lt.mpr (Nat.lt_trans hSmall (two_pow_lt_of_lt 1073 1074 (by decide)))
  have hPos : 0 < Int.ofNat (2 ^ 1074) + f64Val d := by
    have h1 := Int.sub_pos.mpr (Int.lt_of_le_of_lt (int_neg_le_natAbs (f64Val d)) hGt)
    rwa [Int.sub_neg] at h1
  exact ⟨hProps.1, hProps.2.1 hPos⟩

theorem fpSub64_one_small_pos {d : BitVec 64} (hd : f64IsFinite d)
    (hSmall : (f64Val d).natAbs < 2 ^ 1073) :
    f64IsNaN (Arm64.fpSub64 f64One d) = false ∧
    f64Sign (Arm64.fpSub64 f64One d) = false := by
  have hProps := fpSub64_finite_props f64IsFinite_one hd
  rw [f64Val_one] at hProps
  have hGt : Int.ofNat (f64Val d).natAbs < Int.ofNat (2 ^ 1074) :=
    Int.ofNat_lt.mpr (Nat.lt_trans hSmall (two_pow_lt_of_lt 1073 1074 (by decide)))
  have hPos : 0 < Int.ofNat (2 ^ 1074) - f64Val d :=
    Int.sub_pos.mpr (Int.lt_of_le_of_lt (int_le_natAbs (f64Val d)) hGt)
  exact ⟨hProps.1, hProps.2.1 hPos⟩

theorem fpAdd64_scale_mul_tmp_sign {scale tmp : BitVec 64}
    (hScale : f64IsFinite scale)
    (hScaleNorm : 2 ^ 52 ≤ (f64Val scale).natAbs)
    (hTmp : f64IsFinite tmp)
    (hTmpQuarter : (f64Val tmp).natAbs < 2 ^ 1072) :
    let r := Arm64.fpAdd64 scale (Arm64.fpMul64 scale tmp)
    f64IsNaN r = false ∧ f64Sign r = f64Sign scale := by
  have hMul := fpMul64_abs_le_third hScale hScaleNorm hTmp hTmpQuarter
  dsimp only at hMul
  have hAdd := fpAdd64_finite_props hScale hMul.1
  dsimp only at hAdd
  have hNz : f64IsZero scale = false := by
    cases hz : f64IsZero scale
    · rfl
    · have h0 := (f64Val_eq_zero_iff hScale).mpr hz
      omega
  have hSign := f64Val_sign_nz hScale hNz
  refine ⟨hAdd.1, ?_⟩
  cases hs : f64Sign scale
  · have hPosS : 0 < f64Val scale := hSign.1 hs
    have hPosSum : 0 < f64Val scale + f64Val (Arm64.fpMul64 scale tmp) := by omega
    exact hAdd.2.1 hPosSum
  · have hNegS : f64Val scale < 0 := hSign.2 hs
    have hNegSum : f64Val scale + f64Val (Arm64.fpMul64 scale tmp) < 0 := by omega
    exact hAdd.2.2.1 hNegSum

/-! ## 3. Bit-Level `checkint` & Special-Case Predicates -/

theorem f64IsZero_iff_shl1_eq_zero (x : BitVec 64) :
    f64IsZero x = true ↔ (x <<< 1) = 0#64 := by
  unfold f64IsZero f64Abs
  have hm : (0x7fff_ffff_ffff_ffff#64).toNat = 2 ^ 63 - 1 := by decide
  have hAbs : (x &&& 0x7fff_ffff_ffff_ffff#64).toNat = x.toNat % 2 ^ 63 := by
    rw [BitVec.toNat_and, hm]; exact Nat.and_two_pow_sub_one_eq_mod x.toNat 63
  have hShl : (x <<< 1).toNat = 2 * (x.toNat % 2 ^ 63) := by
    simp only [BitVec.toNat_shiftLeft]; have hlt := x.isLt; omega
  constructor
  · intro h
    simp only [beq_iff_eq] at h
    apply BitVec.eq_of_toNat_eq
    have h1 := congrArg BitVec.toNat h
    rw [hAbs] at h1
    rw [hShl]; simp only [BitVec.toNat_ofNat] at h1 ⊢; omega
  · intro h
    simp only [beq_iff_eq]
    apply BitVec.eq_of_toNat_eq
    have h1 := congrArg BitVec.toNat h
    rw [hShl] at h1
    rw [hAbs]; simp only [BitVec.toNat_ofNat] at h1 ⊢; omega

theorem zeroinfnan_iff (x : BitVec 64) :
    ((x <<< 1) - 1#64) ≥ 0xffdf_ffff_ffff_ffff#64 ↔
      f64IsZero x = true ∨ f64IsInf x = true ∨ f64IsNaN x = true := by
  have hAbs : (f64Abs x).toNat = x.toNat % 2 ^ 63 := by
    unfold f64Abs; rw [BitVec.toNat_and]
    have hm : (0x7fff_ffff_ffff_ffff#64).toNat = 2 ^ 63 - 1 := by decide
    rw [hm]; exact Nat.and_two_pow_sub_one_eq_mod x.toNat 63
  have hShl : (x <<< 1).toNat = 2 * (x.toNat % 2 ^ 63) := by
    simp only [BitVec.toNat_shiftLeft]
    have hlt := x.isLt
    omega
  have hSub : ((x <<< 1) - 1#64).toNat =
      if x.toNat % 2 ^ 63 = 0 then 2 ^ 64 - 1 else 2 * (x.toNat % 2 ^ 63) - 1 := by
    rw [BitVec.toNat_sub, hShl]
    have h1 : (1#64).toNat = 1 := by decide
    rw [h1]
    split <;> omega
  have hC : (0xffdf_ffff_ffff_ffff#64).toNat = 2 * (2047 * 2 ^ 52) - 1 := by decide
  have hInf : (f64PosInf).toNat = 2047 * 2 ^ 52 := by decide
  simp only [ge_iff_le, BitVec.le_def, hSub, hC, f64IsZero, f64IsInf, f64IsNaN,
    beq_iff_eq, gt_iff_lt, BitVec.lt_def, decide_eq_true_eq]
  have hEq0 : f64Abs x = 0#64 ↔ (f64Abs x).toNat = 0 :=
    ⟨fun h => by simp [h], fun h => BitVec.eq_of_toNat_eq (by simpa using h)⟩
  have hEqInf : f64Abs x = f64PosInf ↔ (f64Abs x).toNat = 2047 * 2 ^ 52 :=
    ⟨fun h => by rw [h, hInf], fun h => BitVec.eq_of_toNat_eq (by rw [h, hInf])⟩
  rw [hEq0, hEqInf, hAbs, hInf]
  split <;> omega

theorem f64IsFinite_of_not_zeroinfnan {x : BitVec 64}
    (h : ¬ ((x <<< 1) - 1#64 ≥ 0xffdf_ffff_ffff_ffff#64)) :
    f64IsFinite x ∧ f64IsZero x = false ∧ f64IsInf x = false ∧ f64IsNaN x = false := by
  have hNot : ¬ (f64IsZero x = true ∨ f64IsInf x = true ∨ f64IsNaN x = true) :=
    fun hc => h ((zeroinfnan_iff x).mpr hc)
  have hZ : f64IsZero x ≠ true := fun hc => hNot (Or.inl hc)
  have hI : f64IsInf x ≠ true := fun hc => hNot (Or.inr (Or.inl hc))
  have hN : f64IsNaN x ≠ true := fun hc => hNot (Or.inr (Or.inr hc))
  have hZf : f64IsZero x = false := Bool.eq_false_iff.mpr hZ
  have hIf : f64IsInf x = false := Bool.eq_false_iff.mpr hI
  have hNf : f64IsNaN x = false := Bool.eq_false_iff.mpr hN
  refine ⟨?_, hZf, hIf, hNf⟩
  unfold f64IsFinite
  unfold f64IsInf at hIf
  unfold f64IsNaN at hNf
  simp only [beq_eq_false_iff_ne] at hIf
  simp only [gt_iff_lt, decide_eq_false_iff_not, BitVec.lt_def, Nat.not_lt] at hNf
  rw [BitVec.lt_def]
  have hNe : (f64Abs x).toNat ≠ f64PosInf.toNat := fun hc => hIf (BitVec.eq_of_toNat_eq hc)
  omega

private theorem two_dvd_two_pow {n : Nat} (h : 1 ≤ n) : 2 ∣ 2 ^ n := by
  have h1 : n = (n - 1) + 1 := by omega
  rw [h1, Nat.pow_succ]
  exact Nat.dvd_mul_left 2 _

private theorem nat_add_div_of_dvd_right {a b d : Nat} (hd : 0 < d) (h : d ∣ b) :
    (a + b) / d = a / d + b / d := by
  obtain ⟨k, rfl⟩ := h
  rw [Nat.add_mul_div_left _ _ hd, Nat.mul_div_cancel_left _ hd]

private theorem nat_and_pow_sub_one_eq_of_lt {a k : Nat} (h : a < 2 ^ k) :
    a &&& ((1 <<< k) - 1) = a := by
  rw [Nat.shiftLeft_eq, Nat.one_mul, Nat.and_two_pow_sub_one_eq_mod, Nat.mod_eq_of_lt h]

private theorem int_mod2_bne_zero (n : Nat) :
    (Int.ofNat n % 2 != 0) = decide (n % 2 ≠ 0) := by
  have h1 : Int.ofNat n % 2 = Int.ofNat (n % 2) := rfl
  rw [h1]
  have hlt : n % 2 < 2 := Nat.mod_lt _ (by decide)
  cases hm : n % 2 with
  | zero => rfl
  | succ k =>
    have hk : k = 0 := by omega
    subst hk; rfl

private theorem int_neg_mod2_bne_zero (n : Nat) :
    ((-Int.ofNat n) % 2 != 0) = decide (n % 2 ≠ 0) := by
  have h1 : (-Int.ofNat n) % 2 = (-(n : Int)) % 2 := rfl
  rw [h1]
  by_cases h : n % 2 = 0
  · have hI : (-(n : Int)) % 2 = 0 := by omega
    rw [hI]; simp [h]
  · have hI : (-(n : Int)) % 2 ≠ 0 := by omega
    have hBne : ((-(n : Int)) % 2 != 0) = true := bne_iff_ne.mpr hI
    rw [hBne]; simp [h]

private theorem nat_and_two_pow (a k : Nat) :
    a &&& 2 ^ k = if a.testBit k then 2 ^ k else 0 := by
  apply Nat.eq_of_testBit_eq; intro j
  rw [Nat.testBit_and, Nat.testBit_two_pow]
  by_cases hkj : k = j
  · subst hkj
    cases h : a.testBit k <;> simp
  · cases a.testBit k <;> simp [hkj]

private theorem nat_add_div_of_dvd_left {a b d : Nat} (hd : 0 < d) (h : d ∣ a) :
    (a + b) / d = a / d + b / d := by
  rw [Nat.add_comm, nat_add_div_of_dvd_right hd h, Nat.add_comm]

/-- Exact bit-level characterization of `f64IsInt` and `f64IsOddInt` for finite nonzero `y`. -/
theorem f64IsInt_checkint {y : BitVec 64} (hFin : f64IsFinite y) (hNz : f64IsZero y = false) :
    let e := (y.toNat >>> 52) % 2048
    (e < 0x3ff → f64IsInt y = false ∧ f64IsOddInt y = false) ∧
    (0x433 < e → f64IsInt y = true ∧ f64IsOddInt y = false) ∧
    (0x3ff ≤ e → e ≤ 0x433 →
      let sh := 0x433 - e
      let bit : BitVec 64 := 1#64 <<< sh
      let mask : BitVec 64 := bit - 1#64
      (f64IsInt y = ((mask &&& y) == 0#64)) ∧
      (f64IsOddInt y = (((mask &&& y) == 0#64) && ((bit &&& y) != 0#64)))) := by
  have hlt := y.isLt
  have hExpLt : (y.toNat >>> 52) % 2048 < 2047 := by
    unfold f64IsFinite f64Abs f64PosInf at hFin
    simp only [BitVec.lt_def, BitVec.toNat_and] at hFin
    have hm : (0x7fff_ffff_ffff_ffff#64).toNat = 2 ^ 63 - 1 := by decide
    have hi : (0x7ff0_0000_0000_0000#64).toNat = 2047 * 2 ^ 52 := by decide
    rw [hm, hi, Nat.and_two_pow_sub_one_eq_mod] at hFin
    simp only [Nat.shiftRight_eq_div_pow]; omega
  have hAbsNz : y.toNat % 2 ^ 63 ≠ 0 := by
    intro h0
    have hz : f64IsZero y = true := by
      unfold f64IsZero f64Abs
      simp only [beq_iff_eq]
      apply BitVec.eq_of_toNat_eq
      rw [BitVec.toNat_and]
      have hm : (0x7fff_ffff_ffff_ffff#64).toNat = 2 ^ 63 - 1 := by decide
      rw [hm, Nat.and_two_pow_sub_one_eq_mod]; simpa using h0
    rw [hz] at hNz; cases hNz
  have hNegRaw : (f64Neg y).toNat =
      if y.toNat ≥ 2 ^ 63 then y.toNat - 2 ^ 63 else y.toNat + 2 ^ 63 := by
    rw [f64Neg_eq_xor, BitVec.toNat_xor]
    have h8 : (0x8000_0000_0000_0000#64).toNat = 2 ^ 63 := by decide
    rw [h8]
    apply Nat.eq_of_testBit_eq; intro k
    simp only [Nat.testBit_xor, Nat.testBit_two_pow]
    by_cases hge : y.toNat ≥ 2 ^ 63
    · simp only [hge, ↓reduceIte]
      by_cases hk : k < 63
      · have hne : 63 ≠ k := by omega
        have hPow : 2 ^ k ∣ 2 ^ 63 := Nat.pow_dvd_pow 2 (by omega)
        have hEven : (2 ^ 63 / 2 ^ k) % 2 = 0 := by
          have hSplit : 2 ^ 63 = 2 ^ k * 2 ^ (63 - k) := two_pow_split 63 k (63 - k) (by omega)
          rw [hSplit, Nat.mul_div_cancel_left _ (Nat.two_pow_pos k)]
          exact Nat.mod_eq_zero_of_dvd (two_dvd_two_pow (by omega))
        have hSubDiv : (y.toNat - 2 ^ 63) / 2 ^ k + 2 ^ 63 / 2 ^ k = y.toNat / 2 ^ k := by
          have hAdd : y.toNat - 2 ^ 63 + 2 ^ 63 = y.toNat := by omega
          have hD := (nat_add_div_of_dvd_right (Nat.two_pow_pos k) hPow (a := y.toNat - 2 ^ 63)).symm
          rw [hAdd] at hD
          exact hD
        simp only [hne, decide_false, Bool.xor_false, Nat.testBit, Nat.shiftRight_eq_div_pow,
          Nat.one_and_eq_mod_two]
        have hModEq : y.toNat / 2 ^ k % 2 = (y.toNat - 2 ^ 63) / 2 ^ k % 2 := by omega
        rw [hModEq]
      · by_cases hk63 : k = 63
        · subst hk63
          simp only [decide_true, Nat.testBit, Nat.shiftRight_eq_div_pow, Nat.one_and_eq_mod_two]
          have h1 : (y.toNat / 2 ^ 63) % 2 = 1 := by omega
          have h2 : ((y.toNat - 2 ^ 63) / 2 ^ 63) % 2 = 0 := by omega
          simp [h1, h2]
        · have hne : 63 ≠ k := by omega
          have hPow : 2 ^ 64 ≤ 2 ^ k := Nat.pow_le_pow_right (by omega) (by omega)
          have h1 : y.toNat.testBit k = false := Nat.testBit_lt_two_pow (by omega)
          have h2 : (y.toNat - 2 ^ 63).testBit k = false := Nat.testBit_lt_two_pow (by omega)
          simp [hne, h1, h2]
    · simp only [hge, ↓reduceIte]
      by_cases hk : k < 63
      · have hne : 63 ≠ k := by omega
        have hPow : 2 ^ k ∣ 2 ^ 63 := Nat.pow_dvd_pow 2 (by omega)
        have hEven : (2 ^ 63 / 2 ^ k) % 2 = 0 := by
          have hSplit : 2 ^ 63 = 2 ^ k * 2 ^ (63 - k) := two_pow_split 63 k (63 - k) (by omega)
          rw [hSplit, Nat.mul_div_cancel_left _ (Nat.two_pow_pos k)]
          exact Nat.mod_eq_zero_of_dvd (two_dvd_two_pow (by omega))
        have hAddDiv : (y.toNat + 2 ^ 63) / 2 ^ k = y.toNat / 2 ^ k + 2 ^ 63 / 2 ^ k :=
          nat_add_div_of_dvd_right (Nat.two_pow_pos k) hPow
        simp only [hne, decide_false, Bool.xor_false, Nat.testBit, Nat.shiftRight_eq_div_pow,
          Nat.one_and_eq_mod_two, hAddDiv]
        have hModEq : y.toNat / 2 ^ k % 2 = (y.toNat / 2 ^ k + 2 ^ 63 / 2 ^ k) % 2 := by omega
        rw [hModEq]
      · by_cases hk63 : k = 63
        · subst hk63
          simp only [decide_true, Nat.testBit, Nat.shiftRight_eq_div_pow, Nat.one_and_eq_mod_two]
          have h1 : (y.toNat / 2 ^ 63) % 2 = 0 := by omega
          have h2 : ((y.toNat + 2 ^ 63) / 2 ^ 63) % 2 = 1 := by omega
          rw [h1, h2]; rfl
        · have hne : 63 ≠ k := by omega
          have hPow : 2 ^ 64 ≤ 2 ^ k := Nat.pow_le_pow_right (by omega) (by omega)
          have h1 : y.toNat.testBit k = false := Nat.testBit_lt_two_pow (by omega)
          have h2 : (y.toNat + 2 ^ 63).testBit k = false := Nat.testBit_lt_two_pow (by omega)
          simp [hne, h1, h2]
  have hNegParts : (f64Neg y).toNat >>> 63 = (if y.toNat >>> 63 == 1 then 0 else 1) ∧
      ((f64Neg y).toNat >>> 52) % 2048 = (y.toNat >>> 52) % 2048 ∧
      (f64Neg y).toNat % 2 ^ 52 = y.toNat % 2 ^ 52 := by
    rw [hNegRaw]
    simp only [Nat.shiftRight_eq_div_pow, beq_iff_eq]
    by_cases hge : y.toNat ≥ 2 ^ 63
    · simp only [hge, ↓reduceIte]
      have hDiv1 : y.toNat / 2 ^ 63 = 1 := by omega
      simp only [hDiv1, ↓reduceIte]
      exact ⟨by omega, by omega, by omega⟩
    · simp only [hge, ↓reduceIte]
      have hDiv0 : y.toNat / 2 ^ 63 ≠ 1 := by omega
      simp only [hDiv0, ↓reduceIte]
      exact ⟨by omega, by omega, by omega⟩
  have h1_52 : (1 <<< 52 : Nat) = 2 ^ 52 := by decide
  have hUnpack : f64Unpack y =
      if (y.toNat >>> 52) % 2048 = 0 then
        .finite (y.toNat >>> 63 == 1) (y.toNat % 2 ^ 52) (-1074)
      else
        .finite (y.toNat >>> 63 == 1) (2 ^ 52 + y.toNat % 2 ^ 52)
          ((((y.toNat >>> 52) % 2048 : Nat) : Int) - 1075) := by
    unfold f64Unpack
    dsimp only
    rw [h1_52]
    have hNe2047 : ((y.toNat >>> 52) % 2048 == 2047) = false := beq_false_of_ne (by omega)
    rw [hNe2047]
    simp only [Bool.false_eq_true, ↓reduceIte]
    by_cases he0 : (y.toNat >>> 52) % 2048 = 0
    · have hfnz : (y.toNat % 2 ^ 52 == 0) = false := by
        simp only [beq_eq_false_iff_ne]
        simp only [Nat.shiftRight_eq_div_pow] at he0
        omega
      simp only [he0, beq_self_eq_true, ↓reduceIte, hfnz, Bool.false_eq_true]
    · have he0f : ((y.toNat >>> 52) % 2048 == 0) = false := beq_false_of_ne he0
      simp only [he0, he0f, Bool.false_eq_true, ↓reduceIte]
  have hUnpackNeg : f64Unpack (f64Neg y) =
      if (y.toNat >>> 52) % 2048 = 0 then
        .finite (!(y.toNat >>> 63 == 1)) (y.toNat % 2 ^ 52) (-1074)
      else
        .finite (!(y.toNat >>> 63 == 1)) (2 ^ 52 + y.toNat % 2 ^ 52)
          ((((y.toNat >>> 52) % 2048 : Nat) : Int) - 1075) := by
    unfold f64Unpack
    dsimp only
    rw [h1_52, hNegParts.1, hNegParts.2.1, hNegParts.2.2]
    have hSneg : ((if y.toNat >>> 63 == 1 then 0 else 1) == 1) = !(y.toNat >>> 63 == 1) := by
      cases (y.toNat >>> 63 == 1) <;> rfl
    rw [hSneg]
    have hNe2047 : ((y.toNat >>> 52) % 2048 == 2047) = false := beq_false_of_ne (by omega)
    rw [hNe2047]
    simp only [Bool.false_eq_true, ↓reduceIte]
    by_cases he0 : (y.toNat >>> 52) % 2048 = 0
    · have hfnz : (y.toNat % 2 ^ 52 == 0) = false := by
        simp only [beq_eq_false_iff_ne]
        simp only [Nat.shiftRight_eq_div_pow] at he0
        omega
      simp only [he0, beq_self_eq_true, ↓reduceIte, hfnz, Bool.false_eq_true]
    · have he0f : ((y.toNat >>> 52) % 2048 == 0) = false := beq_false_of_ne he0
      simp only [he0, he0f, Bool.false_eq_true, ↓reduceIte]
  refine ⟨?_, ?_, ?_⟩
  · intro hLt
    unfold f64IsInt f64IsOddInt f64CeilInt?
    unfold f64FloorInt?
    rw [hUnpack, hUnpackNeg]
    by_cases he0 : (y.toNat >>> 52) % 2048 = 0
    · simp only [he0, ↓reduceIte]
      have hNegE : ¬ ((-1074 : Int) ≥ 0) := by omega
      have hPosFrac : 0 < y.toNat % 2 ^ 52 := by
        simp only [Nat.shiftRight_eq_div_pow] at he0; omega
      have hFracLt : y.toNat % 2 ^ 52 < 2 ^ 52 := Nat.mod_lt _ (by decide)
      have hLt1074 : y.toNat % 2 ^ 52 < 2 ^ 1074 :=
        Nat.lt_trans hFracLt (two_pow_lt_of_lt 52 1074 (by decide))
      have hRemNz : (y.toNat % 2 ^ 52 &&& ((1 <<< 1074) - 1) == 0) = false := by
        rw [nat_and_pow_sub_one_eq_of_lt hLt1074]
        exact beq_false_of_ne (Nat.ne_of_gt hPosFrac)
      have hQ0 : (y.toNat % 2 ^ 52) >>> 1074 = 0 := by
        rw [Nat.shiftRight_eq_div_pow]
        exact Nat.div_eq_of_lt hLt1074
      have hToNat1074 : Int.toNat 1074 = 1074 := rfl
      cases (y.toNat >>> 63 == 1) <;>
        simp only [hNegE, ↓reduceIte, Int.neg_neg, hToNat1074, hRemNz, hQ0, Bool.not_false,
          Bool.not_true, Bool.false_eq_true] <;> decide
    · simp only [he0, ↓reduceIte]
      have hNegE : ¬ ((((y.toNat >>> 52) % 2048 : Nat) : Int) - 1075 ≥ 0) := by omega
      have hshGe : 53 ≤ (-((((y.toNat >>> 52) % 2048 : Nat) : Int) - 1075)).toNat := by omega
      have hMLt : 2 ^ 52 + y.toNat % 2 ^ 52 <
          2 ^ (-((((y.toNat >>> 52) % 2048 : Nat) : Int) - 1075)).toNat := by
        have hFracLt : y.toNat % 2 ^ 52 < 2 ^ 52 := Nat.mod_lt _ (by decide)
        calc 2 ^ 52 + y.toNat % 2 ^ 52 < 2 ^ 53 := by omega
          _ ≤ 2 ^ (-((((y.toNat >>> 52) % 2048 : Nat) : Int) - 1075)).toNat :=
            Nat.pow_le_pow_right (by decide) hshGe
      have hRemNz : ((2 ^ 52 + y.toNat % 2 ^ 52) &&&
          ((1 <<< (-((((y.toNat >>> 52) % 2048 : Nat) : Int) - 1075)).toNat) - 1) == 0) = false := by
        rw [nat_and_pow_sub_one_eq_of_lt hMLt]
        exact beq_false_of_ne (Nat.ne_of_gt (Nat.add_pos_left (by decide) _))
      have hQ0 : (2 ^ 52 + y.toNat % 2 ^ 52) >>>
          (-((((y.toNat >>> 52) % 2048 : Nat) : Int) - 1075)).toNat = 0 := by
        rw [Nat.shiftRight_eq_div_pow]; exact Nat.div_eq_of_lt hMLt
      cases (y.toNat >>> 63 == 1) <;>
        simp only [hNegE, ↓reduceIte, hRemNz, hQ0, Bool.not_false, Bool.not_true,
          Bool.false_eq_true, Int.neg_neg] <;> decide
  · intro hGt
    have he0 : (y.toNat >>> 52) % 2048 ≠ 0 := by omega
    unfold f64IsInt f64IsOddInt f64CeilInt?
    unfold f64FloorInt?
    rw [hUnpack, hUnpackNeg]
    simp only [he0, ↓reduceIte]
    have hGe0 : (((y.toNat >>> 52) % 2048 : Nat) : Int) - 1075 ≥ 0 := by omega
    have hShPos : 1 ≤ ((((y.toNat >>> 52) % 2048 : Nat) : Int) - 1075).toNat := by omega
    have hEven : (2 ^ 52 + y.toNat % 2 ^ 52) <<<
        ((((y.toNat >>> 52) % 2048 : Nat) : Int) - 1075).toNat % 2 = 0 := by
      rw [Nat.shiftLeft_eq]
      have hPow : 2 ∣ 2 ^ ((((y.toNat >>> 52) % 2048 : Nat) : Int) - 1075).toNat :=
        two_dvd_two_pow hShPos
      exact Nat.mod_eq_zero_of_dvd (Nat.dvd_trans hPow (Nat.dvd_mul_left _ _))
    cases (y.toNat >>> 63 == 1)
    · simp only [hGe0, ↓reduceIte, Bool.false_eq_true, Bool.not_false, Int.neg_neg,
        beq_self_eq_true, Bool.true_and, true_and, int_mod2_bne_zero, hEven]
      rfl
    · simp only [hGe0, ↓reduceIte, Bool.not_true, Bool.false_eq_true, beq_self_eq_true,
        Bool.true_and, true_and, int_neg_mod2_bne_zero, hEven]
      rfl
  · intro hGe hLe
    have he0 : (y.toNat >>> 52) % 2048 ≠ 0 := by omega
    unfold f64IsInt f64IsOddInt f64CeilInt?
    unfold f64FloorInt?
    rw [hUnpack, hUnpackNeg]
    simp only [he0, ↓reduceIte]
    by_cases hE433 : (y.toNat >>> 52) % 2048 = 0x433
    · simp only [hE433, Nat.sub_self, BitVec.shiftLeft_zero, BitVec.sub_self, BitVec.zero_and,
        beq_self_eq_true, Bool.true_and]
      have hExp0 : ((0x433 : Nat) : Int) - 1075 = 0 := rfl
      simp only [hExp0, ge_iff_le, Int.le_refl, ↓reduceIte, Int.toNat_zero, Nat.shiftLeft_zero]
      have hBit1 : ((1#64 &&& y) != 0#64) = decide ((y.toNat % 2 ^ 52) % 2 ≠ 0) := by
        have h1 : (1#64 &&& y).toNat = y.toNat % 2 := by
          rw [BitVec.toNat_and]
          have h1n : (1#64).toNat = 1 := by decide
          rw [h1n, Nat.and_comm]
          exact Nat.and_two_pow_sub_one_eq_mod y.toNat 1
        have hEq : (y.toNat % 2 ^ 52) % 2 = y.toNat % 2 := by omega
        rw [hEq]
        by_cases hp : y.toNat % 2 = 0
        · have hz : 1#64 &&& y = 0#64 := BitVec.eq_of_toNat_eq (by simpa [h1] using hp)
          simp [hz, hp]
        · have hnz : 1#64 &&& y ≠ 0#64 := fun hc => hp (by have := congrArg BitVec.toNat hc; simpa [h1] using this)
          simp [hnz, hp]
      rw [hBit1]
      have hMod2 : (2 ^ 52 + y.toNat % 2 ^ 52) % 2 = (y.toNat % 2 ^ 52) % 2 := by omega
      cases (y.toNat >>> 63 == 1)
      · simp only [Bool.false_eq_true, ↓reduceIte, Bool.not_false, Int.neg_neg, beq_self_eq_true,
          Bool.true_and, true_and, int_mod2_bne_zero, hMod2]
      · simp only [↓reduceIte, Bool.not_true, Bool.false_eq_true, beq_self_eq_true,
          Bool.true_and, true_and, int_neg_mod2_bne_zero, hMod2]
    · have hNegE : ¬ ((((y.toNat >>> 52) % 2048 : Nat) : Int) - 1075 ≥ 0) := by omega
      have hShEq : (-((((y.toNat >>> 52) % 2048 : Nat) : Int) - 1075)).toNat =
          0x433 - (y.toNat >>> 52) % 2048 := by omega
      simp only [hNegE, ↓reduceIte, hShEq]
      generalize hsh_def : 0x433 - (y.toNat >>> 52) % 2048 = sh at hShEq ⊢
      have hshLe52 : sh ≤ 52 := by omega
      have hMaskVal : ((1#64 <<< sh) - 1#64).toNat = 2 ^ sh - 1 := by
        rw [BitVec.toNat_sub, BitVec.toNat_shiftLeft, Nat.shiftLeft_eq]
        have h1 : (1#64).toNat = 1 := by decide
        have h2 : 2 ^ sh < 2 ^ 64 := Nat.pow_lt_pow_right (by decide) (by omega)
        have h3 : 1 ≤ 2 ^ sh := Nat.one_le_two_pow
        rw [h1, Nat.one_mul, Nat.mod_eq_of_lt h2]; omega
      have hBitVal : (1#64 <<< sh).toNat = 2 ^ sh := by
        rw [BitVec.toNat_shiftLeft, Nat.shiftLeft_eq]
        have h1 : (1#64).toNat = 1 := by decide
        have h2 : 2 ^ sh < 2 ^ 64 := Nat.pow_lt_pow_right (by decide) (by omega)
        rw [h1, Nat.one_mul, Nat.mod_eq_of_lt h2]
      have hMaskAnd : (((1#64 <<< sh) - 1#64) &&& y == 0#64) =
          (((2 ^ 52 + y.toNat % 2 ^ 52) &&& ((1 <<< sh) - 1)) == 0) := by
        have hL : (((1#64 <<< sh) - 1#64) &&& y).toNat = y.toNat % 2 ^ sh := by
          rw [BitVec.toNat_and, hMaskVal, Nat.and_comm]
          exact Nat.and_two_pow_sub_one_eq_mod y.toNat sh
        have hR : (2 ^ 52 + y.toNat % 2 ^ 52) &&& ((1 <<< sh) - 1) = y.toNat % 2 ^ sh := by
          rw [Nat.shiftLeft_eq, Nat.one_mul, Nat.and_two_pow_sub_one_eq_mod]
          have hDiv : 2 ^ sh ∣ 2 ^ 52 := Nat.pow_dvd_pow 2 hshLe52
          rw [Nat.add_mod, Nat.mod_eq_zero_of_dvd hDiv, Nat.zero_add, Nat.mod_mod,
            Nat.mod_mod_of_dvd y.toNat hDiv]
        rw [hR]
        by_cases h0 : y.toNat % 2 ^ sh = 0
        · have hz : ((1#64 <<< sh) - 1#64) &&& y = 0#64 := BitVec.eq_of_toNat_eq (by simpa [hL] using h0)
          rw [hz, h0]; rfl
        · have hnz : ((1#64 <<< sh) - 1#64) &&& y ≠ 0#64 := fun hc => h0 (by have := congrArg BitVec.toNat hc; simpa [hL] using this)
          rw [beq_false_of_ne hnz, beq_false_of_ne h0]
      have hBitAnd : (((1#64 <<< sh) &&& y) != 0#64) =
          decide (((2 ^ 52 + y.toNat % 2 ^ 52) >>> sh) % 2 ≠ 0) := by
        have hL : ((1#64 <<< sh) &&& y).toNat = (if y.toNat.testBit sh then 2 ^ sh else 0) := by
          rw [BitVec.toNat_and, hBitVal, Nat.and_comm, nat_and_two_pow]
        have hTest : ((2 ^ 52 + y.toNat % 2 ^ 52) >>> sh) % 2 = if y.toNat.testBit sh then 1 else 0 := by
          rw [Nat.shiftRight_eq_div_pow]
          by_cases h52 : sh = 52
          · subst h52
            have hFracLt : y.toNat % 2 ^ 52 < 2 ^ 52 := Nat.mod_lt _ (by decide)
            have hQ : (2 ^ 52 + y.toNat % 2 ^ 52) / 2 ^ 52 = 1 := by omega
            have hT : y.toNat.testBit 52 = true := by
              have he1023 : (y.toNat / 2 ^ 52) % 2048 = 1023 := by
                simp only [Nat.shiftRight_eq_div_pow] at hsh_def; omega
              simp only [Nat.testBit, Nat.shiftRight_eq_div_pow, Nat.one_and_eq_mod_two, bne_iff_ne, ne_eq]
              omega
            simp [hQ, hT]
          · have hShLt52 : sh < 52 := by omega
            have hDiv : 2 ^ sh ∣ 2 ^ 52 := Nat.pow_dvd_pow 2 hshLe52
            have hEven : (2 ^ 52 / 2 ^ sh) % 2 = 0 := by
              have hSplit : 2 ^ 52 = 2 ^ sh * 2 ^ (52 - sh) := two_pow_split 52 sh (52 - sh) (by omega)
              rw [hSplit, Nat.mul_div_cancel_left _ (Nat.two_pow_pos sh)]
              exact Nat.mod_eq_zero_of_dvd (two_dvd_two_pow (by omega))
            have hQ : (2 ^ 52 + y.toNat % 2 ^ 52) / 2 ^ sh = 2 ^ 52 / 2 ^ sh + (y.toNat % 2 ^ 52) / 2 ^ sh := by
              rw [nat_add_div_of_dvd_left (Nat.two_pow_pos sh) hDiv]
            rw [hQ, Nat.add_mod, hEven, Nat.zero_add, Nat.mod_mod]
            have hBit : ((y.toNat % 2 ^ 52) / 2 ^ sh) % 2 = (y.toNat / 2 ^ sh) % 2 := by
              have h1 : (y.toNat % 2 ^ 52).testBit sh = y.toNat.testBit sh := by
                rw [Nat.testBit_mod_two_pow]; simp [hShLt52]
              simp only [Nat.testBit, Nat.shiftRight_eq_div_pow, Nat.one_and_eq_mod_two] at h1
              have hlt1 : (y.toNat % 2 ^ 52 / 2 ^ sh) % 2 < 2 := Nat.mod_lt _ (by decide)
              have hlt2 : (y.toNat / 2 ^ sh) % 2 < 2 := Nat.mod_lt _ (by decide)
              by_cases hA : (y.toNat % 2 ^ 52 / 2 ^ sh) % 2 = 0 <;>
                by_cases hB : (y.toNat / 2 ^ sh) % 2 = 0
              · omega
              · have h1' : (0 != 0) = ((y.toNat / 2 ^ sh) % 2 != 0) := by simpa [hA] using h1
                have h2 : (y.toNat / 2 ^ sh) % 2 = 1 := by omega
                rw [h2] at h1'; cases h1'
              · have h1' : ((y.toNat % 2 ^ 52 / 2 ^ sh) % 2 != 0) = (0 != 0) := by simpa [hB] using h1
                have h2 : (y.toNat % 2 ^ 52 / 2 ^ sh) % 2 = 1 := by omega
                rw [h2] at h1'; cases h1'
              · omega
            rw [hBit]
            simp only [Nat.testBit, Nat.shiftRight_eq_div_pow, Nat.one_and_eq_mod_two]
            have hlt2 : (y.toNat / 2 ^ sh) % 2 < 2 := Nat.mod_lt _ (by decide)
            by_cases hB : (y.toNat / 2 ^ sh) % 2 = 0
            · simp [hB]
            · have h1 : (y.toNat / 2 ^ sh) % 2 = 1 := by omega
              simp [h1]
        rw [hTest]
        by_cases ht : y.toNat.testBit sh
        · have hnz : (1#64 <<< sh) &&& y ≠ 0#64 := by
            intro hc; have := congrArg BitVec.toNat hc
            have hPos := Nat.two_pow_pos sh
            simp only [hL, ht, ↓reduceIte, BitVec.toNat_ofNat] at this
            omega
          simp [hnz, ht]
        · have hz : (1#64 <<< sh) &&& y = 0#64 := by
            apply BitVec.eq_of_toNat_eq; simp [hL, ht]
          simp [hz, ht]
      rw [hMaskAnd, hBitAnd]
      cases hrem : ((2 ^ 52 + y.toNat % 2 ^ 52) &&& ((1 <<< sh) - 1) == 0)
      · cases (y.toNat >>> 63 == 1) <;>
          simp only [Bool.false_eq_true, ↓reduceIte, Bool.not_false, Bool.not_true,
            Bool.false_and, Int.neg_neg]
        · have hNe : (Int.ofNat ((2 ^ 52 + y.toNat % 2 ^ 52) >>> sh) ==
              Int.ofNat ((2 ^ 52 + y.toNat % 2 ^ 52) >>> sh + 1)) = false :=
            beq_false_of_ne (fun hc => by injection hc with h; omega)
          rw [hNe]; exact ⟨rfl, rfl⟩
        · have hNe : (-Int.ofNat ((2 ^ 52 + y.toNat % 2 ^ 52) >>> sh + 1) ==
              -Int.ofNat ((2 ^ 52 + y.toNat % 2 ^ 52) >>> sh)) = false :=
            beq_false_of_ne (fun hc => by
              have h := Int.neg_inj.mp hc; injection h with h'; omega)
          rw [hNe]; exact ⟨rfl, rfl⟩
      · cases (y.toNat >>> 63 == 1) <;>
          simp only [↓reduceIte, Bool.not_false, Bool.not_true, Bool.false_eq_true,
            Int.neg_neg, beq_self_eq_true, Bool.true_and, true_and,
            int_mod2_bne_zero, int_neg_mod2_bne_zero]

/-! ## 4. Core `SCVTF` / `FMA` / `Fast2Sum` Lemmas -/

private theorem nat_or_disjoint_of_mul {a b k : Nat} (hb : b < 2 ^ k) :
    (a * 2 ^ k) ||| b = a * 2 ^ k + b := by
  have hL : (a * 2 ^ k) = a <<< k := by rw [Nat.shiftLeft_eq]
  rw [hL]
  apply Nat.eq_of_testBit_eq; intro j
  rw [Nat.testBit_or, Nat.testBit_shiftLeft]
  by_cases hjk : j < k
  · have hGe : ¬ (k ≤ j) := by omega
    simp only [hGe]
    have hBit : (a <<< k + b).testBit j = b.testBit j := by
      rw [Nat.shiftLeft_eq]
      simp only [Nat.testBit, Nat.shiftRight_eq_div_pow]
      have hPow : 2 ^ k = 2 ^ j * 2 ^ (k - j) := by
        rw [← Nat.pow_add]; congr 1; omega
      have hSub : 1 ≤ k - j := by omega
      have h2Div : 2 ∣ 2 ^ (k - j) := by
        have h1 : k - j = (k - j - 1) + 1 := by omega
        rw [h1, Nat.pow_succ]; exact ⟨2 ^ (k - j - 1), by omega⟩
      have hDivA : (a * 2 ^ k + b) / 2 ^ j = a * 2 ^ (k - j) + b / 2 ^ j := by
        have hMul : a * 2 ^ k = (a * 2 ^ (k - j)) * 2 ^ j := by
          rw [hPow, Nat.mul_comm (2 ^ j) (2 ^ (k - j)), ← Nat.mul_assoc]
        rw [hMul, nat_add_div_of_dvd_left (Nat.two_pow_pos j) ⟨a * 2 ^ (k - j), Nat.mul_comm _ _⟩,
          Nat.mul_div_cancel _ (Nat.two_pow_pos j)]
      rw [hDivA]
      rcases h2Div with ⟨q, hq⟩
      rw [hq, ← Nat.mul_assoc]
      have hMod : (a * 2 * q + b / 2 ^ j) % 2 = (b / 2 ^ j) % 2 := by
        have : a * 2 * q = 2 * (a * q) := by
          rw [Nat.mul_comm a 2, Nat.mul_assoc]
        omega
      rw [Nat.and_comm 1, Nat.and_comm 1, Nat.and_one_is_mod, Nat.and_one_is_mod, hMod]
    exact hBit.symm
  · have hGe : k ≤ j := by omega
    have hBj : b.testBit j = false := Nat.testBit_lt_two_pow (Nat.lt_of_lt_of_le hb (Nat.pow_le_pow_right (by decide) hGe))
    simp only [hGe, decide_true, Bool.true_and, hBj, Bool.or_false]
    have hBit : (a <<< k + b).testBit j = a.testBit (j - k) := by
      rw [Nat.shiftLeft_eq]
      simp only [Nat.testBit, Nat.shiftRight_eq_div_pow]
      have hPow : 2 ^ j = 2 ^ k * 2 ^ (j - k) := by
        rw [← Nat.pow_add]; congr 1; omega
      have hDiv1 : (a * 2 ^ k + b) / 2 ^ k = a := by
        rw [nat_add_div_of_dvd_left (Nat.two_pow_pos k) ⟨a, Nat.mul_comm _ _⟩,
          Nat.mul_div_cancel _ (Nat.two_pow_pos k), Nat.div_eq_of_lt hb, Nat.add_zero]
      rw [hPow, ← Nat.div_div_eq_div_mul, hDiv1]
    exact hBit.symm

private theorem packNat64_toNat (sign : Bool) (biasedExp frac : Nat)
    (he : biasedExp < 2048) (hf : frac < 2 ^ 52) :
    (BitVec.ofNat 64 (AsmCore.fpFormat64.packNat sign biasedExp frac)).toNat =
      (if sign then 2 ^ 63 else 0) + biasedExp * 2 ^ 52 + frac := by
  have hPack : AsmCore.fpFormat64.packNat sign biasedExp frac =
      ((if sign then 2 ^ 63 else 0) ||| (biasedExp % 2048) <<< 52) ||| (frac % 2 ^ 52) := by
    unfold AsmCore.FpFormat.packNat AsmCore.fpFormat64; rfl
  rw [BitVec.toNat_ofNat, hPack, Nat.mod_eq_of_lt he, Nat.mod_eq_of_lt hf]
  have hShift : biasedExp <<< 52 = biasedExp * 2 ^ 52 := Nat.shiftLeft_eq _ _
  rw [hShift]
  have h1 : (if sign then 2 ^ 63 else 0) ||| (biasedExp * 2 ^ 52) =
      (if sign then 2 ^ 63 else 0) + biasedExp * 2 ^ 52 := by
    cases sign
    · simp
    · simp only [↓reduceIte]
      have hLt : biasedExp * 2 ^ 52 < 2 ^ 63 := by omega
      have hEq : (2 ^ 63 : Nat) = 1 * 2 ^ 63 := by omega
      rw [hEq, nat_or_disjoint_of_mul hLt]
  rw [h1]
  have h2 : ((if sign then 2 ^ 63 else 0) + biasedExp * 2 ^ 52) =
      ((if sign then 2 ^ 11 else 0) + biasedExp) * 2 ^ 52 := by
    cases sign <;> simp <;> omega
  rw [h2, nat_or_disjoint_of_mul hf, ← h2]
  have hLt64 : (if sign then 2 ^ 63 else 0) + biasedExp * 2 ^ 52 + frac < 2 ^ 64 := by
    cases sign <;> simp <;> omega
  exact Nat.mod_eq_of_lt hLt64

private theorem packNat64_finite_val (sign : Bool) (biasedExp frac : Nat)
    (he : biasedExp < 2047) (hf : frac < 2 ^ 52) :
    let x := BitVec.ofNat 64 (AsmCore.fpFormat64.packNat sign biasedExp frac)
    f64IsFinite x ∧
    f64Val x =
      let mag := if biasedExp = 0 then frac else (2 ^ 52 + frac) * 2 ^ (biasedExp - 1)
      if sign then -Int.ofNat mag else Int.ofNat mag := by
  dsimp only
  have hToNat := packNat64_toNat sign biasedExp frac (by omega) hf
  have hFin : f64IsFinite (BitVec.ofNat 64 (AsmCore.fpFormat64.packNat sign biasedExp frac)) := by
    unfold f64IsFinite f64Abs f64PosInf
    rw [BitVec.lt_def, BitVec.toNat_and, hToNat]
    have hMask : (0x7fff_ffff_ffff_ffff#64).toNat = 2 ^ 63 - 1 := by decide
    have hInf : (0x7ff0_0000_0000_0000#64).toNat = 2047 * 2 ^ 52 := by decide
    rw [hMask, hInf, Nat.and_two_pow_sub_one_eq_mod]
    cases sign <;> simp <;> omega
  refine ⟨hFin, ?_⟩
  have hParts := f64Val_eq_parts hFin
  dsimp only at hParts
  have hExp : (BitVec.ofNat 64 (AsmCore.fpFormat64.packNat sign biasedExp frac)).toNat / 2 ^ 52 % 2 ^ 11 =
      biasedExp := by
    rw [hToNat]; cases sign <;> simp <;> omega
  have hFrac : (BitVec.ofNat 64 (AsmCore.fpFormat64.packNat sign biasedExp frac)).toNat % 2 ^ 52 = frac := by
    rw [hToNat]; cases sign <;> simp <;> omega
  have hSign : f64Sign (BitVec.ofNat 64 (AsmCore.fpFormat64.packNat sign biasedExp frac)) = sign := by
    unfold f64Sign
    rw [BitVec.getLsbD, hToNat]
    cases sign
    · simp only [Bool.false_eq_true, ↓reduceIte, Nat.zero_add]
      exact Nat.testBit_lt_two_pow (by omega)
    · simp only [↓reduceIte, Nat.testBit, Nat.shiftRight_eq_div_pow]
      have hDiv : (2 ^ 63 + biasedExp * 2 ^ 52 + frac) / 2 ^ 63 = 1 := by omega
      rw [hDiv]; decide
  rw [hParts, hExp, hFrac, hSign]

private theorem packZero64_finite_val (sign : Bool) :
    let x := BitVec.ofNat 64 (AsmCore.fpFormat64.packZero sign)
    f64IsFinite x ∧ f64Val x = 0 := by
  have h := packNat64_finite_val sign 0 0 (by decide) (by decide)
  dsimp only at h ⊢
  unfold AsmCore.FpFormat.packZero
  refine ⟨h.1, ?_⟩
  rw [h.2]; cases sign <;> rfl

private theorem nat_log2_bounds {n : Nat} (hn : 0 < n) :
    2 ^ (Nat.log2 n) ≤ n ∧ n < 2 ^ (Nat.log2 n + 1) := by
  refine ⟨Nat.log2_self_le (Nat.ne_of_gt hn), Nat.lt_log2_self⟩

private theorem nat_log2_mono {a b : Nat} (h : a ≤ b) : Nat.log2 a ≤ Nat.log2 b := by
  by_cases ha0 : a = 0
  · subst ha0; exact Nat.zero_le _
  · have hPosA := Nat.pos_of_ne_zero ha0
    have hPosB : 0 < b := Nat.lt_of_lt_of_le hPosA h
    have hLA := nat_log2_bounds hPosA
    have hLB := nat_log2_bounds hPosB
    exact Nat.le_of_not_lt fun hGt => by
      have hPow := Nat.pow_le_pow_right (by decide : 1 ≤ 2) (by omega : Nat.log2 b + 1 ≤ Nat.log2 a)
      omega

private theorem pow2_mul_pow2_int {a b : Int} (ha : 0 ≤ a) (hb : 0 ≤ b) :
    2 ^ a.toNat * 2 ^ b.toNat = 2 ^ (a + b).toNat := by
  rw [← Nat.pow_add]; congr 1; omega

/-- `SCVTF d, w` is exact for signed 32-bit integers with `|w| ≤ 2048`. -/
theorem evalIntToFp64_32_exact {w : BitVec 32} (hB : w.toInt.natAbs ≤ 2048) :
    let r := Arm64.evalIntToFp64_32 false w
    f64IsFinite r ∧ f64Val r = w.toInt * Int.ofNat (2 ^ 1074) := by
  dsimp only
  unfold Arm64.evalIntToFp64_32 Arm64.evalFixedToFp64_32 Arm64.fixedToFp
  by_cases hw0 : w = 0#32
  · subst hw0
    have hP := packZero64_finite_val false
    dsimp only at hP
    have hBeq : (0#32 == 0#32) = true := rfl
    simp only [hBeq, ↓reduceIte]
    refine ⟨hP.1, ?_⟩
    change f64Val (BitVec.ofNat 64 (AsmCore.fpFormat64.packZero false)) = _
    rw [hP.2]
    have hZ : (0#32).toInt = 0 := rfl
    rw [hZ, Int.zero_mul]
  · have hBeq : (w == 0#32) = false := beq_false_of_ne hw0
    simp only [hBeq, Bool.not_false, Bool.true_and]
    let sign := w.msb
    let mag := if sign then (0#32 - w).toNat else w.toNat
    have hMagEq : mag = w.toInt.natAbs := by
      simp only [mag, sign, BitVec.toInt, BitVec.msb_eq_decide]
      by_cases hlt : 2 ^ 31 ≤ w.toNat
      · have hMsb : decide (2 ^ 31 ≤ w.toNat) = true := decide_eq_true hlt
        have hSub : (0#32 - w).toNat = 2 ^ 32 - w.toNat := by
          rw [BitVec.toNat_sub]; simp only [BitVec.toNat_ofNat]
          have hWpos : 0 < w.toNat := by omega
          have hWlt : w.toNat < 2 ^ 32 := w.isLt
          omega
        have h2 : ¬ (2 * w.toNat < 2 ^ 32) := by omega
        have hWlt : w.toNat < 2 ^ 32 := w.isLt
        simp only [hMsb, hSub, h2, ↓reduceIte]
        omega
      · have hMsb : decide (2 ^ 31 ≤ w.toNat) = false := decide_eq_false hlt
        have h2 : 2 * w.toNat < 2 ^ 32 := by omega
        simp [hMsb, h2]
    have hToInt : w.toInt = if sign then -Int.ofNat mag else Int.ofNat mag := by
      have h31 : 32 - 1 = 31 := rfl
      simp only [sign, mag, BitVec.toInt, BitVec.msb_eq_decide, h31]
      by_cases hlt : 2 ^ 31 ≤ w.toNat
      · have hMsb : decide (2 ^ 31 ≤ w.toNat) = true := decide_eq_true hlt
        have hSub : (0#32 - w).toNat = 2 ^ 32 - w.toNat := by
          rw [BitVec.toNat_sub]; simp only [BitVec.toNat_ofNat]
          have hWpos : 0 < w.toNat := by omega
          have hWlt : w.toNat < 2 ^ 32 := w.isLt
          omega
        have h2 : ¬ (2 * w.toNat < 2 ^ 32) := by omega
        have hWlt : w.toNat < 2 ^ 32 := w.isLt
        simp only [hMsb, h2, hSub, ↓reduceIte, Int.ofNat_eq_natCast]; omega
      · have hMsb : decide (2 ^ 31 ≤ w.toNat) = false := decide_eq_false hlt
        have h2 : 2 * w.toNat < 2 ^ 32 := by omega
        simp only [hMsb, h2, ↓reduceIte, Bool.false_eq_true, Int.ofNat_eq_natCast]
    have hMagPos : 0 < mag := by
      rw [hMagEq]
      exact Nat.pos_of_ne_zero fun h0 => by
        have hW0 : w.toInt = 0 := by omega
        apply hw0; apply BitVec.eq_of_toInt_eq; simpa using hW0
    have hMagLe : mag ≤ 2048 := by omega
    have hLog := nat_log2_bounds hMagPos
    have hLogLe : Nat.log2 mag ≤ 11 := by
      exact Nat.le_of_not_lt fun hGt => by
        have h12 : 12 ≤ Nat.log2 mag := by omega
        have hPow := Nat.pow_le_pow_right (by decide : 1 ≤ 2) h12
        omega
    change let r := BitVec.ofNat 64 (Arm64.roundDyadic Arm64.fpFormat64 .RNE sign mag (-Int.ofNat 0) false).1
      f64IsFinite r ∧ f64Val r = w.toInt * Int.ofNat (2 ^ 1074)
    dsimp only
    unfold Arm64.roundDyadic
    have hMagNz : (mag == 0) = false := beq_false_of_ne (Nat.ne_of_gt hMagPos)
    simp only [hMagNz, Bool.false_and, Bool.false_eq_true, ↓reduceIte]
    have hFrac : AsmCore.fpFormat64.fracBits = 52 := by decide
    have hMinE : AsmCore.fpFormat64.minExp2 = -1074 := by decide
    have hMaxE : AsmCore.fpFormat64.maxExp2 = 971 := by decide
    simp only [hFrac, hMinE, hMaxE]
    have hNotTiny : ¬ (-Int.ofNat 0 + Int.ofNat (Nat.log2 mag + 1) - Int.ofNat (52 + 1) < -1074) := by
      simp only [Int.ofNat_eq_natCast]; omega
    have hShiftGe : (-Int.ofNat 0 - (-Int.ofNat 0 + Int.ofNat (Nat.log2 mag + 1) - Int.ofNat (52 + 1))) ≥ 0 := by
      simp only [Int.ofNat_eq_natCast]; omega
    have hShiftNat : (-Int.ofNat 0 - (-Int.ofNat 0 + Int.ofNat (Nat.log2 mag + 1) - Int.ofNat (52 + 1))).toNat =
        52 - Nat.log2 mag := by simp only [Int.ofNat_eq_natCast]; omega
    simp only [hNotTiny, decide_false, Bool.false_eq_true, ↓reduceIte, hShiftGe, hShiftNat,
      Bool.or_self, Arm64.fpRoundIncrement, Bool.false_and]
    have hQlt : mag <<< (52 - Nat.log2 mag) < 1 <<< (52 + 1) := by
      rw [Nat.shiftLeft_eq, Nat.shiftLeft_eq]
      have hExp : (Nat.log2 mag + 1) + (52 - Nat.log2 mag) = 52 + 1 := by omega
      calc mag * 2 ^ (52 - Nat.log2 mag)
          < 2 ^ (Nat.log2 mag + 1) * 2 ^ (52 - Nat.log2 mag) :=
            Nat.mul_lt_mul_of_pos_right hLog.2 (Nat.two_pow_pos _)
        _ = 1 * 2 ^ (52 + 1) := by
            rw [Nat.one_mul, ← Nat.pow_add 2 (Nat.log2 mag + 1) (52 - Nat.log2 mag), hExp]
    have hQge : 1 <<< 52 ≤ mag <<< (52 - Nat.log2 mag) := by
      rw [Nat.shiftLeft_eq, Nat.shiftLeft_eq]
      have hExp : Nat.log2 mag + (52 - Nat.log2 mag) = 52 := by omega
      calc 1 * 2 ^ 52 = 2 ^ (Nat.log2 mag) * 2 ^ (52 - Nat.log2 mag) := by
            rw [Nat.one_mul, ← Nat.pow_add 2 (Nat.log2 mag) (52 - Nat.log2 mag), hExp]
        _ ≤ mag * 2 ^ (52 - Nat.log2 mag) :=
            Nat.mul_le_mul_right _ hLog.1
    have hNotCarry : ¬ (mag <<< (52 - Nat.log2 mag) ≥ 1 <<< (52 + 1)) := by omega
    have hNotOvf : ¬ (-Int.ofNat 0 + Int.ofNat (Nat.log2 mag + 1) - Int.ofNat (52 + 1) > 971) := by
      simp only [Int.ofNat_eq_natCast]; omega
    have hNotSub : ¬ (mag <<< (52 - Nat.log2 mag) < 1 <<< 52) := by omega
    simp only [hNotCarry, hNotOvf, hNotSub, ↓reduceIte]
    let be := (-Int.ofNat 0 + Int.ofNat (Nat.log2 mag + 1) - Int.ofNat (52 + 1) - -1074 + 1).toNat
    have hBeEq : be = 1023 + Nat.log2 mag := by dsimp only [be]; simp only [Int.ofNat_eq_natCast]; omega
    have hFracLt : mag <<< (52 - Nat.log2 mag) - 1 <<< 52 < 2 ^ 52 := by
      have h1 : 1 <<< 52 = 2 ^ 52 := by decide
      have h2 : 1 <<< (52 + 1) = 2 ^ 53 := by decide
      omega
    have hP := packNat64_finite_val sign be (mag <<< (52 - Nat.log2 mag) - 1 <<< 52)
      (by omega) hFracLt
    dsimp only at hP
    refine ⟨hP.1, ?_⟩
    rw [hP.2, hToInt, hBeEq]
    have hBeNz : 1023 + Nat.log2 mag ≠ 0 := by omega
    have hAddFrac : 2 ^ 52 + (mag <<< (52 - Nat.log2 mag) - 1 <<< 52) =
        mag * 2 ^ (52 - Nat.log2 mag) := by
      have h1 : 1 <<< 52 = 2 ^ 52 := by decide
      rw [Nat.shiftLeft_eq] at hQge ⊢
      omega
    simp only [hBeNz, ↓reduceIte, hAddFrac]
    have hMulPow : mag * 2 ^ (52 - Nat.log2 mag) * 2 ^ (1023 + Nat.log2 mag - 1) =
        mag * 2 ^ 1074 := by
      have hAdd : (52 - Nat.log2 mag) + (1023 + Nat.log2 mag - 1) = 1074 := by omega
      rw [Nat.mul_assoc, ← Nat.pow_add 2 (52 - Nat.log2 mag) (1023 + Nat.log2 mag - 1), hAdd]
    rw [hMulPow]
    cases sign
    · simp only [Bool.false_eq_true, ↓reduceIte]; rfl
    · simp only [↓reduceIte, Int.neg_mul]; rfl

/-- Error bound for `roundDyadic fpFormat64 .RNE` on any positive dyadic `(sig + δ) * 2^exp2`
    with `exp2 ≥ -2148` and `exp2 + log2 sig + 1 ≤ 999` (no overflow). -/
private theorem roundDyadic_f64_err {sign : Bool} {sig : Nat} {exp2 : Int} {stickyIn : Bool}
    {delta : Nat}
    (hSigPos : 0 < sig) (hExpLo : -2148 ≤ exp2)
    (hExpHi : exp2 + Int.ofNat (Nat.log2 sig + 1) ≤ 999)
    (hStickyBits : stickyIn = true → 54 ≤ Nat.log2 sig + 1)
    (hDelta : if stickyIn then delta < 2 ^ (exp2 + 2148).toNat else delta = 0) :
    let r := BitVec.ofNat 64 (Arm64.roundDyadic Arm64.fpFormat64 .RNE sign sig exp2 stickyIn).1
    let mag2148 : Nat := sig * 2 ^ (exp2 + 2148).toNat + delta
    let exact2148 : Int := if sign then -Int.ofNat mag2148 else Int.ofNat mag2148
    f64IsFinite r ∧
    2 ^ 52 * (Int.ofNat (2 ^ 1074) * f64Val r - exact2148).natAbs ≤
      mag2148 + 2 ^ 52 * 2 ^ 1074 := by
  dsimp only
  have hLog := nat_log2_bounds hSigPos
  let bits := Nat.log2 sig + 1
  let exp2Norm : Int := exp2 + Int.ofNat bits - 53
  let isTiny : Bool := decide (exp2Norm < -1074)
  let ulpExp2 : Int := if isTiny then -1074 else exp2Norm
  let shift : Int := exp2 - ulpExp2
  have hUlpGe : -1074 ≤ ulpExp2 := by
    dsimp only [ulpExp2, isTiny, exp2Norm, bits]
    by_cases ht : exp2 + Int.ofNat (Nat.log2 sig + 1) - 53 < -1074 <;>
      simp only [ht, decide_true, decide_false, ↓reduceIte, Bool.false_eq_true] <;>
      simp only [Int.ofNat_eq_natCast] at ht hExpHi ⊢ <;> omega
  have hUlpLe : ulpExp2 ≤ 946 := by
    dsimp only [ulpExp2, isTiny, exp2Norm, bits]
    by_cases ht : exp2 + Int.ofNat (Nat.log2 sig + 1) - 53 < -1074 <;>
      simp only [ht, decide_true, decide_false, ↓reduceIte, Bool.false_eq_true] <;>
      simp only [Int.ofNat_eq_natCast] at ht hExpHi ⊢ <;> omega
  have hUlpPow : 2 ^ (ulpExp2 + 2148).toNat = 2 ^ 1074 * 2 ^ (ulpExp2 + 1074).toNat := by
    have hAdd : (ulpExp2 + 2148).toNat = 1074 + (ulpExp2 + 1074).toNat := by omega
    rw [hAdd, Nat.pow_add]
  -- Helper: connect `(q, ulpExp2)` to `r` after possible carry
  have hRoundStep : ∀ (quot : Nat) (roundBit stickyBit : Bool),
      quot < 2 ^ 53 → (isTiny = false → 2 ^ 52 ≤ quot) →
      (let inc := Arm64.fpRoundIncrement sign .RNE ((quot &&& 1) != 0) roundBit stickyBit
       let qRounded := if inc then quot + 1 else quot
       let r :=
         let (qFinal, ulpExp2Final) : Nat × Int :=
           if qRounded ≥ 1 <<< (52 + 1) then (qRounded >>> 1, ulpExp2 + 1) else (qRounded, ulpExp2)
         if qFinal < 1 <<< 52 then
           BitVec.ofNat 64 (AsmCore.fpFormat64.packNat sign 0 qFinal)
         else
           BitVec.ofNat 64 (AsmCore.fpFormat64.packNat sign
             (ulpExp2Final - -1074 + 1).toNat (qFinal - 1 <<< 52))
       f64IsFinite r ∧
       f64Val r * Int.ofNat (2 ^ 1074) =
         if sign then -Int.ofNat (qRounded * 2 ^ (ulpExp2 + 2148).toNat)
         else Int.ofNat (qRounded * 2 ^ (ulpExp2 + 2148).toNat)) := by
    intro quot roundBit stickyBit hQLt hQGe
    dsimp only
    let inc := Arm64.fpRoundIncrement sign .RNE ((quot &&& 1) != 0) roundBit stickyBit
    let qRounded := if inc then quot + 1 else quot
    have hQRLe : qRounded ≤ 2 ^ 53 := by
      dsimp only [qRounded]; cases inc <;> simp <;> omega
    have hQRGe : quot ≤ qRounded := by
      dsimp only [qRounded]; cases inc <;> simp <;> omega
    have h152 : 1 <<< 52 = 2 ^ 52 := by decide
    have h153 : 1 <<< (52 + 1) = 2 ^ 53 := by decide
    let p := if qRounded ≥ 1 <<< (52 + 1) then (qRounded >>> 1, ulpExp2 + 1) else (qRounded, ulpExp2)
    have hCarry : p.1 < 2 ^ 53 ∧ -1074 ≤ p.2 ∧ p.2 ≤ 947 ∧
        (p.1 < 2 ^ 52 → p.2 = -1074) ∧
        p.1 * 2 ^ (p.2 + 1074).toNat * 2 ^ 1074 = qRounded * 2 ^ (ulpExp2 + 2148).toNat := by
      by_cases hc : qRounded ≥ 1 <<< (52 + 1)
      · have hp : p = (qRounded >>> 1, ulpExp2 + 1) := by dsimp only [p]; simp only [hc, ↓reduceIte]
        rw [hp]
        have hQEq : qRounded = 2 ^ 53 := by omega
        have hShift1 : qRounded >>> 1 = 2 ^ 52 := by rw [hQEq]; decide
        refine ⟨by omega, by omega, by omega, fun h => by omega, ?_⟩
        rw [hShift1, hQEq, Nat.mul_assoc]
        have hAdd1 : (ulpExp2 + 1 + 1074).toNat + 1074 = 1 + (ulpExp2 + 2148).toNat := by omega
        have h53 : 2 ^ 52 * 2 ^ 1 = 2 ^ 53 := by decide
        rw [← Nat.pow_add 2 (ulpExp2 + 1 + 1074).toNat 1074, hAdd1,
          Nat.pow_add 2 1 (ulpExp2 + 2148).toNat, ← Nat.mul_assoc, h53]
      · have hp : p = (qRounded, ulpExp2) := by dsimp only [p]; simp only [hc, ↓reduceIte]
        rw [hp]
        refine ⟨by omega, hUlpGe, by omega, ?_, ?_⟩
        · intro hLt52
          cases ht : isTiny
          · have := hQGe ht; omega
          · dsimp only [ulpExp2]; simp only [ht, ↓reduceIte]
        · have hAdd : (ulpExp2 + 1074).toNat + 1074 = (ulpExp2 + 2148).toNat := by omega
          rw [Nat.mul_assoc, ← Nat.pow_add 2 (ulpExp2 + 1074).toNat 1074, hAdd]
    by_cases hSub : p.1 < 1 <<< 52
    · have hIte : (if p.1 < 1 <<< 52 then BitVec.ofNat 64 (AsmCore.fpFormat64.packNat sign 0 p.1)
          else BitVec.ofNat 64 (AsmCore.fpFormat64.packNat sign (p.2 - -1074 + 1).toNat (p.1 - 1 <<< 52))) =
          BitVec.ofNat 64 (AsmCore.fpFormat64.packNat sign 0 p.1) := by simp only [hSub, ↓reduceIte]
      change f64IsFinite (if p.1 < 1 <<< 52 then _ else _) ∧ _
      rw [hIte]
      have hP := packNat64_finite_val sign 0 p.1 (by decide) (by omega)
      dsimp only at hP
      refine ⟨hP.1, ?_⟩
      rw [hP.2]
      have hU : p.2 = -1074 := hCarry.2.2.2.1 (by omega)
      have hValMul : p.1 * 2 ^ 1074 = qRounded * 2 ^ (ulpExp2 + 2148).toNat := by
        have hEq := hCarry.2.2.2.2
        rw [hU] at hEq
        have hZ : ((-1074 : Int) + 1074).toNat = 0 := rfl
        rw [hZ, Nat.pow_zero, Nat.mul_one] at hEq
        exact hEq
      cases sign
      · simp only [↓reduceIte, Bool.false_eq_true]
        have hM : Int.ofNat p.1 * Int.ofNat (2 ^ 1074) = Int.ofNat (p.1 * 2 ^ 1074) := rfl
        rw [hM, hValMul]
      · simp only [↓reduceIte]
        have hM : -Int.ofNat p.1 * Int.ofNat (2 ^ 1074) = -Int.ofNat (p.1 * 2 ^ 1074) := by
          rw [Int.neg_mul]; rfl
        rw [hM, hValMul]
    · have hIte : (if p.1 < 1 <<< 52 then BitVec.ofNat 64 (AsmCore.fpFormat64.packNat sign 0 p.1)
          else BitVec.ofNat 64 (AsmCore.fpFormat64.packNat sign (p.2 - -1074 + 1).toNat (p.1 - 1 <<< 52))) =
          BitVec.ofNat 64 (AsmCore.fpFormat64.packNat sign (p.2 - -1074 + 1).toNat (p.1 - 1 <<< 52)) := by
        simp only [hSub, ↓reduceIte]
      change f64IsFinite (if p.1 < 1 <<< 52 then _ else _) ∧ _
      rw [hIte]
      let be := (p.2 - -1074 + 1).toNat
      have hBePos : 1 ≤ be := by omega
      have hBeLt : be < 2047 := by omega
      have hBeSub : be - 1 = (p.2 + 1074).toNat := by omega
      have hFracLt : p.1 - 1 <<< 52 < 2 ^ 52 := by omega
      have hP := packNat64_finite_val sign be (p.1 - 1 <<< 52) hBeLt hFracLt
      dsimp only at hP
      refine ⟨hP.1, ?_⟩
      rw [hP.2]
      have hBeNz : be ≠ 0 := by omega
      have hAddFrac : 2 ^ 52 + (p.1 - 1 <<< 52) = p.1 := by omega
      simp only [hBeNz, ↓reduceIte, hAddFrac, hBeSub]
      cases sign
      · simp only [↓reduceIte, Bool.false_eq_true]
        have hM : Int.ofNat (p.1 * 2 ^ (p.2 + 1074).toNat) * Int.ofNat (2 ^ 1074) =
            Int.ofNat (p.1 * 2 ^ (p.2 + 1074).toNat * 2 ^ 1074) := rfl
        rw [hM, hCarry.2.2.2.2]
      · simp only [↓reduceIte]
        have hM : -Int.ofNat (p.1 * 2 ^ (p.2 + 1074).toNat) * Int.ofNat (2 ^ 1074) =
            -Int.ofNat (p.1 * 2 ^ (p.2 + 1074).toNat * 2 ^ 1074) := by
          rw [Int.neg_mul]; rfl
        rw [hM, hCarry.2.2.2.2]
  -- Now unfold `roundDyadic` and evaluate `(quot, roundBit, stickyBit)`
  unfold Arm64.roundDyadic
  have hSigNz : (sig == 0) = false := beq_false_of_ne (Nat.ne_of_gt hSigPos)
  have hFrac : AsmCore.fpFormat64.fracBits = 52 := by decide
  have hMinE : AsmCore.fpFormat64.minExp2 = -1074 := by decide
  have hMaxE : AsmCore.fpFormat64.maxExp2 = 971 := by decide
  simp only [hSigNz, Bool.false_and, Bool.false_eq_true, ↓reduceIte, hFrac, hMinE, hMaxE]
  -- Identify the let-bound variables with our `set` definitions
  have hTinyEq : decide (exp2 + Int.ofNat (Nat.log2 sig + 1) - Int.ofNat (52 + 1) < -1074) = isTiny := rfl
  let qrs : Nat × Bool × Bool :=
    if shift ≥ 0 then (sig <<< shift.toNat, false, stickyIn)
    else Arm64.rshiftWithRoundSticky (bits + 1) sig (-shift).toNat stickyIn
  have hQrsProps : qrs.1 < 2 ^ 53 ∧ (isTiny = false → 2 ^ 52 ≤ qrs.1) ∧
      qrs.1 * 2 ^ (ulpExp2 + 2148).toNat ≤ sig * 2 ^ (exp2 + 2148).toNat + delta ∧
      sig * 2 ^ (exp2 + 2148).toNat + delta < (qrs.1 + 1) * 2 ^ (ulpExp2 + 2148).toNat := by
    by_cases hSh : shift ≥ 0
    · have hq : qrs = (sig <<< shift.toNat, false, stickyIn) := by dsimp only [qrs]; simp only [hSh, ↓reduceIte]
      rw [hq]
      have hShEq : (exp2 + 2148).toNat = shift.toNat + (ulpExp2 + 2148).toNat := by omega
      have hMulEq : (sig <<< shift.toNat) * 2 ^ (ulpExp2 + 2148).toNat =
          sig * 2 ^ (exp2 + 2148).toNat := by
        rw [Nat.shiftLeft_eq, Nat.mul_assoc, ← Nat.pow_add, ← hShEq]
      have hShAdd : bits + shift.toNat ≤ 53 := by
        dsimp only [shift, ulpExp2, isTiny, exp2Norm, bits] at hSh ⊢
        by_cases ht : exp2 + Int.ofNat (Nat.log2 sig + 1) - 53 < -1074 <;>
          simp only [ht, decide_true, decide_false, Bool.false_eq_true, ↓reduceIte] at hSh ⊢ <;>
          simp only [Int.ofNat_eq_natCast] at ht hSh ⊢ <;> omega
      have hQLt : sig <<< shift.toNat < 2 ^ 53 := by
        rw [Nat.shiftLeft_eq]
        calc sig * 2 ^ shift.toNat
            < 2 ^ bits * 2 ^ shift.toNat := Nat.mul_lt_mul_of_pos_right hLog.2 (Nat.two_pow_pos _)
          _ = 2 ^ (bits + shift.toNat) := (Nat.pow_add _ _ _).symm
          _ ≤ 2 ^ 53 := Nat.pow_le_pow_right (by decide) hShAdd
      have hQGe : isTiny = false → 2 ^ 52 ≤ sig <<< shift.toNat := by
        intro hNt
        have hEq53 : bits - 1 + shift.toNat = 52 := by
          dsimp only [shift, ulpExp2] at hSh ⊢
          rw [hNt] at hSh ⊢
          simp only [Bool.false_eq_true, ↓reduceIte, exp2Norm, bits, Int.ofNat_eq_natCast] at hSh ⊢
          omega
        rw [Nat.shiftLeft_eq]
        calc 2 ^ 52 = 2 ^ (bits - 1) * 2 ^ shift.toNat := by rw [← Nat.pow_add, hEq53]
          _ ≤ sig * 2 ^ shift.toNat := Nat.mul_le_mul_right _ (by simpa [bits] using hLog.1)
      have hDelta0 : delta = 0 := by
        cases hs : stickyIn
        · simpa [hs] using hDelta
        · have h54 := hStickyBits hs
          have hExpNormGt : exp2Norm > exp2 := by
            dsimp only [exp2Norm, bits]; simp only [Int.ofNat_eq_natCast]; omega
          have hUlpGt : ulpExp2 > exp2 := by
            dsimp only [ulpExp2, isTiny]
            by_cases ht : exp2Norm < -1074 <;>
              simp only [ht, decide_true, decide_false, Bool.false_eq_true, ↓reduceIte] <;> omega
          omega
      refine ⟨hQLt, hQGe, ?_, ?_⟩
      · rw [hMulEq]; exact Nat.le_add_right _ _
      · rw [Nat.add_mul, Nat.one_mul, hMulEq, hDelta0, Nat.add_zero]
        exact Nat.lt_add_of_pos_right (Nat.two_pow_pos _)
    · have hq : qrs = Arm64.rshiftWithRoundSticky (bits + 1) sig (-shift).toNat stickyIn := by
        dsimp only [qrs]; simp only [hSh, ↓reduceIte]
      rw [hq]
      unfold Arm64.rshiftWithRoundSticky
      let rs := (-shift).toNat
      have hRsPos : 1 ≤ rs := by omega
      have hUlpEq : (ulpExp2 + 2148).toNat = rs + (exp2 + 2148).toNat := by omega
      have hPowSplit : 2 ^ (ulpExp2 + 2148).toNat = 2 ^ rs * 2 ^ (exp2 + 2148).toNat := by
        rw [hUlpEq, Nat.pow_add]
      have hDeltaLt : delta < 2 ^ (exp2 + 2148).toNat := by
        cases hs : stickyIn
        · have hd0 : delta = 0 := by simpa [hs] using hDelta
          rw [hd0]; exact Nat.two_pow_pos _
        · simpa [hs] using hDelta
      by_cases hGt : rs > bits + 1
      · have hGt' : (-shift).toNat > bits + 1 := hGt
        simp only [hGt', ↓reduceIte]
        have hIsTiny : isTiny = true := by
          cases ht : isTiny
          · have hU : ulpExp2 = exp2Norm := by dsimp only [ulpExp2]; simp only [ht, Bool.false_eq_true, ↓reduceIte]
            dsimp only [rs, shift] at hGt
            rw [hU] at hGt
            dsimp only [exp2Norm, bits] at hGt
            simp only [Int.ofNat_eq_natCast] at hGt; omega
          · rfl
        refine ⟨?_, ?_, ?_, ?_⟩
        · change 0 < 2 ^ 53; decide
        · change isTiny = false → 2 ^ 52 ≤ 0; intro h; rw [hIsTiny] at h; cases h
        · change 0 * _ ≤ _; rw [Nat.zero_mul]; exact Nat.zero_le _
        · change _ < (0 + 1) * _
          rw [Nat.zero_add, Nat.one_mul, hPowSplit]
          have hSigLt : sig + 1 ≤ 2 ^ rs := by
            calc sig + 1 ≤ 2 ^ bits := hLog.2
              _ ≤ 2 ^ rs := Nat.pow_le_pow_right (by decide) (by omega)
          calc sig * 2 ^ (exp2 + 2148).toNat + delta
              < sig * 2 ^ (exp2 + 2148).toNat + 2 ^ (exp2 + 2148).toNat := Nat.add_lt_add_left hDeltaLt _
            _ = (sig + 1) * 2 ^ (exp2 + 2148).toNat := by rw [Nat.add_mul, Nat.one_mul]
            _ ≤ 2 ^ rs * 2 ^ (exp2 + 2148).toNat := Nat.mul_le_mul_right _ hSigLt
      · have hGt' : ¬ ((-shift).toNat > bits + 1) := hGt
        simp only [hGt', ↓reduceIte]
        have hQEq : sig >>> rs = sig / 2 ^ rs := Nat.shiftRight_eq_div_pow _ _
        have hBitsSub : bits ≤ 53 + rs := by
          dsimp only [rs, shift, ulpExp2, isTiny, exp2Norm, bits] at hSh ⊢
          by_cases ht : exp2 + Int.ofNat (Nat.log2 sig + 1) - 53 < -1074 <;>
            simp only [ht, decide_true, decide_false, Bool.false_eq_true, ↓reduceIte] at hSh ⊢ <;>
            simp only [Int.ofNat_eq_natCast] at ht hSh ⊢ <;> omega
        have hQLt : sig >>> rs < 2 ^ 53 := by
          rw [hQEq, Nat.div_lt_iff_lt_mul (Nat.two_pow_pos _)]
          calc sig < 2 ^ bits := hLog.2
            _ ≤ 2 ^ (53 + rs) := Nat.pow_le_pow_right (by decide) hBitsSub
            _ = 2 ^ 53 * 2 ^ rs := Nat.pow_add _ _ _
        have hQGe : isTiny = false → 2 ^ 52 ≤ sig >>> rs := by
          intro hNt
          have hEq : bits - 1 = 52 + rs := by
            dsimp only [rs, shift, ulpExp2] at hSh ⊢
            rw [hNt] at hSh ⊢
            simp only [Bool.false_eq_true, ↓reduceIte, exp2Norm, bits, Int.ofNat_eq_natCast] at hSh ⊢
            omega
          rw [hQEq, Nat.le_div_iff_mul_le (Nat.two_pow_pos _)]
          calc 2 ^ 52 * 2 ^ rs = 2 ^ (52 + rs) := (Nat.pow_add _ _ _).symm
            _ = 2 ^ (bits - 1) := by rw [hEq]
            _ ≤ sig := by simpa [bits] using hLog.1
        have hDivLo : (sig / 2 ^ rs) * 2 ^ rs ≤ sig := Nat.div_mul_le_self _ _
        have hDivHi : sig + 1 ≤ (sig / 2 ^ rs + 1) * 2 ^ rs := by
          have := Nat.lt_div_mul_add (a := sig) (b := 2 ^ rs) (Nat.two_pow_pos rs)
          rw [Nat.add_mul, Nat.one_mul]; omega
        refine ⟨hQLt, hQGe, ?_, ?_⟩
        · change (sig >>> rs) * 2 ^ (ulpExp2 + 2148).toNat ≤ _
          rw [hQEq, hPowSplit, ← Nat.mul_assoc]
          exact Nat.le_trans (Nat.mul_le_mul_right _ hDivLo) (Nat.le_add_right _ _)
        · change _ < (sig >>> rs + 1) * 2 ^ (ulpExp2 + 2148).toNat
          rw [hQEq, hPowSplit, ← Nat.mul_assoc]
          calc sig * 2 ^ (exp2 + 2148).toNat + delta
              < (sig + 1) * 2 ^ (exp2 + 2148).toNat := by
                rw [Nat.add_mul, Nat.one_mul]; exact Nat.add_lt_add_left hDeltaLt _
            _ ≤ (sig / 2 ^ rs + 1) * 2 ^ rs * 2 ^ (exp2 + 2148).toNat :=
                Nat.mul_le_mul_right _ hDivHi
  -- Connect `roundDyadic` output with `hRoundStep`
  have hNoOvf : ¬ ((if (if Arm64.fpRoundIncrement sign .RNE ((qrs.1 &&& 1) != 0) qrs.2.1 qrs.2.2
        then qrs.1 + 1 else qrs.1) ≥ 1 <<< (52 + 1)
      then ulpExp2 + 1 else ulpExp2) > 971) := by
    by_cases h : (if Arm64.fpRoundIncrement sign .RNE ((qrs.1 &&& 1) != 0) qrs.2.1 qrs.2.2
        then qrs.1 + 1 else qrs.1) ≥ 1 <<< (52 + 1) <;> simp only [h, ↓reduceIte] <;> omega
  have hStep := hRoundStep qrs.1 qrs.2.1 qrs.2.2 hQrsProps.1 hQrsProps.2.1
  dsimp only at hStep
  have hLift : ∀ {P : Prop} [Decidable P] (a b : Nat),
      BitVec.ofNat 64 (if P then a else b) = if P then BitVec.ofNat 64 a else BitVec.ofNat 64 b := by
    intro P _ a b; by_cases h : P <;> simp only [h, ↓reduceIte]
  have hFstIte : ∀ {P : Prop} [Decidable P] {α β : Type} (x y : α × β),
      (if P then x else y).1 = if P then x.1 else y.1 := by
    intro P _ _ _ x y; by_cases h : P <;> simp only [h, ↓reduceIte]
  have hResEq :
      BitVec.ofNat 64
        (let ulp := if isTiny then -1074 else exp2Norm
         let inc := Arm64.fpRoundIncrement sign .RNE ((qrs.1 &&& 1) != 0) qrs.2.1 qrs.2.2
         let qRounded := if inc then qrs.1 + 1 else qrs.1
         let (qFinal, ulpFinal) : Nat × Int :=
           if qRounded ≥ 1 <<< (52 + 1) then (qRounded >>> 1, ulp + 1) else (qRounded, ulp)
         (if ulpFinal > 971 then (AsmCore.fpFormat64.packInf sign, Arm64.fpsrOFC ||| Arm64.fpsrIXC)
          else
            let flags : BitVec 32 :=
              (if isTiny && (qrs.2.1 || qrs.2.2) then Arm64.fpsrUFC else 0#32) |||
              (if (qrs.2.1 || qrs.2.2) then Arm64.fpsrIXC else 0#32)
            if qFinal < 1 <<< 52 then (AsmCore.fpFormat64.packNat sign 0 qFinal, flags)
            else (AsmCore.fpFormat64.packNat sign (ulpFinal - -1074 + 1).toNat (qFinal - 1 <<< 52), flags)).1) =
      (let inc := Arm64.fpRoundIncrement sign .RNE ((qrs.1 &&& 1) != 0) qrs.2.1 qrs.2.2
       let qRounded := if inc then qrs.1 + 1 else qrs.1
       let (qFinal, ulpFinal) : Nat × Int :=
         if qRounded ≥ 1 <<< (52 + 1) then (qRounded >>> 1, ulpExp2 + 1) else (qRounded, ulpExp2)
       if qFinal < 1 <<< 52 then BitVec.ofNat 64 (AsmCore.fpFormat64.packNat sign 0 qFinal)
       else BitVec.ofNat 64 (AsmCore.fpFormat64.packNat sign (ulpFinal - -1074 + 1).toNat
         (qFinal - 1 <<< 52))) := by
    dsimp only
    have hUlpDef : (if isTiny = true then -1074 else exp2Norm) = ulpExp2 := rfl
    rw [hUlpDef]
    by_cases hc : (if Arm64.fpRoundIncrement sign .RNE ((qrs.1 &&& 1) != 0) qrs.2.1 qrs.2.2
        then qrs.1 + 1 else qrs.1) ≥ 1 <<< (52 + 1)
    · have ho : ¬ (ulpExp2 + 1 > 971) := by omega
      simp only [hc, ho, ↓reduceIte, hFstIte, hLift]
    · have ho : ¬ (ulpExp2 > 971) := by omega
      simp only [hc, ho, ↓reduceIte, hFstIte, hLift]
  change f64IsFinite _ ∧ _
  let rExpr :=
    let inc := Arm64.fpRoundIncrement sign .RNE ((qrs.1 &&& 1) != 0) qrs.2.1 qrs.2.2
    let qRounded := if inc then qrs.1 + 1 else qrs.1
    let (qFinal, ulpFinal) : Nat × Int :=
      if qRounded ≥ 1 <<< (52 + 1) then (qRounded >>> 1, ulpExp2 + 1) else (qRounded, ulpExp2)
    if qFinal < 1 <<< 52 then BitVec.ofNat 64 (AsmCore.fpFormat64.packNat sign 0 qFinal)
    else BitVec.ofNat 64 (AsmCore.fpFormat64.packNat sign (ulpFinal - -1074 + 1).toNat
      (qFinal - 1 <<< 52))
  have hGoalEq : BitVec.ofNat 64
      (let bits' := Nat.log2 sig + 1
       let exp2Norm' := exp2 + Int.ofNat bits' - Int.ofNat (52 + 1)
       let isTiny' := decide (exp2Norm' < -1074)
       let ulp' := if isTiny' then -1074 else exp2Norm'
       let sh' := exp2 - ulp'
       let qrs' := if sh' ≥ 0 then (sig <<< sh'.toNat, false, stickyIn)
         else Arm64.rshiftWithRoundSticky (bits' + 1) sig (-sh').toNat stickyIn
       let inc' := Arm64.fpRoundIncrement sign .RNE ((qrs'.1 &&& 1) != 0) qrs'.2.1 qrs'.2.2
       let qr' := if inc' then qrs'.1 + 1 else qrs'.1
       let (qf, uf) := if qr' ≥ 1 <<< (52 + 1) then (qr' >>> 1, ulp' + 1) else (qr', ulp')
       (if uf > 971 then (AsmCore.fpFormat64.packInf sign, Arm64.fpsrOFC ||| Arm64.fpsrIXC)
        else
          let flags : BitVec 32 :=
            (if isTiny' && (qrs'.2.1 || qrs'.2.2) then Arm64.fpsrUFC else 0#32) |||
            (if (qrs'.2.1 || qrs'.2.2) then Arm64.fpsrIXC else 0#32)
          if qf < 1 <<< 52 then (AsmCore.fpFormat64.packNat sign 0 qf, flags)
          else (AsmCore.fpFormat64.packNat sign (uf - -1074 + 1).toNat (qf - 1 <<< 52), flags)).1) =
      rExpr := hResEq
  rw [hGoalEq]
  refine ⟨hStep.1, ?_⟩
  let inc := Arm64.fpRoundIncrement sign .RNE ((qrs.1 &&& 1) != 0) qrs.2.1 qrs.2.2
  let qRounded := if inc then qrs.1 + 1 else qrs.1
  have hDiffLe :
      (Int.ofNat (2 ^ 1074) * f64Val rExpr -
        (if sign then -Int.ofNat (sig * 2 ^ (exp2 + 2148).toNat + delta)
         else Int.ofNat (sig * 2 ^ (exp2 + 2148).toNat + delta))).natAbs ≤
      2 ^ (ulpExp2 + 2148).toNat := by
    rw [Int.mul_comm, hStep.2]
    have hLo := hQrsProps.2.2.1
    have hHi := hQrsProps.2.2.2
    have hQR : qRounded = qrs.1 ∨ qRounded = qrs.1 + 1 := by
      simp only [qRounded]; cases inc <;> simp
    have hAbsDiff :
        (Int.ofNat (qRounded * 2 ^ (ulpExp2 + 2148).toNat) -
          Int.ofNat (sig * 2 ^ (exp2 + 2148).toNat + delta)).natAbs ≤
        2 ^ (ulpExp2 + 2148).toNat := by
      rcases hQR with hEq | hEq <;> rw [hEq]
      · rw [Nat.add_mul, Nat.one_mul] at hHi
        simp only [Int.ofNat_eq_natCast]; omega
      · rw [Nat.add_mul, Nat.one_mul] at hHi ⊢
        simp only [Int.ofNat_eq_natCast]; omega
    cases sign
    · simp only [Bool.false_eq_true, ↓reduceIte]; exact hAbsDiff
    · simp only [↓reduceIte]
      have hNegEq : -Int.ofNat (qRounded * 2 ^ (ulpExp2 + 2148).toNat) -
          -Int.ofNat (sig * 2 ^ (exp2 + 2148).toNat + delta) =
          -(Int.ofNat (qRounded * 2 ^ (ulpExp2 + 2148).toNat) -
            Int.ofNat (sig * 2 ^ (exp2 + 2148).toNat + delta)) := by
        simp only [Int.ofNat_eq_natCast]; omega
      rw [hNegEq, Int.natAbs_neg]
      exact hAbsDiff
  have hUlpBound : 2 ^ 52 * 2 ^ (ulpExp2 + 2148).toNat ≤
      sig * 2 ^ (exp2 + 2148).toNat + delta + 2 ^ 52 * 2 ^ 1074 := by
    cases ht : isTiny
    · have hU : ulpExp2 = exp2Norm := by dsimp only [ulpExp2]; simp only [ht, Bool.false_eq_true, ↓reduceIte]
      rw [hU]
      have hPowEq : 2 ^ 52 * 2 ^ (exp2Norm + 2148).toNat =
          2 ^ (Nat.log2 sig) * 2 ^ (exp2 + 2148).toNat := by
        have hGe : -1074 ≤ exp2 + Int.ofNat (Nat.log2 sig + 1) - 53 := by
          dsimp only [isTiny, exp2Norm, bits] at ht
          rw [decide_eq_false_iff_not] at ht
          simp only [Int.ofNat_eq_natCast] at ht ⊢; omega
        have hAdd : 52 + (exp2Norm + 2148).toNat = Nat.log2 sig + (exp2 + 2148).toNat := by
          dsimp only [exp2Norm, bits]
          simp only [Int.ofNat_eq_natCast] at hGe ⊢; omega
        rw [← Nat.pow_add 2 52 (exp2Norm + 2148).toNat, hAdd,
          Nat.pow_add 2 (Nat.log2 sig) (exp2 + 2148).toNat]
      rw [hPowEq]
      calc 2 ^ Nat.log2 sig * 2 ^ (exp2 + 2148).toNat
          ≤ sig * 2 ^ (exp2 + 2148).toNat := Nat.mul_le_mul_right _ hLog.1
        _ ≤ sig * 2 ^ (exp2 + 2148).toNat + delta + 2 ^ 52 * 2 ^ 1074 :=
          Nat.le_trans (Nat.le_add_right _ _) (Nat.le_add_right _ _)
    · have hU : ulpExp2 = -1074 := by dsimp only [ulpExp2]; simp only [ht, ↓reduceIte]
      rw [hU]
      have hZ : ((-1074 : Int) + 2148).toNat = 1074 := rfl
      rw [hZ]
      generalize (2 ^ 1074 : Nat) = P1074
      exact Nat.le_add_left _ _
  exact Nat.le_trans (Nat.mul_le_mul_left _ hDiffLe) hUlpBound

private theorem half_bound_51 {X Y P : Nat} (h : 2 ^ 52 * X ≤ Y + 2 ^ 52 * P) :
    2 ^ 51 * X ≤ Y + 2 ^ 51 * P := by
  have h52 : 2 ^ 52 = 2 * 2 ^ 51 := by decide
  omega

/-- Error bound for `addFiniteDyadic fpFormat64 .RNE` for finite nonzero addend and product
    with `sigA < 2^53`, `sigP < 2^106`, and both magnitudes `< 2^950`. -/
private theorem addFiniteDyadic_f64_err
    {sA : Bool} {sigA : Nat} {expA : Int}
    {sP : Bool} {sigP : Nat} {expP : Int}
    (hSigAPos : 0 < sigA) (hSigALt : sigA < 2 ^ 53) (hExpALo : -1074 ≤ expA)
    (hSigPPos : 0 < sigP) (hSigPLt : sigP < 2 ^ 106) (hExpPLo : -2148 ≤ expP)
    (hExpAHi : expA + Int.ofNat (Nat.log2 sigA + 1) ≤ 950)
    (hExpPHi : expP + Int.ofNat (Nat.log2 sigP + 1) ≤ 950) :
    let r := BitVec.ofNat 64 (Arm64.addFiniteDyadic Arm64.fpFormat64 .RNE sA sigA expA sP sigP expP).1
    let vA : Int := if sA then -Int.ofNat (sigA * 2 ^ (expA + 2148).toNat)
      else Int.ofNat (sigA * 2 ^ (expA + 2148).toNat)
    let vP : Int := if sP then -Int.ofNat (sigP * 2 ^ (expP + 2148).toNat)
      else Int.ofNat (sigP * 2 ^ (expP + 2148).toNat)
    let exact : Int := vA + vP
    f64IsFinite r ∧ (exact = 0 → f64Val r = 0) ∧
    2 ^ 51 * (Int.ofNat (2 ^ 1074) * f64Val r - exact).natAbs ≤
      exact.natAbs + 2 ^ 51 * 2 ^ 1074 := by
  -- Symmetric helper assuming `e1 ≥ e2` and `m2 < 2^106`
  have hOrdered : ∀ (s1 : Bool) (m1 : Nat) (e1 : Int) (s2 : Bool) (m2 : Nat) (e2 : Int),
      0 < m1 → m1 < 2 ^ 106 → -2148 ≤ e1 → e1 + Int.ofNat (Nat.log2 m1 + 1) ≤ 950 →
      0 < m2 → m2 < 2 ^ 106 → -2148 ≤ e2 → e2 + Int.ofNat (Nat.log2 m2 + 1) ≤ 950 →
      e2 ≤ e1 →
      let diff := (e1 - e2).toNat
      let maxShift : Nat := 110
      let (m1Al, m2Al, expAl, sticky) : Nat × Nat × Int × Bool :=
        if diff ≤ maxShift then (m1 <<< diff, m2, e2, false)
        else
          let rs := diff - maxShift
          let m2Sh := if rs > 256 then 0 else m2 >>> rs
          let st := if rs > 256 then (m2 != 0) else (m2 &&& ((1 <<< rs) - 1)) != 0
          (m1 <<< maxShift, m2Sh, e1 - Int.ofNat maxShift, st)
      let res : Nat × BitVec 32 :=
        if s1 == s2 then Arm64.roundDyadic Arm64.fpFormat64 .RNE s1 (m1Al + m2Al) expAl sticky
        else if !sticky then
          if m1Al == m2Al then (AsmCore.fpFormat64.packZero false, 0#32)
          else if m1Al > m2Al then Arm64.roundDyadic Arm64.fpFormat64 .RNE s1 (m1Al - m2Al) expAl false
          else Arm64.roundDyadic Arm64.fpFormat64 .RNE s2 (m2Al - m1Al) expAl false
        else Arm64.roundDyadic Arm64.fpFormat64 .RNE s1 (m1Al - m2Al - 1) expAl true
      let r := BitVec.ofNat 64 res.1
      let v1 : Int := if s1 then -Int.ofNat (m1 * 2 ^ (e1 + 2148).toNat)
        else Int.ofNat (m1 * 2 ^ (e1 + 2148).toNat)
      let v2 : Int := if s2 then -Int.ofNat (m2 * 2 ^ (e2 + 2148).toNat)
        else Int.ofNat (m2 * 2 ^ (e2 + 2148).toNat)
      let exact : Int := v1 + v2
      f64IsFinite r ∧ (exact = 0 → f64Val r = 0) ∧
      2 ^ 51 * (Int.ofNat (2 ^ 1074) * f64Val r - exact).natAbs ≤
        exact.natAbs + 2 ^ 51 * 2 ^ 1074 := by
    intro s1 m1 e1 s2 m2 e2 hm1Pos hm1Lt he1Lo he1Hi hm2Pos hm2Lt he2Lo he2Hi hGe
    dsimp only
    let diff := (e1 - e2).toNat
    have hLog1 := nat_log2_bounds hm1Pos
    have hLog2 := nat_log2_bounds hm2Pos
    -- Bound on `log2(a) + 1` given `0 < a < 2^k`
    have hLogLeOfLt : ∀ {a k : Nat}, 0 < a → a < 2 ^ k → Nat.log2 a + 1 ≤ k := by
      intro a k haPos ha
      have := nat_log2_bounds haPos
      exact Nat.le_of_not_lt fun hGt => by
        have hPow := Nat.pow_le_pow_right (by decide : 1 ≤ 2) (by omega : k ≤ Nat.log2 a)
        omega
    simp only [Int.ofNat_eq_natCast] at he1Hi he2Hi
    by_cases hDiff : diff ≤ 110
    · simp only [diff] at hDiff
      simp only [hDiff, ↓reduceIte, Bool.not_false]
      have hM1Val : (m1 <<< diff) * 2 ^ (e2 + 2148).toNat = m1 * 2 ^ (e1 + 2148).toNat := by
        rw [Nat.shiftLeft_eq, Nat.mul_assoc, ← Nat.pow_add]; congr 2; omega
      have hSumHi : e2 + Int.ofNat (Nat.log2 (m1 <<< diff + m2) + 1) ≤ 951 := by
        have hLt : m1 <<< diff + m2 < 2 ^ (951 - e2).toNat := by
          have h1 : m1 <<< diff < 2 ^ (950 - e2).toNat := by
            rw [Nat.shiftLeft_eq]
            calc m1 * 2 ^ diff < 2 ^ (Nat.log2 m1 + 1) * 2 ^ diff :=
                  Nat.mul_lt_mul_of_pos_right hLog1.2 (Nat.two_pow_pos _)
              _ = 2 ^ (Nat.log2 m1 + 1 + diff) := (Nat.pow_add _ _ _).symm
              _ ≤ 2 ^ (950 - e2).toNat := Nat.pow_le_pow_right (by decide) (by omega)
          have h2 : m2 < 2 ^ (950 - e2).toNat :=
            Nat.lt_of_lt_of_le hLog2.2 (Nat.pow_le_pow_right (by decide) (by omega))
          have hSplit : 2 ^ (951 - e2).toNat = 2 ^ (950 - e2).toNat + 2 ^ (950 - e2).toNat := by
            have hEq : (951 - e2).toNat = (950 - e2).toNat + 1 := by omega
            rw [hEq, Nat.pow_succ]; omega
          omega
        have := hLogLeOfLt (Nat.add_pos_right _ hm2Pos) hLt
        simp only [Int.ofNat_eq_natCast]; omega
      by_cases hSame : s1 = s2
      · subst hSame
        simp only [beq_self_eq_true, ↓reduceIte]
        have hErr := roundDyadic_f64_err (sign := s1) (sig := m1 <<< diff + m2) (exp2 := e2)
          (stickyIn := false) (delta := 0) (Nat.add_pos_right _ hm2Pos) he2Lo
          (by simp only [Int.ofNat_eq_natCast] at hSumHi ⊢; omega) (by simp) rfl
        dsimp only at hErr
        have hMagEq : (m1 <<< diff + m2) * 2 ^ (e2 + 2148).toNat + 0 =
            m1 * 2 ^ (e1 + 2148).toNat + m2 * 2 ^ (e2 + 2148).toNat := by
          rw [Nat.add_zero, Nat.add_mul, hM1Val]
        have hExactEq : (if s1 then -Int.ofNat ((m1 <<< diff + m2) * 2 ^ (e2 + 2148).toNat + 0)
            else Int.ofNat ((m1 <<< diff + m2) * 2 ^ (e2 + 2148).toNat + 0)) =
            (if s1 then -Int.ofNat (m1 * 2 ^ (e1 + 2148).toNat) else Int.ofNat (m1 * 2 ^ (e1 + 2148).toNat)) +
            (if s1 then -Int.ofNat (m2 * 2 ^ (e2 + 2148).toNat) else Int.ofNat (m2 * 2 ^ (e2 + 2148).toNat)) := by
          rw [hMagEq]; cases s1 <;> simp only [↓reduceIte, Bool.false_eq_true, Int.ofNat_eq_natCast] <;> omega
        have hNatAbsEq : ((if s1 then -Int.ofNat (m1 * 2 ^ (e1 + 2148).toNat) else Int.ofNat (m1 * 2 ^ (e1 + 2148).toNat)) +
            (if s1 then -Int.ofNat (m2 * 2 ^ (e2 + 2148).toNat) else Int.ofNat (m2 * 2 ^ (e2 + 2148).toNat))).natAbs =
            m1 * 2 ^ (e1 + 2148).toNat + m2 * 2 ^ (e2 + 2148).toNat := by
          rw [← hExactEq, hMagEq]
          cases s1
          · simp only [Bool.false_eq_true, ↓reduceIte]; rfl
          · simp only [↓reduceIte, Int.natAbs_neg]; rfl
        refine ⟨hErr.1, ?_, ?_⟩
        · intro hEx0
          have hNz : 0 < m1 * 2 ^ (e1 + 2148).toNat + m2 * 2 ^ (e2 + 2148).toNat :=
            Nat.add_pos_left (Nat.mul_pos hm1Pos (Nat.two_pow_pos _)) _
          have : ((if s1 then -Int.ofNat (m1 * 2 ^ (e1 + 2148).toNat) else Int.ofNat (m1 * 2 ^ (e1 + 2148).toNat)) +
              (if s1 then -Int.ofNat (m2 * 2 ^ (e2 + 2148).toNat) else Int.ofNat (m2 * 2 ^ (e2 + 2148).toNat))).natAbs = 0 := by
            rw [hEx0]; rfl
          omega
        · rw [hExactEq, hMagEq] at hErr
          dsimp only [diff] at hErr
          rw [hNatAbsEq]
          have hE2 := hErr.2
          generalize (2 ^ 1074 : Nat) = P1074 at hE2 ⊢
          exact half_bound_51 hE2
      · have hBeqF : (s1 == s2) = false := beq_false_of_ne hSame
        simp only [hBeqF, Bool.false_eq_true, ↓reduceIte]
        by_cases hEqM : m1 <<< diff = m2
        · have hBeqT : (m1 <<< (e1 - e2).toNat == m2) = true := beq_iff_eq.mpr hEqM
          simp only [hBeqT, ↓reduceIte]
          have hP := packZero64_finite_val false
          dsimp only at hP
          have hV12 : m1 * 2 ^ (e1 + 2148).toNat = m2 * 2 ^ (e2 + 2148).toNat := by
            rw [← hM1Val, hEqM]
          have hEx0 : (if s1 then -Int.ofNat (m1 * 2 ^ (e1 + 2148).toNat) else Int.ofNat (m1 * 2 ^ (e1 + 2148).toNat)) +
              (if s2 then -Int.ofNat (m2 * 2 ^ (e2 + 2148).toNat) else Int.ofNat (m2 * 2 ^ (e2 + 2148).toNat)) = 0 := by
            rw [hV12]
            cases s1 <;> cases s2
            · exact absurd rfl hSame
            · simp only [Bool.false_eq_true, ↓reduceIte]; exact Int.add_right_neg _
            · simp only [Bool.false_eq_true, ↓reduceIte]; exact Int.add_left_neg _
            · exact absurd rfl hSame
          refine ⟨hP.1, fun _ => hP.2, ?_⟩
          rw [hP.2, hEx0, Int.mul_zero, Int.sub_self]; exact Nat.zero_le _
        · have hBeqM : (m1 <<< (e1 - e2).toNat == m2) = false := beq_false_of_ne hEqM
          simp only [hBeqM, Bool.false_eq_true, ↓reduceIte]
          by_cases hGtM : m1 <<< diff > m2
          · have hGtM' : m1 <<< (e1 - e2).toNat > m2 := hGtM
            simp only [hGtM', ↓reduceIte]
            have hSubLe : Nat.log2 (m1 <<< diff - m2) ≤ Nat.log2 (m1 <<< diff + m2) :=
              nat_log2_mono (by omega)
            have hErr := roundDyadic_f64_err (sign := s1) (sig := m1 <<< diff - m2) (exp2 := e2)
              (stickyIn := false) (delta := 0) (by omega) he2Lo
              (by simp only [Int.ofNat_eq_natCast] at hSumHi ⊢; omega) (by simp) rfl
            dsimp only at hErr
            have hMagEq : (m1 <<< diff - m2) * 2 ^ (e2 + 2148).toNat + 0 =
                m1 * 2 ^ (e1 + 2148).toNat - m2 * 2 ^ (e2 + 2148).toNat := by
              rw [Nat.add_zero, Nat.sub_mul, hM1Val]
            have hLeV : m2 * 2 ^ (e2 + 2148).toNat < m1 * 2 ^ (e1 + 2148).toNat := by
              rw [← hM1Val]; exact Nat.mul_lt_mul_of_pos_right hGtM (Nat.two_pow_pos _)
            have hExactEq : (if s1 then -Int.ofNat ((m1 <<< diff - m2) * 2 ^ (e2 + 2148).toNat + 0)
                else Int.ofNat ((m1 <<< diff - m2) * 2 ^ (e2 + 2148).toNat + 0)) =
                (if s1 then -Int.ofNat (m1 * 2 ^ (e1 + 2148).toNat) else Int.ofNat (m1 * 2 ^ (e1 + 2148).toNat)) +
                (if s2 then -Int.ofNat (m2 * 2 ^ (e2 + 2148).toNat) else Int.ofNat (m2 * 2 ^ (e2 + 2148).toNat)) := by
              rw [hMagEq]
              cases s1 <;> cases s2
              · exact absurd rfl hSame
              · simp only [Bool.false_eq_true, ↓reduceIte, Int.ofNat_eq_natCast]; omega
              · simp only [Bool.false_eq_true, ↓reduceIte, Int.ofNat_eq_natCast]; omega
              · exact absurd rfl hSame
            have hNatAbsEq : ((if s1 then -Int.ofNat (m1 * 2 ^ (e1 + 2148).toNat) else Int.ofNat (m1 * 2 ^ (e1 + 2148).toNat)) +
                (if s2 then -Int.ofNat (m2 * 2 ^ (e2 + 2148).toNat) else Int.ofNat (m2 * 2 ^ (e2 + 2148).toNat))).natAbs =
                m1 * 2 ^ (e1 + 2148).toNat - m2 * 2 ^ (e2 + 2148).toNat := by
              rw [← hExactEq, hMagEq]
              cases s1 <;> simp only [↓reduceIte, Bool.false_eq_true, Int.natAbs_neg] <;> rfl
            refine ⟨hErr.1, fun hEx0 => by
              rw [← hExactEq, hMagEq] at hEx0
              cases s1 <;> simp only [↓reduceIte, Bool.false_eq_true, Int.ofNat_eq_natCast] at hEx0 <;> omega, ?_⟩
            rw [hExactEq, hMagEq] at hErr; dsimp only [diff] at hErr; rw [hNatAbsEq]
            have hE2 := hErr.2
            generalize (2 ^ 1074 : Nat) = P1074 at hE2 ⊢
            exact half_bound_51 hE2
          · have hGtM' : ¬ (m1 <<< (e1 - e2).toNat > m2) := hGtM
            simp only [hGtM', ↓reduceIte]
            have hLtM : m1 <<< diff < m2 := by omega
            have hSubLe : Nat.log2 (m2 - m1 <<< diff) ≤ Nat.log2 (m1 <<< diff + m2) :=
              nat_log2_mono (Nat.le_trans (Nat.sub_le _ _) (Nat.le_add_left _ _))
            have hErr := roundDyadic_f64_err (sign := s2) (sig := m2 - m1 <<< diff) (exp2 := e2)
              (stickyIn := false) (delta := 0) (by omega) he2Lo
              (by simp only [Int.ofNat_eq_natCast] at hSumHi ⊢; omega) (by simp) rfl
            dsimp only at hErr
            have hMagEq : (m2 - m1 <<< diff) * 2 ^ (e2 + 2148).toNat + 0 =
                m2 * 2 ^ (e2 + 2148).toNat - m1 * 2 ^ (e1 + 2148).toNat := by
              rw [Nat.add_zero, Nat.sub_mul, hM1Val]
            have hLeV : m1 * 2 ^ (e1 + 2148).toNat < m2 * 2 ^ (e2 + 2148).toNat := by
              rw [← hM1Val]; exact Nat.mul_lt_mul_of_pos_right hLtM (Nat.two_pow_pos _)
            have hExactEq : (if s2 then -Int.ofNat ((m2 - m1 <<< diff) * 2 ^ (e2 + 2148).toNat + 0)
                else Int.ofNat ((m2 - m1 <<< diff) * 2 ^ (e2 + 2148).toNat + 0)) =
                (if s1 then -Int.ofNat (m1 * 2 ^ (e1 + 2148).toNat) else Int.ofNat (m1 * 2 ^ (e1 + 2148).toNat)) +
                (if s2 then -Int.ofNat (m2 * 2 ^ (e2 + 2148).toNat) else Int.ofNat (m2 * 2 ^ (e2 + 2148).toNat)) := by
              rw [hMagEq]
              cases s1 <;> cases s2
              · exact absurd rfl hSame
              · simp only [Bool.false_eq_true, ↓reduceIte, Int.ofNat_eq_natCast]; omega
              · simp only [Bool.false_eq_true, ↓reduceIte, Int.ofNat_eq_natCast]; omega
              · exact absurd rfl hSame
            have hNatAbsEq : ((if s1 then -Int.ofNat (m1 * 2 ^ (e1 + 2148).toNat) else Int.ofNat (m1 * 2 ^ (e1 + 2148).toNat)) +
                (if s2 then -Int.ofNat (m2 * 2 ^ (e2 + 2148).toNat) else Int.ofNat (m2 * 2 ^ (e2 + 2148).toNat))).natAbs =
                m2 * 2 ^ (e2 + 2148).toNat - m1 * 2 ^ (e1 + 2148).toNat := by
              rw [← hExactEq, hMagEq]
              cases s2 <;> simp only [↓reduceIte, Bool.false_eq_true, Int.natAbs_neg] <;> rfl
            refine ⟨hErr.1, fun hEx0 => by
              rw [← hExactEq, hMagEq] at hEx0
              cases s2 <;> simp only [↓reduceIte, Bool.false_eq_true, Int.ofNat_eq_natCast] at hEx0 <;> omega, ?_⟩
            rw [hExactEq, hMagEq] at hErr; dsimp only [diff] at hErr; rw [hNatAbsEq]
            have hE2 := hErr.2
            generalize (2 ^ 1074 : Nat) = P1074 at hE2 ⊢
            exact half_bound_51 hE2
    · -- `diff > 110`: `m1 <<< 110 ≥ 2^110`, while `m2Sh < 2^106`, and `expAl = e1 - 110 > e2 ≥ -2148`!
      simp only [diff] at hDiff
      simp only [hDiff, ↓reduceIte]
      let rs := diff - 110
      let m2Sh := if rs > 256 then 0 else m2 >>> rs
      let st := if rs > 256 then (m2 != 0) else (m2 &&& ((1 <<< rs) - 1)) != 0
      let expAl : Int := e1 - 110
      have hRsPos : 1 ≤ rs := by omega
      have hExpAlLo : -2148 ≤ expAl := by omega
      have hM1AlVal : (m1 <<< 110) * 2 ^ (expAl + 2148).toNat = m1 * 2 ^ (e1 + 2148).toNat := by
        rw [Nat.shiftLeft_eq, Nat.mul_assoc, ← Nat.pow_add]; congr 2; omega
      have hExpSplit : 2 ^ (expAl + 2148).toNat = 2 ^ rs * 2 ^ (e2 + 2148).toNat := by
        rw [← Nat.pow_add]; congr 1; omega
      have hM2Decomp : ∃ rem2 : Nat,
          m2 * 2 ^ (e2 + 2148).toNat = m2Sh * 2 ^ (expAl + 2148).toNat + rem2 ∧
          (if st then 0 < rem2 ∧ rem2 < 2 ^ (expAl + 2148).toNat else rem2 = 0) := by
        by_cases hBig : rs > 256
        · have hm2Sh0 : m2Sh = 0 := by dsimp only [m2Sh]; simp only [hBig, ↓reduceIte]
          have hstT : st = true := by
            simp only [st, hBig, ↓reduceIte]; exact bne_iff_ne.mpr (Nat.ne_of_gt hm2Pos)
          refine ⟨m2 * 2 ^ (e2 + 2148).toNat, by simp [hm2Sh0], ?_⟩
          simp only [hstT, ↓reduceIte]
          refine ⟨Nat.mul_pos hm2Pos (Nat.two_pow_pos _), ?_⟩
          rw [hExpSplit]
          have hLtRs : m2 < 2 ^ rs :=
            Nat.lt_of_lt_of_le hm2Lt (Nat.pow_le_pow_right (by decide) (by omega))
          exact Nat.mul_lt_mul_of_pos_right hLtRs (Nat.two_pow_pos _)
        · have hm2ShEq : m2Sh = m2 / 2 ^ rs := by
            simp only [m2Sh, hBig, ↓reduceIte, Nat.shiftRight_eq_div_pow]
          have hMask : (m2 &&& ((1 <<< rs) - 1)) = m2 % 2 ^ rs := by
            rw [Nat.shiftLeft_eq, Nat.one_mul]; exact Nat.and_two_pow_sub_one_eq_mod _ _
          have hstEq : st = (m2 % 2 ^ rs != 0) := by simp only [st, hBig, ↓reduceIte, hMask]
          refine ⟨(m2 % 2 ^ rs) * 2 ^ (e2 + 2148).toNat, ?_, ?_⟩
          · rw [hm2ShEq, hExpSplit, ← Nat.mul_assoc, ← Nat.add_mul]
            congr 1
            have := Nat.div_add_mod m2 (2 ^ rs)
            rw [Nat.mul_comm] at this; omega
          · rw [hstEq]
            by_cases hRem0 : m2 % 2 ^ rs = 0
            · simp [hRem0]
            · have hT : (m2 % 2 ^ rs != 0) = true := bne_iff_ne.mpr hRem0
              simp only [hT, ↓reduceIte]
              refine ⟨Nat.mul_pos (Nat.pos_of_ne_zero hRem0) (Nat.two_pow_pos _), ?_⟩
              rw [hExpSplit]
              exact Nat.mul_lt_mul_of_pos_right (Nat.mod_lt _ (Nat.two_pow_pos _)) (Nat.two_pow_pos _)
      rcases hM2Decomp with ⟨rem2, hM2Eq, hRemProps⟩
      have hM1AlGe : 2 ^ 110 ≤ m1 <<< 110 := by
        rw [Nat.shiftLeft_eq]; exact Nat.le_mul_of_pos_left _ hm1Pos
      have hM2ShLt : m2Sh < 2 ^ 106 := by
        by_cases hBig : rs > 256
        · simp [m2Sh, hBig]
        · simp only [m2Sh, hBig, ↓reduceIte, Nat.shiftRight_eq_div_pow]
          exact Nat.lt_of_le_of_lt (Nat.div_le_self _ _) hm2Lt
      have hM2LtM1 : m2 * 2 ^ (e2 + 2148).toNat < m1 * 2 ^ (e1 + 2148).toNat := by
        rw [hM2Eq, ← hM1AlVal]
        have hRemLt : rem2 < 2 ^ (expAl + 2148).toNat := by
          cases hst : st <;> simp only [hst, Bool.false_eq_true, ↓reduceIte] at hRemProps
          · rw [hRemProps]; exact Nat.two_pow_pos _
          · exact hRemProps.2
        calc m2Sh * 2 ^ (expAl + 2148).toNat + rem2
            < (m2Sh + 1) * 2 ^ (expAl + 2148).toNat := by
              rw [Nat.add_mul, Nat.one_mul]; exact Nat.add_lt_add_left hRemLt _
          _ ≤ (m1 <<< 110) * 2 ^ (expAl + 2148).toNat :=
              Nat.mul_le_mul_right _ (by omega)
      -- Bound `log2(m1 <<< 110 + m2Sh) + 1 ≤ 951 - expAl`
      have hLogAddHi : expAl + Int.ofNat (Nat.log2 (m1 <<< 110 + m2Sh) + 1) ≤ 951 := by
        have hLt : m1 <<< 110 + m2Sh < 2 ^ (951 - expAl).toNat := by
          have h1 : m1 <<< 110 < 2 ^ (950 - expAl).toNat := by
            rw [Nat.shiftLeft_eq]
            calc m1 * 2 ^ 110 < 2 ^ (Nat.log2 m1 + 1) * 2 ^ 110 :=
                  Nat.mul_lt_mul_of_pos_right hLog1.2 (Nat.two_pow_pos _)
              _ = 2 ^ (Nat.log2 m1 + 1 + 110) := (Nat.pow_add _ _ _).symm
              _ ≤ 2 ^ (950 - expAl).toNat := Nat.pow_le_pow_right (by decide) (by omega)
          have h2 : m2Sh < 2 ^ (950 - expAl).toNat :=
            Nat.lt_of_lt_of_le hM2ShLt (Nat.pow_le_pow_right (by decide) (by omega))
          have hSplit : 2 ^ (951 - expAl).toNat = 2 ^ (950 - expAl).toNat + 2 ^ (950 - expAl).toNat := by
            have hEq : (951 - expAl).toNat = (950 - expAl).toNat + 1 := by omega
            rw [hEq, Nat.pow_succ]; omega
          omega
        have := hLogLeOfLt (Nat.lt_of_lt_of_le (Nat.two_pow_pos 110) (Nat.le_trans hM1AlGe (Nat.le_add_right _ _))) hLt
        simp only [Int.ofNat_eq_natCast]; omega
      have hBitsGe109 : ∀ sig : Nat, 2 ^ 109 ≤ sig → 54 ≤ Nat.log2 sig + 1 := by
        intro sig hGe109
        have hPos : 0 < sig := Nat.lt_of_lt_of_le (Nat.two_pow_pos 109) hGe109
        have hL := nat_log2_bounds hPos
        exact Nat.le_of_not_lt fun hLt54 => by
          have hPow := Nat.pow_le_pow_right (by decide : 1 ≤ 2) (by omega : Nat.log2 sig + 1 ≤ 109)
          omega
      by_cases hSame : s1 = s2
      · subst hSame
        simp only [beq_self_eq_true, ↓reduceIte]
        have hErr := roundDyadic_f64_err (sign := s1) (sig := m1 <<< 110 + m2Sh) (exp2 := expAl)
          (stickyIn := st) (delta := rem2) (by omega) hExpAlLo
          (by simp only [Int.ofNat_eq_natCast] at hLogAddHi ⊢; omega)
          (fun _ => hBitsGe109 _ (by omega))
          (by cases hst : st <;> simp only [hst, Bool.false_eq_true, ↓reduceIte] at hRemProps ⊢; exact hRemProps; exact hRemProps.2)
        dsimp only at hErr
        have hMagEq : (m1 <<< 110 + m2Sh) * 2 ^ (expAl + 2148).toNat + rem2 =
            m1 * 2 ^ (e1 + 2148).toNat + m2 * 2 ^ (e2 + 2148).toNat := by
          rw [Nat.add_mul, hM1AlVal, Nat.add_assoc, ← hM2Eq]
        have hExactEq : (if s1 then -Int.ofNat ((m1 <<< 110 + m2Sh) * 2 ^ (expAl + 2148).toNat + rem2)
            else Int.ofNat ((m1 <<< 110 + m2Sh) * 2 ^ (expAl + 2148).toNat + rem2)) =
            (if s1 then -Int.ofNat (m1 * 2 ^ (e1 + 2148).toNat) else Int.ofNat (m1 * 2 ^ (e1 + 2148).toNat)) +
            (if s1 then -Int.ofNat (m2 * 2 ^ (e2 + 2148).toNat) else Int.ofNat (m2 * 2 ^ (e2 + 2148).toNat)) := by
          rw [hMagEq]; cases s1 <;> simp only [↓reduceIte, Bool.false_eq_true, Int.ofNat_eq_natCast] <;> omega
        have hNatAbsEq : ((if s1 then -Int.ofNat (m1 * 2 ^ (e1 + 2148).toNat) else Int.ofNat (m1 * 2 ^ (e1 + 2148).toNat)) +
            (if s1 then -Int.ofNat (m2 * 2 ^ (e2 + 2148).toNat) else Int.ofNat (m2 * 2 ^ (e2 + 2148).toNat))).natAbs =
            m1 * 2 ^ (e1 + 2148).toNat + m2 * 2 ^ (e2 + 2148).toNat := by
          rw [← hExactEq, hMagEq]
          cases s1 <;> simp only [↓reduceIte, Bool.false_eq_true, Int.natAbs_neg] <;> rfl
        refine ⟨hErr.1, fun hEx0 => by
          have hNz : 0 < m1 * 2 ^ (e1 + 2148).toNat + m2 * 2 ^ (e2 + 2148).toNat :=
            Nat.add_pos_left (Nat.mul_pos hm1Pos (Nat.two_pow_pos _)) _
          have : ((if s1 then -Int.ofNat (m1 * 2 ^ (e1 + 2148).toNat) else Int.ofNat (m1 * 2 ^ (e1 + 2148).toNat)) +
              (if s1 then -Int.ofNat (m2 * 2 ^ (e2 + 2148).toNat) else Int.ofNat (m2 * 2 ^ (e2 + 2148).toNat))).natAbs = 0 := by
            rw [hEx0]; rfl
          omega, ?_⟩
        rw [hExactEq, hMagEq] at hErr; rw [hNatAbsEq]
        have hE2 := hErr.2
        generalize (2 ^ 1074 : Nat) = P1074 at hE2 ⊢
        exact half_bound_51 hE2
      · have hBeqF : (s1 == s2) = false := beq_false_of_ne hSame
        simp only [hBeqF, Bool.false_eq_true, ↓reduceIte]
        have hExactSign :
            (if s1 then -Int.ofNat (m1 * 2 ^ (e1 + 2148).toNat - m2 * 2 ^ (e2 + 2148).toNat)
             else Int.ofNat (m1 * 2 ^ (e1 + 2148).toNat - m2 * 2 ^ (e2 + 2148).toNat)) =
            (if s1 then -Int.ofNat (m1 * 2 ^ (e1 + 2148).toNat) else Int.ofNat (m1 * 2 ^ (e1 + 2148).toNat)) +
            (if s2 then -Int.ofNat (m2 * 2 ^ (e2 + 2148).toNat) else Int.ofNat (m2 * 2 ^ (e2 + 2148).toNat)) := by
          cases s1 <;> cases s2
          · exact absurd rfl hSame
          · simp only [Bool.false_eq_true, ↓reduceIte, Int.ofNat_eq_natCast]; omega
          · simp only [Bool.false_eq_true, ↓reduceIte, Int.ofNat_eq_natCast]; omega
          · exact absurd rfl hSame
        have hNatAbsEq : ((if s1 then -Int.ofNat (m1 * 2 ^ (e1 + 2148).toNat) else Int.ofNat (m1 * 2 ^ (e1 + 2148).toNat)) +
            (if s2 then -Int.ofNat (m2 * 2 ^ (e2 + 2148).toNat) else Int.ofNat (m2 * 2 ^ (e2 + 2148).toNat))).natAbs =
            m1 * 2 ^ (e1 + 2148).toNat - m2 * 2 ^ (e2 + 2148).toNat := by
          rw [← hExactSign]; cases s1 <;> simp only [↓reduceIte, Bool.false_eq_true, Int.natAbs_neg] <;> rfl
        have hExNe0 : (if s1 then -Int.ofNat (m1 * 2 ^ (e1 + 2148).toNat) else Int.ofNat (m1 * 2 ^ (e1 + 2148).toNat)) +
            (if s2 then -Int.ofNat (m2 * 2 ^ (e2 + 2148).toNat) else Int.ofNat (m2 * 2 ^ (e2 + 2148).toNat)) ≠ 0 := by
          intro h0; rw [← hExactSign] at h0
          cases s1 <;> simp only [↓reduceIte, Bool.false_eq_true, Int.ofNat_eq_natCast] at h0 <;> omega
        have hStDef :
            (if (e1 - e2).toNat - 110 > 256 then m2 != 0
             else (m2 &&& ((1 <<< ((e1 - e2).toNat - 110)) - 1)) != 0) = st := rfl
        rw [hStDef]
        cases hst : st
        · simp only [hst, Bool.not_false, ↓reduceIte] at hRemProps ⊢
          have hNe : (m1 <<< 110 == m2Sh) = false := beq_false_of_ne (by omega)
          have hGt : m1 <<< 110 > m2Sh := by omega
          dsimp only [m2Sh, rs, diff] at hNe hGt
          simp only [hNe, Bool.false_eq_true, hGt, ↓reduceIte]
          have hSubLe : Nat.log2 (m1 <<< 110 - m2Sh) ≤ Nat.log2 (m1 <<< 110 + m2Sh) :=
            nat_log2_mono (by omega)
          have hErr := roundDyadic_f64_err (sign := s1) (sig := m1 <<< 110 - m2Sh) (exp2 := expAl)
            (stickyIn := false) (delta := 0) (by omega) hExpAlLo
            (by simp only [Int.ofNat_eq_natCast] at hLogAddHi ⊢; omega) (by simp) rfl
          dsimp only at hErr
          have hMagEq : (m1 <<< 110 - m2Sh) * 2 ^ (expAl + 2148).toNat + 0 =
              m1 * 2 ^ (e1 + 2148).toNat - m2 * 2 ^ (e2 + 2148).toNat := by
            rw [Nat.add_zero, Nat.sub_mul, hM1AlVal, hM2Eq, hRemProps, Nat.add_zero]
          rw [hMagEq, hExactSign] at hErr
          dsimp only [m2Sh, rs, diff, expAl] at hErr
          refine ⟨hErr.1, fun h0 => absurd h0 hExNe0, ?_⟩
          rw [hNatAbsEq]
          have hE2 := hErr.2
          generalize (2 ^ 1074 : Nat) = P1074 at hE2 ⊢
          exact half_bound_51 hE2
        · simp only [hst, Bool.not_true, Bool.false_eq_true, ↓reduceIte] at hRemProps ⊢
          let delta' := 2 ^ (expAl + 2148).toNat - rem2
          have hSubLe : Nat.log2 (m1 <<< 110 - m2Sh - 1) ≤ Nat.log2 (m1 <<< 110 + m2Sh) :=
            nat_log2_mono (by omega)
          have hErr := roundDyadic_f64_err (sign := s1) (sig := m1 <<< 110 - m2Sh - 1) (exp2 := expAl)
            (stickyIn := true) (delta := delta') (by omega) hExpAlLo
            (by simp only [Int.ofNat_eq_natCast] at hLogAddHi ⊢; omega)
            (fun _ => hBitsGe109 _ (by omega)) (by simp only [↓reduceIte, delta']; omega)
          dsimp only at hErr
          have hMagEq : (m1 <<< 110 - m2Sh - 1) * 2 ^ (expAl + 2148).toNat + delta' =
              m1 * 2 ^ (e1 + 2148).toNat - m2 * 2 ^ (e2 + 2148).toNat := by
            have h1 : (m1 <<< 110 - m2Sh - 1) + 1 = m1 <<< 110 - m2Sh := by omega
            have h2 : (m1 <<< 110 - m2Sh - 1) * 2 ^ (expAl + 2148).toNat + 2 ^ (expAl + 2148).toNat =
                (m1 <<< 110) * 2 ^ (expAl + 2148).toNat - m2Sh * 2 ^ (expAl + 2148).toNat := by
              rw [← Nat.add_one_mul, h1, Nat.sub_mul]
            have hM2Lt' : m2Sh * 2 ^ (expAl + 2148).toNat + rem2 < (m1 <<< 110) * 2 ^ (expAl + 2148).toNat := by
              rw [← hM2Eq, hM1AlVal]; exact hM2LtM1
            rw [hM2Eq, ← hM1AlVal]
            dsimp only [delta']
            have hRemLt : rem2 < 2 ^ (expAl + 2148).toNat := hRemProps.2
            generalize 2 ^ (expAl + 2148).toNat = P at h2 hM2Lt' hRemLt ⊢
            omega
          rw [hMagEq, hExactSign] at hErr
          dsimp only [m2Sh, rs, diff, expAl] at hErr
          refine ⟨hErr.1, fun h0 => absurd h0 hExNe0, ?_⟩
          rw [hNatAbsEq]
          have hE2 := hErr.2
          generalize (2 ^ 1074 : Nat) = P1074 at hE2 ⊢
          exact half_bound_51 hE2
  -- Dispatch on `expA ≥ expP`
  dsimp only
  unfold Arm64.addFiniteDyadic
  have hMaxSh : 2 * AsmCore.fpFormat64.fracBits + 6 = 110 := by decide
  have hRtn : (Arm64.FpRoundMode.RNE == Arm64.FpRoundMode.RTN) = false := rfl
  by_cases hGe : expA ≥ expP
  · simp only [hGe, ↓reduceIte, hMaxSh, hRtn]
    exact hOrdered sA sigA expA sP sigP expP hSigAPos (Nat.lt_trans hSigALt (by decide))
      (by omega) hExpAHi hSigPPos hSigPLt hExpPLo hExpPHi (by omega)
  · simp only [hGe, ↓reduceIte, hMaxSh, hRtn]
    have hRes := hOrdered sP sigP expP sA sigA expA hSigPPos hSigPLt hExpPLo hExpPHi
      hSigAPos (Nat.lt_trans hSigALt (by decide)) (by omega) hExpAHi (by omega)
    dsimp only at hRes
    have hComm :
        (if sP then -Int.ofNat (sigP * 2 ^ (expP + 2148).toNat) else Int.ofNat (sigP * 2 ^ (expP + 2148).toNat)) +
        (if sA then -Int.ofNat (sigA * 2 ^ (expA + 2148).toNat) else Int.ofNat (sigA * 2 ^ (expA + 2148).toNat)) =
        (if sA then -Int.ofNat (sigA * 2 ^ (expA + 2148).toNat) else Int.ofNat (sigA * 2 ^ (expA + 2148).toNat)) +
        (if sP then -Int.ofNat (sigP * 2 ^ (expP + 2148).toNat) else Int.ofNat (sigP * 2 ^ (expP + 2148).toNat)) :=
      Int.add_comm _ _
    rw [hComm] at hRes
    exact hRes

private theorem unpackFinite64_props {x : BitVec 64} (hFin : f64IsFinite x) (hNz : f64IsZero x = false) :
    let (_, sig, exp) := AsmCore.fpFormat64.unpackFinite x.toNat
    0 < sig ∧ sig < 2 ^ 53 ∧ -1074 ≤ exp ∧
    f64Val x = if x.msb then -Int.ofNat (sig * 2 ^ (exp + 1074).toNat)
      else Int.ofNat (sig * 2 ^ (exp + 1074).toNat) := by
  dsimp only
  have hParts := f64Val_eq_parts hFin
  dsimp only at hParts
  unfold AsmCore.FpFormat.unpackFinite AsmCore.FpFormat.unpackRaw AsmCore.fpFormat64
    AsmCore.FpFormat.minExp2 AsmCore.FpFormat.bias
  have hSignEq : f64Sign x = x.msb := f64Sign_eq_msb x
  have hE : (x.toNat >>> 52) &&& ((1 <<< 11) - 1) = x.toNat / 2 ^ 52 % 2 ^ 11 := by
    rw [Nat.shiftRight_eq_div_pow]
    have hm : (1 <<< 11) - 1 = 2 ^ 11 - 1 := by decide
    rw [hm, Nat.and_two_pow_sub_one_eq_mod]
  have hF : x.toNat &&& ((1 <<< 52) - 1) = x.toNat % 2 ^ 52 := by
    have hm : (1 <<< 52) - 1 = 2 ^ 52 - 1 := by decide
    rw [hm, Nat.and_two_pow_sub_one_eq_mod]
  have hELt : x.toNat / 2 ^ 52 % 2 ^ 11 < 2047 := by
    unfold f64IsFinite f64Abs f64PosInf at hFin
    rw [BitVec.lt_def, BitVec.toNat_and] at hFin
    have hm : (0x7fff_ffff_ffff_ffff#64).toNat = 2 ^ 63 - 1 := by decide
    have hi : (0x7ff0_0000_0000_0000#64).toNat = 2047 * 2 ^ 52 := by decide
    rw [hm, hi, Nat.and_two_pow_sub_one_eq_mod] at hFin
    have hLt64 := x.isLt; omega
  have hFLt : x.toNat % 2 ^ 52 < 2 ^ 52 := Nat.mod_lt _ (by decide)
  simp only [hE, hF]
  by_cases he0 : x.toNat / 2 ^ 52 % 2 ^ 11 = 0
  · have hBeq : (x.toNat / 2 ^ 52 % 2 ^ 11 == 0) = true := beq_iff_eq.mpr he0
    simp only [hBeq, ↓reduceIte]
    have hFPos : 0 < x.toNat % 2 ^ 52 := by
      have hV : f64Val x ≠ 0 := fun h0 => by
        have := (f64Val_eq_zero_iff hFin).mp h0; rw [hNz] at this; cases this
      rw [hParts, he0] at hV; simp only [↓reduceIte] at hV
      cases f64Sign x <;> simp at hV <;> omega
    refine ⟨hFPos, by omega, by decide, ?_⟩
    rw [hParts, he0, hSignEq]
    have hZ : ((1 : Int) - Int.ofNat ((1 <<< (11 - 1)) - 1) - Int.ofNat 52 + 1074).toNat = 0 := by decide
    simp only [↓reduceIte, hZ, Nat.pow_zero, Nat.mul_one]
  · have hBeq : (x.toNat / 2 ^ 52 % 2 ^ 11 == 0) = false := beq_false_of_ne he0
    simp only [hBeq, Bool.false_eq_true, ↓reduceIte]
    have hOr : (1 <<< 52) ||| (x.toNat % 2 ^ 52) = 2 ^ 52 + x.toNat % 2 ^ 52 := by
      have h1 : 1 <<< 52 = 1 * 2 ^ 52 := by decide
      rw [h1, nat_or_disjoint_of_mul hFLt, Nat.one_mul]
    rw [hOr]
    have hExpSub : (Int.ofNat (x.toNat / 2 ^ 52 % 2 ^ 11) - Int.ofNat ((1 <<< (11 - 1)) - 1) - Int.ofNat 52 + 1074).toNat =
        x.toNat / 2 ^ 52 % 2 ^ 11 - 1 := by
      have hB : (1 <<< (11 - 1)) - 1 = 1023 := by decide
      rw [hB]; simp only [Int.ofNat_eq_natCast]; omega
    refine ⟨by omega, by omega, by
      have hB : (1 <<< (11 - 1)) - 1 = 1023 := by decide
      rw [hB]; simp only [Int.ofNat_eq_natCast]; omega, ?_⟩
    rw [hParts, hSignEq, hExpSub]
    simp only [he0, ↓reduceIte]

private theorem int_pow2_eq_ofNat (n : Nat) : (2 ^ n : Int) = Int.ofNat (2 ^ n) := by
  induction n with
  | zero => rfl
  | succ k ih => rw [Int.pow_succ, Nat.pow_succ, ih]; rfl

private theorem quarter_bound_51 {X Y P : Nat} (h : 2 ^ 53 * X ≤ Y + 2 ^ 52 * P) :
    2 ^ 51 * X ≤ Y + 2 ^ 51 * P := by
  have h53 : 2 ^ 53 = 4 * 2 ^ 51 := by decide
  have h52 : 2 ^ 52 = 2 * 2 ^ 51 := by decide
  omega

/-- Unified multiplication error bound valid for both subnormal and normal products. -/
theorem fpMul64_err_unified {a b : BitVec 64} (ha : f64IsFinite a) (hb : f64IsFinite b)
    (hNoOvf : (f64Val a * f64Val b).natAbs < 2 ^ 2097 * 2 ^ 1074) :
    let r := Arm64.fpMul64 a b
    f64IsFinite r ∧
    2 ^ 53 * ((2 ^ 1074 : Int) * f64Val r - f64Val a * f64Val b).natAbs ≤
      (f64Val a * f64Val b).natAbs + 2 ^ 52 * 2 ^ 1074 := by
  have hP := fpMul64_finite_props ha hb
  dsimp only at hP ⊢
  have hB := hP.2.2 hNoOvf
  refine ⟨hB.1, ?_⟩
  by_cases hSub : (f64Val a * f64Val b).natAbs < 2 ^ 52 * 2 ^ 1074
  · have h1 := hB.2.1 hSub
    have h53 : 2 ^ 53 = 2 ^ 52 * 2 := by decide
    have hMul := Nat.mul_le_mul_left (2 ^ 52) h1
    rw [h53, Nat.mul_assoc]
    generalize (2 ^ 1074 : Nat) = P1074 at hMul ⊢
    exact Nat.le_trans hMul (Nat.le_add_left _ _)
  · have hGe : 2 ^ 52 * 2 ^ 1074 ≤ (f64Val a * f64Val b).natAbs := Nat.le_of_not_lt hSub
    have h1 := hB.2.2 hGe
    generalize (2 ^ 1074 : Nat) = P1074 at h1 ⊢
    exact Nat.le_trans h1 (Nat.le_add_right _ _)

/-- Error bound for `Arm64.fpFma64 a x y` (`a + x * y`) on finite operands with `|a|, |x*y| < 2^900`. -/
theorem fpFma64_finite_props {a x y : BitVec 64}
    (ha : f64IsFinite a) (hx : f64IsFinite x) (hy : f64IsFinite y)
    (haB : (f64Val a).natAbs < 2 ^ 1974)
    (hxyB : (f64Val x * f64Val y).natAbs < 2 ^ 1974 * 2 ^ 1074) :
    let r := Arm64.fpFma64 a x y
    let exact := f64Val a * Int.ofNat (2 ^ 1074) + f64Val x * f64Val y
    f64IsFinite r ∧ (exact = 0 → f64Val r = 0) ∧
    2 ^ 51 * (Int.ofNat (2 ^ 1074) * f64Val r - exact).natAbs ≤
      exact.natAbs + 2 ^ 51 * 2 ^ 1074 := by
  dsimp only
  have hNotNaN : ∀ {u : BitVec 64}, f64IsFinite u → Arm64.fpIsNaN Arm64.fpFormat64 u = false := by
    intro u hu
    unfold Arm64.fpIsNaN Arm64.fpAbs Arm64.fpFormat64 AsmCore.FpFormat.maxExp
    unfold f64IsFinite f64Abs f64PosInf at hu
    exact decide_eq_false (BitVec.not_lt.mpr (BitVec.le_of_lt hu))
  have hNotSNaN : ∀ {u : BitVec 64}, f64IsFinite u → Arm64.fpIsSignalingNaN Arm64.fpFormat64 u = false := by
    intro u hu; unfold Arm64.fpIsSignalingNaN; rw [hNotNaN hu]; rfl
  have hNotInf : ∀ {u : BitVec 64}, f64IsFinite u → Arm64.fpIsInf Arm64.fpFormat64 u = false := by
    intro u hu
    unfold Arm64.fpIsInf Arm64.fpAbs Arm64.fpFormat64 AsmCore.FpFormat.maxExp
    unfold f64IsFinite f64Abs f64PosInf at hu
    exact beq_false_of_ne (BitVec.ne_of_lt hu)
  have hIsZeroEq : ∀ (u : BitVec 64), Arm64.fpIsZero Arm64.fpFormat64 u = f64IsZero u := by
    intro u; rfl
  unfold Arm64.fpFma64 Arm64.fpFma
  have hRtn : (Arm64.FpRoundMode.RNE == Arm64.FpRoundMode.RTN) = false := rfl
  simp only [hNotSNaN ha, hNotSNaN hx, hNotSNaN hy, hNotNaN ha, hNotNaN hx, hNotNaN hy,
    hNotInf ha, hNotInf hx, hNotInf hy, Bool.false_and, Bool.and_false, Bool.or_false,
    Bool.false_eq_true, hRtn, ↓reduceIte, hIsZeroEq]
  by_cases hxy0 : f64IsZero x = true ∨ f64IsZero y = true
  · have hOr : (f64IsZero x || f64IsZero y) = true := by rcases hxy0 with h | h <;> simp [h]
    have hMul0 : f64Val x * f64Val y = 0 := by
      rcases hxy0 with h | h
      · rw [(f64Val_eq_zero_iff hx).mpr h, Int.zero_mul]
      · rw [(f64Val_eq_zero_iff hy).mpr h, Int.mul_zero]
    simp only [hOr, ↓reduceIte, hMul0, Int.add_zero]
    by_cases ha0 : f64IsZero a = true
    · simp only [ha0, ↓reduceIte]
      have hVa0 : f64Val a = 0 := (f64Val_eq_zero_iff ha).mpr ha0
      have hP := packZero64_finite_val (if a.msb == (x.msb != y.msb) then a.msb else false)
      dsimp only at hP
      have hVal0 : f64Val (BitVec.ofNat AsmCore.fpFormat64.width
          (AsmCore.fpFormat64.packZero (if a.msb == (x.msb != y.msb) then a.msb else false))) = 0 := hP.2
      refine ⟨hP.1, fun _ => hVal0, ?_⟩
      change 2 ^ 51 * (Int.ofNat (2 ^ 1074) * f64Val (BitVec.ofNat AsmCore.fpFormat64.width
        (AsmCore.fpFormat64.packZero (if a.msb == (x.msb != y.msb) then a.msb else false))) -
        f64Val a * Int.ofNat (2 ^ 1074)).natAbs ≤ _
      rw [hVal0, hVa0, Int.mul_zero, Int.zero_mul, Int.sub_self]; exact Nat.zero_le _
    · have haF : f64IsZero a = false := by cases ha' : f64IsZero a; rfl; exact absurd ha' ha0
      simp only [haF, Bool.false_eq_true, ↓reduceIte]
      refine ⟨ha, fun h0 => by
        have hPos : (Int.ofNat (2 ^ 1074)) ≠ 0 := by
          intro hc; have := Int.ofNat.inj hc; exact Nat.ne_of_gt (Nat.two_pow_pos 1074) this
        exact (Int.mul_eq_zero.mp h0).resolve_right hPos, ?_⟩
      rw [Int.mul_comm, Int.sub_self]; exact Nat.zero_le _
  · have hx0 : f64IsZero x = false := by
      cases hx' : f64IsZero x; rfl; exact absurd (Or.inl hx') hxy0
    have hy0 : f64IsZero y = false := by
      cases hy' : f64IsZero y; rfl; exact absurd (Or.inr hy') hxy0
    simp only [hx0, hy0, Bool.or_false, Bool.false_eq_true, ↓reduceIte]
    by_cases ha0 : f64IsZero a = true
    · simp only [ha0, ↓reduceIte]
      have hVa0 : f64Val a = 0 := (f64Val_eq_zero_iff ha).mpr ha0
      simp only [hVa0, Int.zero_mul, Int.zero_add]
      have hNoOvf : (f64Val x * f64Val y).natAbs < 2 ^ 2097 * 2 ^ 1074 := by
        have h1 : 2 ^ 1974 < 2 ^ 2097 := two_pow_lt_of_lt 1974 2097 (by decide)
        have h2 : 0 < 2 ^ 1074 := Nat.two_pow_pos 1074
        generalize (2 ^ 1974 : Nat) = P1974 at hxyB h1
        generalize (2 ^ 2097 : Nat) = P2097 at h1 ⊢
        generalize (2 ^ 1074 : Nat) = P1074 at hxyB h2 ⊢
        exact Nat.lt_trans hxyB (Nat.mul_lt_mul_of_pos_right h1 h2)
      have hM := fpMul64_err_unified hx hy hNoOvf
      dsimp only at hM
      refine ⟨hM.1, ?_, ?_⟩
      · intro h0
        have hNzX : f64Val x ≠ 0 := fun h => by
          have := (f64Val_eq_zero_iff hx).mp h; rw [hx0] at this; cases this
        have hNzY : f64Val y ≠ 0 := fun h => by
          have := (f64Val_eq_zero_iff hy).mp h; rw [hy0] at this; cases this
        rcases Int.mul_eq_zero.mp h0 with h | h
        · exact False.elim (hNzX h)
        · exact False.elim (hNzY h)
      · rw [int_pow2_eq_ofNat 1074] at hM
        have hM2 := hM.2
        generalize (2 ^ 1074 : Nat) = P1074 at hM2 ⊢
        exact quarter_bound_51 hM2
    · have haF : f64IsZero a = false := by cases ha' : f64IsZero a; rfl; exact absurd ha' ha0
      simp only [haF, Bool.false_eq_true, ↓reduceIte]
      have hUx := unpackFinite64_props hx hx0
      have hUy := unpackFinite64_props hy hy0
      have hUa := unpackFinite64_props ha haF
      let ux := AsmCore.fpFormat64.unpackFinite x.toNat
      let uy := AsmCore.fpFormat64.unpackFinite y.toNat
      let ua := AsmCore.fpFormat64.unpackFinite a.toNat
      dsimp only at hUx hUy hUa
      have hUaExp : -1074 ≤ ua.2.2 := hUa.2.2.1
      have hUxExp : -1074 ≤ ux.2.2 := hUx.2.2.1
      have hUyExp : -1074 ≤ uy.2.2 := hUy.2.2.1
      have hSigPPos : 0 < ux.2.1 * uy.2.1 := Nat.mul_pos hUx.1 hUy.1
      have hSigPLt : ux.2.1 * uy.2.1 < 2 ^ 106 := by
        calc ux.2.1 * uy.2.1 < 2 ^ 53 * 2 ^ 53 := Nat.mul_lt_mul'' hUx.2.1 hUy.2.1
          _ = 2 ^ 106 := by decide
      have hVA : f64Val a * Int.ofNat (2 ^ 1074) =
          if a.msb then -Int.ofNat (ua.2.1 * 2 ^ (ua.2.2 + 2148).toNat)
          else Int.ofNat (ua.2.1 * 2 ^ (ua.2.2 + 2148).toNat) := by
        rw [hUa.2.2.2]
        have hPow : ua.2.1 * 2 ^ (ua.2.2 + 1074).toNat * 2 ^ 1074 =
            ua.2.1 * 2 ^ (ua.2.2 + 2148).toNat := by
          have hAdd : (ua.2.2 + 1074).toNat + 1074 = (ua.2.2 + 2148).toNat := by omega
          rw [Nat.mul_assoc, ← Nat.pow_add 2 (ua.2.2 + 1074).toNat 1074, hAdd]
        cases a.msb
        · simp only [↓reduceIte, Bool.false_eq_true]
          have hM : Int.ofNat (ua.2.1 * 2 ^ (ua.2.2 + 1074).toNat) * Int.ofNat (2 ^ 1074) =
              Int.ofNat (ua.2.1 * 2 ^ (ua.2.2 + 1074).toNat * 2 ^ 1074) := rfl
          rw [hM, hPow]
        · simp only [↓reduceIte]
          have hM : -Int.ofNat (ua.2.1 * 2 ^ (ua.2.2 + 1074).toNat) * Int.ofNat (2 ^ 1074) =
              -Int.ofNat (ua.2.1 * 2 ^ (ua.2.2 + 1074).toNat * 2 ^ 1074) := by
            rw [Int.neg_mul]; rfl
          rw [hM, hPow]
      have hVP : f64Val x * f64Val y =
          if (x.msb != y.msb) then -Int.ofNat (ux.2.1 * uy.2.1 * 2 ^ (ux.2.2 + uy.2.2 + 2148).toNat)
          else Int.ofNat (ux.2.1 * uy.2.1 * 2 ^ (ux.2.2 + uy.2.2 + 2148).toNat) := by
        rw [hUx.2.2.2, hUy.2.2.2]
        have hPow : ux.2.1 * 2 ^ (ux.2.2 + 1074).toNat * (uy.2.1 * 2 ^ (uy.2.2 + 1074).toNat) =
            ux.2.1 * uy.2.1 * 2 ^ (ux.2.2 + uy.2.2 + 2148).toNat := by
          have h1 : ux.2.1 * 2 ^ (ux.2.2 + 1074).toNat * (uy.2.1 * 2 ^ (uy.2.2 + 1074).toNat) =
              (ux.2.1 * uy.2.1) * (2 ^ (ux.2.2 + 1074).toNat * 2 ^ (uy.2.2 + 1074).toNat) := by
            rw [Nat.mul_assoc, Nat.mul_left_comm (2 ^ (ux.2.2 + 1074).toNat) uy.2.1, ← Nat.mul_assoc]
          have hAdd : (ux.2.2 + 1074).toNat + (uy.2.2 + 1074).toNat = (ux.2.2 + uy.2.2 + 2148).toNat := by omega
          rw [h1, ← Nat.pow_add 2 (ux.2.2 + 1074).toNat (uy.2.2 + 1074).toNat, hAdd]
        have hM : ∀ m n : Nat, Int.ofNat m * Int.ofNat n = Int.ofNat (m * n) := fun _ _ => rfl
        have hTF : (true != false) = true := rfl
        have hFT : (false != true) = true := rfl
        cases x.msb <;> cases y.msb <;> simp only [bne_self_eq_false, hTF, hFT,
            Bool.false_eq_true, ↓reduceIte, Int.neg_mul, Int.mul_neg, Int.neg_neg] <;>
          rw [hM, hPow]
      have hExpAHi : ua.2.2 + Int.ofNat (Nat.log2 ua.2.1 + 1) ≤ 950 := by
        have hMagA : ua.2.1 * 2 ^ (ua.2.2 + 1074).toNat = (f64Val a).natAbs := by
          rw [hUa.2.2.2]; cases a.msb <;> simp only [↓reduceIte, Bool.false_eq_true, Int.natAbs_neg] <;> rfl
        have hLogA := nat_log2_bounds hUa.1
        by_cases hLe : ua.2.2 + Int.ofNat (Nat.log2 ua.2.1 + 1) ≤ 950
        · exact hLe
        · exfalso
          have hGe : 1974 ≤ Nat.log2 ua.2.1 + (ua.2.2 + 1074).toNat := by
            simp only [Int.ofNat_eq_natCast] at hLe; omega
          have hPow : 2 ^ 1974 ≤ ua.2.1 * 2 ^ (ua.2.2 + 1074).toNat := by
            calc 2 ^ 1974 ≤ 2 ^ (Nat.log2 ua.2.1 + (ua.2.2 + 1074).toNat) :=
                  Nat.pow_le_pow_right (by decide) hGe
              _ = 2 ^ Nat.log2 ua.2.1 * 2 ^ (ua.2.2 + 1074).toNat := Nat.pow_add _ _ _
              _ ≤ ua.2.1 * 2 ^ (ua.2.2 + 1074).toNat := Nat.mul_le_mul_right _ hLogA.1
          rw [hMagA] at hPow
          exact Nat.not_le_of_gt haB hPow
      have hExpPHi : (ux.2.2 + uy.2.2) + Int.ofNat (Nat.log2 (ux.2.1 * uy.2.1) + 1) ≤ 950 := by
        have hMagP : ux.2.1 * uy.2.1 * 2 ^ (ux.2.2 + uy.2.2 + 2148).toNat = (f64Val x * f64Val y).natAbs := by
          rw [hVP]; cases (x.msb != y.msb) <;> simp only [↓reduceIte, Bool.false_eq_true, Int.natAbs_neg] <;> rfl
        have hLogP := nat_log2_bounds hSigPPos
        by_cases hLe : (ux.2.2 + uy.2.2) + Int.ofNat (Nat.log2 (ux.2.1 * uy.2.1) + 1) ≤ 950
        · exact hLe
        · exfalso
          have hGe : 1974 + 1074 ≤ Nat.log2 (ux.2.1 * uy.2.1) + (ux.2.2 + uy.2.2 + 2148).toNat := by
            simp only [Int.ofNat_eq_natCast] at hLe; omega
          have hPow : 2 ^ 1974 * 2 ^ 1074 ≤ ux.2.1 * uy.2.1 * 2 ^ (ux.2.2 + uy.2.2 + 2148).toNat := by
            calc 2 ^ 1974 * 2 ^ 1074 = 2 ^ (1974 + 1074) := (Nat.pow_add _ _ _).symm
              _ ≤ 2 ^ (Nat.log2 (ux.2.1 * uy.2.1) + (ux.2.2 + uy.2.2 + 2148).toNat) :=
                  Nat.pow_le_pow_right (by decide) hGe
              _ = 2 ^ Nat.log2 (ux.2.1 * uy.2.1) * 2 ^ (ux.2.2 + uy.2.2 + 2148).toNat := Nat.pow_add _ _ _
              _ ≤ ux.2.1 * uy.2.1 * 2 ^ (ux.2.2 + uy.2.2 + 2148).toNat := Nat.mul_le_mul_right _ hLogP.1
          rw [hMagP] at hPow
          exact Nat.not_le_of_gt hxyB hPow
      have hRes := addFiniteDyadic_f64_err (sA := a.msb) (sP := (x.msb != y.msb))
        hUa.1 hUa.2.1 hUa.2.2.1 hSigPPos hSigPLt (by omega) hExpAHi hExpPHi
      dsimp only at hRes
      rw [← hVA, ← hVP] at hRes
      exact hRes

/-- Fast2Sum (`hi = a + b`, `lo = (a - hi) + b`) when `4 * |b| ≤ |a|` and `|a| < 2^996`. -/
theorem fast2Sum_props {a b : BitVec 64} (ha : f64IsFinite a) (hb : f64IsFinite b)
    (haB : (f64Val a).natAbs < 2 ^ 2070)
    (hDom : 4 * (f64Val b).natAbs ≤ (f64Val a).natAbs) :
    let hi := Arm64.fpAdd64 a b
    let lo := Arm64.fpAdd64 (Arm64.fpSub64 a hi) b
    f64IsFinite hi ∧ f64IsFinite lo ∧
    (f64Val hi = 0 → f64Val lo = 0) ∧
    2 ^ 50 * (f64Val lo).natAbs ≤ (f64Val hi).natAbs ∧
    2 * (f64Val hi).natAbs ≤ 3 * (f64Val a).natAbs + 1 ∧
    (f64Val a).natAbs ≤ 2 * (f64Val hi).natAbs + 1 := by
  dsimp only
  have hSumLt : (f64Val a + f64Val b).natAbs < 2 ^ 2097 := by
    have h1 : (f64Val a + f64Val b).natAbs ≤ (f64Val a).natAbs + (f64Val b).natAbs := by omega
    have h2 : (f64Val a).natAbs + (f64Val b).natAbs < 2 * 2 ^ 2070 := by
      generalize (2 ^ 2070 : Nat) = P2070 at haB ⊢; omega
    have h3 : 2 * 2 ^ 2070 < 2 ^ 2097 := by
      have hSp := two_pow_split 2071 1 2070
      have h12 : (2 ^ 1 : Nat) = 2 := rfl
      rw [h12] at hSp
      rw [← hSp]
      exact two_pow_lt_of_lt 2071 2097 (by decide)
    exact Nat.lt_of_le_of_lt h1 (Nat.lt_trans h2 h3)
  have hAdd := (fpAdd64_finite_props ha hb).2.2.2 hSumLt
  let hi := Arm64.fpAdd64 a b
  have hHiFin : f64IsFinite hi := hAdd.1
  have hHiErr : 2 ^ 53 * (f64Val hi - (f64Val a + f64Val b)).natAbs ≤ (f64Val a + f64Val b).natAbs :=
    hAdd.2.2.2
  have hSumLo : 3 * (f64Val a).natAbs ≤ 4 * (f64Val a + f64Val b).natAbs := by omega
  have hSumHi : 4 * (f64Val a + f64Val b).natAbs ≤ 5 * (f64Val a).natAbs := by omega
  by_cases ha0 : f64Val a = 0
  · have hb0 : f64Val b = 0 := by omega
    have hHi0 : f64Val hi = 0 := hAdd.2.1 (by omega)
    have hSub := (fpSub64_finite_props ha hHiFin).2.2.2 (by rw [ha0, hHi0]; exact Nat.two_pow_pos 2097)
    have hSub0 : f64Val (Arm64.fpSub64 a hi) = 0 := hSub.2.1 (by omega)
    have hLo := (fpAdd64_finite_props hSub.1 hb).2.2.2 (by rw [hSub0, hb0]; exact Nat.two_pow_pos 2097)
    have hLo0 : f64Val (Arm64.fpAdd64 (Arm64.fpSub64 a hi) b) = 0 := hLo.2.1 (by omega)
    refine ⟨hHiFin, hLo.1, fun _ => hLo0, by rw [hLo0]; omega, by omega, by omega⟩
  · -- Nonzero `a`: `a` and `hi` have the same sign and magnitudes within a factor of 2 -> Sterbenz exact!
    have hSameSign : (0 ≤ f64Val a ∧ 0 ≤ f64Val hi) ∨ (f64Val a ≤ 0 ∧ f64Val hi ≤ 0) := by omega
    have hB1 : (f64Val a).natAbs ≤ 2 * (f64Val hi).natAbs := by omega
    have hB2 : (f64Val hi).natAbs ≤ 2 * (f64Val a).natAbs := by omega
    have hSter := fpSub64_sterbenz ha hHiFin hSameSign hB1 hB2
    let s := Arm64.fpSub64 a hi
    have hSVal : f64Val s = f64Val a - f64Val hi := hSter.2
    have hLoSumLt : (f64Val s + f64Val b).natAbs < 2 ^ 2097 := by
      rw [hSVal]
      have hEq : f64Val a - f64Val hi + f64Val b = -(f64Val hi - (f64Val a + f64Val b)) := by omega
      rw [hEq, Int.natAbs_neg]
      have hPos : 0 < 2 ^ 53 := by decide
      have hLe : (f64Val hi - (f64Val a + f64Val b)).natAbs ≤ (f64Val a + f64Val b).natAbs := by omega
      exact Nat.lt_of_le_of_lt hLe hSumLt
    have hLoAdd := (fpAdd64_finite_props hSter.1 hb).2.2.2 hLoSumLt
    let lo := Arm64.fpAdd64 s b
    have hEqErr : (f64Val s + f64Val b).natAbs = (f64Val hi - (f64Val a + f64Val b)).natAbs := by
      rw [hSVal]
      have : f64Val a - f64Val hi + f64Val b = -(f64Val hi - (f64Val a + f64Val b)) := by omega
      rw [this, Int.natAbs_neg]
    have hHiPos : 0 < (f64Val hi).natAbs := by omega
    refine ⟨hHiFin, hLoAdd.1, fun h0 => by omega, ?_, by omega, by omega⟩
    have hLoErr := hLoAdd.2.2.2
    dsimp only [s, hi] at hEqErr hHiErr hLoErr hB1 hB2 hSumLo hSumHi
    have hTri : (f64Val (Arm64.fpAdd64 (Arm64.fpSub64 a (Arm64.fpAdd64 a b)) b)).natAbs ≤
        (f64Val (Arm64.fpAdd64 (Arm64.fpSub64 a (Arm64.fpAdd64 a b)) b) -
          (f64Val (Arm64.fpSub64 a (Arm64.fpAdd64 a b)) + f64Val b)).natAbs +
        (f64Val (Arm64.fpSub64 a (Arm64.fpAdd64 a b)) + f64Val b).natAbs := by omega
    rw [hEqErr] at hLoErr hTri
    have h53 : 2 ^ 53 = 8 * 2 ^ 50 := by decide
    omega

/-! ## 5. Pure `log_inline` and `exp_inline` Summaries -/

private def checkPowLogHeaderVals (c0 c1 c2 c3 c4 c5 c6 c7 c8 : BitVec 64) : Bool :=
  f64Val900Ok c0 && f64Val900Ok c1 &&
  f64Val900Ok c2 && f64Val900Ok c3 && f64Val900Ok c4 &&
  f64Val900Ok c5 && f64Val900Ok c6 && f64Val900Ok c7 &&
  f64Val900Ok c8 &&
  decide (11 * Int.ofNat (2 ^ 170) ≤ f64Val900 c0) &&
  decide (f64Val900 c0 ≤ 12 * Int.ofNat (2 ^ 170)) &&
  decide ((f64Val900 c1).natAbs < 2 ^ 130) &&
  decide (f64Val900 c2 = -Int.ofNat (2 ^ 173)) &&
  decide ((f64Val900 c3).natAbs < 2 ^ 175) &&
  decide ((f64Val900 c4).natAbs < 2 ^ 175) &&
  decide ((f64Val900 c5).natAbs < 2 ^ 175) &&
  decide ((f64Val900 c6).natAbs < 2 ^ 175) &&
  decide ((f64Val900 c7).natAbs < 2 ^ 175) &&
  decide ((f64Val900 c8).natAbs < 2 ^ 175)

private def checkPowLogHeaderList : List (BitVec 8) → Bool
  | a0::a1::a2::a3::a4::a5::a6::a7::
    b0::b1::b2::b3::b4::b5::b6::b7::
    c0::c1::c2::c3::c4::c5::c6::c7::
    d0::d1::d2::d3::d4::d5::d6::d7::
    e0::e1::e2::e3::e4::e5::e6::e7::
    f0::f1::f2::f3::f4::f5::f6::f7::
    g0::g1::g2::g3::g4::g5::g6::g7::
    h0::h1::h2::h3::h4::h5::h6::h7::
    i0::i1::i2::i3::i4::i5::i6::i7::_ =>
      checkPowLogHeaderVals
        (packU64LE a0 a1 a2 a3 a4 a5 a6 a7) (packU64LE b0 b1 b2 b3 b4 b5 b6 b7)
        (packU64LE c0 c1 c2 c3 c4 c5 c6 c7) (packU64LE d0 d1 d2 d3 d4 d5 d6 d7)
        (packU64LE e0 e1 e2 e3 e4 e5 e6 e7) (packU64LE f0 f1 f2 f3 f4 f5 f6 f7)
        (packU64LE g0 g1 g2 g3 g4 g5 g6 g7) (packU64LE h0 h1 h2 h3 h4 h5 h6 h7)
        (packU64LE i0 i1 i2 i3 i4 i5 i6 i7)
  | _ => false

private theorem checkPowLogHeader_ok :
    checkPowLogHeaderVals powLogLn2Hi powLogLn2Lo powLogPoly0 powLogPoly1 powLogPoly2
      powLogPoly3 powLogPoly4 powLogPoly5 powLogPoly6 = true := by
  have h : checkPowLogHeaderList powLogDataCanonAtom.bytes = true := by decide
  exact h

private def checkExpHeaderVals (c0 c1 c2 c3 c4 c5 c6 c7 : BitVec 64) : Bool :=
  f64Val900Ok c0 && f64Val900Ok c2 && f64Val900Ok c3 &&
  f64Val900Ok c4 && f64Val900Ok c5 && f64Val900Ok c6 && f64Val900Ok c7 &&
  (c1 == 0x4338_0000_0000_0000#64) &&
  decide (184 * Int.ofNat (2 ^ 174) < f64Val900 c0) &&
  decide (f64Val900 c0 < 185 * Int.ofNat (2 ^ 174)) &&
  decide (11 * Int.ofNat (2 ^ 163) ≤ (-f64Val900 c2)) &&
  decide ((-f64Val900 c2) ≤ 12 * Int.ofNat (2 ^ 163)) &&
  decide ((f64Val900 c3).natAbs < 2 ^ 134) &&
  decide ((f64Val900 c0 * f64Val900 c2 +
      Int.ofNat (2 ^ 174) * Int.ofNat (2 ^ 174)).natAbs < 2 ^ 148 * 2 ^ 174) &&
  decide ((f64Val900 c4).natAbs < 2 ^ 174) &&
  decide ((f64Val900 c5).natAbs < 2 ^ 174) &&
  decide ((f64Val900 c6).natAbs < 2 ^ 174) &&
  decide ((f64Val900 c7).natAbs < 2 ^ 174)

private def checkExpHeaderList : List (BitVec 8) → Bool
  | a0::a1::a2::a3::a4::a5::a6::a7::
    b0::b1::b2::b3::b4::b5::b6::b7::
    c0::c1::c2::c3::c4::c5::c6::c7::
    d0::d1::d2::d3::d4::d5::d6::d7::
    e0::e1::e2::e3::e4::e5::e6::e7::
    f0::f1::f2::f3::f4::f5::f6::f7::
    g0::g1::g2::g3::g4::g5::g6::g7::
    h0::h1::h2::h3::h4::h5::h6::h7::_ =>
      checkExpHeaderVals
        (packU64LE a0 a1 a2 a3 a4 a5 a6 a7) (packU64LE b0 b1 b2 b3 b4 b5 b6 b7)
        (packU64LE c0 c1 c2 c3 c4 c5 c6 c7) (packU64LE d0 d1 d2 d3 d4 d5 d6 d7)
        (packU64LE e0 e1 e2 e3 e4 e5 e6 e7) (packU64LE f0 f1 f2 f3 f4 f5 f6 f7)
        (packU64LE g0 g1 g2 g3 g4 g5 g6 g7) (packU64LE h0 h1 h2 h3 h4 h5 h6 h7)
  | _ => false

private theorem checkExpHeader_ok :
    checkExpHeaderVals expInvLn2N expShift expNegLn2HiN expNegLn2LoN
      expPoly0 expPoly1 expPoly2 expPoly3 = true := by
  have h : checkExpHeaderList expDataCanonAtom.bytes = true := by decide
  exact h

private theorem f64Add_bound {a b : BitVec 64} (ha : f64IsFinite a) (hb : f64IsFinite b)
    (hLt : (f64Val a).natAbs + (f64Val b).natAbs < 2 ^ 2000) :
    let r := Arm64.fpAdd64 a b
    f64IsFinite r ∧
    (f64Val a + f64Val b = 0 → f64Val r = 0) ∧
    2 ^ 53 * (f64Val r - (f64Val a + f64Val b)).natAbs ≤ (f64Val a + f64Val b).natAbs := by
  have hSumLt : (f64Val a + f64Val b).natAbs < 2 ^ 2097 :=
    Nat.lt_of_le_of_lt (by omega) (Nat.lt_trans hLt (two_pow_lt_of_lt 2000 2097 (by decide)))
  have h := (fpAdd64_finite_props ha hb).2.2.2 hSumLt
  exact ⟨h.1, h.2.1, h.2.2.2⟩

private theorem f64Sub_bound {a b : BitVec 64} (ha : f64IsFinite a) (hb : f64IsFinite b)
    (hLt : (f64Val a).natAbs + (f64Val b).natAbs < 2 ^ 2000) :
    let r := Arm64.fpSub64 a b
    f64IsFinite r ∧
    (f64Val a - f64Val b = 0 → f64Val r = 0) ∧
    2 ^ 53 * (f64Val r - (f64Val a - f64Val b)).natAbs ≤ (f64Val a - f64Val b).natAbs := by
  have hSumLt : (f64Val a - f64Val b).natAbs < 2 ^ 2097 :=
    Nat.lt_of_le_of_lt (by omega) (Nat.lt_trans hLt (two_pow_lt_of_lt 2000 2097 (by decide)))
  have h := (fpSub64_finite_props ha hb).2.2.2 hSumLt
  exact ⟨h.1, h.2.1, h.2.2.2⟩

private theorem f64Mul_small_props {a b : BitVec 64} (ha : f64IsFinite a) (hb : f64IsFinite b)
    (haB : (f64Val a).natAbs < 2 ^ 1200) (hbB : (f64Val b).natAbs < 2 ^ 1200) :
    let r := Arm64.fpMul64 a b
    f64IsFinite r ∧
    2 ^ 53 * (Int.ofNat (2 ^ 1074) * f64Val r - f64Val a * f64Val b).natAbs ≤
      (f64Val a * f64Val b).natAbs + 2 ^ 52 * 2 ^ 1074 := by
  have hProdLt : (f64Val a * f64Val b).natAbs < 2 ^ 2097 * 2 ^ 1074 := by
    rw [Int.natAbs_mul]
    have h1 := Nat.mul_lt_mul'' haB hbB
    rw [(two_pow_split 2400 1200 1200).symm] at h1
    rw [(two_pow_split 3171 2097 1074).symm]
    exact Nat.lt_trans h1 (two_pow_lt_of_lt 2400 3171 (by decide))
  have hM := fpMul64_err_unified ha hb hProdLt
  rw [int_pow2_eq_ofNat 1074] at hM
  exact hM

private theorem two_pow_mul_eq (a k b c : Nat) (h : a = k + b) (hc : 2 ^ k = c) :
    2 ^ a = c * 2 ^ b := by
  rw [← hc, two_pow_split a k b h]

private theorem f64Mul_abs_le_of_mul_le {a b : BitVec 64} (ha : f64IsFinite a) (hb : f64IsFinite b)
    {M : Nat} (haB : (f64Val a).natAbs < 2 ^ 1200) (hbB : (f64Val b).natAbs < 2 ^ 1200)
    (hProd : (f64Val a).natAbs * (f64Val b).natAbs ≤ M * 2 ^ 1074) :
    f64IsFinite (Arm64.fpMul64 a b) ∧ (f64Val (Arm64.fpMul64 a b)).natAbs ≤ M + M / 2 ^ 52 + 1 := by
  have hM := f64Mul_small_props ha hb haB hbB
  dsimp only at hM
  refine ⟨hM.1, ?_⟩
  have hErr := hM.2
  rw [Int.natAbs_mul] at hErr
  have hTri : 2 ^ 1074 * (f64Val (Arm64.fpMul64 a b)).natAbs ≤
      (Int.ofNat (2 ^ 1074) * f64Val (Arm64.fpMul64 a b) - f64Val a * f64Val b).natAbs +
      (f64Val a).natAbs * (f64Val b).natAbs := by
    have h1 : (Int.ofNat (2 ^ 1074) * f64Val (Arm64.fpMul64 a b)).natAbs =
        2 ^ 1074 * (f64Val (Arm64.fpMul64 a b)).natAbs := by rw [Int.natAbs_mul]; rfl
    have h2 : (f64Val a * f64Val b).natAbs = (f64Val a).natAbs * (f64Val b).natAbs := Int.natAbs_mul _ _
    omega
  have hPos := Nat.two_pow_pos 1074
  have hMul53 : (2 ^ 53 * (f64Val (Arm64.fpMul64 a b)).natAbs) * 2 ^ 1074 ≤
      ((2 ^ 53 + 1) * M + 2 ^ 52) * 2 ^ 1074 := by
    have hStep : 2 ^ 53 * (2 ^ 1074 * (f64Val (Arm64.fpMul64 a b)).natAbs) ≤
        ((f64Val a).natAbs * (f64Val b).natAbs + 2 ^ 52 * 2 ^ 1074) +
        2 ^ 53 * ((f64Val a).natAbs * (f64Val b).natAbs) := by
      have := Nat.mul_le_mul_left (2 ^ 53) hTri
      rw [Nat.mul_add] at this; exact Nat.le_trans this (Nat.add_le_add_right hErr _)
    have h53 := Nat.mul_le_mul_left (2 ^ 53) hProd
    generalize (2 ^ 1074 : Nat) = P at hProd h53 hStep ⊢
    have hSwap : (2 ^ 53 * (f64Val (Arm64.fpMul64 a b)).natAbs) * P =
        2 ^ 53 * (P * (f64Val (Arm64.fpMul64 a b)).natAbs) := by
      rw [Nat.mul_assoc, Nat.mul_comm _ P]
    rw [hSwap]
    have hR : ((2 ^ 53 + 1) * M + 2 ^ 52) * P = (M * P + 2 ^ 52 * P) + 2 ^ 53 * (M * P) := by
      rw [Nat.add_mul, Nat.add_mul, Nat.one_mul, Nat.add_mul, Nat.mul_assoc]; omega
    rw [hR]; omega
  have hCancel := Nat.le_of_mul_le_mul_right hMul53 hPos
  have h53 : 2 ^ 53 = 2 * 2 ^ 52 := by decide
  omega

private theorem two_pow_mul_pos (a b : Nat) : 0 < 2 ^ a * 2 ^ b :=
  Nat.mul_pos (Nat.two_pow_pos a) (Nat.two_pow_pos b)

private theorem int_ofNat_natAbs (n : Nat) : (Int.ofNat n).natAbs = n := rfl

private theorem f64Mul_zero_left {a b : BitVec 64} (ha : f64IsFinite a) (hb : f64IsFinite b)
    (ha0 : f64Val a = 0) :
    f64IsFinite (Arm64.fpMul64 a b) ∧ f64Val (Arm64.fpMul64 a b) = 0 := by
  have hProd0 : (f64Val a * f64Val b).natAbs < 2 ^ 2097 * 2 ^ 1074 := by
    have h0 : (0 : Int).natAbs = 0 := rfl
    rw [ha0, Int.zero_mul, h0]
    exact two_pow_mul_pos 2097 1074
  have hM := fpMul64_err_unified ha hb hProd0
  refine ⟨hM.1, ?_⟩
  have hErr := hM.2
  rw [ha0, Int.zero_mul, Int.sub_zero, int_pow2_eq_ofNat 1074, Int.natAbs_mul, int_ofNat_natAbs] at hErr
  have hPos := Nat.two_pow_pos 1074
  have h53 : 2 ^ 53 = 2 * 2 ^ 52 := by decide
  generalize (2 ^ 1074 : Nat) = P at hErr hPos
  have hZ : (0 : Int).natAbs = 0 := rfl
  rw [hZ, Nat.zero_add] at hErr
  have h1 : (2 ^ 53 * (f64Val (Arm64.fpMul64 a b)).natAbs) * P ≤ 2 ^ 52 * P := by
    rw [Nat.mul_assoc, Nat.mul_comm _ P]; exact hErr
  have h2 := Nat.le_of_mul_le_mul_right h1 hPos
  omega

private theorem f64Mul_zero_right {a b : BitVec 64} (ha : f64IsFinite a) (hb : f64IsFinite b)
    (hb0 : f64Val b = 0) :
    f64IsFinite (Arm64.fpMul64 a b) ∧ f64Val (Arm64.fpMul64 a b) = 0 := by
  have hProd0 : (f64Val a * f64Val b).natAbs < 2 ^ 2097 * 2 ^ 1074 := by
    have h0 : (0 : Int).natAbs = 0 := rfl
    rw [hb0, Int.mul_zero, h0]
    exact two_pow_mul_pos 2097 1074
  have hM := fpMul64_err_unified ha hb hProd0
  refine ⟨hM.1, ?_⟩
  have hErr := hM.2
  rw [hb0, Int.mul_zero, Int.sub_zero, int_pow2_eq_ofNat 1074, Int.natAbs_mul, int_ofNat_natAbs] at hErr
  have hPos := Nat.two_pow_pos 1074
  have h53 : 2 ^ 53 = 2 * 2 ^ 52 := by decide
  generalize (2 ^ 1074 : Nat) = P at hErr hPos
  have hZ : (0 : Int).natAbs = 0 := rfl
  rw [hZ, Nat.zero_add] at hErr
  have h1 : (2 ^ 53 * (f64Val (Arm64.fpMul64 a b)).natAbs) * P ≤ 2 ^ 52 * P := by
    rw [Nat.mul_assoc, Nat.mul_comm _ P]; exact hErr
  have h2 := Nat.le_of_mul_le_mul_right h1 hPos
  omega

private theorem f64Add_bound_le {a b : BitVec 64} {A B : Nat}
    (ha : f64IsFinite a) (hb : f64IsFinite b)
    (hA : (f64Val a).natAbs ≤ A) (hB : (f64Val b).natAbs ≤ B)
    (hALt : A < 2 ^ 1090) (hBLt : B < 2 ^ 1090) :
    f64IsFinite (Arm64.fpAdd64 a b) ∧
    (f64Val (Arm64.fpAdd64 a b)).natAbs ≤ A + B + (A + B) / 2 ^ 52 + 1 := by
  have hSum : (f64Val a).natAbs + (f64Val b).natAbs < 2 ^ 2000 := by
    have hSp : 2 ^ 1091 = 2 * 2 ^ 1090 := two_pow_mul_eq 1091 1 1090 2 rfl rfl
    have h1 : (f64Val a).natAbs + (f64Val b).natAbs < 2 ^ 1091 := by
      rw [hSp]; generalize (2 ^ 1090 : Nat) = P at hALt hBLt ⊢; omega
    exact Nat.lt_trans h1 (two_pow_lt_of_lt 1091 2000 (by decide))
  have h := f64Add_bound ha hb hSum
  refine ⟨h.1, ?_⟩
  have hErr := h.2.2
  have h53 : 2 ^ 53 = 2 * 2 ^ 52 := by decide
  omega

private theorem f64Add_pow2_lt {a b : BitVec 64} {pa pb pr : Nat}
    (ha : f64IsFinite a) (hb : f64IsFinite b)
    (hA : (f64Val a).natAbs < 2 ^ pa) (hB : (f64Val b).natAbs < 2 ^ pb)
    (hLe : pb < pa) (hLo : 10 ≤ pb) (hHi : pa < 1090) (hPr : pa + 1 = pr) :
    f64IsFinite (Arm64.fpAdd64 a b) ∧ (f64Val (Arm64.fpAdd64 a b)).natAbs < 2 ^ pr := by
  subst hPr
  have hAdd := f64Add_bound_le ha hb (Nat.le_of_lt hA) (Nat.le_of_lt hB)
    (two_pow_lt_of_lt pa 1090 hHi) (two_pow_lt_of_lt pb 1090 (by omega))
  refine ⟨hAdd.1, ?_⟩
  have h1 := hAdd.2
  have hSp1 : 2 ^ (pa + 1) = 2 * 2 ^ pa := by rw [Nat.pow_succ, Nat.mul_comm]
  have hSp2 : 2 ^ pa = 2 ^ (pa - pb) * 2 ^ pb := two_pow_split pa (pa - pb) pb (by omega)
  have hGe2 : 2 ≤ 2 ^ (pa - pb) := by
    change 2 ^ 1 ≤ 2 ^ (pa - pb); exact Nat.pow_le_pow_right (by decide) (by omega)
  have hGt10 : 1024 ≤ 2 ^ pb := by
    change 2 ^ 10 ≤ 2 ^ pb; exact Nat.pow_le_pow_right (by decide) hLo
  have hStep : 2 * 2 ^ pb ≤ 2 ^ pa := by rw [hSp2]; exact Nat.mul_le_mul_right _ hGe2
  rw [hSp1]
  generalize (2 ^ pa : Nat) = Pa at h1 hStep ⊢
  generalize (2 ^ pb : Nat) = Pb at h1 hGt10 hStep ⊢
  omega

private theorem f64Mul_pow2_lt {a b : BitVec 64} {pa pb pr : Nat}
    (ha : f64IsFinite a) (hb : f64IsFinite b)
    (hA : (f64Val a).natAbs < 2 ^ pa) (hB : (f64Val b).natAbs < 2 ^ pb)
    (hPa : pa < 1200) (hPb : pb < 1200) (hSum : 1084 ≤ pa + pb) (hPr : pa + pb - 1073 = pr) :
    f64IsFinite (Arm64.fpMul64 a b) ∧ (f64Val (Arm64.fpMul64 a b)).natAbs < 2 ^ pr := by
  subst hPr
  have hProd : (f64Val a).natAbs * (f64Val b).natAbs ≤ 2 ^ (pa + pb - 1074) * 2 ^ 1074 := by
    have h1 := Nat.mul_le_mul (Nat.le_of_lt hA) (Nat.le_of_lt hB)
    have h2 : 2 ^ pa * 2 ^ pb = 2 ^ (pa + pb - 1074) * 2 ^ 1074 := by
      rw [← Nat.pow_add 2 pa pb, ← Nat.pow_add 2 (pa + pb - 1074) 1074]
      exact congrArg (2 ^ ·) (by omega)
    rw [h2] at h1; exact h1
  have hM := f64Mul_abs_le_of_mul_le ha hb
    (Nat.lt_trans hA (two_pow_lt_of_lt pa 1200 hPa))
    (Nat.lt_trans hB (two_pow_lt_of_lt pb 1200 hPb)) hProd
  refine ⟨hM.1, ?_⟩
  have h1 := hM.2
  have hSp : 2 ^ (pa + pb - 1073) = 2 * 2 ^ (pa + pb - 1074) := by
    have hEq : pa + pb - 1073 = (pa + pb - 1074) + 1 := by omega
    rw [hEq, Nat.pow_succ, Nat.mul_comm]
  have hGt : 1024 ≤ 2 ^ (pa + pb - 1074) := by
    change 2 ^ 10 ≤ 2 ^ (pa + pb - 1074); exact Nat.pow_le_pow_right (by decide) (by omega)
  rw [hSp]
  generalize (2 ^ (pa + pb - 1074) : Nat) = P at h1 hGt ⊢
  omega

private theorem f64Zero_add_val {a b : BitVec 64} (ha : f64IsFinite a) (hb : f64IsFinite b)
    (ha0 : f64Val a = 0) : f64Val (Arm64.fpAdd64 a b) = f64Val b := by
  have hAZ : f64IsZero a = true := (f64Val_eq_zero_iff ha).mp ha0
  have hUnp : Arm64.fpFormat64.unpackFp a = .zero a.msb := by
    rw [unpackFp64_eq]; dsimp only
    unfold f64IsZero f64Abs at hAZ
    have hM : (0x7fff_ffff_ffff_ffff#64).toNat = 2 ^ 63 - 1 := by decide
    have hMod : a.toNat % 2 ^ 63 = 0 := by
      have := congrArg BitVec.toNat (beq_iff_eq.mp hAZ)
      rw [BitVec.toNat_and, hM, Nat.and_two_pow_sub_one_eq_mod] at this
      simpa using this
    have hLt := a.isLt
    have he0 : a.toNat / 2 ^ 52 % 2048 = 0 := by omega
    have hf0 : a.toNat % 2 ^ 52 = 0 := by omega
    simp only [he0, hf0, beq_self_eq_true, Bool.and_self, ↓reduceIte]
    have h2047 : (0 == 2047) = false := rfl
    simp only [h2047, Bool.false_eq_true, ↓reduceIte]
    congr 1; rw [BitVec.msb_eq_decide]
    by_cases h63 : 2 ^ 63 ≤ a.toNat
    · have : a.toNat / 2 ^ 63 = 1 := by omega
      rw [this]; simp [h63]
    · have : a.toNat / 2 ^ 63 = 0 := by omega
      rw [this]; simp [h63]
  unfold Arm64.fpAdd64 Arm64.fpAdd
  have hNotNaN : Arm64.processNaNs2 Arm64.fpFormat64 a b = none := by
    unfold Arm64.processNaNs2; rw [hUnp]
    cases hr : Arm64.fpFormat64.unpackFp b with
    | nan _ =>
      have hN := f64IsNaN_of_unpackFp_nan hr
      rw [f64IsFinite_not_nan hb] at hN; cases hN
    | inf _ | zero _ | finite _ _ _ => rfl
  rw [hNotNaN, hUnp]; dsimp only
  cases hr : Arm64.fpFormat64.unpackFp b with
  | zero s =>
    have hP := packZero64_finite_val (if a.msb == s then a.msb else false)
    have hB0 : f64Val b = 0 := by
      rw [unpackFp64_eq] at hr; dsimp only at hr
      split at hr
      · split at hr <;> cases hr
      · split at hr
        · rename_i hZ; simp only [Bool.and_eq_true, beq_iff_eq] at hZ
          have hP := f64Val_eq_parts hb
          rw [hP, hZ.1, hZ.2]; simp
        · cases hr
    rw [hB0]; exact hP.2
  | nan _ | inf _ | finite _ _ _ => rfl

private theorem f64TwoSum_err_bound {a b : BitVec 64} {pa pb ps pe : Nat}
    (ha : f64IsFinite a) (hb : f64IsFinite b)
    (hA : (f64Val a).natAbs < 2 ^ pa) (hB : (f64Val b).natAbs < 2 ^ pb)
    (hLe : pb < pa) (hLo : 10 ≤ pb) (hPaLo : 55 ≤ pa) (hHi : pa < 1087)
    (hPs : pa + 1 = ps) (hPe : pa - 49 = pe) :
    let s := Arm64.fpAdd64 a b
    let e := Arm64.fpAdd64 (Arm64.fpSub64 a s) b
    f64IsFinite s ∧ (f64Val s).natAbs < 2 ^ ps ∧
    2 ^ 53 * (f64Val s - (f64Val a + f64Val b)).natAbs ≤ (f64Val a + f64Val b).natAbs ∧
    f64IsFinite e ∧ (f64Val e).natAbs < 2 ^ pe := by
  subst hPs; subst hPe
  have hS := f64Add_pow2_lt ha hb hA hB hLe hLo (by omega) rfl
  have hSumLt : (f64Val a).natAbs + (f64Val b).natAbs < 2 ^ 2000 := by
    have hSp : 2 ^ (pa + 1) = 2 * 2 ^ pa := by rw [Nat.pow_succ, Nat.mul_comm]
    have hB' : (f64Val b).natAbs < 2 ^ pa := Nat.lt_trans hB (two_pow_lt_of_lt pb pa hLe)
    have h1 : (f64Val a).natAbs + (f64Val b).natAbs < 2 ^ (pa + 1) := by
      rw [hSp]; generalize (2 ^ pa : Nat) = P at hA hB' ⊢; omega
    exact Nat.lt_trans h1 (two_pow_lt_of_lt (pa + 1) 2000 (by omega))
  have hSErr := (f64Add_bound ha hb hSumLt).2.2
  have hSubSum : (f64Val a).natAbs + (f64Val (Arm64.fpAdd64 a b)).natAbs < 2 ^ 2000 := by
    have hSp : 2 ^ (pa + 2) = 2 * 2 ^ (pa + 1) := by rw [Nat.pow_succ, Nat.mul_comm]
    have hA' : (f64Val a).natAbs < 2 ^ (pa + 1) := Nat.lt_trans hA (two_pow_lt_of_lt pa (pa + 1) (by omega))
    have hS2 := hS.2
    have h1 : (f64Val a).natAbs + (f64Val (Arm64.fpAdd64 a b)).natAbs < 2 ^ (pa + 2) := by
      rw [hSp]; generalize (2 ^ (pa + 1) : Nat) = P at hA' hS2 ⊢; omega
    exact Nat.lt_trans h1 (two_pow_lt_of_lt (pa + 2) 2000 (by omega))
  have hSub := f64Sub_bound ha hS.1 hSubSum
  have hDB : (f64Val (Arm64.fpSub64 a (Arm64.fpAdd64 a b))).natAbs < 2 ^ (pa + 3) := by
    have hSubErr := hSub.2.2
    have hSp1 : 2 ^ (pa + 3) = 4 * 2 ^ (pa + 1) := two_pow_mul_eq (pa + 3) 2 (pa + 1) 4 (by omega) rfl
    have hSp2 : 2 ^ (pa + 1) = 2 * 2 ^ pa := by rw [Nat.pow_succ, Nat.mul_comm]
    have hS2 := hS.2
    rw [hSp1, hSp2]; rw [hSp2] at hS2
    generalize (2 ^ pa : Nat) = P at hA hS2 ⊢; omega
  have hAddSum : (f64Val (Arm64.fpSub64 a (Arm64.fpAdd64 a b))).natAbs + (f64Val b).natAbs < 2 ^ 2000 := by
    have hSp : 2 ^ (pa + 4) = 2 * 2 ^ (pa + 3) := by rw [Nat.pow_succ, Nat.mul_comm]
    have hB' : (f64Val b).natAbs < 2 ^ (pa + 3) := Nat.lt_trans hB (two_pow_lt_of_lt pb (pa + 3) (by omega))
    have h1 : (f64Val (Arm64.fpSub64 a (Arm64.fpAdd64 a b))).natAbs + (f64Val b).natAbs < 2 ^ (pa + 4) := by
      rw [hSp]; generalize (2 ^ (pa + 3) : Nat) = P at hDB hB' ⊢; omega
    exact Nat.lt_trans h1 (two_pow_lt_of_lt (pa + 4) 2000 (by omega))
  have hAdd := f64Add_bound hSub.1 hb hAddSum
  refine ⟨hS.1, hS.2, hSErr, hAdd.1, ?_⟩
  have hSubErr := hSub.2.2
  have hAddErr := hAdd.2.2
  have hSp1 : 2 ^ (pa + 1) = 2 ^ 50 * 2 ^ (pa - 49) := two_pow_split (pa + 1) 50 (pa - 49) (by omega)
  have hSp2 : 2 ^ pa = 2 ^ 49 * 2 ^ (pa - 49) := two_pow_split pa 49 (pa - 49) (by omega)
  have hB' : (f64Val b).natAbs < 2 ^ pa := Nat.lt_trans hB (two_pow_lt_of_lt pb pa hLe)
  have hS2 := hS.2
  rw [hSp1] at hS2; rw [hSp2] at hA hB'
  have h53 : 2 ^ 53 = 8 * 2 ^ 50 := by decide
  generalize (2 ^ (pa - 49) : Nat) = Q at hA hB' hS2 ⊢
  omega

/-- Pure expression tree of `pow`'s `log_inline` (`+002c .. +0100`), returning `(hi, lo)`. -/
@[expose] def powLogInlineHiLo (x9 : BitVec 64) : BitVec 64 × BitVec 64 :=
  let x8_1 := x9 + 0xc019_6aab_0000_0000#64
  let kBv := (x8_1.sshiftRight 52).truncate 32
  let idx := ((x8_1 >>> 45) &&& 0x7f#64).toNat
  let z := x9 - (x8_1 &&& 0xfff0_0000_0000_0000#64)
  let kd := Arm64.evalIntToFp64_32 false kBv
  let d3_0 := Arm64.fpMul64 kd powLogLn2Hi
  let d0_0 := Arm64.fpMul64 kd powLogLn2Lo
  let r := Arm64.fpFma64 0xbff0_0000_0000_0000#64 z (powLogInvc idx)
  let d3_1 := Arm64.fpAdd64 d3_0 (powLogC idx)
  let d7_0 := Arm64.fpMul64 r powLogPoly6
  let d17_0 := Arm64.fpMul64 r powLogPoly4
  let d0_1 := Arm64.fpAdd64 d0_0 (powLogTail idx)
  let d6_0 := Arm64.fpMul64 powLogPoly0 r
  let d19 := Arm64.fpAdd64 d3_1 r
  let d7_1 := Arm64.fpAdd64 powLogPoly5 d7_0
  let d20 := Arm64.fpMul64 r d6_0
  let d5_0 := Arm64.fpAdd64 powLogPoly3 d17_0
  let d3_2 := Arm64.fpSub64 d3_1 d19
  let d17_1 := Arm64.fpMul64 r powLogPoly2
  let d7_2 := Arm64.fpMul64 d20 d7_1
  let d16 := Arm64.fpAdd64 d19 d20
  let d6_1 := Arm64.fpFma64 (f64Neg d20) d6_0 r
  let d3_3 := Arm64.fpAdd64 d3_2 r
  let d2_1 := Arm64.fpMul64 r d20
  let d4_0 := Arm64.fpAdd64 powLogPoly1 d17_1
  let d5_1 := Arm64.fpAdd64 d5_0 d7_2
  let d7_3 := Arm64.fpSub64 d19 d16
  let d0_2 := Arm64.fpAdd64 d0_1 d3_3
  let d5_2 := Arm64.fpMul64 d20 d5_1
  let d3_4 := Arm64.fpAdd64 d7_3 d20
  let d0_3 := Arm64.fpAdd64 d0_2 d6_1
  let d4_1 := Arm64.fpAdd64 d4_0 d5_2
  let d0_4 := Arm64.fpAdd64 d0_3 d3_4
  let d2_2 := Arm64.fpMul64 d2_1 d4_1
  let d0_5 := Arm64.fpAdd64 d0_4 d2_2
  let hi := Arm64.fpAdd64 d16 d0_5
  let lo := Arm64.fpAdd64 (Arm64.fpSub64 d16 hi) d0_5
  (hi, lo)

private theorem int_ofNat_mul (a b : Nat) : Int.ofNat (a * b) = Int.ofNat a * Int.ofNat b := rfl

private theorem sshiftRight52_truncate32_natAbs_le_1074 (v : BitVec 64)
    (h : v.toNat < 1075 * 2 ^ 52 ∨ 3022 * 2 ^ 52 ≤ v.toNat) :
    ((v.sshiftRight 52).truncate 32).toInt.natAbs ≤ 1074 := by
  have hvLt : v.toNat < 2 ^ 64 := v.isLt
  have hSshrToInt : (v.sshiftRight 52).toInt = v.toInt / ((2 ^ 52 : Nat) : Int) := by
    rw [BitVec.toInt_sshiftRight, Int.shiftRight_eq_div_pow]
  have hBnd : -1074 ≤ (v.sshiftRight 52).toInt ∧ (v.sshiftRight 52).toInt ≤ 1074 := by
    rw [hSshrToInt]; unfold BitVec.toInt
    rcases h with hLo | hHi
    · have h2 : 2 * v.toNat < 2 ^ 64 := by omega
      simp only [h2, ↓reduceIte]; omega
    · have h2 : ¬ (2 * v.toNat < 2 ^ 64) := by omega
      simp only [h2, ↓reduceIte]; omega
  have hEq : ((v.sshiftRight 52).truncate 32).toInt = (v.sshiftRight 52).toInt := by
    have hDef64 : (v.sshiftRight 52).toInt =
        if 2 * (v.sshiftRight 52).toNat < 2 ^ 64 then Int.ofNat (v.sshiftRight 52).toNat
        else Int.ofNat (v.sshiftRight 52).toNat - 2 ^ 64 := rfl
    have hLt64 := (v.sshiftRight 52).isLt
    have hTrunc : ((v.sshiftRight 52).truncate 32).toNat = (v.sshiftRight 52).toNat % 2 ^ 32 :=
      BitVec.toNat_setWidth 32 (v.sshiftRight 52)
    unfold BitVec.toInt; rw [hTrunc]
    by_cases h2 : 2 * (v.sshiftRight 52).toNat < 2 ^ 64
    · simp only [h2, ↓reduceIte, Int.ofNat_eq_natCast] at hDef64
      have hSmall : (v.sshiftRight 52).toNat ≤ 1074 := by omega
      rw [Nat.mod_eq_of_lt (by omega)]
      have h2' : 2 * (v.sshiftRight 52).toNat < 2 ^ 32 := by omega
      simp only [h2', ↓reduceIte]; omega
    · simp only [h2, ↓reduceIte, Int.ofNat_eq_natCast] at hDef64
      have hBig : 2 ^ 64 - 1074 ≤ (v.sshiftRight 52).toNat := by omega
      have hMod : (v.sshiftRight 52).toNat % 2 ^ 32 = (v.sshiftRight 52).toNat - (2 ^ 64 - 2 ^ 32) := by omega
      rw [hMod]
      have h2' : ¬ (2 * ((v.sshiftRight 52).toNat - (2 ^ 64 - 2 ^ 32)) < 2 ^ 32) := by omega
      simp only [h2', ↓reduceIte]; omega
  rw [hEq]; omega

/-- On normal positive `x9` (`0x0010... ≤ x9 < 0x7ff0...`), extracted `|k| ≤ 1074`. -/
theorem pow_normal_x9_k_bound {x9 : BitVec 64}
    (hLo : 0x0010_0000_0000_0000#64 ≤ x9) (hHi : x9 < 0x7ff0_0000_0000_0000#64) :
    (((x9 + 0xc019_6aab_0000_0000#64).sshiftRight 52).truncate 32).toInt.natAbs ≤ 1074 := by
  apply sshiftRight52_truncate32_natAbs_le_1074
  have hXLo : 2 ^ 52 ≤ x9.toNat := by
    rw [BitVec.le_def] at hLo
    have hC : (0x0010_0000_0000_0000#64).toNat = 2 ^ 52 := by decide
    rw [hC] at hLo; exact hLo
  have hXHi : x9.toNat < 2047 * 2 ^ 52 := by
    rw [BitVec.lt_def] at hHi
    have hC : (0x7ff0_0000_0000_0000#64).toNat = 2047 * 2 ^ 52 := by decide
    rw [hC] at hHi; exact hHi
  rw [BitVec.toNat_add]
  have hOff : (0xc019_6aab_0000_0000#64).toNat = 0xc019_6aab_0000_0000 := by decide
  rw [hOff]
  by_cases hlt : x9.toNat < 0x3fe6_9555_0000_0000
  · right
    rw [Nat.mod_eq_of_lt (by omega)]; omega
  · left
    have hSub : x9.toNat + 0xc019_6aab_0000_0000 = 2 ^ 64 + (x9.toNat - 0x3fe6_9555_0000_0000) := by omega
    rw [hSub, Nat.add_mod_left, Nat.mod_eq_of_lt (by omega)]; omega

private theorem pow_subnormal_finish (u : BitVec 64)
    (hLo : 2 ^ 52 ≤ u.toNat) (hHi : u.toNat < 53 * 2 ^ 52) :
    (((u + 0xbcd9_6aab_0000_0000#64).sshiftRight 52).truncate 32).toInt.natAbs ≤ 1074 := by
  apply sshiftRight52_truncate32_natAbs_le_1074
  right
  rw [BitVec.toNat_add]
  have hC : (0xbcd9_6aab_0000_0000#64).toNat = 0xbcd9_6aab_0000_0000 := by decide
  rw [hC, Nat.mod_eq_of_lt (by omega)]; omega

/-- On subnormal-scaled `x9`, extracted `|k| ≤ 1074`. -/
theorem pow_subnormal_x9_k_bound {x : BitVec 64}
    (hNz : f64IsZero x = false) (hSub : (x.toNat >>> 52) % 2048 = 0) :
    let x8 := f64Abs (Arm64.fpMul64 x 0x4330_0000_0000_0000#64)
    let x9 := x8 + 0xfcc0_0000_0000_0000#64
    (((x9 + 0xc019_6aab_0000_0000#64).sshiftRight 52).truncate 32).toInt.natAbs ≤ 1074 := by
  dsimp only
  have hFinX : f64IsFinite x := by
    unfold f64IsFinite f64Abs f64PosInf
    rw [BitVec.lt_def, BitVec.toNat_and]
    have hm : (0x7fff_ffff_ffff_ffff#64).toNat = 2 ^ 63 - 1 := by decide
    have hi : (0x7ff0_0000_0000_0000#64).toNat = 2047 * 2 ^ 52 := by decide
    rw [hm, hi, Nat.and_two_pow_sub_one_eq_mod]
    simp only [Nat.shiftRight_eq_div_pow] at hSub
    have := x.isLt; omega
  have hFinS : f64IsFinite 0x4330_0000_0000_0000#64 := by
    unfold f64IsFinite f64Abs f64PosInf; decide
  have hValS : f64Val 0x4330_0000_0000_0000#64 = Int.ofNat (2 ^ 52 * 2 ^ 1074) := by
    have hP := f64Val_eq_parts hFinS; dsimp only at hP
    have he : (0x4330_0000_0000_0000#64).toNat / 2 ^ 52 % 2 ^ 11 = 1075 := by decide
    have hf : (0x4330_0000_0000_0000#64).toNat % 2 ^ 52 = 0 := by decide
    have hs : f64Sign 0x4330_0000_0000_0000#64 = false := by decide
    rw [hP, he, hf, hs]
    have hIf : ∀ (n : Nat) (a b : Nat), n ≠ 0 → (if n = 0 then a else b) = b := fun n a b h => by simp [h]
    have hIfF : ∀ (a b : Int), (if false = true then a else b) = b := fun a b => rfl
    have hSub : 1075 - 1 = 1074 := rfl
    rw [hIfF, hIf 1075 _ _ (by decide), Nat.add_zero, hSub]
  have hXValPos : 1 ≤ (f64Val x).natAbs ∧ (f64Val x).natAbs < 2 ^ 52 := by
    have hP := f64Val_eq_parts hFinX; dsimp only at hP
    simp only [Nat.shiftRight_eq_div_pow] at hSub
    have hNzV : f64Val x ≠ 0 := fun h0 => by
      have := (f64Val_eq_zero_iff hFinX).mp h0; rw [hNz] at this; cases this
    rw [hP, hSub] at hNzV ⊢
    simp only [↓reduceIte] at hNzV ⊢
    have hfLt : x.toNat % 2 ^ 52 < 2 ^ 52 := Nat.mod_lt _ (by decide)
    cases f64Sign x <;>
      simp only [↓reduceIte, Bool.false_eq_true, Int.natAbs_neg, Int.ofNat_eq_natCast] at hNzV ⊢ <;>
      omega
  have hM := fpMul64_finite_props hFinX hFinS
  dsimp only at hM
  have hProdGe : 2 ^ 52 * 2 ^ 1074 ≤ (f64Val x * f64Val 0x4330_0000_0000_0000#64).natAbs := by
    rw [Int.natAbs_mul, hValS, int_ofNat_natAbs]
    exact Nat.le_mul_of_pos_left _ (by omega)
  have hProdLt : (f64Val x * f64Val 0x4330_0000_0000_0000#64).natAbs < 2 ^ 2097 * 2 ^ 1074 := by
    rw [Int.natAbs_mul, hValS, int_ofNat_natAbs]
    have hPos := Nat.two_pow_pos 1074
    have hLt104 := two_pow_lt_of_lt 104 2097 (by decide)
    have hPos52 : 0 < 2 ^ 52 := by decide
    have h2 : 2 ^ 52 * 2 ^ 52 = 2 ^ 104 := by decide
    generalize (2 ^ 1074 : Nat) = P at hPos ⊢
    generalize (2 ^ 2097 : Nat) = Q at hLt104 ⊢
    have h1 : (f64Val x).natAbs * (2 ^ 52 * P) < (2 ^ 52 * 2 ^ 52) * P := by
      rw [Nat.mul_assoc]; exact Nat.mul_lt_mul_of_pos_right hXValPos.2 (Nat.mul_pos hPos52 hPos)
    rw [h2] at h1
    exact Nat.lt_trans h1 (Nat.mul_lt_mul_of_pos_right hLt104 hPos)
  have hB := hM.2.2 hProdLt
  have hErr := hB.2.2 hProdGe
  rw [int_pow2_eq_ofNat 1074, hValS] at hErr
  have hProdEq : f64Val x * Int.ofNat (2 ^ 52 * 2 ^ 1074) =
      Int.ofNat (2 ^ 1074) * (f64Val x * Int.ofNat (2 ^ 52)) := by
    generalize (2 ^ 1074 : Nat) = P
    rw [int_ofNat_mul, ← Int.mul_assoc, Int.mul_comm _ (Int.ofNat P)]
  rw [hProdEq, ← Int.mul_sub, Int.natAbs_mul, Int.natAbs_mul, int_ofNat_natAbs] at hErr
  have hCancel : 2 ^ 53 * (f64Val (Arm64.fpMul64 x 0x4330_0000_0000_0000#64) -
      f64Val x * Int.ofNat (2 ^ 52)).natAbs ≤ (f64Val x).natAbs * 2 ^ 52 := by
    have hLHS : 2 ^ 53 * (2 ^ 1074 * (f64Val (Arm64.fpMul64 x 0x4330_0000_0000_0000#64) -
        f64Val x * Int.ofNat (2 ^ 52)).natAbs) =
        (2 ^ 53 * (f64Val (Arm64.fpMul64 x 0x4330_0000_0000_0000#64) -
        f64Val x * Int.ofNat (2 ^ 52)).natAbs) * 2 ^ 1074 := by
      generalize (2 ^ 1074 : Nat) = P
      rw [← Nat.mul_assoc, Nat.mul_comm (2 ^ 53), Nat.mul_assoc, Nat.mul_comm P]
    have hRHS : 2 ^ 1074 * (f64Val x * Int.ofNat (2 ^ 52)).natAbs =
        ((f64Val x).natAbs * 2 ^ 52) * 2 ^ 1074 := by
      generalize (2 ^ 1074 : Nat) = P
      rw [Int.natAbs_mul, int_ofNat_natAbs]; exact Nat.mul_comm P _
    rw [hLHS, hRHS] at hErr
    exact Nat.le_of_mul_le_mul_right hErr (Nat.two_pow_pos 1074)
  have hScaledBounds : 2 ^ 52 ≤ (f64Val (Arm64.fpMul64 x 0x4330_0000_0000_0000#64)).natAbs ∧
      (f64Val (Arm64.fpMul64 x 0x4330_0000_0000_0000#64)).natAbs < 2 ^ 104 := by
    have hAbsProd : (f64Val x * Int.ofNat (2 ^ 52)).natAbs = (f64Val x).natAbs * 2 ^ 52 := by
      rw [Int.natAbs_mul]; rfl
    have h53 : 2 ^ 53 = 2 * 2 ^ 52 := by decide
    have hErrLe : 2 * (f64Val (Arm64.fpMul64 x 0x4330_0000_0000_0000#64) -
        f64Val x * Int.ofNat (2 ^ 52)).natAbs ≤ (f64Val x).natAbs := by
      rw [h53, Nat.mul_comm 2 (2 ^ 52), Nat.mul_assoc, Nat.mul_comm (f64Val x).natAbs (2 ^ 52)] at hCancel
      exact Nat.le_of_mul_le_mul_left hCancel (by decide)
    have hTri1 : (f64Val x * Int.ofNat (2 ^ 52)).natAbs ≤
        (f64Val (Arm64.fpMul64 x 0x4330_0000_0000_0000#64)).natAbs +
        (f64Val (Arm64.fpMul64 x 0x4330_0000_0000_0000#64) - f64Val x * Int.ofNat (2 ^ 52)).natAbs := by omega
    have hTri2 : (f64Val (Arm64.fpMul64 x 0x4330_0000_0000_0000#64)).natAbs ≤
        (f64Val x * Int.ofNat (2 ^ 52)).natAbs +
        (f64Val (Arm64.fpMul64 x 0x4330_0000_0000_0000#64) - f64Val x * Int.ofNat (2 ^ 52)).natAbs := by omega
    rw [hAbsProd] at hTri1 hTri2
    have h104 : 2 ^ 104 = 2 ^ 52 * 2 ^ 52 := by decide
    omega
  let d := Arm64.fpMul64 x 0x4330_0000_0000_0000#64
  have hX8Lo : 0x0010_0000_0000_0000#64 ≤ f64Abs d := by
    by_cases h : 0x0010_0000_0000_0000#64 ≤ f64Abs d
    · exact h
    · exfalso
      have hLt : f64Abs d < BitVec.ofNat 64 (1 <<< 52) := by
        rw [BitVec.le_def] at h; rw [BitVec.lt_def]
        have hEq : (0x0010_0000_0000_0000#64).toNat = (BitVec.ofNat 64 (1 <<< 52)).toNat := by decide
        omega
      have hBnd := f64Val_bound_lt_pow2 (e := 1) (by decide) (by decide) hLt
      dsimp only [d] at hBnd; omega
  have hX8Hi : f64Abs d < 0x0350_0000_0000_0000#64 := by
    by_cases h : f64Abs d < 0x0350_0000_0000_0000#64
    · exact h
    · exfalso
      have hGe : BitVec.ofNat 64 (53 <<< 52) ≤ f64Abs d := by
        rw [BitVec.lt_def] at h; rw [BitVec.le_def]
        have hEq : (0x0350_0000_0000_0000#64).toNat = (BitVec.ofNat 64 (53 <<< 52)).toNat := by decide
        omega
      have hBnd := f64Val_bound_ge_pow2 (e := 53) (by decide) (by decide) hB.1 hGe
      omega
  have hAssoc : (f64Abs d + 0xfcc0_0000_0000_0000#64) + 0xc019_6aab_0000_0000#64 =
      f64Abs d + 0xbcd9_6aab_0000_0000#64 := by rw [BitVec.add_assoc]; congr 1
  rw [hAssoc]
  have hLoN : 2 ^ 52 ≤ (f64Abs d).toNat := by
    rw [BitVec.le_def] at hX8Lo
    have hC : (0x0010_0000_0000_0000#64).toNat = 2 ^ 52 := by decide
    rw [hC] at hX8Lo; exact hX8Lo
  have hHiN : (f64Abs d).toNat < 53 * 2 ^ 52 := by
    rw [BitVec.lt_def] at hX8Hi
    have hC : (0x0350_0000_0000_0000#64).toNat = 53 * 2 ^ 52 := by decide
    rw [hC] at hX8Hi; exact hX8Hi
  exact pow_subnormal_finish (f64Abs d) hLoN hHiN

private theorem pow_log_z_bounds (x9 : BitVec 64) :
    let x8_1 := x9 + 0xc019_6aab_0000_0000#64
    let idx := ((x8_1 >>> 45) &&& 0x7f#64).toNat
    let z := x9 - (x8_1 &&& 0xfff0_0000_0000_0000#64)
    idx < 128 ∧ powLogZLo idx ≤ z ∧ z < powLogZHi idx ∧
    f64IsFinite z ∧ f64Sign z = false ∧
    f64Val (powLogZLo idx) ≤ f64Val z ∧ f64Val z < f64Val (powLogZHi idx) := by
  let x8_1 := x9 + 0xc019_6aab_0000_0000#64
  let idx := ((x8_1 >>> 45) &&& 0x7f#64).toNat
  let z := x9 - (x8_1 &&& 0xfff0_0000_0000_0000#64)
  have hIdxLt : idx < 128 := by
    dsimp only [idx]; rw [BitVec.toNat_and]
    have h7f : (0x7f#64).toNat = 2 ^ 7 - 1 := by decide
    rw [h7f, Nat.and_two_pow_sub_one_eq_mod]; exact Nat.mod_lt _ (by decide)
  have hZEq : z = 0x3fe6_9555_0000_0000#64 + (x8_1 &&& 0x000f_ffff_ffff_ffff#64) := by
    have hAddX9 : x9 = x8_1 + 0x3fe6_9555_0000_0000#64 := by
      dsimp only [x8_1]; rw [BitVec.add_assoc]
      have h0 : (0xc019_6aab_0000_0000#64 + 0x3fe6_9555_0000_0000#64) = 0#64 := by decide
      rw [h0, BitVec.add_zero]
    have hSplit : ∀ v : BitVec 64, v = (v &&& 0xfff0_0000_0000_0000#64) + (v &&& 0x000f_ffff_ffff_ffff#64) := by
      intro v
      have hOr : (v &&& 0xfff0_0000_0000_0000#64) ||| (v &&& 0x000f_ffff_ffff_ffff#64) = v := by
        apply BitVec.eq_of_getLsbD_eq; intro i hi
        have hM : ((0xfff0_0000_0000_0000#64).getLsbD i || (0x000f_ffff_ffff_ffff#64).getLsbD i) = true := by
          have : (0xfff0_0000_0000_0000#64 ||| 0x000f_ffff_ffff_ffff#64) = BitVec.allOnes 64 := by decide
          rw [← BitVec.getLsbD_or, this, BitVec.getLsbD_allOnes]; exact decide_eq_true hi
        simp only [BitVec.getLsbD_or, BitVec.getLsbD_and]
        cases h1 : v.getLsbD i <;> cases h2 : (0xfff0_0000_0000_0000#64).getLsbD i <;>
          cases h3 : (0x000f_ffff_ffff_ffff#64).getLsbD i <;> simp_all
      have hDisj : (v &&& 0xfff0_0000_0000_0000#64) &&& (v &&& 0x000f_ffff_ffff_ffff#64) = 0#64 := by
        apply BitVec.eq_of_getLsbD_eq; intro i hi
        have hM : ((0xfff0_0000_0000_0000#64).getLsbD i && (0x000f_ffff_ffff_ffff#64).getLsbD i) = false := by
          have : (0xfff0_0000_0000_0000#64 &&& 0x000f_ffff_ffff_ffff#64) = 0#64 := by decide
          rw [← BitVec.getLsbD_and, this, BitVec.getLsbD_zero]
        simp only [BitVec.getLsbD_and, BitVec.getLsbD_zero]
        cases h1 : v.getLsbD i <;> cases h2 : (0xfff0_0000_0000_0000#64).getLsbD i <;>
          cases h3 : (0x000f_ffff_ffff_ffff#64).getLsbD i <;> simp_all
      exact hOr.symm.trans (BitVec.add_eq_or_of_and_eq_zero _ _ hDisj).symm
    have hSubCancel : ∀ a b : BitVec 64, (a + b) - a = b := by
      intro a b
      apply BitVec.eq_of_toNat_eq
      simp only [BitVec.toNat_sub, BitVec.toNat_add]
      have ha := a.isLt; have hb := b.isLt; omega
    dsimp only [z]
    rw [hAddX9]
    have hSp := hSplit x8_1
    calc x8_1 + 0x3fe6_9555_0000_0000#64 - (x8_1 &&& 0xfff0_0000_0000_0000#64)
        = ((x8_1 &&& 0xfff0_0000_0000_0000#64) + (x8_1 &&& 0x000f_ffff_ffff_ffff#64)) +
            0x3fe6_9555_0000_0000#64 - (x8_1 &&& 0xfff0_0000_0000_0000#64) := by rw [← hSp]
      _ = (x8_1 &&& 0xfff0_0000_0000_0000#64) +
            ((x8_1 &&& 0x000f_ffff_ffff_ffff#64) + 0x3fe6_9555_0000_0000#64) -
            (x8_1 &&& 0xfff0_0000_0000_0000#64) := by rw [BitVec.add_assoc]
      _ = (x8_1 &&& 0x000f_ffff_ffff_ffff#64) + 0x3fe6_9555_0000_0000#64 :=
            hSubCancel _ _
      _ = 0x3fe6_9555_0000_0000#64 + (x8_1 &&& 0x000f_ffff_ffff_ffff#64) := BitVec.add_comm _ _
  have hLowEq : (x8_1 &&& 0x000f_ffff_ffff_ffff#64).toNat = x8_1.toNat % 2 ^ 52 := by
    rw [BitVec.toNat_and]
    have hm : (0x000f_ffff_ffff_ffff#64).toNat = 2 ^ 52 - 1 := by decide
    rw [hm, Nat.and_two_pow_sub_one_eq_mod]
  have hIdxEq : idx = (x8_1.toNat % 2 ^ 52) / 2 ^ 45 := by
    dsimp only [idx]
    rw [BitVec.toNat_and, BitVec.toNat_ushiftRight]
    have h7f : (0x7f#64).toNat = 2 ^ 7 - 1 := by decide
    rw [h7f, Nat.and_two_pow_sub_one_eq_mod, Nat.shiftRight_eq_div_pow]
    have h52 : 2 ^ 52 = 2 ^ 45 * 2 ^ 7 := by decide
    rw [h52]; omega
  have hRem : idx * 2 ^ 45 ≤ x8_1.toNat % 2 ^ 52 ∧ x8_1.toNat % 2 ^ 52 < (idx + 1) * 2 ^ 45 := by
    rw [hIdxEq]; omega
  have hZToNat : z.toNat = 0x3fe6_9555_0000_0000 + x8_1.toNat % 2 ^ 52 := by
    rw [hZEq, BitVec.toNat_add, hLowEq]
    have hC : (0x3fe6_9555_0000_0000#64).toNat = 0x3fe6_9555_0000_0000 := by decide
    have hM : x8_1.toNat % 2 ^ 52 < 2 ^ 52 := Nat.mod_lt _ (by decide)
    rw [hC]; omega
  have hZLoN : (powLogZLo idx).toNat = 0x3fe6_9555_0000_0000 + idx * 2 ^ 45 := by
    unfold powLogZLo; rw [BitVec.toNat_add, BitVec.toNat_shiftLeft]
    simp only [BitVec.toNat_ofNat, Nat.shiftLeft_eq]; omega
  have hZHiN : (powLogZHi idx).toNat = 0x3fe6_9555_0000_0000 + (idx + 1) * 2 ^ 45 := by
    unfold powLogZHi; rw [BitVec.toNat_add, BitVec.toNat_shiftLeft]
    simp only [BitVec.toNat_ofNat, Nat.shiftLeft_eq]; omega
  have hLe : powLogZLo idx ≤ z := by rw [BitVec.le_def, hZLoN, hZToNat]; omega
  have hLt : z < powLogZHi idx := by rw [BitVec.lt_def, hZToNat, hZHiN]; omega
  have hMod52Lt : x8_1.toNat % 2 ^ 52 < 2 ^ 52 := Nat.mod_lt _ (by decide)
  have hZLt63 : z.toNat < 0x7ff0_0000_0000_0000 := by omega
  have hLoLt63 : (powLogZLo idx).toNat < 0x7ff0_0000_0000_0000 := by omega
  have hHiLt63 : (powLogZHi idx).toNat < 0x7ff0_0000_0000_0000 := by omega
  have hAbsOfPos : ∀ u : BitVec 64, u.toNat < 2 ^ 63 → f64Abs u = u ∧ f64Sign u = false := by
    intro u hu; refine ⟨?_, ?_⟩
    · apply BitVec.eq_of_toNat_eq; unfold f64Abs; rw [BitVec.toNat_and]
      have hm : (0x7fff_ffff_ffff_ffff#64).toNat = 2 ^ 63 - 1 := by decide
      rw [hm, Nat.and_two_pow_sub_one_eq_mod]; exact Nat.mod_eq_of_lt hu
    · unfold f64Sign; rw [BitVec.getLsbD]; exact Nat.testBit_lt_two_pow hu
  have hFinOfLt : ∀ u : BitVec 64, u.toNat < 0x7ff0_0000_0000_0000 → f64IsFinite u := by
    intro u hu; unfold f64IsFinite f64PosInf
    rw [(hAbsOfPos u (by omega)).1, BitVec.lt_def]; simpa using hu
  have hFinZ := hFinOfLt z (by omega)
  have hFinLo := hFinOfLt (powLogZLo idx) (by omega)
  have hFinHi := hFinOfLt (powLogZHi idx) (by omega)
  have hValNonneg : ∀ u : BitVec 64, f64IsFinite u → f64Sign u = false →
      f64Val u = Int.ofNat (f64Val u).natAbs := by
    intro u hF hS
    have hP := f64Val_eq_parts hF; rw [hP, hS]; simp only [Bool.false_eq_true, ↓reduceIte]; rfl
  have hValLe : f64Val (powLogZLo idx) ≤ f64Val z := by
    rw [hValNonneg _ hFinLo (hAbsOfPos _ (by omega)).2, hValNonneg _ hFinZ (hAbsOfPos _ (by omega)).2]
    by_cases heq : powLogZLo idx = z
    · rw [heq]; exact Int.le_refl _
    · have hLtAbs : f64Abs (powLogZLo idx) < f64Abs z := by
        rw [(hAbsOfPos _ (by omega)).1, (hAbsOfPos _ (by omega)).1, BitVec.lt_def]
        rw [BitVec.le_def] at hLe
        have : (powLogZLo idx).toNat ≠ z.toNat := fun h => heq (BitVec.eq_of_toNat_eq h)
        omega
      exact Int.ofNat_le.mpr (Nat.le_of_lt ((f64Abs_lt_iff_val_lt hFinLo hFinZ).mp hLtAbs))
  have hValLt : f64Val z < f64Val (powLogZHi idx) := by
    rw [hValNonneg _ hFinZ (hAbsOfPos _ (by omega)).2, hValNonneg _ hFinHi (hAbsOfPos _ (by omega)).2]
    have hLtAbs : f64Abs z < f64Abs (powLogZHi idx) := by
      rw [(hAbsOfPos _ (by omega)).1, (hAbsOfPos _ (by omega)).1]; exact hLt
    exact Int.ofNat_lt.mpr ((f64Abs_lt_iff_val_lt hFinZ hFinHi).mp hLtAbs)
  exact ⟨hIdxLt, hLe, hLt, hFinZ, (hAbsOfPos z (Nat.lt_trans hZLt63 (by decide))).2, hValLe, hValLt⟩

private theorem nat_tri_int (a b : Int) : a.natAbs ≤ (a - b).natAbs + b.natAbs := by omega

private theorem nat_comb_lt51 {a b c d e f : Nat}
    (h1 : a ≤ b + c) (h2 : b ≤ d + f) (h3 : d < e) (h4 : c < 2 ^ 51 * e) :
    a < 2 ^ 51 * e + e + f := by omega

private theorem pow_log_r_props {z invc : BitVec 64}
    (hFinZ : f64IsFinite z) (hFinInvc : f64IsFinite invc)
    (hRExactB : (f64Val z * f64Val invc - Int.ofNat (2 ^ 2148)).natAbs < 2 ^ 2141) :
    let r := Arm64.fpFma64 0xbff0_0000_0000_0000#64 z invc
    f64IsFinite r ∧
    2 ^ 51 * (Int.ofNat (2 ^ 1074) * f64Val r - (f64Val z * f64Val invc - Int.ofNat (2 ^ 2148))).natAbs ≤
      (f64Val z * f64Val invc - Int.ofNat (2 ^ 2148)).natAbs + 2 ^ 51 * 2 ^ 1074 ∧
    (f64Val r).natAbs < 2 ^ 1068 := by
  have hFinNeg1 : f64IsFinite 0xbff0_0000_0000_0000#64 := by
    unfold f64IsFinite f64Abs f64PosInf; decide
  have hValNeg1 : f64Val 0xbff0_0000_0000_0000#64 = -Int.ofNat (2 ^ 1074) := by
    have hEq : (0xbff0_0000_0000_0000#64 : BitVec 64) = f64Neg f64One := by decide
    rw [hEq, f64Val_neg f64IsFinite_one, f64Val_one]
  have hNeg1B : (f64Val 0xbff0_0000_0000_0000#64).natAbs < 2 ^ 1974 := by
    rw [hValNeg1, Int.natAbs_neg, int_ofNat_natAbs]
    exact two_pow_lt_of_lt 1074 1974 (by decide)
  have hZInvcB : (f64Val z * f64Val invc).natAbs < 2 ^ 1974 * 2 ^ 1074 := by
    have h1 : (f64Val z * f64Val invc).natAbs ≤ 2 ^ 2148 + 2 ^ 2141 := by
      have hT := nat_tri_int (f64Val z * f64Val invc) (Int.ofNat (2 ^ 2148))
      rw [int_ofNat_natAbs] at hT
      have hL := Nat.le_of_lt hRExactB
      generalize (2 ^ 2148 : Nat) = P at hT hL ⊢
      rw [Nat.add_comm] at hT
      exact Nat.le_trans hT (Nat.add_le_add_left hL P)
    have h2 : 2 ^ 2148 + 2 ^ 2141 < 2 ^ 2149 := by
      have hLt := two_pow_lt_of_lt 2141 2148 (by decide)
      rw [two_pow_mul_eq 2149 1 2148 2 rfl rfl]
      generalize (2 ^ 2148 : Nat) = P1 at hLt ⊢
      generalize (2 ^ 2141 : Nat) = P2 at hLt ⊢; omega
    rw [(two_pow_split 3048 1974 1074).symm]
    exact Nat.lt_of_le_of_lt h1 (Nat.lt_trans h2 (two_pow_lt_of_lt 2149 3048 (by decide)))
  have hF := fpFma64_finite_props hFinNeg1 hFinZ hFinInvc hNeg1B hZInvcB
  dsimp only at hF
  have hExEq : f64Val 0xbff0_0000_0000_0000#64 * Int.ofNat (2 ^ 1074) + f64Val z * f64Val invc =
      f64Val z * f64Val invc - Int.ofNat (2 ^ 2148) := by
    rw [hValNeg1, Int.neg_mul, two_pow_split 2148 1074 1074, ← int_ofNat_mul, Int.add_comm]
    exact Int.sub_eq_add_neg.symm
  rw [hExEq] at hF
  refine ⟨hF.1, hF.2.2, ?_⟩
  let r := Arm64.fpFma64 0xbff0_0000_0000_0000#64 z invc
  have hErr := hF.2.2
  have hTri : 2 ^ 1074 * (f64Val r).natAbs ≤
      (Int.ofNat (2 ^ 1074) * f64Val r - (f64Val z * f64Val invc - Int.ofNat (2 ^ 2148))).natAbs +
      (f64Val z * f64Val invc - Int.ofNat (2 ^ 2148)).natAbs := by
    have hM : (Int.ofNat (2 ^ 1074) * f64Val r).natAbs = 2 ^ 1074 * (f64Val r).natAbs := by
      rw [Int.natAbs_mul, int_ofNat_natAbs]
    rw [← hM]; exact nat_tri_int _ _
  have hMul51 : 2 ^ 51 * (2 ^ 1074 * (f64Val r).natAbs) < 2 ^ 51 * (2 ^ 1074 * 2 ^ 1068) := by
    have h1 := Nat.mul_le_mul_left (2 ^ 51) hTri; rw [Nat.mul_add] at h1
    have hSp1 := two_pow_split 2141 1067 1074
    have hSp2 : 2 ^ 1068 = 2 * 2 ^ 1067 := two_pow_mul_eq 1068 1 1067 2 rfl rfl
    have hPos1074 := Nat.two_pow_pos 1074
    have hLt1067 := two_pow_lt_of_lt 51 1067 (by decide)
    rw [hSp1] at hRExactB; rw [hSp2]
    generalize (2 ^ 1074 : Nat) = P at hErr h1 hRExactB hPos1074 ⊢
    generalize (2 ^ 1067 : Nat) = Q at hRExactB hLt1067 ⊢
    have hComb : 2 ^ 51 * (P * (f64Val r).natAbs) < ((2 ^ 51 + 1) * Q + 2 ^ 51) * P := by
      have hEq : ((2 ^ 51 + 1) * Q + 2 ^ 51) * P = 2 ^ 51 * (Q * P) + Q * P + 2 ^ 51 * P := by
        rw [Nat.add_mul, Nat.add_mul, Nat.one_mul, Nat.add_mul, Nat.mul_assoc]
      rw [hEq]
      exact nat_comb_lt51 h1 hErr hRExactB (Nat.mul_lt_mul_of_pos_left hRExactB (by decide))
    have hBound2 : ((2 ^ 51 + 1) * Q + 2 ^ 51) * P < (2 ^ 51 * (2 * Q)) * P :=
      Nat.mul_lt_mul_of_pos_right (by omega) hPos1074
    have hR : 2 ^ 51 * (P * (2 * Q)) = (2 ^ 51 * (2 * Q)) * P := by
      rw [Nat.mul_comm P (2 * Q), ← Nat.mul_assoc]
    rw [hR]; exact Nat.lt_trans hComb hBound2
  generalize (2 ^ 1074 : Nat) = P at hMul51
  generalize (2 ^ 1068 : Nat) = R at hMul51 ⊢
  exact Nat.lt_of_mul_lt_mul_left (Nat.lt_of_mul_lt_mul_left hMul51)



private theorem pow_log_d4_1_bound {r : BitVec 64}
    (hFinR : f64IsFinite r) (hRB : (f64Val r).natAbs < 2 ^ 1068)
    {d20 : BitVec 64} (hFinD20 : f64IsFinite d20) (hD20B : (f64Val d20).natAbs < 2 ^ 1063)
    (hFinP1 : f64IsFinite powLogPoly1) (hP1Val : (f64Val powLogPoly1).natAbs < 2 ^ 1075)
    (hFinP2 : f64IsFinite powLogPoly2) (hP2Val : (f64Val powLogPoly2).natAbs < 2 ^ 1075)
    (hFinP3 : f64IsFinite powLogPoly3) (hP3Val : (f64Val powLogPoly3).natAbs < 2 ^ 1075)
    (hFinP4 : f64IsFinite powLogPoly4) (hP4Val : (f64Val powLogPoly4).natAbs < 2 ^ 1075)
    (hFinP5 : f64IsFinite powLogPoly5) (hP5Val : (f64Val powLogPoly5).natAbs < 2 ^ 1075)
    (hFinP6 : f64IsFinite powLogPoly6) (hP6Val : (f64Val powLogPoly6).natAbs < 2 ^ 1075) :
    let d7_0 := Arm64.fpMul64 r powLogPoly6
    let d17_0 := Arm64.fpMul64 r powLogPoly4
    let d7_1 := Arm64.fpAdd64 powLogPoly5 d7_0
    let d5_0 := Arm64.fpAdd64 powLogPoly3 d17_0
    let d17_1 := Arm64.fpMul64 r powLogPoly2
    let d7_2 := Arm64.fpMul64 d20 d7_1
    let d4_0 := Arm64.fpAdd64 powLogPoly1 d17_1
    let d5_1 := Arm64.fpAdd64 d5_0 d7_2
    let d5_2 := Arm64.fpMul64 d20 d5_1
    let d4_1 := Arm64.fpAdd64 d4_0 d5_2
    f64IsFinite d4_1 ∧ (f64Val d4_1).natAbs < 2 ^ 1077 := by
  have hD7_0 := f64Mul_pow2_lt hFinR hFinP6 hRB hP6Val (by decide) (by decide) (by decide) (pr := 1070) rfl
  have hD17_0 := f64Mul_pow2_lt hFinR hFinP4 hRB hP4Val (by decide) (by decide) (by decide) (pr := 1070) rfl
  have hD17_1 := f64Mul_pow2_lt hFinR hFinP2 hRB hP2Val (by decide) (by decide) (by decide) (pr := 1070) rfl
  have hD7_1 := f64Add_pow2_lt hFinP5 hD7_0.1 hP5Val hD7_0.2 (by decide) (by decide) (by decide) (pr := 1076) rfl
  have hD5_0 := f64Add_pow2_lt hFinP3 hD17_0.1 hP3Val hD17_0.2 (by decide) (by decide) (by decide) (pr := 1076) rfl
  have hD4_0 := f64Add_pow2_lt hFinP1 hD17_1.1 hP1Val hD17_1.2 (by decide) (by decide) (by decide) (pr := 1076) rfl
  have hD7_2 := f64Mul_pow2_lt hFinD20 hD7_1.1 hD20B hD7_1.2 (by decide) (by decide) (by decide) (pr := 1066) rfl
  have hD5_1 := f64Add_pow2_lt hD5_0.1 hD7_2.1 hD5_0.2 hD7_2.2 (by decide) (by decide) (by decide) (pr := 1077) rfl
  have hD5_2 := f64Mul_pow2_lt hFinD20 hD5_1.1 hD20B hD5_1.2 (by decide) (by decide) (by decide) (pr := 1067) rfl
  exact f64Add_pow2_lt hD4_0.1 hD5_2.1 hD4_0.2 hD5_2.2 (by decide) (by decide) (by decide) (pr := 1077) rfl

private theorem nat_div_le_mul_add (n k : Nat) (hk : 0 < k) : n ≤ (n / k + 1) * k := by
  calc n = k * (n / k) + n % k := (Nat.div_add_mod n k).symm
    _ ≤ k * (n / k) + k := Nat.add_le_add_left (Nat.le_of_lt (Nat.mod_lt n hk)) _
    _ = (n / k + 1) * k := by rw [Nat.add_mul, Nat.one_mul, Nat.mul_comm]

private theorem nat_div2_lt {x r P : Nat} (h1 : x ≤ (r / 2 + 1) + (r / 2 + 1) / 2 ^ 52 + 1)
    (hR : r < P) (hGt : 2 ^ 10 < P) : x < P := by omega

private theorem nat_div64_le_32 {x r : Nat} (h1 : x ≤ (r / 64 + 1) + (r / 64 + 1) / 2 ^ 52 + 1) :
    x ≤ r / 32 + 2 := by omega

private theorem nat_div64_lt {x r P : Nat} (h1 : x ≤ (r / 64 + 1) + (r / 64 + 1) / 2 ^ 52 + 1)
    (hR : r < 32 * P) (hGt : 2 ^ 10 < P) : x < P := by omega

private theorem nat_div2048_le {x r : Nat} (h1 : x ≤ (r / 2048 + 1) + (r / 2048 + 1) / 2 ^ 52 + 1) :
    x ≤ r / 1024 + 2 := by omega

private theorem nat_div2048_lt {x r P : Nat} (h1 : x ≤ (r / 2048 + 1) + (r / 2048 + 1) / 2 ^ 52 + 1)
    (hR : r < 1024 * P) (hGt : 2 ^ 10 < P) : x < P := by omega

private theorem nat_div64_le_from1024 {x r : Nat}
    (h1 : x ≤ 8 * (r / 1024 + 2) + 8 * (r / 1024 + 2) / 2 ^ 52 + 1) : x ≤ r / 64 + 20 := by omega

private theorem nat_div256_lt {x r P : Nat}
    (h1 : x ≤ 8 * (r / 1024 + 2) + 8 * (r / 1024 + 2) / 2 ^ 52 + 1)
    (hR : r < 64 * P) (hGt : 2 ^ 20 < P) : x < P := by omega

private theorem int_neg_add_eq (a b : Int) : -a + b = -(a - b) := by omega

private theorem nat_d6_1_algebra {d r P ferr merr : Nat} (hPos : 0 < P)
    (hTri : P * d ≤ ferr + merr)
    (hFErr : 2 ^ 51 * ferr ≤ merr + 2 ^ 51 * P)
    (hMErr : 2 ^ 53 * merr ≤ r * P + 2 ^ 52 * P) :
    d ≤ r / 2 ^ 50 + 4 := by
  have h1 := Nat.mul_le_mul_left (2 ^ 51) hTri; rw [Nat.mul_add] at h1
  have hSub : 2 ^ 51 * (P * d) ≤ (2 ^ 51 + 1) * merr + 2 ^ 51 * P := by
    rw [Nat.add_mul, Nat.one_mul]; omega
  have hStep1 := Nat.mul_le_mul_left 4 hSub; rw [Nat.mul_add] at hStep1
  have hM2 : 4 * ((2 ^ 51 + 1) * merr) ≤ 2 * (2 ^ 53 * merr) := by
    rw [← Nat.mul_assoc, ← Nat.mul_assoc]; exact Nat.mul_le_mul_right merr (by decide)
  let q := r / 2 ^ 50
  have hRDiv : r * P ≤ (2 ^ 50 * (q + 1)) * P :=
    Nat.mul_le_mul_right P (by dsimp only [q]; omega)
  have hMul2 : 2 * (r * P + 2 ^ 52 * P) ≤ 2 * ((2 ^ 50 * (q + 1)) * P + 2 ^ 52 * P) :=
    Nat.mul_le_mul_left 2 (Nat.add_le_add_right hRDiv _)
  have hComb := Nat.le_trans hM2 (Nat.le_trans (Nat.mul_le_mul_left 2 hMErr) hMul2)
  rw [Nat.mul_add 2] at hComb
  have h51 : 2 ^ 51 = 2 * 2 ^ 50 := by decide
  have h52 : 2 ^ 52 = 2 * 2 ^ 51 := by decide
  have hEq2 : 2 * (2 ^ 50 * (q + 1) * P) = 2 ^ 51 * (q + 1) * P := by
    rw [← Nat.mul_assoc 2 (2 ^ 50 * (q + 1)) P, ← Nat.mul_assoc 2 (2 ^ 50) (q + 1), ← h51]
  rw [hEq2] at hComb
  have hChain : 4 * (2 ^ 51 * (P * d)) ≤ 4 * (2 ^ 51 * (q + 4)) * P := by
    have hA : 4 * (2 ^ 51 * (P * d)) ≤ 2 ^ 51 * (q + 1) * P + (2 * (2 ^ 52 * P) + 4 * (2 ^ 51 * P)) := by
      have := Nat.le_trans hStep1 (Nat.add_le_add_right hComb (4 * (2 ^ 51 * P)))
      rw [Nat.add_assoc] at this; exact this
    have hB : 2 * (2 ^ 52 * P) + 4 * (2 ^ 51 * P) = 8 * (2 ^ 51 * P) := by
      rw [h52, Nat.mul_assoc 2 (2 ^ 51) P, ← Nat.mul_assoc 2 2 (2 ^ 51 * P)]; omega
    have hC : 4 * (2 ^ 51 * (q + 4)) * P = 4 * (2 ^ 51 * (q + 1) * P) + 12 * (2 ^ 51 * P) := by
      generalize (2 ^ 51 : Nat) = K
      have hLin : 4 * (K * (q + 4)) = 4 * (K * (q + 1)) + 12 * K := by
        rw [Nat.mul_add K q 4, Nat.mul_add K q 1, Nat.mul_add 4, Nat.mul_add 4]
        have h1 : 4 * (K * 4) = 16 * K := by rw [Nat.mul_comm K 4, ← Nat.mul_assoc]
        have h2 : 4 * (K * 1) = 4 * K := by rw [Nat.mul_one]
        rw [h1, h2]; omega
      rw [hLin, Nat.add_mul, Nat.mul_assoc 4 (K * (q + 1)) P, Nat.mul_assoc 12 K P]
    rw [hB] at hA; rw [hC]; omega
  have hL : 4 * (2 ^ 51 * (P * d)) = (4 * (2 ^ 51 * d)) * P := by
    rw [Nat.mul_comm P d, ← Nat.mul_assoc, ← Nat.mul_assoc, Nat.mul_assoc 4 (2 ^ 51) d]
  rw [hL] at hChain
  have hCancel := Nat.le_of_mul_le_mul_right hChain hPos
  exact Nat.le_of_mul_le_mul_left (Nat.le_of_mul_le_mul_left hCancel (by decide)) (by decide)

private theorem pow_log_poly_bounds {r : BitVec 64}
    (hFinR : f64IsFinite r) (hRB : (f64Val r).natAbs < 2 ^ 1068)
    (hFinP0 : f64IsFinite powLogPoly0) (hP0Val : f64Val powLogPoly0 = -Int.ofNat (2 ^ 1073))
    (hFinP1 : f64IsFinite powLogPoly1) (hP1Val : (f64Val powLogPoly1).natAbs < 2 ^ 1075)
    (hFinP2 : f64IsFinite powLogPoly2) (hP2Val : (f64Val powLogPoly2).natAbs < 2 ^ 1075)
    (hFinP3 : f64IsFinite powLogPoly3) (hP3Val : (f64Val powLogPoly3).natAbs < 2 ^ 1075)
    (hFinP4 : f64IsFinite powLogPoly4) (hP4Val : (f64Val powLogPoly4).natAbs < 2 ^ 1075)
    (hFinP5 : f64IsFinite powLogPoly5) (hP5Val : (f64Val powLogPoly5).natAbs < 2 ^ 1075)
    (hFinP6 : f64IsFinite powLogPoly6) (hP6Val : (f64Val powLogPoly6).natAbs < 2 ^ 1075) :
    let d7_0 := Arm64.fpMul64 r powLogPoly6
    let d17_0 := Arm64.fpMul64 r powLogPoly4
    let d6_0 := Arm64.fpMul64 powLogPoly0 r
    let d7_1 := Arm64.fpAdd64 powLogPoly5 d7_0
    let d20 := Arm64.fpMul64 r d6_0
    let d5_0 := Arm64.fpAdd64 powLogPoly3 d17_0
    let d17_1 := Arm64.fpMul64 r powLogPoly2
    let d7_2 := Arm64.fpMul64 d20 d7_1
    let d6_1 := Arm64.fpFma64 (f64Neg d20) d6_0 r
    let d2_1 := Arm64.fpMul64 r d20
    let d4_0 := Arm64.fpAdd64 powLogPoly1 d17_1
    let d5_1 := Arm64.fpAdd64 d5_0 d7_2
    let d5_2 := Arm64.fpMul64 d20 d5_1
    let d4_1 := Arm64.fpAdd64 d4_0 d5_2
    let d2_2 := Arm64.fpMul64 d2_1 d4_1
    f64IsFinite d6_0 ∧
    f64IsFinite d20 ∧ (f64Val d20).natAbs ≤ (f64Val r).natAbs / 32 + 2 ∧ (f64Val d20).natAbs < 2 ^ 1063 ∧
    f64IsFinite d6_1 ∧ (f64Val d6_1).natAbs ≤ (f64Val r).natAbs / 2 ^ 50 + 4 ∧
    f64IsFinite d4_1 ∧
    f64IsFinite d2_2 ∧ (f64Val d2_2).natAbs ≤ (f64Val r).natAbs / 64 + 20 ∧ (f64Val d2_2).natAbs < 2 ^ 1062 := by
  dsimp only
  have hRLt1200 := Nat.lt_trans hRB (two_pow_lt_of_lt 1068 1200 (by decide))
  have hP0Abs : (f64Val powLogPoly0).natAbs = 2 ^ 1073 := by rw [hP0Val, Int.natAbs_neg, int_ofNat_natAbs]
  have hD6_0 : f64IsFinite (Arm64.fpMul64 powLogPoly0 r) ∧
      (f64Val (Arm64.fpMul64 powLogPoly0 r)).natAbs < 2 ^ 1068 := by
    have hProd : (f64Val powLogPoly0).natAbs * (f64Val r).natAbs ≤ ((f64Val r).natAbs / 2 + 1) * 2 ^ 1074 := by
      rw [hP0Abs, two_pow_mul_eq 1074 1 1073 2 rfl rfl]
      generalize (2 ^ 1073 : Nat) = P
      rw [← Nat.mul_assoc, Nat.mul_comm P]
      exact Nat.mul_le_mul_right P (nat_div_le_mul_add _ 2 (by decide))
    have hM := f64Mul_abs_le_of_mul_le hFinP0 hFinR
      (by rw [hP0Abs]; exact two_pow_lt_of_lt 1073 1200 (by decide)) hRLt1200 hProd
    exact ⟨hM.1, nat_div2_lt hM.2 hRB (two_pow_lt_of_lt 10 1068 (by decide))⟩
  let d6_0 := Arm64.fpMul64 powLogPoly0 r
  have hD20 : f64IsFinite (Arm64.fpMul64 r d6_0) ∧
      (f64Val (Arm64.fpMul64 r d6_0)).natAbs ≤ (f64Val r).natAbs / 32 + 2 ∧
      (f64Val (Arm64.fpMul64 r d6_0)).natAbs < 2 ^ 1063 := by
    have hProd : (f64Val r).natAbs * (f64Val d6_0).natAbs ≤ ((f64Val r).natAbs / 64 + 1) * 2 ^ 1074 := by
      have h1 := Nat.mul_le_mul_left (f64Val r).natAbs (Nat.le_of_lt hD6_0.2)
      rw [two_pow_mul_eq 1074 6 1068 64 rfl rfl]
      generalize (2 ^ 1068 : Nat) = P at h1 ⊢
      rw [← Nat.mul_assoc]
      exact Nat.le_trans h1 (Nat.mul_le_mul_right P (nat_div_le_mul_add _ 64 (by decide)))
    have hM := f64Mul_abs_le_of_mul_le hFinR hD6_0.1 hRLt1200
      (Nat.lt_trans hD6_0.2 (two_pow_lt_of_lt 1068 1200 (by decide))) hProd
    have hRB' : (f64Val r).natAbs < 32 * 2 ^ 1063 := by
      rw [← two_pow_mul_eq 1068 5 1063 32 rfl rfl]; exact hRB
    exact ⟨hM.1, nat_div64_le_32 hM.2, nat_div64_lt hM.2 hRB' (two_pow_lt_of_lt 10 1063 (by decide))⟩
  let d20 := Arm64.fpMul64 r d6_0
  have hD6_1 : f64IsFinite (Arm64.fpFma64 (f64Neg d20) d6_0 r) ∧
      (f64Val (Arm64.fpFma64 (f64Neg d20) d6_0 r)).natAbs ≤ (f64Val r).natAbs / 2 ^ 50 + 4 := by
    have hProdLt : (f64Val d6_0 * f64Val r).natAbs < 2 ^ 1974 * 2 ^ 1074 := by
      rw [Int.natAbs_mul]
      have h1 := Nat.mul_lt_mul'' hD6_0.2 hRB
      rw [(two_pow_split 2136 1068 1068).symm] at h1
      rw [(two_pow_split 3048 1974 1074).symm]
      exact Nat.lt_trans h1 (two_pow_lt_of_lt 2136 3048 (by decide))
    have hD20B : (f64Val (f64Neg d20)).natAbs < 2 ^ 1974 := by
      rw [f64Val_neg hD20.1, Int.natAbs_neg]
      exact Nat.lt_trans hD20.2.2 (two_pow_lt_of_lt 1063 1974 (by decide))
    have hF := fpFma64_finite_props (f64IsFinite_neg hD20.1) hD6_0.1 hFinR hD20B hProdLt
    dsimp only at hF
    refine ⟨hF.1, ?_⟩
    have hM20 := f64Mul_small_props hFinR hD6_0.1 hRLt1200
      (Nat.lt_trans hD6_0.2 (two_pow_lt_of_lt 1068 1200 (by decide)))
    dsimp only at hM20
    have hExEq : f64Val (f64Neg d20) * Int.ofNat (2 ^ 1074) + f64Val d6_0 * f64Val r =
        -(Int.ofNat (2 ^ 1074) * f64Val d20 - f64Val r * f64Val d6_0) := by
      rw [f64Val_neg hD20.1, Int.neg_mul, Int.mul_comm (f64Val d20), Int.mul_comm (f64Val d6_0)]
      exact int_neg_add_eq _ _
    have hFErr := hF.2.2; rw [hExEq, Int.natAbs_neg] at hFErr
    have hProdLe : (f64Val r * f64Val d6_0).natAbs ≤ (f64Val r).natAbs * 2 ^ 1074 := by
      rw [Int.natAbs_mul]
      exact Nat.mul_le_mul_left _ (Nat.le_of_lt (Nat.lt_trans hD6_0.2 (two_pow_lt_of_lt 1068 1074 (by decide))))
    have hMErr : 2 ^ 53 * (Int.ofNat (2 ^ 1074) * f64Val d20 - f64Val r * f64Val d6_0).natAbs ≤
        (f64Val r).natAbs * 2 ^ 1074 + 2 ^ 52 * 2 ^ 1074 := by
      have hM2 := hM20.2
      generalize (2 ^ 1074 : Nat) = P at hM2 hProdLe ⊢
      exact Nat.le_trans hM2 (Nat.add_le_add_right hProdLe _)
    have hTri : 2 ^ 1074 * (f64Val (Arm64.fpFma64 (f64Neg d20) d6_0 r)).natAbs ≤
        (Int.ofNat (2 ^ 1074) * f64Val (Arm64.fpFma64 (f64Neg d20) d6_0 r) -
          -(Int.ofNat (2 ^ 1074) * f64Val d20 - f64Val r * f64Val d6_0)).natAbs +
        (Int.ofNat (2 ^ 1074) * f64Val d20 - f64Val r * f64Val d6_0).natAbs := by
      have h1 : (Int.ofNat (2 ^ 1074) * f64Val (Arm64.fpFma64 (f64Neg d20) d6_0 r)).natAbs =
          2 ^ 1074 * (f64Val (Arm64.fpFma64 (f64Neg d20) d6_0 r)).natAbs := by
        rw [Int.natAbs_mul, int_ofNat_natAbs]
      rw [← h1]
      have hTriInt : ∀ a b : Int, a.natAbs ≤ (a - (-b)).natAbs + b.natAbs := fun a b => by omega
      exact hTriInt _ _
    exact nat_d6_1_algebra (Nat.two_pow_pos 1074) hTri hFErr hMErr
  have hD4_1 := pow_log_d4_1_bound hFinR hRB hD20.1 hD20.2.2
    hFinP1 hP1Val hFinP2 hP2Val hFinP3 hP3Val hFinP4 hP4Val hFinP5 hP5Val hFinP6 hP6Val
  dsimp only at hD4_1
  have hD2_1 : f64IsFinite (Arm64.fpMul64 r d20) ∧
      (f64Val (Arm64.fpMul64 r d20)).natAbs ≤ (f64Val r).natAbs / 1024 + 2 ∧
      (f64Val (Arm64.fpMul64 r d20)).natAbs < 2 ^ 1058 := by
    have hProd : (f64Val r).natAbs * (f64Val d20).natAbs ≤ ((f64Val r).natAbs / 2048 + 1) * 2 ^ 1074 := by
      have h1 := Nat.mul_le_mul_left (f64Val r).natAbs (Nat.le_of_lt hD20.2.2)
      rw [two_pow_mul_eq 1074 11 1063 2048 rfl rfl]
      generalize (2 ^ 1063 : Nat) = P at h1 ⊢
      rw [← Nat.mul_assoc]
      exact Nat.le_trans h1 (Nat.mul_le_mul_right P (nat_div_le_mul_add _ 2048 (by decide)))
    have hM := f64Mul_abs_le_of_mul_le hFinR hD20.1 hRLt1200
      (Nat.lt_trans hD20.2.2 (two_pow_lt_of_lt 1063 1200 (by decide))) hProd
    have hRB' : (f64Val r).natAbs < 1024 * 2 ^ 1058 := by
      rw [← two_pow_mul_eq 1068 10 1058 1024 rfl rfl]; exact hRB
    exact ⟨hM.1, nat_div2048_le hM.2, nat_div2048_lt hM.2 hRB' (two_pow_lt_of_lt 10 1058 (by decide))⟩
  let d2_1 := Arm64.fpMul64 r d20
  let d4_1 := Arm64.fpAdd64 (Arm64.fpAdd64 powLogPoly1 (Arm64.fpMul64 r powLogPoly2))
    (Arm64.fpMul64 d20 (Arm64.fpAdd64 (Arm64.fpAdd64 powLogPoly3 (Arm64.fpMul64 r powLogPoly4))
      (Arm64.fpMul64 d20 (Arm64.fpAdd64 powLogPoly5 (Arm64.fpMul64 r powLogPoly6)))))
  have hD2_2 : f64IsFinite (Arm64.fpMul64 d2_1 d4_1) ∧
      (f64Val (Arm64.fpMul64 d2_1 d4_1)).natAbs ≤ (f64Val r).natAbs / 64 + 20 ∧
      (f64Val (Arm64.fpMul64 d2_1 d4_1)).natAbs < 2 ^ 1062 := by
    have hProd : (f64Val d2_1).natAbs * (f64Val d4_1).natAbs ≤ (8 * ((f64Val r).natAbs / 1024 + 2)) * 2 ^ 1074 := by
      have h1 := Nat.mul_le_mul hD2_1.2.1 (Nat.le_of_lt hD4_1.2)
      rw [two_pow_mul_eq 1077 3 1074 8 rfl rfl] at h1
      generalize (2 ^ 1074 : Nat) = P at h1 ⊢
      rw [← Nat.mul_assoc, Nat.mul_comm _ 8] at h1; exact h1
    have hM := f64Mul_abs_le_of_mul_le hD2_1.1 hD4_1.1
      (Nat.lt_trans hD2_1.2.2 (two_pow_lt_of_lt 1058 1200 (by decide)))
      (Nat.lt_trans hD4_1.2 (two_pow_lt_of_lt 1077 1200 (by decide))) hProd
    have hRB' : (f64Val r).natAbs < 64 * 2 ^ 1062 := by
      rw [← two_pow_mul_eq 1068 6 1062 64 rfl rfl]; exact hRB
    exact ⟨hM.1, nat_div64_le_from1024 hM.2, nat_div256_lt hM.2 hRB' (two_pow_lt_of_lt 20 1062 (by decide))⟩
  exact ⟨hD6_0.1, hD20.1, hD20.2.1, hD20.2.2, hD6_1.1, hD6_1.2, hD4_1.1, hD2_2.1, hD2_2.2.1, hD2_2.2.2⟩

private theorem nat_caseA_rlo {r z P : Nat} (hZ : 2 * P ≤ z) (hP : 2 ^ 100 < P)
    (hC : 2 ^ 51 * (if r ≥ z then r - z else z - r) ≤ z + 2 ^ 51) : P ≤ r := by
  split at hC <;> omega

private theorem nat_caseA_rlo_int {r z : Int} {P : Nat} (hZ : 2 * P ≤ z.natAbs) (hP : 2 ^ 100 < P)
    (hC : 2 ^ 51 * (r - z).natAbs ≤ z.natAbs + 2 ^ 51) : P ≤ r.natAbs := by omega

private theorem nat_caseA_d20_4le {r d20 P : Nat} (hRLo : P ≤ r) (hGt : 2 ^ 100 < P)
    (hD : d20 ≤ r / 32 + 2) : 4 * d20 ≤ r := by omega

private theorem nat_caseA_d0_5_le {d05 r : Nat}
    (h : d05 ≤ (r / 2 ^ 47 + 10) + (r / 64 + 20) + ((r / 2 ^ 47 + 10) + (r / 64 + 20)) / 2 ^ 52 + 1) :
    d05 ≤ r / 32 + 40 := by omega

private theorem nat_caseA_f2_4le {d05 d16 r P : Nat} (hD05 : d05 ≤ r / 32 + 40)
    (hD16 : r ≤ 2 * d16 + 1) (hRLo : P ≤ r) (hGt : 2 ^ 100 < P) : 4 * d05 ≤ d16 := by omega

private theorem nat_caseA_d03_le {d r : Nat}
    (h : d ≤ 0 + (r / 2 ^ 50 + 4) + (0 + (r / 2 ^ 50 + 4)) / 2 ^ 52 + 1) :
    d ≤ r / 2 ^ 49 + 6 := by omega

private theorem nat_caseA_d34_le {d34 d16 r : Nat}
    (h1 : 2 ^ 50 * d34 ≤ d16) (h2 : 2 * d16 ≤ 3 * r + 1) : d34 ≤ r / 2 ^ 49 + 1 := by omega

private theorem nat_mul2_le3_lt4 {d r P : Nat} (h : 2 * d ≤ 3 * r + 1) (hr : r < P)
    (hGt : 2 ^ 10 < P) : d < 4 * P := by omega

private theorem nat_mul2_le3_lt15 {h d P : Nat} (h1 : 2 * h ≤ 3 * d + 1) (hd : d < P)
    (hGt : 2 ^ 10 < P) : h < 2 ^ 15 * P := by omega

private theorem nat_add_self_lt_two_mul {a P : Nat} (h : a < P) : a + a < 2 * P := by omega

private theorem int_sub_natAbs_ge_of_lt {z : Int} {P Q : Nat} (hNn : 0 ≤ z) (hLt : z.natAbs < P)
    (hGap : z.natAbs ≤ P - Q) (hLe : Q ≤ P) : (z - Int.ofNat P).natAbs ≥ Q := by
  simp only [Int.ofNat_eq_natCast]; omega

private theorem int_sub_natAbs_ge_of_gt {z : Int} {P Q : Nat} (hNn : 0 ≤ z) (hGt : P < z.natAbs)
    (hStep : P + 2 * Q ≤ z.natAbs) : (z - Int.ofNat P).natAbs ≥ Q := by
  simp only [Int.ofNat_eq_natCast]; omega

private theorem nat_caseA_d04_le {d r : Nat}
    (h : d ≤ (r / 2 ^ 49 + 6) + (r / 2 ^ 49 + 1) + ((r / 2 ^ 49 + 6) + (r / 2 ^ 49 + 1)) / 2 ^ 52 + 1) :
    d ≤ r / 2 ^ 47 + 10 := by omega

private theorem nat_tri_sub (a b : Int) : (a - b).natAbs ≤ a.natAbs + b.natAbs := by omega

private theorem int_natAbs_lt_of_between_mul {v : Int} {P : Nat} (hPos : 0 < P)
    (hLo : 11 * Int.ofNat P ≤ v) (hHi : v ≤ 12 * Int.ofNat P) : v.natAbs < 16 * P := by
  simp only [Int.ofNat_eq_natCast] at hLo hHi; omega

private theorem int_natAbs_le_of_between_mul {v : Int} {P : Nat}
    (hLo : 11 * Int.ofNat P ≤ v) (hHi : v ≤ 12 * Int.ofNat P) : v.natAbs ≤ 12 * P := by
  simp only [Int.ofNat_eq_natCast] at hLo hHi; omega

private theorem int_natAbs_ge_of_between_mul {v : Int} {P : Nat}
    (hLo : 11 * Int.ofNat P ≤ v) : 11 * P ≤ v.natAbs := by
  simp only [Int.ofNat_eq_natCast] at hLo; omega

private theorem int_between_natAbs_lt {a b c : Int} {P : Nat}
    (hL : a ≤ b) (hH : b < c) (hA : a.natAbs < P) (hC : c.natAbs < P) : b.natAbs < P := by omega

private theorem int_between_natAbs_ge_neg {b c : Int} {M : Nat}
    (hH : b < c) (h2 : c ≤ -Int.ofNat M) : b.natAbs ≥ M := by
  simp only [Int.ofNat_eq_natCast] at h2; omega

private theorem int_between_natAbs_ge_pos {a b : Int} {M : Nat}
    (hL : a ≤ b) (h1 : Int.ofNat M ≤ a) : b.natAbs ≥ M := by
  simp only [Int.ofNat_eq_natCast] at h1; omega

private theorem int_add_sub_eq (a b c : Int) : a + c = (a + b) - (b - c) := by omega

private theorem nat_tri_rev (a b : Int) : b.natAbs ≤ a.natAbs + (a - b).natAbs := by omega

private theorem nat_caseB_rclose {s e l P Q : Nat}
    (hLIn : 5 * (2 ^ 34 * Q) * P ≤ l) (hTri : l ≤ s * P + e) (hErrR : e < Q * P) :
    (5 * (2 ^ 34 * Q) - Q) * P ≤ s * P := by
  have hSub : 5 * (2 ^ 34 * Q) - Q = (5 * 2 ^ 34 - 1) * Q := by omega
  rw [hSub]
  have hMulSub : (5 * 2 ^ 34 - 1) * Q * P + Q * P = 5 * (2 ^ 34 * Q) * P := by
    have h1 : (5 * 2 ^ 34 - 1) * Q + Q = 5 * (2 ^ 34 * Q) := by omega
    rw [← Nat.add_mul, h1]
  omega

private theorem nat_caseA_small_lt {a b r P : Nat} (ha : a ≤ r) (hb : b < 100) (hr : r < P)
    (hGt : 2 ^ 10 < P) : a + b < 2 ^ 22 * P := by omega

private theorem pow_log_caseA {z kd d4_1 : BitVec 64} {idx : Nat}
    (hFinZ : f64IsFinite z) (hSignZ : f64Sign z = false)
    (hFinKd : f64IsFinite kd) (hKd0 : f64Val kd = 0)
    (hFinLn2Hi : f64IsFinite powLogLn2Hi) (hFinLn2Lo : f64IsFinite powLogLn2Lo)
    (hFinP0 : f64IsFinite powLogPoly0) (hFinD4_1 : f64IsFinite d4_1)
    (hInvc1 : powLogInvc idx = f64One) (hLogc0 : powLogC idx = 0#64) (hTail0 : powLogTail idx = 0#64)
    (hR : let r := Arm64.fpFma64 0xbff0_0000_0000_0000#64 z (powLogInvc idx)
      f64IsFinite r ∧
      2 ^ 51 * (Int.ofNat (2 ^ 1074) * f64Val r - (f64Val z * f64Val (powLogInvc idx) - Int.ofNat (2 ^ 2148))).natAbs ≤
        (f64Val z * f64Val (powLogInvc idx) - Int.ofNat (2 ^ 2148)).natAbs + 2 ^ 51 * 2 ^ 1074 ∧
      (f64Val r).natAbs < 2 ^ 1068)
    (hPoly : let r := Arm64.fpFma64 0xbff0_0000_0000_0000#64 z (powLogInvc idx)
      let d6_0 := Arm64.fpMul64 powLogPoly0 r
      let d20 := Arm64.fpMul64 r d6_0
      let d6_1 := Arm64.fpFma64 (f64Neg d20) d6_0 r
      let d2_1 := Arm64.fpMul64 r d20
      let d2_2 := Arm64.fpMul64 d2_1 d4_1
      f64IsFinite d20 ∧ (f64Val d20).natAbs ≤ (f64Val r).natAbs / 32 + 2 ∧
      f64IsFinite d6_1 ∧ (f64Val d6_1).natAbs ≤ (f64Val r).natAbs / 2 ^ 50 + 4 ∧
      f64IsFinite d2_2 ∧ (f64Val d2_2).natAbs ≤ (f64Val r).natAbs / 64 + 20) :
    let d3_0 := Arm64.fpMul64 kd powLogLn2Hi
    let d0_0 := Arm64.fpMul64 kd powLogLn2Lo
    let r := Arm64.fpFma64 0xbff0_0000_0000_0000#64 z (powLogInvc idx)
    let d3_1 := Arm64.fpAdd64 d3_0 (powLogC idx)
    let d0_1 := Arm64.fpAdd64 d0_0 (powLogTail idx)
    let d6_0 := Arm64.fpMul64 powLogPoly0 r
    let d19 := Arm64.fpAdd64 d3_1 r
    let d20 := Arm64.fpMul64 r d6_0
    let d3_2 := Arm64.fpSub64 d3_1 d19
    let d16 := Arm64.fpAdd64 d19 d20
    let d6_1 := Arm64.fpFma64 (f64Neg d20) d6_0 r
    let d3_3 := Arm64.fpAdd64 d3_2 r
    let d2_1 := Arm64.fpMul64 r d20
    let d7_3 := Arm64.fpSub64 d19 d16
    let d0_2 := Arm64.fpAdd64 d0_1 d3_3
    let d3_4 := Arm64.fpAdd64 d7_3 d20
    let d0_3 := Arm64.fpAdd64 d0_2 d6_1
    let d0_4 := Arm64.fpAdd64 d0_3 d3_4
    let d2_2 := Arm64.fpMul64 d2_1 d4_1
    let d0_5 := Arm64.fpAdd64 d0_4 d2_2
    let hi := Arm64.fpAdd64 d16 d0_5
    let lo := Arm64.fpAdd64 (Arm64.fpSub64 d16 hi) d0_5
    f64IsFinite hi ∧ f64IsFinite lo ∧ (f64Val hi = 0 → f64Val lo = 0) ∧
    2 ^ 50 * (f64Val lo).natAbs ≤ (f64Val hi).natAbs ∧ (f64Val hi).natAbs < 2 ^ 1085 := by
  dsimp only at hR hPoly ⊢
  let d3_0 := Arm64.fpMul64 kd powLogLn2Hi
  let d0_0 := Arm64.fpMul64 kd powLogLn2Lo
  let r := Arm64.fpFma64 0xbff0_0000_0000_0000#64 z (powLogInvc idx)
  let d3_1 := Arm64.fpAdd64 d3_0 (powLogC idx)
  let d0_1 := Arm64.fpAdd64 d0_0 (powLogTail idx)
  let d6_0 := Arm64.fpMul64 powLogPoly0 r
  let d19 := Arm64.fpAdd64 d3_1 r
  let d20 := Arm64.fpMul64 r d6_0
  let d3_2 := Arm64.fpSub64 d3_1 d19
  let d16 := Arm64.fpAdd64 d19 d20
  let d6_1 := Arm64.fpFma64 (f64Neg d20) d6_0 r
  let d3_3 := Arm64.fpAdd64 d3_2 r
  let d2_1 := Arm64.fpMul64 r d20
  let d7_3 := Arm64.fpSub64 d19 d16
  let d0_2 := Arm64.fpAdd64 d0_1 d3_3
  let d3_4 := Arm64.fpAdd64 d7_3 d20
  let d0_3 := Arm64.fpAdd64 d0_2 d6_1
  let d0_4 := Arm64.fpAdd64 d0_3 d3_4
  let d2_2 := Arm64.fpMul64 d2_1 d4_1
  let d0_5 := Arm64.fpAdd64 d0_4 d2_2
  have hFin0 : f64IsFinite 0#64 := by unfold f64IsFinite f64Abs f64PosInf; decide
  have hVal0 : f64Val 0#64 = 0 := (f64Val_eq_zero_iff hFin0).mpr rfl
  have hFinLogc : f64IsFinite (powLogC idx) := by rw [hLogc0]; exact hFin0
  have hFinTail : f64IsFinite (powLogTail idx) := by rw [hTail0]; exact hFin0
  have hLogcVal0 : f64Val (powLogC idx) = 0 := by rw [hLogc0]; exact hVal0
  have hTailVal0 : f64Val (powLogTail idx) = 0 := by rw [hTail0]; exact hVal0
  have hD3_0 := f64Mul_zero_left hFinKd hFinLn2Hi hKd0
  have hD0_0 := f64Mul_zero_left hFinKd hFinLn2Lo hKd0
  have hD3_1 : f64IsFinite d3_1 ∧ f64Val d3_1 = 0 := by
    have h := f64Add_bound hD3_0.1 hFinLogc (by rw [hD3_0.2, hLogcVal0]; exact Nat.two_pow_pos 2000)
    exact ⟨h.1, h.2.1 (by rw [hD3_0.2, hLogcVal0]; rfl)⟩
  have hD0_1 : f64IsFinite d0_1 ∧ f64Val d0_1 = 0 := by
    have h := f64Add_bound hD0_0.1 hFinTail (by rw [hD0_0.2, hTailVal0]; exact Nat.two_pow_pos 2000)
    exact ⟨h.1, h.2.1 (by rw [hD0_0.2, hTailVal0]; rfl)⟩
  have hRLt2000 : (f64Val r).natAbs < 2 ^ 2000 :=
    Nat.lt_trans hR.2.2 (two_pow_lt_of_lt 1068 2000 (by decide))
  have hD19 : f64IsFinite d19 ∧ f64Val d19 = f64Val r := by
    have h := f64Add_bound hD3_1.1 hR.1 (by rw [hD3_1.2, show Int.natAbs 0 = 0 from rfl, Nat.zero_add]; exact hRLt2000)
    exact ⟨h.1, f64Zero_add_val hD3_1.1 hR.1 hD3_1.2⟩
  have hD3_2 : f64IsFinite d3_2 ∧ f64Val d3_2 = -f64Val r := by
    have h := f64Sub_bound hD3_1.1 hD19.1 (by rw [hD3_1.2, hD19.2, show Int.natAbs 0 = 0 from rfl, Nat.zero_add]; exact hRLt2000)
    refine ⟨h.1, ?_⟩
    rw [show d3_2 = Arm64.fpAdd64 d3_1 (f64Neg d19) from fpSub64_eq_add_neg hD3_1.1 hD19.1]
    rw [f64Zero_add_val hD3_1.1 (f64IsFinite_neg hD19.1) hD3_1.2, f64Val_neg hD19.1, hD19.2]
  have hD3_3 : f64IsFinite d3_3 ∧ f64Val d3_3 = 0 := by
    have h2R : (f64Val d3_2).natAbs + (f64Val r).natAbs < 2 ^ 2000 := by
      rw [hD3_2.2, Int.natAbs_neg]
      have hSp : 2 ^ 1069 = 2 * 2 ^ 1068 := two_pow_mul_eq 1069 1 1068 2 rfl rfl
      have h1 : (f64Val r).natAbs + (f64Val r).natAbs < 2 ^ 1069 := by
        rw [hSp]; have hRB := hR.2.2; generalize (2 ^ 1068 : Nat) = P at hRB ⊢
        exact nat_add_self_lt_two_mul hRB
      exact Nat.lt_trans h1 (two_pow_lt_of_lt 1069 2000 (by decide))
    have h := f64Add_bound hD3_2.1 hR.1 h2R
    exact ⟨h.1, h.2.1 (by rw [hD3_2.2, Int.add_left_neg])⟩
  have hD0_2 : f64IsFinite d0_2 ∧ f64Val d0_2 = 0 := by
    have h := f64Add_bound hD0_1.1 hD3_3.1 (by rw [hD0_1.2, hD3_3.2]; exact Nat.two_pow_pos 2000)
    exact ⟨h.1, h.2.1 (by rw [hD0_1.2, hD3_3.2]; rfl)⟩
  by_cases hz1 : z = f64One
  · have hR0 : f64Val r = 0 := by
      have hFinNeg1 : f64IsFinite 0xbff0_0000_0000_0000#64 := by
        unfold f64IsFinite f64Abs f64PosInf; decide
      have hValNeg1 : f64Val 0xbff0_0000_0000_0000#64 = -Int.ofNat (2 ^ 1074) := by
        have hEq : (0xbff0_0000_0000_0000#64 : BitVec 64) = f64Neg f64One := by decide
        rw [hEq, f64Val_neg f64IsFinite_one, f64Val_one]
      have hNeg1B : (f64Val 0xbff0_0000_0000_0000#64).natAbs < 2 ^ 1974 := by
        rw [hValNeg1, Int.natAbs_neg, int_ofNat_natAbs]; exact two_pow_lt_of_lt 1074 1974 (by decide)
      have hProdLt : (f64Val z * f64Val (powLogInvc idx)).natAbs < 2 ^ 1974 * 2 ^ 1074 := by
        rw [hz1, hInvc1, f64Val_one, Int.natAbs_mul, int_ofNat_natAbs]
        have h1 := two_pow_lt_of_lt 1074 1974 (by decide)
        have h2 := Nat.two_pow_pos 1074
        generalize (2 ^ 1074 : Nat) = P at h1 h2 ⊢
        generalize (2 ^ 1974 : Nat) = R at h1 ⊢
        exact Nat.mul_lt_mul_of_pos_right h1 h2
      have hEx0 : f64Val 0xbff0_0000_0000_0000#64 * Int.ofNat (2 ^ 1074) +
          f64Val z * f64Val (powLogInvc idx) = 0 := by
        rw [hValNeg1, hz1, hInvc1, f64Val_one, Int.neg_mul, Int.add_left_neg]
      exact (fpFma64_finite_props hFinNeg1 hFinZ (by rw [hInvc1]; exact f64IsFinite_one) hNeg1B hProdLt).2.1 hEx0
    have hD6_0_0 := f64Mul_zero_right hFinP0 hR.1 hR0
    have hD20_0 := f64Mul_zero_left hR.1 hD6_0_0.1 hR0
    have hD16_0 : f64IsFinite d16 ∧ f64Val d16 = 0 := by
      have h := f64Add_bound hD19.1 hD20_0.1 (by rw [hD19.2, hR0, hD20_0.2]; exact Nat.two_pow_pos 2000)
      exact ⟨h.1, h.2.1 (by rw [hD19.2, hR0, hD20_0.2]; rfl)⟩
    have hD6_1_0 : f64Val d6_1 = 0 := by
      have hEx0 : f64Val (f64Neg d20) * Int.ofNat (2 ^ 1074) + f64Val d6_0 * f64Val r = 0 := by
        rw [f64Val_neg hD20_0.1, hD20_0.2, hR0, Int.neg_zero, Int.zero_mul, Int.mul_zero, Int.add_zero]
      have hD20B : (f64Val (f64Neg d20)).natAbs < 2 ^ 1974 := by
        rw [f64Val_neg hD20_0.1, hD20_0.2]; exact Nat.two_pow_pos 1974
      have hProdLt : (f64Val d6_0 * f64Val r).natAbs < 2 ^ 1974 * 2 ^ 1074 := by
        rw [hR0, Int.mul_zero]; exact two_pow_mul_pos 1974 1074
      exact (fpFma64_finite_props (f64IsFinite_neg hD20_0.1) hD6_0_0.1 hR.1 hD20B hProdLt).2.1 hEx0
    have hD2_1_0 := f64Mul_zero_left hR.1 hD20_0.1 hR0
    have hD2_2_0 := f64Mul_zero_left hD2_1_0.1 hFinD4_1 hD2_1_0.2
    have hD7_3_0 : f64IsFinite d7_3 ∧ f64Val d7_3 = 0 := by
      have h := f64Sub_bound hD19.1 hD16_0.1 (by rw [hD19.2, hR0, hD16_0.2]; exact Nat.two_pow_pos 2000)
      exact ⟨h.1, h.2.1 (by rw [hD19.2, hR0, hD16_0.2]; rfl)⟩
    have hD3_4_0 : f64IsFinite d3_4 ∧ f64Val d3_4 = 0 := by
      have h := f64Add_bound hD7_3_0.1 hD20_0.1 (by rw [hD7_3_0.2, hD20_0.2]; exact Nat.two_pow_pos 2000)
      exact ⟨h.1, h.2.1 (by rw [hD7_3_0.2, hD20_0.2]; rfl)⟩
    have hD0_3_0 : f64IsFinite d0_3 ∧ f64Val d0_3 = 0 := by
      have h := f64Add_bound hD0_2.1 hPoly.2.2.1 (by rw [hD0_2.2, hD6_1_0]; exact Nat.two_pow_pos 2000)
      exact ⟨h.1, h.2.1 (by rw [hD0_2.2, hD6_1_0]; rfl)⟩
    have hD0_4_0 : f64IsFinite d0_4 ∧ f64Val d0_4 = 0 := by
      have h := f64Add_bound hD0_3_0.1 hD3_4_0.1 (by rw [hD0_3_0.2, hD3_4_0.2]; exact Nat.two_pow_pos 2000)
      exact ⟨h.1, h.2.1 (by rw [hD0_3_0.2, hD3_4_0.2]; rfl)⟩
    have hD0_5_0 : f64IsFinite d0_5 ∧ f64Val d0_5 = 0 := by
      have h := f64Add_bound hD0_4_0.1 hD2_2_0.1 (by rw [hD0_4_0.2, hD2_2_0.2]; exact Nat.two_pow_pos 2000)
      exact ⟨h.1, h.2.1 (by rw [hD0_4_0.2, hD2_2_0.2]; rfl)⟩
    have hF2 := fast2Sum_props hD16_0.1 hD0_5_0.1
      (by rw [hD16_0.2]; exact Nat.two_pow_pos 2070) (by rw [hD16_0.2, hD0_5_0.2]; decide)
    refine ⟨hF2.1, hF2.2.1, hF2.2.2.1, hF2.2.2.2.1, ?_⟩
    have hHiB := hF2.2.2.2.2.1; rw [hD16_0.2] at hHiB
    have h0 : (f64Val (Arm64.fpAdd64 d16 d0_5)).natAbs = 0 := by
      have : Int.natAbs 0 = 0 := rfl; rw [this] at hHiB; omega
    rw [h0]; exact Nat.two_pow_pos 1085
  · have hZNe1 : (f64Val z - Int.ofNat (2 ^ 1074)).natAbs ≥ 2 ^ 1021 := by
      have hVNonneg : 0 ≤ f64Val z := by
        have hP := f64Val_eq_parts hFinZ
        rw [hP, hSignZ]; simp only [Bool.false_eq_true, ↓reduceIte]; exact Int.natCast_nonneg _
      by_cases hLt : (f64Val z).natAbs < 2 ^ 1074
      · exact int_sub_natAbs_ge_of_lt hVNonneg hLt (f64Val_lt_one_gap hFinZ hLt)
          (Nat.le_of_lt (two_pow_lt_of_lt 1021 1074 (by decide)))
      · by_cases hEq : (f64Val z).natAbs = 2 ^ 1074
        · exfalso; apply hz1
          have hNotLt1 : ¬ (f64Abs z < f64Abs f64One) := by
            rw [f64Abs_lt_iff_val_lt hFinZ f64IsFinite_one, f64Val_one, int_ofNat_natAbs, hEq]
            exact Nat.lt_irrefl _
          have hNotLt2 : ¬ (f64Abs f64One < f64Abs z) := by
            rw [f64Abs_lt_iff_val_lt f64IsFinite_one hFinZ, f64Val_one, int_ofNat_natAbs, hEq]
            exact Nat.lt_irrefl _
          have hAbsEq : f64Abs z = f64Abs f64One := by
            apply BitVec.eq_of_toNat_eq
            rw [BitVec.lt_def] at hNotLt1 hNotLt2; omega
          have hAbsZ : f64Abs z = z := by
            apply BitVec.eq_of_toNat_eq; unfold f64Abs; rw [BitVec.toNat_and]
            have hm : (0x7fff_ffff_ffff_ffff#64).toNat = 2 ^ 63 - 1 := by decide
            rw [hm, Nat.and_two_pow_sub_one_eq_mod]
            have hS := hSignZ; unfold f64Sign at hS
            have hLt63 : z.toNat < 2 ^ 63 := by
              have := z.isLt; rw [BitVec.getLsbD, Nat.testBit, Nat.shiftRight_eq_div_pow] at hS
              by_cases h1 : z.toNat / 2 ^ 63 = 1
              · rw [h1] at hS; simp at hS
              · omega
            exact Nat.mod_eq_of_lt hLt63
          have hAbs1 : f64Abs f64One = f64One := by decide
          rw [hAbsZ, hAbs1] at hAbsEq; exact hAbsEq
        · have hGt : 2 ^ 1074 < (f64Val z).natAbs := Nat.lt_of_le_of_ne (Nat.le_of_not_lt hLt) (Ne.symm hEq)
          have hStep := f64Val_gt_one_step hFinZ hGt
          rw [two_pow_mul_eq 1022 1 1021 2 rfl rfl] at hStep
          exact int_sub_natAbs_ge_of_gt hVNonneg hGt hStep
    have hRLo : 2 ^ 1020 ≤ (f64Val r).natAbs := by
      have hErr : 2 ^ 51 * (Int.ofNat (2 ^ 1074) * f64Val r -
          (f64Val z * f64Val (powLogInvc idx) - Int.ofNat (2 ^ 2148))).natAbs ≤
          (f64Val z * f64Val (powLogInvc idx) - Int.ofNat (2 ^ 2148)).natAbs + 2 ^ 51 * 2 ^ 1074 := hR.2.1
      have hInvcVal : f64Val (powLogInvc idx) = Int.ofNat (2 ^ 1074) := by rw [hInvc1, f64Val_one]
      rw [hInvcVal] at hErr
      have hExFactor : f64Val z * Int.ofNat (2 ^ 1074) - Int.ofNat (2 ^ 2148) =
          Int.ofNat (2 ^ 1074) * (f64Val z - Int.ofNat (2 ^ 1074)) := by
        rw [two_pow_split 2148 1074 1074]; generalize (2 ^ 1074 : Nat) = P
        rw [int_ofNat_mul, Int.mul_sub, Int.mul_comm (Int.ofNat P) (f64Val z)]
      rw [hExFactor, ← Int.mul_sub, Int.natAbs_mul, Int.natAbs_mul, int_ofNat_natAbs] at hErr
      have hPos := Nat.two_pow_pos 1074
      have hCancel : 2 ^ 51 * (f64Val r - (f64Val z - Int.ofNat (2 ^ 1074))).natAbs ≤
          (f64Val z - Int.ofNat (2 ^ 1074)).natAbs + 2 ^ 51 := by
        have hL : 2 ^ 51 * (2 ^ 1074 * (f64Val r - (f64Val z - Int.ofNat (2 ^ 1074))).natAbs) =
            (2 ^ 51 * (f64Val r - (f64Val z - Int.ofNat (2 ^ 1074))).natAbs) * 2 ^ 1074 := by
          generalize (2 ^ 1074 : Nat) = P
          rw [← Nat.mul_assoc, Nat.mul_comm (2 ^ 51), Nat.mul_assoc, Nat.mul_comm P]
        have hR' : 2 ^ 1074 * (f64Val z - Int.ofNat (2 ^ 1074)).natAbs + 2 ^ 51 * 2 ^ 1074 =
            ((f64Val z - Int.ofNat (2 ^ 1074)).natAbs + 2 ^ 51) * 2 ^ 1074 := by
          generalize (2 ^ 1074 : Nat) = P
          rw [Nat.add_mul, Nat.mul_comm P]
        rw [hL, hR'] at hErr; exact Nat.le_of_mul_le_mul_right hErr hPos
      have hSp : 2 ^ 1021 = 2 * 2 ^ 1020 := two_pow_mul_eq 1021 1 1020 2 rfl rfl
      rw [hSp] at hZNe1
      exact nat_caseA_rlo_int hZNe1 (two_pow_lt_of_lt 100 1020 (by decide)) hCancel
    have hF1 := fast2Sum_props hD19.1 hPoly.1
      (by rw [hD19.2]; exact Nat.lt_trans hR.2.2 (two_pow_lt_of_lt 1068 2070 (by decide)))
      (by rw [hD19.2]; exact nat_caseA_d20_4le hRLo (two_pow_lt_of_lt 100 1020 (by decide)) hPoly.2.1)
    have hD16Lo : (f64Val r).natAbs ≤ 2 * (f64Val d16).natAbs + 1 := by
      have := hF1.2.2.2.2.2; rw [hD19.2] at this; exact this
    have hD16Hi : (f64Val d16).natAbs < 2 ^ 1070 := by
      have h := hF1.2.2.2.2.1; rw [hD19.2] at h
      rw [two_pow_mul_eq 1070 2 1068 4 rfl rfl]
      have hRB := hR.2.2; have hGt := two_pow_lt_of_lt 10 1068 (by decide)
      generalize (2 ^ 1068 : Nat) = P at hRB hGt ⊢
      exact nat_mul2_le3_lt4 h hRB hGt
    have hSmallLt : ∀ a b : Nat, a ≤ (f64Val r).natAbs → b < 100 → a + b < 2 ^ 1090 := by
      intro a b ha hb
      rw [two_pow_split 1090 22 1068]
      have hRB := hR.2.2; have hGt := two_pow_lt_of_lt 10 1068 (by decide)
      generalize (2 ^ 1068 : Nat) = P at hRB hGt ⊢
      exact nat_caseA_small_lt ha hb hRB hGt
    have hD0_3 : f64IsFinite d0_3 ∧ (f64Val d0_3).natAbs ≤ (f64Val r).natAbs / 2 ^ 49 + 6 := by
      have h := f64Add_bound_le hD0_2.1 hPoly.2.2.1 (by rw [hD0_2.2]; exact Nat.le_refl 0) hPoly.2.2.2.1
        (Nat.two_pow_pos 1090) (hSmallLt _ 4 (Nat.div_le_self _ _) (by decide))
      exact ⟨h.1, nat_caseA_d03_le h.2⟩
    have hD3_4Le : (f64Val d3_4).natAbs ≤ (f64Val r).natAbs / 2 ^ 49 + 1 := by
      have h1 := hF1.2.2.2.1; have h2 := hF1.2.2.2.2.1; rw [hD19.2] at h2
      exact nat_caseA_d34_le h1 h2
    have hD0_4 : f64IsFinite d0_4 ∧ (f64Val d0_4).natAbs ≤ (f64Val r).natAbs / 2 ^ 47 + 10 := by
      have h := f64Add_bound_le hD0_3.1 hF1.2.1 hD0_3.2 hD3_4Le
        (hSmallLt _ 6 (Nat.div_le_self _ _) (by decide)) (hSmallLt _ 1 (Nat.div_le_self _ _) (by decide))
      exact ⟨h.1, nat_caseA_d04_le h.2⟩
    have hD0_5 : f64IsFinite d0_5 ∧ (f64Val d0_5).natAbs ≤ (f64Val r).natAbs / 32 + 40 := by
      have h := f64Add_bound_le hD0_4.1 hPoly.2.2.2.2.1 hD0_4.2 hPoly.2.2.2.2.2
        (hSmallLt _ 10 (Nat.div_le_self _ _) (by decide)) (hSmallLt _ 20 (Nat.div_le_self _ _) (by decide))
      exact ⟨h.1, nat_caseA_d0_5_le h.2⟩
    have hF2 := fast2Sum_props hF1.1 hD0_5.1
      (Nat.lt_trans hD16Hi (two_pow_lt_of_lt 1070 2070 (by decide)))
      (nat_caseA_f2_4le hD0_5.2 hD16Lo hRLo (two_pow_lt_of_lt 100 1020 (by decide)))
    refine ⟨hF2.1, hF2.2.1, hF2.2.2.1, hF2.2.2.2.1, ?_⟩
    rw [two_pow_split 1085 15 1070]
    have hGt := two_pow_lt_of_lt 10 1070 (by decide)
    generalize (2 ^ 1070 : Nat) = P at hD16Hi hGt ⊢
    exact nat_mul2_le3_lt15 hF2.2.2.2.2.1 hD16Hi hGt

private theorem nat_caseB_d30_lt {x P : Nat} (h : x ≤ 1074 * 12 * P + 1074 * 12 * P / 2 ^ 52 + 1)
    (hGt : 2 ^ 100 < P) : x < 16384 * P := by omega

private theorem nat_caseB_d61_lt {d r P : Nat} (hD : d ≤ r / 2 ^ 50 + 4) (hr : r < 2 ^ 26 * P)
    (hGt : 2 ^ 100 < P) : d < P := by omega

private theorem nat_caseB_d05_lt {x P : Nat}
    (h : x ≤ P + 2 ^ 16 * P + (P + 2 ^ 16 * P) / 2 ^ 52 + 1) (hGt : 2 ^ 100 < P) :
    x < 2 * (2 ^ 16 * P) := by omega

private theorem nat_caseB_errR {e x P Q : Nat} (hE : 2 ^ 51 * e ≤ x + 2 ^ 51 * P)
    (hX : x < (2 ^ 37 * Q) * P) (hP : 0 < P) (hGt : 2 ^ 100 < Q) : e < Q * P := by
  have hMul : 2 ^ 51 * e < 2 ^ 51 * (Q * P) := by
    have h1 : (2 ^ 37 * Q + 2 ^ 51) * P < (2 ^ 51 * Q) * P :=
      Nat.mul_lt_mul_of_pos_right (by omega) hP
    have hRhs : (2 ^ 37 * Q) * P + 2 ^ 51 * P = (2 ^ 37 * Q + 2 ^ 51) * P :=
      (Nat.add_mul _ _ _).symm
    have hR2 : (2 ^ 51 * Q) * P = 2 ^ 51 * (Q * P) := Nat.mul_assoc _ _ _
    omega
  exact Nat.lt_of_mul_lt_mul_left hMul

private theorem nat_caseB_k0_d19lo {s a b : Int} {Q : Nat}
    (hErr : 2 ^ 53 * (s - (a + b)).natAbs ≤ (a + b).natAbs)
    (hSumLo : 5 * (2 ^ 34 * Q) - Q ≤ (a + b).natAbs) :
    4 * (2 ^ 34 * Q) ≤ s.natAbs := by omega

private theorem nat_caseB_knz_d30lo {d30 prod e P Q : Nat}
    (hProdLo : 11 * (2 ^ 52 * Q) * P ≤ prod)
    (hTri : prod ≤ P * d30 + e)
    (hErr : 2 ^ 53 * e ≤ prod + 2 ^ 52 * P)
    (hPos : 0 < P) (hGt : 2 ^ 100 < Q) : 10 * (2 ^ 52 * Q) ≤ d30 := by
  have h1 := Nat.mul_le_mul_left (2 ^ 53) hTri; rw [Nat.mul_add] at h1
  have hSwap : 2 ^ 53 * (P * d30) = (2 ^ 53 * d30) * P := by
    rw [← Nat.mul_assoc, Nat.mul_comm (2 ^ 53), Nat.mul_assoc, Nat.mul_comm P]
  rw [hSwap] at h1
  have hStep : (2 ^ 53 - 1) * prod ≤ (2 ^ 53 * d30) * P + 2 ^ 52 * P := by
    have : (2 ^ 53 - 1) * prod + prod = 2 ^ 53 * prod := by
      have hSub : (2 ^ 53 - 1) + 1 = 2 ^ 53 := by decide
      rw [← Nat.add_one_mul, hSub]
    omega
  have hLoMul : (2 ^ 53 - 1) * (11 * (2 ^ 52 * Q) * P) ≤ (2 ^ 53 - 1) * prod :=
    Nat.mul_le_mul_left _ hProdLo
  have hCmp : (2 ^ 53 * (10 * (2 ^ 52 * Q))) * P + 2 ^ 52 * P ≤
      (2 ^ 53 - 1) * (11 * (2 ^ 52 * Q) * P) := by
    have hEq : (2 ^ 53 - 1) * (11 * (2 ^ 52 * Q) * P) = ((2 ^ 53 - 1) * (11 * (2 ^ 52 * Q))) * P :=
      (Nat.mul_assoc _ _ _).symm
    rw [← Nat.add_mul, hEq]; exact Nat.mul_le_mul_right P (by omega)
  have hMul53 : (2 ^ 53 * (10 * (2 ^ 52 * Q))) * P ≤ (2 ^ 53 * d30) * P := by omega
  exact Nat.le_of_mul_le_mul_left (Nat.le_of_mul_le_mul_right hMul53 hPos) (by decide)

private theorem nat_caseB_knz_d19lo {d19 d31 d30 logc r : Int} {Q : Nat}
    (hD30Lo : 10 * (4 * (16 * Q)) ≤ d30.natAbs)
    (hLogc : logc.natAbs < 8 * (4 * (16 * Q))) (hR : r.natAbs < 16 * Q)
    (hD31Err : 2 ^ 53 * (d31 - (d30 + logc)).natAbs ≤ (d30 + logc).natAbs)
    (hD19Err : 2 ^ 53 * (d19 - (d31 + r)).natAbs ≤ (d31 + r).natAbs) :
    4 * Q ≤ d19.natAbs := by omega

private theorem nat_caseB_d16lo {d16 d19 d20 : Int} {Q : Nat}
    (hD19Lo : 4 * (2 * Q) ≤ d19.natAbs) (hD20 : d20.natAbs < Q)
    (hErr : 2 ^ 53 * (d16 - (d19 + d20)).natAbs ≤ (d19 + d20).natAbs) :
    2 * (2 * Q) ≤ d16.natAbs := by omega

private theorem nat_mul2_le3_lt2048 {h d P : Nat} (h1 : 2 * h ≤ 3 * d + 1) (hd : d < 1100 * P)
    (hGt : 2 ^ 10 < P) : h < 2048 * P := by omega

private theorem nat_caseB_d16exact {d16 d19 d31 d30 logc r d20 : Int} {Q : Nat}
    (hD30 : d30.natAbs < 1024 * (2 * (32 * (32 * Q))))
    (hLogc : logc.natAbs < 32 * (32 * Q)) (hR : r.natAbs < 32 * Q) (hD20 : d20.natAbs < Q)
    (hE1 : 2 ^ 53 * (d31 - (d30 + logc)).natAbs ≤ (d30 + logc).natAbs)
    (hE2 : 2 ^ 53 * (d19 - (d31 + r)).natAbs ≤ (d31 + r).natAbs)
    (hE3 : 2 ^ 53 * (d16 - (d19 + d20)).natAbs ≤ (d19 + d20).natAbs) :
    d16.natAbs < 1100 * (2 * (32 * (32 * Q))) := by omega

private theorem pow_log_caseB {z kd r d20 d6_1 d2_2 : BitVec 64} {kInt : Int} {idx : Nat}
    (hkB : kInt.natAbs ≤ 1074) (hNotA : ¬ (kInt = 0 ∧ (idx = 74 ∨ idx = 75)))
    (hFinKd : f64IsFinite kd) (hKdVal : f64Val kd = kInt * Int.ofNat (2 ^ 1074))
    (hFinLn2Hi : f64IsFinite powLogLn2Hi)
    (hLn2HiVal : 11 * Int.ofNat (2 ^ 1070) ≤ f64Val powLogLn2Hi ∧ f64Val powLogLn2Hi ≤ 12 * Int.ofNat (2 ^ 1070))
    (hFinLn2Lo : f64IsFinite powLogLn2Lo) (hLn2LoVal : (f64Val powLogLn2Lo).natAbs < 2 ^ 1030)
    (hFinLogc : f64IsFinite (powLogC idx)) (hLogcB : (f64Val (powLogC idx)).natAbs < 2 ^ 1073)
    (hFinTail : f64IsFinite (powLogTail idx)) (hTailB : (f64Val (powLogTail idx)).natAbs < 2 ^ 1030)
    (hFinR : f64IsFinite r) (hRB : (f64Val r).natAbs < 2 ^ 1068)
    (hRExactB : (f64Val z * f64Val (powLogInvc idx) - Int.ofNat (2 ^ 2148)).natAbs < 2 ^ 2141)
    (hRErr : 2 ^ 51 * (Int.ofNat (2 ^ 1074) * f64Val r -
        (f64Val z * f64Val (powLogInvc idx) - Int.ofNat (2 ^ 2148))).natAbs ≤
        (f64Val z * f64Val (powLogInvc idx) - Int.ofNat (2 ^ 2148)).natAbs + 2 ^ 51 * 2 ^ 1074)
    (hLIn0 : idx ≠ 74 ∧ idx ≠ 75 →
      (f64Val (powLogC idx) * Int.ofNat (2 ^ 1074) +
        (f64Val z * f64Val (powLogInvc idx) - Int.ofNat (2 ^ 2148))).natAbs ≥ 5 * 2 ^ 1064 * 2 ^ 1074)
    (hFinD20 : f64IsFinite d20) (hD20B : (f64Val d20).natAbs < 2 ^ 1063)
    (hFinD6_1 : f64IsFinite d6_1) (hD6_1B : (f64Val d6_1).natAbs ≤ (f64Val r).natAbs / 2 ^ 50 + 4)
    (hFinD2_2 : f64IsFinite d2_2) (hD2_2B : (f64Val d2_2).natAbs < 2 ^ 1062) :
    let d3_0 := Arm64.fpMul64 kd powLogLn2Hi
    let d0_0 := Arm64.fpMul64 kd powLogLn2Lo
    let d3_1 := Arm64.fpAdd64 d3_0 (powLogC idx)
    let d0_1 := Arm64.fpAdd64 d0_0 (powLogTail idx)
    let d19 := Arm64.fpAdd64 d3_1 r
    let d3_2 := Arm64.fpSub64 d3_1 d19
    let d16 := Arm64.fpAdd64 d19 d20
    let d3_3 := Arm64.fpAdd64 d3_2 r
    let d7_3 := Arm64.fpSub64 d19 d16
    let d0_2 := Arm64.fpAdd64 d0_1 d3_3
    let d3_4 := Arm64.fpAdd64 d7_3 d20
    let d0_3 := Arm64.fpAdd64 d0_2 d6_1
    let d0_4 := Arm64.fpAdd64 d0_3 d3_4
    let d0_5 := Arm64.fpAdd64 d0_4 d2_2
    let hi := Arm64.fpAdd64 d16 d0_5
    let lo := Arm64.fpAdd64 (Arm64.fpSub64 d16 hi) d0_5
    f64IsFinite hi ∧ f64IsFinite lo ∧ (f64Val hi = 0 → f64Val lo = 0) ∧
    2 ^ 50 * (f64Val lo).natAbs ≤ (f64Val hi).natAbs ∧ (f64Val hi).natAbs < 2 ^ 1085 := by
  dsimp only
  let d3_0 := Arm64.fpMul64 kd powLogLn2Hi
  let d0_0 := Arm64.fpMul64 kd powLogLn2Lo
  let d3_1 := Arm64.fpAdd64 d3_0 (powLogC idx)
  let d0_1 := Arm64.fpAdd64 d0_0 (powLogTail idx)
  let d19 := Arm64.fpAdd64 d3_1 r
  let d3_2 := Arm64.fpSub64 d3_1 d19
  let d16 := Arm64.fpAdd64 d19 d20
  let d3_3 := Arm64.fpAdd64 d3_2 r
  let d7_3 := Arm64.fpSub64 d19 d16
  let d0_2 := Arm64.fpAdd64 d0_1 d3_3
  let d3_4 := Arm64.fpAdd64 d7_3 d20
  let d0_3 := Arm64.fpAdd64 d0_2 d6_1
  let d0_4 := Arm64.fpAdd64 d0_3 d3_4
  let d0_5 := Arm64.fpAdd64 d0_4 d2_2
  have hKdAbs : (f64Val kd).natAbs ≤ 1074 * 2 ^ 1074 := by
    rw [hKdVal, Int.natAbs_mul, int_ofNat_natAbs]
    generalize (2 ^ 1074 : Nat) = P; exact Nat.mul_le_mul_right P hkB
  have hKdLt : (f64Val kd).natAbs < 2 ^ 1085 := by
    rw [two_pow_split 1085 11 1074]
    have hPos := Nat.two_pow_pos 1074
    generalize (2 ^ 1074 : Nat) = P at hKdAbs hPos ⊢
    exact Nat.lt_of_le_of_lt hKdAbs (Nat.mul_lt_mul_of_pos_right (by decide) hPos)
  have hD3_0 : f64IsFinite d3_0 ∧ (f64Val d3_0).natAbs < 2 ^ 1084 ∧
      2 ^ 53 * (Int.ofNat (2 ^ 1074) * f64Val d3_0 - f64Val kd * f64Val powLogLn2Hi).natAbs ≤
      (f64Val kd * f64Val powLogLn2Hi).natAbs + 2 ^ 52 * 2 ^ 1074 := by
    have hLn2HiLt : (f64Val powLogLn2Hi).natAbs < 2 ^ 1074 := by
      rw [two_pow_mul_eq 1074 4 1070 16 rfl rfl]
      have hPos := Nat.two_pow_pos 1070
      generalize (2 ^ 1070 : Nat) = P at hPos hLn2HiVal ⊢
      exact int_natAbs_lt_of_between_mul hPos hLn2HiVal.1 hLn2HiVal.2
    have hM := f64Mul_small_props hFinKd hFinLn2Hi
      (Nat.lt_trans hKdLt (two_pow_lt_of_lt 1085 1200 (by decide)))
      (Nat.lt_trans hLn2HiLt (two_pow_lt_of_lt 1074 1200 (by decide)))
    have hProd : (f64Val kd).natAbs * (f64Val powLogLn2Hi).natAbs ≤ (1074 * 12 * 2 ^ 1070) * 2 ^ 1074 := by
      have h1 : (f64Val powLogLn2Hi).natAbs ≤ 12 * 2 ^ 1070 := by
        generalize (2 ^ 1070 : Nat) = P at hLn2HiVal ⊢
        exact int_natAbs_le_of_between_mul hLn2HiVal.1 hLn2HiVal.2
      have h2 := Nat.mul_le_mul hKdAbs h1
      have hEq : 1074 * 2 ^ 1074 * (12 * 2 ^ 1070) = 1074 * 12 * 2 ^ 1070 * 2 ^ 1074 := by
        generalize (2 ^ 1074 : Nat) = P; generalize (2 ^ 1070 : Nat) = Q
        rw [Nat.mul_assoc 1074, Nat.mul_left_comm P 12, Nat.mul_comm P Q,
          ← Nat.mul_assoc 1074, ← Nat.mul_assoc (1074 * 12)]
      rw [hEq] at h2; exact h2
    have hMB := f64Mul_abs_le_of_mul_le hFinKd hFinLn2Hi
      (Nat.lt_trans hKdLt (two_pow_lt_of_lt 1085 1200 (by decide)))
      (Nat.lt_trans hLn2HiLt (two_pow_lt_of_lt 1074 1200 (by decide))) hProd
    refine ⟨hM.1, ?_, hM.2⟩
    rw [two_pow_mul_eq 1084 14 1070 16384 rfl rfl]
    have h1 := hMB.2; have h2 := two_pow_lt_of_lt 100 1070 (by decide)
    generalize (2 ^ 1070 : Nat) = P at h1 h2 ⊢
    exact nat_caseB_d30_lt h1 h2
  have hD0_0 := f64Mul_pow2_lt hFinKd hFinLn2Lo hKdLt hLn2LoVal (pr := 1042) (by decide) (by decide) (by decide) rfl
  have hD0_1 := f64Add_pow2_lt hD0_0.1 hFinTail hD0_0.2 hTailB (pr := 1043) (by decide) (by decide) (by decide) rfl
  have hD3_1 := f64TwoSum_err_bound hD3_0.1 hFinLogc hD3_0.2.1 hLogcB (ps := 1085) (pe := 1035)
    (by decide) (by decide) (by decide) (by decide) rfl rfl
  have hD19 := f64TwoSum_err_bound hD3_1.1 hFinR hD3_1.2.1 hRB (ps := 1086) (pe := 1036)
    (by decide) (by decide) (by decide) (by decide) rfl rfl
  have hD16 := f64TwoSum_err_bound hD19.1 hFinD20 hD19.2.1 hD20B (ps := 1087) (pe := 1037)
    (by decide) (by decide) (by decide) (by decide) rfl rfl
  have hD0_2 := f64Add_pow2_lt hD0_1.1 hD19.2.2.2.1 hD0_1.2 hD19.2.2.2.2 (pr := 1044) (by decide) (by decide) (by decide) rfl
  have hD6_1Lt : (f64Val d6_1).natAbs < 2 ^ 1042 := by
    have hRB' : (f64Val r).natAbs < 2 ^ 26 * 2 ^ 1042 := by
      rw [← two_pow_split 1068 26 1042]; exact hRB
    exact nat_caseB_d61_lt hD6_1B hRB' (two_pow_lt_of_lt 100 1042 (by decide))
  have hD0_3 := f64Add_pow2_lt hD0_2.1 hFinD6_1 hD0_2.2 hD6_1Lt (pr := 1045) (by decide) (by decide) (by decide) rfl
  have hD0_4 := f64Add_pow2_lt hD0_3.1 hD16.2.2.2.1 hD0_3.2 hD16.2.2.2.2 (pr := 1046) (by decide) (by decide) (by decide) rfl
  have hD0_5' : f64IsFinite d0_5 ∧ (f64Val d0_5).natAbs < 2 ^ 1063 := by
    have hA := f64Add_bound_le hD0_4.1 hFinD2_2 (Nat.le_of_lt hD0_4.2) (Nat.le_of_lt hD2_2B)
      (two_pow_lt_of_lt 1046 1090 (by decide)) (two_pow_lt_of_lt 1062 1090 (by decide))
    refine ⟨hA.1, ?_⟩
    have h1 := hA.2
    rw [two_pow_split 1062 16 1046] at h1
    rw [two_pow_mul_eq 1063 1 1062 2 rfl rfl, two_pow_split 1062 16 1046]
    have h2 := two_pow_lt_of_lt 100 1046 (by decide)
    generalize (2 ^ 1046 : Nat) = P at h1 h2 ⊢
    exact nat_caseB_d05_lt h1 h2
  have hD19Lo : 4 * 2 ^ 1064 ≤ (f64Val d19).natAbs := by
    by_cases hk0 : kInt = 0
    · have hNe : idx ≠ 74 ∧ idx ≠ 75 := by
        constructor <;> intro hEq <;> exact hNotA ⟨hk0, by simp [hEq]⟩
      have hKd0 : f64Val kd = 0 := by rw [hKdVal, hk0, Int.zero_mul]
      have hD3_0Z := f64Mul_zero_left hFinKd hFinLn2Hi hKd0
      have hLIn := hLIn0 hNe
      have hSumLo : 5 * 2 ^ 1064 - 2 ^ 1030 ≤ (f64Val (powLogC idx) + f64Val r).natAbs := by
        have hTri : (f64Val (powLogC idx) * Int.ofNat (2 ^ 1074) +
            (f64Val z * f64Val (powLogInvc idx) - Int.ofNat (2 ^ 2148))).natAbs ≤
            (Int.ofNat (2 ^ 1074) * (f64Val (powLogC idx) + f64Val r)).natAbs +
            (Int.ofNat (2 ^ 1074) * f64Val r -
              (f64Val z * f64Val (powLogInvc idx) - Int.ofNat (2 ^ 2148))).natAbs := by
          have hEq : f64Val (powLogC idx) * Int.ofNat (2 ^ 1074) +
              (f64Val z * f64Val (powLogInvc idx) - Int.ofNat (2 ^ 2148)) =
              Int.ofNat (2 ^ 1074) * (f64Val (powLogC idx) + f64Val r) -
              (Int.ofNat (2 ^ 1074) * f64Val r -
                (f64Val z * f64Val (powLogInvc idx) - Int.ofNat (2 ^ 2148))) := by
            generalize (2 ^ 1074 : Nat) = P
            rw [Int.mul_add, Int.mul_comm (Int.ofNat P) (f64Val (powLogC idx))]
            exact int_add_sub_eq _ _ _
          rw [hEq]; exact nat_tri_sub _ _
        have hPosP := Nat.two_pow_pos 1074
        have hErrR : (Int.ofNat (2 ^ 1074) * f64Val r -
            (f64Val z * f64Val (powLogInvc idx) - Int.ofNat (2 ^ 2148))).natAbs <
            2 ^ 1030 * 2 ^ 1074 := by
          have hRB' : (f64Val z * f64Val (powLogInvc idx) - Int.ofNat (2 ^ 2148)).natAbs <
              (2 ^ 37 * 2 ^ 1030) * 2 ^ 1074 := by
            rw [← two_pow_split 1067 37 1030, ← two_pow_split 2141 1067 1074]; exact hRExactB
          have hGt1030 := two_pow_lt_of_lt 100 1030 (by decide)
          generalize (2 ^ 1074 : Nat) = P at hRErr hRB' hPosP ⊢
          generalize (2 ^ 1030 : Nat) = Q at hRB' hGt1030 ⊢
          exact nat_caseB_errR hRErr hRB' hPosP hGt1030
        have hRClose : (5 * 2 ^ 1064 - 2 ^ 1030) * 2 ^ 1074 ≤
            (f64Val (powLogC idx) + f64Val r).natAbs * 2 ^ 1074 := by
          have hAbs : (Int.ofNat (2 ^ 1074) * (f64Val (powLogC idx) + f64Val r)).natAbs =
              (f64Val (powLogC idx) + f64Val r).natAbs * 2 ^ 1074 := by
            rw [Int.natAbs_mul, int_ofNat_natAbs]
            generalize (2 ^ 1074 : Nat) = P; exact Nat.mul_comm P _
          rw [hAbs] at hTri
          rw [two_pow_split 1064 34 1030] at hLIn ⊢
          generalize (2 ^ 1074 : Nat) = P at hLIn hTri hErrR ⊢
          generalize (2 ^ 1030 : Nat) = Q at hLIn hErrR ⊢
          exact nat_caseB_rclose hLIn hTri hErrR
        generalize (2 ^ 1074 : Nat) = P at hRClose hPosP
        generalize (5 * 2 ^ 1064 - 2 ^ 1030 : Nat) = A at hRClose ⊢
        exact Nat.le_of_mul_le_mul_right hRClose hPosP
      have hD3_1Eq : f64Val d3_1 = f64Val (powLogC idx) := f64Zero_add_val hD3_0Z.1 hFinLogc hD3_0Z.2
      have hD19Err := hD19.2.2.1; rw [hD3_1Eq] at hD19Err
      rw [two_pow_split 1064 34 1030] at hSumLo ⊢
      generalize (2 ^ 1030 : Nat) = Q at hSumLo ⊢
      exact nat_caseB_k0_d19lo hD19Err hSumLo
    · have hkGe1 : 1 ≤ kInt.natAbs := Int.natAbs_pos.mpr hk0
      have hProdLo : 11 * 2 ^ 1070 * 2 ^ 1074 ≤ (f64Val kd * f64Val powLogLn2Hi).natAbs := by
        rw [Int.natAbs_mul, hKdVal, Int.natAbs_mul, int_ofNat_natAbs]
        have hLn2Lo : 11 * 2 ^ 1070 ≤ (f64Val powLogLn2Hi).natAbs := by
          generalize (2 ^ 1070 : Nat) = P at hLn2HiVal ⊢
          exact int_natAbs_ge_of_between_mul hLn2HiVal.1
        have hEq : 11 * 2 ^ 1070 * 2 ^ 1074 = (1 * 2 ^ 1074) * (11 * 2 ^ 1070) := by
          generalize (2 ^ 1074 : Nat) = P; generalize (2 ^ 1070 : Nat) = Q
          rw [Nat.one_mul, Nat.mul_comm]
        rw [hEq]
        generalize (2 ^ 1074 : Nat) = P; generalize (2 ^ 1070 : Nat) = Q at hLn2Lo ⊢
        exact Nat.mul_le_mul (Nat.mul_le_mul_right P hkGe1) hLn2Lo
      have hD3_0Lo : 10 * 2 ^ 1070 ≤ (f64Val d3_0).natAbs := by
        have hTri : (f64Val kd * f64Val powLogLn2Hi).natAbs ≤
            2 ^ 1074 * (f64Val d3_0).natAbs +
            (Int.ofNat (2 ^ 1074) * f64Val d3_0 - f64Val kd * f64Val powLogLn2Hi).natAbs := by
          have hM : (Int.ofNat (2 ^ 1074) * f64Val d3_0).natAbs = 2 ^ 1074 * (f64Val d3_0).natAbs := by
            rw [Int.natAbs_mul, int_ofNat_natAbs]
          rw [← hM]; exact nat_tri_rev _ _
        rw [two_pow_split 1070 52 1018] at hProdLo ⊢
        have hPos := Nat.two_pow_pos 1074
        have hGt := two_pow_lt_of_lt 100 1018 (by decide)
        have hErr := hD3_0.2.2
        generalize (2 ^ 1074 : Nat) = P at hProdLo hTri hErr hPos
        generalize (2 ^ 1018 : Nat) = Q at hProdLo hGt ⊢
        exact nat_caseB_knz_d30lo hProdLo hTri hErr hPos hGt
      have hD30' : 10 * (4 * (16 * 2 ^ 1064)) ≤ (f64Val d3_0).natAbs := by
        rw [← two_pow_mul_eq 1068 4 1064 16 rfl rfl, ← two_pow_mul_eq 1070 2 1068 4 rfl rfl]; exact hD3_0Lo
      have hLogc' : (f64Val (powLogC idx)).natAbs < 8 * (4 * (16 * 2 ^ 1064)) := by
        rw [← two_pow_mul_eq 1068 4 1064 16 rfl rfl, ← two_pow_mul_eq 1070 2 1068 4 rfl rfl,
            ← two_pow_mul_eq 1073 3 1070 8 rfl rfl]; exact hLogcB
      have hR' : (f64Val r).natAbs < 16 * 2 ^ 1064 := by
        rw [← two_pow_mul_eq 1068 4 1064 16 rfl rfl]; exact hRB
      generalize (2 ^ 1064 : Nat) = Q at hD30' hLogc' hR' ⊢
      exact nat_caseB_knz_d19lo hD30' hLogc' hR' hD3_1.2.2.1 hD19.2.2.1
  have hD16Lo : 2 ^ 1065 ≤ (f64Val d16).natAbs := by
    rw [two_pow_mul_eq 1065 1 1064 2 rfl rfl, two_pow_mul_eq 1064 1 1063 2 rfl rfl]
    rw [two_pow_mul_eq 1064 1 1063 2 rfl rfl] at hD19Lo
    generalize (2 ^ 1063 : Nat) = Q at hD19Lo hD20B ⊢
    exact nat_caseB_d16lo hD19Lo hD20B hD16.2.2.1
  have hF2 := fast2Sum_props hD16.1 hD0_5'.1
    (Nat.lt_trans hD16.2.1 (two_pow_lt_of_lt 1087 2070 (by decide)))
    (by rw [two_pow_mul_eq 1065 2 1063 4 rfl rfl] at hD16Lo
        have h1 := hD0_5'.2
        generalize (2 ^ 1063 : Nat) = Q at h1 hD16Lo
        exact Nat.le_trans (Nat.mul_le_mul_left 4 (Nat.le_of_lt h1)) hD16Lo)
  refine ⟨hF2.1, hF2.2.1, hF2.2.2.1, hF2.2.2.2.1, ?_⟩
  have hHiB := hF2.2.2.2.2.1
  have hD16Exact : (f64Val d16).natAbs < 1100 * 2 ^ 1074 := by
    have hD30' : (f64Val d3_0).natAbs < 1024 * (2 * (32 * (32 * 2 ^ 1063))) := by
      rw [← two_pow_mul_eq 1068 5 1063 32 rfl rfl, ← two_pow_mul_eq 1073 5 1068 32 rfl rfl,
          ← two_pow_mul_eq 1074 1 1073 2 rfl rfl, ← two_pow_mul_eq 1084 10 1074 1024 rfl rfl]
      exact hD3_0.2.1
    have hLogc' : (f64Val (powLogC idx)).natAbs < 32 * (32 * 2 ^ 1063) := by
      rw [← two_pow_mul_eq 1068 5 1063 32 rfl rfl, ← two_pow_mul_eq 1073 5 1068 32 rfl rfl]; exact hLogcB
    have hR' : (f64Val r).natAbs < 32 * 2 ^ 1063 := by
      rw [← two_pow_mul_eq 1068 5 1063 32 rfl rfl]; exact hRB
    rw [two_pow_mul_eq 1074 1 1073 2 rfl rfl, two_pow_mul_eq 1073 5 1068 32 rfl rfl,
        two_pow_mul_eq 1068 5 1063 32 rfl rfl]
    generalize (2 ^ 1063 : Nat) = Q at hD30' hLogc' hR' hD20B ⊢
    exact nat_caseB_d16exact hD30' hLogc' hR' hD20B hD3_1.2.2.1 hD19.2.2.1 hD16.2.2.1
  rw [two_pow_mul_eq 1085 11 1074 2048 rfl rfl]
  have hGt := two_pow_lt_of_lt 10 1074 (by decide)
  generalize (2 ^ 1074 : Nat) = P at hD16Exact hGt ⊢
  exact nat_mul2_le3_lt2048 hHiB hD16Exact hGt

/-- Core `log_inline` theorem: for any `x9` whose extracted exponent integer satisfies `|k| ≤ 1074`,
    `powLogInlineHiLo x9 = (hi, lo)` produces finite `(hi, lo)` with `|hi| < 2048`,
    `hi = 0 → lo = 0`, and `2^50 * |lo| ≤ |hi|`. -/
theorem pow_log_inline_spec {x9 : BitVec 64}
    (hkB : (((x9 + 0xc019_6aab_0000_0000#64).sshiftRight 52).truncate 32).toInt.natAbs ≤ 1074) :
    let (hi, lo) := powLogInlineHiLo x9
    f64IsFinite hi ∧ f64IsFinite lo ∧
    (f64Val hi = 0 → f64Val lo = 0) ∧
    2 ^ 50 * (f64Val lo).natAbs ≤ (f64Val hi).natAbs ∧
    (f64Val hi).natAbs < 2 ^ 1085 := by
  have hHdr := checkPowLogHeader_ok
  unfold checkPowLogHeaderVals at hHdr
  simp only [Bool.and_eq_true, decide_eq_true_eq] at hHdr
  obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨hOk0, hOk1⟩, hOk2⟩, hOk3⟩, hOk4⟩, hOk5⟩, hOk6⟩, hOk7⟩, hOk8⟩,
    hLn2HiLo⟩, hLn2HiHi⟩, hLn2LoB⟩, hP0Eq⟩, hP1B⟩, hP2B⟩, hP3B⟩, hP4B⟩, hP5B⟩, hP6B⟩ := hHdr
  have hScale : ∀ {c : BitVec 64} {n m : Nat}, f64Val900Ok c = true →
      (f64Val900 c).natAbs < 2 ^ n → n + 900 = m → (f64Val c).natAbs < 2 ^ m := by
    intro c n m hOk hLt hEq
    rw [← hEq, f64Val_eq_val900_mul hOk, pow_natAbs_mul, Nat.pow_add]
    have hPos := Nat.two_pow_pos 900
    generalize (2 ^ 900 : Nat) = P at hPos ⊢
    exact Nat.mul_lt_mul_of_pos_right hLt hPos
  have hLn2HiVal : 11 * Int.ofNat (2 ^ 1070) ≤ f64Val powLogLn2Hi ∧
      f64Val powLogLn2Hi ≤ 12 * Int.ofNat (2 ^ 1070) := by
    rw [f64Val_eq_val900_mul hOk0, two_pow_split 1070 170 900]
    have hP : (0 : Int) ≤ Int.ofNat (2 ^ 900) := Int.natCast_nonneg _
    have hM : ∀ a : Int, a * Int.ofNat (2 ^ 170 * 2 ^ 900) = (a * Int.ofNat (2 ^ 170)) * Int.ofNat (2 ^ 900) := by
      intro a; generalize (2 ^ 900 : Nat) = P; rw [int_ofNat_mul, Int.mul_assoc]
    rw [hM 11, hM 12]
    exact ⟨Int.mul_le_mul_of_nonneg_right hLn2HiLo hP, Int.mul_le_mul_of_nonneg_right hLn2HiHi hP⟩
  have hP0Val : f64Val powLogPoly0 = -Int.ofNat (2 ^ 1073) := by
    rw [f64Val_eq_val900_mul hOk2, hP0Eq, two_pow_split 1073 173 900]
    generalize (2 ^ 900 : Nat) = P; rw [int_ofNat_mul, Int.neg_mul]
  have hZ := pow_log_z_bounds x9
  dsimp only at hZ
  obtain ⟨hIdxLt, _, _, hFinZ, hSignZ, hZValLe, hZValLt⟩ := hZ
  have hTab := powLogEntry_props hIdxLt
  obtain ⟨hFinInvc, hFinLogc, hFinTail, hInvcPos, hRlo, hRhi, hLogcB, hTailB, h7475, hNe7475⟩ := hTab
  have hZInvc1 := Int.mul_le_mul_of_nonneg_right hZValLe (Int.le_of_lt hInvcPos)
  have hZInvc2 := Int.mul_lt_mul_of_pos_right hZValLt hInvcPos
  have hRExactB : (f64Val _ * f64Val (powLogInvc _) - Int.ofNat (2 ^ 2148)).natAbs < 2 ^ 2141 :=
    int_between_natAbs_lt (Int.sub_le_sub_right hZInvc1 _) (Int.sub_lt_sub_right hZInvc2 _) hRlo hRhi
  have hR := pow_log_r_props hFinZ hFinInvc hRExactB
  dsimp only at hR
  have hPoly := pow_log_poly_bounds hR.1 hR.2.2
    (f64IsFinite_of_val900Ok hOk2) hP0Val
    (f64IsFinite_of_val900Ok hOk3) (hScale (m := 1075) hOk3 hP1B rfl)
    (f64IsFinite_of_val900Ok hOk4) (hScale (m := 1075) hOk4 hP2B rfl)
    (f64IsFinite_of_val900Ok hOk5) (hScale (m := 1075) hOk5 hP3B rfl)
    (f64IsFinite_of_val900Ok hOk6) (hScale (m := 1075) hOk6 hP4B rfl)
    (f64IsFinite_of_val900Ok hOk7) (hScale (m := 1075) hOk7 hP5B rfl)
    (f64IsFinite_of_val900Ok hOk8) (hScale (m := 1075) hOk8 hP6B rfl)
  dsimp only at hPoly
  have hKd := evalIntToFp64_32_exact (w := ((x9 + 0xc019_6aab_0000_0000#64).sshiftRight 52).truncate 32)
    (Nat.le_trans hkB (by decide))
  dsimp only at hKd
  unfold powLogInlineHiLo; dsimp only
  by_cases hA : (((x9 + 0xc019_6aab_0000_0000#64).sshiftRight 52).truncate 32).toInt = 0 ∧
      ((((x9 + 0xc019_6aab_0000_0000#64) >>> 45) &&& 0x7f#64).toNat = 74 ∨
       (((x9 + 0xc019_6aab_0000_0000#64) >>> 45) &&& 0x7f#64).toNat = 75)
  · obtain ⟨hInvc1, hLogc0, hTail0⟩ := h7475 hA.2
    exact pow_log_caseA hFinZ hSignZ hKd.1 (by rw [hKd.2, hA.1, Int.zero_mul])
      (f64IsFinite_of_val900Ok hOk0) (f64IsFinite_of_val900Ok hOk1)
      (f64IsFinite_of_val900Ok hOk2) hPoly.2.2.2.2.2.2.1
      hInvc1 hLogc0 hTail0 hR
      ⟨hPoly.2.1, hPoly.2.2.1, hPoly.2.2.2.2.1, hPoly.2.2.2.2.2.1,
       hPoly.2.2.2.2.2.2.2.1, hPoly.2.2.2.2.2.2.2.2.1⟩
  · let idx := (((x9 + 0xc019_6aab_0000_0000#64) >>> 45) &&& 0x7f#64).toNat
    let z := x9 - ((x9 + 0xc019_6aab_0000_0000#64) &&& 0xfff0_0000_0000_0000#64)
    have hLIn0 : idx ≠ 74 ∧ idx ≠ 75 →
        (f64Val (powLogC idx) * Int.ofNat (2 ^ 1074) +
          (f64Val z * f64Val (powLogInvc idx) - Int.ofNat (2 ^ 2148))).natAbs ≥ 5 * 2 ^ 1064 * 2 ^ 1074 := by
      intro hNe
      have hBase := hNe7475 hNe
      have hLo := Int.add_le_add_left (Int.sub_le_sub_right hZInvc1 (Int.ofNat (2 ^ 2148)))
        (f64Val (powLogC idx) * Int.ofNat (2 ^ 1074))
      have hHi := Int.add_lt_add_left (Int.sub_lt_sub_right hZInvc2 (Int.ofNat (2 ^ 2148)))
        (f64Val (powLogC idx) * Int.ofNat (2 ^ 1074))
      rcases hBase with ⟨_, h2⟩ | ⟨h1, _⟩
      · exact int_between_natAbs_ge_neg hHi h2
      · exact int_between_natAbs_ge_pos hLo h1
    exact pow_log_caseB hkB hA hKd.1 hKd.2
      (f64IsFinite_of_val900Ok hOk0) hLn2HiVal
      (f64IsFinite_of_val900Ok hOk1) (hScale (m := 1030) hOk1 hLn2LoB rfl)
      hFinLogc hLogcB hFinTail hTailB hR.1 hR.2.2 hRExactB hR.2.1 hLIn0
      hPoly.2.1 hPoly.2.2.2.1 hPoly.2.2.2.2.1 hPoly.2.2.2.2.2.1
      hPoly.2.2.2.2.2.2.2.1 hPoly.2.2.2.2.2.2.2.2.2

/-! ### 5b. `y * log` and `exp_inline` Summaries -/

private theorem f64Abs_lt_of_exp_lt {x : BitVec 64} {e : Nat} (he : e ≤ 2047)
    (hExp : (x.toNat >>> 52) % 2048 < e) :
    f64Abs x < BitVec.ofNat 64 (e <<< 52) := by
  unfold f64Abs
  rw [BitVec.lt_def, BitVec.toNat_and]
  have hm : (0x7fff_ffff_ffff_ffff#64).toNat = 2 ^ 63 - 1 := by decide
  rw [hm, Nat.and_two_pow_sub_one_eq_mod, BitVec.toNat_ofNat]
  simp only [Nat.shiftLeft_eq, Nat.shiftRight_eq_div_pow] at hExp ⊢
  have hMod : e * 2 ^ 52 % 2 ^ 64 = e * 2 ^ 52 := Nat.mod_eq_of_lt (by omega)
  rw [hMod]
  have hx := x.isLt
  have hDiv : (x.toNat % 2 ^ 63) / 2 ^ 52 = (x.toNat / 2 ^ 52) % 2048 := by omega
  omega

private theorem f64Abs_ge_of_exp_ge {x : BitVec 64} {e : Nat} (he : e ≤ 2047)
    (hExp : e ≤ (x.toNat >>> 52) % 2048) :
    BitVec.ofNat 64 (e <<< 52) ≤ f64Abs x := by
  unfold f64Abs
  rw [BitVec.le_def, BitVec.toNat_and]
  have hm : (0x7fff_ffff_ffff_ffff#64).toNat = 2 ^ 63 - 1 := by decide
  rw [hm, Nat.and_two_pow_sub_one_eq_mod, BitVec.toNat_ofNat]
  simp only [Nat.shiftLeft_eq, Nat.shiftRight_eq_div_pow] at hExp ⊢
  have hMod : e * 2 ^ 52 % 2 ^ 64 = e * 2 ^ 52 := Nat.mod_eq_of_lt (by omega)
  rw [hMod]
  have hx := x.isLt
  have hDiv : (x.toNat % 2 ^ 63) / 2 ^ 52 = (x.toNat / 2 ^ 52) % 2048 := by omega
  omega

/-- On `pow`'s tiny-product return path (`w8 ≤ 0x3c8`), `d0` is finite with `|d0| < 0.5`,
    so `1.0 + d0` is finite and strictly positive. -/
theorem pow_y_mul_log_tiny_bound {d0 : BitVec 64}
    (hExp : (d0.toNat >>> 52) % 2048 ≤ 0x3c8) :
    f64IsFinite d0 ∧ (f64Val d0).natAbs < 2 ^ 1073 := by
  have hLt : f64Abs d0 < BitVec.ofNat 64 (0x3c9 <<< 52) :=
    f64Abs_lt_of_exp_lt (by decide) (by omega)
  have hB := f64Val_bound_lt_pow2 (e := 0x3c9) (by decide) (by decide) hLt
  have hB2 : (f64Val d0).natAbs < 2 ^ 1020 := by
    have hEq : 0x3c9 + 51 = 1020 := rfl; rw [← hEq]; exact hB.2
  exact ⟨hB.1, Nat.lt_trans hB2 (two_pow_lt_of_lt 1020 1073 (by decide))⟩

private theorem nat_ylog_prod_lt {d0 prod e P Q : Nat}
    (hD0 : d0 < Q) (hTri : prod ≤ P * d0 + e)
    (hErr : 2 ^ 53 * e ≤ prod + 2 ^ 52 * P) (hPos : 0 < P) (hGt : 2 ^ 10 < Q) :
    prod < 2 * Q * P := by
  have h1 := Nat.mul_le_mul_left (2 ^ 53) hTri; rw [Nat.mul_add] at h1
  have hSwap : 2 ^ 53 * (P * d0) = (2 ^ 53 * d0) * P := by
    rw [← Nat.mul_assoc, Nat.mul_comm (2 ^ 53), Nat.mul_assoc, Nat.mul_comm P]
  rw [hSwap] at h1
  have hStep : (2 ^ 53 - 1) * prod ≤ (2 ^ 53 * d0) * P + 2 ^ 52 * P := by
    have : (2 ^ 53 - 1) * prod + prod = 2 ^ 53 * prod := by
      have hSub : (2 ^ 53 - 1) + 1 = 2 ^ 53 := by decide
      rw [← Nat.add_one_mul, hSub]
    omega
  have hHi : (2 ^ 53 * d0) * P + 2 ^ 52 * P < ((2 ^ 53 - 1) * (2 * Q)) * P := by
    rw [← Nat.add_mul]; exact Nat.mul_lt_mul_of_pos_right (by omega) hPos
  have hR : ((2 ^ 53 - 1) * (2 * Q)) * P = (2 ^ 53 - 1) * (2 * Q * P) := Nat.mul_assoc _ _ _
  rw [hR] at hHi
  exact Nat.lt_of_mul_lt_mul_left (Nat.lt_of_le_of_lt hStep hHi)

private theorem nat_ylog_err_lt {e prod P Q : Nat}
    (hErr : 2 ^ 53 * e ≤ prod + 2 ^ 52 * P) (hProd : prod < 2 * (2 ^ 51 * Q) * P)
    (hPos : 0 < P) (hGt : 2 ^ 10 < Q) : e < Q * P := by
  have h1 : 2 ^ 53 * e < (2 ^ 53 * Q) * P := by
    have h2 : (2 * (2 ^ 51 * Q) + 2 ^ 52) * P < (2 ^ 53 * Q) * P :=
      Nat.mul_lt_mul_of_pos_right (by omega) hPos
    have hEq : 2 * (2 ^ 51 * Q) * P + 2 ^ 52 * P = (2 * (2 ^ 51 * Q) + 2 ^ 52) * P :=
      (Nat.add_mul _ _ _).symm
    omega
  rw [Nat.mul_assoc] at h1
  exact Nat.lt_of_mul_lt_mul_left h1

private theorem nat_ylog_d1_lt' {d1 e err P Q : Nat}
    (hTri : P * d1 ≤ e + err) (hErr : 2 ^ 51 * err ≤ e + 2 ^ 51 * P)
    (hE : e < Q * P) (hPos : 0 < P) (hGt : 2 ^ 10 < Q) : d1 < 2 * Q := by
  have h1 := Nat.mul_le_mul_left (2 ^ 51) hTri; rw [Nat.mul_add] at h1
  have hSwap : 2 ^ 51 * (P * d1) = (2 ^ 51 * d1) * P := by
    rw [← Nat.mul_assoc, Nat.mul_comm (2 ^ 51), Nat.mul_assoc, Nat.mul_comm P]
  rw [hSwap] at h1
  have h2 : (2 ^ 51 * d1) * P < (2 ^ 51 * (2 * Q)) * P := by
    have h3 : ((2 ^ 51 + 1) * Q + 2 ^ 51) * P < (2 ^ 51 * (2 * Q)) * P :=
      Nat.mul_lt_mul_of_pos_right (by omega) hPos
    have h4 : 2 ^ 51 * (Q * P) + Q * P + 2 ^ 51 * P = ((2 ^ 51 + 1) * Q + 2 ^ 51) * P := by
      rw [Nat.add_mul, Nat.add_mul, Nat.one_mul, Nat.add_mul, Nat.mul_assoc]
    have h5 : 2 ^ 51 * e < 2 ^ 51 * (Q * P) := Nat.mul_lt_mul_of_pos_left hE (by decide)
    omega
  exact Nat.lt_of_mul_lt_mul_left (Nat.lt_of_mul_lt_mul_right h2)

private theorem nat_ylog_d3_lt {d P : Nat} (h : d ≤ P + P / 2 ^ 52 + 1) (hGt : 2 ^ 100 < P) :
    d < 2 * P := by omega

/-- Bounds for `y * log_inline(x)` (`+0104 .. +0118`): `d0 = y * hi` is always finite (non-NaN),
    and whenever `exp(d0) < 0x409`, `|d0| < 2^1084` and `tlo = y * lo + fma(-d0, y, hi)` is finite
    with `|tlo| < 2^1044`. -/
theorem pow_y_mul_log_tlo_bound {y hi lo : BitVec 64}
    (hExpY : (y.toNat >>> 52) % 2048 < 0x43e)
    (hFinHi : f64IsFinite hi) (hFinLo : f64IsFinite lo)
    (hHiB : (f64Val hi).natAbs < 2 ^ 1085)
    (hRatio : 2 ^ 50 * (f64Val lo).natAbs ≤ (f64Val hi).natAbs) :
    let d0 := Arm64.fpMul64 y hi
    let d3 := Arm64.fpMul64 y lo
    let d1 := Arm64.fpFma64 (f64Neg d0) y hi
    let tlo := Arm64.fpAdd64 d3 d1
    f64IsFinite d0 ∧ f64IsNaN d0 = false ∧
    ((d0.toNat >>> 52) % 2048 < 0x409 →
      (f64Val d0).natAbs < 2 ^ 1084 ∧ f64IsFinite tlo ∧ (f64Val tlo).natAbs < 2 ^ 1044) := by
  dsimp only
  have hYAbs : f64Abs y < BitVec.ofNat 64 (0x43e <<< 52) :=
    f64Abs_lt_of_exp_lt (by decide) hExpY
  have hYB := f64Val_bound_lt_pow2 (e := 0x43e) (by decide) (by decide) hYAbs
  have hFinY : f64IsFinite y := hYB.1
  have hY1137 : (f64Val y).natAbs < 2 ^ 1137 := by
    have hEq : 0x43e + 51 = 1137 := rfl; rw [← hEq]; exact hYB.2
  have hD0M := f64Mul_small_props hFinY hFinHi
    (Nat.lt_trans hY1137 (two_pow_lt_of_lt 1137 1200 (by decide)))
    (Nat.lt_trans hHiB (two_pow_lt_of_lt 1085 1200 (by decide)))
  refine ⟨hD0M.1, f64IsFinite_not_nan hD0M.1, ?_⟩
  intro hExpD0
  let d0 := Arm64.fpMul64 y hi
  let d3 := Arm64.fpMul64 y lo
  let d1 := Arm64.fpFma64 (f64Neg d0) y hi
  let tlo := Arm64.fpAdd64 d3 d1
  have hD0B : (f64Val d0).natAbs < 2 ^ 1084 := by
    have hEq : 0x409 + 51 = 1084 := rfl; rw [← hEq]
    exact (f64Val_bound_lt_pow2 (e := 0x409) (by decide) (by decide)
      (f64Abs_lt_of_exp_lt (by decide) hExpD0)).2
  have hProdYHi : (f64Val y * f64Val hi).natAbs < 2 ^ 1085 * 2 ^ 1074 := by
    have hTri : (f64Val y * f64Val hi).natAbs ≤
        2 ^ 1074 * (f64Val d0).natAbs + (Int.ofNat (2 ^ 1074) * f64Val d0 - f64Val y * f64Val hi).natAbs := by
      have hM : (Int.ofNat (2 ^ 1074) * f64Val d0).natAbs = 2 ^ 1074 * (f64Val d0).natAbs := by
        rw [Int.natAbs_mul, int_ofNat_natAbs]
      rw [← hM]; exact nat_tri_rev _ _
    rw [two_pow_mul_eq 1085 1 1084 2 rfl rfl]
    have hPos := Nat.two_pow_pos 1074
    have hGt := two_pow_lt_of_lt 10 1084 (by decide)
    have hErr := hD0M.2
    generalize (2 ^ 1074 : Nat) = P at hTri hErr hPos ⊢
    generalize (2 ^ 1084 : Nat) = Q at hD0B hGt ⊢
    exact nat_ylog_prod_lt hD0B hTri hErr hPos hGt
  have hErrYHi : (Int.ofNat (2 ^ 1074) * f64Val d0 - f64Val y * f64Val hi).natAbs < 2 ^ 1033 * 2 ^ 1074 := by
    rw [two_pow_mul_eq 1085 1 1084 2 rfl rfl, two_pow_split 1084 51 1033] at hProdYHi
    have hPos := Nat.two_pow_pos 1074
    have hGt := two_pow_lt_of_lt 10 1033 (by decide)
    have hErr := hD0M.2
    generalize (2 ^ 1074 : Nat) = P at hProdYHi hErr hPos ⊢
    generalize (2 ^ 1033 : Nat) = Q at hProdYHi hGt ⊢
    exact nat_ylog_err_lt hErr hProdYHi hPos hGt
  have hD1 : f64IsFinite d1 ∧ (f64Val d1).natAbs < 2 ^ 1034 := by
    have hNegD0B : (f64Val (f64Neg d0)).natAbs < 2 ^ 1974 := by
      rw [f64Val_neg hD0M.1, Int.natAbs_neg]
      exact Nat.lt_trans hD0B (two_pow_lt_of_lt 1084 1974 (by decide))
    have hProdLt : (f64Val y * f64Val hi).natAbs < 2 ^ 1974 * 2 ^ 1074 := by
      have h1 := two_pow_lt_of_lt 1085 1974 (by decide)
      have h2 := Nat.two_pow_pos 1074
      generalize (2 ^ 1074 : Nat) = P at hProdYHi h2 ⊢
      generalize (2 ^ 1085 : Nat) = A at hProdYHi h1
      generalize (2 ^ 1974 : Nat) = B at h1 ⊢
      exact Nat.lt_trans hProdYHi (Nat.mul_lt_mul_of_pos_right h1 h2)
    have hF := fpFma64_finite_props (f64IsFinite_neg hD0M.1) hFinY hFinHi hNegD0B hProdLt
    refine ⟨hF.1, ?_⟩
    have hExEq : f64Val (f64Neg d0) * Int.ofNat (2 ^ 1074) + f64Val y * f64Val hi =
        -(Int.ofNat (2 ^ 1074) * f64Val d0 - f64Val y * f64Val hi) := by
      rw [f64Val_neg hD0M.1, Int.neg_mul]
      generalize (2 ^ 1074 : Nat) = P
      rw [Int.mul_comm (f64Val d0) (Int.ofNat P)]
      generalize Int.ofNat P * f64Val d0 = A
      generalize f64Val y * f64Val hi = B; omega
    have hExAbs : (f64Val (f64Neg d0) * Int.ofNat (2 ^ 1074) + f64Val y * f64Val hi).natAbs <
        2 ^ 1033 * 2 ^ 1074 := by
      rw [hExEq, Int.natAbs_neg]; exact hErrYHi
    have hTri : 2 ^ 1074 * (f64Val d1).natAbs ≤
        (f64Val (f64Neg d0) * Int.ofNat (2 ^ 1074) + f64Val y * f64Val hi).natAbs +
        (Int.ofNat (2 ^ 1074) * f64Val d1 -
          (f64Val (f64Neg d0) * Int.ofNat (2 ^ 1074) + f64Val y * f64Val hi)).natAbs := by
      have hM : (Int.ofNat (2 ^ 1074) * f64Val d1).natAbs = 2 ^ 1074 * (f64Val d1).natAbs := by
        rw [Int.natAbs_mul, int_ofNat_natAbs]
      rw [← hM]; rw [Nat.add_comm]; exact nat_tri_int _ _
    rw [two_pow_mul_eq 1034 1 1033 2 rfl rfl]
    have hPos := Nat.two_pow_pos 1074
    have hGt := two_pow_lt_of_lt 10 1033 (by decide)
    have hFErr := hF.2.2
    generalize (2 ^ 1074 : Nat) = P at hTri hFErr hExAbs hPos
    generalize (2 ^ 1033 : Nat) = Q at hExAbs hGt ⊢
    exact nat_ylog_d1_lt' hTri hFErr hExAbs hPos hGt
  have hD3 : f64IsFinite d3 ∧ (f64Val d3).natAbs < 2 ^ 1036 := by
    have hLoB : (f64Val lo).natAbs < 2 ^ 1200 := by
      have h1 : (f64Val lo).natAbs ≤ (f64Val hi).natAbs :=
        Nat.le_trans (Nat.le_mul_of_pos_left _ (by decide)) hRatio
      exact Nat.lt_trans (Nat.lt_of_le_of_lt h1 hHiB) (two_pow_lt_of_lt 1085 1200 (by decide))
    have hProdLo : (f64Val y).natAbs * (f64Val lo).natAbs ≤ 2 ^ 1035 * 2 ^ 1074 := by
      have hMul : 2 ^ 50 * ((f64Val y).natAbs * (f64Val lo).natAbs) ≤ (f64Val y * f64Val hi).natAbs := by
        rw [Int.natAbs_mul, Nat.mul_left_comm]; exact Nat.mul_le_mul_left _ hRatio
      have hSp : 2 ^ 1085 = 2 ^ 50 * 2 ^ 1035 := two_pow_split 1085 50 1035
      rw [hSp] at hProdYHi
      generalize (2 ^ 1035 : Nat) = A at hProdYHi ⊢
      generalize (2 ^ 1074 : Nat) = P at hProdYHi ⊢
      rw [Nat.mul_assoc] at hProdYHi
      exact Nat.le_of_lt (Nat.lt_of_mul_lt_mul_left (Nat.lt_of_le_of_lt hMul hProdYHi))
    have hM := f64Mul_abs_le_of_mul_le hFinY hFinLo
      (Nat.lt_trans hY1137 (two_pow_lt_of_lt 1137 1200 (by decide))) hLoB hProdLo
    refine ⟨hM.1, ?_⟩
    rw [two_pow_mul_eq 1036 1 1035 2 rfl rfl]
    have h1 := hM.2; have hGt := two_pow_lt_of_lt 100 1035 (by decide)
    generalize (2 ^ 1035 : Nat) = P at h1 hGt ⊢
    exact nat_ylog_d3_lt h1 hGt
  have hTlo := f64Add_pow2_lt hD3.1 hD1.1 hD3.2 hD1.2 (pr := 1037) (by decide) (by decide) (by decide) rfl
  exact ⟨hD0B, hTlo.1, Nat.lt_trans hTlo.2 (two_pow_lt_of_lt 1037 1044 (by decide))⟩

/-- Pure expression tree of `pow`'s `exp_inline` (`+0130 .. +01a8`), returning `(sbits, ki, tmp)`. -/
@[expose] def powExpInline (d0 tlo : BitVec 64) (w0 : BitVec 32) : BitVec 64 × BitVec 64 × BitVec 64 :=
  let d2_0 := Arm64.fpMul64 expInvLn2N d0
  let d2_1 := Arm64.fpAdd64 d2_0 expShift
  let d3_0 := Arm64.fpSub64 d2_1 expShift
  let ki := d2_1
  let idx := (ki &&& 0x7f#64).toNat
  let d4_0 := Arm64.fpMul64 d3_0 expNegLn2HiN
  let d3_1 := Arm64.fpMul64 d3_0 expNegLn2LoN
  let r0 := Arm64.fpAdd64 d0 d4_0
  let r1 := Arm64.fpAdd64 r0 d3_1
  let r := Arm64.fpAdd64 r1 tlo
  let x9 := expTabSbits idx
  let d1_0 := Arm64.fpMul64 r expPoly1
  let d4_1 := Arm64.fpMul64 r r
  let d1_1 := Arm64.fpAdd64 expPoly0 d1_0
  let d2_2 := Arm64.fpMul64 r expPoly3
  let tail := expTabTail idx
  let w10 := ki.truncate 32 + w0
  let t0 := Arm64.fpAdd64 tail r
  let d3_2 := Arm64.fpMul64 d4_1 d4_1
  let sbits := x9 + (BitVec.zeroExtend 64 w10 <<< 45)
  let d1_2 := Arm64.fpMul64 d4_1 d1_1
  let d2_3 := Arm64.fpAdd64 expPoly2 d2_2
  let t1 := Arm64.fpAdd64 t0 d1_2
  let d1_3 := Arm64.fpMul64 d3_2 d2_3
  let tmp := Arm64.fpAdd64 t1 d1_3
  (sbits, ki, tmp)

private theorem expShift_finite : f64IsFinite expShift := by
  have hHdr := checkExpHeader_ok
  unfold checkExpHeaderVals at hHdr
  simp only [Bool.and_eq_true, beq_iff_eq] at hHdr
  rw [hHdr.1.1.1.1.1.1.1.1.1.1.2]
  unfold f64IsFinite f64Abs f64PosInf; decide

private theorem expShift_eq : expShift = 0x4338_0000_0000_0000#64 := by
  have hHdr := checkExpHeader_ok
  unfold checkExpHeaderVals at hHdr
  simp only [Bool.and_eq_true, beq_iff_eq] at hHdr
  exact hHdr.1.1.1.1.1.1.1.1.1.1.2

private theorem expShift_val : f64Val expShift = Int.ofNat ((2 ^ 52 + 2 ^ 51) * 2 ^ 1074) := by
  have hFin := expShift_finite
  have hP := f64Val_eq_parts hFin
  rw [expShift_eq] at hP ⊢
  have hS : f64Sign 0x4338_0000_0000_0000#64 = false := by decide
  have hE : (0x4338_0000_0000_0000#64).toNat / 2 ^ 52 % 2 ^ 11 = 1075 := by decide
  have hF : (0x4338_0000_0000_0000#64).toNat % 2 ^ 52 = 2 ^ 51 := by decide
  rw [hS, hE, hF] at hP
  have hSub : 1075 - 1 = 1074 := rfl
  simp only [Bool.false_eq_true, ↓reduceIte, show (1075 = 0) = False by decide, hSub] at hP
  exact hP

private theorem nat_exp_d2_err {err s P : Nat}
    (h1 : 2 ^ 53 * err ≤ s) (h2 : s < 2 ^ 53 * P) : err < P :=
  Nat.lt_of_mul_lt_mul_left (Nat.lt_of_le_of_lt h1 h2)

private theorem nat_exp_p_upper {p P : Nat}
    (h1 : p ≤ 185 * 1024 * P + 185 * 1024 * P / 2 ^ 52 + 1) (hGt : 2 ^ 100 < P) :
    p < 189500 * P := by omega

private theorem nat_exp_p_upper_fast {p P : Nat}
    (h1 : p ≤ 185 * 512 * P + 185 * 512 * P / 2 ^ 52 + 1) (hGt : 2 ^ 100 < P) :
    p < 94800 * P := by omega

private theorem nat_exp_p_lower_slow {p prod e P : Nat}
    (hProdLo : 184 * 512 * P * P ≤ prod)
    (hTri : prod ≤ P * p + e)
    (hErr : 2 ^ 53 * e ≤ prod + 2 ^ 52 * P)
    (hPos : 0 < P) (hGt : 2 ^ 100 < P) : 94200 * P ≤ p := by
  have h1 := Nat.mul_le_mul_left (2 ^ 53) hTri; rw [Nat.mul_add] at h1
  have hSwap : 2 ^ 53 * (P * p) = (2 ^ 53 * p) * P := by
    rw [← Nat.mul_assoc, Nat.mul_comm (2 ^ 53), Nat.mul_assoc, Nat.mul_comm P]
  rw [hSwap] at h1
  have hStep : (2 ^ 53 - 1) * prod ≤ (2 ^ 53 * p) * P + 2 ^ 52 * P := by
    have : (2 ^ 53 - 1) * prod + prod = 2 ^ 53 * prod := by
      have hSub : (2 ^ 53 - 1) + 1 = 2 ^ 53 := by decide
      rw [← Nat.add_one_mul, hSub]
    omega
  have hLoMul : (2 ^ 53 - 1) * (184 * 512 * P * P) ≤ (2 ^ 53 - 1) * prod :=
    Nat.mul_le_mul_left _ hProdLo
  have hCmp : (2 ^ 53 * (94200 * P)) * P + 2 ^ 52 * P ≤
      (2 ^ 53 - 1) * (184 * 512 * P * P) := by
    have hEq : (2 ^ 53 - 1) * (184 * 512 * P * P) = ((2 ^ 53 - 1) * (184 * 512 * P)) * P :=
      (Nat.mul_assoc _ _ _).symm
    rw [← Nat.add_mul, hEq]; exact Nat.mul_le_mul_right P (by omega)
  have hMul53 : (2 ^ 53 * (94200 * P)) * P ≤ (2 ^ 53 * p) * P := by omega
  exact Nat.le_of_mul_le_mul_left (Nat.le_of_mul_le_mul_right hMul53 hPos) (by decide)

private theorem int_exp_kd_props {d2 p : Int} {frac P : Nat}
    (hD2 : d2 = Int.ofNat ((2 ^ 52 + frac) * P))
    (hErr : (d2 - (p + Int.ofNat ((2 ^ 52 + 2 ^ 51) * P))).natAbs < P)
    (hP : p.natAbs < 189500 * P) :
    let kd : Int := Int.ofNat frac - Int.ofNat (2 ^ 51)
    d2 - Int.ofNat ((2 ^ 52 + 2 ^ 51) * P) = kd * Int.ofNat P ∧
    (kd * Int.ofNat P - p).natAbs < P ∧
    kd.natAbs ≤ 189500 := by
  have hEq : d2 - Int.ofNat ((2 ^ 52 + 2 ^ 51) * P) =
      (Int.ofNat frac - Int.ofNat (2 ^ 51)) * Int.ofNat P := by
    rw [hD2, int_ofNat_mul, int_ofNat_mul, ← Int.sub_mul]
    congr 1; simp only [Int.ofNat_eq_natCast, Int.natCast_add]; omega
  have hErr' : ((Int.ofNat frac - Int.ofNat (2 ^ 51)) * Int.ofNat P - p).natAbs < P := by
    have hSub : (Int.ofNat frac - Int.ofNat (2 ^ 51)) * Int.ofNat P - p =
        d2 - (p + Int.ofNat ((2 ^ 52 + 2 ^ 51) * P)) := by rw [← hEq]; omega
    rw [hSub]; exact hErr
  refine ⟨hEq, hErr', ?_⟩
  have hK : ((Int.ofNat frac - Int.ofNat (2 ^ 51)) * Int.ofNat P).natAbs < 189501 * P := by
    have hTri : ((Int.ofNat frac - Int.ofNat (2 ^ 51)) * Int.ofNat P).natAbs ≤
        ((Int.ofNat frac - Int.ofNat (2 ^ 51)) * Int.ofNat P - p).natAbs + p.natAbs := by omega
    omega
  rw [Int.natAbs_mul, int_ofNat_natAbs] at hK
  exact Nat.le_of_lt_succ (Nat.lt_of_mul_lt_mul_right hK)

private theorem int_exp_d2_bounds {d2 p : Int} {P : Nat}
    (hPBound : p.natAbs < 189500 * P)
    (hD2Err : (d2 - (p + Int.ofNat ((2 ^ 52 + 2 ^ 51) * P))).natAbs < P) :
    Int.ofNat ((2 ^ 52 + 2 ^ 51 - 189501) * P) < d2 ∧
    d2 < Int.ofNat ((2 ^ 52 + 2 ^ 51 + 189501) * P) := by
  have h1 : Int.ofNat ((2 ^ 52 + 2 ^ 51 - 189501) * P) = Int.ofNat (2 ^ 52 + 2 ^ 51 - 189501) * Int.ofNat P :=
    int_ofNat_mul _ _
  have h2 : Int.ofNat ((2 ^ 52 + 2 ^ 51 + 189501) * P) = Int.ofNat (2 ^ 52 + 2 ^ 51 + 189501) * Int.ofNat P :=
    int_ofNat_mul _ _
  have h3 : Int.ofNat ((2 ^ 52 + 2 ^ 51) * P) = Int.ofNat (2 ^ 52 + 2 ^ 51) * Int.ofNat P :=
    int_ofNat_mul _ _
  rw [h1, h2]; rw [h3] at hD2Err
  simp only [Int.ofNat_eq_natCast] at hD2Err ⊢; omega

private theorem bv64_shift_bit31 (kd : Int) (hLo : 94199 ≤ kd.natAbs) (hHi : kd.natAbs ≤ 189500) :
    (0x4338_0000_0000_0000#64 + BitVec.ofInt 64 kd).getLsbD 31 = decide (kd < 0) := by
  rw [BitVec.getLsbD, Nat.testBit, Nat.shiftRight_eq_div_pow, BitVec.toNat_add, BitVec.toNat_ofInt]
  have hc : (0x4338_0000_0000_0000#64).toNat = 1075 * 2 ^ 52 + 2 ^ 51 := by decide
  rw [hc]
  by_cases hNeg : kd < 0
  · have hMod : (kd % ((2 ^ 64 : Nat) : Int)).toNat = 2 ^ 64 - kd.natAbs := by omega
    rw [hMod]; simp only [hNeg, decide_true]
    have hEq : (1075 * 2 ^ 52 + 2 ^ 51 + (2 ^ 64 - kd.natAbs)) % 2 ^ 64 =
        1075 * 2 ^ 52 + 2 ^ 51 - kd.natAbs := by omega
    rw [hEq]
    have hDiv : (1075 * 2 ^ 52 + 2 ^ 51 - kd.natAbs) / 2 ^ 31 % 2 = 1 := by omega
    simp [hDiv]
  · have hMod : (kd % ((2 ^ 64 : Nat) : Int)).toNat = kd.natAbs := by omega
    rw [hMod]; simp only [hNeg, decide_false]
    have hEq : (1075 * 2 ^ 52 + 2 ^ 51 + kd.natAbs) % 2 ^ 64 =
        1075 * 2 ^ 52 + 2 ^ 51 + kd.natAbs := by omega
    rw [hEq]
    have hDiv : (1075 * 2 ^ 52 + 2 ^ 51 + kd.natAbs) / 2 ^ 31 % 2 = 0 := by omega
    simp [hDiv]

private theorem nat_d2_bits_mod (fr : Nat) (h1 : 2 ^ 51 - 189500 ≤ fr) (h2 : fr ≤ 2 ^ 51 + 189500) :
    1075 * 2 ^ 52 + fr =
      (1075 * 2 ^ 52 + 2 ^ 51 + ((Int.ofNat fr - Int.ofNat (2 ^ 51)) % ((2 ^ 64 : Nat) : Int)).toNat) % 2 ^ 64 := by
  simp only [Int.ofNat_eq_natCast]
  have hMod : ((↑fr - ↑(2 ^ 51 : Nat)) % ((2 ^ 64 : Nat) : Int)).toNat =
      if fr ≥ 2 ^ 51 then fr - 2 ^ 51 else 2 ^ 64 - (2 ^ 51 - fr) := by
    split <;> omega
  rw [hMod]; split <;> omega

private theorem bv64_ofInt_shl52_add (a b : Int) :
    (BitVec.ofInt 64 a <<< 52) + (BitVec.ofInt 64 b <<< 52) = BitVec.ofInt 64 (a + b) <<< 52 := by
  apply BitVec.eq_of_toNat_eq
  simp only [BitVec.toNat_add, BitVec.toNat_shiftLeft, BitVec.toNat_ofInt, Nat.shiftLeft_eq]; omega

private theorem two_pow_le_of_le (a b : Nat) (h : a ≤ b) : 2 ^ a ≤ 2 ^ b :=
  Nat.pow_le_pow_right (by decide) h

private theorem two_pow_mul_eq_mul (a b c d : Nat) (h : a + b = c + d) :
    2 ^ a * 2 ^ b = 2 ^ c * 2 ^ d := by
  rw [← Nat.pow_add, ← Nat.pow_add, h]

private theorem nat_mul4_swap (a b c d : Nat) : a * b * c * d = (a * c) * (b * d) := by
  rw [Nat.mul_assoc a b c, Nat.mul_comm b c, ← Nat.mul_assoc a c b, Nat.mul_assoc (a * c) b d]

private theorem pow_exp_shift_round {d0 : BitVec 64}
    (hExpD0 : (d0.toNat >>> 52) % 2048 < 0x409)
    (hFinInv : f64IsFinite expInvLn2N)
    (hInvLo : 184 * Int.ofNat (2 ^ 1074) < f64Val expInvLn2N)
    (hInvHi : f64Val expInvLn2N < 185 * Int.ofNat (2 ^ 1074)) :
    let p := Arm64.fpMul64 expInvLn2N d0
    let d2 := Arm64.fpAdd64 p expShift
    let d3 := Arm64.fpSub64 d2 expShift
    ∃ kd : Int,
      f64IsFinite p ∧ f64IsFinite d2 ∧ f64IsFinite d3 ∧
      d2 = 0x4338_0000_0000_0000#64 + BitVec.ofInt 64 kd ∧
      f64Val d3 = kd * Int.ofNat (2 ^ 1074) ∧
      2 ^ 53 * (Int.ofNat (2 ^ 1074) * f64Val p - f64Val expInvLn2N * f64Val d0).natAbs ≤
        (f64Val expInvLn2N * f64Val d0).natAbs + 2 ^ 52 * 2 ^ 1074 ∧
      (kd * Int.ofNat (2 ^ 1074) - f64Val p).natAbs < 2 ^ 1074 ∧
      kd.natAbs ≤ 189500 ∧
      ((d0.toNat >>> 52) % 2048 ≤ 0x407 → kd.natAbs ≤ 94800) ∧
      ((d0.toNat >>> 52) % 2048 = 0x408 →
        94199 ≤ kd.natAbs ∧ d2.getLsbD 31 = decide (kd < 0)) := by
  dsimp only
  have hD0B := f64Val_bound_lt_pow2 (e := 0x409) (by decide) (by decide)
    (f64Abs_lt_of_exp_lt (by decide) hExpD0)
  have hFinD0 : f64IsFinite d0 := hD0B.1
  have hD01084 : (f64Val d0).natAbs < 2 ^ 1084 := by
    have hEq : 0x409 + 51 = 1084 := rfl; rw [← hEq]; exact hD0B.2
  have hInvAbsLe : (f64Val expInvLn2N).natAbs ≤ 185 * 2 ^ 1074 := by
    have h1 : 184 * Int.ofNat (2 ^ 1074) ≤ f64Val expInvLn2N := Int.le_of_lt hInvLo
    have h2 : f64Val expInvLn2N ≤ 185 * Int.ofNat (2 ^ 1074) := Int.le_of_lt hInvHi
    generalize (2 ^ 1074 : Nat) = P at h1 h2 ⊢
    simp only [Int.ofNat_eq_natCast] at h1 h2; omega
  have hInvLt1200 : (f64Val expInvLn2N).natAbs < 2 ^ 1200 := by
    rw [two_pow_split 1200 126 1074]
    have hPos := Nat.two_pow_pos 1074
    generalize (2 ^ 1074 : Nat) = P at hInvAbsLe hPos ⊢
    exact Nat.lt_of_le_of_lt hInvAbsLe (Nat.mul_lt_mul_of_pos_right (by decide) hPos)
  have hD0Lt1200 : (f64Val d0).natAbs < 2 ^ 1200 :=
    Nat.lt_trans hD01084 (two_pow_lt_of_lt 1084 1200 (by decide))
  have hPM := f64Mul_small_props hFinInv hFinD0 hInvLt1200 hD0Lt1200
  let p := Arm64.fpMul64 expInvLn2N d0
  have hPBound : (f64Val p).natAbs < 189500 * 2 ^ 1074 := by
    have hProd : (f64Val expInvLn2N).natAbs * (f64Val d0).natAbs ≤ (185 * 1024 * 2 ^ 1074) * 2 ^ 1074 := by
      have hD0' : (f64Val d0).natAbs ≤ 1024 * 2 ^ 1074 := by
        rw [two_pow_mul_eq 1084 10 1074 1024 rfl rfl] at hD01084; exact Nat.le_of_lt hD01084
      have h2 := Nat.mul_le_mul hInvAbsLe hD0'
      have hEq : 185 * 2 ^ 1074 * (1024 * 2 ^ 1074) = 185 * 1024 * 2 ^ 1074 * 2 ^ 1074 := by
        generalize (2 ^ 1074 : Nat) = P
        rw [Nat.mul_assoc 185, Nat.mul_left_comm P 1024, ← Nat.mul_assoc 185, ← Nat.mul_assoc (185 * 1024)]
      rw [hEq] at h2; exact h2
    have hMB := f64Mul_abs_le_of_mul_le hFinInv hFinD0 hInvLt1200 hD0Lt1200 hProd
    have h1 := hMB.2; have hGt := two_pow_lt_of_lt 100 1074 (by decide)
    generalize (2 ^ 1074 : Nat) = P at h1 hGt ⊢
    exact nat_exp_p_upper h1 hGt
  have hShiftAbs : (f64Val expShift).natAbs = (2 ^ 52 + 2 ^ 51) * 2 ^ 1074 := by
    rw [expShift_val, int_ofNat_natAbs]
  have hSumLt2000 : (f64Val p).natAbs + (f64Val expShift).natAbs < 2 ^ 2000 := by
    rw [hShiftAbs]
    have h1 : (f64Val p).natAbs + (2 ^ 52 + 2 ^ 51) * 2 ^ 1074 < 2 ^ 53 * 2 ^ 1074 := by
      have hPos := Nat.two_pow_pos 1074
      generalize (2 ^ 1074 : Nat) = P at hPBound hPos ⊢; omega
    rw [← two_pow_split 1127 53 1074] at h1
    exact Nat.lt_trans h1 (two_pow_lt_of_lt 1127 2000 (by decide))
  have hD2A := f64Add_bound hPM.1 expShift_finite hSumLt2000
  let d2 := Arm64.fpAdd64 p expShift
  have hD2Err : (f64Val d2 - (f64Val p + f64Val expShift)).natAbs < 2 ^ 1074 := by
    have hSum53 : (f64Val p + f64Val expShift).natAbs < 2 ^ 53 * 2 ^ 1074 := by
      have hTri : (f64Val p + f64Val expShift).natAbs ≤ (f64Val p).natAbs + (f64Val expShift).natAbs := by omega
      rw [hShiftAbs] at hTri
      have hPos := Nat.two_pow_pos 1074
      generalize (2 ^ 1074 : Nat) = P at hPBound hTri hPos ⊢; omega
    have hE := hD2A.2.2
    generalize (2 ^ 1074 : Nat) = P at hSum53 ⊢
    exact nat_exp_d2_err hE hSum53
  have hD2Bounds : Int.ofNat ((2 ^ 52 + 2 ^ 51 - 189501) * 2 ^ 1074) < f64Val d2 ∧
      f64Val d2 < Int.ofNat ((2 ^ 52 + 2 ^ 51 + 189501) * 2 ^ 1074) := by
    rw [expShift_val] at hD2Err
    generalize (2 ^ 1074 : Nat) = P at hPBound hD2Err ⊢
    exact int_exp_d2_bounds hPBound hD2Err
  have hD2Sign : f64Sign d2 = false := by
    apply f64Val_sign_pos hD2A.1
    have hPos : (0 : Int) < Int.ofNat ((2 ^ 52 + 2 ^ 51 - 189501) * 2 ^ 1074) := by
      have hP := Nat.two_pow_pos 1074
      generalize (2 ^ 1074 : Nat) = P at hP ⊢
      simp only [Int.ofNat_eq_natCast]; omega
    exact Int.lt_trans hPos hD2Bounds.1
  have hD2Parts := f64Val_eq_parts hD2A.1
  dsimp only at hD2Parts
  rw [hD2Sign] at hD2Parts; simp only [Bool.false_eq_true, ↓reduceIte] at hD2Parts
  have hD2Exp : d2.toNat / 2 ^ 52 % 2 ^ 11 = 1075 := by
    have hFrLt : d2.toNat % 2 ^ 52 < 2 ^ 52 := Nat.mod_lt _ (by decide)
    by_cases he0 : d2.toNat / 2 ^ 52 % 2 ^ 11 = 0
    · exfalso; dsimp only [d2] at he0; rw [he0] at hD2Parts; simp only [↓reduceIte] at hD2Parts
      have h1 := hD2Bounds.1; rw [hD2Parts] at h1
      have hGt := two_pow_lt_of_lt 100 1074 (by decide)
      generalize (2 ^ 1074 : Nat) = P at h1 hGt
      simp only [Int.ofNat_eq_natCast] at h1; omega
    · have he0' : (Arm64.fpAdd64 (Arm64.fpMul64 expInvLn2N d0) expShift).toNat / 2 ^ 52 % 2 ^ 11 ≠ 0 := he0
      simp only [he0', ↓reduceIte] at hD2Parts
      by_cases hLt : d2.toNat / 2 ^ 52 % 2 ^ 11 < 1075
      · exfalso
        have hPowLe : 2 ^ (d2.toNat / 2 ^ 52 % 2 ^ 11 - 1) ≤ 2 ^ 1073 :=
          two_pow_le_of_le _ 1073 (by omega)
        have hValLt : (2 ^ 52 + d2.toNat % 2 ^ 52) * 2 ^ (d2.toNat / 2 ^ 52 % 2 ^ 11 - 1) < 2 ^ 52 * 2 ^ 1074 := by
          have h1 : (2 ^ 52 + d2.toNat % 2 ^ 52) * 2 ^ (d2.toNat / 2 ^ 52 % 2 ^ 11 - 1) < 2 ^ 53 * 2 ^ 1073 := by
            have h2 := Nat.mul_le_mul_left (2 ^ 52 + d2.toNat % 2 ^ 52) hPowLe
            have hP := Nat.two_pow_pos 1073
            have hFr : 2 ^ 52 + d2.toNat % 2 ^ 52 < 2 ^ 53 := by omega
            generalize (2 ^ 1073 : Nat) = Q at h2 hP ⊢
            exact Nat.lt_of_le_of_lt h2 (Nat.mul_lt_mul_of_pos_right hFr hP)
          have hSp : 2 ^ 53 * 2 ^ 1073 = 2 ^ 52 * 2 ^ 1074 := by
            rw [two_pow_mul_eq 1074 1 1073 2 rfl rfl]
            generalize (2 ^ 1073 : Nat) = Q; omega
          rw [← hSp]; exact h1
        have h1 := hD2Bounds.1; rw [hD2Parts] at h1
        have h1N : (2 ^ 52 + 2 ^ 51 - 189501) * 2 ^ 1074 <
            (2 ^ 52 + d2.toNat % 2 ^ 52) * 2 ^ (d2.toNat / 2 ^ 52 % 2 ^ 11 - 1) := Int.ofNat_lt.mp h1
        have hGt := two_pow_lt_of_lt 100 1074 (by decide)
        generalize (2 ^ 1074 : Nat) = P at h1N hValLt hGt; omega
      · by_cases hGt : 1075 < d2.toNat / 2 ^ 52 % 2 ^ 11
        · exfalso
          have hPowGe : 2 ^ 1075 ≤ 2 ^ (d2.toNat / 2 ^ 52 % 2 ^ 11 - 1) :=
            two_pow_le_of_le 1075 _ (by omega)
          have hValGe : 2 ^ 53 * 2 ^ 1074 ≤ (2 ^ 52 + d2.toNat % 2 ^ 52) * 2 ^ (d2.toNat / 2 ^ 52 % 2 ^ 11 - 1) := by
            have hSp : 2 ^ 53 * 2 ^ 1074 = 2 ^ 52 * 2 ^ 1075 := by
              rw [two_pow_mul_eq 1075 1 1074 2 rfl rfl]
              generalize (2 ^ 1074 : Nat) = Q; omega
            rw [hSp]
            generalize (2 ^ 1075 : Nat) = P at hPowGe ⊢
            exact Nat.mul_le_mul (by omega) hPowGe
          have h2 := hD2Bounds.2; rw [hD2Parts] at h2
          have h2N : (2 ^ 52 + d2.toNat % 2 ^ 52) * 2 ^ (d2.toNat / 2 ^ 52 % 2 ^ 11 - 1) <
              (2 ^ 52 + 2 ^ 51 + 189501) * 2 ^ 1074 := Int.ofNat_lt.mp h2
          have hGtP := two_pow_lt_of_lt 100 1074 (by decide)
          generalize (2 ^ 1074 : Nat) = P at h2N hValGe hGtP; omega
        · omega
  rw [hD2Exp] at hD2Parts
  have hD2Val : f64Val d2 = Int.ofNat ((2 ^ 52 + d2.toNat % 2 ^ 52) * 2 ^ 1074) := by
    have hSub : 1075 - 1 = 1074 := rfl
    simp only [show (1075 = 0) = False by decide, ↓reduceIte, hSub] at hD2Parts
    exact hD2Parts
  let kd : Int := Int.ofNat (d2.toNat % 2 ^ 52) - Int.ofNat (2 ^ 51)
  have hKdCore : f64Val d2 - Int.ofNat ((2 ^ 52 + 2 ^ 51) * 2 ^ 1074) = kd * Int.ofNat (2 ^ 1074) ∧
      (kd * Int.ofNat (2 ^ 1074) - f64Val p).natAbs < 2 ^ 1074 ∧ kd.natAbs ≤ 189500 := by
    have hE := hD2Err; rw [expShift_val] at hE
    generalize (2 ^ 1074 : Nat) = P at hD2Val hE hPBound ⊢
    exact int_exp_kd_props hD2Val hE hPBound
  have hD2ValSub : f64Val d2 - f64Val expShift = kd * Int.ofNat (2 ^ 1074) := by
    rw [expShift_val]; exact hKdCore.1
  have hKdErr : (kd * Int.ofNat (2 ^ 1074) - f64Val p).natAbs < 2 ^ 1074 := hKdCore.2.1
  have hKdAbs : kd.natAbs ≤ 189500 := hKdCore.2.2
  have hD2Bits : d2 = 0x4338_0000_0000_0000#64 + BitVec.ofInt 64 kd := by
    apply BitVec.eq_of_toNat_eq
    have hS := hD2Sign; unfold f64Sign at hS
    have hLt63 : d2.toNat < 2 ^ 63 := by
      have := d2.isLt; rw [BitVec.getLsbD, Nat.testBit, Nat.shiftRight_eq_div_pow] at hS
      by_cases h1 : d2.toNat / 2 ^ 63 = 1
      · rw [h1] at hS; simp at hS
      · omega
    have hDiv52 : d2.toNat / 2 ^ 52 = 1075 := by omega
    have hD2Nat : d2.toNat = 1075 * 2 ^ 52 + d2.toNat % 2 ^ 52 := by omega
    rw [BitVec.toNat_add, BitVec.toNat_ofInt]
    have hc : (0x4338_0000_0000_0000#64).toNat = 1075 * 2 ^ 52 + 2 ^ 51 := by decide
    rw [hc, hD2Nat]
    have hFrB : 2 ^ 51 - 189500 ≤ d2.toNat % 2 ^ 52 ∧ d2.toNat % 2 ^ 52 ≤ 2 ^ 51 + 189500 := by
      dsimp only [kd] at hKdAbs; simp only [Int.ofNat_eq_natCast] at hKdAbs; omega
    exact nat_d2_bits_mod (d2.toNat % 2 ^ 52) hFrB.1 hFrB.2
  have hSterbenz : f64IsFinite (Arm64.fpSub64 d2 expShift) ∧
      f64Val (Arm64.fpSub64 d2 expShift) = kd * Int.ofNat (2 ^ 1074) := by
    have hS := fpSub64_sterbenz hD2A.1 expShift_finite
      (Or.inl ⟨by
        have hPos : (0 : Int) ≤ Int.ofNat ((2 ^ 52 + 2 ^ 51 - 189501) * 2 ^ 1074) := Int.natCast_nonneg _
        exact Int.le_of_lt (Int.lt_of_le_of_lt hPos hD2Bounds.1),
        by rw [expShift_val]; exact Int.natCast_nonneg _⟩)
      (by rw [hD2Val, expShift_val, int_ofNat_natAbs, int_ofNat_natAbs]
          have hFr : d2.toNat % 2 ^ 52 < 2 ^ 52 := Nat.mod_lt _ (by decide)
          generalize (2 ^ 1074 : Nat) = P; rw [← Nat.mul_assoc]
          exact Nat.mul_le_mul_right P (by omega))
      (by rw [hD2Val, expShift_val, int_ofNat_natAbs, int_ofNat_natAbs]
          generalize (2 ^ 1074 : Nat) = P; rw [← Nat.mul_assoc]
          exact Nat.mul_le_mul_right P (by omega))
    exact ⟨hS.1, by rw [hS.2, hD2ValSub]⟩
  refine ⟨kd, hPM.1, hD2A.1, hSterbenz.1, hD2Bits, hSterbenz.2, hPM.2, hKdErr, hKdAbs, ?_, ?_⟩
  · intro hFast
    have hD0Fast : (f64Val d0).natAbs < 2 ^ 1083 := by
      have hEq : 0x408 + 51 = 1083 := rfl; rw [← hEq]
      exact (f64Val_bound_lt_pow2 (e := 0x408) (by decide) (by decide)
        (f64Abs_lt_of_exp_lt (by decide) (Nat.lt_succ_of_le hFast))).2
    have hProd : (f64Val expInvLn2N).natAbs * (f64Val d0).natAbs ≤ (185 * 512 * 2 ^ 1074) * 2 ^ 1074 := by
      have hD0' : (f64Val d0).natAbs ≤ 512 * 2 ^ 1074 := by
        rw [two_pow_mul_eq 1083 9 1074 512 rfl rfl] at hD0Fast; exact Nat.le_of_lt hD0Fast
      have h2 := Nat.mul_le_mul hInvAbsLe hD0'
      have hEq : 185 * 2 ^ 1074 * (512 * 2 ^ 1074) = 185 * 512 * 2 ^ 1074 * 2 ^ 1074 := by
        generalize (2 ^ 1074 : Nat) = P
        rw [Nat.mul_assoc 185, Nat.mul_left_comm P 512, ← Nat.mul_assoc 185, ← Nat.mul_assoc (185 * 512)]
      rw [hEq] at h2; exact h2
    have hMB := f64Mul_abs_le_of_mul_le hFinInv hFinD0 hInvLt1200 hD0Lt1200 hProd
    have hPFast : (f64Val p).natAbs < 94800 * 2 ^ 1074 := by
      have h1 := hMB.2; have hGt := two_pow_lt_of_lt 100 1074 (by decide)
      generalize (2 ^ 1074 : Nat) = P at h1 hGt ⊢
      exact nat_exp_p_upper_fast h1 hGt
    have hK : kd.natAbs * 2 ^ 1074 < 94801 * 2 ^ 1074 := by
      have hTri : (kd * Int.ofNat (2 ^ 1074)).natAbs ≤
          (kd * Int.ofNat (2 ^ 1074) - f64Val p).natAbs + (f64Val p).natAbs := nat_tri_int _ _
      rw [Int.natAbs_mul, int_ofNat_natAbs] at hTri
      have hPos := Nat.two_pow_pos 1074
      generalize (2 ^ 1074 : Nat) = P at hTri hKdErr hPFast hPos ⊢; omega
    generalize (2 ^ 1074 : Nat) = P at hK
    exact Nat.le_of_lt_succ (Nat.lt_of_mul_lt_mul_right hK)
  · intro hSlow
    have hD0Ge : 2 ^ 1083 ≤ (f64Val d0).natAbs := by
      have hEq : 0x408 + 51 = 1083 := rfl; rw [← hEq]
      exact f64Val_bound_ge_pow2 (e := 0x408) (by decide) (by decide) hFinD0
        (f64Abs_ge_of_exp_ge (by decide) (Nat.le_of_eq hSlow.symm))
    have hInvGe : 184 * 2 ^ 1074 ≤ (f64Val expInvLn2N).natAbs := by
      have h1 := Int.le_of_lt hInvLo
      generalize (2 ^ 1074 : Nat) = P at h1 ⊢
      simp only [Int.ofNat_eq_natCast] at h1; omega
    have hProdLo : 184 * 512 * 2 ^ 1074 * 2 ^ 1074 ≤ (f64Val expInvLn2N * f64Val d0).natAbs := by
      rw [Int.natAbs_mul]
      rw [two_pow_mul_eq 1083 9 1074 512 rfl rfl] at hD0Ge
      generalize (2 ^ 1074 : Nat) = P at hInvGe hD0Ge ⊢
      rw [nat_mul4_swap 184 512 P P]; exact Nat.mul_le_mul hInvGe hD0Ge
    have hPLo : 94200 * 2 ^ 1074 ≤ (f64Val p).natAbs := by
      have hTri : (f64Val expInvLn2N * f64Val d0).natAbs ≤
          2 ^ 1074 * (f64Val p).natAbs + (Int.ofNat (2 ^ 1074) * f64Val p - f64Val expInvLn2N * f64Val d0).natAbs := by
        have hM : (Int.ofNat (2 ^ 1074) * f64Val p).natAbs = 2 ^ 1074 * (f64Val p).natAbs := by
          rw [Int.natAbs_mul, int_ofNat_natAbs]
        rw [← hM]; exact nat_tri_rev _ _
      have hPos := Nat.two_pow_pos 1074
      have hGt := two_pow_lt_of_lt 100 1074 (by decide)
      have hErr := hPM.2
      generalize (2 ^ 1074 : Nat) = P at hProdLo hTri hErr hPos hGt ⊢
      exact nat_exp_p_lower_slow hProdLo hTri hErr hPos hGt
    have hKdLo : 94199 ≤ kd.natAbs := by
      have hTri : (f64Val p).natAbs ≤ (kd * Int.ofNat (2 ^ 1074)).natAbs +
          (kd * Int.ofNat (2 ^ 1074) - f64Val p).natAbs := nat_tri_rev _ _
      rw [Int.natAbs_mul, int_ofNat_natAbs] at hTri
      have hPos := Nat.two_pow_pos 1074
      have hMul : 94199 * 2 ^ 1074 ≤ kd.natAbs * 2 ^ 1074 := by
        generalize (2 ^ 1074 : Nat) = P at hTri hPLo hKdErr hPos ⊢; omega
      generalize (2 ^ 1074 : Nat) = P at hMul hPos
      exact Nat.le_of_mul_le_mul_right hMul hPos
    exact ⟨hKdLo, by dsimp only [d2] at hD2Bits; rw [hD2Bits]; exact bv64_shift_bit31 kd hKdLo hKdAbs⟩

private theorem int_tri3 (a b c : Int) : (a + b + c).natAbs ≤ a.natAbs + b.natAbs + c.natAbs := by omega
private theorem int_tri2 (a b : Int) : (a + b).natAbs ≤ a.natAbs + b.natAbs := by omega
private theorem int_add_cancel_eq (a b c : Int) : a + b = (a + c) + (b - c) := by omega

private theorem nat_exp_d4_err_lt {e prod P Q : Nat}
    (hE : 2 ^ 53 * e ≤ prod + 2 ^ 52 * P) (hProd : prod < 2 ^ 22 * Q * P)
    (hPos : 0 < P) (hGt : 2 ^ 100 < Q) : e < Q * P := by
  have h1 : 2 ^ 53 * e < (2 ^ 53 * Q) * P := by
    have h2 : (2 ^ 22 * Q + 2 ^ 52) * P < (2 ^ 53 * Q) * P :=
      Nat.mul_lt_mul_of_pos_right (by omega) hPos
    have h3 : 2 ^ 22 * Q * P + 2 ^ 52 * P = (2 ^ 22 * Q + 2 ^ 52) * P := (Nat.add_mul _ _ _).symm
    omega
  rw [Nat.mul_assoc] at h1; exact Nat.lt_of_mul_lt_mul_left h1

private theorem nat_exp_r0_lt {r0 e s Q : Nat}
    (hTri : r0 ≤ e + s) (hE : 2 ^ 53 * e ≤ s) (hS : s < 14 * Q) : r0 < 15 * Q := by omega

private theorem nat_exp_r1_lt {r1 Q : Nat}
    (h1 : r1 ≤ 15 * (2 ^ 10 * Q) + Q + (15 * (2 ^ 10 * Q) + Q) / 2 ^ 52 + 1)
    (hGt : 2 ^ 100 < Q) : r1 < 15 * (2 ^ 10 * Q) + 2 * Q := by omega

private theorem nat_exp_r_lt {r Q : Nat}
    (h1 : r ≤ 15 * (2 ^ 19 * Q) + 2 ^ 10 * Q + Q + (15 * (2 ^ 19 * Q) + 2 ^ 10 * Q + Q) / 2 ^ 52 + 1)
    (hGt : 2 ^ 100 < Q) : r < 2 ^ 23 * Q := by omega

private theorem nat_exp_r_exact {val ep ek : Nat} {P Q R : Nat}
    (h1 : val ≤ 1024 * P * (R * P) + P * ek * (12 * Q) + ep * (12 * Q))
    (hEp : 2 ^ 53 * ep ≤ 185 * 1024 * P * P + 2 ^ 52 * P)
    (hEk : ek < P) (hP : P = 2 ^ 11 * Q)
    (hSp : R * 2 ^ 15 = Q) (hGt : 2 ^ 100 < Q) :
    val < 13 * Q * (P * P) := by
  have h1048 : R < Q / 2 ^ 14 := by omega
  have hEpLt : ep < Q * P := by
    have hA : 2 ^ 53 * ep < (2 ^ 53 * Q) * P := by
      have hB : 185 * 1024 * P + 2 ^ 52 < 2 ^ 53 * Q := by omega
      have hC := Nat.mul_lt_mul_of_pos_right hB (show 0 < P by omega)
      have hD : 185 * 1024 * P * P + 2 ^ 52 * P = (185 * 1024 * P + 2 ^ 52) * P :=
        (Nat.add_mul _ _ _).symm
      omega
    rw [Nat.mul_assoc] at hA; exact Nat.lt_of_mul_lt_mul_left hA
  have hT1 : 1024 * P * (R * P) < (Q / 4) * (P * P) := by
    have hEq1 : 1024 * P * (R * P) = (1024 * R) * (P * P) := by
      rw [Nat.mul_assoc 1024, Nat.mul_left_comm P R, ← Nat.mul_assoc 1024]
    rw [hEq1]
    exact Nat.mul_lt_mul_of_pos_right (by omega) (Nat.mul_pos (by omega) (by omega))
  have hT2 : P * ek * (12 * Q) < 12 * Q * (P * P) := by
    have hEq2 : P * ek * (12 * Q) = (12 * Q) * (P * ek) := Nat.mul_comm _ _
    rw [hEq2]
    exact Nat.mul_lt_mul_of_pos_left (Nat.mul_lt_mul_of_pos_left hEk (by omega)) (by omega)
  have hT3 : ep * (12 * Q) < (Q / 4) * (P * P) := by
    have hA : ep * (12 * Q) < (Q * P) * (12 * Q) := Nat.mul_lt_mul_of_pos_right hEpLt (by omega)
    have hEq3 : (Q * P) * (12 * Q) = (12 * Q * Q) * P := by
      rw [Nat.mul_comm (Q * P), ← Nat.mul_assoc (12 * Q), Nat.mul_comm (12 * Q * Q)]
    have hEq4 : (Q / 4) * (P * P) = ((Q / 4) * P) * P := (Nat.mul_assoc _ _ _).symm
    have hB : 12 * Q * Q ≤ (Q / 4) * P := by
      rw [hP, ← Nat.mul_assoc]; exact Nat.mul_le_mul_right Q (by omega)
    have hC : (12 * Q * Q) * P ≤ ((Q / 4) * P) * P := Nat.mul_le_mul_right P hB
    omega
  have hSum : (Q / 4) * (P * P) + 12 * Q * (P * P) + (Q / 4) * (P * P) ≤ 13 * Q * (P * P) := by
    rw [← Nat.add_mul, ← Nat.add_mul]
    exact Nat.mul_le_mul_right (P * P) (by omega)
  omega

private theorem pow_exp_r_bound {d0 tlo d3 p : BitVec 64} {kd : Int}
    (hFinD0 : f64IsFinite d0) (hD0B : (f64Val d0).natAbs < 2 ^ 1084)
    (hFinTlo : f64IsFinite tlo) (hTloB : (f64Val tlo).natAbs < 2 ^ 1044)
    (hFinD3 : f64IsFinite d3) (hD3Val : f64Val d3 = kd * Int.ofNat (2 ^ 1074))
    (hKdAbs : kd.natAbs ≤ 189500)
    (hInvHi : (f64Val expInvLn2N).natAbs ≤ 185 * 2 ^ 1074)
    (hFinNegHi : f64IsFinite expNegLn2HiN)
    (hNegHiB : (f64Val expNegLn2HiN).natAbs ≤ 12 * 2 ^ 1063)
    (hFinNegLo : f64IsFinite expNegLn2LoN) (hNegLoB : (f64Val expNegLn2LoN).natAbs < 2 ^ 1034)
    (hCancel : (f64Val expInvLn2N * f64Val expNegLn2HiN +
        Int.ofNat (2 ^ 1074) * Int.ofNat (2 ^ 1074)).natAbs < 2 ^ 1048 * 2 ^ 1074)
    (hPErr : 2 ^ 53 * (Int.ofNat (2 ^ 1074) * f64Val p - f64Val expInvLn2N * f64Val d0).natAbs ≤
        (f64Val expInvLn2N * f64Val d0).natAbs + 2 ^ 52 * 2 ^ 1074)
    (hKdErr : (kd * Int.ofNat (2 ^ 1074) - f64Val p).natAbs < 2 ^ 1074) :
    let d4_0 := Arm64.fpMul64 d3 expNegLn2HiN
    let d3_1 := Arm64.fpMul64 d3 expNegLn2LoN
    let r0 := Arm64.fpAdd64 d0 d4_0
    let r1 := Arm64.fpAdd64 r0 d3_1
    let r := Arm64.fpAdd64 r1 tlo
    f64IsFinite r ∧ (f64Val r).natAbs < 2 ^ 1067 := by
  dsimp only
  let d4_0 := Arm64.fpMul64 d3 expNegLn2HiN
  let d3_1 := Arm64.fpMul64 d3 expNegLn2LoN
  let r0 := Arm64.fpAdd64 d0 d4_0
  let r1 := Arm64.fpAdd64 r0 d3_1
  let r := Arm64.fpAdd64 r1 tlo
  have hD3Lt : (f64Val d3).natAbs < 2 ^ 1092 := by
    rw [hD3Val, Int.natAbs_mul, int_ofNat_natAbs, two_pow_split 1092 18 1074]
    have hPos := Nat.two_pow_pos 1074
    generalize (2 ^ 1074 : Nat) = P at hPos ⊢
    exact Nat.lt_of_le_of_lt (Nat.mul_le_mul_right P hKdAbs) (Nat.mul_lt_mul_of_pos_right (by decide) hPos)
  have hNegHiLt : (f64Val expNegLn2HiN).natAbs < 2 ^ 1067 := by
    rw [two_pow_mul_eq 1067 4 1063 16 rfl rfl]
    have hPos := Nat.two_pow_pos 1063
    generalize (2 ^ 1063 : Nat) = Q at hNegHiB hPos ⊢; omega
  have hD4M := f64Mul_small_props hFinD3 hFinNegHi
    (Nat.lt_trans hD3Lt (two_pow_lt_of_lt 1092 1200 (by decide)))
    (Nat.lt_trans hNegHiLt (two_pow_lt_of_lt 1067 1200 (by decide)))
  have hD4Lt : (f64Val d4_0).natAbs < 2 ^ 1086 :=
    (f64Mul_pow2_lt hFinD3 hFinNegHi hD3Lt hNegHiLt (pr := 1086) (by decide) (by decide) (by decide) rfl).2
  have hD3_1 := f64Mul_pow2_lt hFinD3 hFinNegLo hD3Lt hNegLoB (pr := 1053) (by decide) (by decide) (by decide) rfl
  -- Exact cancellation: `|d0 * 2^1074 + d3 * negLn2HiN| < 13 * 2^1063 * 2^1074`
  have hExactR : (f64Val d0 * Int.ofNat (2 ^ 1074) + f64Val d3 * f64Val expNegLn2HiN).natAbs <
      13 * 2 ^ 1063 * 2 ^ 1074 := by
    have hIdent : Int.ofNat (2 ^ 1074) * (f64Val d0 * Int.ofNat (2 ^ 1074) + f64Val d3 * f64Val expNegLn2HiN) =
        f64Val d0 * (f64Val expInvLn2N * f64Val expNegLn2HiN + Int.ofNat (2 ^ 1074) * Int.ofNat (2 ^ 1074)) +
        Int.ofNat (2 ^ 1074) * (kd * Int.ofNat (2 ^ 1074) - f64Val p) * f64Val expNegLn2HiN +
        (Int.ofNat (2 ^ 1074) * f64Val p - f64Val expInvLn2N * f64Val d0) * f64Val expNegLn2HiN := by
      rw [hD3Val]
      generalize Int.ofNat (2 ^ 1074) = P; generalize f64Val d0 = D; generalize f64Val expInvLn2N = I
      generalize f64Val expNegLn2HiN = H; generalize f64Val p = V
      have h1 : P * (D * P + kd * P * H) = D * (P * P) + P * (kd * P * H) := by
        rw [Int.mul_add, Int.mul_comm P (D * P), Int.mul_assoc]
      have h2 : D * (I * H + P * P) + P * (kd * P - V) * H + (P * V - I * D) * H =
          D * (P * P) + P * (kd * P * H) := by
        rw [Int.mul_add, Int.mul_sub, Int.sub_mul, Int.sub_mul]
        have ha : D * (I * H) = I * D * H := by rw [← Int.mul_assoc, Int.mul_comm D I]
        have hb : P * V * H = P * (V * H) := Int.mul_assoc P V H
        have hc : P * (kd * P) * H = P * (kd * P * H) := Int.mul_assoc P (kd * P) H
        rw [ha, hb, hc]; omega
      rw [h1, h2]
    have hTri3 : (Int.ofNat (2 ^ 1074) * (f64Val d0 * Int.ofNat (2 ^ 1074) + f64Val d3 * f64Val expNegLn2HiN)).natAbs ≤
        (f64Val d0).natAbs * (f64Val expInvLn2N * f64Val expNegLn2HiN + Int.ofNat (2 ^ 1074) * Int.ofNat (2 ^ 1074)).natAbs +
        2 ^ 1074 * (kd * Int.ofNat (2 ^ 1074) - f64Val p).natAbs * (f64Val expNegLn2HiN).natAbs +
        (Int.ofNat (2 ^ 1074) * f64Val p - f64Val expInvLn2N * f64Val d0).natAbs * (f64Val expNegLn2HiN).natAbs := by
      rw [hIdent]
      refine Nat.le_trans (int_tri3 _ _ _) ?_
      simp only [Int.natAbs_mul, int_ofNat_natAbs]; exact Nat.le_refl _
    have hD0' : (f64Val d0).natAbs ≤ 1024 * 2 ^ 1074 := by
      rw [two_pow_mul_eq 1084 10 1074 1024 rfl rfl] at hD0B; exact Nat.le_of_lt hD0B
    have hProdInvD0 : (f64Val expInvLn2N * f64Val d0).natAbs ≤ 185 * 1024 * 2 ^ 1074 * 2 ^ 1074 := by
      rw [Int.natAbs_mul]
      have h2 := Nat.mul_le_mul hInvHi hD0'
      have hEq : 185 * 2 ^ 1074 * (1024 * 2 ^ 1074) = 185 * 1024 * 2 ^ 1074 * 2 ^ 1074 := by
        generalize (2 ^ 1074 : Nat) = P
        rw [Nat.mul_assoc 185, Nat.mul_left_comm P 1024, ← Nat.mul_assoc 185, ← Nat.mul_assoc (185 * 1024)]
      rw [hEq] at h2; exact h2
    have hPErr' : 2 ^ 53 * (Int.ofNat (2 ^ 1074) * f64Val p - f64Val expInvLn2N * f64Val d0).natAbs ≤
        185 * 1024 * 2 ^ 1074 * 2 ^ 1074 + 2 ^ 52 * 2 ^ 1074 := by
      have hAdd : (f64Val expInvLn2N * f64Val d0).natAbs + 2 ^ 52 * 2 ^ 1074 ≤
          185 * 1024 * 2 ^ 1074 * 2 ^ 1074 + 2 ^ 52 * 2 ^ 1074 := by
        generalize (2 ^ 1074 : Nat) = P at hProdInvD0 ⊢
        exact Nat.add_le_add_right hProdInvD0 (2 ^ 52 * P)
      exact Nat.le_trans hPErr hAdd
    have hLe : (Int.ofNat (2 ^ 1074) * (f64Val d0 * Int.ofNat (2 ^ 1074) + f64Val d3 * f64Val expNegLn2HiN)).natAbs ≤
        1024 * 2 ^ 1074 * (2 ^ 1048 * 2 ^ 1074) +
        2 ^ 1074 * (kd * Int.ofNat (2 ^ 1074) - f64Val p).natAbs * (12 * 2 ^ 1063) +
        (Int.ofNat (2 ^ 1074) * f64Val p - f64Val expInvLn2N * f64Val d0).natAbs * (12 * 2 ^ 1063) := by
      have hC := Nat.le_of_lt hCancel
      generalize (2 ^ 1074 : Nat) = P at hTri3 hD0' hC ⊢
      generalize (2 ^ 1063 : Nat) = Q at hNegHiB ⊢
      generalize (2 ^ 1048 : Nat) = R at hC ⊢
      exact Nat.le_trans hTri3 (Nat.add_le_add
        (Nat.add_le_add (Nat.mul_le_mul hD0' hC) (Nat.mul_le_mul_left _ hNegHiB))
        (Nat.mul_le_mul_left _ hNegHiB))
    rw [Int.natAbs_mul, int_ofNat_natAbs] at hLe
    have hMul : 2 ^ 1074 * (f64Val d0 * Int.ofNat (2 ^ 1074) + f64Val d3 * f64Val expNegLn2HiN).natAbs <
        13 * 2 ^ 1063 * (2 ^ 1074 * 2 ^ 1074) := by
      have hQ := two_pow_split 1074 11 1063
      have hSp := (two_pow_split 1063 1048 15).symm
      have hGt := two_pow_lt_of_lt 100 1063 (by decide)
      generalize (2 ^ 1074 : Nat) = P at hLe hPErr' hKdErr hQ ⊢
      generalize (2 ^ 1063 : Nat) = Q at hLe hQ hSp hGt ⊢
      generalize (2 ^ 1048 : Nat) = R at hLe hSp
      exact nat_exp_r_exact hLe hPErr' hKdErr hQ hSp hGt
    have hR : 13 * 2 ^ 1063 * (2 ^ 1074 * 2 ^ 1074) = 2 ^ 1074 * (13 * 2 ^ 1063 * 2 ^ 1074) := by
      generalize (2 ^ 1074 : Nat) = P; generalize (2 ^ 1063 : Nat) = Q
      rw [Nat.mul_left_comm (13 * Q) P P, Nat.mul_comm (13 * Q) P]
    rw [hR] at hMul
    generalize (2 ^ 1074 : Nat) = P at hMul ⊢
    generalize (2 ^ 1063 : Nat) = Q at hMul ⊢
    exact Nat.lt_of_mul_lt_mul_left hMul
  have hSumD0D4 : (f64Val d0 + f64Val d4_0).natAbs < 14 * 2 ^ 1063 := by
    have hD4Err : (Int.ofNat (2 ^ 1074) * f64Val d4_0 - f64Val d3 * f64Val expNegLn2HiN).natAbs <
        2 ^ 1063 * 2 ^ 1074 := by
      have hProd : (f64Val d3 * f64Val expNegLn2HiN).natAbs < 2 ^ 1085 * 2 ^ 1074 := by
        rw [Int.natAbs_mul]
        have h1 := Nat.mul_lt_mul'' hD3Lt hNegHiLt
        have hSp : 2 ^ 1092 * 2 ^ 1067 = 2 ^ 1085 * 2 ^ 1074 :=
          two_pow_mul_eq_mul 1092 1067 1085 1074 rfl
        rw [hSp] at h1; exact h1
      have hE := hD4M.2
      rw [two_pow_split 1085 22 1063] at hProd
      have hPos := Nat.two_pow_pos 1074; have hGt := two_pow_lt_of_lt 100 1063 (by decide)
      generalize (2 ^ 1074 : Nat) = P at hE hProd hPos ⊢
      generalize (2 ^ 1063 : Nat) = Q at hProd hGt ⊢
      exact nat_exp_d4_err_lt hE hProd hPos hGt
    have hTri : (f64Val d0 + f64Val d4_0).natAbs * 2 ^ 1074 ≤
        (f64Val d0 * Int.ofNat (2 ^ 1074) + f64Val d3 * f64Val expNegLn2HiN).natAbs +
        (Int.ofNat (2 ^ 1074) * f64Val d4_0 - f64Val d3 * f64Val expNegLn2HiN).natAbs := by
      have hEq : (f64Val d0 + f64Val d4_0) * Int.ofNat (2 ^ 1074) =
          (f64Val d0 * Int.ofNat (2 ^ 1074) + f64Val d3 * f64Val expNegLn2HiN) +
          (Int.ofNat (2 ^ 1074) * f64Val d4_0 - f64Val d3 * f64Val expNegLn2HiN) := by
        generalize (2 ^ 1074 : Nat) = P
        rw [Int.add_mul, Int.mul_comm (f64Val d4_0) (Int.ofNat P)]
        exact int_add_cancel_eq _ _ _
      have hM : ((f64Val d0 + f64Val d4_0) * Int.ofNat (2 ^ 1074)).natAbs =
          (f64Val d0 + f64Val d4_0).natAbs * 2 ^ 1074 := by rw [Int.natAbs_mul, int_ofNat_natAbs]
      rw [← hM, hEq]; exact int_tri2 _ _
    have hMul : (f64Val d0 + f64Val d4_0).natAbs * 2 ^ 1074 < (14 * 2 ^ 1063) * 2 ^ 1074 := by
      generalize (2 ^ 1074 : Nat) = P at hTri hExactR hD4Err ⊢
      generalize (2 ^ 1063 : Nat) = Q at hExactR hD4Err ⊢
      have hA : 13 * Q * P + Q * P = 14 * Q * P := by
        rw [← Nat.add_mul]
        have h14 : 13 * Q + Q = 14 * Q := by omega
        rw [h14]
      exact Nat.lt_of_le_of_lt hTri (by rw [← hA]; exact Nat.add_lt_add hExactR hD4Err)
    generalize (2 ^ 1074 : Nat) = P at hMul
    generalize (2 ^ 1063 : Nat) = Q at hMul ⊢
    exact Nat.lt_of_mul_lt_mul_right hMul
  have hR0 : f64IsFinite r0 ∧ (f64Val r0).natAbs < 15 * 2 ^ 1063 := by
    have hLt2000 : (f64Val d0).natAbs + (f64Val d4_0).natAbs < 2 ^ 2000 := by
      have hSp : 2 ^ 1087 = 2 * 2 ^ 1086 := two_pow_mul_eq 1087 1 1086 2 rfl rfl
      have hD0' := Nat.lt_trans hD0B (two_pow_lt_of_lt 1084 1086 (by decide))
      have h1 : (f64Val d0).natAbs + (f64Val d4_0).natAbs < 2 ^ 1087 := by
        rw [hSp]; generalize (2 ^ 1086 : Nat) = P at hD0' hD4Lt ⊢
        exact Nat.lt_of_lt_of_eq (Nat.add_lt_add hD0' hD4Lt) (Nat.two_mul P).symm
      exact Nat.lt_trans h1 (two_pow_lt_of_lt 1087 2000 (by decide))
    have hA := f64Add_bound hFinD0 hD4M.1 hLt2000
    refine ⟨hA.1, ?_⟩
    have hTri : (f64Val r0).natAbs ≤
        (f64Val r0 - (f64Val d0 + f64Val d4_0)).natAbs + (f64Val d0 + f64Val d4_0).natAbs := nat_tri_int _ _
    have hE := hA.2.2
    generalize (2 ^ 1063 : Nat) = Q at hSumD0D4 ⊢
    exact nat_exp_r0_lt hTri hE hSumD0D4
  have hR1 : f64IsFinite r1 ∧ (f64Val r1).natAbs < 15 * 2 ^ 1063 + 2 ^ 1054 := by
    have hLt1 : 15 * 2 ^ 1063 < 2 ^ 1090 := by
      rw [two_pow_split 1090 27 1063]
      have hPos := Nat.two_pow_pos 1063
      generalize (2 ^ 1063 : Nat) = Q at hPos ⊢
      exact Nat.mul_lt_mul_of_pos_right (by decide) hPos
    have hA := f64Add_bound_le hR0.1 hD3_1.1 (Nat.le_of_lt hR0.2) (Nat.le_of_lt hD3_1.2)
      hLt1 (two_pow_lt_of_lt 1053 1090 (by decide))
    refine ⟨hA.1, ?_⟩
    have h1 := hA.2
    rw [two_pow_split 1063 10 1053] at h1 ⊢
    rw [two_pow_mul_eq 1054 1 1053 2 rfl rfl]
    have hGt := two_pow_lt_of_lt 100 1053 (by decide)
    generalize (2 ^ 1053 : Nat) = Q at h1 hGt ⊢
    exact nat_exp_r1_lt h1 hGt
  have hR : f64IsFinite r ∧ (f64Val r).natAbs < 2 ^ 1067 := by
    have hLt1 : 15 * 2 ^ 1063 + 2 ^ 1054 < 2 ^ 1090 := by
      rw [two_pow_split 1063 9 1054, two_pow_split 1090 36 1054]
      have hPos := Nat.two_pow_pos 1054
      generalize (2 ^ 1054 : Nat) = Q at hPos ⊢
      have hEq : 15 * (2 ^ 9 * Q) + Q = (15 * 2 ^ 9 + 1) * Q := by
        rw [← Nat.mul_assoc, ← Nat.add_one_mul]
      rw [hEq]; exact Nat.mul_lt_mul_of_pos_right (by decide) hPos
    have hA := f64Add_bound_le hR1.1 hFinTlo (Nat.le_of_lt hR1.2) (Nat.le_of_lt hTloB)
      hLt1 (two_pow_lt_of_lt 1044 1090 (by decide))
    refine ⟨hA.1, ?_⟩
    have h1 := hA.2
    rw [two_pow_split 1063 19 1044, two_pow_split 1054 10 1044] at h1
    rw [two_pow_split 1067 23 1044]
    have hGt := two_pow_lt_of_lt 100 1044 (by decide)
    generalize (2 ^ 1044 : Nat) = Q at h1 hGt ⊢
    exact nat_exp_r_lt h1 hGt
  exact hR

private theorem pow_exp_tmp_bound {r tail : BitVec 64}
    (hFinR : f64IsFinite r) (hRB : (f64Val r).natAbs < 2 ^ 1067)
    (hFinTail : f64IsFinite tail) (hTailB : (f64Val tail).natAbs < 2 ^ 1024)
    (hFinP0 : f64IsFinite expPoly0) (hP0B : (f64Val expPoly0).natAbs < 2 ^ 1074)
    (hFinP1 : f64IsFinite expPoly1) (hP1B : (f64Val expPoly1).natAbs < 2 ^ 1074)
    (hFinP2 : f64IsFinite expPoly2) (hP2B : (f64Val expPoly2).natAbs < 2 ^ 1074)
    (hFinP3 : f64IsFinite expPoly3) (hP3B : (f64Val expPoly3).natAbs < 2 ^ 1074) :
    let d1_0 := Arm64.fpMul64 r expPoly1
    let d4_1 := Arm64.fpMul64 r r
    let d1_1 := Arm64.fpAdd64 expPoly0 d1_0
    let d2_2 := Arm64.fpMul64 r expPoly3
    let t0 := Arm64.fpAdd64 tail r
    let d3_2 := Arm64.fpMul64 d4_1 d4_1
    let d1_2 := Arm64.fpMul64 d4_1 d1_1
    let d2_3 := Arm64.fpAdd64 expPoly2 d2_2
    let t1 := Arm64.fpAdd64 t0 d1_2
    let d1_3 := Arm64.fpMul64 d3_2 d2_3
    let tmp := Arm64.fpAdd64 t1 d1_3
    f64IsFinite tmp ∧ (f64Val tmp).natAbs < 2 ^ 1072 ∧
    f64Abs tmp < 0x3fd0_0000_0000_0000#64 := by
  dsimp only
  have hD1_0 := f64Mul_pow2_lt hFinR hFinP1 hRB hP1B (pr := 1068) (by decide) (by decide) (by decide) rfl
  have hD4_1 := f64Mul_pow2_lt hFinR hFinR hRB hRB (pr := 1061) (by decide) (by decide) (by decide) rfl
  have hD1_1 := f64Add_pow2_lt hFinP0 hD1_0.1 hP0B hD1_0.2 (pr := 1075) (by decide) (by decide) (by decide) rfl
  have hD2_2 := f64Mul_pow2_lt hFinR hFinP3 hRB hP3B (pr := 1068) (by decide) (by decide) (by decide) rfl
  have hT0 : f64IsFinite (Arm64.fpAdd64 tail r) ∧ (f64Val (Arm64.fpAdd64 tail r)).natAbs < 2 ^ 1068 := by
    have hA := f64Add_bound_le hFinTail hFinR (Nat.le_of_lt hTailB) (Nat.le_of_lt hRB)
      (two_pow_lt_of_lt 1024 1090 (by decide)) (two_pow_lt_of_lt 1067 1090 (by decide))
    refine ⟨hA.1, ?_⟩
    have h1 := hA.2
    rw [two_pow_split 1067 43 1024] at h1
    rw [two_pow_mul_eq 1068 1 1067 2 rfl rfl, two_pow_split 1067 43 1024]
    have hGt := two_pow_lt_of_lt 100 1024 (by decide)
    generalize (2 ^ 1024 : Nat) = Q at h1 hGt ⊢; omega
  have hD3_2 := f64Mul_pow2_lt hD4_1.1 hD4_1.1 hD4_1.2 hD4_1.2 (pr := 1049) (by decide) (by decide) (by decide) rfl
  have hD1_2 := f64Mul_pow2_lt hD4_1.1 hD1_1.1 hD4_1.2 hD1_1.2 (pr := 1063) (by decide) (by decide) (by decide) rfl
  have hD2_3 := f64Add_pow2_lt hFinP2 hD2_2.1 hP2B hD2_2.2 (pr := 1075) (by decide) (by decide) (by decide) rfl
  have hT1 := f64Add_pow2_lt hT0.1 hD1_2.1 hT0.2 hD1_2.2 (pr := 1069) (by decide) (by decide) (by decide) rfl
  have hD1_3 := f64Mul_pow2_lt hD3_2.1 hD2_3.1 hD3_2.2 hD2_3.2 (pr := 1051) (by decide) (by decide) (by decide) rfl
  have hTmp := f64Add_pow2_lt hT1.1 hD1_3.1 hT1.2 hD1_3.2 (pr := 1070) (by decide) (by decide) (by decide) rfl
  have hTmp1072 : (f64Val _).natAbs < 2 ^ 1072 :=
    Nat.lt_trans hTmp.2 (two_pow_lt_of_lt 1070 1072 (by decide))
  refine ⟨hTmp.1, hTmp1072, ?_⟩
  have hFinQ : f64IsFinite 0x3fd0_0000_0000_0000#64 := by unfold f64IsFinite f64Abs f64PosInf; decide
  have hValQ : f64Val 0x3fd0_0000_0000_0000#64 = Int.ofNat (2 ^ 1072) := by
    have hP := f64Val_eq_parts hFinQ
    have hS : f64Sign 0x3fd0_0000_0000_0000#64 = false := by decide
    have hE : (0x3fd0_0000_0000_0000#64).toNat / 2 ^ 52 % 2 ^ 11 = 1021 := by decide
    have hF : (0x3fd0_0000_0000_0000#64).toNat % 2 ^ 52 = 0 := by decide
    rw [hS, hE, hF] at hP
    have hSub : 1021 - 1 = 1020 := rfl
    simp only [Bool.false_eq_true, ↓reduceIte, show (1021 = 0) = False by decide, Nat.add_zero, hSub] at hP
    rw [hP, two_pow_split 1072 52 1020]
  have hAbsQ : f64Abs 0x3fd0_0000_0000_0000#64 = 0x3fd0_0000_0000_0000#64 := by decide
  rw [← hAbsQ, f64Abs_lt_iff_val_lt hTmp.1 hFinQ, hValQ, int_ofNat_natAbs]
  exact hTmp1072

private theorem bv64_shift45_decomp (kd : Int) (w0 : BitVec 32)
    (hw0 : w0 = 0#32 ∨ w0 = 0x40000#32) :
    let ki := 0x4338_0000_0000_0000#64 + BitVec.ofInt 64 kd
    let idx := (ki &&& 0x7f#64).toNat
    let q : Int := kd / 128
    idx = (kd % 128).toNat ∧
    BitVec.zeroExtend 64 (ki.truncate 32 + w0) <<< 45 =
      (BitVec.ofNat 64 idx <<< 45) + (BitVec.ofInt 64 q <<< 52) +
      (if w0 = 0#32 then 0#64 else 0x8000_0000_0000_0000#64) := by
  have hIdx : ((0x4338_0000_0000_0000#64 + BitVec.ofInt 64 kd) &&& 0x7f#64).toNat = (kd % 128).toNat := by
    rw [BitVec.toNat_and, BitVec.toNat_add, BitVec.toNat_ofInt]
    have hm : (0x7f#64).toNat = 2 ^ 7 - 1 := by decide
    have hc : (0x4338_0000_0000_0000#64).toNat = 1075 * 2 ^ 52 + 2 ^ 51 := by decide
    rw [hm, hc, Nat.and_two_pow_sub_one_eq_mod]; omega
  refine ⟨hIdx, ?_⟩
  rw [hIdx]
  have hTrunc : (0x4338_0000_0000_0000#64 + BitVec.ofInt 64 kd).truncate 32 = BitVec.ofInt 32 kd := by
    apply BitVec.eq_of_toNat_eq
    rw [BitVec.toNat_setWidth, BitVec.toNat_add, BitVec.toNat_ofInt, BitVec.toNat_ofInt]
    have hc : (0x4338_0000_0000_0000#64).toNat = 1075 * 2 ^ 52 + 2 ^ 51 := by decide
    rw [hc]; omega
  have hAddSh : ∀ a b : BitVec 32, BitVec.zeroExtend 64 (a + b) <<< 45 =
      (BitVec.zeroExtend 64 a <<< 45) + (BitVec.zeroExtend 64 b <<< 45) := by
    intro a b; apply BitVec.eq_of_toNat_eq
    simp only [BitVec.toNat_shiftLeft, BitVec.toNat_add, BitVec.toNat_setWidth, Nat.shiftLeft_eq]
    have ha := a.isLt; have hb := b.isLt; omega
  have hKdSh : BitVec.zeroExtend 64 (BitVec.ofInt 32 kd) <<< 45 =
      (BitVec.ofNat 64 (kd % 128).toNat <<< 45) + (BitVec.ofInt 64 (kd / 128) <<< 52) := by
    apply BitVec.eq_of_toNat_eq
    simp only [BitVec.toNat_shiftLeft, BitVec.toNat_add, BitVec.toNat_setWidth,
      BitVec.toNat_ofInt, BitVec.toNat_ofNat, Nat.shiftLeft_eq]
    have hDiv : kd = 128 * (kd / 128) + kd % 128 := (Int.mul_ediv_add_emod kd 128).symm
    have hModLo : 0 ≤ kd % 128 := Int.emod_nonneg kd (by decide)
    have hModHi : kd % 128 < 128 := Int.emod_lt_of_pos kd (by decide)
    omega
  have hW0Sh : BitVec.zeroExtend 64 w0 <<< 45 =
      if w0 = 0#32 then 0#64 else 0x8000_0000_0000_0000#64 := by
    rcases hw0 with rfl | rfl <;> decide
  rw [hTrunc, hAddSh, hKdSh, hW0Sh]

private theorem bv64_scale_exp_props {base : BitVec 64} {qAdj : Int} {w0 : BitVec 32}
    (hBaseLo : 0x3ff0_0000_0000_0000#64 ≤ base) (hBaseHi : base < 0x4000_0000_0000_0000#64)
    (hLo : -1022 ≤ qAdj) (hHi : qAdj ≤ 1021) :
    let signMask := if w0 = 0#32 then 0#64 else 0x8000_0000_0000_0000#64
    let v := base + (BitVec.ofInt 64 qAdj <<< 52) + signMask
    0x0010_0000_0000_0000#64 ≤ f64Abs v ∧
    f64Abs v < 0x7fd0_0000_0000_0000#64 ∧
    f64Sign v = (w0 != 0#32) ∧
    f64IsFinite v ∧ 2 ^ 52 ≤ (f64Val v).natAbs ∧ (f64Val v).natAbs < 2 ^ 2096 := by
  dsimp only
  rw [BitVec.le_def] at hBaseLo; rw [BitVec.lt_def] at hBaseHi
  have hbLo : (0x3ff0_0000_0000_0000#64).toNat = 1023 * 2 ^ 52 := by decide
  have hbHi : (0x4000_0000_0000_0000#64).toNat = 1024 * 2 ^ 52 := by decide
  rw [hbLo] at hBaseLo; rw [hbHi] at hBaseHi
  have hQNat : (base + (BitVec.ofInt 64 qAdj <<< 52)).toNat =
      Int.toNat (Int.ofNat base.toNat + qAdj * Int.ofNat (2 ^ 52)) := by
    rw [BitVec.toNat_add, BitVec.toNat_shiftLeft, BitVec.toNat_ofInt]
    simp only [Int.ofNat_eq_natCast, Nat.shiftLeft_eq]
    by_cases hNeg : qAdj < 0
    · have hM : (qAdj % ((2 ^ 64 : Nat) : Int)).toNat = 2 ^ 64 - qAdj.natAbs := by omega
      rw [hM]; omega
    · have hM : (qAdj % ((2 ^ 64 : Nat) : Int)).toNat = qAdj.natAbs := by omega
      rw [hM]; omega
  let mag := base + (BitVec.ofInt 64 qAdj <<< 52)
  have hMagB : 1 * 2 ^ 52 ≤ mag.toNat ∧ mag.toNat < 2045 * 2 ^ 52 := by
    dsimp only [mag]; rw [hQNat]; simp only [Int.ofNat_eq_natCast]; omega
  let signMask := if w0 = 0#32 then 0#64 else 0x8000_0000_0000_0000#64
  let v := mag + signMask
  change 0x0010_0000_0000_0000#64 ≤ f64Abs v ∧
    f64Abs v < 0x7fd0_0000_0000_0000#64 ∧
    f64Sign v = (w0 != 0#32) ∧
    f64IsFinite v ∧ 2 ^ 52 ≤ (f64Val v).natAbs ∧ (f64Val v).natAbs < 2 ^ 2096
  have hAbsEq : (f64Abs v).toNat = mag.toNat := by
    unfold f64Abs; dsimp only [v]; rw [BitVec.toNat_and, BitVec.toNat_add]
    have hm : (0x7fff_ffff_ffff_ffff#64).toNat = 2 ^ 63 - 1 := by decide
    rw [hm, Nat.and_two_pow_sub_one_eq_mod]
    dsimp only [signMask]; split
    · simp only [BitVec.toNat_ofNat]; omega
    · have hS : (0x8000_0000_0000_0000#64).toNat = 2 ^ 63 := by decide
      rw [hS]; omega
  have hSignEq : f64Sign v = (w0 != 0#32) := by
    unfold f64Sign; dsimp only [v]
    rw [BitVec.getLsbD, Nat.testBit, Nat.shiftRight_eq_div_pow, BitVec.toNat_add]
    dsimp only [signMask]; split
    · rename_i h0; subst h0; simp only [BitVec.toNat_ofNat, bne_self_eq_false]
      have hDiv : mag.toNat / 2 ^ 63 = 0 := by omega
      have hMod : mag.toNat % 2 ^ 64 = mag.toNat := Nat.mod_eq_of_lt mag.isLt
      simp [hMod, hDiv]
    · rename_i hNe
      have hS : (0x8000_0000_0000_0000#64).toNat = 2 ^ 63 := by decide
      rw [hS]
      have hDiv : (mag.toNat + 2 ^ 63) % 2 ^ 64 / 2 ^ 63 = 1 := by omega
      have hBne : (w0 != 0#32) = true := bne_iff_ne.mpr hNe
      simp [hDiv, hBne]
  have hLoBv : 0x0010_0000_0000_0000#64 ≤ f64Abs v := by
    rw [BitVec.le_def, hAbsEq]
    have hC : (0x0010_0000_0000_0000#64).toNat = 2 ^ 52 := by decide
    rw [hC]; omega
  have hHiBv : f64Abs v < 0x7fd0_0000_0000_0000#64 := by
    rw [BitVec.lt_def, hAbsEq]
    have hC : (0x7fd0_0000_0000_0000#64).toNat = 2045 * 2 ^ 52 := by decide
    rw [hC]; omega
  have hFinB := f64Val_bound_lt_pow2 (e := 2045) (by decide) (by decide) (by
    have hC : BitVec.ofNat 64 (2045 <<< 52) = 0x7fd0_0000_0000_0000#64 := by decide
    rw [hC]; exact hHiBv)
  have hGe := f64Val_bound_ge_pow2 (e := 1) (by decide) (by decide) hFinB.1 (by
    have hC : BitVec.ofNat 64 (1 <<< 52) = 0x0010_0000_0000_0000#64 := by decide
    rw [hC]; exact hLoBv)
  have hFin2096 : (f64Val v).natAbs < 2 ^ 2096 := by
    have hEq : 2045 + 51 = 2096 := rfl; rw [← hEq]; exact hFinB.2
  exact ⟨hLoBv, hHiBv, hSignEq, hFinB.1, hGe, hFin2096⟩

private theorem int_neg_between_natAbs {v : Int} {P : Nat}
    (hLo : 11 * Int.ofNat P ≤ -v) (hHi : -v ≤ 12 * Int.ofNat P) : v.natAbs ≤ 12 * P := by
  simp only [Int.ofNat_eq_natCast] at hLo hHi; omega

private theorem int_kd_fast_div (kd : Int) (h : kd.natAbs ≤ 94800) :
    -1022 ≤ kd / 128 ∧ kd / 128 ≤ 1021 := by omega

private theorem int_kd_slow_neg_div (kd : Int) (hLo : 94199 ≤ kd.natAbs) (hHi : kd.natAbs ≤ 189500)
    (hNeg : kd < 0) : -1022 ≤ kd / 128 + 1022 ∧ kd / 128 + 1022 ≤ 1021 := by omega

private theorem int_kd_slow_pos_div (kd : Int) (hLo : 94199 ≤ kd.natAbs) (hHi : kd.natAbs ≤ 189500)
    (hPos : ¬ kd < 0) : -1022 ≤ kd / 128 - 1009 ∧ kd / 128 - 1009 ≤ 1021 := by omega

/-- Core `exp_inline` theorem: on `0x3c9 ≤ exp(d0) ≤ 0x408`, finite `tlo` with `|tlo| < 2^1044`,
    and `w0 ∈ {0, 0x40000}`:
    - `tmp` is finite with `|tmp| < 0.25` (`f64Abs tmp < 0x3fd0_0000_0000_0000#64`),
    - on the fast path (`exp(d0) ≤ 0x407`), `sbits` is a normal finite double `< 2^1022` with sign
      `(w0 != 0#32)`, so `sbits + sbits * tmp` is non-NaN with exact sign `(w0 != 0#32)`,
    - on the `specialcase` path (`exp(d0) = 0x408`), `scale = specialcaseScaleBits sbits ki`
      satisfies `SpecialcasePre sbits ki tmp` AND `f64Sign scale = (w0 != 0#32)`. -/
theorem pow_exp_inline_spec {d0 tlo : BitVec 64} {w0 : BitVec 32}
    (hExpD0 : (d0.toNat >>> 52) % 2048 < 0x409)
    (hFinTlo : f64IsFinite tlo) (hTloB : (f64Val tlo).natAbs < 2 ^ 1044)
    (hw0 : w0 = 0#32 ∨ w0 = 0x40000#32) :
    let (sbits, ki, tmp) := powExpInline d0 tlo w0
    f64IsFinite tmp ∧ (f64Val tmp).natAbs < 2 ^ 1072 ∧
    f64Abs tmp < 0x3fd0_0000_0000_0000#64 ∧
    ((d0.toNat >>> 52) % 2048 ≤ 0x407 →
      f64IsFinite sbits ∧ f64Sign sbits = (w0 != 0#32) ∧
      2 ^ 52 ≤ (f64Val sbits).natAbs ∧ (f64Val sbits).natAbs < 2 ^ 2096 ∧
      f64IsNaN (Arm64.fpAdd64 sbits (Arm64.fpMul64 sbits tmp)) = false ∧
      f64Sign (Arm64.fpAdd64 sbits (Arm64.fpMul64 sbits tmp)) = (w0 != 0#32)) ∧
    ((d0.toNat >>> 52) % 2048 = 0x408 →
      let scale := specialcaseScaleBits sbits ki
      0x0010_0000_0000_0000#64 ≤ f64Abs scale ∧
      f64Abs scale < 0x7fd0_0000_0000_0000#64 ∧
      f64Sign scale = (w0 != 0#32)) := by
  have hHdr := checkExpHeader_ok
  unfold checkExpHeaderVals at hHdr
  simp only [Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at hHdr
  obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨hOk0, hOk2⟩, hOk3⟩, hOk4⟩, hOk5⟩, hOk6⟩, hOk7⟩,
    _⟩, hInvLo9⟩, hInvHi9⟩, hNegLo9⟩, hNegHi9⟩, hLo9B⟩, hCanc9⟩,
    hP0B9⟩, hP1B9⟩, hP2B9⟩, hP3B9⟩ := hHdr
  have hScale : ∀ {c : BitVec 64} {n m : Nat}, f64Val900Ok c = true →
      (f64Val900 c).natAbs < 2 ^ n → n + 900 = m → (f64Val c).natAbs < 2 ^ m := by
    intro c n m hOk hLt hEq
    rw [← hEq, f64Val_eq_val900_mul hOk, pow_natAbs_mul, Nat.pow_add]
    have hPos := Nat.two_pow_pos 900
    generalize (2 ^ 900 : Nat) = P at hPos ⊢
    exact Nat.mul_lt_mul_of_pos_right hLt hPos
  have hInvLo : 184 * Int.ofNat (2 ^ 1074) < f64Val expInvLn2N := by
    rw [f64Val_eq_val900_mul hOk0, two_pow_split 1074 174 900]
    have hPos : (0 : Int) < Int.ofNat (2 ^ 900) := by
      have := Nat.two_pow_pos 900; generalize (2 ^ 900 : Nat) = P at this ⊢
      simp only [Int.ofNat_eq_natCast]; omega
    have hM : 184 * Int.ofNat (2 ^ 174 * 2 ^ 900) = (184 * Int.ofNat (2 ^ 174)) * Int.ofNat (2 ^ 900) := by
      generalize (2 ^ 900 : Nat) = P; rw [int_ofNat_mul, Int.mul_assoc]
    rw [hM]; exact Int.mul_lt_mul_of_pos_right hInvLo9 hPos
  have hInvHi : f64Val expInvLn2N < 185 * Int.ofNat (2 ^ 1074) := by
    rw [f64Val_eq_val900_mul hOk0, two_pow_split 1074 174 900]
    have hPos : (0 : Int) < Int.ofNat (2 ^ 900) := by
      have := Nat.two_pow_pos 900; generalize (2 ^ 900 : Nat) = P at this ⊢
      simp only [Int.ofNat_eq_natCast]; omega
    have hM : 185 * Int.ofNat (2 ^ 174 * 2 ^ 900) = (185 * Int.ofNat (2 ^ 174)) * Int.ofNat (2 ^ 900) := by
      generalize (2 ^ 900 : Nat) = P; rw [int_ofNat_mul, Int.mul_assoc]
    rw [hM]; exact Int.mul_lt_mul_of_pos_right hInvHi9 hPos
  have hNegHiB : (f64Val expNegLn2HiN).natAbs ≤ 12 * 2 ^ 1063 := by
    rw [f64Val_eq_val900_mul hOk2, pow_natAbs_mul, two_pow_split 1063 163 900]
    have h1 : (f64Val900 expNegLn2HiN).natAbs ≤ 12 * 2 ^ 163 :=
      int_neg_between_natAbs hNegLo9 hNegHi9
    have hPos := Nat.two_pow_pos 900
    generalize (2 ^ 900 : Nat) = P at hPos ⊢
    rw [← Nat.mul_assoc]; exact Nat.mul_le_mul_right P h1
  have hCanc : (f64Val expInvLn2N * f64Val expNegLn2HiN +
      Int.ofNat (2 ^ 1074) * Int.ofNat (2 ^ 1074)).natAbs < 2 ^ 1048 * 2 ^ 1074 := by
    rw [f64Val_eq_val900_mul hOk0, f64Val_eq_val900_mul hOk2, two_pow_split 1074 174 900]
    have hEq : f64Val900 expInvLn2N * Int.ofNat (2 ^ 900) * (f64Val900 expNegLn2HiN * Int.ofNat (2 ^ 900)) +
        Int.ofNat (2 ^ 174 * 2 ^ 900) * Int.ofNat (2 ^ 174 * 2 ^ 900) =
        (f64Val900 expInvLn2N * f64Val900 expNegLn2HiN + Int.ofNat (2 ^ 174) * Int.ofNat (2 ^ 174)) *
        (Int.ofNat (2 ^ 900) * Int.ofNat (2 ^ 900)) := by
      generalize (2 ^ 900 : Nat) = P
      rw [int_ofNat_mul, Int.add_mul]
      have h1 : f64Val900 expInvLn2N * Int.ofNat P * (f64Val900 expNegLn2HiN * Int.ofNat P) =
          f64Val900 expInvLn2N * f64Val900 expNegLn2HiN * (Int.ofNat P * Int.ofNat P) := by
        rw [Int.mul_assoc, Int.mul_left_comm (Int.ofNat P) (f64Val900 expNegLn2HiN), ← Int.mul_assoc]
      have h2 : Int.ofNat (2 ^ 174) * Int.ofNat P * (Int.ofNat (2 ^ 174) * Int.ofNat P) =
          Int.ofNat (2 ^ 174) * Int.ofNat (2 ^ 174) * (Int.ofNat P * Int.ofNat P) := by
        rw [Int.mul_assoc, Int.mul_left_comm (Int.ofNat P) (Int.ofNat (2 ^ 174)), ← Int.mul_assoc]
      rw [h1, h2]
    rw [hEq, Int.natAbs_mul, Int.natAbs_mul, int_ofNat_natAbs, two_pow_split 1048 148 900]
    have hR : 2 ^ 148 * 2 ^ 900 * (2 ^ 174 * 2 ^ 900) = (2 ^ 148 * 2 ^ 174) * (2 ^ 900 * 2 ^ 900) := by
      generalize (2 ^ 900 : Nat) = P
      rw [Nat.mul_assoc (2 ^ 148), Nat.mul_left_comm P (2 ^ 174), ← Nat.mul_assoc (2 ^ 148)]
    rw [hR]
    have hPos := two_pow_mul_pos 900 900
    generalize (2 ^ 900 * 2 ^ 900 : Nat) = M at hPos ⊢
    exact Nat.mul_lt_mul_of_pos_right hCanc9 hPos
  have hShift := pow_exp_shift_round hExpD0 (f64IsFinite_of_val900Ok hOk0) hInvLo hInvHi
  dsimp only at hShift
  obtain ⟨kd, _, _, hFinD3, hD2Eq, hD3Val, hPErr, hKdErr, hKdAbs, hKdFast, hKdSlow⟩ := hShift
  have hD0B := f64Val_bound_lt_pow2 (e := 0x409) (by decide) (by decide)
    (f64Abs_lt_of_exp_lt (by decide) hExpD0)
  have hD01084 : (f64Val d0).natAbs < 2 ^ 1084 := by
    have hEq : 0x409 + 51 = 1084 := rfl; rw [← hEq]; exact hD0B.2
  have hInvAbsLe : (f64Val expInvLn2N).natAbs ≤ 185 * 2 ^ 1074 := by
    have h1 := Int.le_of_lt hInvLo; have h2 := Int.le_of_lt hInvHi
    generalize (2 ^ 1074 : Nat) = P at h1 h2 ⊢
    simp only [Int.ofNat_eq_natCast] at h1 h2; omega
  have hR := pow_exp_r_bound hD0B.1 hD01084 hFinTlo hTloB hFinD3 hD3Val hKdAbs
    hInvAbsLe (f64IsFinite_of_val900Ok hOk2) hNegHiB
    (f64IsFinite_of_val900Ok hOk3) (hScale (m := 1034) hOk3 hLo9B rfl) hCanc hPErr hKdErr
  dsimp only at hR
  have hDecomp := bv64_shift45_decomp kd w0 hw0
  dsimp only at hDecomp
  rw [← hD2Eq] at hDecomp
  have hIdxLt : ((Arm64.fpAdd64 (Arm64.fpMul64 expInvLn2N d0) expShift) &&& 0x7f#64).toNat < 128 := by
    rw [hDecomp.1]; omega
  have hTab := expEntry_props hIdxLt
  have hTmp := pow_exp_tmp_bound hR.1 hR.2 hTab.1 hTab.2.1
    (f64IsFinite_of_val900Ok hOk4) (hScale (m := 1074) hOk4 hP0B9 rfl)
    (f64IsFinite_of_val900Ok hOk5) (hScale (m := 1074) hOk5 hP1B9 rfl)
    (f64IsFinite_of_val900Ok hOk6) (hScale (m := 1074) hOk6 hP2B9 rfl)
    (f64IsFinite_of_val900Ok hOk7) (hScale (m := 1074) hOk7 hP3B9 rfl)
  dsimp only at hTmp
  unfold powExpInline; dsimp only
  let ki := Arm64.fpAdd64 (Arm64.fpMul64 expInvLn2N d0) expShift
  let idx := (ki &&& 0x7f#64).toNat
  have hSbitsEq : expTabSbits idx + (BitVec.zeroExtend 64 (ki.truncate 32 + w0) <<< 45) =
      (expTabSbits idx + (BitVec.ofNat 64 idx <<< 45)) + (BitVec.ofInt 64 (kd / 128) <<< 52) +
      (if w0 = 0#32 then 0#64 else 0x8000_0000_0000_0000#64) := by
    dsimp only [ki, idx]; rw [hDecomp.2, ← BitVec.add_assoc, ← BitVec.add_assoc]
  refine ⟨hTmp.1, hTmp.2.1, hTmp.2.2, ?_, ?_⟩
  · intro hFast
    have hKdF := int_kd_fast_div kd (hKdFast hFast)
    rw [hSbitsEq]
    have hSc := bv64_scale_exp_props (w0 := w0) hTab.2.2.1 hTab.2.2.2 hKdF.1 hKdF.2
    have hAdd := fpAdd64_scale_mul_tmp_sign hSc.2.2.2.1 hSc.2.2.2.2.1 hTmp.1 hTmp.2.1
    exact ⟨hSc.2.2.2.1, hSc.2.2.1, hSc.2.2.2.2.1, hSc.2.2.2.2.2,
      hAdd.1, by rw [hAdd.2, hSc.2.2.1]⟩
  · intro hSlow
    obtain ⟨hKdLo, hBit31⟩ := hKdSlow hSlow
    unfold specialcaseScaleBits
    rw [hBit31, hSbitsEq]
    by_cases hNeg : kd < 0
    · simp only [hNeg, decide_true, ↓reduceIte]
      have hAdj : ((expTabSbits idx + (BitVec.ofNat 64 idx <<< 45)) + (BitVec.ofInt 64 (kd / 128) <<< 52) +
          (if w0 = 0#32 then 0#64 else 0x8000_0000_0000_0000#64)) + 0x3fe0_0000_0000_0000#64 =
          (expTabSbits idx + (BitVec.ofNat 64 idx <<< 45)) + (BitVec.ofInt 64 (kd / 128 + 1022) <<< 52) +
          (if w0 = 0#32 then 0#64 else 0x8000_0000_0000_0000#64) := by
        have hC : (0x3fe0_0000_0000_0000#64 : BitVec 64) = BitVec.ofInt 64 1022 <<< 52 := by decide
        rw [hC, BitVec.add_assoc, BitVec.add_comm _ (BitVec.ofInt 64 1022 <<< 52),
          ← BitVec.add_assoc, BitVec.add_assoc (expTabSbits idx + _), bv64_ofInt_shl52_add]
      rw [hAdj]
      have hDiv := int_kd_slow_neg_div kd hKdLo hKdAbs hNeg
      have hSc := bv64_scale_exp_props (w0 := w0) hTab.2.2.1 hTab.2.2.2 hDiv.1 hDiv.2
      exact ⟨hSc.1, hSc.2.1, hSc.2.2.1⟩
    · simp only [hNeg, decide_false, Bool.false_eq_true, ↓reduceIte]
      have hAdj : ((expTabSbits idx + (BitVec.ofNat 64 idx <<< 45)) + (BitVec.ofInt 64 (kd / 128) <<< 52) +
          (if w0 = 0#32 then 0#64 else 0x8000_0000_0000_0000#64)) + 0xc0f0_0000_0000_0000#64 =
          (expTabSbits idx + (BitVec.ofNat 64 idx <<< 45)) + (BitVec.ofInt 64 (kd / 128 - 1009) <<< 52) +
          (if w0 = 0#32 then 0#64 else 0x8000_0000_0000_0000#64) := by
        have hC : (0xc0f0_0000_0000_0000#64 : BitVec 64) = BitVec.ofInt 64 (-1009) <<< 52 := by decide
        have hSubEq : kd / 128 + (-1009 : Int) = kd / 128 - 1009 := rfl
        rw [hC, BitVec.add_assoc, BitVec.add_comm _ (BitVec.ofInt 64 (-1009) <<< 52),
          ← BitVec.add_assoc, BitVec.add_assoc (expTabSbits idx + _), bv64_ofInt_shl52_add, hSubEq]
      rw [hAdj]
      have hDiv := int_kd_slow_pos_div kd hKdLo hKdAbs hNeg
      have hSc := bv64_scale_exp_props (w0 := w0) hTab.2.2.1 hTab.2.2.2 hDiv.1 hDiv.2
      exact ⟨hSc.1, hSc.2.1, hSc.2.2.1⟩


end

end VerifiedLibraries.Musl.Math
