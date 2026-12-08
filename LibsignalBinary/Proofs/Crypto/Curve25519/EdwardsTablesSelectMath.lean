/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import ProofLib
public import GeneratedLean.CryptoAtoms -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Crypto.Curve25519.EdwardsModelsDefs
import LibsignalBinary.Proofs.HookDischarge.EdwardsPoint.Math.Field
import LibsignalBinary.Proofs.HookDischarge.EdwardsPoint.Math.Edwards

/-!
# Pure Curve, Bitfield, & AdvSIMD Helpers for `LookupTable::select` (`EdwardsTablesSelectMath`)

Proves pure Niels identity/negation lemmas, 8-bit constant-time signed index arithmetic, AdvSIMD
128-bit lane identities (`bit`, `bif`, `bsl`, `ext`, `usra`, `sub v.2d`), and memory layout splits
for `LookupTable<AffineNielsPoint>::select` and `LookupTable<ProjectiveNielsPoint>::select` in
`LibsignalBinary`.
-/

set_option autoImplicit false

public section

namespace LibsignalBinary.Proofs.Crypto.Curve25519.EdwardsTablesSelectMath

open AtomSep (SepProp Dfrac ptsTo ptsToUninit)
open VerifiedLibraries.Common (
  p25519 fpAdd fpSub fpMul edD2
  EdPoint edZero edOnCurve edNeg edSmul
)
open LibsignalBinary.Proofs.HookDischarge.EdwardsPoint.Math.Field (
  fpAdd_lt fpSub_lt fpMul_lt
)
open LibsignalBinary.Proofs.HookDischarge.EdwardsPoint.Math.Edwards (
  Fp edOnCurve_edZero edOnCurve_edNeg edNatSmul_zero edSmul_eq_edNatSmul
)
open LibsignalBinary.Generated.Crypto (
  cst16_off1b0Atom cst16_off1c0Atom cst16_off1d0Atom cst16_off1e0Atom
)
open LibsignalBinary.Proofs.Crypto.Curve25519.Field51Base (
  Fe51 mask51 bias16_0 bias16_k fe51Bytes fe51ToFp fe51ToFp_lt
  Fe51Tight fe51Zero fe51One fe51Zero_tight fe51One_tight fe51ToFp_zero fe51ToFp_one
  fe51Sub fe51Sub_props fe51WeakReduce
)
open LibsignalBinary.Proofs.Crypto.Curve25519.EdwardsDefs (
  Fe51Med AffineNiels51 affineNiels51Bytes AffineNiels51Valid
  ProjNiels51 projNiels51Bytes ProjNiels51Valid
)
open LibsignalBinary.Proofs.Crypto.Curve25519.EdwardsModelsDefs (
  edSignedSmul affineNielsTableBytes projNielsTableBytes
  fe51AffineNielsZero fe51ProjNielsZero AffineNielsTable8 ProjNielsTable8
)

/-! ## 1. Pure Niels Identity, Negation, & Signed Scalar Multiplication Lemmas -/

theorem edSmul_zero_eq_edZero {P : EdPoint} (hP : edOnCurve P = true) :
    edSmul 0 P = edZero :=
  (edSmul_eq_edNatSmul (by decide : 0 < 2 ^ 256) hP).trans (edNatSmul_zero P)

theorem fe51AffineNielsZero_valid : AffineNiels51Valid fe51AffineNielsZero edZero := by
  refine ⟨⟨fe51One_tight, fe51One_tight, fe51Zero_tight⟩, edOnCurve_edZero, ?_, ?_, ?_⟩
  · dsimp only [fe51AffineNielsZero]; rw [fe51ToFp_one]; decide
  · dsimp only [fe51AffineNielsZero]; rw [fe51ToFp_one]; decide
  · dsimp only [fe51AffineNielsZero]; rw [fe51ToFp_zero]; decide

theorem fe51ProjNielsZero_valid : ProjNiels51Valid fe51ProjNielsZero edZero := by
  refine ⟨⟨EdwardsDefs.Fe51Tight.toMed fe51One_tight, EdwardsDefs.Fe51Tight.toMed fe51One_tight,
      fe51One_tight, fe51Zero_tight⟩, edOnCurve_edZero, ?_, ?_, ?_, ?_⟩
  · dsimp only [fe51ProjNielsZero]; rw [fe51ToFp_one]; decide
  · dsimp only [fe51ProjNielsZero]; rw [fe51ToFp_one]; decide
  · dsimp only [fe51ProjNielsZero]; rw [fe51ToFp_one]; decide
  · dsimp only [fe51ProjNielsZero]; rw [fe51ToFp_one, fe51ToFp_zero]; decide

@[expose] def affineNielsNeg (n : AffineNiels51) : AffineNiels51 :=
  ⟨n.y_minus_x, n.y_plus_x, fe51Sub fe51Zero n.xy2d⟩

@[expose] def projNielsNeg (n : ProjNiels51) : ProjNiels51 :=
  ⟨n.Y_minus_X, n.Y_plus_X, n.Z, fe51Sub fe51Zero n.T2d⟩

theorem affineNielsNeg_valid {n : AffineNiels51} {Q : EdPoint}
    (hn : AffineNiels51Valid n Q) :
    AffineNiels51Valid (affineNielsNeg n) (edNeg Q) := by
  rcases hn with ⟨⟨ht1, ht2, ht3⟩, hQ, hypx, hymx, hxy2d⟩
  have hsub := fe51Sub_props (Fe51Tight.toWide fe51Zero_tight) (Fe51Tight.toWide ht3)
  refine ⟨⟨ht2, ht1, hsub.1⟩, edOnCurve_edNeg hQ, ?_, ?_, ?_⟩
  · dsimp only [affineNielsNeg]; rw [hymx]
    apply Fp.eq_of_ofNat_eq (fpSub_lt _ _) (fpAdd_lt _ _)
    simp only [edNeg, Fp.ofNat_fpAdd, Fp.ofNat_fpSub, Fp.ofNat_fpNeg, Fp.ofNat_mod]
    grind
  · dsimp only [affineNielsNeg]; rw [hypx]
    apply Fp.eq_of_ofNat_eq (fpAdd_lt _ _) (fpSub_lt _ _)
    simp only [edNeg, Fp.ofNat_fpAdd, Fp.ofNat_fpSub, Fp.ofNat_fpNeg, Fp.ofNat_mod]
    grind
  · dsimp only [affineNielsNeg]; rw [hsub.2, fe51ToFp_zero, hxy2d]
    apply Fp.eq_of_ofNat_eq (fpSub_lt _ _) (fpMul_lt _ _)
    simp only [edNeg, Fp.ofNat_fpSub, Fp.ofNat_fpMul, Fp.ofNat_fpNeg, Fp.ofNat_mod, Fp.ofNat_zero]
    grind

theorem projNielsNeg_valid {n : ProjNiels51} {Q : EdPoint}
    (hn : ProjNiels51Valid n Q) :
    ProjNiels51Valid (projNielsNeg n) (edNeg Q) := by
  rcases hn with ⟨⟨hm1, hm2, hz_t, ht2d_t⟩, hQ, hz_nz, hypx, hymx, ht2d⟩
  have hsub := fe51Sub_props (Fe51Tight.toWide fe51Zero_tight) (Fe51Tight.toWide ht2d_t)
  refine ⟨⟨hm2, hm1, hz_t, hsub.1⟩, edOnCurve_edNeg hQ, hz_nz, ?_, ?_, ?_⟩
  · dsimp only [projNielsNeg]; rw [← hymx]
    apply Fp.eq_of_ofNat_eq (fpMul_lt _ _) (fpMul_lt _ _)
    simp only [edNeg, Fp.ofNat_fpMul, Fp.ofNat_fpAdd, Fp.ofNat_fpSub, Fp.ofNat_fpNeg, Fp.ofNat_mod]
    grind
  · dsimp only [projNielsNeg]; rw [← hypx]
    apply Fp.eq_of_ofNat_eq (fpMul_lt _ _) (fpMul_lt _ _)
    simp only [edNeg, Fp.ofNat_fpMul, Fp.ofNat_fpAdd, Fp.ofNat_fpSub, Fp.ofNat_fpNeg, Fp.ofNat_mod]
    grind
  · dsimp only [projNielsNeg]; rw [hsub.2, fe51ToFp_zero, ← ht2d]
    apply Fp.eq_of_ofNat_eq (fpMul_lt _ _) (fpSub_lt _ _)
    simp only [edNeg, Fp.ofNat_fpSub, Fp.ofNat_fpMul, Fp.ofNat_fpNeg, Fp.ofNat_mod, Fp.ofNat_zero]
    grind

@[expose] def selectStep {α : Type} (d : BitVec 8) (k : Nat) (acc nk : α) : α :=
  if d.toInt.natAbs == k then nk else acc

@[expose] def select8 {α : Type} (d : BitVec 8) (z n0 n1 n2 n3 n4 n5 n6 n7 : α) : α :=
  selectStep d 8
    (selectStep d 7
      (selectStep d 6
        (selectStep d 5
          (selectStep d 4
            (selectStep d 3
              (selectStep d 2
                (selectStep d 1 z n0) n1) n2) n3) n4) n5) n6) n7

theorem selectAffine8_valid {d : BitVec 8} {P : EdPoint}
    {n0 n1 n2 n3 n4 n5 n6 n7 : AffineNiels51}
    (hd_lo : -8 ≤ d.toInt) (hd_hi : d.toInt ≤ 8) (hP : edOnCurve P = true)
    (htab : AffineNielsTable8 [n0, n1, n2, n3, n4, n5, n6, n7] P) :
    AffineNiels51Valid
      (select8 d fe51AffineNielsZero n0 n1 n2 n3 n4 n5 n6 n7)
      (edSmul d.toInt.natAbs P) := by
  have habs : d.toInt.natAbs ≤ 8 := by omega
  rcases (by omega :
      d.toInt.natAbs = 0 ∨ d.toInt.natAbs = 1 ∨ d.toInt.natAbs = 2 ∨
      d.toInt.natAbs = 3 ∨ d.toInt.natAbs = 4 ∨ d.toInt.natAbs = 5 ∨
      d.toInt.natAbs = 6 ∨ d.toInt.natAbs = 7 ∨ d.toInt.natAbs = 8) with
    h | h | h | h | h | h | h | h | h
  · rw [h, edSmul_zero_eq_edZero hP]
    simpa [select8, selectStep, h] using fe51AffineNielsZero_valid
  · simpa [select8, selectStep, h] using htab.2 0 (by decide)
  · simpa [select8, selectStep, h] using htab.2 1 (by decide)
  · simpa [select8, selectStep, h] using htab.2 2 (by decide)
  · simpa [select8, selectStep, h] using htab.2 3 (by decide)
  · simpa [select8, selectStep, h] using htab.2 4 (by decide)
  · simpa [select8, selectStep, h] using htab.2 5 (by decide)
  · simpa [select8, selectStep, h] using htab.2 6 (by decide)
  · simpa [select8, selectStep, h] using htab.2 7 (by decide)

theorem selectProj8_valid {d : BitVec 8} {P : EdPoint}
    {n0 n1 n2 n3 n4 n5 n6 n7 : ProjNiels51}
    (hd_lo : -8 ≤ d.toInt) (hd_hi : d.toInt ≤ 8) (hP : edOnCurve P = true)
    (htab : ProjNielsTable8 [n0, n1, n2, n3, n4, n5, n6, n7] P) :
    ProjNiels51Valid
      (select8 d fe51ProjNielsZero n0 n1 n2 n3 n4 n5 n6 n7)
      (edSmul d.toInt.natAbs P) := by
  have habs : d.toInt.natAbs ≤ 8 := by omega
  rcases (by omega :
      d.toInt.natAbs = 0 ∨ d.toInt.natAbs = 1 ∨ d.toInt.natAbs = 2 ∨
      d.toInt.natAbs = 3 ∨ d.toInt.natAbs = 4 ∨ d.toInt.natAbs = 5 ∨
      d.toInt.natAbs = 6 ∨ d.toInt.natAbs = 7 ∨ d.toInt.natAbs = 8) with
    h | h | h | h | h | h | h | h | h
  · rw [h, edSmul_zero_eq_edZero hP]
    simpa [select8, selectStep, h] using fe51ProjNielsZero_valid
  · simpa [select8, selectStep, h] using htab.2 0 (by decide)
  · simpa [select8, selectStep, h] using htab.2 1 (by decide)
  · simpa [select8, selectStep, h] using htab.2 2 (by decide)
  · simpa [select8, selectStep, h] using htab.2 3 (by decide)
  · simpa [select8, selectStep, h] using htab.2 4 (by decide)
  · simpa [select8, selectStep, h] using htab.2 5 (by decide)
  · simpa [select8, selectStep, h] using htab.2 6 (by decide)
  · simpa [select8, selectStep, h] using htab.2 7 (by decide)

@[expose] def selectOutAffine (d : BitVec 8) (acc : AffineNiels51) : AffineNiels51 :=
  if d.toInt < 0 then affineNielsNeg acc else acc

@[expose] def selectOutProj (d : BitVec 8) (acc : ProjNiels51) : ProjNiels51 :=
  if d.toInt < 0 then projNielsNeg acc else acc

theorem selectOutAffine_valid {d : BitVec 8} {acc : AffineNiels51} {P : EdPoint}
    (hacc : AffineNiels51Valid acc (edSmul d.toInt.natAbs P)) :
    AffineNiels51Valid (selectOutAffine d acc) (edSignedSmul d.toInt P) := by
  dsimp only [selectOutAffine, edSignedSmul]
  by_cases hneg : d.toInt < 0 <;> simp only [hneg, ↓reduceIte]
  · exact affineNielsNeg_valid hacc
  · exact hacc

theorem selectOutProj_valid {d : BitVec 8} {acc : ProjNiels51} {P : EdPoint}
    (hacc : ProjNiels51Valid acc (edSmul d.toInt.natAbs P)) :
    ProjNiels51Valid (selectOutProj d acc) (edSignedSmul d.toInt P) := by
  dsimp only [selectOutProj, edSignedSmul]
  by_cases hneg : d.toInt < 0 <;> simp only [hneg, ↓reduceIte]
  · exact projNielsNeg_valid hacc
  · exact hacc

/-! ## 2. 8-Bit Window-Select Arithmetic & Bitfield Lemmas -/

@[expose] def w22OfByte (d : BitVec 8) : BitVec 64 :=
  Arm64.evalBitfield .W32 .SBFM 0#64 (d.zeroExtend 64) 0 7

@[expose] def w23OfByte (d : BitVec 8) : BitVec 64 :=
  Arm64.evalBitfield .W32 .SBFM 0#64 (d.zeroExtend 64) 7 7

@[expose] def w24OfByte (d : BitVec 8) : BitVec 64 :=
  (AtomSep.evalAddSubNoCarry .W32 .ADD (w23OfByte d) (w22OfByte d)).1

theorem evalBitfield_sxtb_byte (dst x2 : BitVec 64) (d : BitVec 8) (hx2 : x2.truncate 8 = d) :
    Arm64.evalBitfield .W32 .SBFM dst x2 0 7 = w22OfByte d := by
  subst hx2; unfold w22OfByte Arm64.evalBitfield
  have hmask : (((x2.truncate 32).zeroExtend 64) >>> 0) &&& BitVec.ofNat 64 (Nat.shiftLeft 1 8 - 1) =
      ((((x2.truncate 8).zeroExtend 64).truncate 32).zeroExtend 64 >>> 0) &&&
        BitVec.ofNat 64 (Nat.shiftLeft 1 8 - 1) := by
    apply BitVec.eq_of_getLsbD_eq; intro i hi
    have hmask8 : (BitVec.ofNat 64 (Nat.shiftLeft 1 8 - 1)).getLsbD i = decide (i < 8) := by
      have : BitVec.ofNat 64 (Nat.shiftLeft 1 8 - 1) = (BitVec.allOnes 8).zeroExtend 64 := rfl
      rw [this]; dsimp only [BitVec.zeroExtend]
      rw [BitVec.getLsbD_setWidth, BitVec.getLsbD_allOnes]
      by_cases h8 : i < 8 <;> simp [h8, hi]
    dsimp only [BitVec.zeroExtend, BitVec.truncate]
    rw [BitVec.getLsbD_and, BitVec.getLsbD_and, hmask8]
    by_cases h8 : i < 8
    · simp [h8, hi, show i < 32 by omega]
    · simp [h8]
  have hbit7 : ((x2.truncate 32).zeroExtend 64).getLsbD 7 =
      ((((x2.truncate 8).zeroExtend 64).truncate 32).zeroExtend 64).getLsbD 7 := by
    dsimp only [BitVec.zeroExtend, BitVec.truncate]; simp
  have hf1 : (Arm64.BitfieldOp.SBFM == Arm64.BitfieldOp.UBFM && 7 % 32 + 1 == 32) = false := by decide
  have hf2 : (Arm64.BitfieldOp.SBFM == Arm64.BitfieldOp.SBFM && 7 % 32 + 1 == 32) = false := by decide
  have hf3 : (Arm64.BitfieldOp.SBFM == Arm64.BitfieldOp.UBFM && decide (0 % 32 > 7 % 32) &&
      7 % 32 + 1 == 0 % 32) = false := by decide
  dsimp only
  simp only [hf1, hf2, hf3, Bool.false_eq_true, ↓reduceIte,
    show 7 % 32 ≥ 0 % 32 by decide, show 0 % 32 = 0 from rfl, show 7 % 32 = 7 from rfl, Nat.sub_zero]
  rw [hmask, hbit7]

theorem evalBitfield_sbfx7_byte (dst x2 : BitVec 64) (d : BitVec 8) (hx2 : x2.truncate 8 = d) :
    Arm64.evalBitfield .W32 .SBFM dst x2 7 7 = w23OfByte d := by
  subst hx2; unfold w23OfByte Arm64.evalBitfield
  have hmask : (((x2.truncate 32).zeroExtend 64) >>> 7) &&& BitVec.ofNat 64 (Nat.shiftLeft 1 1 - 1) =
      ((((x2.truncate 8).zeroExtend 64).truncate 32).zeroExtend 64 >>> 7) &&&
        BitVec.ofNat 64 (Nat.shiftLeft 1 1 - 1) := by
    apply BitVec.eq_of_getLsbD_eq; intro i hi
    have hmask1 : (BitVec.ofNat 64 (Nat.shiftLeft 1 1 - 1)).getLsbD i = decide (i = 0) := by
      have : BitVec.ofNat 64 (Nat.shiftLeft 1 1 - 1) = 1#64 := rfl
      rw [this]
      rcases i with _ | i
      · rfl
      · simp [BitVec.getLsbD, Nat.testBit_succ]
    dsimp only [BitVec.zeroExtend, BitVec.truncate]
    rw [BitVec.getLsbD_and, BitVec.getLsbD_and, hmask1]
    by_cases h0 : i = 0
    · subst h0; simp
    · simp [h0]
  have hbit7 : ((x2.truncate 32).zeroExtend 64).getLsbD 7 =
      ((((x2.truncate 8).zeroExtend 64).truncate 32).zeroExtend 64).getLsbD 7 := by
    dsimp only [BitVec.zeroExtend, BitVec.truncate]; simp
  have hf1 : (Arm64.BitfieldOp.SBFM == Arm64.BitfieldOp.UBFM && 7 % 32 + 1 == 32) = false := by decide
  have hf2 : (Arm64.BitfieldOp.SBFM == Arm64.BitfieldOp.SBFM && 7 % 32 + 1 == 32) = false := by decide
  have hf3 : (Arm64.BitfieldOp.SBFM == Arm64.BitfieldOp.UBFM && decide (7 % 32 > 7 % 32) &&
      7 % 32 + 1 == 7 % 32) = false := by decide
  dsimp only
  simp only [hf1, hf2, hf3, Bool.false_eq_true, ↓reduceIte,
    show 7 % 32 ≥ 7 % 32 by decide, show 7 % 32 = 7 from rfl, Nat.sub_self]
  rw [hmask, hbit7]

@[expose] def csetLoopW0 (d : BitVec 8) (k : BitVec 64) : BitVec 64 :=
  let w8_1 := (AtomSep.evalLogicalPure .W32 .EOR (w24OfByte d) k).1
  let w8_2 := (AtomSep.evalLogicalPure .W32 .AND w8_1 0xffff#64).1
  let awc := AtomSep.evalAddSubNoCarry .W32 .SUBS w8_2 (Arm64.extendVal .W32 (w23OfByte d) .UXTH 0)
  let ps := match awc.2 with | some p => p | none => default
  let res : BitVec 64 := if Arm64.ConditionHolds .NE ps then 0#64 else 1#64
  (res.truncate 32).zeroExtend 64

theorem csetLoopW0_byte (k : Fin 9) (hk : 1 ≤ k.val) (d : BitVec 8) :
    ((csetLoopW0 d (BitVec.ofNat 64 k.val)).truncate 8).zeroExtend 64 =
      if d.toInt.natAbs == k.val then 1#64 else 0#64 := by
  revert k hk d; decide

theorem ubfxSign_byte (dst : BitVec 64) (d : BitVec 8) :
    ((Arm64.evalBitfield .W32 .UBFM dst (w22OfByte d) 7 7).truncate 8).zeroExtend 64 =
      if d.toInt < 0 then 1#64 else 0#64 := by
  have hdst : Arm64.evalBitfield .W32 .UBFM dst (w22OfByte d) 7 7 =
      Arm64.evalBitfield .W32 .UBFM 0#64 (w22OfByte d) 7 7 := rfl
  rw [hdst]; clear hdst dst; revert d; decide

/-! ## 3. `.rodata` Constants, `fe51Bytes` Word Reads, & 128-Bit AdvSIMD Helpers -/

theorem cst16_off1b0_eq : cst16_off1b0Atom.bytes = Arm64.leBytes128 (0#64 ++ 1#64) := by decide
theorem cst16_off1d0_eq : cst16_off1d0Atom.bytes = Arm64.leBytes128 (0#64 ++ 1#64) := by decide
theorem cst16_off1c0_eq : cst16_off1c0Atom.bytes = Arm64.leBytes128 (bias16_k ++ bias16_0) := by
  decide
theorem cst16_off1e0_eq : cst16_off1e0Atom.bytes = Arm64.leBytes128 (bias16_k ++ bias16_0) := by
  decide

theorem leBytes128_append64 (hi lo : BitVec 64) :
    Arm64.leBytes128 (hi ++ lo) = Arm64.leBytes64 lo ++ Arm64.leBytes64 hi := by
  have hlo : (hi ++ lo : BitVec 128).extractLsb' 0 64 = lo := by
    apply BitVec.eq_of_getLsbD_eq; intro i hi_lt
    rw [BitVec.getLsbD_extractLsb', Nat.zero_add, BitVec.getLsbD_append]; simp [hi_lt]
  have hhi : (hi ++ lo : BitVec 128).extractLsb' 64 64 = hi := by
    apply BitVec.eq_of_getLsbD_eq; intro i hi_lt
    rw [BitVec.getLsbD_extractLsb', BitVec.getLsbD_append]
    simp [hi_lt, show ¬ (64 + i < 64) by omega, show 64 + i - 64 = i by omega]
  unfold Arm64.leBytes128; rw [hlo, hhi]

private theorem word64_skip8 (v : BitVec 64) (rest : List (BitVec 8)) (k : Nat) :
    Arm64.word64OfBytesLE (Arm64.leBytes64 v ++ rest) (8 + k) = Arm64.word64OfBytesLE rest k := by
  have hlen : (Arm64.leBytes64 v).length = 8 := AtomSep.length_leBytes64 v
  have hgd (i : Nat) (hi : 8 ≤ i) :
      (Arm64.leBytes64 v ++ rest).getD i 0#8 = rest.getD (i - 8) 0#8 := by
    simp [List.getD_eq_getElem?_getD, List.getElem?_append, hlen, show ¬ (i < 8) by omega]
  have hw32 (m : Nat) :
      Arm64.word32OfBytesLE (Arm64.leBytes64 v ++ rest) (8 + m) = Arm64.word32OfBytesLE rest m := by
    simp only [Arm64.word32OfBytesLE]
    rw [hgd _ (by omega), hgd _ (by omega), hgd _ (by omega), hgd _ (by omega)]
    have e0 : 8 + m - 8 = m := by omega
    have e1 : 8 + m + 1 - 8 = m + 1 := by omega
    have e2 : 8 + m + 2 - 8 = m + 2 := by omega
    have e3 : 8 + m + 3 - 8 = m + 3 := by omega
    rw [e0, e1, e2, e3]
  simp only [Arm64.word64OfBytesLE]
  have a0 := hw32 k
  have a4 : Arm64.word32OfBytesLE (Arm64.leBytes64 v ++ rest) (8 + k + 4) =
      Arm64.word32OfBytesLE rest (k + 4) := by simpa [Nat.add_assoc] using hw32 (k + 4)
  rw [a4, a0]

@[simp] theorem fe51_word64_32 (fe : Fe51) :
    Arm64.word64OfBytesLE
      (Arm64.leBytes64 fe.l0 ++ Arm64.leBytes64 fe.l1 ++ Arm64.leBytes64 fe.l2 ++
       Arm64.leBytes64 fe.l3 ++ Arm64.leBytes64 fe.l4) 32 = fe.l4 := by
  simp only [List.append_assoc]
  rw [show (32 : Nat) = 8 + 24 from rfl, word64_skip8,
      show (24 : Nat) = 8 + 16 from rfl, word64_skip8,
      show (16 : Nat) = 8 + 8 from rfl, word64_skip8,
      AtomSep.word64OfBytesLE_append_leBytes64_eight, AtomSep.word64OfBytesLE_leBytes64]

@[simp] theorem fe51_word128_0 (fe : Fe51) :
    Arm64.word128OfBytesLE
      (Arm64.leBytes64 fe.l0 ++ Arm64.leBytes64 fe.l1 ++ Arm64.leBytes64 fe.l2 ++
       Arm64.leBytes64 fe.l3 ++ Arm64.leBytes64 fe.l4) 0 = fe.l1 ++ fe.l0 := by
  simp only [List.append_assoc, Arm64.word128OfBytesLE, Nat.zero_add,
    AtomSep.word64OfBytesLE_append_leBytes64_eight, AtomSep.word64OfBytesLE_append_leBytes64_zero]

@[simp] theorem fe51_word128_8 (fe : Fe51) :
    Arm64.word128OfBytesLE
      (Arm64.leBytes64 fe.l0 ++ Arm64.leBytes64 fe.l1 ++ Arm64.leBytes64 fe.l2 ++
       Arm64.leBytes64 fe.l3 ++ Arm64.leBytes64 fe.l4) 8 = fe.l2 ++ fe.l1 := by
  simp only [List.append_assoc, Arm64.word128OfBytesLE]
  rw [word64_skip8, AtomSep.word64OfBytesLE_append_leBytes64_eight,
      AtomSep.word64OfBytesLE_append_leBytes64_zero,
      AtomSep.word64OfBytesLE_append_leBytes64_eight, AtomSep.word64OfBytesLE_append_leBytes64_zero]

@[simp] theorem fe51_word128_16 (fe : Fe51) :
    Arm64.word128OfBytesLE
      (Arm64.leBytes64 fe.l0 ++ Arm64.leBytes64 fe.l1 ++ Arm64.leBytes64 fe.l2 ++
       Arm64.leBytes64 fe.l3 ++ Arm64.leBytes64 fe.l4) 16 = fe.l3 ++ fe.l2 := by
  simp only [List.append_assoc, Arm64.word128OfBytesLE]
  rw [show (16 + 8 : Nat) = 8 + (8 + 8) from rfl, word64_skip8, word64_skip8,
      AtomSep.word64OfBytesLE_append_leBytes64_eight, AtomSep.word64OfBytesLE_append_leBytes64_zero,
      show (16 : Nat) = 8 + 8 from rfl, word64_skip8,
      AtomSep.word64OfBytesLE_append_leBytes64_eight, AtomSep.word64OfBytesLE_append_leBytes64_zero]

@[simp] theorem fe51_word128_24 (fe : Fe51) :
    Arm64.word128OfBytesLE
      (Arm64.leBytes64 fe.l0 ++ Arm64.leBytes64 fe.l1 ++ Arm64.leBytes64 fe.l2 ++
       Arm64.leBytes64 fe.l3 ++ Arm64.leBytes64 fe.l4) 24 = fe.l4 ++ fe.l3 := by
  simp only [List.append_assoc, Arm64.word128OfBytesLE]
  rw [show (24 + 8 : Nat) = 8 + (8 + (8 + 8)) from rfl, word64_skip8, word64_skip8, word64_skip8,
      AtomSep.word64OfBytesLE_append_leBytes64_eight, AtomSep.word64OfBytesLE_leBytes64,
      show (24 : Nat) = 8 + (8 + 8) from rfl, word64_skip8, word64_skip8,
      AtomSep.word64OfBytesLE_append_leBytes64_eight, AtomSep.word64OfBytesLE_append_leBytes64_zero]

@[simp] theorem bv128_lo64 (hi lo : BitVec 64) : (hi ++ lo : BitVec 128).truncate 64 = lo := by
  apply BitVec.eq_of_getLsbD_eq; intro i hi_lt
  dsimp only [BitVec.truncate]; rw [BitVec.getLsbD_setWidth, BitVec.getLsbD_append]; simp [hi_lt]

@[simp] theorem bv128_hi64 (hi lo : BitVec 64) :
    (Arm64.getSimdLane (hi ++ lo) 64 1).truncate 64 = hi := by
  apply BitVec.eq_of_getLsbD_eq; intro i hi_lt
  unfold Arm64.getSimdLane; dsimp only [BitVec.truncate]
  rw [BitVec.getLsbD_setWidth, BitVec.getLsbD_and, BitVec.getLsbD_ushiftRight, BitVec.getLsbD_append]
  have hm : ((1#128 <<< 64) - 1#128).getLsbD i = true := by
    have : (1#128 <<< 64) - 1#128 = (BitVec.allOnes 64).zeroExtend 128 := rfl
    rw [this]; dsimp only [BitVec.zeroExtend]
    rw [BitVec.getLsbD_setWidth, BitVec.getLsbD_allOnes]; simp [hi_lt, show i < 128 by omega]
  rw [hm]; simp [hi_lt, show ¬ (64 + i < 64) by omega, show 64 + i - 64 = i by omega]

theorem bv128_zext64 (x : BitVec 64) : x.zeroExtend 128 = 0#64 ++ x := by
  apply BitVec.eq_of_getLsbD_eq; intro i hi_lt
  dsimp only [BitVec.zeroExtend]; rw [BitVec.getLsbD_setWidth, BitVec.getLsbD_append]
  by_cases h64 : i < 64
  · simp [hi_lt, h64]
  · simp [hi_lt, h64, BitVec.getLsbD_of_ge x i (by omega)]

@[simp] theorem bv128_bit_zero (vd vn : BitVec 128) :
    vd ^^^ ((vd ^^^ vn) &&& 0#128) = vd := by
  simp

@[simp] theorem bv128_bit_ones (vd vn : BitVec 128) :
    vd ^^^ ((vd ^^^ vn) &&& 0xffffffffffffffffffffffffffffffff#128) = vn := by
  have h1 : (0xffffffffffffffffffffffffffffffff#128 : BitVec 128) = BitVec.allOnes 128 := rfl
  rw [h1, BitVec.and_allOnes, ← BitVec.xor_assoc, BitVec.xor_self, BitVec.zero_xor]

@[simp] theorem bv128_bif_zero (vd vn : BitVec 128) :
    vd ^^^ ((vd ^^^ vn) &&& ~~~0#128) = vn := by
  have h1 : ~~~(0#128 : BitVec 128) = BitVec.allOnes 128 := rfl
  rw [h1, BitVec.and_allOnes, ← BitVec.xor_assoc, BitVec.xor_self, BitVec.zero_xor]

@[simp] theorem bv128_bif_ones (vd vn : BitVec 128) :
    vd ^^^ ((vd ^^^ vn) &&& ~~~0xffffffffffffffffffffffffffffffff#128) = vd := by
  have h0 : ~~~(0xffffffffffffffffffffffffffffffff#128 : BitVec 128) = 0#128 := rfl
  rw [h0]; simp

@[simp] theorem bv128_bsl_zero (vn vm : BitVec 128) :
    ((vn ^^^ vm) &&& 0#128) ^^^ vm = vm := by
  simp

@[simp] theorem bv128_bsl_ones (vn vm : BitVec 128) :
    ((vn ^^^ vm) &&& 0xffffffffffffffffffffffffffffffff#128) ^^^ vm = vn := by
  have h1 : (0xffffffffffffffffffffffffffffffff#128 : BitVec 128) = BitVec.allOnes 128 := rfl
  rw [h1, BitVec.and_allOnes, BitVec.xor_assoc, BitVec.xor_self, BitVec.xor_zero]

@[simp] theorem bv64_and_allOnes_lit (x : BitVec 64) :
    x &&& 0xffffffffffffffff#64 = x := by
  change x &&& BitVec.allOnes 64 = x; exact BitVec.and_allOnes

@[simp] theorem bv128_and_allOnes_lit (x : BitVec 128) :
    x &&& 0xffffffffffffffffffffffffffffffff#128 = x := by
  change x &&& BitVec.allOnes 128 = x; exact BitVec.and_allOnes

@[simp] theorem bv128_and_pair (a1 a0 b1 b0 : BitVec 64) :
    (a1 ++ a0 : BitVec 128) &&& (b1 ++ b0) = (a1 &&& b1) ++ (a0 &&& b0) := by
  apply BitVec.eq_of_getLsbD_eq; intro i hi
  rw [BitVec.getLsbD_and, BitVec.getLsbD_append, BitVec.getLsbD_append, BitVec.getLsbD_append]
  by_cases h64 : i < 64 <;> simp [h64, BitVec.getLsbD_and]

@[simp] theorem bv128_xor_pair (a1 a0 b1 b0 : BitVec 64) :
    (a1 ++ a0 : BitVec 128) ^^^ (b1 ++ b0) = (a1 ^^^ b1) ++ (a0 ^^^ b0) := by
  apply BitVec.eq_of_getLsbD_eq; intro i hi
  rw [BitVec.getLsbD_xor, BitVec.getLsbD_append, BitVec.getLsbD_append, BitVec.getLsbD_append]
  by_cases h64 : i < 64 <;> simp [h64, BitVec.getLsbD_xor]

@[simp] theorem bv64_xor_cancel_left (a b : BitVec 64) : (a ^^^ b) ^^^ a = b := by
  rw [BitVec.xor_comm a b, BitVec.xor_assoc, BitVec.xor_self, BitVec.xor_zero]

@[simp] theorem bv64_xor_cancel_right (a b : BitVec 64) : (a ^^^ b) ^^^ b = a := by
  rw [BitVec.xor_assoc, BitVec.xor_self, BitVec.xor_zero]

@[simp] theorem bv128_ext8 (m1 m0 n1 n0 : BitVec 64) :
    (((m1 ++ m0 : BitVec 128) ++ (n1 ++ n0 : BitVec 128) : BitVec 256) >>> 64).truncate 128 =
      m0 ++ n1 := by
  apply BitVec.eq_of_getLsbD_eq; intro i hi
  dsimp only [BitVec.truncate]
  rw [BitVec.getLsbD_setWidth, BitVec.getLsbD_ushiftRight, BitVec.getLsbD_append,
      BitVec.getLsbD_append, BitVec.getLsbD_append, BitVec.getLsbD_append]
  by_cases h64 : i < 64
  · simp [hi, h64, show 64 + i < 128 by omega, show ¬ (64 + i < 64) by omega,
          show 64 + i - 64 = i by omega]
  · simp [hi, h64, show ¬ (64 + i < 128) by omega, show ¬ (64 ≤ i - 64) by omega,
          show 64 + i - 128 = i - 64 by omega]

@[expose] def mask64In128 : BitVec 128 := (1#128 <<< 64) - 1#128

private theorem mask64In128_getLsbD (i : Nat) : mask64In128.getLsbD i = decide (i < 64) := by
  have hm : mask64In128 = (BitVec.allOnes 64).zeroExtend 128 := rfl
  rw [hm]; dsimp only [BitVec.zeroExtend]
  rw [BitVec.getLsbD_setWidth, BitVec.getLsbD_allOnes]
  by_cases hi : i < 64 <;> simp [hi, show i < 64 → i < 128 by omega]

private theorem bv128_lo_mask (hi lo : BitVec 64) :
    ((hi ++ lo : BitVec 128) >>> 0) &&& mask64In128 = lo.zeroExtend 128 := by
  apply BitVec.eq_of_getLsbD_eq; intro i hlt; dsimp only [BitVec.zeroExtend]
  rw [BitVec.getLsbD_and, BitVec.getLsbD_ushiftRight, Nat.zero_add, mask64In128_getLsbD,
      BitVec.getLsbD_setWidth]
  by_cases h64 : i < 64
  · rw [BitVec.getLsbD_append]; simp [hlt, h64]
  · simp [hlt, h64, BitVec.getLsbD_of_ge lo i (by omega)]

private theorem bv128_hi_mask (hi lo : BitVec 64) :
    ((hi ++ lo : BitVec 128) >>> 64) &&& mask64In128 = hi.zeroExtend 128 := by
  apply BitVec.eq_of_getLsbD_eq; intro i hlt; dsimp only [BitVec.zeroExtend]
  rw [BitVec.getLsbD_and, BitVec.getLsbD_ushiftRight, mask64In128_getLsbD, BitVec.getLsbD_setWidth]
  by_cases h64 : i < 64
  · rw [BitVec.getLsbD_append]
    simp [hlt, h64, show ¬ (64 + i < 64) by omega, show 64 + i - 64 = i by omega]
  · simp [hlt, h64, BitVec.getLsbD_of_ge hi i (by omega)]

private theorem bv128_pack_lanes (c0 c1 : BitVec 64) :
    ((0#128 ||| (c0.zeroExtend 128 <<< 0)) ||| (c1.zeroExtend 128 <<< 64)) = c1 ++ c0 := by
  apply BitVec.eq_of_getLsbD_eq; intro i hlt; dsimp only [BitVec.zeroExtend]
  rw [BitVec.getLsbD_or, BitVec.getLsbD_or, BitVec.getLsbD_zero, Bool.false_or,
      BitVec.getLsbD_shiftLeft, BitVec.getLsbD_shiftLeft, BitVec.getLsbD_append]
  by_cases h64 : i < 64
  · simp [hlt, h64]
  · simp [hlt, h64, show i - 64 < 128 by omega, BitVec.getLsbD_of_ge c0 i (by omega)]

private theorem bv128_zext_sub_mask (a b : BitVec 64) :
    (a.zeroExtend 128 - b.zeroExtend 128) &&& mask64In128 = (a - b).zeroExtend 128 := by
  apply BitVec.eq_of_getLsbD_eq; intro i hlt
  have htrunc : (a.zeroExtend 128 - b.zeroExtend 128).truncate 64 = a - b := by
    apply BitVec.eq_of_toNat_eq
    have ha := a.isLt; have hb := b.isLt
    have h2 : (2 ^ 64 : Nat) ≤ 2 ^ 128 := by decide
    have hdvd : (2 ^ 64 : Nat) ∣ 2 ^ 128 := ⟨2 ^ 64, by decide⟩
    dsimp only [BitVec.truncate, BitVec.zeroExtend]
    rw [BitVec.toNat_setWidth, BitVec.toNat_sub, BitVec.toNat_sub,
        BitVec.toNat_setWidth_of_le (by omega), BitVec.toNat_setWidth_of_le (by omega),
        Nat.mod_mod_of_dvd _ hdvd]
    have hadd : (2 ^ 128 - b.toNat + a.toNat) % 2 ^ 64 = (2 ^ 64 - b.toNat + a.toNat) % 2 ^ 64 := by
      have hk : 2 ^ 128 - b.toNat + a.toNat = (2 ^ 64 - b.toNat + a.toNat) + 2 ^ 64 * (2 ^ 64 - 1) := by
        have : (2 ^ 64 : Nat) * (2 ^ 64 - 1) + 2 ^ 64 = 2 ^ 128 := by decide
        omega
      rw [hk, Nat.add_mul_mod_self_left]
    exact hadd
  rw [← htrunc]
  dsimp only [BitVec.zeroExtend, BitVec.truncate]
  rw [BitVec.getLsbD_and, mask64In128_getLsbD, BitVec.getLsbD_setWidth, BitVec.getLsbD_setWidth]
  by_cases h64 : i < 64 <;> simp [hlt, h64]

theorem zipSimdLanes_sub_2d (a1 a0 b1 b0 : BitVec 64) :
    Arm64.zipSimdLanes true 64 (a1 ++ a0) (b1 ++ b0) (fun a b => a - b) =
      (a1 - b1) ++ (a0 - b0) := by
  have hunf : Arm64.zipSimdLanes true 64 (a1 ++ a0) (b1 ++ b0) (fun a b => a - b) =
      ((0#128 ||| (((((a1 ++ a0) >>> 0) &&& mask64In128) -
          (((b1 ++ b0) >>> 0) &&& mask64In128)) &&& mask64In128) <<< 0) |||
        (((((a1 ++ a0) >>> 64) &&& mask64In128) -
          (((b1 ++ b0) >>> 64) &&& mask64In128)) &&& mask64In128) <<< 64) := by
    dsimp only [Arm64.zipSimdLanes]; simp only [Std.Legacy.Range.forIn_eq_forIn_range']; rfl
  rw [hunf, bv128_lo_mask, bv128_lo_mask, bv128_hi_mask, bv128_hi_mask,
      bv128_zext_sub_mask, bv128_zext_sub_mask, bv128_pack_lanes]

private theorem usra51_lane_eq (n d : BitVec 64) :
    (d.zeroExtend 128 + Arm64.intToSimdLane 64
      (Arm64.aslRShr (Arm64.simdLaneUInt 64 (n.zeroExtend 128)) 51 false)) &&& mask64In128 =
    (d + (n >>> 51)).zeroExtend 128 := by
  have hsh : Arm64.intToSimdLane 64
      (Arm64.aslRShr (Arm64.simdLaneUInt 64 (n.zeroExtend 128)) 51 false) =
      (n >>> 51).zeroExtend 128 := by
    have hm_gen : ∀ x : BitVec 64, x.zeroExtend 128 &&& ((1#128 <<< 64) - 1#128) = x.zeroExtend 128 := by
      intro x
      have h := bv128_lo_mask 0#64 x
      rwa [← bv128_zext64 x, BitVec.ushiftRight_zero] at h
    have hm := hm_gen n
    have hm2 : ∀ v : Nat, v < 2 ^ 64 →
        BitVec.ofInt 128 (Int.ofNat v) &&& ((1#128 <<< 64) - 1#128) = BitVec.ofNat 128 v := by
      intro v hv
      have hof : BitVec.ofInt 128 (Int.ofNat v) = (BitVec.ofNat 64 v).zeroExtend 128 := by
        apply BitVec.eq_of_toNat_eq; dsimp only [BitVec.zeroExtend]
        change v % 2 ^ 128 = _
        rw [BitVec.toNat_setWidth_of_le (by omega), BitVec.toNat_ofNat,
            Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt hv]
      have hof2 : (BitVec.ofNat 64 v).zeroExtend 128 = BitVec.ofNat 128 v := by
        apply BitVec.eq_of_toNat_eq; dsimp only [BitVec.zeroExtend]
        rw [BitVec.toNat_setWidth_of_le (by omega), BitVec.toNat_ofNat, BitVec.toNat_ofNat,
            Nat.mod_eq_of_lt hv, Nat.mod_eq_of_lt (by omega)]
      rw [hof, hm_gen (BitVec.ofNat 64 v), hof2]
    have hlt : n.toNat < 2 ^ 64 := n.isLt
    unfold Arm64.simdLaneUInt Arm64.aslRShr Arm64.intToSimdLane
    change BitVec.ofInt 128
        (if (51 == 0) = true then Int.ofNat (n.zeroExtend 128 &&& (1#128 <<< 64 - 1#128)).toNat
         else (Int.ofNat (n.zeroExtend 128 &&& (1#128 <<< 64 - 1#128)).toNat) / Int.ofNat (1 <<< 51)) &&&
        (1#128 <<< 64 - 1#128) = (n >>> 51).zeroExtend 128
    rw [hm, show (51 == 0) = false from rfl]
    simp only [Bool.false_eq_true, ↓reduceIte]
    have hdiv : Int.ofNat (n.zeroExtend 128).toNat / Int.ofNat (1 <<< 51) =
        Int.ofNat (n.toNat / 2 ^ 51) := by
      have hn : (n.zeroExtend 128).toNat = n.toNat := BitVec.toNat_setWidth_of_le (by omega)
      rw [hn]; rfl
    rw [hdiv, hm2 (n.toNat / 2 ^ 51) (by omega)]
    apply BitVec.eq_of_toNat_eq; dsimp only [BitVec.zeroExtend]
    rw [BitVec.toNat_ofNat, BitVec.toNat_setWidth_of_le (by omega), BitVec.toNat_ushiftRight,
        Nat.shiftRight_eq_div_pow, Nat.mod_eq_of_lt (by omega)]
  rw [hsh]
  apply BitVec.eq_of_toNat_eq
  have hd := d.isLt; have hn : (n >>> 51).toNat < 2 ^ 64 := (n >>> 51).isLt
  have hm : mask64In128.toNat = 2 ^ 64 - 1 := by decide
  have hsum : d.toNat + (n >>> 51).toNat < 2 ^ 128 := by
    have : (2 ^ 64 : Nat) + 2 ^ 64 < 2 ^ 128 := by decide
    omega
  dsimp only [BitVec.zeroExtend]
  rw [BitVec.toNat_and, hm, Nat.and_two_pow_sub_one_eq_mod, BitVec.toNat_add,
      BitVec.toNat_setWidth_of_le (by omega), BitVec.toNat_setWidth_of_le (by omega),
      Nat.mod_eq_of_lt hsum, BitVec.toNat_setWidth_of_le (by omega), BitVec.toNat_add]

theorem zipSimdLanes_usra51_2d (n1 n0 d1 d0 : BitVec 64) :
    Arm64.zipSimdLanes true 64 (n1 ++ n0) (d1 ++ d0)
      (fun lane acc => acc + Arm64.intToSimdLane 64
        (Arm64.aslRShr (Arm64.simdLaneUInt 64 lane) 51 false)) =
      (d1 + (n1 >>> 51)) ++ (d0 + (n0 >>> 51)) := by
  have hunf : Arm64.zipSimdLanes true 64 (n1 ++ n0) (d1 ++ d0)
      (fun lane acc => acc + Arm64.intToSimdLane 64
        (Arm64.aslRShr (Arm64.simdLaneUInt 64 lane) 51 false)) =
      ((0#128 ||| (((((d1 ++ d0) >>> 0) &&& mask64In128) +
          Arm64.intToSimdLane 64
            (Arm64.aslRShr (Arm64.simdLaneUInt 64 (((n1 ++ n0) >>> 0) &&& mask64In128)) 51 false)) &&&
            mask64In128) <<< 0) |||
        (((((d1 ++ d0) >>> 64) &&& mask64In128) +
          Arm64.intToSimdLane 64
            (Arm64.aslRShr (Arm64.simdLaneUInt 64 (((n1 ++ n0) >>> 64) &&& mask64In128)) 51 false)) &&&
            mask64In128) <<< 64) := by
    dsimp only [Arm64.zipSimdLanes]; simp only [Std.Legacy.Range.forIn_eq_forIn_range']; rfl
  rw [hunf, bv128_lo_mask, bv128_lo_mask, bv128_hi_mask, bv128_hi_mask,
      usra51_lane_eq, usra51_lane_eq, bv128_pack_lanes]

@[simp] theorem dup_2d_const (x : BitVec 64) :
    Arm64.mapSimdLanes true 64 0#128 (fun _ => x.zeroExtend 128 &&& mask64In128) = x ++ x := by
  have hunf : Arm64.mapSimdLanes true 64 0#128 (fun _ => x.zeroExtend 128 &&& mask64In128) =
      ((0#128 ||| (((x.zeroExtend 128 &&& mask64In128) &&& mask64In128) <<< 0)) |||
        (((x.zeroExtend 128 &&& mask64In128) &&& mask64In128) <<< 64)) := by
    dsimp only [Arm64.mapSimdLanes]; simp only [Std.Legacy.Range.forIn_eq_forIn_range']; rfl
  have hm : x.zeroExtend 128 &&& mask64In128 = x.zeroExtend 128 := by
    have h := bv128_lo_mask 0#64 x
    rwa [show (0#64 ++ x : BitVec 128) >>> 0 = 0#64 ++ x from BitVec.ushiftRight_zero _,
         ← bv128_zext64 x] at h
  rw [hunf, hm, hm, bv128_pack_lanes]

/-! ## 4. Stack, Table, & Output `ptsTo` Decomposition Lemmas -/

theorem ptsTo_affineNiels51Bytes_3 (ptr : BitVec 64) (dq : Dfrac) (n : AffineNiels51) :
    ptsTo ptr dq (affineNiels51Bytes n) =
      (ptsTo ptr dq (fe51Bytes n.y_plus_x) ∗
       ptsTo (ptr + 40#64) dq (fe51Bytes n.y_minus_x) ∗
       ptsTo (ptr + 80#64) dq (fe51Bytes n.xy2d)) := by
  dsimp only [affineNiels51Bytes]; simp only [List.append_assoc]
  rw [AtomSep.ptsTo_append (by simp), AtomSep.ptsTo_append (by simp)]
  simp only [Field51Base.length_fe51Bytes, BitVec.add_assoc]; rfl

theorem ptsTo_projNiels51Bytes_4 (ptr : BitVec 64) (dq : Dfrac) (n : ProjNiels51) :
    ptsTo ptr dq (projNiels51Bytes n) =
      (ptsTo ptr dq (fe51Bytes n.Y_plus_X) ∗
       ptsTo (ptr + 40#64) dq (fe51Bytes n.Y_minus_X) ∗
       ptsTo (ptr + 80#64) dq (fe51Bytes n.Z) ∗
       ptsTo (ptr + 120#64) dq (fe51Bytes n.T2d)) := by
  dsimp only [projNiels51Bytes]; simp only [List.append_assoc]
  rw [AtomSep.ptsTo_append (by simp), AtomSep.ptsTo_append (by simp), AtomSep.ptsTo_append (by simp)]
  simp only [Field51Base.length_fe51Bytes, BitVec.add_assoc]; rfl

theorem ptsTo_affineNiels51Bytes_select (ptr : BitVec 64) (dq : Dfrac) (n : AffineNiels51) :
    ptsTo ptr dq (affineNiels51Bytes n) =
      (ptsTo ptr dq (Arm64.leBytes128 (n.y_plus_x.l1 ++ n.y_plus_x.l0) ++
          Arm64.leBytes128 (n.y_plus_x.l3 ++ n.y_plus_x.l2)) ∗
       ptsTo (ptr + 32#64) dq (Arm64.leBytes64 n.y_plus_x.l4) ∗
       ptsTo (ptr + 40#64) dq (Arm64.leBytes64 n.y_minus_x.l0) ∗
       ptsTo (ptr + 48#64) dq (Arm64.leBytes128 (n.y_minus_x.l2 ++ n.y_minus_x.l1) ++
          Arm64.leBytes128 (n.y_minus_x.l4 ++ n.y_minus_x.l3)) ∗
       ptsTo (ptr + 80#64) dq (Arm64.leBytes64 n.xy2d.l0) ∗
       ptsTo (ptr + 88#64) dq (Arm64.leBytes128 (n.xy2d.l2 ++ n.xy2d.l1)) ∗
       ptsTo (ptr + 104#64) dq (Arm64.leBytes128 (n.xy2d.l4 ++ n.xy2d.l3))) := by
  rw [ptsTo_affineNiels51Bytes_3]
  simp only [leBytes128_append64]
  have hlen8 : ∀ v : BitVec 64, (Arm64.leBytes64 v).length = 8 := AtomSep.length_leBytes64
  have hf1 (p : BitVec 64) (fe : Fe51) :
      ptsTo p dq (fe51Bytes fe) =
        (ptsTo p dq ((Arm64.leBytes64 fe.l0 ++ Arm64.leBytes64 fe.l1) ++
            (Arm64.leBytes64 fe.l2 ++ Arm64.leBytes64 fe.l3)) ∗
         ptsTo (p + 32#64) dq (Arm64.leBytes64 fe.l4)) := by
    have hg : fe51Bytes fe =
        ((Arm64.leBytes64 fe.l0 ++ Arm64.leBytes64 fe.l1) ++
          (Arm64.leBytes64 fe.l2 ++ Arm64.leBytes64 fe.l3)) ++ Arm64.leBytes64 fe.l4 := by
      simp [fe51Bytes, List.append_assoc]
    rw [hg, AtomSep.ptsTo_append (by simp [hlen8])]
    have hl : ((Arm64.leBytes64 fe.l0 ++ Arm64.leBytes64 fe.l1) ++
        (Arm64.leBytes64 fe.l2 ++ Arm64.leBytes64 fe.l3)).length = 32 := by simp [hlen8]
    rw [hl]
  have hf2 (p : BitVec 64) (fe : Fe51) :
      ptsTo p dq (fe51Bytes fe) =
        (ptsTo p dq (Arm64.leBytes64 fe.l0) ∗
         ptsTo (p + 8#64) dq ((Arm64.leBytes64 fe.l1 ++ Arm64.leBytes64 fe.l2) ++
            (Arm64.leBytes64 fe.l3 ++ Arm64.leBytes64 fe.l4))) := by
    have hg : fe51Bytes fe = Arm64.leBytes64 fe.l0 ++
        ((Arm64.leBytes64 fe.l1 ++ Arm64.leBytes64 fe.l2) ++
          (Arm64.leBytes64 fe.l3 ++ Arm64.leBytes64 fe.l4)) := by
      simp [fe51Bytes, List.append_assoc]
    rw [hg, AtomSep.ptsTo_append (by simp [hlen8]), hlen8]
  have hf3 (p : BitVec 64) (fe : Fe51) :
      ptsTo p dq (fe51Bytes fe) =
        (ptsTo p dq (Arm64.leBytes64 fe.l0) ∗
         ptsTo (p + 8#64) dq (Arm64.leBytes64 fe.l1 ++ Arm64.leBytes64 fe.l2) ∗
         ptsTo (p + 24#64) dq (Arm64.leBytes64 fe.l3 ++ Arm64.leBytes64 fe.l4)) := by
    rw [hf2 p fe, AtomSep.ptsTo_append (by simp [hlen8])]
    have hl : (Arm64.leBytes64 fe.l1 ++ Arm64.leBytes64 fe.l2).length = 16 := by simp [hlen8]
    rw [hl]; simp only [BitVec.add_assoc]; rfl
  rw [hf1 ptr, hf2 (ptr + 40#64), hf3 (ptr + 80#64)]
  simp only [AtomSep.sepConj_assoc, BitVec.add_assoc]; rfl

theorem ptsTo_projNiels51Bytes_select (ptr : BitVec 64) (dq : Dfrac) (n : ProjNiels51) :
    ptsTo ptr dq (projNiels51Bytes n) =
      (ptsTo ptr dq (Arm64.leBytes128 (n.Y_plus_X.l1 ++ n.Y_plus_X.l0) ++
          Arm64.leBytes128 (n.Y_plus_X.l3 ++ n.Y_plus_X.l2)) ∗
       ptsTo (ptr + 32#64) dq (Arm64.leBytes64 n.Y_plus_X.l4) ∗
       ptsTo (ptr + 40#64) dq (Arm64.leBytes64 n.Y_minus_X.l0) ∗
       ptsTo (ptr + 48#64) dq (Arm64.leBytes128 (n.Y_minus_X.l2 ++ n.Y_minus_X.l1) ++
          Arm64.leBytes128 (n.Y_minus_X.l4 ++ n.Y_minus_X.l3)) ∗
       ptsTo (ptr + 80#64) dq (Arm64.leBytes128 (n.Z.l1 ++ n.Z.l0) ++
          Arm64.leBytes128 (n.Z.l3 ++ n.Z.l2)) ∗
       ptsTo (ptr + 112#64) dq (Arm64.leBytes64 n.Z.l4 ++ Arm64.leBytes64 n.T2d.l0) ∗
       ptsTo (ptr + 128#64) dq (Arm64.leBytes128 (n.T2d.l2 ++ n.T2d.l1) ++
          Arm64.leBytes128 (n.T2d.l4 ++ n.T2d.l3))) := by
  rw [ptsTo_projNiels51Bytes_4]
  simp only [leBytes128_append64]
  have hlen8 : ∀ v : BitVec 64, (Arm64.leBytes64 v).length = 8 := AtomSep.length_leBytes64
  have hf1 (p : BitVec 64) (fe : Fe51) :
      ptsTo p dq (fe51Bytes fe) =
        (ptsTo p dq ((Arm64.leBytes64 fe.l0 ++ Arm64.leBytes64 fe.l1) ++
            (Arm64.leBytes64 fe.l2 ++ Arm64.leBytes64 fe.l3)) ∗
         ptsTo (p + 32#64) dq (Arm64.leBytes64 fe.l4)) := by
    have hg : fe51Bytes fe =
        ((Arm64.leBytes64 fe.l0 ++ Arm64.leBytes64 fe.l1) ++
          (Arm64.leBytes64 fe.l2 ++ Arm64.leBytes64 fe.l3)) ++ Arm64.leBytes64 fe.l4 := by
      simp [fe51Bytes, List.append_assoc]
    rw [hg, AtomSep.ptsTo_append (by simp [hlen8])]
    have hl : ((Arm64.leBytes64 fe.l0 ++ Arm64.leBytes64 fe.l1) ++
        (Arm64.leBytes64 fe.l2 ++ Arm64.leBytes64 fe.l3)).length = 32 := by simp [hlen8]
    rw [hl]
  have hf2 (p : BitVec 64) (fe : Fe51) :
      ptsTo p dq (fe51Bytes fe) =
        (ptsTo p dq (Arm64.leBytes64 fe.l0) ∗
         ptsTo (p + 8#64) dq ((Arm64.leBytes64 fe.l1 ++ Arm64.leBytes64 fe.l2) ++
            (Arm64.leBytes64 fe.l3 ++ Arm64.leBytes64 fe.l4))) := by
    have hg : fe51Bytes fe = Arm64.leBytes64 fe.l0 ++
        ((Arm64.leBytes64 fe.l1 ++ Arm64.leBytes64 fe.l2) ++
          (Arm64.leBytes64 fe.l3 ++ Arm64.leBytes64 fe.l4)) := by
      simp [fe51Bytes, List.append_assoc]
    rw [hg, AtomSep.ptsTo_append (by simp [hlen8]), hlen8]
  rw [hf1 ptr, hf2 (ptr + 40#64), hf1 (ptr + 80#64), hf2 (ptr + 120#64)]
  have o48 : ptr + 40#64 + 8#64 = ptr + 48#64 := by rw [BitVec.add_assoc]; rfl
  have o112 : ptr + 80#64 + 32#64 = ptr + 112#64 := by rw [BitVec.add_assoc]; rfl
  have o128 : ptr + 120#64 + 8#64 = ptr + 128#64 := by rw [BitVec.add_assoc]; rfl
  rw [o48, o112, o128]
  simp only [AtomSep.sepConj_assoc]
  have hmrg :
      (ptsTo (ptr + 112#64) dq (Arm64.leBytes64 n.Z.l4) ∗
       ptsTo (ptr + 120#64) dq (Arm64.leBytes64 n.T2d.l0)) =
      ptsTo (ptr + 112#64) dq (Arm64.leBytes64 n.Z.l4 ++ Arm64.leBytes64 n.T2d.l0) := by
    rw [AtomSep.ptsTo_append (by simp [hlen8]), hlen8]; simp only [BitVec.add_assoc]; rfl
  rw [← AtomSep.sepConj_assoc (ptsTo (ptr + 112#64) dq _), hmrg]

theorem ptsToUninit_120_select (ptr : BitVec 64) :
    ptsToUninit ptr 120 =
      (ptsToUninit ptr 32 ∗ ptsToUninit (ptr + 32#64) 8 ∗ ptsToUninit (ptr + 40#64) 8 ∗
       ptsToUninit (ptr + 48#64) 32 ∗ ptsToUninit (ptr + 80#64) 8 ∗
       ptsToUninit (ptr + 88#64) 16 ∗ ptsToUninit (ptr + 104#64) 16) := by
  have u := @AtomSep.ptsToUninit_add ptr
  rw [u (by decide : 104 + 16 ≤ _), u (by decide : 88 + 16 ≤ _), u (by decide : 80 + 8 ≤ _),
      u (by decide : 48 + 32 ≤ _), u (by decide : 40 + 8 ≤ _), u (by decide : 32 + 8 ≤ _)]
  simp only [AtomSep.sepConj_assoc]

theorem ptsToUninit_160_select (ptr : BitVec 64) :
    ptsToUninit ptr 160 =
      (ptsToUninit ptr 32 ∗ ptsToUninit (ptr + 32#64) 8 ∗ ptsToUninit (ptr + 40#64) 8 ∗
       ptsToUninit (ptr + 48#64) 32 ∗ ptsToUninit (ptr + 80#64) 32 ∗
       ptsToUninit (ptr + 112#64) 16 ∗ ptsToUninit (ptr + 128#64) 32) := by
  have u := @AtomSep.ptsToUninit_add ptr
  rw [u (by decide : 128 + 32 ≤ _), u (by decide : 112 + 16 ≤ _), u (by decide : 80 + 32 ≤ _),
      u (by decide : 48 + 32 ≤ _), u (by decide : 40 + 8 ≤ _), u (by decide : 32 + 8 ≤ _)]
  simp only [AtomSep.sepConj_assoc]

theorem ptsToUninit_208_split (ptr : BitVec 64) :
    ptsToUninit ptr 208 =
      (ptsToUninit ptr 16 ∗ ptsToUninit (ptr + 16#64) 16 ∗ ptsToUninit (ptr + 32#64) 16 ∗
       ptsToUninit (ptr + 48#64) 16 ∗ ptsToUninit (ptr + 64#64) 16 ∗ ptsToUninit (ptr + 80#64) 16 ∗
       ptsToUninit (ptr + 96#64) 16 ∗ ptsToUninit (ptr + 112#64) 16 ∗ ptsToUninit (ptr + 128#64) 16 ∗
       ptsToUninit (ptr + 144#64) 16 ∗ ptsToUninit (ptr + 160#64) 16 ∗
       ptsToUninit (ptr + 176#64) 16 ∗ ptsToUninit (ptr + 192#64) 16) := by
  have u := @AtomSep.ptsToUninit_add ptr
  rw [u (by decide : 192 + 16 ≤ _), u (by decide : 176 + 16 ≤ _), u (by decide : 160 + 16 ≤ _),
      u (by decide : 144 + 16 ≤ _), u (by decide : 128 + 16 ≤ _), u (by decide : 112 + 16 ≤ _),
      u (by decide : 96 + 16 ≤ _), u (by decide : 80 + 16 ≤ _), u (by decide : 64 + 16 ≤ _),
      u (by decide : 48 + 16 ≤ _), u (by decide : 32 + 16 ≤ _), u (by decide : 16 + 16 ≤ _)]
  simp only [AtomSep.sepConj_assoc]

theorem ptsToUninit_256_split (ptr : BitVec 64) :
    ptsToUninit ptr 256 =
      (ptsToUninit ptr 16 ∗ ptsToUninit (ptr + 16#64) 16 ∗ ptsToUninit (ptr + 32#64) 16 ∗
       ptsToUninit (ptr + 48#64) 16 ∗ ptsToUninit (ptr + 64#64) 16 ∗ ptsToUninit (ptr + 80#64) 16 ∗
       ptsToUninit (ptr + 96#64) 16 ∗ ptsToUninit (ptr + 112#64) 16 ∗ ptsToUninit (ptr + 128#64) 16 ∗
       ptsToUninit (ptr + 144#64) 16 ∗ ptsToUninit (ptr + 160#64) 16 ∗
       ptsToUninit (ptr + 176#64) 8 ∗ ptsToUninit (ptr + 184#64) 8 ∗
       ptsToUninit (ptr + 192#64) 16 ∗ ptsToUninit (ptr + 208#64) 16 ∗
       ptsToUninit (ptr + 224#64) 16 ∗ ptsToUninit (ptr + 240#64) 16) := by
  have u := @AtomSep.ptsToUninit_add ptr
  rw [u (by decide : 240 + 16 ≤ _), u (by decide : 224 + 16 ≤ _), u (by decide : 208 + 16 ≤ _),
      u (by decide : 192 + 16 ≤ _), u (by decide : 184 + 8 ≤ _), u (by decide : 176 + 8 ≤ _),
      u (by decide : 160 + 16 ≤ _), u (by decide : 144 + 16 ≤ _), u (by decide : 128 + 16 ≤ _),
      u (by decide : 112 + 16 ≤ _), u (by decide : 96 + 16 ≤ _), u (by decide : 80 + 16 ≤ _),
      u (by decide : 64 + 16 ≤ _), u (by decide : 48 + 16 ≤ _), u (by decide : 32 + 16 ≤ _),
      u (by decide : 16 + 16 ≤ _)]
  simp only [AtomSep.sepConj_assoc]

end LibsignalBinary.Proofs.Crypto.Curve25519.EdwardsTablesSelectMath
