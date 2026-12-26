/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import ProofLib.Arm64.ABI.V2
public import VerifiedLibraries.Musl.Proofs.Pure.F128
public import VerifiedLibraries.Musl.Proofs.F128.Atoms
public import VerifiedLibraries.Musl.Proofs.AtomTemplate

import ProofLib.Arm64.V5
import ProofLib.Arm64.ABI.DeriveFnSpecs
import ProofLib.Arm64.ABI.FrameAuto
import ProofLib.Arm64.Object.PlacementTransport
import ProofLib.Arm64.Sep.Tactics
import VerifiedLibraries.Musl.Generated.F128Cmptf2V4
import VerifiedLibraries.Musl.Generated.F128Getf2V4

/-!
# IEEE-754 `binary128` Comparisons (`VerifiedLibraries.Musl.Proofs.F128.Cmp`)

Unrestricted IEEE-754 quadruple-precision (`binary128` / `long double`) proofs for the two
`compiler_rt` comparison templates (each `60` insns, `10` `.rodata` relocations to the four
shared `cst8` tables, verified with ProofLib V5):
- `__cmptf2` (`cmptf2CanonAtom`, also aliased by `__eqtf2`, `__netf2`, `__lttf2`, `__letf2`)
- `__getf2` (`getf2CanonAtom`, also aliased by `__gttf2`)
-/

set_option autoImplicit false

namespace VerifiedLibraries.Musl.F128

open AsmCore AsmCore.Process AtomSep AtomSep.ObjLink AtomSep.ABI.V2
open ProofLib.V4 ProofLib.Core.V5 ProofLib.Arm64.V4 ProofLib.Arm64.V5
open VerifiedLibraries.Musl VerifiedLibraries.Musl.Pure

/-! ## Public `AbiSpec` Contracts, `.rodata` Bundle & Frame Instances -/

public section

/-- Bundle of the four 8-byte `.rodata` constant atoms referenced by `__cmptf2` and `__getf2`. -/
structure F128CmpRodataBundle where
  cst8ZeroZero : ObjDataAtom
  cst8ZeroOne : ObjDataAtom
  cst8NegOneOne : ObjDataAtom
  cst8OneOne : ObjDataAtom

/-- Canonical `.rodata` bundle using the four canonical `cst8*CanonAtom` definitions. -/
@[expose] def F128CmpRodataBundle.canon : F128CmpRodataBundle where
  cst8ZeroZero := cst8ZeroZeroCanonAtom
  cst8ZeroOne := cst8ZeroOneCanonAtom
  cst8NegOneOne := cst8NegOneOneCanonAtom
  cst8OneOne := cst8OneOneCanonAtom

/-- Atom-ID remapping from canonical `(codeCanonId, cst8*CanonId)` to caller IDs. -/
@[expose] def F128CmpRodataBundle.idMap (b : F128CmpRodataBundle)
    (codeCanonId codeId : AtomId) (id : AtomId) : AtomId :=
  if id == codeCanonId then codeId
  else if id == cst8ZeroZeroCanonId then b.cst8ZeroZero.id
  else if id == cst8ZeroOneCanonId then b.cst8ZeroOne.id
  else if id == cst8NegOneOneCanonId then b.cst8NegOneOne.id
  else if id == cst8OneOneCanonId then b.cst8OneOne.id
  else id

/-- Decidable template check for the four `.rodata` atoms under `idMap`. -/
@[expose] def F128CmpRodataBundle.matchesRodata (b : F128CmpRodataBundle)
    (idMap : AtomId → AtomId) : Bool :=
  matchesRODataAtomTemplate idMap cst8ZeroZeroCanonAtom b.cst8ZeroZero &&
  matchesRODataAtomTemplate idMap cst8ZeroOneCanonAtom b.cst8ZeroOne &&
  matchesRODataAtomTemplate idMap cst8NegOneOneCanonAtom b.cst8NegOneOne &&
  matchesRODataAtomTemplate idMap cst8OneOneCanonAtom b.cst8OneOne

/-- Combined decidable template check for a caller `__cmptf2` (or `__eqtf2`/`__netf2`/`__lttf2`/`__letf2`)
    code atom together with its four `.rodata` atoms. -/
@[expose] def F128CmpRodataBundle.matchesCmptf2 (b : F128CmpRodataBundle)
    (atom : CodeAtom) : Bool :=
  let idMap := b.idMap cmptf2CanonId atom.id
  matchesCodeAtomTemplate idMap cmptf2CanonAtom atom && b.matchesRodata idMap

/-- Combined decidable template check for a caller `__getf2` (or `__gttf2`) code atom
    together with its four `.rodata` atoms. -/
@[expose] def F128CmpRodataBundle.matchesGetf2 (b : F128CmpRodataBundle)
    (atom : CodeAtom) : Bool :=
  let idMap := b.idMap getf2CanonId atom.id
  matchesCodeAtomTemplate idMap getf2CanonAtom atom && b.matchesRodata idMap

/-- Separation-logic assertion that all four `cst8` `.rodata` atoms are loaded under `pl`. -/
@[expose] def F128CmpRodataBundle.loaded (b : F128CmpRodataBundle) (pl : LinkPlacement) : SepProp :=
  RODataAtomLoaded b.cst8ZeroZero pl ∗
  RODataAtomLoaded b.cst8ZeroOne pl ∗
  RODataAtomLoaded b.cst8NegOneOne pl ∗
  RODataAtomLoaded b.cst8OneOne pl

instance instSepPersistentF128CmpRodataBundleLoaded (b : F128CmpRodataBundle) (pl : LinkPlacement) :
    SepPersistent (b.loaded pl) := by
  dsimp only [F128CmpRodataBundle.loaded]
  infer_instance

/-- Unrestricted IEEE-754 `binary128` specification for `__cmptf2`
    (also `__eqtf2`, `__netf2`, `__lttf2`, `__letf2`):
    returns `(f128CmpLe q0 q1).zeroExtend 64` in `x0`
    (`1` on NaN, `0` if equal including `±0`, `0xffffffff` if `a < b`, `1` if `a > b`). -/
@[expose] def cmptf2Spec : AbiSpec where
  stackNeed := 48
  pre _ := emp
  post rb rb' := ⌜rb'.x0 = (f128CmpLe rb.simd.v0 rb.simd.v1).zeroExtend 64⌝

/-- Unrestricted IEEE-754 `binary128` specification for `__getf2` (also `__gttf2`):
    returns `(f128CmpGe q0 q1).zeroExtend 64` in `x0`
    (`0xffffffff` on NaN, `0` if equal including `±0`, `0xffffffff` if `a < b`, `1` if `a > b`). -/
@[expose] def getf2Spec : AbiSpec where
  stackNeed := 48
  pre _ := emp
  post rb rb' := ⌜rb'.x0 = (f128CmpGe rb.simd.v0 rb.simd.v1).zeroExtend 64⌝

#derive_abi_frames cmptf2Spec
#derive_abi_frames getf2Spec

end

/-! ## Shared Pure Bitvector & Separation-Logic Helpers -/

private def cmpRodataPtsTo (pl : LinkPlacement) : SepProp :=
  ptsTo (pl.atomAddr cst8ZeroZeroCanonId) .discarded cst8ZeroZeroCanonAtom.bytes ∗
  ptsTo (pl.atomAddr cst8ZeroOneCanonId) .discarded cst8ZeroOneCanonAtom.bytes ∗
  ptsTo (pl.atomAddr cst8NegOneOneCanonId) .discarded cst8NegOneOneCanonAtom.bytes ∗
  ptsTo (pl.atomAddr cst8OneOneCanonId) .discarded cst8OneOneCanonAtom.bytes

private theorem cmpRodata_loaded_to_ptsTo (pl : LinkPlacement) :
    F128CmpRodataBundle.canon.loaded pl ⊢ cmpRodataPtsTo pl := by
  dsimp only [F128CmpRodataBundle.loaded, F128CmpRodataBundle.canon, cmpRodataPtsTo]
  have h1 : RODataAtomLoaded cst8ZeroZeroCanonAtom pl ⊢
      ptsTo (pl.atomAddr cst8ZeroZeroCanonId) .discarded cst8ZeroZeroCanonAtom.bytes := by
    simpa [cst8ZeroZeroCanonAtom] using
      RODataAtomLoaded.to_ptsTo_slice (atom := cst8ZeroZeroCanonAtom) (pl := pl) (off := 0) (len := 8)
  have h2 : RODataAtomLoaded cst8ZeroOneCanonAtom pl ⊢
      ptsTo (pl.atomAddr cst8ZeroOneCanonId) .discarded cst8ZeroOneCanonAtom.bytes := by
    simpa [cst8ZeroOneCanonAtom] using
      RODataAtomLoaded.to_ptsTo_slice (atom := cst8ZeroOneCanonAtom) (pl := pl) (off := 0) (len := 8)
  have h3 : RODataAtomLoaded cst8NegOneOneCanonAtom pl ⊢
      ptsTo (pl.atomAddr cst8NegOneOneCanonId) .discarded cst8NegOneOneCanonAtom.bytes := by
    simpa [cst8NegOneOneCanonAtom] using
      RODataAtomLoaded.to_ptsTo_slice (atom := cst8NegOneOneCanonAtom) (pl := pl) (off := 0) (len := 8)
  have h4 : RODataAtomLoaded cst8OneOneCanonAtom pl ⊢
      ptsTo (pl.atomAddr cst8OneOneCanonId) .discarded cst8OneOneCanonAtom.bytes := by
    simpa [cst8OneOneCanonAtom] using
      RODataAtomLoaded.to_ptsTo_slice (atom := cst8OneOneCanonAtom) (pl := pl) (off := 0) (len := 8)
  ipm enter as [a1, a2, a3, a4]
  ipm have p1 consuming a1 by h1
  ipm have p2 consuming a2 by h2
  ipm have p3 consuming a3 by h3
  ipm have p4 consuming a4 by h4
  ipm frame!

private theorem cmpRodata_loaded_of_matches {b : F128CmpRodataBundle}
    {idMap : AtomId → AtomId} {pl : LinkPlacement}
    (hMatch : b.matchesRodata idMap = true) :
    b.loaded pl ⊢ F128CmpRodataBundle.canon.loaded (remapAtomPlacement idMap pl) := by
  dsimp only [F128CmpRodataBundle.matchesRodata] at hMatch
  simp only [Bool.and_eq_true] at hMatch
  rcases hMatch with ⟨⟨⟨hm0, hm1⟩, hm2⟩, hm3⟩
  dsimp only [F128CmpRodataBundle.loaded, F128CmpRodataBundle.canon]
  ipm enter as [a0, a1, a2, a3]
  ipm have c0 consuming a0 by roDataAtomLoaded_of_matchesRODataAtomTemplate hm0
  ipm have c1 consuming a1 by roDataAtomLoaded_of_matchesRODataAtomTemplate hm1
  ipm have c2 consuming a2 by roDataAtomLoaded_of_matchesRODataAtomTemplate hm2
  ipm have c3 consuming a3 by roDataAtomLoaded_of_matchesRODataAtomTemplate hm3
  ipm frame!

private def cmpSymAddr (pl : LinkPlacement) : SymId → BitVec 64
  | 0 => pl.atomAddr cst8ZeroZeroCanonId
  | 1 => pl.atomAddr cst8ZeroOneCanonId
  | 2 => pl.atomAddr cst8NegOneOneCanonId
  | 3 => pl.atomAddr cst8OneOneCanonId
  | _ => 0#64

private theorem decodeLE_w64_leBytes128_0 (x : BitVec 128) :
    Val.decodeLE .w64 (((leBytes128 x).drop 0).take MemW.w64.bytes) =
      .int .w64 (x.extractLsb' 0 64) := by
  simp only [Val.decodeLE, MemW.bytes, leBytes128, List.drop_zero,
    List.take_left' (leBytes64_len _)]
  simp [word64OfBytesLE_leBytes64]

private theorem decodeLE_w64_leBytes128_8 (x : BitVec 128) :
    Val.decodeLE .w64 (((leBytes128 x).drop 8).take MemW.w64.bytes) =
      .int .w64 (x.extractLsb' 64 64) := by
  simp only [Val.decodeLE, MemW.bytes, leBytes128,
    List.drop_left' (leBytes64_len _), List.take_of_length_le (Nat.le_of_eq (leBytes64_len _))]
  simp [word64OfBytesLE_leBytes64]

private theorem evalSbbBorrow_isNaN (x : BitVec 128) :
    evalSbbBorrow .w64 0x7fff000000000000#64 (x.extractLsb' 64 64 &&& 0x7fffffffffffffff#64)
      ((0#64).ult (x.extractLsb' 0 64)) = f128IsNaN x := by
  simp only [evalSbbBorrow, f128IsNaN, f128Exp, f128Mant, BitVec.ult]
  have hLo : (x.extractLsb' 0 64).toNat = x.toNat % 2 ^ 64 := by
    simp [BitVec.extractLsb']
  have hHi : (x.extractLsb' 64 64).toNat = x.toNat / 2 ^ 64 := by
    have hx := x.isLt
    simp only [BitVec.extractLsb', BitVec.toNat_ofNat]
    omega
  have hAbsHi : (x.extractLsb' 64 64 &&& 0x7fffffffffffffff#64).toNat =
      (x.toNat / 2 ^ 64) % 2 ^ 63 := by
    have hmask : (0x7fffffffffffffff#64).toNat = 2 ^ 63 - 1 := by decide
    rw [BitVec.toNat_and, hmask, Nat.and_two_pow_sub_one_eq_mod, hHi]
  have hExp : (x.extractLsb' 112 15).toNat = ((x.toNat / 2 ^ 64) % 2 ^ 63) / 2 ^ 48 := by
    simp only [BitVec.extractLsb', BitVec.toNat_ofNat]
    have hx : x.toNat < 2 ^ 128 := x.isLt
    omega
  have hMant : (x.extractLsb' 0 112).toNat =
      (((x.toNat / 2 ^ 64) % 2 ^ 63) % 2 ^ 48) * 2 ^ 64 + x.toNat % 2 ^ 64 := by
    simp only [BitVec.extractLsb', BitVec.toNat_ofNat]
    have hx : x.toNat < 2 ^ 128 := x.isLt
    omega
  have hExpEq : (x.extractLsb' 112 15 == 0x7fff#15) =
      decide (((x.toNat / 2 ^ 64) % 2 ^ 63) / 2 ^ 48 = 0x7fff) := by
    apply Bool.eq_iff_iff.mpr
    simp only [beq_iff_eq, decide_eq_true_eq]
    constructor
    · intro h; rw [← hExp, h]; rfl
    · intro h; apply BitVec.eq_of_toNat_eq; rw [hExp]; exact h
  have hMantNe : (x.extractLsb' 0 112 != 0#112) =
      decide ((((x.toNat / 2 ^ 64) % 2 ^ 63) % 2 ^ 48) * 2 ^ 64 + x.toNat % 2 ^ 64 ≠ 0) := by
    apply Bool.eq_iff_iff.mpr
    simp only [bne_iff_ne, decide_eq_true_eq, ne_eq]
    constructor
    · intro h hm; apply h; apply BitVec.eq_of_toNat_eq; rw [hMant]; exact hm
    · intro hm h; apply hm; rw [← hMant, h]; rfl
  have hC : (0x7fff000000000000#64 : BitVec 64).toNat = 0x7fff * 2 ^ 48 := by decide
  have h0_toNat : (0#64 : BitVec 64).toNat = 0 := rfl
  simp only [hLo, hAbsHi, hExpEq, hMantNe, hC, h0_toNat]
  have hBound : (x.toNat / 2 ^ 64) % 2 ^ 63 < 2 ^ 63 := Nat.mod_lt _ (Nat.two_pow_pos 63)
  apply Bool.eq_iff_iff.mpr
  simp only [decide_eq_true_eq, Bool.and_eq_true]
  by_cases h0 : 0 < x.toNat % 2 ^ 64 <;> simp [h0] <;> omega

private theorem bv64_or_eq_zero_iff (a b : BitVec 64) :
    (a ||| b = 0#64) ↔ (a = 0#64 ∧ b = 0#64) := by
  constructor
  · intro h
    constructor
    · apply BitVec.eq_of_getLsbD_eq; intro i hi
      have hb := congrArg (fun v => v.getLsbD i) h
      simp only [BitVec.getLsbD_or, BitVec.getLsbD_zero] at hb ⊢
      exact (Bool.or_eq_false_iff.mp hb).1
    · apply BitVec.eq_of_getLsbD_eq; intro i hi
      have hb := congrArg (fun v => v.getLsbD i) h
      simp only [BitVec.getLsbD_or, BitVec.getLsbD_zero] at hb ⊢
      exact (Bool.or_eq_false_iff.mp hb).2
  · intro ⟨ha, hb⟩; rw [ha, hb]; rfl

private theorem f128IsZero_iff_parts (x : BitVec 128) :
    f128IsZero x = true ↔
      (x.extractLsb' 0 64 = 0#64 ∧ (x.extractLsb' 64 64 &&& 0x7fffffffffffffff#64) = 0#64) := by
  have hx := x.isLt
  have hmask64 : (0x7fffffffffffffff#64 : BitVec 64).toNat = 2 ^ 63 - 1 := by decide
  have hmask128 : (0x7fffffffffffffffffffffffffffffff#128 : BitVec 128).toNat = 2 ^ 127 - 1 := by decide
  simp only [f128IsZero, f128Abs, beq_iff_eq]
  constructor
  · intro h
    have hn : x.toNat % 2 ^ 127 = 0 := by
      have := congrArg BitVec.toNat h
      rw [BitVec.toNat_and, hmask128, Nat.and_two_pow_sub_one_eq_mod] at this
      exact this
    constructor
    · apply BitVec.eq_of_toNat_eq; simp only [BitVec.extractLsb', BitVec.toNat_ofNat]; omega
    · apply BitVec.eq_of_toNat_eq
      simp only [BitVec.toNat_and, hmask64, Nat.and_two_pow_sub_one_eq_mod, BitVec.extractLsb',
        BitVec.toNat_ofNat]
      omega
  · intro ⟨hlo, hhi⟩
    have hloN : x.toNat % 2 ^ 64 = 0 := by
      have := congrArg BitVec.toNat hlo; simpa [BitVec.extractLsb'] using this
    have hhiN : (x.toNat / 2 ^ 64) % 2 ^ 63 = 0 := by
      have := congrArg BitVec.toNat hhi
      simp only [BitVec.toNat_and, hmask64, Nat.and_two_pow_sub_one_eq_mod, BitVec.extractLsb',
        BitVec.toNat_ofNat] at this
      omega
    apply BitVec.eq_of_toNat_eq
    simp only [BitVec.toNat_and, hmask128, Nat.and_two_pow_sub_one_eq_mod, BitVec.toNat_ofNat]
    omega

private theorem cmp_bothZero_eq (x y : BitVec 128) :
    ((y.extractLsb' 0 64 ||| x.extractLsb' 0 64 |||
      (y.extractLsb' 64 64 &&& 0x7fffffffffffffff#64 |||
        x.extractLsb' 64 64 &&& 0x7fffffffffffffff#64)) == 0#64) =
      (f128IsZero x && f128IsZero y) := by
  apply Bool.eq_iff_iff.mpr
  simp only [beq_iff_eq, Bool.and_eq_true, bv64_or_eq_zero_iff, f128IsZero_iff_parts]
  constructor
  · intro ⟨⟨h1, h2⟩, ⟨h3, h4⟩⟩; exact ⟨⟨h2, h4⟩, ⟨h1, h3⟩⟩
  · intro ⟨⟨h2, h4⟩, ⟨h1, h3⟩⟩; exact ⟨⟨h1, h2⟩, ⟨h3, h4⟩⟩

private theorem cmp_bothNeg_eq (x y : BitVec 128) :
    (y.extractLsb' 64 64 &&& x.extractLsb' 64 64).slt 0#64 = (f128Sign x && f128Sign y) := by
  have hslt : ∀ v : BitVec 64, v.slt 0#64 = v.msb := by
    intro v
    apply Bool.eq_iff_iff.mpr
    simp only [BitVec.slt, BitVec.toInt_zero, BitVec.msb_eq_decide, decide_eq_true_eq]
    have hv := v.isLt
    simp only [BitVec.toInt]
    omega
  rw [hslt, BitVec.msb_and]
  have hmsb : ∀ z : BitVec 128, (z.extractLsb' 64 64).msb = f128Sign z := by
    intro z
    have hz := z.isLt
    apply Bool.eq_iff_iff.mpr
    simp only [BitVec.msb_eq_decide, f128Sign, decide_eq_true_eq, BitVec.extractLsb', BitVec.toNat_ofNat]
    omega
  rw [hmsb y, hmsb x, Bool.and_comm]

private theorem sbb_lt_int64 (ah bh : BitVec 64) (borrow : Bool) :
    ((evalSbb .w64 ah bh borrow).slt 0#64 != evalSbbOvf .w64 ah bh borrow) =
      decide (ah.toInt - bh.toInt - (if borrow then 1 else 0) < 0) := by
  have hah := ah.isLt
  have hbh := bh.isLt
  have h1 : (evalSbb .w64 ah bh borrow).slt 0#64 = decide ((evalSbb .w64 ah bh borrow).toInt < 0) := by
    simp [BitVec.slt]
  rw [h1]
  simp only [evalSbb, evalSbbOvf, W.bits]
  apply Bool.eq_iff_iff.mpr
  simp only [bne_iff_ne, decide_eq_true_eq, ne_eq]
  cases borrow
  · have hsub : (ah - bh - 0#64).toNat = (ah.toNat + (2 ^ 64 - bh.toNat)) % 2 ^ 64 := by
      simp [BitVec.toNat_sub]; omega
    simp only [Bool.false_eq_true, ↓reduceIte, BitVec.toInt, hsub]
    rw [decide_eq_decide]
    split <;> split <;> split <;> omega
  · have hsub : (ah - bh - 1#64).toNat = (ah.toNat + (2 ^ 64 - bh.toNat) + (2 ^ 64 - 1)) % 2 ^ 64 := by
      simp [BitVec.toNat_sub]; omega
    simp only [↓reduceIte, BitVec.toInt, hsub]
    rw [decide_eq_decide]
    split <;> split <;> split <;> omega

private theorem cmp_sbb_lt_eq (a b : BitVec 128) :
    ((evalSbb .w64 (a.extractLsb' 64 64) (b.extractLsb' 64 64)
        ((a.extractLsb' 0 64).ult (b.extractLsb' 0 64))).slt 0#64 !=
      evalSbbOvf .w64 (a.extractLsb' 64 64) (b.extractLsb' 64 64)
        ((a.extractLsb' 0 64).ult (b.extractLsb' 0 64))) =
      decide (a.toInt < b.toInt) := by
  rw [sbb_lt_int64]
  have ha := a.isLt
  have hb := b.isLt
  have hLoA : (a.extractLsb' 0 64).toNat = a.toNat % 2 ^ 64 := by simp [BitVec.extractLsb']
  have hLoB : (b.extractLsb' 0 64).toNat = b.toNat % 2 ^ 64 := by simp [BitVec.extractLsb']
  have hHiA : (a.extractLsb' 64 64).toNat = a.toNat / 2 ^ 64 := by
    simp only [BitVec.extractLsb', BitVec.toNat_ofNat]; omega
  have hHiB : (b.extractLsb' 64 64).toNat = b.toNat / 2 ^ 64 := by
    simp only [BitVec.extractLsb', BitVec.toNat_ofNat]; omega
  have hAInt : a.toInt = (a.extractLsb' 64 64).toInt * (2 ^ 64 : Int) + ((a.toNat % 2 ^ 64 : Nat) : Int) := by
    simp only [BitVec.toInt, hHiA]
    split <;> split <;> omega
  have hBInt : b.toInt = (b.extractLsb' 64 64).toInt * (2 ^ 64 : Int) + ((b.toNat % 2 ^ 64 : Nat) : Int) := by
    simp only [BitVec.toInt, hHiB]
    split <;> split <;> omega
  have hmodA : a.toNat % 2 ^ 64 < 2 ^ 64 := Nat.mod_lt _ (Nat.two_pow_pos 64)
  have hmodB : b.toNat % 2 ^ 64 < 2 ^ 64 := Nat.mod_lt _ (Nat.two_pow_pos 64)
  rw [hAInt, hBInt]
  apply Bool.eq_iff_iff.mpr
  simp only [decide_eq_true_eq, BitVec.ult, hLoA, hLoB]
  generalize (a.extractLsb' 64 64).toInt = aH
  generalize (b.extractLsb' 64 64).toInt = bH
  generalize a.toNat % 2 ^ 64 = aL at hmodA ⊢
  generalize b.toNat % 2 ^ 64 = bL at hmodB ⊢
  by_cases hlt : aL < bL <;> simp only [hlt, ↓reduceIte] <;> omega

private theorem f128Lt_of_not_bothNeg {x y : BitVec 128}
    (hNotZero : (f128IsZero x && f128IsZero y) = false)
    (hNotBothNeg : (f128Sign x && f128Sign y) = false) :
    f128Lt x y = decide (x.toInt < y.toInt) := by
  have hx := x.isLt
  have hy := y.isLt
  unfold f128Lt
  rw [hNotZero]
  simp only [Bool.false_eq_true, ↓reduceIte]
  unfold f128Sign at hNotBothNeg ⊢
  by_cases hsx : x.toNat ≥ 2 ^ 127 <;> by_cases hsy : y.toNat ≥ 2 ^ 127
  · simp [hsx, hsy] at hNotBothNeg
  · have hx2 : ¬ (2 * x.toNat < 2 ^ 128) := by omega
    have hy2 : 2 * y.toNat < 2 ^ 128 := by omega
    simp only [hsx, hsy, decide_true, decide_false, BitVec.toInt, hx2, hy2, ↓reduceIte]
    symm; exact decide_eq_true (by omega)
  · have hx2 : 2 * x.toNat < 2 ^ 128 := by omega
    have hy2 : ¬ (2 * y.toNat < 2 ^ 128) := by omega
    simp only [hsx, hsy, decide_true, decide_false, BitVec.toInt, hx2, hy2, ↓reduceIte]
    symm; exact decide_eq_false (by omega)
  · have hx2 : 2 * x.toNat < 2 ^ 128 := by omega
    have hy2 : 2 * y.toNat < 2 ^ 128 := by omega
    simp only [hsx, hsy, decide_false, BitVec.toInt, hx2, hy2, ↓reduceIte, BitVec.lt_def]
    apply Bool.eq_iff_iff.mpr
    simp only [decide_eq_true_eq]
    omega

private theorem f128Lt_of_bothNeg {x y : BitVec 128}
    (hNotZero : (f128IsZero x && f128IsZero y) = false)
    (hBothNeg : (f128Sign x && f128Sign y) = true) :
    f128Lt x y = decide (y.toInt < x.toInt) := by
  have hx := x.isLt
  have hy := y.isLt
  unfold f128Lt
  rw [hNotZero]
  simp only [Bool.false_eq_true, ↓reduceIte]
  simp only [Bool.and_eq_true, f128Sign, decide_eq_true_eq] at hBothNeg
  rcases hBothNeg with ⟨hsx, hsy⟩
  simp only [f128Sign, hsx, hsy, decide_true, BitVec.toInt, BitVec.lt_def]
  have hnx : ¬ (2 * x.toNat < 2 ^ 128) := by omega
  have hny : ¬ (2 * y.toNat < 2 ^ 128) := by omega
  simp only [hnx, hny, ↓reduceIte]
  apply Bool.eq_iff_iff.mpr
  simp only [decide_eq_true_eq]
  omega

private theorem bv64_eq_of_xor_eq_zero {a b : BitVec 64} (h : a ^^^ b = 0#64) : a = b := by
  apply BitVec.eq_of_getLsbD_eq; intro i hi
  have hb := congrArg (fun v => v.getLsbD i) h
  simp only [BitVec.getLsbD_xor, BitVec.getLsbD_zero] at hb
  cases ha : a.getLsbD i <;> cases hb' : b.getLsbD i <;> simp_all

private theorem cmp_eq_iff (x y : BitVec 128) :
    (((x.extractLsb' 0 64 ^^^ y.extractLsb' 0 64) |||
      (x.extractLsb' 64 64 ^^^ y.extractLsb' 64 64)) == 0#64) = (x == y) := by
  apply Bool.eq_iff_iff.mpr
  simp only [beq_iff_eq, bv64_or_eq_zero_iff]
  constructor
  · intro ⟨hlo, hhi⟩
    have hlo' := bv64_eq_of_xor_eq_zero hlo
    have hhi' := bv64_eq_of_xor_eq_zero hhi
    apply BitVec.eq_of_toNat_eq
    have h1 := congrArg BitVec.toNat hlo'
    have h2 := congrArg BitVec.toNat hhi'
    have hx := x.isLt; have hy := y.isLt
    simp only [BitVec.extractLsb', BitVec.toNat_ofNat] at h1 h2
    omega
  · intro h; subst h; simp

/-! ## 1. `__cmptf2` (ProofLib V5) -/

private theorem cmptf2_canon_ok (onExit : ProcessOutcome → Prop) (pl : LinkPlacement) :
    AbiCallOk onExit (pl.atomAddr cmptf2CanonAtom.id)
      (CodeAtomLoaded cmptf2CanonAtom pl ∗ F128CmpRodataBundle.canon.loaded pl) cmptf2Spec := by
  let envCtx : Arm64EnvCtx :=
    Arm64EnvCtx.empty (cmpSymAddr pl)
      VerifiedLibraries.Musl.Generated.F128Cmptf2V4.cmptf2_ccTable
  have hSyms : ∀ desc ∈ VerifiedLibraries.Musl.Generated.F128Cmptf2V4.cmptf2_hints.syms,
      envCtx.symAddr desc.sym = pl.resolveTarget desc.target desc.addend := by
    intro desc hmem
    dsimp only [envCtx, Arm64EnvCtx.empty,
      VerifiedLibraries.Musl.Generated.F128Cmptf2V4.cmptf2_hints] at hmem ⊢
    rcases List.mem_cons.mp hmem with rfl | hmem
    · simp [cmpSymAddr, LinkPlacement.resolveTarget, LinkPlacement.targetBase]
    · rcases List.mem_cons.mp hmem with rfl | hmem
      · simp [cmpSymAddr, LinkPlacement.resolveTarget, LinkPlacement.targetBase]
      · rcases List.mem_cons.mp hmem with rfl | hmem
        · simp [cmpSymAddr, LinkPlacement.resolveTarget, LinkPlacement.targetBase]
        · rcases List.mem_cons.mp hmem with rfl | hmem
          · simp [cmpSymAddr, LinkPlacement.resolveTarget, LinkPlacement.targetBase]
          · cases hmem
  have hS0 : arm64V4Arch.symAddr envCtx 0 = pl.atomAddr cst8ZeroZeroCanonId := rfl
  have hS1 : arm64V4Arch.symAddr envCtx 1 = pl.atomAddr cst8ZeroOneCanonId := rfl
  have hS2 : arm64V4Arch.symAddr envCtx 2 = pl.atomAddr cst8NegOneOneCanonId := rfl
  have hS3 : arm64V4Arch.symAddr envCtx 3 = pl.atomAddr cst8OneOneCanonId := rfl
  have hLower := VerifiedLibraries.Musl.Generated.F128Cmptf2V4.cmptf2_lowerSound
    onExit pl (CodeAtomLoaded cmptf2CanonAtom pl) envCtx
    (Entails.refl _)
    (by ipm enter; ipm goal apply by atomVeneersLoaded_of_noCallRelocs (by decide); ipm frame!)
    hSyms
  let v4Spec : V4CallSpec SepProp := {
    cc := 0
    pre := fun args =>
      (∃ₛ x : BitVec 128, ∃ₛ y : BitVec 128, ⌜args = [.v128 x, .v128 y]⌝) ∗ cmpRodataPtsTo pl
    post := fun args rets =>
      ∃ₛ x : BitVec 128, ∃ₛ y : BitVec 128,
        ⌜args = [.v128 x, .v128 y] ∧ rets = [.int .w64 ((f128CmpLe x y).zeroExtend 64)]⌝
  }
  have hOk : AbiCallOk onExit (pl.atomAddr cmptf2CanonAtom.id)
      (CodeAtomLoaded cmptf2CanonAtom pl)
      (V4CallSpec.toAbiSpec VerifiedLibraries.Musl.Generated.F128Cmptf2V4.cmptf2_cc
        (VerifiedLibraries.Musl.Generated.F128Cmptf2V4.cmptf2_hints.frameSize +
         VerifiedLibraries.Musl.Generated.F128Cmptf2V4.cmptf2_hints.maxCalleeStack) v4Spec) := by
    refine abiCallOk_of_abiLowerSoundTermNoTpidr hLower ?_
    intro args ab
    dsimp only [v4Spec, cmpRodataPtsTo]
    ipm enter as [[[exists x, exists y, pure harg], [hR0, hR1, hR2, hR3]], hAlloca]
    subst harg
    ipm exit
    prog_enter
    prog_alloca_split (ab 0) into [16, 16]
    prog_steps
    dsimp only [Val.encodeLE, Val.as128]
    apply wpOps_load_slice_pulled_erased (A := arm64V4Arch) (off := 0)
      (by change _ = ptsTo (ab 0 + 16#64) .full (leBytes128 x) ∗ _; sep_perm)
      (by dsimp only [envGet, List.getD, List.getElem?_cons_zero, Option.getD_some, Val.as64]; bv_omega)
      (by simp [MemW.bytes])
    rw [decodeLE_w64_leBytes128_0]
    prog_steps
    apply wpOps_load_slice_pulled_erased (A := arm64V4Arch) (off := 8)
      (by change _ = ptsTo (ab 0 + 16#64) .full (leBytes128 x) ∗ _; sep_perm)
      (by dsimp only [envGet, List.getD, List.getElem?_cons_zero, Option.getD_some, Val.as64]; bv_omega)
      (by simp [MemW.bytes])
    rw [decodeLE_w64_leBytes128_8]
    prog_steps
    prog_branch
    · -- x is NaN
      rename_i hNaNx
      rw [evalSbbBorrow_isNaN] at hNaNx
      rw [hS0]
      prog_steps
      prog_reclaim
      ipm enter; ipm goal exists x, y; ipm goal pure
      refine ⟨rfl, ?_⟩
      simp only [f128CmpLe, hNaNx, Bool.true_or, ↓reduceIte, List.drop_zero]
      rfl
    · -- x is not NaN
      rename_i hNotNaNx
      rw [evalSbbBorrow_isNaN, Bool.not_eq_true] at hNotNaNx
      prog_steps
      apply wpOps_load_slice_pulled_erased (A := arm64V4Arch) (off := 0)
        (by change _ = ptsTo (ab 0) .full (leBytes128 y) ∗ _; sep_perm)
        (by dsimp only [envGet, List.getD, List.getElem?_cons_zero, Option.getD_some, Val.as64]; bv_omega)
        (by simp [MemW.bytes])
      rw [decodeLE_w64_leBytes128_0]
      prog_steps
      apply wpOps_load_slice_pulled_erased (A := arm64V4Arch) (off := 8)
        (by change _ = ptsTo (ab 0) .full (leBytes128 y) ∗ _; sep_perm)
        rfl (by simp [MemW.bytes])
      rw [decodeLE_w64_leBytes128_8]
      prog_steps
      prog_branch
      · -- y is NaN
        rename_i hNaNy
        rw [evalSbbBorrow_isNaN] at hNaNy
        rw [hS0]
        prog_steps
        prog_reclaim
        ipm enter; ipm goal exists x, y; ipm goal pure
        refine ⟨rfl, ?_⟩
        simp only [f128CmpLe, hNaNy, Bool.or_true, ↓reduceIte, List.drop_zero]
        rfl
      · -- neither NaN
        rename_i hNotNaNy
        rw [evalSbbBorrow_isNaN, Bool.not_eq_true] at hNotNaNy
        prog_steps
        prog_branch
        · -- both ±0
          rename_i hBothZ
          rw [cmp_bothZero_eq] at hBothZ
          rw [hS1]
          prog_steps
          prog_reclaim
          ipm enter; ipm goal exists x, y; ipm goal pure
          refine ⟨rfl, ?_⟩
          simp only [f128CmpLe, hNotNaNx, hNotNaNy, hBothZ, Bool.or_self, Bool.false_eq_true,
            ↓reduceIte, List.drop_zero]
          rfl
        · -- not both ±0
          rename_i hNotBothZ
          rw [cmp_bothZero_eq, Bool.not_eq_true] at hNotBothZ
          prog_steps
          prog_branch
          · -- both negative
            rename_i hBothNeg
            rw [cmp_bothNeg_eq] at hBothNeg
            prog_steps
            prog_branch
            · -- y.toInt < x.toInt, so x < y (float)
              rename_i hLt
              rw [cmp_sbb_lt_eq] at hLt
              have hFlt : f128Lt x y = true := by
                rw [f128Lt_of_bothNeg hNotBothZ hBothNeg]; exact hLt
              have hNeq : (x == y) = false := by
                apply beq_false_of_ne
                intro heq; subst heq
                have := of_decide_eq_true hLt
                omega
              prog_steps
              rw [hS2]
              prog_steps
              prog_reclaim
              ipm enter; ipm goal exists x, y; ipm goal pure
              refine ⟨rfl, ?_⟩
              simp only [f128CmpLe, hNotNaNx, hNotNaNy, hNotBothZ, hNeq, hFlt, Bool.or_self,
                Bool.false_eq_true, ↓reduceIte, List.drop_zero]
              rfl
            · -- ¬(y.toInt < x.toInt), so x ≥ y (float) -> block 9 (0xbc)
              rename_i hGe
              rw [cmp_sbb_lt_eq, Bool.not_eq_true] at hGe
              have hFlt : f128Lt x y = false := by
                rw [f128Lt_of_bothNeg hNotBothZ hBothNeg]; exact hGe
              rw [hS1]
              prog_steps
              rw [hS3, cmp_eq_iff]
              by_cases hEq : x = y
              · subst hEq
                simp only [beq_self_eq_true, ↓reduceIte]
                prog_steps
                prog_reclaim
                ipm enter; ipm goal exists x, x; ipm goal pure
                refine ⟨rfl, ?_⟩
                simp only [f128CmpLe, hNotNaNx, hNotBothZ, beq_self_eq_true, Bool.or_self,
                  Bool.false_eq_true, ↓reduceIte, List.drop_zero]
                rfl
              · have hNeq : (x == y) = false := beq_false_of_ne hEq
                rw [hNeq]
                simp only [Bool.false_eq_true, ↓reduceIte]
                prog_steps
                prog_reclaim
                ipm enter; ipm goal exists x, y; ipm goal pure
                refine ⟨rfl, ?_⟩
                simp only [f128CmpLe, hNotNaNx, hNotNaNy, hNotBothZ, hNeq, hFlt, Bool.or_self,
                  Bool.false_eq_true, ↓reduceIte, List.drop_zero]
                rfl
          · -- not both negative
            rename_i hNotBothNeg
            rw [cmp_bothNeg_eq, Bool.not_eq_true] at hNotBothNeg
            prog_steps
            prog_branch
            · -- x.toInt < y.toInt, so x < y (float)
              rename_i hLt
              rw [cmp_sbb_lt_eq] at hLt
              have hFlt : f128Lt x y = true := by
                rw [f128Lt_of_not_bothNeg hNotBothZ hNotBothNeg]; exact hLt
              have hNeq : (x == y) = false := by
                apply beq_false_of_ne
                intro heq; subst heq
                have := of_decide_eq_true hLt
                omega
              prog_steps
              rw [hS2]
              prog_steps
              prog_reclaim
              ipm enter; ipm goal exists x, y; ipm goal pure
              refine ⟨rfl, ?_⟩
              simp only [f128CmpLe, hNotNaNx, hNotNaNy, hNotBothZ, hNeq, hFlt, Bool.or_self,
                Bool.false_eq_true, ↓reduceIte, List.drop_zero]
              rfl
            · -- ¬(x.toInt < y.toInt), so x ≥ y (float) -> block 9 (0xbc)
              rename_i hGe
              rw [cmp_sbb_lt_eq, Bool.not_eq_true] at hGe
              have hFlt : f128Lt x y = false := by
                rw [f128Lt_of_not_bothNeg hNotBothZ hNotBothNeg]; exact hGe
              rw [hS1]
              prog_steps
              rw [hS3, cmp_eq_iff]
              by_cases hEq : x = y
              · subst hEq
                simp only [beq_self_eq_true, ↓reduceIte]
                prog_steps
                prog_reclaim
                ipm enter; ipm goal exists x, x; ipm goal pure
                refine ⟨rfl, ?_⟩
                simp only [f128CmpLe, hNotNaNx, hNotBothZ, beq_self_eq_true, Bool.or_self,
                  Bool.false_eq_true, ↓reduceIte, List.drop_zero]
                rfl
              · have hNeq : (x == y) = false := beq_false_of_ne hEq
                rw [hNeq]
                simp only [Bool.false_eq_true, ↓reduceIte]
                prog_steps
                prog_reclaim
                ipm enter; ipm goal exists x, y; ipm goal pure
                refine ⟨rfl, ?_⟩
                simp only [f128CmpLe, hNotNaNx, hNotNaNy, hNotBothZ, hNeq, hFlt, Bool.or_self,
                  Bool.false_eq_true, ↓reduceIte, List.drop_zero]
                rfl
  have hPers : AbiCallOk onExit (pl.atomAddr cmptf2CanonAtom.id)
      (CodeAtomLoaded cmptf2CanonAtom pl)
      (AbiSpec.withPersCtx (F128CmpRodataBundle.canon.loaded pl) cmptf2Spec) := by
    refine AbiCallOk.conseq
      (by
        dsimp only [V4CallSpec.toAbiSpec, AbiSpec.withPersCtx, cmptf2Spec,
          VerifiedLibraries.Musl.Generated.F128Cmptf2V4.cmptf2_hints]
        decide)
      (fun rb => by
        dsimp only [AbiSpec.withPersCtx, cmptf2Spec, V4CallSpec.toAbiSpec, v4Spec, readCallConvArgs,
          VerifiedLibraries.Musl.Generated.F128Cmptf2V4.cmptf2_cc, List.map, Arm64Loc.readMachineRegs]
        ipm enter as [hRo, _]
        ipm have hPts consuming hRo by cmpRodata_loaded_to_ptsTo pl
        ipm goal split right [hPts]
        · ipm goal exists rb.simd.v0, rb.simd.v1
          ipm goal pure
          rfl
        · ipm frame!)
      (fun rb rb' => by
        dsimp only [AbiSpec.withPersCtx, cmptf2Spec, V4CallSpec.toAbiSpec, v4Spec, readCallConvArgs,
          readCallConvRets, VerifiedLibraries.Musl.Generated.F128Cmptf2V4.cmptf2_cc, List.map,
          Arm64Loc.readMachineRegs]
        ipm enter as [exists x, exists y, pure h]
        rcases h with ⟨harg, hret⟩
        simp only [List.cons.injEq, Val.v128.injEq, Val.int.injEq, heq_eq_eq, true_and, and_true] at harg hret
        rcases harg with ⟨hx, hy⟩
        change rb.simd.v0 = x at hx
        change rb.simd.v1 = y at hy
        change rb'.x0 = (f128CmpLe x y).zeroExtend 64 at hret
        ipm goal pure
        rw [hret, ← hx, ← hy])
      hOk
  exact AbiCallOk.absorb_pers_ctx hPers

public section

/-- Unrestricted IEEE-754 `binary128` verification for any `CodeAtom` matching `cmptf2CanonAtom`
    together with a matching four-atom `F128CmpRodataBundle` (covers `__cmptf2`, `__eqtf2`,
    `__netf2`, `__lttf2`, and `__letf2`). -/
theorem cmptf2_codeAtom_ok (onExit : ProcessOutcome → Prop) (atom : CodeAtom)
    (b : F128CmpRodataBundle) (pl : LinkPlacement)
    (hMatch : b.matchesCmptf2 atom = true := by decide) :
    AbiCallOk onExit (pl.atomAddr atom.id)
      (CodeAtomLoaded atom pl ∗ b.loaded pl) cmptf2Spec := by
  dsimp only [F128CmpRodataBundle.matchesCmptf2] at hMatch
  simp only [Bool.and_eq_true] at hMatch
  rcases hMatch with ⟨hCode, hRo⟩
  let idMap := b.idMap cmptf2CanonId atom.id
  have hcanon := cmptf2_canon_ok onExit (remapAtomPlacement idMap pl)
  have hAddr : (remapAtomPlacement idMap pl).atomAddr cmptf2CanonAtom.id = pl.atomAddr atom.id := by
    dsimp only [remapAtomPlacement, idMap, F128CmpRodataBundle.idMap, cmptf2CanonAtom]
    simp only [beq_self_eq_true, ↓reduceIte]
  have hctx : CodeAtomLoaded atom pl ∗ b.loaded pl ⊢
      CodeAtomLoaded cmptf2CanonAtom (remapAtomPlacement idMap pl) ∗
        F128CmpRodataBundle.canon.loaded (remapAtomPlacement idMap pl) := by
    ipm enter as [hc, hr]
    ipm have hc' consuming hc by codeAtomLoaded_of_matchesCodeAtomTemplate hCode
    ipm have hr' consuming hr by cmpRodata_loaded_of_matches hRo
    ipm frame!
  rw [← hAddr]
  exact AbiCallOk.mono_ctx hctx hcanon

/-- Symbol-addressed verification for any `CodeAtom` matching `cmptf2CanonAtom`
    (works for `"__cmptf2"`, `"__eqtf2"`, `"__netf2"`, `"__lttf2"`, `"__letf2"`). -/
theorem cmptf2_codeAtom_sym_ok {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx] {atom : CodeAtom} {b : F128CmpRodataBundle} {sym : String}
    (hsym : pl.symAddr sym = pl.atomAddr atom.id)
    (hcode : ctx ⊢ CodeAtomLoaded atom pl)
    (hro : ctx ⊢ b.loaded pl)
    (hMatch : b.matchesCmptf2 atom = true := by decide) :
    AbiCallOk onExit (pl.symAddr sym) ctx cmptf2Spec := by
  rw [hsym]
  have hctx : ctx ⊢ CodeAtomLoaded atom pl ∗ b.loaded pl := by
    ipm enter as [pers h]
    ipm have hc borrowing h by hcode
    ipm have hr borrowing h by hro
    ipm frame!
  exact AbiCallOk.mono_ctx hctx (cmptf2_codeAtom_ok onExit atom b pl hMatch)

end

/-! ## 2. `__getf2` (ProofLib V5) -/

private theorem getf2_canon_ok (onExit : ProcessOutcome → Prop) (pl : LinkPlacement) :
    AbiCallOk onExit (pl.atomAddr getf2CanonAtom.id)
      (CodeAtomLoaded getf2CanonAtom pl ∗ F128CmpRodataBundle.canon.loaded pl) getf2Spec := by
  let envCtx : Arm64EnvCtx :=
    Arm64EnvCtx.empty (cmpSymAddr pl)
      VerifiedLibraries.Musl.Generated.F128Getf2V4.getf2_ccTable
  have hSyms : ∀ desc ∈ VerifiedLibraries.Musl.Generated.F128Getf2V4.getf2_hints.syms,
      envCtx.symAddr desc.sym = pl.resolveTarget desc.target desc.addend := by
    intro desc hmem
    dsimp only [envCtx, Arm64EnvCtx.empty,
      VerifiedLibraries.Musl.Generated.F128Getf2V4.getf2_hints] at hmem ⊢
    rcases List.mem_cons.mp hmem with rfl | hmem
    · simp [cmpSymAddr, LinkPlacement.resolveTarget, LinkPlacement.targetBase]
    · rcases List.mem_cons.mp hmem with rfl | hmem
      · simp [cmpSymAddr, LinkPlacement.resolveTarget, LinkPlacement.targetBase]
      · rcases List.mem_cons.mp hmem with rfl | hmem
        · simp [cmpSymAddr, LinkPlacement.resolveTarget, LinkPlacement.targetBase]
        · rcases List.mem_cons.mp hmem with rfl | hmem
          · simp [cmpSymAddr, LinkPlacement.resolveTarget, LinkPlacement.targetBase]
          · cases hmem
  have hS0 : arm64V4Arch.symAddr envCtx 0 = pl.atomAddr cst8ZeroZeroCanonId := rfl
  have hS1 : arm64V4Arch.symAddr envCtx 1 = pl.atomAddr cst8ZeroOneCanonId := rfl
  have hS2 : arm64V4Arch.symAddr envCtx 2 = pl.atomAddr cst8NegOneOneCanonId := rfl
  have hS3 : arm64V4Arch.symAddr envCtx 3 = pl.atomAddr cst8OneOneCanonId := rfl
  have hLower := VerifiedLibraries.Musl.Generated.F128Getf2V4.getf2_lowerSound
    onExit pl (CodeAtomLoaded getf2CanonAtom pl) envCtx
    (Entails.refl _)
    (by ipm enter; ipm goal apply by atomVeneersLoaded_of_noCallRelocs (by decide); ipm frame!)
    hSyms
  let v4Spec : V4CallSpec SepProp := {
    cc := 0
    pre := fun args =>
      (∃ₛ x : BitVec 128, ∃ₛ y : BitVec 128, ⌜args = [.v128 x, .v128 y]⌝) ∗ cmpRodataPtsTo pl
    post := fun args rets =>
      ∃ₛ x : BitVec 128, ∃ₛ y : BitVec 128,
        ⌜args = [.v128 x, .v128 y] ∧ rets = [.int .w64 ((f128CmpGe x y).zeroExtend 64)]⌝
  }
  have hOk : AbiCallOk onExit (pl.atomAddr getf2CanonAtom.id)
      (CodeAtomLoaded getf2CanonAtom pl)
      (V4CallSpec.toAbiSpec VerifiedLibraries.Musl.Generated.F128Getf2V4.getf2_cc
        (VerifiedLibraries.Musl.Generated.F128Getf2V4.getf2_hints.frameSize +
         VerifiedLibraries.Musl.Generated.F128Getf2V4.getf2_hints.maxCalleeStack) v4Spec) := by
    refine abiCallOk_of_abiLowerSoundTermNoTpidr hLower ?_
    intro args ab
    dsimp only [v4Spec, cmpRodataPtsTo]
    ipm enter as [[[exists x, exists y, pure harg], [hR0, hR1, hR2, hR3]], hAlloca]
    subst harg
    ipm exit
    prog_enter
    prog_alloca_split (ab 0) into [16, 16]
    prog_steps
    dsimp only [Val.encodeLE, Val.as128]
    apply wpOps_load_slice_pulled_erased (A := arm64V4Arch) (off := 0)
      (by change _ = ptsTo (ab 0 + 16#64) .full (leBytes128 x) ∗ _; sep_perm)
      (by dsimp only [envGet, List.getD, List.getElem?_cons_zero, Option.getD_some, Val.as64]; bv_omega)
      (by simp [MemW.bytes])
    rw [decodeLE_w64_leBytes128_0]
    prog_steps
    apply wpOps_load_slice_pulled_erased (A := arm64V4Arch) (off := 8)
      (by change _ = ptsTo (ab 0 + 16#64) .full (leBytes128 x) ∗ _; sep_perm)
      (by dsimp only [envGet, List.getD, List.getElem?_cons_zero, Option.getD_some, Val.as64]; bv_omega)
      (by simp [MemW.bytes])
    rw [decodeLE_w64_leBytes128_8]
    prog_steps
    prog_branch
    · -- x is NaN
      rename_i hNaNx
      rw [evalSbbBorrow_isNaN] at hNaNx
      rw [hS0]
      prog_steps
      prog_reclaim
      ipm enter; ipm goal exists x, y; ipm goal pure
      refine ⟨rfl, ?_⟩
      simp only [f128CmpGe, hNaNx, Bool.true_or, ↓reduceIte, List.drop_zero]
      rfl
    · -- x is not NaN
      rename_i hNotNaNx
      rw [evalSbbBorrow_isNaN, Bool.not_eq_true] at hNotNaNx
      prog_steps
      apply wpOps_load_slice_pulled_erased (A := arm64V4Arch) (off := 0)
        (by change _ = ptsTo (ab 0) .full (leBytes128 y) ∗ _; sep_perm)
        (by dsimp only [envGet, List.getD, List.getElem?_cons_zero, Option.getD_some, Val.as64]; bv_omega)
        (by simp [MemW.bytes])
      rw [decodeLE_w64_leBytes128_0]
      prog_steps
      apply wpOps_load_slice_pulled_erased (A := arm64V4Arch) (off := 8)
        (by change _ = ptsTo (ab 0) .full (leBytes128 y) ∗ _; sep_perm)
        rfl (by simp [MemW.bytes])
      rw [decodeLE_w64_leBytes128_8]
      prog_steps
      prog_branch
      · -- y is NaN
        rename_i hNaNy
        rw [evalSbbBorrow_isNaN] at hNaNy
        rw [hS0]
        prog_steps
        prog_reclaim
        ipm enter; ipm goal exists x, y; ipm goal pure
        refine ⟨rfl, ?_⟩
        simp only [f128CmpGe, hNaNy, Bool.or_true, ↓reduceIte, List.drop_zero]
        rfl
      · -- neither NaN
        rename_i hNotNaNy
        rw [evalSbbBorrow_isNaN, Bool.not_eq_true] at hNotNaNy
        prog_steps
        prog_branch
        · -- both ±0
          rename_i hBothZ
          rw [cmp_bothZero_eq] at hBothZ
          rw [hS1]
          prog_steps
          prog_reclaim
          ipm enter; ipm goal exists x, y; ipm goal pure
          refine ⟨rfl, ?_⟩
          simp only [f128CmpGe, f128CmpLe, hNotNaNx, hNotNaNy, hBothZ, Bool.or_self,
            Bool.false_eq_true, ↓reduceIte, List.drop_zero]
          rfl
        · -- not both ±0
          rename_i hNotBothZ
          rw [cmp_bothZero_eq, Bool.not_eq_true] at hNotBothZ
          prog_steps
          prog_branch
          · -- both negative
            rename_i hBothNeg
            rw [cmp_bothNeg_eq] at hBothNeg
            prog_steps
            prog_branch
            · -- y.toInt < x.toInt, so x < y (float)
              rename_i hLt
              rw [cmp_sbb_lt_eq] at hLt
              have hFlt : f128Lt x y = true := by
                rw [f128Lt_of_bothNeg hNotBothZ hBothNeg]; exact hLt
              have hNeq : (x == y) = false := by
                apply beq_false_of_ne
                intro heq; subst heq
                have := of_decide_eq_true hLt
                omega
              prog_steps
              rw [hS2]
              prog_steps
              prog_reclaim
              ipm enter; ipm goal exists x, y; ipm goal pure
              refine ⟨rfl, ?_⟩
              simp only [f128CmpGe, f128CmpLe, hNotNaNx, hNotNaNy, hNotBothZ, hNeq, hFlt,
                Bool.or_self, Bool.false_eq_true, ↓reduceIte, List.drop_zero]
              rfl
            · -- ¬(y.toInt < x.toInt), so x ≥ y (float) -> block 9 (0xbc)
              rename_i hGe
              rw [cmp_sbb_lt_eq, Bool.not_eq_true] at hGe
              have hFlt : f128Lt x y = false := by
                rw [f128Lt_of_bothNeg hNotBothZ hBothNeg]; exact hGe
              rw [hS1]
              prog_steps
              rw [hS3, cmp_eq_iff]
              by_cases hEq : x = y
              · subst hEq
                simp only [beq_self_eq_true, ↓reduceIte]
                prog_steps
                prog_reclaim
                ipm enter; ipm goal exists x, x; ipm goal pure
                refine ⟨rfl, ?_⟩
                simp only [f128CmpGe, f128CmpLe, hNotNaNx, hNotBothZ, beq_self_eq_true,
                  Bool.or_self, Bool.false_eq_true, ↓reduceIte, List.drop_zero]
                rfl
              · have hNeq : (x == y) = false := beq_false_of_ne hEq
                rw [hNeq]
                simp only [Bool.false_eq_true, ↓reduceIte]
                prog_steps
                prog_reclaim
                ipm enter; ipm goal exists x, y; ipm goal pure
                refine ⟨rfl, ?_⟩
                simp only [f128CmpGe, f128CmpLe, hNotNaNx, hNotNaNy, hNotBothZ, hNeq, hFlt,
                  Bool.or_self, Bool.false_eq_true, ↓reduceIte, List.drop_zero]
                rfl
          · -- not both negative
            rename_i hNotBothNeg
            rw [cmp_bothNeg_eq, Bool.not_eq_true] at hNotBothNeg
            prog_steps
            prog_branch
            · -- x.toInt < y.toInt, so x < y (float)
              rename_i hLt
              rw [cmp_sbb_lt_eq] at hLt
              have hFlt : f128Lt x y = true := by
                rw [f128Lt_of_not_bothNeg hNotBothZ hNotBothNeg]; exact hLt
              have hNeq : (x == y) = false := by
                apply beq_false_of_ne
                intro heq; subst heq
                have := of_decide_eq_true hLt
                omega
              prog_steps
              rw [hS2]
              prog_steps
              prog_reclaim
              ipm enter; ipm goal exists x, y; ipm goal pure
              refine ⟨rfl, ?_⟩
              simp only [f128CmpGe, f128CmpLe, hNotNaNx, hNotNaNy, hNotBothZ, hNeq, hFlt,
                Bool.or_self, Bool.false_eq_true, ↓reduceIte, List.drop_zero]
              rfl
            · -- ¬(x.toInt < y.toInt), so x ≥ y (float) -> block 9 (0xbc)
              rename_i hGe
              rw [cmp_sbb_lt_eq, Bool.not_eq_true] at hGe
              have hFlt : f128Lt x y = false := by
                rw [f128Lt_of_not_bothNeg hNotBothZ hNotBothNeg]; exact hGe
              rw [hS1]
              prog_steps
              rw [hS3, cmp_eq_iff]
              by_cases hEq : x = y
              · subst hEq
                simp only [beq_self_eq_true, ↓reduceIte]
                prog_steps
                prog_reclaim
                ipm enter; ipm goal exists x, x; ipm goal pure
                refine ⟨rfl, ?_⟩
                simp only [f128CmpGe, f128CmpLe, hNotNaNx, hNotBothZ, beq_self_eq_true,
                  Bool.or_self, Bool.false_eq_true, ↓reduceIte, List.drop_zero]
                rfl
              · have hNeq : (x == y) = false := beq_false_of_ne hEq
                rw [hNeq]
                simp only [Bool.false_eq_true, ↓reduceIte]
                prog_steps
                prog_reclaim
                ipm enter; ipm goal exists x, y; ipm goal pure
                refine ⟨rfl, ?_⟩
                simp only [f128CmpGe, f128CmpLe, hNotNaNx, hNotNaNy, hNotBothZ, hNeq, hFlt,
                  Bool.or_self, Bool.false_eq_true, ↓reduceIte, List.drop_zero]
                rfl
  have hPers : AbiCallOk onExit (pl.atomAddr getf2CanonAtom.id)
      (CodeAtomLoaded getf2CanonAtom pl)
      (AbiSpec.withPersCtx (F128CmpRodataBundle.canon.loaded pl) getf2Spec) := by
    refine AbiCallOk.conseq
      (by
        dsimp only [V4CallSpec.toAbiSpec, AbiSpec.withPersCtx, getf2Spec,
          VerifiedLibraries.Musl.Generated.F128Getf2V4.getf2_hints]
        decide)
      (fun rb => by
        dsimp only [AbiSpec.withPersCtx, getf2Spec, V4CallSpec.toAbiSpec, v4Spec, readCallConvArgs,
          VerifiedLibraries.Musl.Generated.F128Getf2V4.getf2_cc, List.map, Arm64Loc.readMachineRegs]
        ipm enter as [hRo, _]
        ipm have hPts consuming hRo by cmpRodata_loaded_to_ptsTo pl
        ipm goal split right [hPts]
        · ipm goal exists rb.simd.v0, rb.simd.v1
          ipm goal pure
          rfl
        · ipm frame!)
      (fun rb rb' => by
        dsimp only [AbiSpec.withPersCtx, getf2Spec, V4CallSpec.toAbiSpec, v4Spec, readCallConvArgs,
          readCallConvRets, VerifiedLibraries.Musl.Generated.F128Getf2V4.getf2_cc, List.map,
          Arm64Loc.readMachineRegs]
        ipm enter as [exists x, exists y, pure h]
        rcases h with ⟨harg, hret⟩
        simp only [List.cons.injEq, Val.v128.injEq, Val.int.injEq, heq_eq_eq, true_and, and_true] at harg hret
        rcases harg with ⟨hx, hy⟩
        change rb.simd.v0 = x at hx
        change rb.simd.v1 = y at hy
        change rb'.x0 = (f128CmpGe x y).zeroExtend 64 at hret
        ipm goal pure
        rw [hret, ← hx, ← hy])
      hOk
  exact AbiCallOk.absorb_pers_ctx hPers

public section

/-- Unrestricted IEEE-754 `binary128` verification for any `CodeAtom` matching `getf2CanonAtom`
    together with a matching four-atom `F128CmpRodataBundle` (covers `__getf2` and `__gttf2`). -/
theorem getf2_codeAtom_ok (onExit : ProcessOutcome → Prop) (atom : CodeAtom)
    (b : F128CmpRodataBundle) (pl : LinkPlacement)
    (hMatch : b.matchesGetf2 atom = true := by decide) :
    AbiCallOk onExit (pl.atomAddr atom.id)
      (CodeAtomLoaded atom pl ∗ b.loaded pl) getf2Spec := by
  dsimp only [F128CmpRodataBundle.matchesGetf2] at hMatch
  simp only [Bool.and_eq_true] at hMatch
  rcases hMatch with ⟨hCode, hRo⟩
  let idMap := b.idMap getf2CanonId atom.id
  have hcanon := getf2_canon_ok onExit (remapAtomPlacement idMap pl)
  have hAddr : (remapAtomPlacement idMap pl).atomAddr getf2CanonAtom.id = pl.atomAddr atom.id := by
    dsimp only [remapAtomPlacement, idMap, F128CmpRodataBundle.idMap, getf2CanonAtom]
    simp only [beq_self_eq_true, ↓reduceIte]
  have hctx : CodeAtomLoaded atom pl ∗ b.loaded pl ⊢
      CodeAtomLoaded getf2CanonAtom (remapAtomPlacement idMap pl) ∗
        F128CmpRodataBundle.canon.loaded (remapAtomPlacement idMap pl) := by
    ipm enter as [hc, hr]
    ipm have hc' consuming hc by codeAtomLoaded_of_matchesCodeAtomTemplate hCode
    ipm have hr' consuming hr by cmpRodata_loaded_of_matches hRo
    ipm frame!
  rw [← hAddr]
  exact AbiCallOk.mono_ctx hctx hcanon

/-- Symbol-addressed verification for any `CodeAtom` matching `getf2CanonAtom`
    (works for `"__getf2"` and `"__gttf2"`). -/
theorem getf2_codeAtom_sym_ok {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx] {atom : CodeAtom} {b : F128CmpRodataBundle} {sym : String}
    (hsym : pl.symAddr sym = pl.atomAddr atom.id)
    (hcode : ctx ⊢ CodeAtomLoaded atom pl)
    (hro : ctx ⊢ b.loaded pl)
    (hMatch : b.matchesGetf2 atom = true := by decide) :
    AbiCallOk onExit (pl.symAddr sym) ctx getf2Spec := by
  rw [hsym]
  have hctx : ctx ⊢ CodeAtomLoaded atom pl ∗ b.loaded pl := by
    ipm enter as [pers h]
    ipm have hc borrowing h by hcode
    ipm have hr borrowing h by hro
    ipm frame!
  exact AbiCallOk.mono_ctx hctx (getf2_codeAtom_ok onExit atom b pl hMatch)

end

end VerifiedLibraries.Musl.F128
