/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import ProofLib.Arm64.ABI.V2
public import VerifiedLibraries.Musl.Proofs.Pure.Math
public import VerifiedLibraries.Musl.Proofs.Math.Atoms
public import VerifiedLibraries.Musl.Proofs.Math.RodataAtoms
public import VerifiedLibraries.Musl.Proofs.AtomTemplate
import ProofLib.Arm64.V5
import VerifiedLibraries.Musl.Generated.MathPowV4
import ProofLib.Arm64.ABI.FrameAuto
import ProofLib.Arm64.Sep.Tactics
import VerifiedLibraries.Musl.Proofs.Math.PowTables
import VerifiedLibraries.Musl.Proofs.Math.Specialcase

/-!
# Verified `pow` (`VerifiedLibraries.Musl.Proofs.Math.Pow`)

ProofLib V5 (`MidProg`) verification of stock musl 1.2.5 AArch64 `pow` (`powCanonAtom`,
261 instructions, 50 acyclic blocks, zero loops, zero stack allocas) against `F64PowRel`
from `VerifiedLibraries.Musl.Proofs.Pure.Math`:

- Exact IEEE-754-2008 §9.2.1 behavior on all special cases (`y = ±0`, `x = 1`, `NaN`,
  `x = -1 ∧ isInf y`, `x = ±0`, `isInf x`, `isInf y`, `x < 0 ∧ ¬isInt y`), and
- Non-NaN result with exact sign `f64Sign x && f64IsOddInt y` on all general finite inputs.

Parameterized over caller-provided `CodeAtom`, `PowRodataBundle` (`__pow_log_data` + `__exp_data`),
and `AbiCallOk` contracts for the 4 tail-callees (`specialcase`, `__math_oflow`, `__math_uflow`,
`__math_invalid`).
-/

set_option autoImplicit false

namespace VerifiedLibraries.Musl.Math

open AtomSep
open AtomSep.ObjLink
open AtomSep.ABI
open AtomSep.ABI.V2
open ProofLib.Arm64.V4
open ProofLib.Arm64.V5
open ProofLib.V4
open ProofLib.Core.V5
open VerifiedLibraries.Musl.Pure

/-! ## 1. Public `.rodata` Bundle, Callee Contracts, & `powSpec` -/

public section

/-- Bundle of the 2 `.rodata` lookup tables (`__pow_log_data` and `__exp_data`) referenced by `pow`. -/
structure PowRodataBundle where
  powLogData : ObjDataAtom
  expData : ObjDataAtom

/-- Canonical `.rodata` bundle for `pow`. -/
@[expose] def PowRodataBundle.canon : PowRodataBundle where
  powLogData := powLogDataCanonAtom
  expData := expDataCanonAtom

/-- Map canonical `pow`, `specialcase`, and `.rodata` `AtomId`s onto caller atoms. -/
@[expose] def PowRodataBundle.idMap (b : PowRodataBundle) (codeId specialcaseId : AtomId)
    (id : AtomId) : AtomId :=
  if id == powAtomId then codeId
  else if id == specialcaseAtomId then specialcaseId
  else if id == powLogDataCanonId then b.powLogData.id
  else if id == expDataCanonId then b.expData.id
  else id

/-- Decidable check that both `.rodata` atoms match the canonical `pow` lookup tables. -/
@[expose] def PowRodataBundle.matchesRodata (b : PowRodataBundle)
    (idMap : AtomId → AtomId) : Bool :=
  matchesRODataAtomTemplate idMap powLogDataCanonAtom b.powLogData &&
  matchesRODataAtomTemplate idMap expDataCanonAtom b.expData

/-- Decidable check that `atom` and `b` match the canonical `pow` code and `.rodata` templates. -/
@[expose] def PowRodataBundle.matchesPow (b : PowRodataBundle) (specialcaseId : AtomId)
    (atom : CodeAtom) : Bool :=
  let idMap := b.idMap atom.id specialcaseId
  matchesCodeAtomTemplate idMap powCanonAtom atom &&
  b.matchesRodata idMap

/-- Loaded `.rodata` separation-logic predicate for `pow`'s two lookup tables. -/
@[expose] def PowRodataBundle.loaded (b : PowRodataBundle) (pl : LinkPlacement) : SepProp :=
  RODataAtomLoaded b.powLogData pl ∗ RODataAtomLoaded b.expData pl

instance instSepPersistentPowRodataBundleLoaded (b : PowRodataBundle) (pl : LinkPlacement) :
    SepPersistent (b.loaded pl) := by
  unfold PowRodataBundle.loaded
  infer_instance

/-- Scaled `binary64` bit-pattern constructed by musl `specialcase` from `(sbits, ki)`.
    Matches `specialcaseScaleBits` in `Specialcase.lean` definitionally. -/
@[expose] def powSpecialcaseScaleBits (sbits ki : BitVec 64) : BitVec 64 :=
  if ki.getLsbD 31 then sbits + 0x3fe0_0000_0000_0000#64
  else sbits + 0xc0f0_0000_0000_0000#64

/-- Precondition for musl `specialcase(tmp, sbits, ki)`.
    Matches `SpecialcasePre` in `Specialcase.lean` definitionally. -/
@[expose] def PowSpecialcasePre (sbits ki tmp : BitVec 64) : Prop :=
  let scale := powSpecialcaseScaleBits sbits ki
  0x0010_0000_0000_0000#64 ≤ f64Abs scale ∧
  f64Abs scale < 0x7fd0_0000_0000_0000#64 ∧
  f64Abs tmp < 0x3fd0_0000_0000_0000#64

/-- Local `AbiSpec` for the `specialcase` tail-callee (matches `specialcaseSpec` definitionally). -/
@[expose] def powSpecialcaseCalleeSpec (scStack : Nat) : AbiSpec where
  stackNeed := scStack
  pre rb := ⌜PowSpecialcasePre rb.x0 rb.x1 (rb.simd.v0.truncate 64)⌝
  post rb rb' :=
    ⌜f64IsNaN (rb'.simd.v0.truncate 64) = false ∧
      f64Sign (rb'.simd.v0.truncate 64) = f64Sign (powSpecialcaseScaleBits rb.x0 rb.x1)⌝

/-- Local `AbiSpec` for `__math_invalid(double)` tail-callee. -/
@[expose] def powMathInvalidCalleeSpec (stackNeed : Nat) : AbiSpec where
  stackNeed := stackNeed
  pre _ := emp
  post _ rb' := ⌜f64IsNaN (rb'.simd.v0.truncate 64) = true⌝

/-- Local `AbiSpec` for `__math_oflow(uint32_t)` tail-callee. -/
@[expose] def powMathOflowCalleeSpec (stackNeed : Nat) : AbiSpec where
  stackNeed := stackNeed
  pre _ := emp
  post rb rb' := ⌜rb'.simd.v0.truncate 64 = mathOflowModel (rb.x0.truncate 32)⌝

/-- Local `AbiSpec` for `__math_uflow(uint32_t)` tail-callee. -/
@[expose] def powMathUflowCalleeSpec (stackNeed : Nat) : AbiSpec where
  stackNeed := stackNeed
  pre _ := emp
  post rb rb' := ⌜rb'.simd.v0.truncate 64 = mathUflowModel (rb.x0.truncate 32)⌝

/-- Stack requirement of `pow` as a function of its four tail-callees' stack requirements. -/
@[expose] def powStackNeed (scStack oflowStack uflowStack invalidStack : Nat) : Nat :=
  max (max scStack oflowStack) (max uflowStack invalidStack)

/-- Public `AbiSpec` for musl `double pow(double x, double y)`. -/
@[expose] def powSpec (stackNeed : Nat) : AbiSpec where
  stackNeed := stackNeed
  pre _ := emp
  post rb rb' :=
    ⌜F64PowRel (rb.simd.v0.truncate 64) (rb.simd.v1.truncate 64) (rb'.simd.v0.truncate 64)⌝

end

/-! ## 2. Private `.rodata` Load & `F64PowRel` Discharge Helpers -/

/-- Little-endian 8-byte `Val.decodeLE .w64` over a slice equals `readU64LE`. -/
private theorem valDecodeLE_w64_eq_readU64LE (bs : List (BitVec 8)) (off : Nat)
    (hBound : off + 8 ≤ bs.length) :
    Val.decodeLE .w64 ((bs.drop off).take 8) = .int .w64 (readU64LE bs off) := by
  have hdrop : 8 ≤ (bs.drop off).length := by simp [List.length_drop]; omega
  rcases h0 : bs.drop off with _ | ⟨b0, t0⟩
  · simp [h0] at hdrop
  rcases h1 : t0 with _ | ⟨b1, t1⟩
  · simp [h0, h1] at hdrop
  rcases h2 : t1 with _ | ⟨b2, t2⟩
  · simp [h0, h1, h2] at hdrop
  rcases h3 : t2 with _ | ⟨b3, t3⟩
  · simp [h0, h1, h2, h3] at hdrop
  rcases h4 : t3 with _ | ⟨b4, t4⟩
  · simp [h0, h1, h2, h3, h4] at hdrop
  rcases h5 : t4 with _ | ⟨b5, t5⟩
  · simp [h0, h1, h2, h3, h4, h5] at hdrop
  rcases h6 : t5 with _ | ⟨b6, t6⟩
  · simp [h0, h1, h2, h3, h4, h5, h6] at hdrop
  rcases h7 : t6 with _ | ⟨b7, t7⟩
  · simp [h0, h1, h2, h3, h4, h5, h6, h7] at hdrop
  have get_eq : ∀ k : Nat, bs.getD (off + k) 0#8 = (bs.drop off).getD k 0#8 := by
    intro k
    simp [List.getD_eq_getElem?_getD, List.getElem?_drop]
  have hb0 : bs.getD (off + 0) 0#8 = b0 := by rw [get_eq 0, h0]; rfl
  have hb1 : bs.getD (off + 1) 0#8 = b1 := by rw [get_eq 1, h0, h1]; rfl
  have hb2 : bs.getD (off + 2) 0#8 = b2 := by rw [get_eq 2, h0, h1, h2]; rfl
  have hb3 : bs.getD (off + 3) 0#8 = b3 := by rw [get_eq 3, h0, h1, h2, h3]; rfl
  have hb4 : bs.getD (off + 4) 0#8 = b4 := by rw [get_eq 4, h0, h1, h2, h3, h4]; rfl
  have hb5 : bs.getD (off + 5) 0#8 = b5 := by rw [get_eq 5, h0, h1, h2, h3, h4, h5]; rfl
  have hb6 : bs.getD (off + 6) 0#8 = b6 := by rw [get_eq 6, h0, h1, h2, h3, h4, h5, h6]; rfl
  have hb7 : bs.getD (off + 7) 0#8 = b7 := by rw [get_eq 7, h0, h1, h2, h3, h4, h5, h6, h7]; rfl
  simp only [readU64LE, packU64LE, hb0, hb1, hb2, hb3, hb4, hb5, hb6, hb7,
    List.take, Val.decodeLE]
  congr 1
  unfold AsmCore.word64OfBytesLE AsmCore.word32OfBytesLE
  apply BitVec.eq_of_toNat_eq
  have hget : ∀ (a0 a1 a2 a3 a4 a5 a6 a7 : BitVec 8),
      [a0, a1, a2, a3, a4, a5, a6, a7].getD 0 0#8 = a0 ∧
      [a0, a1, a2, a3, a4, a5, a6, a7].getD 1 0#8 = a1 ∧
      [a0, a1, a2, a3, a4, a5, a6, a7].getD 2 0#8 = a2 ∧
      [a0, a1, a2, a3, a4, a5, a6, a7].getD 3 0#8 = a3 ∧
      [a0, a1, a2, a3, a4, a5, a6, a7].getD 4 0#8 = a4 ∧
      [a0, a1, a2, a3, a4, a5, a6, a7].getD 5 0#8 = a5 ∧
      [a0, a1, a2, a3, a4, a5, a6, a7].getD 6 0#8 = a6 ∧
      [a0, a1, a2, a3, a4, a5, a6, a7].getD 7 0#8 = a7 :=
    fun _ _ _ _ _ _ _ _ => ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
  have ⟨g0, g1, g2, g3, g4, g5, g6, g7⟩ := hget b0 b1 b2 b3 b4 b5 b6 b7
  simp only [Nat.zero_add, g0, g1, g2, g3, g4, g5, g6, g7,
    BitVec.toNat_append, BitVec.toNat_ofNat, Nat.shiftLeft_eq]
  have h0b := b0.isLt; have h1b := b1.isLt; have h2b := b2.isLt; have h3b := b3.isLt
  have h4b := b4.isLt; have h5b := b5.isLt; have h6b := b6.isLt; have h7b := b7.isLt
  have hOr : ∀ a b k : Nat, a < 2 ^ k → (b * 2 ^ k ||| a) = b * 2 ^ k + a := by
    intro a b k ha
    induction k generalizing a b with
    | zero =>
      have ha0 : a = 0 := by omega
      subst ha0; simp
    | succ k ih =>
      have ha' : a / 2 < 2 ^ k := by omega
      have hdiv : (b * 2 ^ (k + 1) ||| a) / 2 = (b * 2 ^ k ||| a / 2) := by
        rw [Nat.or_div_two]
        have : b * 2 ^ (k + 1) / 2 = b * 2 ^ k := by
          rw [Nat.pow_succ, ← Nat.mul_assoc, Nat.mul_div_cancel _ (by omega)]
        rw [this]
      have hmod : (b * 2 ^ (k + 1) ||| a) % 2 = a % 2 := by
        rw [Nat.or_mod_two]
        have : b * 2 ^ (k + 1) % 2 = 0 := by
          rw [Nat.pow_succ, ← Nat.mul_assoc]; omega
        rw [this]; simp
      have hrec := ih (a / 2) b ha'
      have : b * 2 ^ (k + 1) = 2 * (b * 2 ^ k) := by
        rw [Nat.pow_succ, ← Nat.mul_assoc, Nat.mul_comm (b * 2 ^ k) 2]
      omega
  rw [hOr _ _ 8 (by omega), hOr _ _ 8 (by omega), hOr _ _ 8 (by omega), hOr _ _ 8 (by omega),
      hOr _ _ 8 (by omega), hOr _ _ 8 (by omega)]
  have h32 : (8 + 8 + 8 + 8 : Nat) = 32 := rfl
  rw [h32, hOr _ _ 32 (by omega)]
  rw [Nat.mod_eq_of_lt (by omega)]
  omega

/-- Step an 8-byte `.load .w64` from persistent `.rodata` directly to `readU64LE bs off`. -/
private theorem wpOps_load_rodata
    {A : V4Arch SepProp} {envCtx : A.EnvCtx} {cfg : A.CallCfg}
    {ab : AllocaId → BitVec 64}
    {onExit : AsmCore.Process.ProcessOutcome → List (AsmCore.Effect A.DivW) → Prop}
    {addrVar : VarId} {rest : List Op} {env : List Val} {k : List Val → SepProp}
    {base : BitVec 64} {bs : List (BitVec 8)} {off : Nat} {F : SepProp}
    (hAddr : (envGet env addrVar).as64 = base + BitVec.ofNat 64 off)
    (hBound : off + 8 ≤ bs.length)
    (hCont : A.logic.Entails (A.logic.sepConj (A.logic.ptsTo base .discarded bs) F)
      (wpOps A .erased envCtx cfg ab onExit rest (.int .w64 (readU64LE bs off) :: env) k)) :
    A.logic.Entails (A.logic.sepConj (A.logic.ptsTo base .discarded bs) F)
      (wpOps A .erased envCtx cfg ab onExit (.load .w64 addrVar :: rest) env k) := by
  refine wpOps_load_slice_erased hAddr hBound ?_
  rw [valDecodeLE_w64_eq_readU64LE bs off hBound]
  exact hCont

private theorem mathOflowModel_props (s : BitVec 32) :
    f64IsNaN (mathOflowModel s) = false ∧ f64Sign (mathOflowModel s) = (s != 0#32) := by
  unfold mathOflowModel mathXflowModel mathXflowModelOf
  by_cases hs : s == 0#32
  · rw [ite_eq_left hs]
    have hne : (s != 0#32) = false := by simp [bne, hs]
    rw [hne]
    exact ⟨by decide, by decide⟩
  · rw [ite_eq_right hs]
    have hne : (s != 0#32) = true := by simp [bne, hs]
    rw [hne]
    exact ⟨by decide, by decide⟩

private theorem mathUflowModel_props (s : BitVec 32) :
    f64IsNaN (mathUflowModel s) = false ∧ f64Sign (mathUflowModel s) = (s != 0#32) := by
  unfold mathUflowModel mathXflowModel mathXflowModelOf
  by_cases hs : s == 0#32
  · rw [ite_eq_left hs]
    have hne : (s != 0#32) = false := by simp [bne, hs]
    rw [hne]
    exact ⟨by decide, by decide⟩
  · rw [ite_eq_right hs]
    have hne : (s != 0#32) = true := by simp [bne, hs]
    rw [hne]
    exact ⟨by decide, by decide⟩

private theorem f64IsNaN_false_of_finite {x : BitVec 64} (hFin : f64IsFinite x) :
    f64IsNaN x = false := by
  unfold f64IsNaN
  unfold f64IsFinite at hFin
  simp only [decide_eq_false_iff_not]
  intro hlt
  have h1 : (f64Abs x).toNat < f64PosInf.toNat := hFin
  have h2 : f64PosInf.toNat < (f64Abs x).toNat := hlt
  omega

private theorem f64IsInf_false_of_finite {x : BitVec 64} (hFin : f64IsFinite x) :
    f64IsInf x = false := by
  unfold f64IsInf
  unfold f64IsFinite at hFin
  simp only [beq_eq_false_iff_ne]
  intro heq
  have h1 : (f64Abs x).toNat < f64PosInf.toNat := hFin
  rw [heq] at h1
  omega

private theorem f64CmpEq_one_iff (x : BitVec 64) : f64CmpEq x f64One = true ↔ x = f64One := by
  unfold f64CmpEq
  have h1 : f64IsNaN f64One = false := by decide
  have h2 : f64IsZero f64One = false := by decide
  simp only [h1, h2, Bool.and_false, Bool.or_false]
  constructor
  · intro h
    cases hnx : f64IsNaN x
    · simp [hnx] at h; exact h
    · simp [hnx] at h
  · intro h; subst h; decide

private theorem f64CmpEq_negOne_iff (x : BitVec 64) : f64CmpEq x f64NegOne = true ↔ x = f64NegOne := by
  unfold f64CmpEq
  have h1 : f64IsNaN f64NegOne = false := by decide
  have h2 : f64IsZero f64NegOne = false := by decide
  simp only [h1, h2, Bool.and_false, Bool.or_false]
  constructor
  · intro h
    cases hnx : f64IsNaN x
    · simp [hnx] at h; exact h
    · simp [hnx] at h
  · intro h; subst h; decide

private theorem f64PowRel_of_y_zero {x y : BitVec 64} (hy : f64IsZero y = true) :
    F64PowRel x y f64One := by
  unfold F64PowRel; simp [hy]

private theorem f64PowRel_of_x_one {x y : BitVec 64} (hx : x = f64One) :
    F64PowRel x y f64One := by
  unfold F64PowRel; simp [(f64CmpEq_one_iff x).mpr hx]

private theorem f64PowRel_of_nan {x y r : BitVec 64}
    (hYnz : f64IsZero y = false) (hXne1 : x ≠ f64One)
    (hNan : f64IsNaN x = true ∨ f64IsNaN y = true) (hR : f64IsNaN r = true) :
    F64PowRel x y r := by
  unfold F64PowRel
  have h1 : f64CmpEq x f64One = false := by
    cases h : f64CmpEq x f64One
    · rfl
    · exact absurd ((f64CmpEq_one_iff x).mp h) hXne1
  have h2 : (f64IsNaN x || f64IsNaN y) = true := by
    rcases hNan with h | h <;> simp [h]
  simp [hYnz, h1, h2, hR]

private theorem f64PowRel_of_general {x y r : BitVec 64}
    (hFinX : f64IsFinite x) (hXnz : f64IsZero x = false) (hXne1 : x ≠ f64One)
    (hFinY : f64IsFinite y) (hYnz : f64IsZero y = false)
    (hNegInt : f64Sign x = true → f64IsInt y = true)
    (hRnan : f64IsNaN r = false) (hRsign : f64Sign r = (f64Sign x && f64IsOddInt y)) :
    F64PowRel x y r := by
  unfold F64PowRel
  have hX1 : f64CmpEq x f64One = false := by
    cases h : f64CmpEq x f64One; · rfl
    exact absurd ((f64CmpEq_one_iff x).mp h) hXne1
  have hXnan : f64IsNaN x = false := f64IsNaN_false_of_finite hFinX
  have hYnan : f64IsNaN y = false := f64IsNaN_false_of_finite hFinY
  have hXinf : f64IsInf x = false := f64IsInf_false_of_finite hFinX
  have hYinf : f64IsInf y = false := f64IsInf_false_of_finite hFinY
  have hNeg : (f64Sign x && !f64IsInt y) = false := by
    cases hs : f64Sign x
    · rfl
    · simp [hNegInt hs]
  simp [hYnz, hX1, hXnan, hYnan, hXnz, hXinf, hYinf, hNeg, hRnan, hRsign]

private theorem f64PowRel_of_neg_nonint {x y r : BitVec 64}
    (hFinX : f64IsFinite x) (hXnz : f64IsZero x = false)
    (hFinY : f64IsFinite y) (hYnz : f64IsZero y = false)
    (hNegX : f64Sign x = true) (hNotInt : f64IsInt y = false)
    (hR : f64IsNaN r = true) :
    F64PowRel x y r := by
  unfold F64PowRel
  have hXne1 : x ≠ f64One := by
    intro h; subst h; revert hNegX; decide
  have hX1 : f64CmpEq x f64One = false := by
    cases h : f64CmpEq x f64One; · rfl
    exact absurd ((f64CmpEq_one_iff x).mp h) hXne1
  have hXnan : f64IsNaN x = false := f64IsNaN_false_of_finite hFinX
  have hYnan : f64IsNaN y = false := f64IsNaN_false_of_finite hFinY
  have hXinf : f64IsInf x = false := f64IsInf_false_of_finite hFinX
  have hYinf : f64IsInf y = false := f64IsInf_false_of_finite hFinY
  simp [hYnz, hX1, hXnan, hYnan, hXnz, hXinf, hYinf, hNegX, hNotInt, hR]

private theorem powLogInlineHiLo_one : powLogInlineHiLo f64One = (f64PosZero, f64PosZero) := by
  decide +kernel

private theorem fpMul64_finite_posZero_isZero {y : BitVec 64} (hFinY : f64IsFinite y) :
    f64IsZero (Arm64.fpMul64 y f64PosZero) = true := by
  have hFin0 : f64IsFinite f64PosZero := by
    unfold f64IsFinite; show (f64Abs f64PosZero).toNat < f64PosInf.toNat; decide
  have hVal0 : f64Val f64PosZero = 0 := by decide
  have hMulPos : ∀ a b : Nat, 0 < 2 ^ a * 2 ^ b := fun _ _ =>
    Nat.mul_pos (Nat.pow_pos Nat.zero_lt_two) (Nat.pow_pos Nat.zero_lt_two)
  have hPosBig : (f64Val y * f64Val f64PosZero).natAbs < 2 ^ 2097 * 2 ^ 1074 := by
    rw [hVal0, Int.mul_zero, Int.natAbs_zero]
    exact hMulPos 2097 1074
  have hPosSub : (f64Val y * f64Val f64PosZero).natAbs < 2 ^ 52 * 2 ^ 1074 := by
    rw [hVal0, Int.mul_zero, Int.natAbs_zero]
    exact hMulPos 52 1074
  have ⟨_, _, hBody⟩ := fpMul64_finite_props hFinY hFin0
  have ⟨hFinR, hSub, _⟩ := hBody hPosBig
  have hErr := hSub hPosSub
  rw [hVal0, Int.mul_zero, Int.sub_zero] at hErr
  have hCancel2 : ∀ (k : Nat) (z : Int), 2 * ((2 : Int) ^ k * z).natAbs ≤ 2 ^ k → z = 0 := by
    intro k z h
    have h2 : (2 : Int).natAbs = 2 := rfl
    rw [Int.natAbs_mul, Int.natAbs_pow, h2] at h
    have hS : 0 < 2 ^ k := Nat.pow_pos Nat.zero_lt_two
    have h1 : (2 * z.natAbs) * 2 ^ k ≤ 1 * 2 ^ k := by
      rw [Nat.one_mul, Nat.mul_assoc, Nat.mul_comm z.natAbs (2 ^ k)]; exact h
    have h2' : 2 * z.natAbs ≤ 1 := Nat.le_of_mul_le_mul_right h1 hS
    exact Int.natAbs_eq_zero.mp (by omega)
  exact (f64Val_eq_zero_iff hFinR).mp (hCancel2 1074 _ hErr)

private theorem fpAdd64_one_of_isZero {z : BitVec 64} (hz : f64IsZero z = true) :
    Arm64.fpAdd64 f64One z = f64One := by
  have hAbs : f64Abs z = 0#64 := beq_iff_eq.mp hz
  have hOr : z = f64PosZero ∨ z = f64NegZero := by
    have hEq := congrArg BitVec.toNat hAbs
    unfold f64Abs at hEq
    simp only [BitVec.toNat_and, BitVec.toNat_ofNat] at hEq
    have hlt := z.isLt
    have hAnd : z.toNat &&& (2 ^ 63 - 1) = z.toNat % 2 ^ 63 := Nat.and_two_pow_sub_one_eq_mod _ 63
    have hMask : 0x7fff_ffff_ffff_ffff = 2 ^ 63 - 1 := by decide
    rw [hMask, hAnd] at hEq
    by_cases hs : z.toNat < 2 ^ 63
    · left; apply BitVec.eq_of_toNat_eq; unfold f64PosZero; simp; omega
    · right; apply BitVec.eq_of_toNat_eq; unfold f64NegZero; simp; omega
  rcases hOr with rfl | rfl <;> decide

private theorem f64IsZero_false_of_inf {y : BitVec 64} (hy : f64IsInf y = true) :
    f64IsZero y = false := by
  unfold f64IsZero f64IsInf at *
  have heq : f64Abs y = f64PosInf := beq_iff_eq.mp hy
  rw [heq]; decide

private theorem f64IsNaN_false_of_inf {y : BitVec 64} (hy : f64IsInf y = true) :
    f64IsNaN y = false := by
  unfold f64IsNaN f64IsInf at *
  have heq : f64Abs y = f64PosInf := beq_iff_eq.mp hy
  rw [heq]; decide

private theorem f64PowRel_of_negOne_inf {x y : BitVec 64}
    (hx : x = f64NegOne) (hy : f64IsInf y = true) :
    F64PowRel x y f64One := by
  unfold F64PowRel
  have hyz : f64IsZero y = false := f64IsZero_false_of_inf hy
  have hx1 : f64CmpEq x f64One = false := by subst hx; decide
  have hxnan : f64IsNaN x = false := by subst hx; decide
  have hynan : f64IsNaN y = false := f64IsNaN_false_of_inf hy
  have hxneg1 : f64CmpEq x f64NegOne = true := by subst hx; decide
  simp [hyz, hx1, hxnan, hynan, hxneg1, hy]

private theorem f64IsOddInt_of_inf {y : BitVec 64} (hy : f64IsInf y = true) :
    f64IsOddInt y = false := by
  have heq : f64Abs y = f64PosInf := beq_iff_eq.mp hy
  have hOr : y = f64PosInf ∨ y = f64NegInf := by
    have hEq := congrArg BitVec.toNat heq
    unfold f64Abs f64PosInf at hEq
    simp only [BitVec.toNat_and, BitVec.toNat_ofNat] at hEq
    have hlt := y.isLt
    have hAnd : y.toNat &&& (2 ^ 63 - 1) = y.toNat % 2 ^ 63 := Nat.and_two_pow_sub_one_eq_mod _ 63
    have hMask : 0x7fff_ffff_ffff_ffff = 2 ^ 63 - 1 := by decide
    rw [hMask, hAnd] at hEq
    by_cases hs : y.toNat < 2 ^ 63
    · left; apply BitVec.eq_of_toNat_eq; unfold f64PosInf; simp; omega
    · right; apply BitVec.eq_of_toNat_eq; unfold f64NegInf; simp; omega
  rcases hOr with rfl | rfl <;> decide

private theorem f64CmpLt_posZero_iff {y : BitVec 64}
    (hYnan : f64IsNaN y = false) (hYnz : f64IsZero y = false) :
    f64CmpLt y f64PosZero = f64Sign y := by
  unfold f64CmpLt
  have h0nan : f64IsNaN f64PosZero = false := by decide
  have h0z : f64IsZero f64PosZero = true := by decide
  have h0s : f64Sign f64PosZero = false := by decide
  simp only [hYnan, h0nan, Bool.or_false, hYnz, h0z, Bool.false_and, h0s]
  cases hs : f64Sign y
  · simp only [Bool.false_eq_true, ↓reduceIte, bne_self_eq_false, Bool.not_false,
      decide_eq_false_iff_not]
    have h0n : f64PosZero.toNat = 0 := by decide
    omega
  · simp

private theorem f64PowRel_of_inf_y {x y r : BitVec 64}
    (hy : f64IsInf y = true) (hXnan : f64IsNaN x = false)
    (hXne1 : x ≠ f64One) (hXneNeg1 : x ≠ f64NegOne)
    (hR : r = if (decide (f64Abs x < f64One) != f64Sign y) then f64PosZero else f64PosInf) :
    F64PowRel x y r := by
  have hyz : f64IsZero y = false := f64IsZero_false_of_inf hy
  have hynan : f64IsNaN y = false := f64IsNaN_false_of_inf hy
  have hx1 : f64CmpEq x f64One = false := by
    cases h : f64CmpEq x f64One; · rfl
    exact absurd ((f64CmpEq_one_iff x).mp h) hXne1
  have hxneg1 : f64CmpEq x f64NegOne = false := by
    cases h : f64CmpEq x f64NegOne; · rfl
    exact absurd ((f64CmpEq_negOne_iff x).mp h) hXneNeg1
  have hOdd : f64IsOddInt y = false := f64IsOddInt_of_inf hy
  have hYlt : f64CmpLt y f64PosZero = f64Sign y := f64CmpLt_posZero_iff hynan hyz
  have hAbsNe1 : f64Abs x ≠ f64One := by
    intro hAbs
    have hEq := congrArg BitVec.toNat hAbs
    unfold f64Abs f64One at hEq
    simp only [BitVec.toNat_and, BitVec.toNat_ofNat] at hEq
    have hlt := x.isLt
    have hAnd : x.toNat &&& (2 ^ 63 - 1) = x.toNat % 2 ^ 63 := Nat.and_two_pow_sub_one_eq_mod _ 63
    have hMask : 0x7fff_ffff_ffff_ffff = 2 ^ 63 - 1 := by decide
    rw [hMask, hAnd] at hEq
    by_cases hsign : x.toNat < 2 ^ 63
    · apply hXne1; apply BitVec.eq_of_toNat_eq; unfold f64One; simp; omega
    · apply hXneNeg1; apply BitVec.eq_of_toNat_eq; unfold f64NegOne; simp; omega
  unfold F64PowRel
  simp only [hyz, hx1, Bool.or_false, hXnan, hynan, hxneg1, Bool.false_and]
  by_cases hXz : f64IsZero x = true
  · have hAbs0 : f64Abs x = 0#64 := beq_iff_eq.mp hXz
    have hLt1 : decide (f64Abs x < f64One) = true := by rw [hAbs0]; decide
    simp only [hXz, ↓reduceIte, hYlt, hOdd, Bool.and_false]
    rw [hR, hLt1]
    cases f64Sign y <;> decide
  · have hXzf : f64IsZero x = false := Bool.eq_false_iff.mpr hXz
    simp only [hXzf, Bool.false_eq_true, ↓reduceIte]
    by_cases hXinf : f64IsInf x = true
    · have hAbsInf : f64Abs x = f64PosInf := beq_iff_eq.mp hXinf
      have hLt1 : decide (f64Abs x < f64One) = false := by rw [hAbsInf]; decide
      simp only [hXinf, ↓reduceIte, hYlt, hOdd]
      rw [hR, hLt1]
      cases f64Sign x <;> cases f64Sign y <;> decide
    · have hXinff : f64IsInf x = false := Bool.eq_false_iff.mpr hXinf
      simp only [hXinff, Bool.false_eq_true, ↓reduceIte, hy]
      have hOneLtAx : f64CmpLt f64One (f64Abs x) = !decide (f64Abs x < f64One) := by
        unfold f64CmpLt
        have h1nan : f64IsNaN f64One = false := by decide
        have h1z : f64IsZero f64One = false := by decide
        have h1s : f64Sign f64One = false := by decide
        have hAxNan : f64IsNaN (f64Abs x) = false := by
          unfold f64IsNaN; rw [f64Abs_idempotent]; exact hXnan
        have hAxS : f64Sign (f64Abs x) = false := by
          unfold f64Sign f64Abs
          simp
        simp only [h1nan, hAxNan, Bool.or_false, h1z, Bool.false_and, h1s, hAxS,
          bne_self_eq_false, Bool.false_eq_true, Bool.not_false, ↓reduceIte]
        by_cases hlt : f64Abs x < f64One
        · have hnot : ¬(f64One.toNat < (f64Abs x).toNat) := by
            have h1 : (f64Abs x).toNat < f64One.toNat := hlt; omega
          simp [hlt, hnot]
        · have hgt : f64One.toNat < (f64Abs x).toNat := by
            have h1 : ¬((f64Abs x).toNat < f64One.toNat) := hlt
            have h2 : (f64Abs x).toNat ≠ f64One.toNat := fun heq => hAbsNe1 (BitVec.eq_of_toNat_eq heq)
            omega
          simp [hlt, hgt]
      rw [hOneLtAx, hR]
      cases decide (f64Abs x < f64One) <;> cases f64Sign y <;> rfl

private theorem f64PowRel_of_x_zero_or_inf {x y r : BitVec 64}
    (hXor : f64IsZero x = true ∨ f64IsInf x = true)
    (hFinY : f64IsFinite y) (hYnz : f64IsZero y = false)
    (hR : r =
      let base := if f64IsZero x then
                    (if f64Sign y then f64PackInf (f64Sign x && f64IsOddInt y)
                     else f64PackZero (f64Sign x && f64IsOddInt y))
                  else
                    (if f64Sign y then f64PackZero (f64Sign x && f64IsOddInt y)
                     else f64PackInf (f64Sign x && f64IsOddInt y))
      base) :
    F64PowRel x y r := by
  have hYnan : f64IsNaN y = false := f64IsNaN_false_of_finite hFinY
  have hYinf : f64IsInf y = false := f64IsInf_false_of_finite hFinY
  have hYlt : f64CmpLt y f64PosZero = f64Sign y := f64CmpLt_posZero_iff hYnan hYnz
  rcases hXor with hXz | hXinf
  · have hAbs0 : f64Abs x = 0#64 := beq_iff_eq.mp hXz
    have hXne1 : x ≠ f64One := by
      intro h; subst h; revert hAbs0; decide
    have hx1 : f64CmpEq x f64One = false := by
      cases h : f64CmpEq x f64One; · rfl
      exact absurd ((f64CmpEq_one_iff x).mp h) hXne1
    have hXnan : f64IsNaN x = false := by unfold f64IsNaN; rw [hAbs0]; decide
    unfold F64PowRel
    simp only [hYnz, hx1, Bool.or_false, hXnan, hYnan, hYinf, Bool.and_false,
      hXz, hYlt, Bool.false_eq_true, ↓reduceIte]
    rw [hR]; simp only [hXz, ↓reduceIte]
    cases f64Sign y <;> rfl
  · have hAbsInf : f64Abs x = f64PosInf := beq_iff_eq.mp hXinf
    have hXne1 : x ≠ f64One := by
      intro h; subst h; revert hAbsInf; decide
    have hx1 : f64CmpEq x f64One = false := by
      cases h : f64CmpEq x f64One; · rfl
      exact absurd ((f64CmpEq_one_iff x).mp h) hXne1
    have hXnan : f64IsNaN x = false := by unfold f64IsNaN; rw [hAbsInf]; decide
    have hXnz : f64IsZero x = false := by unfold f64IsZero; rw [hAbsInf]; decide
    unfold F64PowRel
    simp only [hYnz, hx1, Bool.or_false, hXnan, hYnan, hYinf, Bool.and_false,
      hXnz, hXinf, hYlt, Bool.false_eq_true, ↓reduceIte]
    rw [hR]; simp only [hXnz, Bool.false_eq_true, ↓reduceIte]
    cases f64Sign x <;> cases f64Sign y <;> simp [f64PackZero, f64PackInf]

/-! ## 3. ProofLib V5 Callee Specs, Environment, & `MidBlockCtx` Setup -/

private def powV4Spec : V4CallSpec SepProp where
  cc := 0
  pre args :=
    match args with
    | [.v128 _, .v128 _] => emp
    | _ => ⌜False⌝
  post args rets :=
    match args, rets with
    | [.v128 x, .v128 y], [.v128 r] =>
        ⌜F64PowRel (x.truncate 64) (y.truncate 64) (r.truncate 64)⌝
    | _, _ => ⌜False⌝

private def specialcaseV4Spec : V4CallSpec SepProp where
  cc := 1
  pre args :=
    match args with
    | [.int .w64 sbits, .int .w64 ki, .v128 tmp] =>
        ⌜PowSpecialcasePre sbits ki (tmp.truncate 64)⌝
    | _ => ⌜False⌝
  post args rets :=
    match args, rets with
    | [.int .w64 sbits, .int .w64 ki, .v128 _], [.v128 r] =>
        ⌜f64IsNaN (r.truncate 64) = false ∧
          f64Sign (r.truncate 64) = f64Sign (powSpecialcaseScaleBits sbits ki)⌝
    | _, _ => ⌜False⌝

private def oflowV4Spec : V4CallSpec SepProp where
  cc := 2
  pre _ := emp
  post args rets :=
    match args, rets with
    | [.int .w64 s], [.v128 r] =>
        ⌜r.truncate 64 = mathOflowModel (s.truncate 32)⌝
    | _, _ => ⌜False⌝

private def uflowV4Spec : V4CallSpec SepProp where
  cc := 2
  pre _ := emp
  post args rets :=
    match args, rets with
    | [.int .w64 s], [.v128 r] =>
        ⌜r.truncate 64 = mathUflowModel (s.truncate 32)⌝
    | _, _ => ⌜False⌝

private def invalidV4Spec : V4CallSpec SepProp where
  cc := 3
  pre _ := emp
  post _ rets :=
    match rets with
    | [.v128 r] => ⌜f64IsNaN (r.truncate 64) = true⌝
    | _ => ⌜False⌝

/-- Symbol ID for `pow` itself inside its single-function `MidProg` (disjoint from `0..5`). -/
private def powSelfSym : SymId := 6

private def powSymAddr (pl : LinkPlacement) (s : SymId) : BitVec 64 :=
  match s with
  | 0 => pl.symAddr "__pow_log_data"
  | 1 => pl.symAddr "__exp_data"
  | 2 => pl.atomAddr specialcaseAtomId
  | 3 => pl.symAddr "__math_oflow"
  | 4 => pl.symAddr "__math_uflow"
  | 5 => pl.symAddr "__math_invalid"
  | 6 => pl.atomAddr powCanonAtom.id
  | _ => 0#64

private def powBaseEnv (pl : LinkPlacement) : Arm64EnvCtx where
  symAddr := powSymAddr pl
  calls := fun _ _ _ => False
  callsInd := fun _ _ _ => False
  callConvs := VerifiedLibraries.Musl.Generated.MathPowV4.pow_ccTable

private def powExt (pl : LinkPlacement) : Arm64EnvCtx :=
  ((((powBaseEnv pl).withCall 2 1 specialcaseV4Spec).withCall 3 2 oflowV4Spec).withCall 4 2 uflowV4Spec).withCall 5 3 invalidV4Spec

private def powStackOf (scStack oflowStack uflowStack invalidStack : Nat) (s : SymId) : Nat :=
  match s with
  | 2 => scStack
  | 3 => oflowStack
  | 4 => uflowStack
  | 5 => invalidStack
  | 6 => powStackNeed scStack oflowStack uflowStack invalidStack
  | _ => 0

private def powMidFn : MidFn where
  fn := VerifiedLibraries.Musl.Generated.MathPowV4.pow_l2
  cc := 0
  abPred := FrameChunksAbLayout
    VerifiedLibraries.Musl.Generated.MathPowV4.pow_hints.frameSize
    VerifiedLibraries.Musl.Generated.MathPowV4.pow_hints.chunks

private def powProg : MidProg :=
  MidProg.add MidProg.empty powSelfSym powMidFn

private theorem pow_ccTable_lookup_0 :
    VerifiedLibraries.Musl.Generated.MathPowV4.pow_ccTable.lookup 0 =
      some (aapcs64CallConv 0 0 2 1 false) := by decide

private theorem pow_ccTable_lookup_1 :
    VerifiedLibraries.Musl.Generated.MathPowV4.pow_ccTable.lookup 1 =
      some (aapcs64CallConv 2 0 1 1 false) := by decide

private theorem pow_ccTable_lookup_2 :
    VerifiedLibraries.Musl.Generated.MathPowV4.pow_ccTable.lookup 2 =
      some (aapcs64CallConv 1 0 0 1 false) := by decide

private theorem pow_ccTable_lookup_3 :
    VerifiedLibraries.Musl.Generated.MathPowV4.pow_ccTable.lookup 3 =
      some (aapcs64CallConv 0 0 1 1 false) := by decide

private theorem powExtSound
    {onExit : AsmCore.Process.ProcessOutcome → Prop}
    {pl : LinkPlacement} {ctx : SepProp} [SepPersistent ctx]
    {scStack oflowStack uflowStack invalidStack : Nat}
    (hSc : AbiCallOk onExit (pl.atomAddr specialcaseAtomId) ctx (powSpecialcaseCalleeSpec scStack) .sysv)
    (hOflow : AbiCallOk onExit (pl.symAddr "__math_oflow") ctx (powMathOflowCalleeSpec oflowStack) .sysv)
    (hUflow : AbiCallOk onExit (pl.symAddr "__math_uflow") ctx (powMathUflowCalleeSpec uflowStack) .sysv)
    (hInvalid : AbiCallOk onExit (pl.symAddr "__math_invalid") ctx (powMathInvalidCalleeSpec invalidStack) .sysv) :
    Arm64ExtSound onExit ctx (powExt pl) (powStackOf scStack oflowStack uflowStack invalidStack) .sysv := by
  have hBase : Arm64ExtSound onExit ctx (powBaseEnv pl)
      (powStackOf scStack oflowStack uflowStack invalidStack) .sysv := by
    intro _ _ _ _ _ hFalse; exact False.elim hFalse
  have hSig1 : ∃ sig, callConvToCallSig? (aapcs64CallConv 2 0 1 1 false) scStack .sysv = some sig :=
    ⟨_, rfl⟩
  have hSig2o : ∃ sig, callConvToCallSig? (aapcs64CallConv 1 0 0 1 false) oflowStack .sysv = some sig :=
    ⟨_, rfl⟩
  have hSig2u : ∃ sig, callConvToCallSig? (aapcs64CallConv 1 0 0 1 false) uflowStack .sysv = some sig :=
    ⟨_, rfl⟩
  have hSig3 : ∃ sig, callConvToCallSig? (aapcs64CallConv 0 0 1 1 false) invalidStack .sysv = some sig :=
    ⟨_, rfl⟩
  rcases hSig1 with ⟨sig1, hSig1⟩
  rcases hSig2o with ⟨sig2o, hSig2o⟩
  rcases hSig2u with ⟨sig2u, hSig2u⟩
  rcases hSig3 with ⟨sig3, hSig3⟩
  have hFnSc : ctx ⊢ FnSpecAt onExit (powSymAddr pl 2) (V4CallSpec.toCallSpec sig1 specialcaseV4Spec) := by
    refine ProofLib.Arm64.V4.Bridges.fnSpecAt_of_abiCallOk_v4 hSig1 (Nat.le_refl _) ?_ ?_ hSc
    · intro rb; exact Entails.refl _
    · intro rb rb'; exact Entails.refl _
  have hFnOf : ctx ⊢ FnSpecAt onExit (powSymAddr pl 3) (V4CallSpec.toCallSpec sig2o oflowV4Spec) := by
    refine ProofLib.Arm64.V4.Bridges.fnSpecAt_of_abiCallOk_v4 hSig2o (Nat.le_refl _) ?_ ?_ hOflow
    · intro rb; exact Entails.refl _
    · intro rb rb'; exact Entails.refl _
  have hFnUf : ctx ⊢ FnSpecAt onExit (powSymAddr pl 4) (V4CallSpec.toCallSpec sig2u uflowV4Spec) := by
    refine ProofLib.Arm64.V4.Bridges.fnSpecAt_of_abiCallOk_v4 hSig2u (Nat.le_refl _) ?_ ?_ hUflow
    · intro rb; exact Entails.refl _
    · intro rb rb'; exact Entails.refl _
  have hFnInv : ctx ⊢ FnSpecAt onExit (powSymAddr pl 5) (V4CallSpec.toCallSpec sig3 invalidV4Spec) := by
    refine ProofLib.Arm64.V4.Bridges.fnSpecAt_of_abiCallOk_v4 hSig3 (Nat.le_refl _) ?_ ?_ hInvalid
    · intro rb; exact Entails.refl _
    · intro rb rb'; exact Entails.refl _
  have h1 := arm64ExtSound_withCall (sym := 2) hBase pow_ccTable_lookup_1 hSig1 hFnSc
  have h2 := arm64ExtSound_withCall (sym := 3) h1 pow_ccTable_lookup_2 hSig2o hFnOf
  have h3 := arm64ExtSound_withCall (sym := 4) h2 pow_ccTable_lookup_2 hSig2u hFnUf
  exact arm64ExtSound_withCall (sym := 5) h3 pow_ccTable_lookup_3 hSig3 hFnInv

/-! ## 4. Bottom-Up ProofLib V5 `MidBlockCtx` Proofs -/

private abbrev powRodataPts (pl : LinkPlacement) : SepProp :=
  ptsTo (pl.symAddr "__pow_log_data") .discarded powLogDataCanonAtom.bytes ∗
  ptsTo (pl.symAddr "__exp_data") .discarded expDataCanonAtom.bytes

private abbrev powPost (x y : BitVec 64) (rets : List Val) : SepProp :=
  match rets with
  | [.v128 r] => ⌜F64PowRel x y (r.truncate 64)⌝
  | _ => ⌜False⌝

private abbrev powCtx (pl : LinkPlacement) (onExit : AsmCore.Process.ProcessOutcome → Prop)
    (ab : AllocaId → BitVec 64) (x y : BitVec 64) : MidBlockCtx arm64V4Arch .erased where
  prog := powProg
  ext := powExt pl
  cfg := { tlsBase := 0#64 }
  onExit := fun o _ => onExit o
  fn := VerifiedLibraries.Musl.Generated.MathPowV4.pow_l2
  ab := ab
  post := fun rets => |==> (midAllocaRes arm64V4Arch.logic [] ab ∗ powPost x y rets)
  tailPost := powPost x y

private theorem powExt_calls_specialcase (pl : LinkPlacement) :
    (powExt pl).calls 2 1 specialcaseV4Spec :=
  Or.inr (Or.inr (Or.inr (Or.inl ⟨rfl, rfl, rfl⟩)))

private theorem powExt_calls_oflow (pl : LinkPlacement) :
    (powExt pl).calls 3 2 oflowV4Spec :=
  Or.inr (Or.inr (Or.inl ⟨rfl, rfl, rfl⟩))

private theorem powExt_calls_uflow (pl : LinkPlacement) :
    (powExt pl).calls 4 2 uflowV4Spec :=
  Or.inr (Or.inl ⟨rfl, rfl, rfl⟩)

private theorem powExt_calls_invalid (pl : LinkPlacement) :
    (powExt pl).calls 5 3 invalidV4Spec :=
  Or.inl ⟨rfl, rfl, rfl⟩

private theorem trunc64_zext128 (x : BitVec 64) : (x.zeroExtend 128).truncate 64 = x := by
  apply BitVec.eq_of_toNat_eq; simp

private theorem evalFp2Op64_mul (a b : BitVec 64) : Arm64.evalFp2Op64 0#4 a b = Arm64.fpMul64 a b := rfl
private theorem evalFp2Op64_div (a b : BitVec 64) : Arm64.evalFp2Op64 1#4 a b = Arm64.fpDiv64 a b := rfl
private theorem evalFp2Op64_add (a b : BitVec 64) : Arm64.evalFp2Op64 2#4 a b = Arm64.fpAdd64 a b := rfl
private theorem evalFp2Op64_sub (a b : BitVec 64) : Arm64.evalFp2Op64 3#4 a b = Arm64.fpSub64 a b := rfl

private theorem pow_rodata_ret {pl : LinkPlacement} {ab : AllocaId → BitVec 64}
    {x y : BitVec 64} {r : BitVec 128}
    (hRel : F64PowRel x y (r.truncate 64)) :
    powRodataPts pl ⊢ |==> (midAllocaRes arm64V4Arch.logic [] ab ∗ powPost x y [.v128 r]) := by
  refine Entails.trans ?_ (bupd_intro _)
  simp only [midAllocaRes, midAllocaResAux, powPost]
  change powRodataPts pl ⊢ (emp ∗ ⌜F64PowRel x y (r.truncate 64)⌝)
  rw [emp_sepConj]
  exact pure_intro hRel

private theorem pow_blk17_ok {pl : LinkPlacement} {onExit : AsmCore.Process.ProcessOutcome → Prop}
    {ab : AllocaId → BitVec 64} {x y : BitVec 64} {v : BitVec 128}
    (hRel : F64PowRel x y (v.truncate 64)) :
    powRodataPts pl ⊢ (powCtx pl onExit ab x y).wpBlk 17 [.v128 v] := by
  prog_enter
  prog_steps_block
  apply pow_rodata_ret
  simpa [trunc64_zext128] using hRel

private theorem pow_tail_pure_elim {φ : Prop} {Q : SepProp} (h : φ → emp ⊢ Q) :
    (⌜φ⌝ ∗ emp) ⊢ Q := by
  rw [sepConj_emp]; exact pure_elim h

private theorem pow_rodata_to_emp (pl : LinkPlacement) : powRodataPts pl ⊢ emp := by
  ipm enter; ipm frame!

private theorem pow_blk18_ok {pl : LinkPlacement} {onExit : AsmCore.Process.ProcessOutcome → Prop}
    {ab : AllocaId → BitVec 64} {x y : BitVec 64} {tmp : BitVec 128} {sbits ki : BitVec 64}
    (hPre : PowSpecialcasePre sbits ki (tmp.truncate 64))
    (hPost : ∀ r : BitVec 64,
      f64IsNaN r = false →
      f64Sign r = f64Sign (powSpecialcaseScaleBits sbits ki) →
      F64PowRel x y r) :
    powRodataPts pl ⊢ (powCtx pl onExit ab x y).wpBlk 18 [.v128 tmp, .int .w64 sbits, .int .w64 ki] := by
  prog_enter
  prog_steps_block
  refine arm64WpProgTerm_tailCall_ext (F := emp) (rfl : powProg.fns 2 = none)
    (powExt_calls_specialcase pl) ?_ ?_
  · dsimp only [envGetList, List.map, envGet, List.getD, List.getElem?_cons_zero,
      List.getElem?_cons_succ, Option.getD_some, specialcaseV4Spec]
    rw [sepConj_emp]
    exact pure_intro hPre
  · intro rets
    rcases rets with _ | ⟨r, _ | _⟩
    · dsimp only [envGetList, List.map, envGet, List.getD, List.getElem?_cons_zero,
        List.getElem?_cons_succ, Option.getD_some, specialcaseV4Spec]
      exact pow_tail_pure_elim False.elim
    · cases r with
      | v128 rv =>
        dsimp only [envGetList, List.map, envGet, List.getD, List.getElem?_cons_zero,
          List.getElem?_cons_succ, Option.getD_some, specialcaseV4Spec, powPost]
        exact pow_tail_pure_elim (fun ⟨hn, hs⟩ => pure_intro (hPost (rv.truncate 64) hn hs))
      | int _ _ =>
        dsimp only [envGetList, List.map, envGet, List.getD, List.getElem?_cons_zero,
          List.getElem?_cons_succ, Option.getD_some, specialcaseV4Spec]
        exact pow_tail_pure_elim False.elim
      | bool _ =>
        dsimp only [envGetList, List.map, envGet, List.getD, List.getElem?_cons_zero,
          List.getElem?_cons_succ, Option.getD_some, specialcaseV4Spec]
        exact pow_tail_pure_elim False.elim
    · cases r <;> dsimp only [envGetList, List.map, envGet, List.getD, List.getElem?_cons_zero,
        List.getElem?_cons_succ, Option.getD_some, specialcaseV4Spec] <;>
      exact pow_tail_pure_elim False.elim

private theorem pow_blk28_ok {pl : LinkPlacement} {onExit : AsmCore.Process.ProcessOutcome → Prop}
    {ab : AllocaId → BitVec 64} {x y : BitVec 64} {s : BitVec 64}
    (hPost : F64PowRel x y (mathOflowModel (s.truncate 32))) :
    powRodataPts pl ⊢ (powCtx pl onExit ab x y).wpBlk 28 [.int .w64 s] := by
  prog_enter
  prog_steps_block
  refine arm64WpProgTerm_tailCall_ext (F := emp) (rfl : powProg.fns 3 = none)
    (powExt_calls_oflow pl) ?_ ?_
  · dsimp only [envGetList, List.map, envGet, List.getD, List.getElem?_cons_zero,
      Option.getD_some, oflowV4Spec]; rw [sepConj_emp]; exact pow_rodata_to_emp pl
  · intro rets
    rcases rets with _ | ⟨r, _ | _⟩
    · dsimp only [envGetList, List.map, envGet, List.getD, List.getElem?_cons_zero,
        Option.getD_some, oflowV4Spec]; exact pow_tail_pure_elim False.elim
    · cases r with
      | v128 rv =>
        dsimp only [envGetList, List.map, envGet, List.getD, List.getElem?_cons_zero,
          Option.getD_some, oflowV4Spec, powPost]
        exact pow_tail_pure_elim (fun hr => by rw [hr]; exact pure_intro hPost)
      | int _ _ =>
        dsimp only [envGetList, List.map, envGet, List.getD, List.getElem?_cons_zero,
          Option.getD_some, oflowV4Spec]; exact pow_tail_pure_elim False.elim
      | bool _ =>
        dsimp only [envGetList, List.map, envGet, List.getD, List.getElem?_cons_zero,
          Option.getD_some, oflowV4Spec]; exact pow_tail_pure_elim False.elim
    · cases r <;> dsimp only [envGetList, List.map, envGet, List.getD, List.getElem?_cons_zero,
        Option.getD_some, oflowV4Spec] <;> exact pow_tail_pure_elim False.elim

private theorem pow_blk31_ok {pl : LinkPlacement} {onExit : AsmCore.Process.ProcessOutcome → Prop}
    {ab : AllocaId → BitVec 64} {x y : BitVec 64} {s : BitVec 64}
    (hPost : F64PowRel x y (mathUflowModel (s.truncate 32))) :
    powRodataPts pl ⊢ (powCtx pl onExit ab x y).wpBlk 31 [.int .w64 s] := by
  prog_enter
  prog_steps_block
  refine arm64WpProgTerm_tailCall_ext (F := emp) (rfl : powProg.fns 4 = none)
    (powExt_calls_uflow pl) ?_ ?_
  · dsimp only [envGetList, List.map, envGet, List.getD, List.getElem?_cons_zero,
      Option.getD_some, uflowV4Spec]; rw [sepConj_emp]; exact pow_rodata_to_emp pl
  · intro rets
    rcases rets with _ | ⟨r, _ | _⟩
    · dsimp only [envGetList, List.map, envGet, List.getD, List.getElem?_cons_zero,
        Option.getD_some, uflowV4Spec]; exact pow_tail_pure_elim False.elim
    · cases r with
      | v128 rv =>
        dsimp only [envGetList, List.map, envGet, List.getD, List.getElem?_cons_zero,
          Option.getD_some, uflowV4Spec, powPost]
        exact pow_tail_pure_elim (fun hr => by rw [hr]; exact pure_intro hPost)
      | int _ _ =>
        dsimp only [envGetList, List.map, envGet, List.getD, List.getElem?_cons_zero,
          Option.getD_some, uflowV4Spec]; exact pow_tail_pure_elim False.elim
      | bool _ =>
        dsimp only [envGetList, List.map, envGet, List.getD, List.getElem?_cons_zero,
          Option.getD_some, uflowV4Spec]; exact pow_tail_pure_elim False.elim
    · cases r <;> dsimp only [envGetList, List.map, envGet, List.getD, List.getElem?_cons_zero,
        Option.getD_some, uflowV4Spec] <;> exact pow_tail_pure_elim False.elim

private theorem pow_blk33_ok {pl : LinkPlacement} {onExit : AsmCore.Process.ProcessOutcome → Prop}
    {ab : AllocaId → BitVec 64} {x y : BitVec 64} {v : BitVec 128}
    (hPost : ∀ r : BitVec 64, f64IsNaN r = true → F64PowRel x y r) :
    powRodataPts pl ⊢ (powCtx pl onExit ab x y).wpBlk 33 [.v128 v] := by
  prog_enter
  prog_steps_block
  refine arm64WpProgTerm_tailCall_ext (F := emp) (rfl : powProg.fns 5 = none)
    (powExt_calls_invalid pl) ?_ ?_
  · dsimp only [envGetList, List.map, envGet, List.getD, List.getElem?_cons_zero,
      Option.getD_some, invalidV4Spec]; rw [sepConj_emp]; exact pow_rodata_to_emp pl
  · intro rets
    rcases rets with _ | ⟨r, _ | _⟩
    · dsimp only [envGetList, List.map, envGet, List.getD, List.getElem?_cons_zero,
        Option.getD_some, invalidV4Spec]; exact pow_tail_pure_elim False.elim
    · cases r with
      | v128 rv =>
        dsimp only [envGetList, List.map, envGet, List.getD, List.getElem?_cons_zero,
          Option.getD_some, invalidV4Spec, powPost]
        exact pow_tail_pure_elim (fun hr => pure_intro (hPost (rv.truncate 64) hr))
      | int _ _ =>
        dsimp only [envGetList, List.map, envGet, List.getD, List.getElem?_cons_zero,
          Option.getD_some, invalidV4Spec]; exact pow_tail_pure_elim False.elim
      | bool _ =>
        dsimp only [envGetList, List.map, envGet, List.getD, List.getElem?_cons_zero,
          Option.getD_some, invalidV4Spec]; exact pow_tail_pure_elim False.elim
    · cases r <;> dsimp only [envGetList, List.map, envGet, List.getD, List.getElem?_cons_zero,
        Option.getD_some, invalidV4Spec] <;> exact pow_tail_pure_elim False.elim

private theorem wpOps_load_powLog
    {pl : LinkPlacement} {onExit : AsmCore.Process.ProcessOutcome → Prop}
    {ab : AllocaId → BitVec 64} {x y : BitVec 64}
    {addrVar : VarId} {rest : List Op} {env : List Val} {k : List Val → SepProp}
    (off : Nat) (v : BitVec 64) (hv : readU64LE powLogDataCanonAtom.bytes off = v)
    (hAddr : (envGet env addrVar).as64 = pl.symAddr "__pow_log_data" + BitVec.ofNat 64 off)
    (hBound : off + 8 ≤ powLogDataCanonAtom.bytes.length)
    (hCont : powRodataPts pl ⊢
      wpOps (progArch arm64V4Arch .erased (powCtx pl onExit ab x y).prog (powCtx pl onExit ab x y).ext
        (powCtx pl onExit ab x y).cfg (powCtx pl onExit ab x y).onExit)
        .erased (powCtx pl onExit ab x y).ext (powCtx pl onExit ab x y).cfg
        (powCtx pl onExit ab x y).ab (powCtx pl onExit ab x y).onExit
        rest (.int .w64 v :: env) k) :
    powRodataPts pl ⊢
      wpOps (progArch arm64V4Arch .erased (powCtx pl onExit ab x y).prog (powCtx pl onExit ab x y).ext
        (powCtx pl onExit ab x y).cfg (powCtx pl onExit ab x y).onExit)
        .erased (powCtx pl onExit ab x y).ext (powCtx pl onExit ab x y).cfg
        (powCtx pl onExit ab x y).ab (powCtx pl onExit ab x y).onExit
        (.load .w64 addrVar :: rest) env k := by
  refine wpOps_load_rodata (A := progArch arm64V4Arch .erased (powCtx pl onExit ab x y).prog
    (powCtx pl onExit ab x y).ext (powCtx pl onExit ab x y).cfg (powCtx pl onExit ab x y).onExit)
    hAddr hBound ?_
  rw [hv]
  exact hCont

private theorem wpOps_load_exp
    {pl : LinkPlacement} {onExit : AsmCore.Process.ProcessOutcome → Prop}
    {ab : AllocaId → BitVec 64} {x y : BitVec 64}
    {addrVar : VarId} {rest : List Op} {env : List Val} {k : List Val → SepProp}
    (off : Nat) (v : BitVec 64) (hv : readU64LE expDataCanonAtom.bytes off = v)
    (hAddr : (envGet env addrVar).as64 = pl.symAddr "__exp_data" + BitVec.ofNat 64 off)
    (hBound : off + 8 ≤ expDataCanonAtom.bytes.length)
    (hCont : powRodataPts pl ⊢
      wpOps (progArch arm64V4Arch .erased (powCtx pl onExit ab x y).prog (powCtx pl onExit ab x y).ext
        (powCtx pl onExit ab x y).cfg (powCtx pl onExit ab x y).onExit)
        .erased (powCtx pl onExit ab x y).ext (powCtx pl onExit ab x y).cfg
        (powCtx pl onExit ab x y).ab (powCtx pl onExit ab x y).onExit
        rest (.int .w64 v :: env) k) :
    powRodataPts pl ⊢
      wpOps (progArch arm64V4Arch .erased (powCtx pl onExit ab x y).prog (powCtx pl onExit ab x y).ext
        (powCtx pl onExit ab x y).cfg (powCtx pl onExit ab x y).onExit)
        .erased (powCtx pl onExit ab x y).ext (powCtx pl onExit ab x y).cfg
        (powCtx pl onExit ab x y).ab (powCtx pl onExit ab x y).onExit
        (.load .w64 addrVar :: rest) env k := by
  change (ptsTo (pl.symAddr "__pow_log_data") .discarded powLogDataCanonAtom.bytes ∗
    ptsTo (pl.symAddr "__exp_data") .discarded expDataCanonAtom.bytes) ⊢ _
  rw [sepConj_comm]
  refine wpOps_load_rodata (A := progArch arm64V4Arch .erased (powCtx pl onExit ab x y).prog
    (powCtx pl onExit ab x y).ext (powCtx pl onExit ab x y).cfg (powCtx pl onExit ab x y).onExit)
    hAddr hBound ?_
  rw [hv]
  change (ptsTo (pl.symAddr "__exp_data") .discarded expDataCanonAtom.bytes ∗
    ptsTo (pl.symAddr "__pow_log_data") .discarded powLogDataCanonAtom.bytes) ⊢ _
  rw [sepConj_comm]
  exact hCont

private theorem pow_blk5_ok {pl : LinkPlacement} {onExit : AsmCore.Process.ProcessOutcome → Prop}
    {ab : AllocaId → BitVec 64} {x y : BitVec 64} {tmpv : BitVec 128} {sbits : BitVec 64}
    (hRel : F64PowRel x y (Arm64.fpAdd64 sbits (Arm64.fpMul64 sbits (tmpv.truncate 64)))) :
    powRodataPts pl ⊢ (powCtx pl onExit ab x y).wpBlk 5 [.v128 tmpv, .int .w64 sbits] := by
  prog_enter
  prog_steps_block
  apply pow_rodata_ret
  simpa [trunc64_zext128, evalFp2Op64_add, evalFp2Op64_mul] using hRel

private theorem pow_exp_tab_addr (base ki : BitVec 64) (c : Nat) :
    base + ((ki &&& 127#64) <<< 4) + BitVec.ofNat 64 c =
      base + BitVec.ofNat 64 (c + 16 * (ki &&& 127#64).toNat) := by
  rw [BitVec.add_assoc]
  congr 1
  apply BitVec.eq_of_toNat_eq
  simp only [BitVec.toNat_add, BitVec.toNat_shiftLeft, BitVec.toNat_and, BitVec.toNat_ofNat]
  have h127 : 127 % 2 ^ 64 = 2 ^ 7 - 1 := by decide
  rw [h127, Nat.and_two_pow_sub_one_eq_mod]
  have hmod : ki.toNat % 128 < 128 := Nat.mod_lt _ (by decide)
  have hsh : (ki.toNat % 128) <<< 4 = 16 * (ki.toNat % 128) := by
    rw [Nat.shiftLeft_eq]; omega
  rw [hsh]
  omega

private theorem expData_bytes_length : expDataCanonAtom.bytes.length = 2160 := by decide +kernel
private theorem powLogData_bytes_length : powLogDataCanonAtom.bytes.length = 4168 := by decide +kernel

/-- Prevent exponential AST duplication in straight-line FP blocks by binding any `BitVec 64`
    subexpression with a fresh variable + equality hypothesis (keeps kernel checking O(n)). -/
private theorem wpOps_bind_head_v128
    {A : V4Arch SepProp} {envCtx : A.EnvCtx} {cfg : A.CallCfg}
    {ab : AllocaId → BitVec 64}
    {onExit : AsmCore.Process.ProcessOutcome → List (AsmCore.Effect A.DivW) → Prop}
    {ops : List Op} {v : BitVec 64} {env : List Val} {k : List Val → SepProp} {P : SepProp}
    (h : ∀ w : BitVec 64, w = v →
      P ⊢ wpOps A .erased envCtx cfg ab onExit ops (.v128 (w.zeroExtend 128) :: env) k) :
    P ⊢ wpOps A .erased envCtx cfg ab onExit ops (.v128 (v.zeroExtend 128) :: env) k :=
  h v rfl

private theorem wpOps_bind_head_i64
    {A : V4Arch SepProp} {envCtx : A.EnvCtx} {cfg : A.CallCfg}
    {ab : AllocaId → BitVec 64}
    {onExit : AsmCore.Process.ProcessOutcome → List (AsmCore.Effect A.DivW) → Prop}
    {ops : List Op} {v : BitVec 64} {env : List Val} {k : List Val → SepProp} {P : SepProp}
    (h : ∀ w : BitVec 64, w = v →
      P ⊢ wpOps A .erased envCtx cfg ab onExit ops (.int .w64 w :: env) k) :
    P ⊢ wpOps A .erased envCtx cfg ab onExit ops (.int .w64 v :: env) k :=
  h v rfl

private theorem and_127_toNat_lt (x : BitVec 64) : (x &&& 127#64).toNat < 128 := by
  simp only [BitVec.toNat_and, BitVec.toNat_ofNat]
  have h127 : 127 % 2 ^ 64 = 2 ^ 7 - 1 := by decide
  rw [h127, Nat.and_two_pow_sub_one_eq_mod]
  exact Nat.mod_lt _ (by decide)

private theorem expData_bound_le {off : Nat} (h : off + 8 ≤ 2160) :
    off + 8 ≤ expDataCanonAtom.bytes.length := by
  rw [expData_bytes_length]; exact h

private theorem powLogData_bound_le {off : Nat} (h : off + 8 ≤ 4168) :
    off + 8 ≤ powLogDataCanonAtom.bytes.length := by
  rw [powLogData_bytes_length]; exact h

private theorem expData_bound_tab {c idx : Nat} (hc : c ≤ 120) (hidx : idx < 128) :
    (c + 16 * idx) + 8 ≤ expDataCanonAtom.bytes.length := by
  rw [expData_bytes_length]; omega

private theorem powLogData_bound_tab {c idx : Nat} (hc : c ≤ 96) (hidx : idx < 128) :
    (c + 32 * idx) + 8 ≤ powLogDataCanonAtom.bytes.length := by
  rw [powLogData_bytes_length]; omega

private theorem powExpInline_eq (d0 tlo : BitVec 64) (w0 : BitVec 32)
    (ki kd r : BitVec 64) (idx : Nat)
    (hki : ki = Arm64.fpAdd64 (Arm64.fpMul64 expInvLn2N d0) expShift)
    (hkd : kd = Arm64.fpSub64 ki expShift)
    (hidx : idx = (ki &&& 127#64).toNat)
    (hr : r = Arm64.fpAdd64 (Arm64.fpAdd64 (Arm64.fpAdd64 d0 (Arm64.fpMul64 kd expNegLn2HiN))
      (Arm64.fpMul64 kd expNegLn2LoN)) tlo) :
    powExpInline d0 tlo w0 =
      (expTabSbits idx + (BitVec.zeroExtend 64 (ki.truncate 32 + w0) <<< 45),
       ki,
       Arm64.fpAdd64 (Arm64.fpAdd64 (Arm64.fpAdd64 (expTabTail idx) r)
         (Arm64.fpMul64 (Arm64.fpMul64 r r) (Arm64.fpAdd64 expPoly0 (Arm64.fpMul64 r expPoly1))))
         (Arm64.fpMul64 (Arm64.fpMul64 (Arm64.fpMul64 r r) (Arm64.fpMul64 r r))
           (Arm64.fpAdd64 expPoly2 (Arm64.fpMul64 r expPoly3)))) := by
  subst hki hkd hidx hr; rfl

private theorem pow_blk4_step {pl : LinkPlacement} {onExit : AsmCore.Process.ProcessOutcome → Prop}
    {ab : AllocaId → BitVec 64} {x y : BitVec 64}
    {d0v tlov : BitVec 128} {w8v w0v : BitVec 64}
    (hK : ∀ (kd kdv rv tmpv sbits : BitVec 64),
      kd = Arm64.fpAdd64 (Arm64.fpMul64 expInvLn2N (d0v.truncate 64)) expShift →
      kdv = Arm64.fpSub64 kd expShift →
      rv = Arm64.fpAdd64
        (Arm64.fpAdd64 (Arm64.fpAdd64 (d0v.truncate 64) (Arm64.fpMul64 kdv expNegLn2HiN))
          (Arm64.fpMul64 kdv expNegLn2LoN)) (tlov.truncate 64) →
      tmpv = Arm64.fpAdd64
        (Arm64.fpAdd64 (Arm64.fpAdd64 (expTabTail (kd &&& 127#64).toNat) rv)
          (Arm64.fpMul64 (Arm64.fpMul64 rv rv) (Arm64.fpAdd64 expPoly0 (Arm64.fpMul64 rv expPoly1))))
        (Arm64.fpMul64 (Arm64.fpMul64 (Arm64.fpMul64 rv rv) (Arm64.fpMul64 rv rv))
          (Arm64.fpAdd64 expPoly2 (Arm64.fpMul64 rv expPoly3))) →
      sbits = expTabSbits (kd &&& 127#64).toNat +
        (BitVec.zeroExtend 64 (kd.truncate 32 + w0v.truncate 32) <<< 45) →
      powRodataPts pl ⊢
        if (w8v.truncate 32 == 0#32) = true then
          (powCtx pl onExit ab x y).wpBlk 18 [.v128 (tmpv.zeroExtend 128), .int .w64 sbits, .int .w64 kd]
        else
          (powCtx pl onExit ab x y).wpBlk 5 [.v128 (tmpv.zeroExtend 128), .int .w64 sbits]) :
    powRodataPts pl ⊢ (powCtx pl onExit ab x y).wpBlk 4
      [.v128 d0v, .v128 tlov, .int .w64 w8v, .int .w64 w0v] := by
  prog_enter
  prog_pure
  refine wpOps_load_exp 0 expInvLn2N rfl (by
    change pl.symAddr "__exp_data" = pl.symAddr "__exp_data" + 0#64; simp)
    (expData_bound_le (by decide)) ?_
  prog_steps_block
  refine wpOps_load_exp 8 expShift rfl (by
    change pl.symAddr "__exp_data" + 8#64 = pl.symAddr "__exp_data" + 8#64; rfl)
    (expData_bound_le (by decide)) ?_
  prog_steps_block
  refine wpOps_load_exp 16 expNegLn2HiN rfl (by
    change pl.symAddr "__exp_data" + 16#64 = pl.symAddr "__exp_data" + 16#64; rfl)
    (expData_bound_le (by decide)) ?_
  prog_steps_block
  refine wpOps_load_exp 24 expNegLn2LoN rfl (by
    change pl.symAddr "__exp_data" + 24#64 = pl.symAddr "__exp_data" + 24#64; rfl)
    (expData_bound_le (by decide)) ?_
  prog_isa_raw; prog_isa_raw; prog_isa_raw
  refine wpOps_bind_head_v128 fun kd hkd => ?_
  prog_isa_raw
  refine wpOps_bind_head_v128 fun kdv hkdv => ?_
  prog_steps_block
  refine wpOps_load_exp 32 expPoly0 rfl (by
    change pl.symAddr "__exp_data" + 32#64 = pl.symAddr "__exp_data" + 32#64; rfl)
    (expData_bound_le (by decide)) ?_
  prog_steps_block
  refine wpOps_load_exp 56 expPoly3 rfl (by
    change pl.symAddr "__exp_data" + 56#64 = pl.symAddr "__exp_data" + 56#64; rfl)
    (expData_bound_le (by decide)) ?_
  prog_isa_raw; prog_isa_raw
  refine wpOps_bind_head_v128 fun rv hrv => ?_
  prog_steps_block
  refine wpOps_load_exp 40 expPoly1 rfl (by
    change pl.symAddr "__exp_data" + 40#64 = pl.symAddr "__exp_data" + 40#64; rfl)
    (expData_bound_le (by decide)) ?_
  prog_steps_block
  refine wpOps_load_exp 48 expPoly2 rfl (by
    change pl.symAddr "__exp_data" + 48#64 = pl.symAddr "__exp_data" + 48#64; rfl)
    (expData_bound_le (by decide)) ?_
  prog_steps_block
  refine wpOps_load_exp (120 + 16 * (kd &&& 127#64).toNat) (expTabSbits (kd &&& 127#64).toNat) rfl (by
    dsimp only [envGet, List.getD, List.getElem?_cons_zero, Option.getD_some, Val.as64]
    simp only [trunc64_zext128]
    exact pow_exp_tab_addr (pl.symAddr "__exp_data") kd 120)
    (expData_bound_tab (by decide) (and_127_toNat_lt kd)) ?_
  prog_steps_block
  refine wpOps_load_exp (112 + 16 * (kd &&& 127#64).toNat) (expTabTail (kd &&& 127#64).toNat) rfl (by
    dsimp only [envGet, List.getD, List.getElem?_cons_zero, Option.getD_some, Val.as64]
    simp only [trunc64_zext128]
    exact pow_exp_tab_addr (pl.symAddr "__exp_data") kd 112)
    (expData_bound_tab (by decide) (and_127_toNat_lt kd)) ?_
  prog_isa_raw; prog_pure_n 4; prog_isa_raw; prog_isa_raw
  refine wpOps_bind_head_v128 fun r4v hr4v => ?_
  prog_pure_n 3
  refine wpOps_bind_head_i64 fun sbitsv hsbitsv => ?_
  prog_isa_raw
  refine wpOps_bind_head_v128 fun u1 hu1 => ?_
  prog_isa_raw
  refine wpOps_bind_head_v128 fun u2 hu2 => ?_
  prog_isa_raw
  refine wpOps_bind_head_v128 fun u3 hu3 => ?_
  prog_isa_raw
  refine wpOps_bind_head_v128 fun u4 hu4 => ?_
  prog_isa_raw
  refine wpOps_bind_head_v128 fun tmpv htmpv => ?_
  prog_steps_block
  have hkd_eq : kd = Arm64.fpAdd64 (Arm64.fpMul64 expInvLn2N (d0v.truncate 64)) expShift := by
    rw [hkd]; simp only [trunc64_zext128, evalFp2Op64_add, evalFp2Op64_mul]
  have hkdv_eq : kdv = Arm64.fpSub64 kd expShift := by
    rw [hkdv]; simp only [trunc64_zext128, evalFp2Op64_sub]
  have hrv_eq : rv = Arm64.fpAdd64
      (Arm64.fpAdd64 (Arm64.fpAdd64 (d0v.truncate 64) (Arm64.fpMul64 kdv expNegLn2HiN))
        (Arm64.fpMul64 kdv expNegLn2LoN)) (tlov.truncate 64) := by
    rw [hrv]; simp only [trunc64_zext128, evalFp2Op64_add, evalFp2Op64_mul]
  have hr4v_eq : r4v = Arm64.fpMul64 (Arm64.fpMul64 rv rv) (Arm64.fpMul64 rv rv) := by
    rw [hr4v]; simp only [trunc64_zext128, evalFp2Op64_mul]
  have hu1_eq : u1 = Arm64.fpMul64 (Arm64.fpMul64 rv rv) (Arm64.fpAdd64 expPoly0 (Arm64.fpMul64 rv expPoly1)) := by
    rw [hu1]; simp only [trunc64_zext128, evalFp2Op64_add, evalFp2Op64_mul]
  have hu2_eq : u2 = Arm64.fpAdd64 expPoly2 (Arm64.fpMul64 rv expPoly3) := by
    rw [hu2]; simp only [trunc64_zext128, evalFp2Op64_add, evalFp2Op64_mul]
  have hu4_eq : u4 = Arm64.fpMul64 r4v u2 := by
    rw [hu4]; simp only [trunc64_zext128, evalFp2Op64_mul]
  have hu3_eq : u3 = Arm64.fpAdd64 (Arm64.fpAdd64 (expTabTail (kd &&& 127#64).toNat) rv) u1 := by
    rw [hu3, evalFp2Op64_add, trunc64_zext128, trunc64_zext128, evalFp2Op64_add,
      trunc64_zext128, trunc64_zext128]
  have htmpv_eq : tmpv = Arm64.fpAdd64
      (Arm64.fpAdd64 (Arm64.fpAdd64 (expTabTail (kd &&& 127#64).toNat) rv)
        (Arm64.fpMul64 (Arm64.fpMul64 rv rv) (Arm64.fpAdd64 expPoly0 (Arm64.fpMul64 rv expPoly1))))
      (Arm64.fpMul64 (Arm64.fpMul64 (Arm64.fpMul64 rv rv) (Arm64.fpMul64 rv rv))
        (Arm64.fpAdd64 expPoly2 (Arm64.fpMul64 rv expPoly3))) := by
    rw [htmpv, evalFp2Op64_add, trunc64_zext128, trunc64_zext128, hu3_eq, hu4_eq, hu1_eq, hu2_eq, hr4v_eq]
  have hsbits_eq : sbitsv = expTabSbits (kd &&& 127#64).toNat +
      (BitVec.zeroExtend 64 (kd.truncate 32 + w0v.truncate 32) <<< 45) := by
    rw [hsbitsv, trunc64_zext128]
  have hGoal := hK kd kdv rv tmpv sbitsv hkd_eq hkdv_eq hrv_eq htmpv_eq hsbits_eq
  rw [trunc64_zext128]
  exact hGoal

private theorem pow_blk4_ok {pl : LinkPlacement} {onExit : AsmCore.Process.ProcessOutcome → Prop}
    {ab : AllocaId → BitVec 64} {x y : BitVec 64}
    {d0v tlov : BitVec 128} {w8v w0v : BitVec 64}
    (hExpD0 : ((d0v.truncate 64).toNat >>> 52) % 2048 < 0x409)
    (hFlag : w8v.truncate 32 ≠ 0#32 → ((d0v.truncate 64).toNat >>> 52) % 2048 ≤ 0x407)
    (hFlagZero : w8v.truncate 32 = 0#32 → ((d0v.truncate 64).toNat >>> 52) % 2048 = 0x408)
    (hFinTlo : f64IsFinite (tlov.truncate 64))
    (hTloB : (f64Val (tlov.truncate 64)).natAbs < 2 ^ 1044)
    (hw0 : w0v.truncate 32 = 0#32 ∨ w0v.truncate 32 = 0x40000#32)
    (hGeneral : ∀ r : BitVec 64, f64IsNaN r = false →
      f64Sign r = (w0v.truncate 32 != 0#32) → F64PowRel x y r) :
    powRodataPts pl ⊢ (powCtx pl onExit ab x y).wpBlk 4
      [.v128 d0v, .v128 tlov, .int .w64 w8v, .int .w64 w0v] := by
  refine pow_blk4_step fun kd kdv rv tmpv sbits hkd hkdv hrv htmpv hsbits => ?_
  have hSpec := pow_exp_inline_spec (d0 := d0v.truncate 64) (tlo := tlov.truncate 64)
    (w0 := w0v.truncate 32) hExpD0 hFinTlo hTloB hw0
  rw [powExpInline_eq (d0v.truncate 64) (tlov.truncate 64) (w0v.truncate 32)
    kd kdv rv (kd &&& 127#64).toNat hkd hkdv rfl hrv] at hSpec
  dsimp only at hSpec
  rw [← htmpv, ← hsbits] at hSpec
  rcases hSpec with ⟨_, _, hTmpAbs, hFast, hSlow⟩
  split
  · rename_i hCond
    have hw8eq : w8v.truncate 32 = 0#32 := beq_iff_eq.mp hCond
    have ⟨hLo, hHi, hScSign⟩ := hSlow (hFlagZero hw8eq)
    apply pow_blk18_ok
    · have hScEq : ∀ a b, powSpecialcaseScaleBits a b = specialcaseScaleBits a b := fun _ _ => rfl
      simp only [PowSpecialcasePre, hScEq, trunc64_zext128]
      exact ⟨hLo, hHi, hTmpAbs⟩
    · intro r hRnan hRsign
      apply hGeneral r hRnan
      rw [hRsign]
      have hScEq : ∀ a b, powSpecialcaseScaleBits a b = specialcaseScaleBits a b := fun _ _ => rfl
      rw [hScEq]
      exact hScSign
  · rename_i hCond
    have hw8ne : w8v.truncate 32 ≠ 0#32 := by
      intro heq; simp [heq] at hCond
    have ⟨_, _, _, _, hRnan, hRsign⟩ := hFast (hFlag hw8ne)
    apply pow_blk5_ok
    simp only [trunc64_zext128]
    exact hGeneral _ hRnan hRsign

private theorem vfpExpandImm64_one :
    AsmCore.vfpExpandImm64 112#8 = f64One := by decide

private theorem vfpExpandImm64_negOne :
    AsmCore.vfpExpandImm64 112#8 ^^^ 0x8000_0000_0000_0000#64 = f64NegOne := by decide

private theorem evalFp1Op64_neg (a : BitVec 64) : Arm64.evalFp1Op64 2#6 a = f64Neg a := rfl

private theorem expBits_toNat (v : BitVec 64) :
    (((v >>> 52) &&& 0x7ff#64).truncate 32).toNat = (v.toNat >>> 52) % 2048 := by
  simp only [BitVec.truncate_eq_setWidth, BitVec.toNat_setWidth, BitVec.toNat_and,
    BitVec.toNat_ushiftRight, BitVec.toNat_ofNat]
  have h2047 : 0x7ff % 2 ^ 64 = 2 ^ 11 - 1 := by decide
  rw [h2047, Nat.and_two_pow_sub_one_eq_mod]
  have hlt : (v.toNat >>> 52) % 2048 < 2 ^ 32 := Nat.lt_trans (Nat.mod_lt _ (by decide)) (by decide)
  exact Nat.mod_eq_of_lt hlt

private theorem exp_zero_of_f64IsZero {v : BitVec 64} (hz : f64IsZero v = true) :
    (v.toNat >>> 52) % 2048 = 0 := by
  unfold f64IsZero f64Abs at hz
  have hEq : (v &&& 0x7fff_ffff_ffff_ffff#64) = 0#64 := beq_iff_eq.mp hz
  have hNat : (v &&& 0x7fff_ffff_ffff_ffff#64).toNat = 0 := by rw [hEq]; rfl
  simp only [BitVec.toNat_and, BitVec.toNat_ofNat] at hNat
  have hm : 0x7fff_ffff_ffff_ffff % 2 ^ 64 = 2 ^ 63 - 1 := by decide
  rw [hm, Nat.and_two_pow_sub_one_eq_mod] at hNat
  have hlt := v.isLt
  have hsh : v.toNat >>> 52 = v.toNat / 2 ^ 52 := Nat.shiftRight_eq_div_pow _ _
  rw [hsh]
  omega

private theorem pow_blk15_ok {pl : LinkPlacement} {onExit : AsmCore.Process.ProcessOutcome → Prop}
    {ab : AllocaId → BitVec 64} {x y : BitVec 64}
    {d0v tlov : BitVec 128} {w8v x9v w0v : BitVec 64}
    (hw8 : w8v = (d0v.truncate 64 >>> 52) &&& 0x7ff#64)
    (hRange : ((d0v.truncate 64).toNat >>> 52) % 2048 < 0x3c9 ∨
      0x408 ≤ ((d0v.truncate 64).toNat >>> 52) % 2048)
    (hTlo : ((d0v.truncate 64).toNat >>> 52) % 2048 < 0x409 →
      f64IsFinite (tlov.truncate 64) ∧ (f64Val (tlov.truncate 64)).natAbs < 2 ^ 1044)
    (hw0 : w0v.truncate 32 = 0#32 ∨ w0v.truncate 32 = 0x40000#32)
    (hCase : (x = f64One ∧ w0v.truncate 32 = 0#32 ∧ f64IsZero (d0v.truncate 64) = true) ∨
      (∀ r : BitVec 64, f64IsNaN r = false →
        f64Sign r = (w0v.truncate 32 != 0#32) → F64PowRel x y r)) :
    powRodataPts pl ⊢ (powCtx pl onExit ab x y).wpBlk 15
      [.v128 d0v, .v128 tlov, .int .w64 w8v, .int .w64 x9v, .int .w64 w0v] := by
  have hw8Nat : (w8v.truncate 32).toNat = ((d0v.truncate 64).toNat >>> 52) % 2048 := by
    rw [hw8]; exact expBits_toNat (d0v.truncate 64)
  prog_enter
  prog_steps_block
  split
  · rename_i hHi
    have hGt3c8 : 0x3c8 < ((d0v.truncate 64).toNat >>> 52) % 2048 := by
      have h1 : (0x3c8#32 : BitVec 32) < w8v.truncate 32 := by
        simpa [BitVec.ult_iff_lt] using hHi
      rw [BitVec.lt_def] at h1; rw [← hw8Nat]; exact h1
    have hGe408 : 0x408 ≤ ((d0v.truncate 64).toNat >>> 52) % 2048 := by
      rcases hRange with hLt | hGe
      · omega
      · exact hGe
    have hGeneral : ∀ r : BitVec 64, f64IsNaN r = false →
        f64Sign r = (w0v.truncate 32 != 0#32) → F64PowRel x y r := by
      rcases hCase with ⟨_, _, hz⟩ | hG
      · exfalso; have := exp_zero_of_f64IsZero hz; omega
      · exact hG
    prog_enter
    prog_steps_block
    split
    · rename_i hOvf
      prog_enter
      prog_steps_block
      split
      · apply pow_blk31_ok
        have ⟨hNan, hSign⟩ := mathUflowModel_props (w0v.truncate 32)
        exact hGeneral _ hNan hSign
      · apply pow_blk28_ok
        have ⟨hNan, hSign⟩ := mathOflowModel_props (w0v.truncate 32)
        exact hGeneral _ hNan hSign
    · rename_i hNotOvf
      have hEq408 : ((d0v.truncate 64).toNat >>> 52) % 2048 = 0x408 := by
        have hLt409 : (w8v.truncate 32).toNat < 0x409 := by
          have h1 : ¬ ((0x409#32 : BitVec 32) ≤ w8v.truncate 32) := by
            intro hle; apply hNotOvf
            simpa [BitVec.ule_iff_le] using hle
          rw [BitVec.le_def] at h1; simp only [BitVec.toNat_ofNat] at h1; omega
        omega
      have ⟨hFinTlo, hTloB⟩ := hTlo (by omega)
      prog_enter
      prog_pure
      prog_term
      refine pow_blk4_ok (by omega) (fun hne => absurd rfl hne) (fun _ => hEq408)
        hFinTlo hTloB hw0 hGeneral
  · rename_i hNotHi
    have hLe3c8 : ((d0v.truncate 64).toNat >>> 52) % 2048 ≤ 0x3c8 := by
      have h1 : ¬ ((0x3c8#32 : BitVec 32) < w8v.truncate 32) := by
        intro hlt; apply hNotHi
        simpa [BitVec.ult_iff_lt] using hlt
      rw [BitVec.lt_def] at h1; simp only [BitVec.toNat_ofNat] at h1; omega
    prog_enter
    prog_steps_block
    prog_steps_block
    apply pow_rodata_ret
    simp only [trunc64_zext128, vfpExpandImm64_one, evalFp2Op64_add, evalFp1Op64_neg]
    rcases hCase with ⟨hx1, hw0z, hd0z⟩ | hGeneral
    · subst hx1
      have h1 : Arm64.fpAdd64 f64One (d0v.truncate 64) = f64One := fpAdd64_one_of_isZero hd0z
      have hCond : (w0v.truncate 32 == 0#32) = true := beq_iff_eq.mpr hw0z
      simp only [hCond, ↓reduceIte, trunc64_zext128, h1]
      exact f64PowRel_of_x_one rfl
    · have ⟨hFinD0, hSmallD0⟩ := pow_y_mul_log_tiny_bound hLe3c8
      have ⟨hNanAdd, hSignAdd⟩ := fpAdd64_one_small_pos hFinD0 hSmallD0
      by_cases hw0z : w0v.truncate 32 = 0#32
      · have hCond : (w0v.truncate 32 == 0#32) = true := beq_iff_eq.mpr hw0z
        have hNeq : (w0v.truncate 32 != 0#32) = false := by simp [hw0z]
        simp only [hCond, ↓reduceIte, trunc64_zext128]
        exact hGeneral _ hNanAdd (by rw [hSignAdd, hNeq])
      · have hCond : (w0v.truncate 32 == 0#32) = false := beq_false_of_ne hw0z
        have hNeq : (w0v.truncate 32 != 0#32) = true := bne_iff_ne.mpr hw0z
        simp only [hCond, Bool.false_eq_true, ↓reduceIte, trunc64_zext128]
        have hNanNeg : f64IsNaN (f64Neg (Arm64.fpAdd64 f64One (d0v.truncate 64))) = false := by
          rw [f64IsNaN_neg]; exact hNanAdd
        have hSignNeg : f64Sign (f64Neg (Arm64.fpAdd64 f64One (d0v.truncate 64))) = true := by
          rw [f64Sign_neg, hSignAdd]; rfl
        exact hGeneral _ hNanNeg (by rw [hSignNeg, hNeq])

private theorem pow_log_tab_addr (base x8_1 : BitVec 64) (c : Nat) :
    base + (((x8_1 >>> 45) &&& 127#64) <<< 5) + BitVec.ofNat 64 c =
      base + BitVec.ofNat 64 (c + 32 * ((x8_1 >>> 45) &&& 127#64).toNat) := by
  rw [BitVec.add_assoc]
  congr 1
  apply BitVec.eq_of_toNat_eq
  simp only [BitVec.toNat_add, BitVec.toNat_shiftLeft, BitVec.toNat_and, BitVec.toNat_ofNat]
  have h127 : 127 % 2 ^ 64 = 2 ^ 7 - 1 := by decide
  rw [h127, Nat.and_two_pow_sub_one_eq_mod]
  have hmod : (x8_1 >>> 45).toNat % 128 < 128 := Nat.mod_lt _ (by decide)
  have hsh : ((x8_1 >>> 45).toNat % 128) <<< 5 = 32 * ((x8_1 >>> 45).toNat % 128) := by
    rw [Nat.shiftLeft_eq]; omega
  rw [hsh]
  omega

private theorem evalFp3Op64_fmadd (vn vm va : BitVec 64) :
    Arm64.evalFp3Op64 false false vn vm va =
      Arm64.fpFma64 va vn vm := rfl

private theorem evalFp3Op64_fnmsub (vn vm va : BitVec 64) :
    Arm64.evalFp3Op64 true true vn vm va =
      Arm64.fpFma64 (f64Neg va) vn vm := rfl

private theorem vfpExpandImm64_negOne_raw :
    AsmCore.vfpExpandImm64 240#8 = 0xbff0_0000_0000_0000#64 := by decide

private theorem powLogInlineHiLo_unfold (x9 : BitVec 64)
    (d3_0 d0_0 r d3_1 d7_0 d17_0 d0_1 d6_0 d19 d7_1 d20 d5_0
     d3_2 d17_1 d7_2 d16 d6_1 d3_3 d2_1 d4_0 d5_1 d7_3 d0_2 d5_2
     d3_4 d0_3 d4_1 d0_4 d2_2 d0_5 hi lo : BitVec 64)
    (hd3_0 : d3_0 = Arm64.fpMul64 (Arm64.evalIntToFp64_32 false (((x9 + 0xc019_6aab_0000_0000#64).sshiftRight 52).truncate 32)) powLogLn2Hi)
    (hd0_0 : d0_0 = Arm64.fpMul64 (Arm64.evalIntToFp64_32 false (((x9 + 0xc019_6aab_0000_0000#64).sshiftRight 52).truncate 32)) powLogLn2Lo)
    (hr : r = Arm64.fpFma64 0xbff0_0000_0000_0000#64 (x9 - ((x9 + 0xc019_6aab_0000_0000#64) &&& 0xfff0_0000_0000_0000#64)) (powLogInvc (((x9 + 0xc019_6aab_0000_0000#64) >>> 45) &&& 0x7f#64).toNat))
    (hd3_1 : d3_1 = Arm64.fpAdd64 d3_0 (powLogC (((x9 + 0xc019_6aab_0000_0000#64) >>> 45) &&& 0x7f#64).toNat))
    (hd7_0 : d7_0 = Arm64.fpMul64 r powLogPoly6)
    (hd17_0 : d17_0 = Arm64.fpMul64 r powLogPoly4)
    (hd0_1 : d0_1 = Arm64.fpAdd64 d0_0 (powLogTail (((x9 + 0xc019_6aab_0000_0000#64) >>> 45) &&& 0x7f#64).toNat))
    (hd6_0 : d6_0 = Arm64.fpMul64 powLogPoly0 r)
    (hd19 : d19 = Arm64.fpAdd64 d3_1 r)
    (hd7_1 : d7_1 = Arm64.fpAdd64 powLogPoly5 d7_0)
    (hd20 : d20 = Arm64.fpMul64 r d6_0)
    (hd5_0 : d5_0 = Arm64.fpAdd64 powLogPoly3 d17_0)
    (hd3_2 : d3_2 = Arm64.fpSub64 d3_1 d19)
    (hd17_1 : d17_1 = Arm64.fpMul64 r powLogPoly2)
    (hd7_2 : d7_2 = Arm64.fpMul64 d20 d7_1)
    (hd16 : d16 = Arm64.fpAdd64 d19 d20)
    (hd6_1 : d6_1 = Arm64.fpFma64 (f64Neg d20) d6_0 r)
    (hd3_3 : d3_3 = Arm64.fpAdd64 d3_2 r)
    (hd2_1 : d2_1 = Arm64.fpMul64 r d20)
    (hd4_0 : d4_0 = Arm64.fpAdd64 powLogPoly1 d17_1)
    (hd5_1 : d5_1 = Arm64.fpAdd64 d5_0 d7_2)
    (hd7_3 : d7_3 = Arm64.fpSub64 d19 d16)
    (hd0_2 : d0_2 = Arm64.fpAdd64 d0_1 d3_3)
    (hd5_2 : d5_2 = Arm64.fpMul64 d20 d5_1)
    (hd3_4 : d3_4 = Arm64.fpAdd64 d7_3 d20)
    (hd0_3 : d0_3 = Arm64.fpAdd64 d0_2 d6_1)
    (hd4_1 : d4_1 = Arm64.fpAdd64 d4_0 d5_2)
    (hd0_4 : d0_4 = Arm64.fpAdd64 d0_3 d3_4)
    (hd2_2 : d2_2 = Arm64.fpMul64 d2_1 d4_1)
    (hd0_5 : d0_5 = Arm64.fpAdd64 d0_4 d2_2)
    (hhi : hi = Arm64.fpAdd64 d16 d0_5)
    (hlo : lo = Arm64.fpAdd64 (Arm64.fpSub64 d16 hi) d0_5) :
    powLogInlineHiLo x9 = (hi, lo) := by
  subst hd3_0 hd0_0 hr hd3_1 hd7_0 hd17_0 hd0_1 hd6_0 hd19 hd7_1 hd20 hd5_0
    hd3_2 hd17_1 hd7_2 hd16 hd6_1 hd3_3 hd2_1 hd4_0 hd5_1 hd7_3 hd0_2 hd5_2
    hd3_4 hd0_3 hd4_1 hd0_4 hd2_2 hd0_5 hhi hlo
  rfl

private theorem pow_blk3_step {pl : LinkPlacement} {onExit : AsmCore.Process.ProcessOutcome → Prop}
    {ab : AllocaId → BitVec 64} {x y : BitVec 64}
    {yv : BitVec 128} {x9v w0v : BitVec 64}
    (hK : ∀ (d0v tlov : BitVec 64),
      let (hi, lo) := powLogInlineHiLo x9v
      d0v = Arm64.fpMul64 (yv.truncate 64) hi →
      tlov = Arm64.fpAdd64 (Arm64.fpMul64 (yv.truncate 64) lo)
        (Arm64.fpFma64 (f64Neg d0v) (yv.truncate 64) hi) →
      let w8v := (d0v >>> 52) &&& 0x7ff#64
      powRodataPts pl ⊢
        if (0x3f#32 : BitVec 32).ule (w8v.truncate 32 - 0x3c9#32) = true then
          (powCtx pl onExit ab x y).wpBlk 15
            [.v128 (d0v.zeroExtend 128), .v128 (tlov.zeroExtend 128),
             .int .w64 w8v, .int .w64 d0v, .int .w64 w0v]
        else
          (powCtx pl onExit ab x y).wpBlk 4
            [.v128 (d0v.zeroExtend 128), .v128 (tlov.zeroExtend 128),
             .int .w64 w8v, .int .w64 w0v]) :
    powRodataPts pl ⊢ (powCtx pl onExit ab x y).wpBlk 3
      [.v128 yv, .int .w64 x9v, .int .w64 w0v] := by
  prog_enter
  prog_steps_block
  refine wpOps_load_powLog 0 powLogLn2Hi rfl (by
    change pl.symAddr "__pow_log_data" = pl.symAddr "__pow_log_data" + 0#64; simp)
    (powLogData_bound_le (by decide)) ?_
  prog_steps_block
  refine wpOps_load_powLog 8 powLogLn2Lo rfl (by
    change pl.symAddr "__pow_log_data" + 8#64 = pl.symAddr "__pow_log_data" + 8#64; rfl)
    (powLogData_bound_le (by decide)) ?_
  prog_steps_block
  refine wpOps_load_powLog 56 powLogPoly5 rfl (by
    change pl.symAddr "__pow_log_data" + 56#64 = pl.symAddr "__pow_log_data" + 56#64; rfl)
    (powLogData_bound_le (by decide)) ?_
  prog_steps_block
  refine wpOps_load_powLog 64 powLogPoly6 rfl (by
    change pl.symAddr "__pow_log_data" + 64#64 = pl.symAddr "__pow_log_data" + 64#64; rfl)
    (powLogData_bound_le (by decide)) ?_
  prog_steps_block
  refine wpOps_load_powLog (72 + 32 * (((x9v + 0xc019_6aab_0000_0000#64) >>> 45) &&& 127#64).toNat)
    (powLogInvc (((x9v + 0xc019_6aab_0000_0000#64) >>> 45) &&& 127#64).toNat) rfl (by
      dsimp only [envGet, List.getD, List.getElem?_cons_zero, Option.getD_some, Val.as64]
      exact pow_log_tab_addr (pl.symAddr "__pow_log_data") (x9v + 0xc019_6aab_0000_0000#64) 72)
    (powLogData_bound_tab (by decide) (and_127_toNat_lt _)) ?_
  prog_steps_block
  refine wpOps_load_powLog 48 powLogPoly4 rfl (by
    change pl.symAddr "__pow_log_data" + 48#64 = pl.symAddr "__pow_log_data" + 48#64; rfl)
    (powLogData_bound_le (by decide)) ?_
  prog_isa_raw
  prog_isa_raw; refine wpOps_bind_head_v128 fun d3_0 hd3_0 => ?_
  prog_isa_raw; refine wpOps_bind_head_v128 fun d0_0 hd0_0 => ?_
  prog_isa_raw; refine wpOps_bind_head_v128 fun r hr => ?_
  prog_steps_block
  refine wpOps_load_powLog (88 + 32 * (((x9v + 0xc019_6aab_0000_0000#64) >>> 45) &&& 127#64).toNat)
    (powLogC (((x9v + 0xc019_6aab_0000_0000#64) >>> 45) &&& 127#64).toNat) rfl (by
      dsimp only [envGet, List.getD, List.getElem?_cons_zero, Option.getD_some, Val.as64]
      exact pow_log_tab_addr (pl.symAddr "__pow_log_data") (x9v + 0xc019_6aab_0000_0000#64) 88)
    (powLogData_bound_tab (by decide) (and_127_toNat_lt _)) ?_
  prog_steps_block
  refine wpOps_load_powLog (96 + 32 * (((x9v + 0xc019_6aab_0000_0000#64) >>> 45) &&& 127#64).toNat)
    (powLogTail (((x9v + 0xc019_6aab_0000_0000#64) >>> 45) &&& 127#64).toNat) rfl (by
      dsimp only [envGet, List.getD, List.getElem?_cons_zero, Option.getD_some, Val.as64]
      exact pow_log_tab_addr (pl.symAddr "__pow_log_data") (x9v + 0xc019_6aab_0000_0000#64) 96)
    (powLogData_bound_tab (by decide) (and_127_toNat_lt _)) ?_
  prog_isa_raw
  prog_isa_raw; refine wpOps_bind_head_v128 fun d3_1 hd3_1 => ?_
  prog_steps_block
  refine wpOps_load_powLog 16 powLogPoly0 rfl (by
    change pl.symAddr "__pow_log_data" + 16#64 = pl.symAddr "__pow_log_data" + 16#64; rfl)
    (powLogData_bound_le (by decide)) ?_
  prog_steps_block
  refine wpOps_load_powLog 24 powLogPoly1 rfl (by
    change pl.symAddr "__pow_log_data" + 24#64 = pl.symAddr "__pow_log_data" + 24#64; rfl)
    (powLogData_bound_le (by decide)) ?_
  prog_isa_raw
  prog_isa_raw; refine wpOps_bind_head_v128 fun d7_0 hd7_0 => ?_
  prog_isa_raw; refine wpOps_bind_head_v128 fun d17_0 hd17_0 => ?_
  prog_isa_raw; refine wpOps_bind_head_v128 fun d0_1 hd0_1 => ?_
  prog_isa_raw; refine wpOps_bind_head_v128 fun d6_0 hd6_0 => ?_
  prog_isa_raw; refine wpOps_bind_head_v128 fun d19 hd19 => ?_
  prog_isa_raw; refine wpOps_bind_head_v128 fun d7_1 hd7_1 => ?_
  prog_steps_block
  refine wpOps_load_powLog 40 powLogPoly3 rfl (by
    change pl.symAddr "__pow_log_data" + 40#64 = pl.symAddr "__pow_log_data" + 40#64; rfl)
    (powLogData_bound_le (by decide)) ?_
  prog_isa_raw
  prog_isa_raw; refine wpOps_bind_head_v128 fun d20 hd20 => ?_
  prog_isa_raw; refine wpOps_bind_head_v128 fun d5_0 hd5_0 => ?_
  prog_steps_block
  refine wpOps_load_powLog 32 powLogPoly2 rfl (by
    change pl.symAddr "__pow_log_data" + 32#64 = pl.symAddr "__pow_log_data" + 32#64; rfl)
    (powLogData_bound_le (by decide)) ?_
  prog_isa_raw
  prog_isa_raw; refine wpOps_bind_head_v128 fun d3_2 hd3_2 => ?_
  prog_isa_raw; refine wpOps_bind_head_v128 fun d17_1 hd17_1 => ?_
  prog_isa_raw; refine wpOps_bind_head_v128 fun d7_2 hd7_2 => ?_
  prog_isa_raw; refine wpOps_bind_head_v128 fun d16 hd16 => ?_
  prog_isa_raw; refine wpOps_bind_head_v128 fun d6_1 hd6_1 => ?_
  prog_isa_raw; refine wpOps_bind_head_v128 fun d3_3 hd3_3 => ?_
  prog_isa_raw; refine wpOps_bind_head_v128 fun d2_1 hd2_1 => ?_
  prog_isa_raw; refine wpOps_bind_head_v128 fun d4_0 hd4_0 => ?_
  prog_isa_raw; refine wpOps_bind_head_v128 fun d5_1 hd5_1 => ?_
  prog_isa_raw; refine wpOps_bind_head_v128 fun d7_3 hd7_3 => ?_
  prog_isa_raw; refine wpOps_bind_head_v128 fun d0_2 hd0_2 => ?_
  prog_isa_raw; refine wpOps_bind_head_v128 fun d5_2 hd5_2 => ?_
  prog_isa_raw; refine wpOps_bind_head_v128 fun d3_4 hd3_4 => ?_
  prog_isa_raw; refine wpOps_bind_head_v128 fun d0_3 hd0_3 => ?_
  prog_isa_raw; refine wpOps_bind_head_v128 fun d4_1 hd4_1 => ?_
  prog_isa_raw; refine wpOps_bind_head_v128 fun d0_4 hd0_4 => ?_
  prog_isa_raw; refine wpOps_bind_head_v128 fun d2_2 hd2_2 => ?_
  prog_isa_raw; refine wpOps_bind_head_v128 fun d0_5 hd0_5 => ?_
  prog_isa_raw; refine wpOps_bind_head_v128 fun hi hhi => ?_
  prog_isa_raw; refine wpOps_bind_head_v128 fun d3_5 hd3_5 => ?_
  prog_isa_raw; refine wpOps_bind_head_v128 fun lo hlo => ?_
  prog_isa_raw; refine wpOps_bind_head_v128 fun d0v hd0v => ?_
  prog_isa_raw; refine wpOps_bind_head_v128 fun d3_6 hd3_6 => ?_
  prog_isa_raw; refine wpOps_bind_head_v128 fun d1_0 hd1_0 => ?_
  prog_isa_raw; refine wpOps_bind_head_i64 fun x9_out hx9_out => ?_
  prog_pure_n 4
  prog_isa_raw; refine wpOps_bind_head_v128 fun tlov htlov => ?_
  prog_steps_block
  rw [evalFp2Op64_mul, trunc64_zext128, trunc64_zext128] at hd3_0
  rw [evalFp2Op64_mul, trunc64_zext128, trunc64_zext128] at hd0_0
  rw [evalFp3Op64_fmadd, trunc64_zext128, trunc64_zext128, trunc64_zext128,
    vfpExpandImm64_negOne_raw] at hr
  rw [evalFp2Op64_add, trunc64_zext128, trunc64_zext128] at hd3_1
  rw [evalFp2Op64_mul, trunc64_zext128, trunc64_zext128] at hd7_0
  rw [evalFp2Op64_mul, trunc64_zext128, trunc64_zext128] at hd17_0
  rw [evalFp2Op64_add, trunc64_zext128, trunc64_zext128] at hd0_1
  rw [evalFp2Op64_mul, trunc64_zext128, trunc64_zext128] at hd6_0
  rw [evalFp2Op64_add, trunc64_zext128, trunc64_zext128] at hd19
  rw [evalFp2Op64_add, trunc64_zext128, trunc64_zext128] at hd7_1
  rw [evalFp2Op64_mul, trunc64_zext128, trunc64_zext128] at hd20
  rw [evalFp2Op64_add, trunc64_zext128, trunc64_zext128] at hd5_0
  rw [evalFp2Op64_sub, trunc64_zext128, trunc64_zext128] at hd3_2
  rw [evalFp2Op64_mul, trunc64_zext128, trunc64_zext128] at hd17_1
  rw [evalFp2Op64_mul, trunc64_zext128, trunc64_zext128] at hd7_2
  rw [evalFp2Op64_add, trunc64_zext128, trunc64_zext128] at hd16
  rw [evalFp3Op64_fnmsub, trunc64_zext128, trunc64_zext128, trunc64_zext128] at hd6_1
  rw [evalFp2Op64_add, trunc64_zext128, trunc64_zext128] at hd3_3
  rw [evalFp2Op64_mul, trunc64_zext128, trunc64_zext128] at hd2_1
  rw [evalFp2Op64_add, trunc64_zext128, trunc64_zext128] at hd4_0
  rw [evalFp2Op64_add, trunc64_zext128, trunc64_zext128] at hd5_1
  rw [evalFp2Op64_sub, trunc64_zext128, trunc64_zext128] at hd7_3
  rw [evalFp2Op64_add, trunc64_zext128, trunc64_zext128] at hd0_2
  rw [evalFp2Op64_mul, trunc64_zext128, trunc64_zext128] at hd5_2
  rw [evalFp2Op64_add, trunc64_zext128, trunc64_zext128] at hd3_4
  rw [evalFp2Op64_add, trunc64_zext128, trunc64_zext128] at hd0_3
  rw [evalFp2Op64_add, trunc64_zext128, trunc64_zext128] at hd4_1
  rw [evalFp2Op64_add, trunc64_zext128, trunc64_zext128] at hd0_4
  rw [evalFp2Op64_mul, trunc64_zext128, trunc64_zext128] at hd2_2
  rw [evalFp2Op64_add, trunc64_zext128, trunc64_zext128] at hd0_5
  rw [evalFp2Op64_add, trunc64_zext128, trunc64_zext128] at hhi
  rw [evalFp2Op64_sub, trunc64_zext128, trunc64_zext128] at hd3_5
  rw [evalFp2Op64_add, trunc64_zext128, trunc64_zext128, hd3_5] at hlo
  rw [evalFp2Op64_mul, trunc64_zext128] at hd0v
  rw [evalFp2Op64_mul, trunc64_zext128] at hd3_6
  rw [evalFp3Op64_fnmsub, trunc64_zext128, trunc64_zext128] at hd1_0
  rw [evalFp2Op64_add, trunc64_zext128, trunc64_zext128, hd3_6, hd1_0] at htlov
  rw [trunc64_zext128] at hx9_out
  have hLogEq : powLogInlineHiLo x9v = (hi, lo) :=
    powLogInlineHiLo_unfold x9v d3_0 d0_0 r d3_1 d7_0 d17_0 d0_1 d6_0 d19 d7_1 d20 d5_0
      d3_2 d17_1 d7_2 d16 d6_1 d3_3 d2_1 d4_0 d5_1 d7_3 d0_2 d5_2
      d3_4 d0_3 d4_1 d0_4 d2_2 d0_5 hi lo
      hd3_0 hd0_0 hr hd3_1 hd7_0 hd17_0 hd0_1 hd6_0 hd19 hd7_1 hd20 hd5_0
      hd3_2 hd17_1 hd7_2 hd16 hd6_1 hd3_3 hd2_1 hd4_0 hd5_1 hd7_3 hd0_2 hd5_2
      hd3_4 hd0_3 hd4_1 hd0_4 hd2_2 hd0_5 hhi hlo
  have hGoal := hK d0v tlov
  rw [hLogEq] at hGoal
  have hGoal' := hGoal hd0v htlov
  subst hx9_out
  exact hGoal'

private theorem pow_blk3_ok {pl : LinkPlacement} {onExit : AsmCore.Process.ProcessOutcome → Prop}
    {ab : AllocaId → BitVec 64} {x y : BitVec 64}
    {yv : BitVec 128} {x9v w0v : BitVec 64}
    (hkB : (((x9v + 0xc019_6aab_0000_0000#64).sshiftRight 52).truncate 32).toInt.natAbs ≤ 1074)
    (hExpY : ((yv.truncate 64).toNat >>> 52) % 2048 < 0x43e)
    (hw0 : w0v.truncate 32 = 0#32 ∨ w0v.truncate 32 = 0x40000#32)
    (hCase : (x = f64One ∧ x9v = f64One ∧ w0v.truncate 32 = 0#32) ∨
      (∀ r : BitVec 64, f64IsNaN r = false →
        f64Sign r = (w0v.truncate 32 != 0#32) → F64PowRel x y r)) :
    powRodataPts pl ⊢ (powCtx pl onExit ab x y).wpBlk 3
      [.v128 yv, .int .w64 x9v, .int .w64 w0v] := by
  refine pow_blk3_step fun d0v tlov => ?_
  have hLog := pow_log_inline_spec hkB
  generalize hPair : powLogInlineHiLo x9v = p at hLog ⊢
  rcases p with ⟨hi, lo⟩
  dsimp only at hLog ⊢
  intro hd0v htlov
  rcases hLog with ⟨hFinHi, hFinLo, _, hRatio, hHiB⟩
  have hTloAll := pow_y_mul_log_tlo_bound hExpY hFinHi hFinLo hHiB hRatio
  dsimp only at hTloAll
  rw [← hd0v, ← htlov] at hTloAll
  rcases hTloAll with ⟨_, _, hTloImp⟩
  have hw8Nat : (((d0v >>> 52 &&& 2047#64).truncate 32)).toNat = (d0v.toNat >>> 52) % 2048 :=
    expBits_toNat d0v
  have hFinY : f64IsFinite (yv.truncate 64) := by
    unfold f64IsFinite f64Abs f64PosInf
    simp only [BitVec.lt_def, BitVec.toNat_and, BitVec.toNat_ofNat]
    have hm : 0x7fff_ffff_ffff_ffff % 2 ^ 64 = 2 ^ 63 - 1 := by decide
    have hi2 : 0x7ff0_0000_0000_0000 % 2 ^ 64 = 2047 * 2 ^ 52 := by decide
    rw [hm, hi2, Nat.and_two_pow_sub_one_eq_mod]
    have hlt := (yv.truncate 64).isLt
    have hsh : (yv.truncate 64).toNat >>> 52 = (yv.truncate 64).toNat / 2 ^ 52 :=
      Nat.shiftRight_eq_div_pow _ _
    rw [hsh] at hExpY
    omega
  split
  · rename_i hOut
    have hRange : (d0v.toNat >>> 52) % 2048 < 0x3c9 ∨ 0x408 ≤ (d0v.toNat >>> 52) % 2048 := by
      have hUle : (0x3f#32 : BitVec 32) ≤ ((d0v >>> 52 &&& 2047#64).truncate 32 - 0x3c9#32) := by
        simpa [BitVec.ule_iff_le] using hOut
      rw [BitVec.le_def, BitVec.toNat_sub] at hUle
      simp only [BitVec.toNat_ofNat] at hUle
      have hLt2048 : (d0v.toNat >>> 52) % 2048 < 2048 := Nat.mod_lt _ (by decide)
      omega
    refine pow_blk15_ok (by simp only [trunc64_zext128])
      (by simpa only [trunc64_zext128] using hRange)
      (fun hLt => by
        simp only [trunc64_zext128] at hLt ⊢
        have h := hTloImp hLt
        exact ⟨h.2.1, h.2.2⟩)
      hw0 ?_
    rcases hCase with ⟨hx1, hx91, hw0z⟩ | hG
    · left
      refine ⟨hx1, hw0z, ?_⟩
      simp only [trunc64_zext128]
      rw [hx91, powLogInlineHiLo_one] at hPair
      have hHiZero : hi = f64PosZero := (Prod.mk.inj hPair).1.symm
      rw [hd0v, hHiZero]
      exact fpMul64_finite_posZero_isZero hFinY
    · exact Or.inr hG
  · rename_i hIn
    have hBounds : 0x3c9 ≤ (d0v.toNat >>> 52) % 2048 ∧ (d0v.toNat >>> 52) % 2048 ≤ 0x407 := by
      have hNotUle : ¬ ((0x3f#32 : BitVec 32) ≤ ((d0v >>> 52 &&& 2047#64).truncate 32 - 0x3c9#32)) := by
        intro hle; apply hIn; simpa [BitVec.ule_iff_le] using hle
      rw [BitVec.le_def, BitVec.toNat_sub] at hNotUle
      simp only [BitVec.toNat_ofNat] at hNotUle
      have hLt2048 : (d0v.toNat >>> 52) % 2048 < 2048 := Nat.mod_lt _ (by decide)
      omega
    have hGeneral : ∀ r : BitVec 64, f64IsNaN r = false →
        f64Sign r = (w0v.truncate 32 != 0#32) → F64PowRel x y r := by
      rcases hCase with ⟨_, hx91, _⟩ | hG
      · exfalso
        rw [hx91, powLogInlineHiLo_one] at hPair
        have hHiZero : hi = f64PosZero := (Prod.mk.inj hPair).1.symm
        have hz : f64IsZero d0v = true := by rw [hd0v, hHiZero]; exact fpMul64_finite_posZero_isZero hFinY
        have := exp_zero_of_f64IsZero hz; omega
      · exact hG
    have hw8Ne : (d0v >>> 52 &&& 2047#64).truncate 32 ≠ 0#32 := by
      intro heq
      have h0 : ((d0v >>> 52 &&& 2047#64).truncate 32).toNat = 0 := by rw [heq]; rfl
      omega
    have hTlo := hTloImp (by omega)
    refine pow_blk4_ok (by rw [trunc64_zext128]; omega)
      (fun _ => by rw [trunc64_zext128]; exact hBounds.2)
      (fun h0 => absurd h0 hw8Ne)
      (by rw [trunc64_zext128]; exact hTlo.2.1)
      (by rw [trunc64_zext128]; exact hTlo.2.2)
      hw0 hGeneral

private theorem pow_blk30_ok {pl : LinkPlacement} {onExit : AsmCore.Process.ProcessOutcome → Prop}
    {ab : AllocaId → BitVec 64} {x y : BitVec 64}
    (hPost : F64PowRel x y (mathOflowModel 0#32)) :
    powRodataPts pl ⊢ (powCtx pl onExit ab x y).wpBlk 30 [] := by
  prog_enter
  prog_steps_block
  refine arm64WpProgTerm_tailCall_ext (F := emp) (rfl : powProg.fns 3 = none)
    (powExt_calls_oflow pl) ?_ ?_
  · dsimp only [envGetList, List.map, envGet, List.getD, List.getElem?_cons_zero,
      Option.getD_some, oflowV4Spec]; rw [sepConj_emp]; exact pow_rodata_to_emp pl
  · intro rets
    rcases rets with _ | ⟨r, _ | _⟩
    · dsimp only [envGetList, List.map, envGet, List.getD, List.getElem?_cons_zero,
        Option.getD_some, oflowV4Spec]; exact pow_tail_pure_elim False.elim
    · cases r with
      | v128 rv =>
        dsimp only [envGetList, List.map, envGet, List.getD, List.getElem?_cons_zero,
          Option.getD_some, oflowV4Spec, powPost]
        exact pow_tail_pure_elim (fun hr => by rw [hr]; exact pure_intro hPost)
      | int _ _ =>
        dsimp only [envGetList, List.map, envGet, List.getD, List.getElem?_cons_zero,
          Option.getD_some, oflowV4Spec]; exact pow_tail_pure_elim False.elim
      | bool _ =>
        dsimp only [envGetList, List.map, envGet, List.getD, List.getElem?_cons_zero,
          Option.getD_some, oflowV4Spec]; exact pow_tail_pure_elim False.elim
    · cases r <;> dsimp only [envGetList, List.map, envGet, List.getD, List.getElem?_cons_zero,
        Option.getD_some, oflowV4Spec] <;> exact pow_tail_pure_elim False.elim

private theorem pow_blk35_ok {pl : LinkPlacement} {onExit : AsmCore.Process.ProcessOutcome → Prop}
    {ab : AllocaId → BitVec 64} {x y : BitVec 64}
    (hPost : F64PowRel x y (mathUflowModel 0#32)) :
    powRodataPts pl ⊢ (powCtx pl onExit ab x y).wpBlk 35 [] := by
  prog_enter
  prog_steps_block
  refine arm64WpProgTerm_tailCall_ext (F := emp) (rfl : powProg.fns 4 = none)
    (powExt_calls_uflow pl) ?_ ?_
  · dsimp only [envGetList, List.map, envGet, List.getD, List.getElem?_cons_zero,
      Option.getD_some, uflowV4Spec]; rw [sepConj_emp]; exact pow_rodata_to_emp pl
  · intro rets
    rcases rets with _ | ⟨r, _ | _⟩
    · dsimp only [envGetList, List.map, envGet, List.getD, List.getElem?_cons_zero,
        Option.getD_some, uflowV4Spec]; exact pow_tail_pure_elim False.elim
    · cases r with
      | v128 rv =>
        dsimp only [envGetList, List.map, envGet, List.getD, List.getElem?_cons_zero,
          Option.getD_some, uflowV4Spec, powPost]
        exact pow_tail_pure_elim (fun hr => by rw [hr]; exact pure_intro hPost)
      | int _ _ =>
        dsimp only [envGetList, List.map, envGet, List.getD, List.getElem?_cons_zero,
          Option.getD_some, uflowV4Spec]; exact pow_tail_pure_elim False.elim
      | bool _ =>
        dsimp only [envGetList, List.map, envGet, List.getD, List.getElem?_cons_zero,
          Option.getD_some, uflowV4Spec]; exact pow_tail_pure_elim False.elim
    · cases r <;> dsimp only [envGetList, List.map, envGet, List.getD, List.getElem?_cons_zero,
        Option.getD_some, uflowV4Spec] <;> exact pow_tail_pure_elim False.elim

private theorem pow_blk14_ok {pl : LinkPlacement} {onExit : AsmCore.Process.ProcessOutcome → Prop}
    {ab : AllocaId → BitVec 64} {x y : BitVec 64} {a b : BitVec 128}
    (hRel : F64PowRel x y (Arm64.fpAdd64 (a.truncate 64) (b.truncate 64))) :
    powRodataPts pl ⊢ (powCtx pl onExit ab x y).wpBlk 14 [.v128 a, .v128 b] := by
  prog_enter
  prog_steps_block
  apply pow_rodata_ret
  simpa [trunc64_zext128, evalFp2Op64_add] using hRel

private theorem pow_blk34_ok {pl : LinkPlacement} {onExit : AsmCore.Process.ProcessOutcome → Prop}
    {ab : AllocaId → BitVec 64} {x y : BitVec 64} {a b : BitVec 128}
    (hRel : F64PowRel x y (Arm64.fpSub64 (a.truncate 64) (b.truncate 64))) :
    powRodataPts pl ⊢ (powCtx pl onExit ab x y).wpBlk 34 [.v128 a, .v128 b] := by
  prog_enter
  prog_steps_block
  apply pow_rodata_ret
  simpa [trunc64_zext128, evalFp2Op64_sub] using hRel

private theorem exp_abs_eq (x : BitVec 64) :
    ((f64Abs x).toNat >>> 52) % 2048 = (x.toNat >>> 52) % 2048 := by
  unfold f64Abs
  simp only [BitVec.toNat_and, BitVec.toNat_ofNat]
  have hm : 0x7fff_ffff_ffff_ffff % 2 ^ 64 = 2 ^ 63 - 1 := by decide
  rw [hm, Nat.and_two_pow_sub_one_eq_mod]
  simp only [Nat.shiftRight_eq_div_pow]
  have hlt := x.isLt
  omega

private theorem pow_cmn_81_hi_iff (e : Nat) (he : e < 2048) :
    let w11 : BitVec 32 := BitVec.ofNat 32 e - 0x43e#32
    (evalOvfPred .addU .w32 w11 129#32 && (w11 + 129#32 != 0#32)) = true ↔
      0x3be ≤ e ∧ e < 0x43e := by
  dsimp only [evalOvfPred]
  simp only [Bool.and_eq_true, bne_iff_ne, decide_eq_true_eq]
  have hne : ∀ a : BitVec 32, a ≠ 0#32 ↔ a.toNat ≠ 0 := by
    intro a; constructor
    · intro h h0; apply h; apply BitVec.eq_of_toNat_eq; exact h0
    · intro h h0; apply h; rw [h0]; rfl
  rw [hne, BitVec.toNat_add, BitVec.toNat_sub]
  simp only [BitVec.toNat_ofNat, W.bits]
  omega

private theorem pow_blk10_ok {pl : LinkPlacement} {onExit : AsmCore.Process.ProcessOutcome → Prop}
    {ab : AllocaId → BitVec 64} {x y : BitVec 64}
    {xv yv : BitVec 128} {x8v x9v w10v w11v w12v w0v : BitVec 64}
    (hx : xv.truncate 64 = x) (hy : yv.truncate 64 = y)
    (hFinX : f64IsFinite x) (hNzX : f64IsZero x = false)
    (hFinY : f64IsFinite y) (hNzY : f64IsZero y = false)
    (hx9 : x9v = f64Abs x)
    (hw10 : w10v = (y >>> 52) &&& 0x7ff#64)
    (hw11 : w11v.truncate 32 = w10v.truncate 32 - 0x43e#32)
    (hw12 : w12v.truncate 32 = ((f64Abs x >>> 52) &&& 0x7ff#64).truncate 32)
    (hw0 : w0v.truncate 32 = if f64Sign x && f64IsOddInt y then 0x40000#32 else 0#32)
    (hNegInt : f64Sign x = true → f64IsInt y = true) :
    powRodataPts pl ⊢ (powCtx pl onExit ab x y).wpBlk 10
      [.v128 xv, .v128 yv, .int .w64 x8v, .int .w64 x9v,
       .int .w64 w10v, .int .w64 w11v, .int .w64 w12v, .int .w64 w0v] := by
  have hNanX : f64IsNaN x = false := f64IsNaN_false_of_finite hFinX
  have hInfX : f64IsInf x = false := f64IsInf_false_of_finite hFinX
  have hNanY : f64IsNaN y = false := f64IsNaN_false_of_finite hFinY
  have hInfY : f64IsInf y = false := f64IsInf_false_of_finite hFinY
  have hw10Nat : (w10v.truncate 32).toNat = (y.toNat >>> 52) % 2048 := by
    rw [hw10]; exact expBits_toNat y
  have hw12Nat : (w12v.truncate 32).toNat = (x.toNat >>> 52) % 2048 := by
    rw [hw12, expBits_toNat, exp_abs_eq]
  have hw0Cases : w0v.truncate 32 = 0#32 ∨ w0v.truncate 32 = 0x40000#32 := by
    rw [hw0]; cases f64Sign x && f64IsOddInt y <;> simp
  have hw0Bne : (w0v.truncate 32 != 0#32) = (f64Sign x && f64IsOddInt y) := by
    rw [hw0]; cases f64Sign x && f64IsOddInt y <;> decide
  have hw11Eq : w11v.truncate 32 = BitVec.ofNat 32 ((y.toNat >>> 52) % 2048) - 0x43e#32 := by
    rw [hw11]
    have hEq : w10v.truncate 32 = BitVec.ofNat 32 ((y.toNat >>> 52) % 2048) := by
      apply BitVec.eq_of_toNat_eq
      rw [hw10Nat]; simp only [BitVec.toNat_ofNat]
      exact (Nat.mod_eq_of_lt (Nat.lt_trans (Nat.mod_lt _ (by decide)) (by decide))).symm
    rw [hEq]
  prog_enter
  prog_steps_block
  split
  · rename_i hHiY
    have hExpYRange : 0x3be ≤ (y.toNat >>> 52) % 2048 ∧ (y.toNat >>> 52) % 2048 < 0x43e := by
      have hCond := (pow_cmn_81_hi_iff ((y.toNat >>> 52) % 2048) (Nat.mod_lt _ (by decide))).mp
      rw [← hw11Eq] at hCond
      exact hCond hHiY
    prog_enter
    prog_steps_block
    split
    · rename_i hNormX
      have hExpXPos : 0 < (x.toNat >>> 52) % 2048 := by
        have hne : w12v.truncate 32 ≠ 0#32 := by
          simpa [bne_iff_ne] using hNormX
        have : (w12v.truncate 32).toNat ≠ 0 := fun h0 => hne (BitVec.eq_of_toNat_eq h0)
        omega
      have hx9Lo : 0x0010_0000_0000_0000#64 ≤ x9v := by
        rw [hx9, BitVec.le_def]
        have hAbsEq := exp_abs_eq x
        have hAbsLt : (f64Abs x).toNat < 2 ^ 63 := by
          unfold f64Abs; simp only [BitVec.toNat_and, BitVec.toNat_ofNat]
          have hm : 0x7fff_ffff_ffff_ffff % 2 ^ 64 = 2 ^ 63 - 1 := by decide
          rw [hm, Nat.and_two_pow_sub_one_eq_mod]; exact Nat.mod_lt _ (by decide)
        simp only [Nat.shiftRight_eq_div_pow] at hAbsEq hExpXPos
        simp only [BitVec.toNat_ofNat]; omega
      have hx9Hi : x9v < 0x7ff0_0000_0000_0000#64 := by
        rw [hx9]; exact hFinX
      refine pow_blk3_ok (pow_normal_x9_k_bound hx9Lo hx9Hi)
        (by rw [hy]; exact hExpYRange.2) hw0Cases ?_
      by_cases hx1 : x = f64One
      · left
        refine ⟨hx1, ?_, ?_⟩
        · rw [hx9, hx1]; decide
        · rw [hw0, hx1]
          have hs1 : f64Sign f64One = false := by decide
          simp [hs1]
      · right
        intro r hRnan hRsign
        rw [hw0Bne] at hRsign
        exact f64PowRel_of_general hFinX hNzX hx1 hFinY hNzY hNegInt hRnan hRsign
    · rename_i hSubX
      have hExpXZero : (x.toNat >>> 52) % 2048 = 0 := by
        have hEq0 : w12v.truncate 32 = 0#32 := by
          by_cases hne : w12v.truncate 32 = 0#32
          · exact hne
          · exact absurd (by simpa [bne_iff_ne] using hne) hSubX
        have : (w12v.truncate 32).toNat = 0 := by rw [hEq0]; rfl
        omega
      have hxNe1 : x ≠ f64One := by
        intro hx1; rw [hx1] at hExpXZero; simp [f64One] at hExpXZero
      prog_enter
      prog_pure_n 2
      prog_isa_raw
      prog_isa_raw
      prog_isa_raw
      prog_pure_n 3
      prog_term
      have hkB := pow_subnormal_x9_k_bound hNzX hExpXZero
      dsimp only at hkB
      refine pow_blk3_ok ?_ (by rw [hy]; exact hExpYRange.2) hw0Cases ?_
      · simpa only [hx, trunc64_zext128, evalFp2Op64_mul, f64Abs] using hkB
      · right
        intro r hRnan hRsign
        rw [hw0Bne] at hRsign
        exact f64PowRel_of_general hFinX hNzX hxNe1 hFinY hNzY hNegInt hRnan hRsign
  · rename_i hNotHiY
    have hExpYOut : (y.toNat >>> 52) % 2048 ≤ 0x3bd ∨ 0x43e ≤ (y.toNat >>> 52) % 2048 := by
      have hFalse : ¬ (0x3be ≤ (y.toNat >>> 52) % 2048 ∧ (y.toNat >>> 52) % 2048 < 0x43e) := by
        intro h
        have hCond := (pow_cmn_81_hi_iff ((y.toNat >>> 52) % 2048) (Nat.mod_lt _ (by decide))).mpr h
        rw [← hw11Eq] at hCond
        exact hNotHiY hCond
      omega
    have hSignFalse : (f64Sign x && f64IsOddInt y) = false := by
      have hChk := f64IsInt_checkint hFinY hNzY
      dsimp only at hChk
      rcases hExpYOut with hSm | hLg
      · have ⟨_, hOdd⟩ := hChk.1 (by omega)
        rw [hOdd]; simp
      · have ⟨_, hOdd⟩ := hChk.2.1 (by omega)
        rw [hOdd]; simp
    prog_enter
    prog_steps_block
    split
    · rename_i hAbsOne
      prog_enter
      prog_steps_block
      apply pow_rodata_ret
      simp only [trunc64_zext128, vfpExpandImm64_one]
      by_cases hx1 : x = f64One
      · exact f64PowRel_of_x_one hx1
      · exact f64PowRel_of_general hFinX hNzX hx1 hFinY hNzY hNegInt
          (by decide) (by rw [hSignFalse]; decide)
    · rename_i hAbsNeOne
      have hxNe1 : x ≠ f64One := by
        intro hx1; apply hAbsNeOne; rw [hx9, hx1]; decide
      prog_enter
      prog_steps_block
      split
      · rename_i hBigY
        have hUflow : powRodataPts pl ⊢ (powCtx pl onExit ab x y).wpBlk 35 [] := by
          apply pow_blk35_ok
          have ⟨hNan, hSign⟩ := mathUflowModel_props 0#32
          exact f64PowRel_of_general hFinX hNzX hxNe1 hFinY hNzY hNegInt
            hNan (by rw [hSign, hSignFalse]; rfl)
        have hOflow : powRodataPts pl ⊢ (powCtx pl onExit ab x y).wpBlk 30 [] := by
          apply pow_blk30_ok
          have ⟨hNan, hSign⟩ := mathOflowModel_props 0#32
          exact f64PowRel_of_general hFinX hNzX hxNe1 hFinY hNzY hNegInt
            hNan (by rw [hSign, hSignFalse]; rfl)
        prog_enter
        prog_steps_block
        cases ((if (0#64).sle x8v = true then 0#32 else 1#32) ==
          if x9v.ule 4607182418800017408#64 = true then 0#32 else 1#32)
        · exact hOflow
        · exact hUflow
      · rename_i hSmallY
        have hLe3bd : (y.toNat >>> 52) % 2048 ≤ 0x3bd := by
          have h1 : ¬ ((0x3bd#32 : BitVec 32) < w10v.truncate 32) := by
            intro hlt; apply hSmallY; simpa [BitVec.ult_iff_lt] using hlt
          rw [BitVec.lt_def] at h1; simp only [BitVec.toNat_ofNat] at h1; omega
        have ⟨_, hSmallVal⟩ := pow_y_mul_log_tiny_bound (d0 := y) (by omega)
        prog_enter
        prog_steps_block
        split
        · apply pow_blk34_ok
          simp only [trunc64_zext128, vfpExpandImm64_one, hy]
          have ⟨hNan, hSign⟩ := fpSub64_one_small_pos hFinY hSmallVal
          exact f64PowRel_of_general hFinX hNzX hxNe1 hFinY hNzY hNegInt
            hNan (by rw [hSign, hSignFalse])
        · apply pow_blk14_ok
          simp only [trunc64_zext128, vfpExpandImm64_one, hy]
          have ⟨hNan, hSign⟩ := fpAdd64_one_small_pos hFinY hSmallVal
          exact f64PowRel_of_general hFinX hNzX hxNe1 hFinY hNzY hNegInt
            hNan (by rw [hSign, hSignFalse])

private theorem shl1_gt_iff_nan (v : BitVec 64) :
    ((0xffe0_0000_0000_0000#64 : BitVec 64).ult (v <<< 1)) = true ↔ f64IsNaN v = true := by
  unfold f64IsNaN f64Abs f64PosInf
  simp only [BitVec.ult_iff_lt, BitVec.lt_def, decide_eq_true_eq,
    BitVec.toNat_shiftLeft, BitVec.toNat_and, BitVec.toNat_ofNat]
  have hm : 0x7fff_ffff_ffff_ffff % 2 ^ 64 = 2 ^ 63 - 1 := by decide
  rw [hm, Nat.and_two_pow_sub_one_eq_mod]
  have hsh : v.toNat <<< 1 = 2 * v.toNat := by rw [Nat.shiftLeft_eq]; omega
  rw [hsh]
  have hlt := v.isLt
  omega

private theorem shl1_eq_negOne_iff (x : BitVec 64) (hxNe1 : x ≠ f64One) :
    ((x <<< 1) == 0x7fe0_0000_0000_0000#64) = true ↔ x = f64NegOne := by
  simp only [beq_iff_eq]
  constructor
  · intro h
    have hNat := congrArg BitVec.toNat h
    simp only [BitVec.toNat_shiftLeft, BitVec.toNat_ofNat] at hNat
    have hsh : x.toNat <<< 1 = 2 * x.toNat := by rw [Nat.shiftLeft_eq]; omega
    rw [hsh] at hNat
    have hlt := x.isLt
    by_cases hs : x.toNat < 2 ^ 63
    · exfalso; apply hxNe1; apply BitVec.eq_of_toNat_eq; unfold f64One; simp; omega
    · apply BitVec.eq_of_toNat_eq; unfold f64NegOne; simp; omega
  · intro h; subst h; decide

private theorem fcvt_posInf_shl1 :
    (Arm64.evalFpCvt32To64 (BitVec.truncate 32 (BitVec.zeroExtend 128 (BitVec.truncate 32 2139095040#64))) <<< 1) =
      0xffe0_0000_0000_0000#64 := by
  have h0 : BitVec.truncate 32 (BitVec.zeroExtend 128 (BitVec.truncate 32 2139095040#64)) = 0x7f800000#32 := by decide
  rw [h0, evalFpCvt32To64_posInf]; decide

private theorem pow_blk38_ok {pl : LinkPlacement} {onExit : AsmCore.Process.ProcessOutcome → Prop}
    {ab : AllocaId → BitVec 64} {x y : BitVec 64}
    {xv yv : BitVec 128} {x8v x9v x12v : BitVec 64}
    (hx : xv.truncate 64 = x) (hy : yv.truncate 64 = y)
    (hx8 : x8v = y) (hx9 : x9v = x) (hx12 : x12v = y <<< 1)
    (hZinY : f64IsZero y = true ∨ f64IsInf y = true ∨ f64IsNaN y = true) :
    powRodataPts pl ⊢ (powCtx pl onExit ab x y).wpBlk 38
      [.v128 xv, .v128 yv, .int .w64 x8v, .int .w64 x9v, .int .w64 x12v] := by
  prog_enter
  prog_steps_block
  split
  · rename_i hx1
    prog_enter
    prog_steps_block
    apply pow_rodata_ret
    simp only [trunc64_zext128, vfpExpandImm64_one]
    exact f64PowRel_of_x_one (by rw [← hx9]; exact beq_iff_eq.mp hx1)
  · rename_i hxNe1h
    have hxNe1 : x ≠ f64One := fun h => hxNe1h (by rw [hx9, h]; decide)
    prog_enter
    prog_steps_block
    split
    · rename_i hy0
      prog_enter
      prog_steps_block
      apply pow_rodata_ret
      simp only [trunc64_zext128, vfpExpandImm64_one]
      have hyz : f64IsZero y = true :=
        (f64IsZero_iff_shl1_eq_zero y).mpr (by rw [← hx12]; exact beq_iff_eq.mp hy0)
      exact f64PowRel_of_y_zero hyz
    · rename_i hyNz_h
      have hYnz : f64IsZero y = false := by
        cases h : f64IsZero y
        · rfl
        · exfalso; apply hyNz_h
          rw [hx12, (f64IsZero_iff_shl1_eq_zero y).mp h]; rfl
      prog_enter
      prog_steps_block
      split
      · rename_i hxNan_h
        have hXnan : f64IsNaN x = true := by
          have h1 : (0xffe0_0000_0000_0000#64 : BitVec 64).ult (x <<< 1) = true := by
            simpa only [hx9, trunc64_zext128, fcvt_posInf_shl1] using hxNan_h
          exact (shl1_gt_iff_nan x).mp h1
        apply pow_blk14_ok
        rw [hx, hy]
        exact f64PowRel_of_nan hYnz hxNe1 (Or.inl hXnan) (f64IsNaN_fpAdd64_of_nan (Or.inl hXnan))
      · rename_i hxNotNan_h
        have hXnan : f64IsNaN x = false := by
          cases h : f64IsNaN x
          · rfl
          · exfalso; apply hxNotNan_h
            have h1 := (shl1_gt_iff_nan x).mpr h
            simpa only [hx9, trunc64_zext128, fcvt_posInf_shl1] using h1
        prog_enter
        prog_steps_block
        split
        · rename_i hyNan_h
          have hYnan : f64IsNaN y = true := by
            have h1 : (0xffe0_0000_0000_0000#64 : BitVec 64).ult (y <<< 1) = true := by
              simpa only [hx12, trunc64_zext128, fcvt_posInf_shl1] using hyNan_h
            exact (shl1_gt_iff_nan y).mp h1
          apply pow_blk14_ok
          rw [hx, hy]
          exact f64PowRel_of_nan hYnz hxNe1 (Or.inr hYnan) (f64IsNaN_fpAdd64_of_nan (Or.inr hYnan))
        · rename_i hyNotNan_h
          have hYnan : f64IsNaN y = false := by
            cases h : f64IsNaN y
            · rfl
            · exfalso; apply hyNotNan_h
              have h1 := (shl1_gt_iff_nan y).mpr h
              simpa only [hx12, trunc64_zext128, fcvt_posInf_shl1] using h1
          have hYinf : f64IsInf y = true := by
            rcases hZinY with hz | hi | hn
            · rw [hYnz] at hz; cases hz
            · exact hi
            · rw [hYnan] at hn; cases hn
          prog_enter
          prog_steps_block
          split
          · rename_i hxNeg1_h
            have hxNeg1 : x = f64NegOne := (shl1_eq_negOne_iff x hxNe1).mp (by rw [← hx9]; exact hxNeg1_h)
            prog_enter
            prog_steps_block
            apply pow_rodata_ret
            simp only [trunc64_zext128, vfpExpandImm64_one]
            exact f64PowRel_of_negOne_inf hxNeg1 hYinf
          · rename_i hxNeNeg1_h
            have hxNeNeg1 : x ≠ f64NegOne := fun h =>
              hxNeNeg1_h (by rw [hx9]; exact (shl1_eq_negOne_iff x hxNe1).mpr h)
            have hLt1Iff : ((0x3ff#64 : BitVec 64).ule ((x <<< 1) >>> 53)) = !decide (f64Abs x < f64One) := by
              have h1 : ((0x3ff#64 : BitVec 64).ule ((x <<< 1) >>> 53)) = true ↔ ¬ (f64Abs x < f64One) := by
                unfold f64Abs f64One
                simp only [BitVec.ule_iff_le, BitVec.le_def, BitVec.lt_def, BitVec.toNat_ushiftRight,
                  BitVec.toNat_shiftLeft, BitVec.toNat_and, BitVec.toNat_ofNat]
                have hm : 0x7fff_ffff_ffff_ffff % 2 ^ 64 = 2 ^ 63 - 1 := by decide
                rw [hm, Nat.and_two_pow_sub_one_eq_mod]
                have hsh1 : x.toNat <<< 1 = 2 * x.toNat := by rw [Nat.shiftLeft_eq]; omega
                rw [hsh1, Nat.shiftRight_eq_div_pow]
                have hlt := x.isLt
                omega
              cases hb : ((0x3ff#64 : BitVec 64).ule ((x <<< 1) >>> 53)) <;> cases hd : decide (f64Abs x < f64One)
              · exfalso; have ht := h1.mpr (of_decide_eq_false hd); rw [hb] at ht; cases ht
              · rfl
              · rfl
              · exfalso; exact (h1.mp hb) (of_decide_eq_true hd)
            have hSignYIff : ((0#64 : BitVec 64).sle y) = !f64Sign y := by
              have hMsb : f64Sign y = y.msb := by
                unfold f64Sign; rw [BitVec.msb_eq_getLsbD_last]
              rw [hMsb]
              cases hb : (0#64 : BitVec 64).sle y <;> cases hs : y.msb
              · exfalso
                have hge : 0 ≤ y.toInt := by
                  rw [BitVec.toInt_eq_msb_cond, hs]; simp
                have hle : (0#64 : BitVec 64).sle y = true := by
                  rw [BitVec.sle_iff_toInt_le]; simpa using hge
                rw [hb] at hle; cases hle
              · rfl
              · rfl
              · exfalso
                have hlt : y.toInt < 0 := by
                  rw [BitVec.toInt_eq_msb_cond, hs]; simp; have := y.isLt; omega
                have hle : (0#64 : BitVec 64).toInt ≤ y.toInt := BitVec.sle_iff_toInt_le.mp hb
                simp at hle; omega
            have hYMulSelf : Arm64.fpMul64 y y = f64PosInf := by
              have hAbsInf : f64Abs y = f64PosInf := beq_iff_eq.mp hYinf
              have hOr : y = f64PosInf ∨ y = f64NegInf := by
                have hEq := congrArg BitVec.toNat hAbsInf
                unfold f64Abs f64PosInf at hEq
                simp only [BitVec.toNat_and, BitVec.toNat_ofNat] at hEq
                have hm : 0x7fff_ffff_ffff_ffff % 2 ^ 64 = 2 ^ 63 - 1 := by decide
                rw [hm, Nat.and_two_pow_sub_one_eq_mod] at hEq
                have hlt := y.isLt
                by_cases hs : y.toNat < 2 ^ 63
                · left; apply BitVec.eq_of_toNat_eq; unfold f64PosInf; simp; omega
                · right; apply BitVec.eq_of_toNat_eq; unfold f64NegInf; simp; omega
              rcases hOr with rfl | rfl
              · exact fpMul64_posInf_self
              · exact fpMul64_negInf_self
            prog_enter
            prog_steps_block
            rw [hx9, hx8, hLt1Iff, hSignYIff]
            cases hA : decide (f64Abs x < f64One) <;> cases hB : f64Sign y
            · simp only [Bool.not_false, ↓reduceIte]
              have hc : (BitVec.zeroExtend 64 (0#32 ^^^ 0#32) &&& 1#64 != 0#64) = false := by decide
              simp only [hc, Bool.false_eq_true, ↓reduceIte]
              prog_enter; prog_steps_block; apply pow_rodata_ret
              simp only [trunc64_zext128, evalFp2Op64_mul, hy, hYMulSelf]
              exact f64PowRel_of_inf_y hYinf hXnan hxNe1 hxNeNeg1 (by simp [hA, hB])
            · simp only [Bool.not_false, Bool.not_true, Bool.false_eq_true, ↓reduceIte]
              have hc : (BitVec.zeroExtend 64 (0#32 ^^^ 1#32) &&& 1#64 != 0#64) = true := by decide
              simp only [hc, ↓reduceIte]
              prog_enter; prog_steps_block; apply pow_rodata_ret
              exact f64PowRel_of_inf_y hYinf hXnan hxNe1 hxNeNeg1 (by simp [hA, hB]; decide)
            · simp only [Bool.not_true, Bool.not_false, Bool.false_eq_true, ↓reduceIte]
              have hc : (BitVec.zeroExtend 64 (1#32 ^^^ 0#32) &&& 1#64 != 0#64) = true := by decide
              simp only [hc, ↓reduceIte]
              prog_enter; prog_steps_block; apply pow_rodata_ret
              exact f64PowRel_of_inf_y hYinf hXnan hxNe1 hxNeNeg1 (by simp [hA, hB]; decide)
            · simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte]
              have hc : (BitVec.zeroExtend 64 (1#32 ^^^ 1#32) &&& 1#64 != 0#64) = false := by decide
              simp only [hc, Bool.false_eq_true, ↓reduceIte]
              prog_enter; prog_steps_block; apply pow_rodata_ret
              simp only [trunc64_zext128, evalFp2Op64_mul, hy, hYMulSelf]
              exact f64PowRel_of_inf_y hYinf hXnan hxNe1 hxNeNeg1 (by simp [hA, hB])

private theorem bit63_eq_zero_iff (v : BitVec 64) :
    ((v &&& 0x8000_0000_0000_0000#64) == 0#64) = !f64Sign v := by
  unfold f64Sign
  have hEq : (v &&& 0x8000_0000_0000_0000#64) = 0#64 ↔ v.getLsbD 63 = false := by
    constructor
    · intro h
      have h63 := congrArg (fun w : BitVec 64 => w.getLsbD 63) h
      simpa using h63
    · intro h
      apply BitVec.eq_of_getLsbD_eq
      intro i hi
      by_cases h63 : i = 63
      · subst h63; simp only [BitVec.getLsbD_and, BitVec.getLsbD_zero, h, Bool.false_and]
      · simp only [BitVec.getLsbD_and, BitVec.getLsbD_zero]
        have hm : (0x8000_0000_0000_0000#64).getLsbD i = false := by
          simp only [BitVec.getLsbD_ofNat, hi, decide_true, Bool.true_and]
          have : 0x8000_0000_0000_0000 = 2 ^ 63 := by decide
          rw [this, Nat.testBit_two_pow]
          exact decide_eq_false (Ne.symm h63)
        rw [hm, Bool.and_false]
  cases hs : v.getLsbD 63
  · simp only [Bool.not_false, beq_iff_eq]; exact hEq.mpr hs
  · simp only [Bool.not_true]; exact beq_false_of_ne (fun h => by rw [hEq.mp h] at hs; cases hs)

private theorem pow_blk48_ok {pl : LinkPlacement} {onExit : AsmCore.Process.ProcessOutcome → Prop}
    {ab : AllocaId → BitVec 64} {x y : BitVec 64} {x8v : BitVec 64} {d2v : BitVec 128}
    (hx8 : x8v = y)
    (hPosY : f64Sign y = false → F64PowRel x y (d2v.truncate 64))
    (hNegY : f64Sign y = true → F64PowRel x y (Arm64.fpDiv64 f64One (d2v.truncate 64))) :
    powRodataPts pl ⊢ (powCtx pl onExit ab x y).wpBlk 48 [.int .w64 x8v, .v128 d2v] := by
  prog_enter
  prog_steps_block
  split
  · rename_i hNonNeg
    have hySign : f64Sign y = false := by
      have h1 : ((y &&& 0x8000_0000_0000_0000#64) == 0#64) = true := by
        rw [← hx8]; exact hNonNeg
      rw [bit63_eq_zero_iff] at h1
      cases hs : f64Sign y <;> simp [hs] at h1 ⊢
    prog_enter; prog_steps_block; apply pow_rodata_ret
    simp only [trunc64_zext128]
    exact hPosY hySign
  · rename_i hNeg
    have hySign : f64Sign y = true := by
      cases hs : f64Sign y
      · exfalso; apply hNeg
        have h1 : ((y &&& 0x8000_0000_0000_0000#64) == 0#64) = true := by
          rw [bit63_eq_zero_iff, hs]; rfl
        rw [hx8]; exact h1
      · rfl
    prog_enter; prog_steps_block; apply pow_rodata_ret
    simp only [trunc64_zext128, evalFp2Op64_div]
    have h1 : Arm64.evalIntToFp64_32 false (BitVec.truncate 32 1#64) = f64One := evalIntToFp64_32_one
    rw [h1]
    exact hNegY hySign

private theorem pow_blk45_ok {pl : LinkPlacement} {onExit : AsmCore.Process.ProcessOutcome → Prop}
    {ab : AllocaId → BitVec 64} {x y : BitVec 64}
    {xv : BitVec 128} {x8v x9v w10v : BitVec 64}
    (hx : xv.truncate 64 = x) (hx8 : x8v = y) (hx9 : x9v = x)
    (hw10 : w10v = (y >>> 52) &&& 0x7ff#64)
    (hZinX : f64IsZero x = true ∨ f64IsInf x = true ∨ f64IsNaN x = true)
    (hFinY : f64IsFinite y) (hNzY : f64IsZero y = false) :
    powRodataPts pl ⊢ (powCtx pl onExit ab x y).wpBlk 45
      [.v128 xv, .int .w64 x8v, .int .w64 x9v, .int .w64 w10v] := by
  have hw10Nat : (w10v.truncate 32).toNat = (y.toNat >>> 52) % 2048 := by
    rw [hw10]; exact expBits_toNat y
  have hClose : ∀ (neg : Bool),
      (neg = (f64Sign x && f64IsOddInt y)) →
      powRodataPts pl ⊢ (powCtx pl onExit ab x y).wpBlk 48
        [.int .w64 x8v, .v128 ((if neg then f64Neg (Arm64.fpMul64 x x) else Arm64.fpMul64 x x).zeroExtend 128)] := by
    intro neg hNegEq
    apply pow_blk48_ok hx8
    · intro hySign
      simp only [trunc64_zext128]
      rcases hZinX with hXz | hXinf | hXnan
      · have hxOr : x = f64PosZero ∨ x = f64NegZero := by
          have hAbs := congrArg BitVec.toNat (beq_iff_eq.mp hXz)
          unfold f64Abs at hAbs; simp only [BitVec.toNat_and, BitVec.toNat_ofNat] at hAbs
          have hm : 0x7fff_ffff_ffff_ffff % 2 ^ 64 = 2 ^ 63 - 1 := by decide
          rw [hm, Nat.and_two_pow_sub_one_eq_mod] at hAbs
          have hlt := x.isLt
          by_cases hs : x.toNat < 2 ^ 63
          · left; apply BitVec.eq_of_toNat_eq; unfold f64PosZero; simp; omega
          · right; apply BitVec.eq_of_toNat_eq; unfold f64NegZero; simp; omega
        have hMul0 : Arm64.fpMul64 x x = f64PosZero := by
          rcases hxOr with rfl | rfl
          · exact fpMul64_posZero_self
          · exact fpMul64_negZero_self
        refine f64PowRel_of_x_zero_or_inf (Or.inl hXz) hFinY hNzY ?_
        rw [hMul0, hNegEq]; simp only [hXz, hySign, Bool.false_eq_true, ↓reduceIte]
        cases f64Sign x && f64IsOddInt y <;> decide
      · have hxOr : x = f64PosInf ∨ x = f64NegInf := by
          have hAbs := congrArg BitVec.toNat (beq_iff_eq.mp hXinf)
          unfold f64Abs f64PosInf at hAbs; simp only [BitVec.toNat_and, BitVec.toNat_ofNat] at hAbs
          have hm : 0x7fff_ffff_ffff_ffff % 2 ^ 64 = 2 ^ 63 - 1 := by decide
          rw [hm, Nat.and_two_pow_sub_one_eq_mod] at hAbs
          have hlt := x.isLt
          by_cases hs : x.toNat < 2 ^ 63
          · left; apply BitVec.eq_of_toNat_eq; unfold f64PosInf; simp; omega
          · right; apply BitVec.eq_of_toNat_eq; unfold f64NegInf; simp; omega
        have hMulInf : Arm64.fpMul64 x x = f64PosInf := by
          rcases hxOr with rfl | rfl
          · exact fpMul64_posInf_self
          · exact fpMul64_negInf_self
        have hXnz : f64IsZero x = false := f64IsZero_false_of_inf hXinf
        refine f64PowRel_of_x_zero_or_inf (Or.inr hXinf) hFinY hNzY ?_
        rw [hMulInf, hNegEq]; simp only [hXnz, hySign, Bool.false_eq_true, ↓reduceIte]
        cases f64Sign x && f64IsOddInt y <;> decide
      · have hxNe1 : x ≠ f64One := by intro h; subst h; revert hXnan; decide
        have hRnan : f64IsNaN (if neg then f64Neg (Arm64.fpMul64 x x) else Arm64.fpMul64 x x) = true := by
          cases neg
          · simp only [Bool.false_eq_true, ↓reduceIte]
            exact f64IsNaN_fpMul64_of_nan (Or.inl hXnan)
          · simp only [↓reduceIte, f64IsNaN_neg]
            exact f64IsNaN_fpMul64_of_nan (Or.inl hXnan)
        exact f64PowRel_of_nan hNzY hxNe1 (Or.inl hXnan) hRnan
    · intro hySign
      simp only [trunc64_zext128]
      rcases hZinX with hXz | hXinf | hXnan
      · have hxOr : x = f64PosZero ∨ x = f64NegZero := by
          have hAbs := congrArg BitVec.toNat (beq_iff_eq.mp hXz)
          unfold f64Abs at hAbs; simp only [BitVec.toNat_and, BitVec.toNat_ofNat] at hAbs
          have hm : 0x7fff_ffff_ffff_ffff % 2 ^ 64 = 2 ^ 63 - 1 := by decide
          rw [hm, Nat.and_two_pow_sub_one_eq_mod] at hAbs
          have hlt := x.isLt
          by_cases hs : x.toNat < 2 ^ 63
          · left; apply BitVec.eq_of_toNat_eq; unfold f64PosZero; simp; omega
          · right; apply BitVec.eq_of_toNat_eq; unfold f64NegZero; simp; omega
        have hMul0 : Arm64.fpMul64 x x = f64PosZero := by
          rcases hxOr with rfl | rfl
          · exact fpMul64_posZero_self
          · exact fpMul64_negZero_self
        refine f64PowRel_of_x_zero_or_inf (Or.inl hXz) hFinY hNzY ?_
        rw [hMul0, hNegEq]; simp only [hXz, hySign, ↓reduceIte]
        cases f64Sign x && f64IsOddInt y
        · simp only [Bool.false_eq_true, ↓reduceIte, fpDiv64_one_posZero]; decide
        · simp only [↓reduceIte]
          have hN0 : f64Neg f64PosZero = f64NegZero := by decide
          rw [hN0, fpDiv64_one_negZero]; decide
      · have hxOr : x = f64PosInf ∨ x = f64NegInf := by
          have hAbs := congrArg BitVec.toNat (beq_iff_eq.mp hXinf)
          unfold f64Abs f64PosInf at hAbs; simp only [BitVec.toNat_and, BitVec.toNat_ofNat] at hAbs
          have hm : 0x7fff_ffff_ffff_ffff % 2 ^ 64 = 2 ^ 63 - 1 := by decide
          rw [hm, Nat.and_two_pow_sub_one_eq_mod] at hAbs
          have hlt := x.isLt
          by_cases hs : x.toNat < 2 ^ 63
          · left; apply BitVec.eq_of_toNat_eq; unfold f64PosInf; simp; omega
          · right; apply BitVec.eq_of_toNat_eq; unfold f64NegInf; simp; omega
        have hMulInf : Arm64.fpMul64 x x = f64PosInf := by
          rcases hxOr with rfl | rfl
          · exact fpMul64_posInf_self
          · exact fpMul64_negInf_self
        have hXnz : f64IsZero x = false := f64IsZero_false_of_inf hXinf
        refine f64PowRel_of_x_zero_or_inf (Or.inr hXinf) hFinY hNzY ?_
        rw [hMulInf, hNegEq]; simp only [hXnz, hySign, Bool.false_eq_true, ↓reduceIte]
        cases f64Sign x && f64IsOddInt y
        · simp only [Bool.false_eq_true, ↓reduceIte, fpDiv64_one_posInf]; decide
        · simp only [↓reduceIte]
          have hNi : f64Neg f64PosInf = f64NegInf := by decide
          rw [hNi, fpDiv64_one_negInf]; decide
      · have hxNe1 : x ≠ f64One := by intro h; subst h; revert hXnan; decide
        have hRnan : f64IsNaN (Arm64.fpDiv64 f64One (if neg then f64Neg (Arm64.fpMul64 x x) else Arm64.fpMul64 x x)) = true := by
          apply f64IsNaN_fpDiv64_of_nan; right
          cases neg
          · simp only [Bool.false_eq_true, ↓reduceIte]
            exact f64IsNaN_fpMul64_of_nan (Or.inl hXnan)
          · simp only [↓reduceIte, f64IsNaN_neg]
            exact f64IsNaN_fpMul64_of_nan (Or.inl hXnan)
        exact f64PowRel_of_nan hNzY hxNe1 (Or.inl hXnan) hRnan
  prog_enter
  prog_steps_block
  split
  · rename_i hxNonNeg
    have hxSign : f64Sign x = false := by
      have h1 : ((x &&& 0x8000_0000_0000_0000#64) == 0#64) = true := by rw [← hx9]; exact hxNonNeg
      rw [bit63_eq_zero_iff] at h1
      cases hs : f64Sign x <;> simp [hs] at h1 ⊢
    simpa only [hx, evalFp2Op64_mul, Bool.false_eq_true, ↓reduceIte] using
      hClose false (by rw [hxSign]; rfl)
  · rename_i hxNeg
    have hxSign : f64Sign x = true := by
      cases hs : f64Sign x
      · exfalso; apply hxNeg
        have h1 : ((x &&& 0x8000_0000_0000_0000#64) == 0#64) = true := by
          rw [bit63_eq_zero_iff, hs]; rfl
        rw [hx9]; exact h1
      · rfl
    have hChk := f64IsInt_checkint hFinY hNzY
    dsimp only at hChk
    have hRangeIff : evalOvfPred .addU .w32 (w10v.truncate 32 - 0x434#32) 0x35#32 = true ↔
        0x3ff ≤ (y.toNat >>> 52) % 2048 ∧ (y.toNat >>> 52) % 2048 ≤ 0x433 := by
      unfold evalOvfPred
      simp only [decide_eq_true_eq, BitVec.toNat_sub, BitVec.toNat_ofNat, W.bits, hw10Nat]
      have hlt2048 : (y.toNat >>> 52) % 2048 < 2048 := Nat.mod_lt _ (by decide)
      omega
    prog_enter
    prog_steps_block
    split
    · rename_i hInRange
      have ⟨hLo, hHi⟩ := hRangeIff.mp hInRange
      have ⟨_, hOddEq⟩ := hChk.2.2 hLo hHi
      have hShEq : ((0x433#32 - w10v.truncate 32).zeroExtend 64).toNat % 64 =
          0x433 - (y.toNat >>> 52) % 2048 := by
        simp only [BitVec.zeroExtend_eq_setWidth, BitVec.toNat_setWidth, BitVec.toNat_sub,
          BitVec.toNat_ofNat, hw10Nat]
        omega
      prog_enter
      prog_steps_block
      have hSelEq : (BitVec.truncate 64
          (if (if (1#64 <<< ((BitVec.zeroExtend 64 (1075#32 - BitVec.truncate 32 w10v)).toNat % 64) - 1#64 &&& y == 0#64) = true
               then 1#64 <<< ((BitVec.zeroExtend 64 (1075#32 - BitVec.truncate 32 w10v)).toNat % 64) &&& y == 0#64
               else true) = true
           then BitVec.zeroExtend 128 (Arm64.fpMul64 x x)
           else BitVec.zeroExtend 128 (f64Neg (Arm64.fpMul64 x x)))) =
          (if f64IsOddInt y = true then f64Neg (Arm64.fpMul64 x x) else Arm64.fpMul64 x x) := by
        rw [hShEq, hOddEq]
        have hBneEq : ∀ a : BitVec 64, (a != 0#64) = !(a == 0#64) := fun a => by
          cases h : (a == 0#64) <;> simp [bne, h]
        rw [hBneEq]
        cases (1#64 <<< (1075 - y.toNat >>> 52 % 2048) - 1#64 &&& y == 0#64) <;>
          cases (1#64 <<< (1075 - y.toNat >>> 52 % 2048) &&& y == 0#64) <;>
          simp
      simp only [hx, hx8, evalFp2Op64_mul, evalFp1Op64_neg]
      prog_steps_block
      by_cases hyNonNeg : (y &&& 0x8000_0000_0000_0000#64 == 0#64) = true
      · simp only [hyNonNeg, ↓reduceIte]
        have hySign : f64Sign y = false := by
          rw [bit63_eq_zero_iff] at hyNonNeg
          cases hs : f64Sign y <;> simp [hs] at hyNonNeg ⊢
        prog_enter; prog_steps_block; apply pow_rodata_ret
        simp only [trunc64_zext128]
        rw [hSelEq]
        -- Reuse the exact proof for y ≥ 0
        rcases hZinX with hXz | hXinf | hXnan
        · have hxOr : x = f64PosZero ∨ x = f64NegZero := by
            have hAbs := congrArg BitVec.toNat (beq_iff_eq.mp hXz)
            unfold f64Abs at hAbs; simp only [BitVec.toNat_and, BitVec.toNat_ofNat] at hAbs
            have hm : 0x7fff_ffff_ffff_ffff % 2 ^ 64 = 2 ^ 63 - 1 := by decide
            rw [hm, Nat.and_two_pow_sub_one_eq_mod] at hAbs
            have hlt := x.isLt
            by_cases hs : x.toNat < 2 ^ 63
            · left; apply BitVec.eq_of_toNat_eq; unfold f64PosZero; simp; omega
            · right; apply BitVec.eq_of_toNat_eq; unfold f64NegZero; simp; omega
          have hMul0 : Arm64.fpMul64 x x = f64PosZero := by
            rcases hxOr with rfl | rfl
            · exact fpMul64_posZero_self
            · exact fpMul64_negZero_self
          refine f64PowRel_of_x_zero_or_inf (Or.inl hXz) hFinY hNzY ?_
          rw [hMul0]; simp only [hXz, hySign, hxSign, Bool.true_and, Bool.false_eq_true, ↓reduceIte]
          cases f64IsOddInt y <;> decide
        · have hxOr : x = f64PosInf ∨ x = f64NegInf := by
            have hAbs := congrArg BitVec.toNat (beq_iff_eq.mp hXinf)
            unfold f64Abs f64PosInf at hAbs; simp only [BitVec.toNat_and, BitVec.toNat_ofNat] at hAbs
            have hm : 0x7fff_ffff_ffff_ffff % 2 ^ 64 = 2 ^ 63 - 1 := by decide
            rw [hm, Nat.and_two_pow_sub_one_eq_mod] at hAbs
            have hlt := x.isLt
            by_cases hs : x.toNat < 2 ^ 63
            · left; apply BitVec.eq_of_toNat_eq; unfold f64PosInf; simp; omega
            · right; apply BitVec.eq_of_toNat_eq; unfold f64NegInf; simp; omega
          have hMulInf : Arm64.fpMul64 x x = f64PosInf := by
            rcases hxOr with rfl | rfl
            · exact fpMul64_posInf_self
            · exact fpMul64_negInf_self
          have hXnz : f64IsZero x = false := f64IsZero_false_of_inf hXinf
          refine f64PowRel_of_x_zero_or_inf (Or.inr hXinf) hFinY hNzY ?_
          rw [hMulInf]; simp only [hXnz, hySign, hxSign, Bool.true_and, Bool.false_eq_true, ↓reduceIte]
          cases f64IsOddInt y <;> decide
        · have hxNe1 : x ≠ f64One := by intro h; subst h; revert hXnan; decide
          have hRnan : f64IsNaN (if f64IsOddInt y = true then f64Neg (Arm64.fpMul64 x x) else Arm64.fpMul64 x x) = true := by
            cases f64IsOddInt y
            · simp only [Bool.false_eq_true, ↓reduceIte]; exact f64IsNaN_fpMul64_of_nan (Or.inl hXnan)
            · simp only [↓reduceIte, f64IsNaN_neg]; exact f64IsNaN_fpMul64_of_nan (Or.inl hXnan)
          exact f64PowRel_of_nan hNzY hxNe1 (Or.inl hXnan) hRnan
      · simp only [hyNonNeg, Bool.false_eq_true, ↓reduceIte]
        have hySign : f64Sign y = true := by
          cases hs : f64Sign y
          · exfalso; apply hyNonNeg; rw [bit63_eq_zero_iff, hs]; rfl
          · rfl
        prog_enter; prog_steps_block; apply pow_rodata_ret
        simp only [trunc64_zext128, evalFp2Op64_div]
        have h1 : Arm64.evalIntToFp64_32 false (BitVec.truncate 32 1#64) = f64One := evalIntToFp64_32_one
        rw [h1, hSelEq]
        rcases hZinX with hXz | hXinf | hXnan
        · have hxOr : x = f64PosZero ∨ x = f64NegZero := by
            have hAbs := congrArg BitVec.toNat (beq_iff_eq.mp hXz)
            unfold f64Abs at hAbs; simp only [BitVec.toNat_and, BitVec.toNat_ofNat] at hAbs
            have hm : 0x7fff_ffff_ffff_ffff % 2 ^ 64 = 2 ^ 63 - 1 := by decide
            rw [hm, Nat.and_two_pow_sub_one_eq_mod] at hAbs
            have hlt := x.isLt
            by_cases hs : x.toNat < 2 ^ 63
            · left; apply BitVec.eq_of_toNat_eq; unfold f64PosZero; simp; omega
            · right; apply BitVec.eq_of_toNat_eq; unfold f64NegZero; simp; omega
          have hMul0 : Arm64.fpMul64 x x = f64PosZero := by
            rcases hxOr with rfl | rfl
            · exact fpMul64_posZero_self
            · exact fpMul64_negZero_self
          refine f64PowRel_of_x_zero_or_inf (Or.inl hXz) hFinY hNzY ?_
          rw [hMul0]; simp only [hXz, hySign, hxSign, Bool.true_and, ↓reduceIte]
          cases f64IsOddInt y
          · simp only [Bool.false_eq_true, ↓reduceIte, fpDiv64_one_posZero]; decide
          · simp only [↓reduceIte]
            have hN0 : f64Neg f64PosZero = f64NegZero := by decide
            rw [hN0, fpDiv64_one_negZero]; decide
        · have hxOr : x = f64PosInf ∨ x = f64NegInf := by
            have hAbs := congrArg BitVec.toNat (beq_iff_eq.mp hXinf)
            unfold f64Abs f64PosInf at hAbs; simp only [BitVec.toNat_and, BitVec.toNat_ofNat] at hAbs
            have hm : 0x7fff_ffff_ffff_ffff % 2 ^ 64 = 2 ^ 63 - 1 := by decide
            rw [hm, Nat.and_two_pow_sub_one_eq_mod] at hAbs
            have hlt := x.isLt
            by_cases hs : x.toNat < 2 ^ 63
            · left; apply BitVec.eq_of_toNat_eq; unfold f64PosInf; simp; omega
            · right; apply BitVec.eq_of_toNat_eq; unfold f64NegInf; simp; omega
          have hMulInf : Arm64.fpMul64 x x = f64PosInf := by
            rcases hxOr with rfl | rfl
            · exact fpMul64_posInf_self
            · exact fpMul64_negInf_self
          have hXnz : f64IsZero x = false := f64IsZero_false_of_inf hXinf
          refine f64PowRel_of_x_zero_or_inf (Or.inr hXinf) hFinY hNzY ?_
          rw [hMulInf]; simp only [hXnz, hySign, hxSign, Bool.true_and, Bool.false_eq_true, ↓reduceIte]
          cases f64IsOddInt y
          · simp only [Bool.false_eq_true, ↓reduceIte, fpDiv64_one_posInf]; decide
          · simp only [↓reduceIte]
            have hNi : f64Neg f64PosInf = f64NegInf := by decide
            rw [hNi, fpDiv64_one_negInf]; decide
        · have hxNe1 : x ≠ f64One := by intro h; subst h; revert hXnan; decide
          have hRnan : f64IsNaN (Arm64.fpDiv64 f64One (if f64IsOddInt y = true then f64Neg (Arm64.fpMul64 x x) else Arm64.fpMul64 x x)) = true := by
            apply f64IsNaN_fpDiv64_of_nan; right
            cases f64IsOddInt y
            · simp only [Bool.false_eq_true, ↓reduceIte]; exact f64IsNaN_fpMul64_of_nan (Or.inl hXnan)
            · simp only [↓reduceIte, f64IsNaN_neg]; exact f64IsNaN_fpMul64_of_nan (Or.inl hXnan)
          exact f64PowRel_of_nan hNzY hxNe1 (Or.inl hXnan) hRnan
    · rename_i hOutRange
      have hNotIn : ¬ (0x3ff ≤ (y.toNat >>> 52) % 2048 ∧ (y.toNat >>> 52) % 2048 ≤ 0x433) :=
        fun h => hOutRange (hRangeIff.mpr h)
      have hOddFalse : f64IsOddInt y = false := by
        by_cases hlt : (y.toNat >>> 52) % 2048 < 0x3ff
        · exact (hChk.1 hlt).2
        · exact (hChk.2.1 (by omega)).2
      simpa only [hx, evalFp2Op64_mul, Bool.false_eq_true, ↓reduceIte] using
        hClose false (by rw [hxSign, hOddFalse]; rfl)

private theorem pow_blk8_ok {pl : LinkPlacement} {onExit : AsmCore.Process.ProcessOutcome → Prop}
    {ab : AllocaId → BitVec 64} {x y : BitVec 64}
    {xv yv : BitVec 128} {x8v x9v w10v w11v : BitVec 64}
    (hx : xv.truncate 64 = x) (hy : yv.truncate 64 = y)
    (hx8 : x8v = y) (hx9 : x9v = x)
    (hw10 : w10v = (y >>> 52) &&& 0x7ff#64)
    (hw11 : w11v.truncate 32 = w10v.truncate 32 - 0x43e#32)
    (hFinX : f64IsFinite x) (hNzX : f64IsZero x = false)
    (hFinY : f64IsFinite y) (hNzY : f64IsZero y = false) :
    powRodataPts pl ⊢ (powCtx pl onExit ab x y).wpBlk 8
      [.v128 xv, .v128 yv, .int .w64 x8v, .int .w64 x9v, .int .w64 w10v, .int .w64 w11v] := by
  have hw10Nat : (w10v.truncate 32).toNat = (y.toNat >>> 52) % 2048 := by
    rw [hw10]; exact expBits_toNat y
  have hChk := f64IsInt_checkint hFinY hNzY
  dsimp only at hChk
  have hW12Pos : f64Sign x = false →
      ((x >>> 52).truncate 32) = ((f64Abs x >>> 52) &&& 0x7ff#64).truncate 32 := by
    intro hs
    have hAbsEq : f64Abs x = x := by
      unfold f64Abs
      apply BitVec.eq_of_getLsbD_eq; intro i hi
      by_cases h63 : i = 63
      · subst h63
        have hm : (0x7fff_ffff_ffff_ffff#64).getLsbD 63 = false := by decide
        unfold f64Sign at hs
        simp only [BitVec.getLsbD_and, hm, Bool.and_false, hs]
      · simp only [BitVec.getLsbD_and]
        have hm : (0x7fff_ffff_ffff_ffff#64).getLsbD i = true := by
          simp only [BitVec.getLsbD_ofNat, hi, decide_true, Bool.true_and]
          have : 0x7fff_ffff_ffff_ffff = 2 ^ 63 - 1 := by decide
          rw [this, Nat.testBit_two_pow_sub_one]; exact decide_eq_true (by omega)
        rw [hm, Bool.and_true]
    rw [hAbsEq]
    apply BitVec.eq_of_toNat_eq
    simp only [BitVec.truncate_eq_setWidth, BitVec.toNat_setWidth, BitVec.toNat_and,
      BitVec.toNat_ushiftRight, BitVec.toNat_ofNat]
    have h2047 : 0x7ff % 2 ^ 64 = 2 ^ 11 - 1 := by decide
    rw [h2047, Nat.and_two_pow_sub_one_eq_mod]
    have hLt2048 : x.toNat >>> 52 < 2048 := by
      have hLt63 : x.toNat < 2 ^ 63 := by
        have hlt := x.isLt
        unfold f64Sign at hs
        have hMsb : x.msb = false := by rw [BitVec.msb_eq_getLsbD_last]; exact hs
        rw [BitVec.msb_eq_decide] at hMsb; simp at hMsb; omega
      rw [Nat.shiftRight_eq_div_pow]; omega
    rw [Nat.mod_eq_of_lt hLt2048, Nat.mod_eq_of_lt (by omega)]
  have hW12Neg : ((BitVec.zeroExtend 64 ((x >>> 52).truncate 32 &&& 0x7ff#32)).truncate 32) =
      ((f64Abs x >>> 52) &&& 0x7ff#64).truncate 32 := by
    apply BitVec.eq_of_toNat_eq
    rw [expBits_toNat, exp_abs_eq]
    simp only [BitVec.truncate_eq_setWidth, BitVec.toNat_setWidth,
      BitVec.toNat_and, BitVec.toNat_ushiftRight, BitVec.toNat_ofNat]
    have h2047 : 0x7ff % 2 ^ 32 = 2 ^ 11 - 1 := by decide
    rw [h2047, Nat.and_two_pow_sub_one_eq_mod]
    have hLt : x.toNat >>> 52 < 2 ^ 32 := by
      rw [Nat.shiftRight_eq_div_pow]; have := x.isLt; omega
    rw [Nat.mod_eq_of_lt hLt]
    have h2048 : (x.toNat >>> 52) % 2048 < 2 ^ 32 := Nat.lt_trans (Nat.mod_lt _ (by decide)) (by decide)
    rw [Nat.mod_eq_of_lt (Nat.lt_trans h2048 (by decide)), Nat.mod_eq_of_lt h2048]
  prog_enter
  prog_steps_block
  split
  · rename_i hxNeg_h
    have hxSign : f64Sign x = true := by
      cases hs : f64Sign x
      · exfalso
        have h0 : ((x &&& 0x8000_0000_0000_0000#64) == 0#64) = true := by rw [bit63_eq_zero_iff, hs]; rfl
        have hEq0 : (x &&& 0x8000_0000_0000_0000#64) = 0#64 := beq_iff_eq.mp h0
        rw [hx9, hEq0] at hxNeg_h; simp at hxNeg_h
      · rfl
    prog_enter
    prog_steps_block
    split
    · rename_i hLt3ff_h
      have hLt3ff : (y.toNat >>> 52) % 2048 < 0x3ff := by
        have h1 : w10v.truncate 32 < 0x3ff#32 := by simpa [BitVec.ult_iff_lt] using hLt3ff_h
        rw [BitVec.lt_def] at h1; rw [← hw10Nat]; exact h1
      have hNotInt := (hChk.1 hLt3ff).1
      apply pow_blk33_ok
      intro r hr; exact f64PowRel_of_neg_nonint hFinX hNzX hFinY hNzY hxSign hNotInt hr
    · rename_i hGe3ff_h
      have hGe3ff : 0x3ff ≤ (y.toNat >>> 52) % 2048 := by
        have h1 : ¬ (w10v.truncate 32 < 0x3ff#32) := by
          intro hlt; apply hGe3ff_h; simpa [BitVec.ult_iff_lt] using hlt
        rw [BitVec.lt_def] at h1; rw [hw10Nat] at h1; simp only [BitVec.toNat_ofNat] at h1; omega
      prog_enter
      prog_steps_block
      split
      · rename_i hLe433_h
        have hLe433 : (y.toNat >>> 52) % 2048 ≤ 0x433 := by
          have h1 : w10v.truncate 32 ≤ 0x433#32 := by simpa [BitVec.ule_iff_le] using hLe433_h
          rw [BitVec.le_def] at h1; rw [hw10Nat] at h1; simp only [BitVec.toNat_ofNat] at h1; exact h1
        have ⟨hIntEq, hOddEq⟩ := hChk.2.2 hGe3ff hLe433
        have hShEq : ((0x433#32 - w10v.truncate 32).zeroExtend 64).toNat % 64 =
            0x433 - (y.toNat >>> 52) % 2048 := by
          simp only [BitVec.zeroExtend_eq_setWidth, BitVec.toNat_setWidth, BitVec.toNat_sub,
            BitVec.toNat_ofNat, hw10Nat]
          omega
        prog_enter
        prog_steps_block
        split
        · rename_i hMask0
          have hIsInt : f64IsInt y = true := by
            rw [hIntEq]; simpa only [hx8, hShEq] using hMask0
          prog_enter
          prog_steps_block
          split
          · rename_i hBit0
            have hOddFalse : f64IsOddInt y = false := by
              rw [hOddEq]
              have hB0 : (1#64 <<< (1075 - y.toNat >>> 52 % 2048) &&& y == 0#64) = true := by
                simpa only [hx8, hShEq] using hBit0
              have hBeq : (1#64 <<< (1075 - y.toNat >>> 52 % 2048) &&& y) = 0#64 := beq_iff_eq.mp hB0
              simp [hBeq]
            prog_enter; prog_pure; prog_term; prog_term
            prog_enter; prog_isa_raw; prog_pure_n 6; prog_term; prog_term
            exact pow_blk10_ok hx hy hFinX hNzX hFinY hNzY (by rw [hx]; rfl) hw10 hw11
              (by rw [hx9]; exact hW12Neg) (by simp [hxSign, hOddFalse]) (fun _ => hIsInt)
          · rename_i hBitNz
            have hOddTrue : f64IsOddInt y = true := by
              rw [hOddEq]
              have hM0 : (1#64 <<< (1075 - y.toNat >>> 52 % 2048) - 1#64 &&& y == 0#64) = true := by
                simpa only [hx8, hShEq] using hMask0
              have hBne : (1#64 <<< (1075 - y.toNat >>> 52 % 2048) &&& y != 0#64) = true := by
                rw [bne_iff_ne]; intro heq; apply hBitNz
                rw [hx8, hShEq, heq]; rfl
              simp [hM0, hBne]
            prog_enter; prog_pure; prog_term; prog_term
            prog_enter; prog_isa_raw; prog_pure_n 6; prog_term; prog_term
            exact pow_blk10_ok hx hy hFinX hNzX hFinY hNzY (by rw [hx]; rfl) hw10 hw11
              (by rw [hx9]; exact hW12Neg) (by simp [hxSign, hOddTrue]) (fun _ => hIsInt)
        · rename_i hMaskNz
          have hNotInt : f64IsInt y = false := by
            rw [hIntEq]
            cases hM : (1#64 <<< (1075 - y.toNat >>> 52 % 2048) - 1#64 &&& y == 0#64)
            · rfl
            · exfalso; apply hMaskNz; simpa only [hx8, hShEq] using hM
          apply pow_blk33_ok
          intro r hr; exact f64PowRel_of_neg_nonint hFinX hNzX hFinY hNzY hxSign hNotInt hr
      · rename_i hGt433_h
        have hGt433 : 0x433 < (y.toNat >>> 52) % 2048 := by
          have h1 : ¬ (w10v.truncate 32 ≤ 0x433#32) := by
            intro hle; apply hGt433_h; simpa [BitVec.ule_iff_le] using hle
          rw [BitVec.le_def] at h1; rw [hw10Nat] at h1; simp only [BitVec.toNat_ofNat] at h1; omega
        have ⟨hIsInt, hOddFalse⟩ := hChk.2.1 hGt433
        prog_enter; prog_pure; prog_term; prog_term
        prog_enter; prog_isa_raw; prog_pure_n 6; prog_term; prog_term
        exact pow_blk10_ok hx hy hFinX hNzX hFinY hNzY (by rw [hx]; rfl) hw10 hw11
          (by rw [hx9]; exact hW12Neg) (by simp [hxSign, hOddFalse]) (fun _ => hIsInt)
  · rename_i hxPos_h
    have hxSign : f64Sign x = false := by
      cases hs : f64Sign x
      · rfl
      · exfalso; apply hxPos_h
        have hne : (x &&& 0x8000_0000_0000_0000#64) ≠ 0#64 := by
          intro h0; have h1 := bit63_eq_zero_iff x
          rw [h0, hs] at h1; simp at h1
        rw [hx9]; exact bne_iff_ne.mpr hne
    have hAbsEq : x = f64Abs x := by
      unfold f64Abs; apply BitVec.eq_of_getLsbD_eq; intro i hi
      by_cases h63 : i = 63
      · subst h63
        have hm : (0x7fff_ffff_ffff_ffff#64).getLsbD 63 = false := by decide
        unfold f64Sign at hxSign
        simp only [BitVec.getLsbD_and, hm, Bool.and_false, hxSign]
      · simp only [BitVec.getLsbD_and]
        have hm : (0x7fff_ffff_ffff_ffff#64).getLsbD i = true := by
          simp only [BitVec.getLsbD_ofNat, hi, decide_true, Bool.true_and]
          have : 0x7fff_ffff_ffff_ffff = 2 ^ 63 - 1 := by decide
          rw [this, Nat.testBit_two_pow_sub_one]; exact decide_eq_true (by omega)
        rw [hm, Bool.and_true]
    prog_enter; prog_pure; prog_term; prog_term
    exact pow_blk10_ok hx hy hFinX hNzX hFinY hNzY (hx9.trans hAbsEq) hw10 hw11
      (by rw [hx9]; exact hW12Pos hxSign) (by simp [hxSign]) (fun h => by rw [hxSign] at h; cases h)

private theorem fcvt_posInf_shl1_sub1 :
    ((BitVec.truncate 64 (BitVec.zeroExtend 128
      (Arm64.evalFpCvt32To64 (BitVec.truncate 32 (BitVec.zeroExtend 128 (BitVec.truncate 32 2139095040#64))))) <<< 1) - 1#64) =
      0xffdf_ffff_ffff_ffff#64 := by
  rw [trunc64_zext128, fcvt_posInf_shl1]; decide

private theorem pow_blk6_ok {pl : LinkPlacement} {onExit : AsmCore.Process.ProcessOutcome → Prop}
    {ab : AllocaId → BitVec 64} {x y : BitVec 64}
    {xv yv : BitVec 128} {x8v x9v w10v w11v : BitVec 64}
    (hx : xv.truncate 64 = x) (hy : yv.truncate 64 = y)
    (hx8 : x8v = y) (hx9 : x9v = x)
    (hw10 : w10v = (y >>> 52) &&& 0x7ff#64)
    (hw11 : w11v.truncate 32 = w10v.truncate 32 - 0x43e#32) :
    powRodataPts pl ⊢ (powCtx pl onExit ab x y).wpBlk 6
      [.v128 xv, .v128 yv, .int .w64 x8v, .int .w64 x9v, .int .w64 w10v, .int .w64 w11v] := by
  prog_enter
  prog_steps_block
  split
  · rename_i hZinY_h
    have hZinY : f64IsZero y = true ∨ f64IsInf y = true ∨ f64IsNaN y = true := by
      apply (zeroinfnan_iff y).mp
      have h1 : (0xffdf_ffff_ffff_ffff#64 : BitVec 64) ≤ ((y <<< 1) - 1#64) := by
        rw [← BitVec.ule_iff_le]
        simpa only [hx8, fcvt_posInf_shl1_sub1] using hZinY_h
      exact h1
    exact pow_blk38_ok hx hy hx8 hx9 (by rw [hx8]) hZinY
  · rename_i hNotZinY_h
    have hNotZinY : ¬ (((y <<< 1) - 1#64) ≥ 0xffdf_ffff_ffff_ffff#64) := by
      intro hge; apply hNotZinY_h
      have h1 : (0xffdf_ffff_ffff_ffff#64 : BitVec 64).ule ((y <<< 1) - 1#64) = true :=
        BitVec.ule_iff_le.mpr hge
      simpa only [hx8, fcvt_posInf_shl1_sub1] using h1
    have ⟨hFinY, hNzY, _, _⟩ := f64IsFinite_of_not_zeroinfnan hNotZinY
    prog_enter
    prog_steps_block
    split
    · rename_i hZinX_h
      have hZinX : f64IsZero x = true ∨ f64IsInf x = true ∨ f64IsNaN x = true := by
        apply (zeroinfnan_iff x).mp
        have h1 : (0xffdf_ffff_ffff_ffff#64 : BitVec 64) ≤ ((x <<< 1) - 1#64) := by
          rw [← BitVec.ule_iff_le]
          simpa only [hx9, fcvt_posInf_shl1_sub1] using hZinX_h
        exact h1
      exact pow_blk45_ok hx hx8 hx9 hw10 hZinX hFinY hNzY
    · rename_i hNotZinX_h
      have hNotZinX : ¬ (((x <<< 1) - 1#64) ≥ 0xffdf_ffff_ffff_ffff#64) := by
        intro hge; apply hNotZinX_h
        have h1 : (0xffdf_ffff_ffff_ffff#64 : BitVec 64).ule ((x <<< 1) - 1#64) = true :=
          BitVec.ule_iff_le.mpr hge
        simpa only [hx9, fcvt_posInf_shl1_sub1] using h1
      have ⟨hFinX, hNzX, _, _⟩ := f64IsFinite_of_not_zeroinfnan hNotZinX
      exact pow_blk8_ok hx hy hx8 hx9 hw10 hw11 hFinX hNzX hFinY hNzY

private theorem pow_cmn_7fe_hs_iff (x : BitVec 64) :
    evalOvfPred .addU .w32 ((0xffff_f801#64 + (x >>> 52)).truncate 32) 0x7fe#32 = true ↔
      0x0010_0000_0000_0000#64 ≤ x ∧ x < 0x7ff0_0000_0000_0000#64 := by
  unfold evalOvfPred
  simp only [decide_eq_true_eq, BitVec.truncate_eq_setWidth, BitVec.toNat_setWidth,
    BitVec.toNat_add, BitVec.toNat_ushiftRight, BitVec.toNat_ofNat, BitVec.le_def,
    BitVec.lt_def, W.bits]
  rw [Nat.shiftRight_eq_div_pow]
  have hlt := x.isLt
  omega

private theorem pow_entry_wp {pl : LinkPlacement} {onExit : AsmCore.Process.ProcessOutcome → Prop}
    {ab : AllocaId → BitVec 64} {xv yv : BitVec 128} :
    powRodataPts pl ⊢ (powCtx pl onExit ab (xv.truncate 64) (yv.truncate 64)).wpBlk 0
      [.v128 xv, .v128 yv] := by
  let x : BitVec 64 := xv.truncate 64
  let y : BitVec 64 := yv.truncate 64
  have hw10Nat : (((y >>> 52) &&& 0x7ff#64).truncate 32).toNat = (y.toNat >>> 52) % 2048 :=
    expBits_toNat y
  have hw11Trunc : (BitVec.zeroExtend 64 (((y >>> 52) &&& 0x7ff#64).truncate 32 - 0x43e#32)).truncate 32 =
      ((y >>> 52) &&& 0x7ff#64).truncate 32 - 0x43e#32 := by
    apply BitVec.eq_of_toNat_eq
    simp only [BitVec.truncate_eq_setWidth, BitVec.toNat_setWidth]
    have hlt := (((y >>> 52) &&& 0x7ff#64).truncate 32 - 0x43e#32).isLt
    rw [Nat.mod_eq_of_lt (Nat.lt_trans hlt (by decide)), Nat.mod_eq_of_lt hlt]
  have hw11Eq : ((y >>> 52) &&& 0x7ff#64).truncate 32 - 0x43e#32 =
      BitVec.ofNat 32 ((y.toNat >>> 52) % 2048) - 0x43e#32 := by
    have hEq : ((y >>> 52) &&& 0x7ff#64).truncate 32 = BitVec.ofNat 32 ((y.toNat >>> 52) % 2048) := by
      apply BitVec.eq_of_toNat_eq
      rw [hw10Nat]; simp only [BitVec.toNat_ofNat]
      exact (Nat.mod_eq_of_lt (Nat.lt_trans (Nat.mod_lt _ (by decide)) (by decide))).symm
    rw [hEq]
  prog_enter
  prog_steps_block
  split
  · rename_i hFastX_h
    have ⟨hxLo, hxHi⟩ := (pow_cmn_7fe_hs_iff x).mp hFastX_h
    prog_enter
    prog_steps_block
    split
    · rename_i hFastY_h
      have hExpYRange : 0x3be ≤ (y.toNat >>> 52) % 2048 ∧ (y.toNat >>> 52) % 2048 < 0x43e := by
        have hCond := (pow_cmn_81_hi_iff ((y.toNat >>> 52) % 2048) (Nat.mod_lt _ (by decide))).mp
        rw [← hw11Eq] at hCond
        have hFold : ∀ a : BitVec 32, a - 1086#32 + 129#32 = a + 4294966339#32 := fun a => by
          rw [BitVec.sub_eq_add_neg, BitVec.add_assoc]; rfl
        rw [hFold] at hCond
        exact hCond hFastY_h
      have hxSign : f64Sign x = false := by
        unfold f64Sign
        have hlt : x.toNat < 2 ^ 63 := by
          have h1 : x.toNat < (0x7ff0_0000_0000_0000#64).toNat := hxHi
          simp only [BitVec.toNat_ofNat] at h1; omega
        have hMsb : x.msb = false := by rw [BitVec.msb_eq_decide]; simp; omega
        rw [← BitVec.msb_eq_getLsbD_last]; exact hMsb
      have hFinX : f64IsFinite x := by
        unfold f64IsFinite f64Abs f64PosInf
        rw [BitVec.lt_def, BitVec.toNat_and]
        have hm : (0x7fff_ffff_ffff_ffff#64).toNat = 2 ^ 63 - 1 := by decide
        rw [hm, Nat.and_two_pow_sub_one_eq_mod]
        have h1 : x.toNat < (0x7ff0_0000_0000_0000#64).toNat := hxHi
        simp only [BitVec.toNat_ofNat] at h1 ⊢; omega
      have hNzX : f64IsZero x = false := by
        unfold f64IsZero f64Abs
        apply beq_false_of_ne; intro h0
        have hEq := congrArg BitVec.toNat h0
        simp only [BitVec.toNat_and, BitVec.toNat_ofNat] at hEq
        have hm : 0x7fff_ffff_ffff_ffff % 2 ^ 64 = 2 ^ 63 - 1 := by decide
        rw [hm, Nat.and_two_pow_sub_one_eq_mod] at hEq
        have h1 : (0x0010_0000_0000_0000#64).toNat ≤ x.toNat := hxLo
        have h2 : x.toNat < (0x7ff0_0000_0000_0000#64).toNat := hxHi
        simp only [BitVec.toNat_ofNat] at h1 h2; omega
      have hFinY : f64IsFinite y := by
        unfold f64IsFinite f64Abs f64PosInf
        rw [BitVec.lt_def, BitVec.toNat_and]
        have hm : (0x7fff_ffff_ffff_ffff#64).toNat = 2 ^ 63 - 1 := by decide
        rw [hm, Nat.and_two_pow_sub_one_eq_mod]
        have hlt := y.isLt
        have hsh : y.toNat >>> 52 = y.toNat / 2 ^ 52 := Nat.shiftRight_eq_div_pow _ _
        rw [hsh] at hExpYRange; simp only [BitVec.toNat_ofNat]; omega
      have hNzY : f64IsZero y = false := by
        unfold f64IsZero f64Abs
        apply beq_false_of_ne; intro h0
        have h1 : (y.toNat >>> 52) % 2048 = 0 := exp_zero_of_f64IsZero (beq_iff_eq.mpr h0)
        omega
      prog_enter; prog_pure; prog_term
      refine pow_blk3_ok (pow_normal_x9_k_bound hxLo hxHi) hExpYRange.2 (Or.inl rfl) ?_
      by_cases hx1 : x = f64One
      · exact Or.inl ⟨hx1, hx1, rfl⟩
      · right
        intro r hRnan hRsign
        have hSign0 : f64Sign r = false := by simpa using hRsign
        exact f64PowRel_of_general hFinX hNzX hx1 hFinY hNzY
          (fun h => by rw [hxSign] at h; cases h) hRnan (by rw [hSign0, hxSign]; rfl)
    · exact pow_blk6_ok rfl rfl rfl rfl rfl hw11Trunc
  · exact pow_blk6_ok rfl rfl rfl rfl rfl hw11Trunc

/-! ## 5. Exported Code-Atom & Symbol Theorems -/

private theorem powCanonAtom_id : powCanonAtom.id = powAtomId := rfl
private theorem powLogDataCanonAtom_id : powLogDataCanonAtom.id = powLogDataCanonId := rfl
private theorem expDataCanonAtom_id : expDataCanonAtom.id = expDataCanonId := rfl

private theorem powRodata_idMap_pow (b : PowRodataBundle) (codeId scId : AtomId) :
    b.idMap codeId scId powAtomId = codeId := by
  unfold PowRodataBundle.idMap
  have h1 : (powAtomId == powAtomId) = true := by decide
  simp only [h1, ↓reduceIte]

private theorem powRodata_idMap_sc (b : PowRodataBundle) (codeId scId : AtomId) :
    b.idMap codeId scId specialcaseAtomId = scId := by
  unfold PowRodataBundle.idMap
  have h1 : (specialcaseAtomId == powAtomId) = false := by decide
  have h2 : (specialcaseAtomId == specialcaseAtomId) = true := by decide
  simp only [h1, h2, Bool.false_eq_true, ↓reduceIte]

private theorem powRodata_idMap_powLog (b : PowRodataBundle) (codeId scId : AtomId) :
    b.idMap codeId scId powLogDataCanonId = b.powLogData.id := by
  unfold PowRodataBundle.idMap
  have h1 : (powLogDataCanonId == powAtomId) = false := by decide
  have h2 : (powLogDataCanonId == specialcaseAtomId) = false := by decide
  have h3 : (powLogDataCanonId == powLogDataCanonId) = true := by decide
  simp only [h1, h2, h3, Bool.false_eq_true, ↓reduceIte]

private theorem powRodata_idMap_exp (b : PowRodataBundle) (codeId scId : AtomId) :
    b.idMap codeId scId expDataCanonId = b.expData.id := by
  unfold PowRodataBundle.idMap
  have h1 : (expDataCanonId == powAtomId) = false := by decide
  have h2 : (expDataCanonId == specialcaseAtomId) = false := by decide
  have h3 : (expDataCanonId == powLogDataCanonId) = false := by decide
  have h4 : (expDataCanonId == expDataCanonId) = true := by decide
  simp only [h1, h2, h3, h4, Bool.false_eq_true, ↓reduceIte]

private theorem pow_rodata_pts_of_loaded
    {pl : LinkPlacement} {ctx : SepProp} [SepPersistent ctx]
    {atom : CodeAtom} {specialcaseId : AtomId} {rodata : PowRodataBundle}
    (hrodata : ctx ⊢ rodata.loaded pl)
    (hsym_powLog : pl.symAddr "__pow_log_data" = pl.atomAddr rodata.powLogData.id)
    (hsym_exp : pl.symAddr "__exp_data" = pl.atomAddr rodata.expData.id)
    (hMatchLog : matchesRODataAtomTemplate (rodata.idMap atom.id specialcaseId) powLogDataCanonAtom rodata.powLogData = true)
    (hMatchExp : matchesRODataAtomTemplate (rodata.idMap atom.id specialcaseId) expDataCanonAtom rodata.expData = true) :
    ctx ⊢ powRodataPts (remapAtomPlacement (rodata.idMap atom.id specialcaseId) pl) := by
  let idMap := rodata.idMap atom.id specialcaseId
  let pl' := remapAtomPlacement idMap pl
  have hLogAddr : pl'.atomAddr powLogDataCanonAtom.id = pl'.symAddr "__pow_log_data" := by
    change pl.atomAddr (idMap powLogDataCanonAtom.id) = pl.symAddr "__pow_log_data"
    dsimp only [idMap]
    rw [powLogDataCanonAtom_id, powRodata_idMap_powLog, hsym_powLog]
  have hExpAddr : pl'.atomAddr expDataCanonAtom.id = pl'.symAddr "__exp_data" := by
    change pl.atomAddr (idMap expDataCanonAtom.id) = pl.symAddr "__exp_data"
    dsimp only [idMap]
    rw [expDataCanonAtom_id, powRodata_idMap_exp, hsym_exp]
  have hLogPts : RODataAtomLoaded rodata.powLogData pl ⊢
      ptsTo (pl'.symAddr "__pow_log_data") .discarded powLogDataCanonAtom.bytes := by
    refine Entails.trans (roDataAtomLoaded_of_matchesRODataAtomTemplate hMatchLog) ?_
    rw [← hLogAddr]
    exact roDataAtomLoaded_noRelocs rfl (by rw [powLogData_bytes_length]; decide)
  have hExpPts : RODataAtomLoaded rodata.expData pl ⊢
      ptsTo (pl'.symAddr "__exp_data") .discarded expDataCanonAtom.bytes := by
    refine Entails.trans (roDataAtomLoaded_of_matchesRODataAtomTemplate hMatchExp) ?_
    rw [← hExpAddr]
    exact roDataAtomLoaded_noRelocs rfl (by rw [expData_bytes_length]; decide)
  refine Entails.trans hrodata ?_
  unfold PowRodataBundle.loaded powRodataPts
  exact sepConj_mono hLogPts hExpPts

private theorem pow_hints_frameSize :
    VerifiedLibraries.Musl.Generated.MathPowV4.pow_hints.frameSize = 0 := rfl

/-- Functional correctness of Zig 0.17.1 musl `pow` (`powCanonAtom`) for any relocatable
    `CodeAtom` and `.rodata` bundle (`__pow_log_data`, `__exp_data`) matching the canonical
    templates, parameterized over caller-provided `AbiCallOk` contracts for `specialcase`,
    `__math_oflow`, `__math_uflow`, and `__math_invalid`. -/
public theorem pow_of_callees_codeAtom_ok
    {onExit : AsmCore.Process.ProcessOutcome → Prop}
    {pl : LinkPlacement} {ctx : SepProp} [SepPersistent ctx]
    (atom : CodeAtom) (specialcaseId : AtomId) (rodata : PowRodataBundle)
    (hcode : ctx ⊢ CodeAtomLoaded atom pl)
    (hrodata : ctx ⊢ rodata.loaded pl)
    (hven : ∀ off, pl.veneerAt atom.id off = none)
    (hsym_powLog : pl.symAddr "__pow_log_data" = pl.atomAddr rodata.powLogData.id)
    (hsym_exp : pl.symAddr "__exp_data" = pl.atomAddr rodata.expData.id)
    (scStack oflowStack uflowStack invalidStack : Nat)
    (hSc : AbiCallOk onExit (pl.atomAddr specialcaseId) ctx (powSpecialcaseCalleeSpec scStack) .sysv)
    (hOflow : AbiCallOk onExit (pl.symAddr "__math_oflow") ctx (powMathOflowCalleeSpec oflowStack) .sysv)
    (hUflow : AbiCallOk onExit (pl.symAddr "__math_uflow") ctx (powMathUflowCalleeSpec uflowStack) .sysv)
    (hInvalid : AbiCallOk onExit (pl.symAddr "__math_invalid") ctx (powMathInvalidCalleeSpec invalidStack) .sysv)
    (hMatch : rodata.matchesPow specialcaseId atom = true) :
    AbiCallOk onExit (pl.atomAddr atom.id) ctx
      (powSpec (powStackNeed scStack oflowStack uflowStack invalidStack)) .sysv := by
  unfold PowRodataBundle.matchesPow PowRodataBundle.matchesRodata at hMatch
  simp only [Bool.and_eq_true] at hMatch
  rcases hMatch with ⟨hMatchCode, hMatchLog, hMatchExp⟩
  let idMap := rodata.idMap atom.id specialcaseId
  let pl' := remapAtomPlacement idMap pl
  have hPowAddr : pl'.atomAddr powCanonAtom.id = pl.atomAddr atom.id := by
    change pl.atomAddr (idMap powCanonAtom.id) = pl.atomAddr atom.id
    dsimp only [idMap]
    rw [powCanonAtom_id, powRodata_idMap_pow]
  have hScAddr : pl'.atomAddr specialcaseAtomId = pl.atomAddr specialcaseId := by
    change pl.atomAddr (idMap specialcaseAtomId) = pl.atomAddr specialcaseId
    dsimp only [idMap]
    rw [powRodata_idMap_sc]
  have hCode' : ctx ⊢ CodeAtomLoaded powCanonAtom pl' :=
    Entails.trans hcode (codeAtomLoaded_of_matchesCodeAtomTemplate hMatchCode)
  have hVen' : ctx ⊢ AtomVeneersLoaded powCanonAtom pl' := by
    have hNoVen : ∀ off, pl'.veneerAt powCanonAtom.id off = none := by
      intro off
      change pl.veneerAt (idMap powCanonAtom.id) off = none
      dsimp only [idMap]
      rw [powCanonAtom_id, powRodata_idMap_pow]
      exact hven off
    refine Entails.trans ?_ (atomVeneersLoaded_of_noVeneers hNoVen)
    ipm enter; ipm frame!
  have hRodata' : ctx ⊢ powRodataPts pl' :=
    pow_rodata_pts_of_loaded hrodata hsym_powLog hsym_exp hMatchLog hMatchExp
  have hSc' : AbiCallOk onExit (pl'.atomAddr specialcaseAtomId) ctx (powSpecialcaseCalleeSpec scStack) .sysv := by
    rw [hScAddr]; exact hSc
  have hOflow' : AbiCallOk onExit (pl'.symAddr "__math_oflow") ctx (powMathOflowCalleeSpec oflowStack) .sysv := hOflow
  have hUflow' : AbiCallOk onExit (pl'.symAddr "__math_uflow") ctx (powMathUflowCalleeSpec uflowStack) .sysv := hUflow
  have hInvalid' : AbiCallOk onExit (pl'.symAddr "__math_invalid") ctx (powMathInvalidCalleeSpec invalidStack) .sysv := hInvalid
  let stackOf := powStackOf scStack oflowStack uflowStack invalidStack
  have hExt : Arm64ExtSound onExit ctx (powExt pl') stackOf .sysv :=
    powExtSound hSc' hOflow' hUflow' hInvalid'
  have hExtSym : (powExt pl').symAddr = powSymAddr pl' := rfl
  have hLinked : Arm64ProgLinked onExit ctx powProg (powExt pl') stackOf .sysv := by
    refine arm64ProgLinked_add (arm64ProgLinked_empty hExt) pow_ccTable_lookup_0 ?_
    intro envCtx hSymEq _ hCcEq hCallSound
    have hLower := VerifiedLibraries.Musl.Generated.MathPowV4.pow_lowerSoundWith
      onExit pl' ctx envCtx (powStackNeed scStack oflowStack uflowStack invalidStack)
      (fun d => stackOf d.sym) hCode' hVen'
      (by
        intro d hd
        simp only [VerifiedLibraries.Musl.Generated.MathPowV4.pow_hints, List.mem_cons, List.not_mem_nil, or_false] at hd
        rcases hd with rfl | rfl | rfl | rfl <;>
          simp only [stackOf, powStackOf, powStackNeed] <;> omega)
      (by
        intro desc calleeCc sig spec hMem hLookup hSig hCall
        simp only [VerifiedLibraries.Musl.Generated.MathPowV4.pow_hints, List.mem_cons, List.not_mem_nil, or_false] at hMem
        rcases hMem with rfl | rfl | rfl | rfl
        · refine ⟨rfl, ?_⟩
          have hFn := hCallSound 2 1 calleeCc sig spec hLookup hSig hCall
          simpa [LinkPlacement.resolveTarget, LinkPlacement.targetBase, hExtSym, powSymAddr] using hFn
        · refine ⟨rfl, ?_⟩
          have hFn := hCallSound 3 2 calleeCc sig spec hLookup hSig hCall
          simpa [LinkPlacement.resolveTarget, LinkPlacement.targetBase, hExtSym, powSymAddr] using hFn
        · refine ⟨rfl, ?_⟩
          have hFn := hCallSound 4 2 calleeCc sig spec hLookup hSig hCall
          simpa [LinkPlacement.resolveTarget, LinkPlacement.targetBase, hExtSym, powSymAddr] using hFn
        · refine ⟨rfl, ?_⟩
          have hFn := hCallSound 5 3 calleeCc sig spec hLookup hSig hCall
          simpa [LinkPlacement.resolveTarget, LinkPlacement.targetBase, hExtSym, powSymAddr] using hFn)
      (by
        intro sd hMem
        rw [hSymEq, hExtSym]
        simp only [VerifiedLibraries.Musl.Generated.MathPowV4.pow_hints, List.mem_cons, List.not_mem_nil, or_false] at hMem
        rcases hMem with rfl | rfl <;>
          simp [LinkPlacement.resolveTarget, powSymAddr])
    have hFrame : VerifiedLibraries.Musl.Generated.MathPowV4.pow_hints.frameSize +
        powStackNeed scStack oflowStack uflowStack invalidStack = stackOf powSelfSym := by
      rw [pow_hints_frameSize]; simp [stackOf, powStackOf, powSelfSym]
    have hEntryAddr : pl'.atomAddr powCanonAtom.id = (powExt pl').symAddr powSelfSym := rfl
    rw [hFrame, hEntryAddr] at hLower
    exact hLower
  have hSig0 : ∃ sig, callConvToCallSig? (aapcs64CallConv 0 0 2 1 false) (stackOf powSelfSym) .sysv = some sig :=
    ⟨_, rfl⟩
  rcases hSig0 with ⟨sig0, hSig0⟩
  have hAbiV4 : AbiCallOk onExit ((powExt pl').symAddr powSelfSym) ctx
      (V4CallSpec.toAbiSpec (aapcs64CallConv 0 0 2 1 false) (stackOf powSelfSym) powV4Spec) .sysv := by
    refine abiCallOk_of_wpProgCall_ctx (tp := 0#64) hLinked pow_ccTable_lookup_0 hSig0 ?_
    intro args
    rcases args with _ | ⟨a0, _ | ⟨a1, _ | _⟩⟩
    · change (ctx ∗ ⌜False⌝) ⊢ _; exact Entails.trans (sepConj_elim_right ctx _) (pure_elim False.elim)
    · cases a0 <;> (change (ctx ∗ ⌜False⌝) ⊢ _; exact Entails.trans (sepConj_elim_right ctx _) (pure_elim False.elim))
    · cases a0 with
      | v128 xv =>
        cases a1 with
        | v128 yv =>
          refine wpProgCall_enter (A := arm64V4Arch) (lm := .erased) (P := powProg) (sym := powSelfSym) (mf := powMidFn)
            (by simp [powProg, MidProg.add, powSelfSym]) rfl ?_
          intro ab _
          have hPre : (ctx ∗ powV4Spec.pre [.v128 xv, .v128 yv]) ∗
              midAllocaRes arm64V4Arch.logic powMidFn.fn.allocas ab ⊢ powRodataPts pl' := by
            change (ctx ∗ emp) ∗ emp ⊢ powRodataPts pl'
            rw [sepConj_emp, sepConj_emp]
            exact hRodata'
          have hPostEq : ∀ rets,
              powPost (xv.truncate 64) (yv.truncate 64) rets = powV4Spec.post [.v128 xv, .v128 yv] rets := by
            intro rets
            rcases rets with _ | ⟨r, _ | _⟩
            · rfl
            · cases r <;> rfl
            · cases r <;> rfl
          refine Entails.trans hPre ?_
          refine Entails.trans (pow_entry_wp (pl := pl') (onExit := onExit) (ab := ab) (xv := xv) (yv := yv)) ?_
          have hMono := wpFnTerm_mono
            (progArch arm64V4Arch .erased powProg (powExt pl') { tlsBase := 0#64 } (fun o _ => onExit o))
            .erased (powExt pl') { tlsBase := 0#64 } powMidFn.fn ab
            (post1 := fun rets => |==> (midAllocaRes arm64V4Arch.logic [] ab ∗ powPost (xv.truncate 64) (yv.truncate 64) rets))
            (post2 := fun rets => |==> (midAllocaRes arm64V4Arch.logic powMidFn.fn.allocas ab ∗ powV4Spec.post [.v128 xv, .v128 yv] rets))
            (tailPost1 := powPost (xv.truncate 64) (yv.truncate 64))
            (tailPost2 := fun rets => |==> (midAllocaRes arm64V4Arch.logic powMidFn.fn.allocas ab ∗ powV4Spec.post [.v128 xv, .v128 yv] rets))
            (onExit1 := fun o _ => onExit o) (onExit2 := fun o _ => onExit o)
            (fun rets => by rw [hPostEq rets]; exact Entails.refl _)
            (fun rets => by
              refine Entails.trans ?_ (bupd_intro _)
              rw [hPostEq rets]
              change powV4Spec.post [.v128 xv, .v128 yv] rets ⊢
                (emp ∗ powV4Spec.post [.v128 xv, .v128 yv] rets)
              rw [emp_sepConj]; exact Entails.refl _)
            (fun _ _ h => h) [.v128 xv, .v128 yv]
          exact hMono
        | int _ _ => change (ctx ∗ ⌜False⌝) ⊢ _; exact Entails.trans (sepConj_elim_right ctx _) (pure_elim False.elim)
        | bool _ => change (ctx ∗ ⌜False⌝) ⊢ _; exact Entails.trans (sepConj_elim_right ctx _) (pure_elim False.elim)
      | int _ _ => change (ctx ∗ ⌜False⌝) ⊢ _; exact Entails.trans (sepConj_elim_right ctx _) (pure_elim False.elim)
      | bool _ => change (ctx ∗ ⌜False⌝) ⊢ _; exact Entails.trans (sepConj_elim_right ctx _) (pure_elim False.elim)
    · cases a0 <;> cases a1 <;> (change (ctx ∗ ⌜False⌝) ⊢ _; exact Entails.trans (sepConj_elim_right ctx _) (pure_elim False.elim))
  have hAddrEq : (powExt pl').symAddr powSelfSym = pl.atomAddr atom.id := hPowAddr
  rw [hAddrEq] at hAbiV4
  refine AbiCallOk.conseq (Nat.le_refl _) (fun rb => ?_) (fun rb rb' => ?_) hAbiV4
  · exact Entails.refl _
  · exact Entails.refl _

/-- Symbol-addressed wrapper for `pow_of_callees_codeAtom_ok` at `pl.symAddr "pow"`. -/
public theorem pow_of_callees_sym_ok
    {onExit : AsmCore.Process.ProcessOutcome → Prop}
    {pl : LinkPlacement} {ctx : SepProp} [SepPersistent ctx]
    {atom : CodeAtom} (specialcaseId : AtomId) (rodata : PowRodataBundle)
    (hsym : pl.symAddr "pow" = pl.atomAddr atom.id)
    (hcode : ctx ⊢ CodeAtomLoaded atom pl)
    (hrodata : ctx ⊢ rodata.loaded pl)
    (hven : ∀ off, pl.veneerAt atom.id off = none)
    (hsym_powLog : pl.symAddr "__pow_log_data" = pl.atomAddr rodata.powLogData.id)
    (hsym_exp : pl.symAddr "__exp_data" = pl.atomAddr rodata.expData.id)
    (scStack oflowStack uflowStack invalidStack : Nat)
    (hSc : AbiCallOk onExit (pl.atomAddr specialcaseId) ctx (powSpecialcaseCalleeSpec scStack) .sysv)
    (hOflow : AbiCallOk onExit (pl.symAddr "__math_oflow") ctx (powMathOflowCalleeSpec oflowStack) .sysv)
    (hUflow : AbiCallOk onExit (pl.symAddr "__math_uflow") ctx (powMathUflowCalleeSpec uflowStack) .sysv)
    (hInvalid : AbiCallOk onExit (pl.symAddr "__math_invalid") ctx (powMathInvalidCalleeSpec invalidStack) .sysv)
    (hMatch : rodata.matchesPow specialcaseId atom = true) :
    AbiCallOk onExit (pl.symAddr "pow") ctx
      (powSpec (powStackNeed scStack oflowStack uflowStack invalidStack)) .sysv := by
  rw [hsym]
  exact pow_of_callees_codeAtom_ok atom specialcaseId rodata hcode hrodata hven
    hsym_powLog hsym_exp scStack oflowStack uflowStack invalidStack
    hSc hOflow hUflow hInvalid hMatch

end VerifiedLibraries.Musl.Math
