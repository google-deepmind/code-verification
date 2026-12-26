/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import ProofLib.Arm64
public import LibsignalBinary.Proofs.Crypto.Curve25519.Scalar52Base
public import LibsignalBinary.Proofs.Crypto.Curve25519.Scalar52MulBase -- proof-setup: allow-public-import

import ProofLib.Arm64.V5
import ProofLib.Arm64.Sep.Tactics
import GeneratedLean.VDec.C25519V5Scalar52MulDecomp
import GeneratedLean.VDec.C25519V5SubtleBlackBoxDecomp

/-!
# Curve25519 `Scalar52::mul` Atom Proof (`Scalar52Mul`)

ProofLib V5 Tier-1 (`Mem2Reg` + `arm64WpPromotedBlock`) verification of
`Scalar52::mul(out: *mut Scalar52, a: &Scalar52, b: &Scalar52)` against
`scalar52MulSpec`, promoting all 22 local `u64` stack-spill slots to pure registers.
-/

set_option autoImplicit false

public section

namespace LibsignalBinary.Proofs.Crypto.Curve25519.Scalar52Mul

open Arm64.Process (ProcessOutcome)
open AtomSep (
  AbiCallOk Dfrac Entails Reaches SepProp SepPersistent
  emp ptsTo ptsToU64 ptsToUninit sepExists sepConj_mono_right sepExists_mono
)
open AtomSep.ABI.V2 (AtomVeneersLoaded FnSpecAt atomVeneersLoaded_of_noRelocs atomVeneersLoaded_of_relocs)
open AtomSep.ObjLink (LinkPlacement CodeAtomLoaded)
open VerifiedLibraries.Common (edOrderL)
open LibsignalBinary.Proofs.Crypto.Curve25519.Field51Base (subtleBlackBoxU8Sym)
open LibsignalBinary.Proofs.Crypto.Curve25519.Scalar52Base (
  Scalar52 pow2_260 scalar52Val scalar52Bytes Scalar52Limbs52 Scalar52Canonical
  scalar52RR scalar52RR_canonical pow2_520_mod_L rInvModL rInvModL_spec
  mul_lt_pow2_260_edOrderL_of_canonical_right
  pair128 mask52_lt cios_montgomery_mod_spec condSubL_spec
)
open LibsignalBinary.Proofs.Crypto.Curve25519.Scalar52MulBase (
  scalar52MulSym scalar52MulAtom subtleBlackBoxAtom
  Scalar52MulPlacement Scalar52MulLoadedCtx scalar52MulSpec
)
open ProofLib.V4 (Val W V4CallSpec evalBinOp evalAdc evalOvfPred)
open ProofLib.Arm64.V4 (Arm64EnvCtx callConvToCallSig? readCallConvArgs)
open ProofLib.Core.V5 (Mem2RegPlan checkMem2Reg inferEntryAbs initRegs)
open ProofLib.Arm64.V5 (
  bufWitness_intro arm64WpPromotedBlock abiCallOk_of_funcIR_promoted_noKept_noTpidr
  fnSpecAt_of_funcIR_buf_noTpidr
)
open GeneratedLean.VDec.C25519V5Scalar52MulDecomp (
  c25519Scalar52Mul_cc c25519Scalar52Mul_ccTable c25519Scalar52Mul_hints c25519Scalar52Mul_l1
  c25519Scalar52Mul_l2 c25519Scalar52Mul_lowerSoundWith
)
open GeneratedLean.VDec.C25519V5SubtleBlackBoxDecomp (
  c25519SubtleBlackBox_cc c25519SubtleBlackBox_l2 c25519SubtleBlackBox_lowerSound
)

/-! ## 1. V5 `P128` Pure Helpers, Double-Round Cancellation, & Column Macros -/

private abbrev P128 (hi lo : BitVec 64) (A M : Nat) : Prop := pair128 hi lo = A ∧ A < M

private theorem v5_pair128_mul (x y : BitVec 64) :
    pair128 (evalBinOp .mulhU .w64 x y) (x * y) = x.toNat * y.toNat := by
  have hdiv : (x.toNat * y.toNat) / 2 ^ 64 < 2 ^ 64 := by
    have := Nat.mul_lt_mul'' x.isLt y.isLt; omega
  simp only [pair128, evalBinOp, W.bits, BitVec.toNat_ofNat, BitVec.toNat_mul, Nat.mod_eq_of_lt hdiv]
  have := Nat.div_add_mod (x.toNat * y.toNat) (2 ^ 64); omega

private theorem v5_mul_lt {x y : BitVec 64} (hx : x.toNat < 2 ^ 52) (hy : y.toNat < 2 ^ 52) :
    P128 (evalBinOp .mulhU .w64 x y) (x * y) (x.toNat * y.toNat) (2 ^ 104) :=
  ⟨v5_pair128_mul x y, by have := Nat.mul_lt_mul'' hx hy; omega⟩

private theorem v5_mulc_lt {x y : BitVec 64} (hx : x.toNat < 2 ^ 52) (hy : y.toNat < 2 ^ 52) :
    P128 (evalBinOp .mulhU .w64 y x) (y * x) (x.toNat * y.toNat) (2 ^ 104) := by
  rw [P128, v5_pair128_mul, Nat.mul_comm]
  exact ⟨rfl, by have := Nat.mul_lt_mul'' hx hy; omega⟩

private theorem v5_mul_L0 {x : BitVec 64} (hx : x.toNat < 2 ^ 52) :
    P128 (evalBinOp .mulhU .w64 x 0x2631a5cf5d3ed#64) (x * 0x2631a5cf5d3ed#64)
      (x.toNat * 0x2631a5cf5d3ed) (2 ^ 52 * 0x2631a5cf5d3ed) := by
  rw [P128, v5_pair128_mul]; exact ⟨rfl, Nat.mul_lt_mul_of_pos_right hx (by decide)⟩

private theorem v5_mul_L1 {x : BitVec 64} (hx : x.toNat < 2 ^ 52) :
    P128 (evalBinOp .mulhU .w64 x 0xdea2f79cd6581#64) (x * 0xdea2f79cd6581#64)
      (x.toNat * 0xdea2f79cd6581) (2 ^ 52 * 0xdea2f79cd6581) := by
  rw [P128, v5_pair128_mul]; exact ⟨rfl, Nat.mul_lt_mul_of_pos_right hx (by decide)⟩

private theorem v5_mul_L2 {x : BitVec 64} (hx : x.toNat < 2 ^ 52) :
    P128 (evalBinOp .mulhU .w64 x 0x0014def9#64) (x * 0x0014def9#64)
      (x.toNat * 0x0014def9) (2 ^ 52 * 0x0014def9) := by
  rw [P128, v5_pair128_mul]; exact ⟨rfl, Nat.mul_lt_mul_of_pos_right hx (by decide)⟩

private theorem v5_adc {hi1 lo1 hi2 lo2 hi lo : BitVec 64} {A B M1 M2 : Nat}
    (h1 : P128 hi1 lo1 A M1) (h2 : P128 hi2 lo2 B M2)
    (hlo : lo1 + lo2 = lo) (hhi : evalAdc .w64 hi1 hi2 (evalOvfPred .addU .w64 lo1 lo2) = hi)
    (hm : M1 + M2 ≤ 2 ^ 128 := by decide) :
    P128 hi lo (A + B) (M1 + M2) := by
  subst hlo; subst hhi
  have h1' : hi1.toNat * 2 ^ 64 + lo1.toNat = A := h1.1
  have h2' : hi2.toNat * 2 ^ 64 + lo2.toNat = B := h2.1
  have := h1.2; have := h2.2; have := lo1.isLt; have := lo2.isLt; have := hi1.isLt; have := hi2.isLt
  refine ⟨?_, by omega⟩
  dsimp only [pair128, evalAdc, evalOvfPred, W.bits]
  by_cases hc : 2 ^ 64 ≤ lo1.toNat + lo2.toNat
  · simp only [hc, decide_true, ↓reduceIte, BitVec.toNat_add, BitVec.toNat_ofNat]
    rw [Nat.mod_eq_of_lt (by decide : 1 < 2 ^ 64), Nat.mod_eq_of_lt (by omega),
      Nat.mod_eq_of_lt (by omega), Nat.mod_eq_sub_mod hc,
      Nat.mod_eq_of_lt (Nat.sub_lt_left_of_lt_add hc (by omega)),
      Nat.add_mul, Nat.add_mul, Nat.one_mul, Nat.add_assoc, Nat.add_sub_of_le hc, ← h1', ← h2']
    simp only [Nat.add_assoc, Nat.add_left_comm, Nat.add_comm]
  · simp only [hc, decide_false, Bool.false_eq_true, ↓reduceIte, BitVec.toNat_add, BitVec.toNat_ofNat]
    rw [Nat.mod_eq_of_lt (by decide : 0 < 2 ^ 64), Nat.add_zero,
      Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega),
      Nat.mod_eq_of_lt (Nat.lt_of_not_ge hc), Nat.add_mul, ← h1', ← h2']
    simp only [Nat.add_assoc, Nat.add_left_comm, Nat.add_comm]

private theorem v5_adc_cross {hi1 lo1 hi2 lo2 hi lo : BitVec 64} {A B M1 M2 : Nat}
    (h1 : P128 hi1 lo1 A M1) (h2 : P128 hi2 lo2 B M2)
    (hlo : lo1 + lo2 = lo) (hhi : evalAdc .w64 hi2 hi1 (evalOvfPred .addU .w64 lo1 lo2) = hi)
    (hm : M1 + M2 ≤ 2 ^ 128 := by decide) :
    P128 hi lo (A + B) (M1 + M2) := by
  have hlo' : lo2 + lo1 = lo := by rw [BitVec.add_comm]; exact hlo
  have hhi' : evalAdc .w64 hi2 hi1 (evalOvfPred .addU .w64 lo2 lo1) = hi := by
    simpa [evalOvfPred, Nat.add_comm lo2.toNat lo1.toNat] using hhi
  have h := v5_adc h2 h1 hlo' hhi' (by omega)
  exact ⟨by rw [h.1]; omega, by have := h.2; omega⟩

private theorem v5_cinc {hi1 lo1 c hi lo : BitVec 64} {A M1 M2 : Nat}
    (h1 : P128 hi1 lo1 A M1) (hb2 : c.toNat < M2)
    (hlo : lo1 + c = lo)
    (hhi : (if (!evalOvfPred .addU .w64 lo1 c) = true then hi1 else hi1 + 1#64) = hi)
    (hm : M1 + M2 ≤ 2 ^ 128 := by decide) :
    P128 hi lo (A + c.toNat) (M1 + M2) := by
  have h2 : P128 0#64 c c.toNat M2 := ⟨by simp [pair128], hb2⟩
  have hEq : evalAdc .w64 hi1 0#64 (evalOvfPred .addU .w64 lo1 c) = hi := by
    rw [← hhi]; cases evalOvfPred .addU .w64 lo1 c <;> simp [evalAdc]
  exact v5_adc h1 h2 hlo hEq hm

private theorem v5_extr52_eq (hi lo : BitVec 64) :
    (lo >>> 52) ||| (hi <<< 12) = ((hi ++ lo : BitVec 128) >>> 52).truncate 64 := by
  apply BitVec.eq_of_getLsbD_eq; intro i hi_lt
  simp only [BitVec.truncate_eq_setWidth, BitVec.getLsbD_or, BitVec.getLsbD_ushiftRight,
    BitVec.getLsbD_shiftLeft, BitVec.getLsbD_setWidth, BitVec.getLsbD_append, hi_lt, decide_true, Bool.true_and]
  by_cases h12 : i < 12
  · have h2 : 52 + i < 64 := by omega
    simp [h12, h2]
  · have h2 : ¬ 52 + i < 64 := by omega
    have h3 : 52 + i - 64 = i - 12 := by omega
    have h4 : lo.getLsbD (52 + i) = false := by
      simp only [BitVec.getLsbD, Nat.testBit, Nat.shiftRight_eq_div_pow]
      rw [Nat.div_eq_of_lt (Nat.lt_of_lt_of_le lo.isLt (Nat.pow_le_pow_right (by omega) (by omega)))]; rfl
    simp [h12, h2, h3, h4]

private theorem v5_mont_div52 {hi0 lo0 hiS loS w n qhi qlo : BitVec 64} {A M1 M2 : Nat}
    (hA : P128 hi0 lo0 A M1) (hw : lo0 * 0x51da312547e1b#64 = w) (hn : w &&& 0x000f_ffff_ffff_ffff#64 = n)
    (hqhi : hiS >>> 52 = qhi) (hqlo : (loS >>> 52) ||| (hiS <<< 12) = qlo)
    (hS : P128 hiS loS (n.toNat * 0x2631a5cf5d3ed + A) M2)
    (hm : M1 + (2 ^ 52 * 0x2631a5cf5d3ed) ≤ 2 ^ 108 := by decide) :
    let q := pair128 hiS loS / 2 ^ 52
    q * 2 ^ 52 = A + n.toNat * 0x2631a5cf5d3ed ∧ P128 qhi qlo q (2 ^ 56) := by
  have hn_lt : n.toNat < 2 ^ 52 := hn ▸ mask52_lt w
  have hb2 : n.toNat * 0x2631a5cf5d3ed < 2 ^ 52 * 0x2631a5cf5d3ed :=
    Nat.mul_lt_mul_of_pos_right hn_lt (by decide)
  have h1 := Scalar52Base.mont_div52_col hA.1 hn.symm hw.symm hqhi.symm
    (hqlo.symm.trans (v5_extr52_eq hiS loS)) hS.1 hA.2 hb2 hm
  have hq : pair128 qhi qlo = pair128 hiS loS / 2 ^ 52 := by
    rw [← hqhi, ← hqlo, v5_extr52_eq]; exact Scalar52Base.pair128_extr52_lsr52 hiS loS
  exact ⟨by rw [← hq]; exact h1.1, hq, by rw [← hq]; exact h1.2⟩

private theorem v5_split52 {hi lo u qhi qlo : BitVec 64} {A M : Nat}
    (hA : P128 hi lo A M) (hu : lo &&& 0x000f_ffff_ffff_ffff#64 = u)
    (hqhi : hi >>> 52 = qhi) (hqlo : (lo >>> 52) ||| (hi <<< 12) = qlo)
    (hm : M ≤ 2 ^ 108 := by decide) :
    let q := pair128 hi lo / 2 ^ 52
    u.toNat + q * 2 ^ 52 = A ∧ P128 qhi qlo q (2 ^ 56) := by
  subst hu; subst hqhi; subst hqlo
  have hq : pair128 (hi >>> 52) ((lo >>> 52) ||| (hi <<< 12)) = pair128 hi lo / 2 ^ 52 := by
    rw [v5_extr52_eq]; exact Scalar52Base.pair128_extr52_lsr52 hi lo
  refine ⟨?_, hq, Nat.div_lt_of_lt_mul (by have := hA.1; have := hA.2; omega)⟩
  have := Scalar52Base.pair128_eq_mod52_add_div52 hi lo; have := hA.1; omega

private theorem v5_split52_last {hi lo u3 u4 : BitVec 64} {A M : Nat}
    (hA : P128 hi lo A M) (hu3 : lo &&& 0x000f_ffff_ffff_ffff#64 = u3)
    (hu4 : (lo >>> 52) ||| (hi <<< 12) = u4) (hm : M ≤ 2 ^ 116 := by decide) :
    u3.toNat + u4.toNat * 2 ^ 52 = A := by
  subst hu3; subst hu4; rw [v5_extr52_eq, ← hA.1]
  exact Scalar52Base.pair128_split52_last rfl rfl (by rw [hA.1]; exact Nat.lt_of_lt_of_le hA.2 hm)

private theorem mul_RR_cancel_spec {a b m out : Scalar52}
    (hcan : Scalar52Canonical out)
    (hm_mod : (scalar52Val m * pow2_260) % edOrderL = (scalar52Val a * scalar52Val b) % edOrderL)
    (hmod2 : (scalar52Val out * pow2_260) % edOrderL =
      (scalar52Val m * scalar52Val scalar52RR) % edOrderL) :
    scalar52Val out = (scalar52Val a * scalar52Val b) % edOrderL := by
  have h1 : (scalar52Val out * pow2_260) % edOrderL =
      (scalar52Val a * scalar52Val b * pow2_260) % edOrderL := by
    rw [hmod2, ← pow2_520_mod_L, Nat.mul_mod_mod, ← Nat.mul_assoc,
      Nat.mul_mod (scalar52Val m * pow2_260), hm_mod, ← Nat.mul_mod]
  have h2 : (scalar52Val out * (pow2_260 * rInvModL)) % edOrderL =
      (scalar52Val a * scalar52Val b * (pow2_260 * rInvModL)) % edOrderL := by
    rw [← Nat.mul_assoc, ← Nat.mul_assoc, Nat.mul_mod, h1, ← Nat.mul_mod]
  rw [Nat.mul_mod, rInvModL_spec, Nat.mul_one, Nat.mod_mod] at h2
  rw [Nat.mul_mod (scalar52Val a * scalar52Val b), rInvModL_spec, Nat.mul_one, Nat.mod_mod] at h2
  rw [← Nat.mod_eq_of_lt hcan.2]; exact h2

local macro "adc_p" "(" hi1:term "," lo1:term "," h1:term ")" "(" hi2:term "," lo2:term "," h2:term ")" "=>" hi:ident lo:ident h:ident : tactic =>
  `(tactic| (
    generalize hlo_ : ($lo1 + $lo2 : BitVec 64) = $lo
    generalize hhi_ : (evalAdc .w64 $hi1 $hi2 (evalOvfPred .addU .w64 $lo1 $lo2) : BitVec 64) = $hi
    have $h := v5_adc $h1 $h2 hlo_ hhi_
    clear hlo_ hhi_))

local macro "adc_m" "(" hi1:term "," lo1:term "," h1:term ")" x:term "," y:term "," hx:ident "," hy:ident "=>" hi:ident lo:ident h:ident : tactic =>
  `(tactic| adc_p ($hi1, $lo1, $h1) (evalBinOp .mulhU .w64 $x $y, $x * $y, v5_mul_lt $hx $hy) => $hi $lo $h)

local macro "adc_mc" "(" hi1:term "," lo1:term "," h1:term ")" x:term "," y:term "," hx:ident "," hy:ident "=>" hi:ident lo:ident h:ident : tactic =>
  `(tactic| adc_p ($hi1, $lo1, $h1) (evalBinOp .mulhU .w64 $y $x, $y * $x, v5_mulc_lt $hx $hy) => $hi $lo $h)

local macro "adc_L1" "(" hi1:term "," lo1:term "," h1:term ")" n:term "," hn:ident "=>" hi:ident lo:ident h:ident : tactic =>
  `(tactic| adc_p ($hi1, $lo1, $h1) (evalBinOp .mulhU .w64 $n 0xdea2f79cd6581#64, $n * 0xdea2f79cd6581#64, v5_mul_L1 $hn) => $hi $lo $h)

local macro "adc_L2" "(" hi1:term "," lo1:term "," h1:term ")" n:term "," hn:ident "=>" hi:ident lo:ident h:ident : tactic =>
  `(tactic| adc_p ($hi1, $lo1, $h1) (evalBinOp .mulhU .w64 $n 0x0014def9#64, $n * 0x0014def9#64, v5_mul_L2 $hn) => $hi $lo $h)

local macro "adc_l4" "(" hi1:term "," lo1:term "," h1:term ")" w:term "," hn:ident "=>" hi:ident lo:ident h:ident : tactic =>
  `(tactic| adc_p ($hi1, $lo1, $h1) (($w >>> 20) &&& 0xffff_ffff#64, $w <<< 44, Scalar52Base.pair128_ubfx20_lsl44_lt ($hn).symm rfl rfl) => $hi $lo $h)

local macro "mont_col" "(" hi:term "," lo:term "," hc:term ")" "=>" w:ident n:ident hn:ident hlt:ident qhi:ident qlo:ident e:ident hq:ident : tactic =>
  `(tactic| (
    generalize hw_ : ($lo * 0x51da312547e1b#64 : BitVec 64) = $w
    generalize $hn : ($w &&& 0x000f_ffff_ffff_ffff#64 : BitVec 64) = $n
    have $hlt : ($n).toNat < 2 ^ 52 := $hn ▸ mask52_lt $w
    adc_p (evalBinOp .mulhU .w64 $n 0x2631a5cf5d3ed#64, $n * 0x2631a5cf5d3ed#64,
      v5_mul_L0 $hlt) ($hi, $lo, $hc) => cs_hi_ cs_lo_ hcs_
    generalize hqlo_ : ((cs_lo_ >>> 52) ||| (cs_hi_ <<< 12) : BitVec 64) = $qlo
    generalize hqhi_ : (cs_hi_ >>> 52 : BitVec 64) = $qhi
    have ⟨$e, $hq⟩ := v5_mont_div52 $hc hw_ $hn hqhi_ hqlo_ hcs_
    clear hw_ hcs_ hqlo_ hqhi_))

local macro "split_col" "(" hi:term "," lo:term "," hc:term ")" "=>" u:ident hlt:ident qhi:ident qlo:ident e:ident hq:ident : tactic =>
  `(tactic| (
    generalize hu_ : ($lo &&& 0x000f_ffff_ffff_ffff#64 : BitVec 64) = $u
    have $hlt : ($u).toNat < 2 ^ 52 := hu_ ▸ mask52_lt $lo
    generalize hqlo_ : (($lo >>> 52) ||| ($hi <<< 12) : BitVec 64) = $qlo
    generalize hqhi_ : ($hi >>> 52 : BitVec 64) = $qhi
    have ⟨$e, $hq⟩ := v5_split52 $hc hu_ hqhi_ hqlo_
    clear hu_ hqlo_ hqhi_))

private theorem v5_mont_div52_lo {hi0 lo0 hiS loS w n qlo : BitVec 64} {A M1 M2 : Nat}
    (hA : P128 hi0 lo0 A M1) (hw : lo0 * 0x51da312547e1b#64 = w) (hn : w &&& 0x000f_ffff_ffff_ffff#64 = n)
    (hqlo : (loS >>> 52) ||| (hiS <<< 12) = qlo)
    (hS : P128 hiS loS (n.toNat * 0x2631a5cf5d3ed + A) M2)
    (hm : M1 + (2 ^ 52 * 0x2631a5cf5d3ed) ≤ 2 ^ 108 := by decide) :
    qlo.toNat * 2 ^ 52 = A + n.toNat * 0x2631a5cf5d3ed ∧ qlo.toNat < 2 ^ 56 := by
  have ⟨e, hq⟩ := v5_mont_div52 hA hw hn rfl hqlo hS hm
  have hqEq : qlo.toNat = pair128 hiS loS / 2 ^ 52 := by
    rw [← hqlo, v5_extr52_eq]
    have hlt : pair128 hiS loS < 2 ^ 116 := by
      have hn_lt : n.toNat < 2 ^ 52 := hn ▸ mask52_lt w
      have hb2 : n.toNat * 0x2631a5cf5d3ed < 2 ^ 52 * 0x2631a5cf5d3ed :=
        Nat.mul_lt_mul_of_pos_right hn_lt (by decide)
      have := hS.1; have := hA.2; omega
    exact Scalar52Base.extr52_toNat_of_lt hiS loS hlt
  rw [hqEq]; exact ⟨e, hq.2⟩

private theorem v5_split52_lo {hi lo u qlo : BitVec 64} {A M : Nat}
    (hA : P128 hi lo A M) (hu : lo &&& 0x000f_ffff_ffff_ffff#64 = u)
    (hqlo : (lo >>> 52) ||| (hi <<< 12) = qlo) (hm : M ≤ 2 ^ 108 := by decide) :
    u.toNat + qlo.toNat * 2 ^ 52 = A ∧ qlo.toNat < 2 ^ 56 := by
  have ⟨e, hq⟩ := v5_split52 hA hu rfl hqlo hm
  have hqEq : qlo.toNat = pair128 hi lo / 2 ^ 52 := by
    rw [← hqlo, v5_extr52_eq]
    exact Scalar52Base.extr52_toNat_of_lt hi lo (by rw [hA.1]; have := hA.2; omega)
  rw [hqEq]; exact ⟨e, hq.2⟩

local macro "cinc_p" "(" hi1:term "," lo1:term "," h1:term ")" c:term "," hc:term "=>" hi:ident lo:ident h:ident : tactic =>
  `(tactic| (
    generalize hlo_ : ($lo1 + $c : BitVec 64) = $lo
    generalize hhi_ : (if (!evalOvfPred .addU .w64 $lo1 $c) = true then $hi1 else $hi1 + 1#64) = $hi
    have $h := v5_cinc $h1 $hc hlo_ hhi_
    clear hlo_ hhi_))

local macro "split_lo" "(" hi:term "," lo:term "," hc:term ")" "=>" u:ident hlt:ident qlo:ident e:ident hq:ident : tactic =>
  `(tactic| (
    generalize hu_ : ($lo &&& 0x000f_ffff_ffff_ffff#64 : BitVec 64) = $u
    have $hlt : ($u).toNat < 2 ^ 52 := hu_ ▸ mask52_lt $lo
    generalize hqlo_ : (($lo >>> 52) ||| ($hi <<< 12) : BitVec 64) = $qlo
    have ⟨$e, $hq⟩ := v5_split52_lo $hc hu_ hqlo_
    clear hu_ hqlo_))

local macro "fload" : tactic =>
  `(tactic| (try funcm_pure; funcm_load; simp only [ProofLib.V4.Tactics.val_decodeLE_w64]))

/-! ## 2. V5 Tier-1 `subtle::black_box::<u8>` Contract -/

private def bbPlan : Mem2RegPlan :=
  { fields := [⟨0, 12, .w8⟩], kept := [], retArities := [], entryAbs := inferEntryAbs c25519SubtleBlackBox_l2 [] }

private theorem bbPlan_ok : checkMem2Reg c25519SubtleBlackBox_l2 bbPlan = true := by decide

private def bbV4Spec : V4CallSpec SepProp where
  cc := 1
  pre := fun args => ⌜∃ x : BitVec 64, args = [.int .w64 x]⌝
  post := fun args rets =>
    ⌜∃ x : BitVec 64, args = [.int .w64 x] ∧ rets = [.int .w64 ((x.truncate 8).zeroExtend 64)]⌝

local macro "step_condsub_bb" u0:ident u1:ident u2:ident u3:ident u4:ident hBb:ident outPtr:ident F:ident "=>"
    d0:ident hd0:ident r0':ident hr0:ident d1:ident hd1:ident r1':ident hr1:ident
    d2:ident hd2:ident r2':ident hr2:ident d3:ident hd3:ident r3':ident hr3:ident
    d4:ident hd4:ident mask:ident hmask:ident s0:ident hs0:ident : tactic =>
  `(tactic| (
    generalize $hd0 : ($u0 + 0xfffd9ce5a30a2c13#64 : BitVec 64) = $d0
    generalize $hr0 : ($d0 &&& 0x000f_ffff_ffff_ffff#64 : BitVec 64) = $r0'
    generalize $hd1 : ($u1 + ($d0).sshiftRight 63 + 0xfff215d086329a7f#64 : BitVec 64) = $d1
    generalize $hr1 : ($d1 &&& 0x000f_ffff_ffff_ffff#64 : BitVec 64) = $r1'
    generalize $hd2 : ($u2 + ($d1).sshiftRight 63 + 0xffffffffffeb2107#64 : BitVec 64) = $d2
    generalize $hr2 : ($d2 &&& 0x000f_ffff_ffff_ffff#64 : BitVec 64) = $r2'
    generalize $hd3 : ($u3 + ($d2).sshiftRight 63 : BitVec 64) = $d3
    generalize $hr3 : ($d3 &&& 0x000f_ffff_ffff_ffff#64 : BitVec 64) = $r3'
    generalize $hd4 : ($u4 + ($d3).sshiftRight 63 + 0xfffff00000000000#64 : BitVec 64) = $d4
    refine ProofLib.Arm64.V5.arm64WpFuncM_call bbV4Spec $hBb (F := ptsToUninit $outPtr 40 ∗ $F)
      (Entails.trans (Entails.of_eq (AtomSep.emp_sepConj _).symm)
        (AtomSep.sepConj_mono_left _ (AtomSep.pure_intro ⟨$d4 >>> 63, rfl⟩)))
      (fun _ => ?_)
    refine Entails.trans (Entails.of_eq (AtomSep.sepConj_comm _ _)) (AtomSep.pure_sepConj_elim_left ?_)
    rintro ⟨_, hArg_, hRet_⟩; subst hRet_
    simp only [List.cons.injEq, Val.int.injEq, and_true] at hArg_; rcases hArg_ with ⟨_, hW_⟩; cases hW_
    simp only [List.length_cons, List.length_nil, beq_self_eq_true, ↓reduceIte,
      List.reverse_cons, List.reverse_nil, List.nil_append, List.cons_append]
    funcm_pure
    generalize $hmask : (0#64 - (($d4 >>> 63).truncate 8).zeroExtend 64 : BitVec 64) = $mask
    generalize $hs0 : ($r0' + ($mask &&& 0x2631a5cf5d3ed#64) : BitVec 64) = $s0))

private theorem bb_fnSpecAt {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx]
    (hCode : ctx ⊢ CodeAtomLoaded subtleBlackBoxAtom pl)
    {sig : AtomSep.ABI.V2.CallSig} (hSig : callConvToCallSig? c25519SubtleBlackBox_cc 16 .sysv = some sig) :
    ctx ⊢ FnSpecAt onExit (pl.atomAddr subtleBlackBoxAtom.id)
      (ProofLib.Arm64.V4.V4CallSpec.toCallSpec sig bbV4Spec) := by
  have hVen := Entails.trans (by sep_cancel : ctx ⊢ emp)
    (atomVeneersLoaded_of_noRelocs (pl := pl) (atom := subtleBlackBoxAtom) rfl)
  refine fnSpecAt_of_funcIR_buf_noTpidr bbPlan_ok rfl hSig
    (c25519SubtleBlackBox_lowerSound onExit pl ctx (Arm64EnvCtx.empty (fun _ => 0#64)) hCode hVen) bbV4Spec fun args ab => ?_
  dsimp only [bbV4Spec]; apply AtomSep.pure_elim; rintro ⟨x, rfl⟩
  refine bufWitness_intro (m₀ := []) (m₁ := []) (F := emp) (rets := [.int .w64 ((x.truncate 8).zeroExtend 64)])
    ?_ (Entails.of_eq (by change emp = emp ∗ emp; sep_perm))
    (Entails.trans (Entails.of_eq (by change emp ∗ emp = emp; sep_perm)) (AtomSep.pure_intro ⟨x, rfl, rfl⟩))
    (hLe := ProofLib.Core.V5.instBufRawLeEmpty _)
  buf_enter; buf_pure; exact ⟨⟨_, rfl⟩, rfl⟩

/-! ## 3. V5 Tier-1 `Mem2RegPlan` & Helpers for `Scalar52::mul` -/

private def entryAbsOne (n idx : Nat) (off : BitVec 64) : List ProofLib.Core.V5.AbsPtr :=
  (List.replicate n .unknown).set idx (.alloca 0 off)

private def mulPlan : Mem2RegPlan :=
  { fields := (List.range 22).map fun i => ⟨0, i * 8, .w64⟩, kept := [], retArities := [(1, 1)],
    entryAbs := [[], entryAbsOne 23 20 176#64, entryAbsOne 25 16 176#64, entryAbsOne 28 19 176#64,
                 entryAbsOne 15 12 176#64, entryAbsOne 16 12 176#64, entryAbsOne 24 14 176#64,
                 entryAbsOne 22 15 176#64, entryAbsOne 29 19 176#64, entryAbsOne 16 11 176#64, []] }

private def checkEntryAbsBlock (plan : Mem2RegPlan) (bid : Nat) (blk : ProofLib.V4.V4Block) : Bool :=
  match ProofLib.Core.V5.termEdges blk.term with
  | [] => true
  | _ =>
      let aenvEnd := ProofLib.Core.V5.runAbsOps plan.retArities
        (ProofLib.Core.V5.entryAbsAt plan bid).reverse blk.ops
      ProofLib.Core.V5.checkTermAbs plan aenvEnd blk.term

private theorem checkMem2Reg_of_raiseFn (fn1 : ProofLib.V4.V4Fn) (plan : Mem2RegPlan)
    (hValid : ProofLib.Core.V5.checkPlanValid fn1.allocas plan = true)
    (hEntry : (ProofLib.Core.V5.entryAbsAt plan fn1.entry).all (ProofLib.Core.V5.AbsPtr.beq · .unknown) = true)
    (hBlks : ∀ i (hi : i < fn1.blocks.length),
      checkEntryAbsBlock plan i
        (ProofLib.V4.L2.raiseBlock .erased ProofLib.V4.L2.L2Hints.default fn1.blocks[i]) = true) :
    checkMem2Reg (ProofLib.V4.L2.raiseFn .erased fn1 ProofLib.V4.L2.L2Hints.default) plan = true := by
  unfold checkMem2Reg ProofLib.Core.V5.checkEntryAbs
  have ⟨_, hEnt, hAll⟩ := ProofLib.V4.L2.raiseFn_meta .erased fn1 ProofLib.V4.L2.L2Hints.default
  have hBlkEq := ProofLib.V4.L2.raiseFn_blocks_eq_map .erased fn1 ProofLib.V4.L2.L2Hints.default (Or.inl rfl)
  rw [hAll, hEnt, hBlkEq, hValid, Bool.true_and]
  split
  · rfl
  · rw [hEntry, Bool.true_and, List.all_eq_true]
    intro p hp
    rw [List.mem_iff_getElem] at hp
    rcases hp with ⟨i, hi, rfl⟩
    have hlen : i < fn1.blocks.length := by simpa using hi
    have hzi : ((fn1.blocks.map (ProofLib.V4.L2.raiseBlock .erased ProofLib.V4.L2.L2Hints.default)).zipIdx)[i] =
        (ProofLib.V4.L2.raiseBlock .erased ProofLib.V4.L2.L2Hints.default fn1.blocks[i], i) := by
      rw [List.getElem_zipIdx, List.getElem_map]
      simp
    rw [hzi]
    have hBlk := hBlks i hlen
    revert hBlk
    generalize ProofLib.V4.L2.raiseBlock .erased ProofLib.V4.L2.L2Hints.default fn1.blocks[i] = blk
    intro hBlk
    exact hBlk

private theorem mulPlan_valid :
    ProofLib.Core.V5.checkPlanValid c25519Scalar52Mul_l1.allocas mulPlan = true := by decide +kernel
private theorem mulPlan_entry :
    (ProofLib.Core.V5.entryAbsAt mulPlan c25519Scalar52Mul_l1.entry).all
      (ProofLib.Core.V5.AbsPtr.beq · .unknown) = true := by decide +kernel
private theorem mulPlan_blk0 :
    checkEntryAbsBlock mulPlan 0 (ProofLib.V4.L2.raiseBlock .erased {} c25519Scalar52Mul_l1.blocks[0]) = true := by decide +kernel
private theorem mulPlan_blk1 :
    checkEntryAbsBlock mulPlan 1 (ProofLib.V4.L2.raiseBlock .erased {} c25519Scalar52Mul_l1.blocks[1]) = true := by decide +kernel
private theorem mulPlan_blk2 :
    checkEntryAbsBlock mulPlan 2 (ProofLib.V4.L2.raiseBlock .erased {} c25519Scalar52Mul_l1.blocks[2]) = true := by decide +kernel
private theorem mulPlan_blk3 :
    checkEntryAbsBlock mulPlan 3 (ProofLib.V4.L2.raiseBlock .erased {} c25519Scalar52Mul_l1.blocks[3]) = true := by decide +kernel
private theorem mulPlan_blk4 :
    checkEntryAbsBlock mulPlan 4 (ProofLib.V4.L2.raiseBlock .erased {} c25519Scalar52Mul_l1.blocks[4]) = true := by decide +kernel
private theorem mulPlan_blk5 :
    checkEntryAbsBlock mulPlan 5 (ProofLib.V4.L2.raiseBlock .erased {} c25519Scalar52Mul_l1.blocks[5]) = true := by decide +kernel
private theorem mulPlan_blk6 :
    checkEntryAbsBlock mulPlan 6 (ProofLib.V4.L2.raiseBlock .erased {} c25519Scalar52Mul_l1.blocks[6]) = true := by decide +kernel
private theorem mulPlan_blk7 :
    checkEntryAbsBlock mulPlan 7 (ProofLib.V4.L2.raiseBlock .erased {} c25519Scalar52Mul_l1.blocks[7]) = true := by decide +kernel
private theorem mulPlan_blk8 :
    checkEntryAbsBlock mulPlan 8 (ProofLib.V4.L2.raiseBlock .erased {} c25519Scalar52Mul_l1.blocks[8]) = true := by decide +kernel
private theorem mulPlan_blk9 :
    checkEntryAbsBlock mulPlan 9 (ProofLib.V4.L2.raiseBlock .erased {} c25519Scalar52Mul_l1.blocks[9]) = true := by decide +kernel
private theorem mulPlan_blk10 :
    checkEntryAbsBlock mulPlan 10 (ProofLib.V4.L2.raiseBlock .erased {} c25519Scalar52Mul_l1.blocks[10]) = true := by decide +kernel

private theorem mulPlan_ok : checkMem2Reg c25519Scalar52Mul_l2 mulPlan = true :=
  checkMem2Reg_of_raiseFn c25519Scalar52Mul_l1 mulPlan mulPlan_valid mulPlan_entry fun i hi => by
    have hlen : c25519Scalar52Mul_l1.blocks.length = 11 := rfl
    match i with
    | 0 => exact mulPlan_blk0
    | 1 => exact mulPlan_blk1
    | 2 => exact mulPlan_blk2
    | 3 => exact mulPlan_blk3
    | 4 => exact mulPlan_blk4
    | 5 => exact mulPlan_blk5
    | 6 => exact mulPlan_blk6
    | 7 => exact mulPlan_blk7
    | 8 => exact mulPlan_blk8
    | 9 => exact mulPlan_blk9
    | 10 => exact mulPlan_blk10
    | _ + 11 => omega

private theorem mul_ven_ok {pl : LinkPlacement} (hpl : Scalar52MulPlacement pl) :
    emp ⊢ AtomVeneersLoaded scalar52MulAtom pl :=
  atomVeneersLoaded_of_relocs fun r hr _ => by
    have : r.offset = 0x490 ∨ r.offset = 0x9dc := by revert r hr; decide
    rcases this with h | h <;> rw [h]
    · exact hpl.ven_mul_490
    · exact hpl.ven_mul_9dc

private theorem ptsToUninit_40_split (p : BitVec 64) :
    ptsToUninit p 40 ⊢
      (ptsToUninit p 8 ∗ ptsToUninit (p + 8#64) 8 ∗ ptsToUninit (p + 16#64) 8 ∗
       ptsToUninit (p + 24#64) 8 ∗ ptsToUninit (p + 32#64) 8) := by
  have s1 : ptsToUninit p 40 = ptsToUninit p 8 ∗ ptsToUninit (p + 8#64) 32 := by simpa using AtomSep.ptsToUninit_split p 8 32 (by omega)
  have s2 : ptsToUninit (p + 8#64) 32 = ptsToUninit (p + 8#64) 8 ∗ ptsToUninit (p + 16#64) 24 := by simpa [BitVec.add_assoc] using AtomSep.ptsToUninit_split (p + 8#64) 8 24 (by omega)
  have s3 : ptsToUninit (p + 16#64) 24 = ptsToUninit (p + 16#64) 8 ∗ ptsToUninit (p + 24#64) 16 := by simpa [BitVec.add_assoc] using AtomSep.ptsToUninit_split (p + 16#64) 8 16 (by omega)
  have s4 : ptsToUninit (p + 24#64) 16 = ptsToUninit (p + 24#64) 8 ∗ ptsToUninit (p + 32#64) 8 := by simpa [BitVec.add_assoc] using AtomSep.ptsToUninit_split (p + 24#64) 8 8 (by omega)
  rw [s1, s2, s3, s4]; sep_perm

private def mulV4Spec (outPtr aPtr bPtr : BitVec 64)
    (dqA dqB : Dfrac) (a b : Scalar52) : V4CallSpec SepProp where
  cc := 0
  pre := fun args =>
    ⌜args = [.int .w64 outPtr, .int .w64 aPtr, .int .w64 bPtr] ∧
      Scalar52Limbs52 a ∧ Scalar52Limbs52 b ∧
      scalar52Val a * scalar52Val b < pow2_260 * edOrderL⌝ ∗
    ptsToUninit outPtr 40 ∗
    ptsTo aPtr dqA (scalar52Bytes a) ∗
    ptsTo bPtr dqB (scalar52Bytes b)
  post := fun _ _ =>
    (sepExists fun out : Scalar52 =>
      ⌜Scalar52Canonical out ∧
        scalar52Val out = (scalar52Val a * scalar52Val b) % edOrderL⌝ ∗
      ptsTo outPtr .full (scalar52Bytes out)) ∗
    ptsTo aPtr dqA (scalar52Bytes a) ∗
    ptsTo bPtr dqB (scalar52Bytes b)

/-! ## 4. Atom Proof (`scalar52_mul_atom_ok`, `scalar52_mul_sym_ok`) -/

set_option maxHeartbeats 400000 in
set_option maxRecDepth 4096 in
private theorem mul_blk9_10_ok {onExit : ProcessOutcome → Prop}
    {outPtr c5_lo c5_hi p6_lo p6_hi p7_lo p7_hi w2 w3 w4 n2 n3 n4 : BitVec 64}
    {a b m : Scalar52} {n1N q4 : Nat} {F : SepProp} {post : List Val → SepProp}
    {r0 r1 r2 r3 r4 r5 r6 r7 r8 r9 r10 r11 r12 r13 r14 r15 r17 r18 r21 : Option Val}
    {envCtx : Arm64EnvCtx} {ab : ProofLib.V4.AllocaId → BitVec 64}
    (hBb : envCtx.calls 0 1 bbV4Spec)
    (hmCan : Scalar52Canonical m)
    (hmMod : (scalar52Val m * pow2_260) % edOrderL = (scalar52Val a * scalar52Val b) % edOrderL)
    (hn2 : w2 &&& 0x000f_ffff_ffff_ffff#64 = n2)
    (hn3 : w3 &&& 0x000f_ffff_ffff_ffff#64 = n3)
    (hn4 : w4 &&& 0x000f_ffff_ffff_ffff#64 = n4) (hn4_lt : n4.toNat < 2 ^ 52)
    (h_c5 : P128 c5_hi c5_lo
      (m.l2.toNat * scalar52RR.l3.toNat + m.l1.toNat * scalar52RR.l4.toNat +
        m.l3.toNat * scalar52RR.l2.toNat + m.l4.toNat * scalar52RR.l1.toNat +
        n1N * 0x100000000000 + n3.toNat * 0x0014def9 + n4.toNat * 0xdea2f79cd6581 + q4) (2 ^ 108))
    (h_p6 : P128 p6_hi p6_lo (m.l3.toNat * scalar52RR.l3.toNat + m.l2.toNat * scalar52RR.l4.toNat +
      m.l4.toNat * scalar52RR.l2.toNat) (2 ^ 104 + 2 ^ 104 + 2 ^ 104))
    (h_p7 : P128 p7_hi p7_lo (m.l4.toNat * scalar52RR.l3.toNat + m.l3.toNat * scalar52RR.l4.toNat) (2 ^ 104 + 2 ^ 104))
    (hCios : ∀ {u0 u1 u2 u3 u4 : BitVec 64} {q5 q6 q7 : Nat},
      u0.toNat + q5 * 2 ^ 52 =
        m.l2.toNat * scalar52RR.l3.toNat + m.l1.toNat * scalar52RR.l4.toNat +
          m.l3.toNat * scalar52RR.l2.toNat + m.l4.toNat * scalar52RR.l1.toNat +
          n1N * 0x100000000000 + n3.toNat * 0x0014def9 + n4.toNat * 0xdea2f79cd6581 + q4 →
      u1.toNat + q6 * 2 ^ 52 =
        m.l3.toNat * scalar52RR.l3.toNat + m.l2.toNat * scalar52RR.l4.toNat +
          m.l4.toNat * scalar52RR.l2.toNat + n2.toNat * 0x100000000000 + n4.toNat * 0x0014def9 + q5 →
      u2.toNat + q7 * 2 ^ 52 =
        m.l4.toNat * scalar52RR.l3.toNat + m.l3.toNat * scalar52RR.l4.toNat + n3.toNat * 0x100000000000 + q6 →
      u3.toNat + u4.toNat * 2 ^ 52 =
        m.l4.toNat * scalar52RR.l4.toNat + n4.toNat * 0x100000000000 + q7 →
      u4.toNat < 2 ^ 46 ∧ scalar52Val ⟨u0, u1, u2, u3, u4⟩ < 2 * edOrderL ∧
      (scalar52Val ⟨u0, u1, u2, u3, u4⟩ * pow2_260) % edOrderL =
        (scalar52Val m * scalar52Val scalar52RR) % edOrderL)
    (hPost : ∀ out : Scalar52, Scalar52Canonical out →
      scalar52Val out = (scalar52Val a * scalar52Val b) % edOrderL →
      (ptsTo outPtr .full (scalar52Bytes out) ∗ F) ⊢ post []) :
    (ptsToUninit outPtr 40 ∗ F) ⊢
      arm64WpPromotedBlock envCtx { tlsBase := 0#64 } ab onExit
        c25519Scalar52Mul_l2 mulPlan post post 9
        [Val.int .w64 p6_hi, Val.int .w64 p7_hi, Val.int .w64 (n4 * 0x0014def9#64), Val.int .w64 w4,
         Val.int .w64 c5_lo, Val.int .w64 w3, Val.int .w64 m.l4,
         Val.int .w64 (evalBinOp .mulhU .w64 n4 0x0014def9#64), Val.int .w64 c5_hi,
         Val.int .w64 (p6_lo + (w2 <<< 44)), Val.int .w64 0x2631a5cf5d3ed#64,
         Val.int .w64 (ab 0 + 176#64), Val.bool (evalOvfPred .addU .w64 p6_lo (w2 <<< 44)),
         Val.int .w64 ((w2 >>> 20) &&& 0xffff_ffff#64), Val.int .w64 0xdea2f79cd6581#64,
         Val.int .w64 0x0014def9#64]
        [r0, r1, r2, r3, r4, r5, r6, r7, r8, r9, r10, r11, r12, r13, r14, r15,
         some (.int .w64 p7_lo), r17, r18, some (.int .w64 0#64), some (.int .w64 outPtr), r21] := by
  have _ := mulPlan_ok
  have hm4 : m.l4.toNat < 2 ^ 52 := hmCan.1.toLimbs52.2.2.2.2
  have hR4 : scalar52RR.l4.toNat < 2 ^ 52 := scalar52RR_canonical.1.toLimbs52.2.2.2.2
  -- Block 9: cols 5 (split), 6, 7, 8 + condSubL + Call #2 `black_box`
  funcm_enter; funcm_pure 80
  split_col (c5_hi, c5_lo, h_c5) => u0 hu0_lt q5hi q5lo e5 h_q5
  adc_l4 (p6_hi, p6_lo, h_p6) w2, hn2 => c6a_hi c6a_lo h_c6a
  adc_L2 (c6a_hi, c6a_lo, h_c6a) n4, hn4_lt => c6b_hi c6b_lo h_c6b
  adc_p (c6b_hi, c6b_lo, h_c6b) (q5hi, q5lo, h_q5) => c6_hi c6_lo h_c6
  split_col (c6_hi, c6_lo, h_c6) => u1 hu1_lt q6hi q6lo e6 h_q6
  adc_l4 (p7_hi, p7_lo, h_p7) w3, hn3 => c7a_hi c7a_lo h_c7a
  adc_p (c7a_hi, c7a_lo, h_c7a) (q6hi, q6lo, h_q6) => c7_hi c7_lo h_c7
  clear h_c5 h_p6 h_c6a h_c6b h_c6 h_q5 h_p7 h_c7a h_q6
  funcm_pure
  have hR4eq : (0x009411b7c309a#64 : BitVec 64) = scalar52RR.l4 := rfl
  rw [hR4eq]
  split_lo (c7_hi, c7_lo, h_c7) => u2 hu2_lt q7lo e7 h_q7
  generalize hc8a_lo : (m.l4 * scalar52RR.l4 + (w4 <<< 44) : BitVec 64) = c8a_lo
  generalize hc8a_hi : (evalAdc .w64 ((w4 >>> 20) &&& 0xffff_ffff#64) (evalBinOp .mulhU .w64 m.l4 scalar52RR.l4)
    (evalOvfPred .addU .w64 (m.l4 * scalar52RR.l4) (w4 <<< 44)) : BitVec 64) = c8a_hi
  have h_c8a := v5_adc_cross (v5_mul_lt hm4 hR4) (Scalar52Base.pair128_ubfx20_lsl44_lt hn4.symm rfl rfl) hc8a_lo hc8a_hi
  clear hc8a_lo hc8a_hi
  cinc_p (c8a_hi, c8a_lo, h_c8a) q7lo, h_q7 => c8_hi c8_lo h_c8
  generalize hu3 : (c8_lo &&& 0x000f_ffff_ffff_ffff#64 : BitVec 64) = u3
  have hu3_lt : u3.toNat < 2 ^ 52 := hu3 ▸ mask52_lt c8_lo
  generalize hu4 : ((c8_lo >>> 52) ||| (c8_hi <<< 12) : BitVec 64) = u4
  have e8 := v5_split52_last h_c8 hu3 hu4
  have ⟨hu4_lt, hU_lt, hU_mod⟩ := hCios e5 e6 e7 e8
  clear hCios e5 e6 e7 e8 h_c7 h_q7 h_c8a h_c8 hu3 hu4 hn2 hn3 hn4 hn4_lt hm4 hR4 q4
  step_condsub_bb u0 u1 u2 u3 u4 hBb outPtr F =>
    d0 hd0 r0' hr0 d1 hd1 r1' hr1 d2 hd2 r2' hr2 d3 hd3 r3' hr3 d4 hd4 mask hmask s0 hs0
  -- Block 10: finish s1..s4, store all 5 limbs to `outPtr`, and return
  funcm_enter; funcm_pure
  generalize hs1 : ((mask &&& 0xdea2f79cd6581#64) + (s0 >>> 52) + r1' : BitVec 64) = s1
  generalize hs2 : (r2' + (mask &&& 0x0014def9#64) + (s1 >>> 52) : BitVec 64) = s2
  refine Entails.trans (AtomSep.sepConj_mono_left _ (ptsToUninit_40_split outPtr)) ?_
  funcm_store; funcm_pure; funcm_store; funcm_pure
  generalize hs3 : (r3' + (s2 >>> 52) : BitVec 64) = s3
  generalize hs4 : (d4 + (mask &&& 0x100000000000#64) + (s3 >>> 52) : BitVec 64) = s4
  funcm_store; funcm_pure; funcm_store; funcm_pure; funcm_store; funcm_pure
  let out : Scalar52 :=
    ⟨s0 &&& 0x000f_ffff_ffff_ffff#64, s1 &&& 0x000f_ffff_ffff_ffff#64, s2 &&& 0x000f_ffff_ffff_ffff#64,
     s3 &&& 0x000f_ffff_ffff_ffff#64, s4 &&& 0x000f_ffff_ffff_ffff#64⟩
  have ⟨hCan, hOutVal, _, _, _, _, _⟩ := Scalar52Base.condSubL_spec hu0_lt hu1_lt hu2_lt hu3_lt hu4_lt hU_lt
    hd0.symm hd1.symm hd2.symm hd3.symm hd4.symm hr0.symm hr1.symm hr2.symm hr3.symm
    hmask.symm hs0.symm hs1.symm hs2.symm hs3.symm hs4.symm (out := out) rfl
  have hMod2 : (scalar52Val out * pow2_260) % edOrderL = (scalar52Val m * scalar52Val scalar52RR) % edOrderL := by
    rw [hOutVal, Nat.mod_mul_mod]; exact hU_mod
  have hOutEq := mul_RR_cancel_spec hCan hmMod hMod2
  refine Entails.trans (Entails.of_eq ?_) (Entails.trans (hPost out hCan hOutEq) (AtomSep.bupd_intro _))
  rw [← Scalar52Base.scalar52_cells_eq outPtr .full out]
  change (((((F ∗ ptsToU64 outPtr .full out.l0) ∗ ptsToU64 (outPtr + 8#64) .full out.l1) ∗
    ptsToU64 (outPtr + 16#64) .full out.l2) ∗ ptsToU64 (outPtr + 24#64) .full out.l3) ∗
    ptsToU64 (outPtr + 32#64) .full out.l4) = _
  sep_perm

set_option maxHeartbeats 600000 in
set_option maxRecDepth 4096 in
private theorem mul_blk7_8_ok {onExit : ProcessOutcome → Prop}
    {outPtr c1a_lo c1a_hi p2a_lo p2a_hi p3_lo p3_hi p4a_lo p4a_hi p5_lo p5_hi p6_lo p6_hi p7_lo p7_hi w0 n0 : BitVec 64}
    {a b m : Scalar52} {F : SepProp} {post : List Val → SepProp}
    {r2 r3 r4 r5 r6 r7 r8 r9 r10 r11 r21 : Option Val}
    {envCtx : Arm64EnvCtx} {ab : ProofLib.V4.AllocaId → BitVec 64}
    (hBb : envCtx.calls 0 1 bbV4Spec)
    (hmCan : Scalar52Canonical m)
    (hmMod : (scalar52Val m * pow2_260) % edOrderL = (scalar52Val a * scalar52Val b) % edOrderL)
    (hw0 : m.l0 * scalar52RR.l0 * 0x51da312547e1b#64 = w0)
    (hn0 : w0 &&& 0x000f_ffff_ffff_ffff#64 = n0)
    (h_c1a : P128 c1a_hi c1a_lo (m.l1.toNat * scalar52RR.l0.toNat + m.l0.toNat * scalar52RR.l1.toNat) (2 ^ 104 + 2 ^ 104))
    (h_p2a : P128 p2a_hi p2a_lo (m.l1.toNat * scalar52RR.l1.toNat + m.l0.toNat * scalar52RR.l2.toNat) (2 ^ 104 + 2 ^ 104))
    (h_p3 : P128 p3_hi p3_lo (m.l1.toNat * scalar52RR.l2.toNat + m.l0.toNat * scalar52RR.l3.toNat +
      m.l2.toNat * scalar52RR.l1.toNat + m.l3.toNat * scalar52RR.l0.toNat) (2 ^ 104 + 2 ^ 104 + 2 ^ 104 + 2 ^ 104))
    (h_p4a : P128 p4a_hi p4a_lo (m.l1.toNat * scalar52RR.l3.toNat + m.l0.toNat * scalar52RR.l4.toNat) (2 ^ 104 + 2 ^ 104))
    (h_p5 : P128 p5_hi p5_lo (m.l2.toNat * scalar52RR.l3.toNat + m.l1.toNat * scalar52RR.l4.toNat +
      m.l3.toNat * scalar52RR.l2.toNat + m.l4.toNat * scalar52RR.l1.toNat) (2 ^ 104 + 2 ^ 104 + 2 ^ 104 + 2 ^ 104))
    (h_p6 : P128 p6_hi p6_lo (m.l3.toNat * scalar52RR.l3.toNat + m.l2.toNat * scalar52RR.l4.toNat +
      m.l4.toNat * scalar52RR.l2.toNat) (2 ^ 104 + 2 ^ 104 + 2 ^ 104))
    (h_p7 : P128 p7_hi p7_lo (m.l4.toNat * scalar52RR.l3.toNat + m.l3.toNat * scalar52RR.l4.toNat) (2 ^ 104 + 2 ^ 104))
    (hPost : ∀ out : Scalar52, Scalar52Canonical out →
      scalar52Val out = (scalar52Val a * scalar52Val b) % edOrderL →
      (ptsTo outPtr .full (scalar52Bytes out) ∗ F) ⊢ post []) :
    (ptsToUninit outPtr 40 ∗ F) ⊢
      arm64WpPromotedBlock envCtx { tlsBase := 0#64 } ab onExit
        c25519Scalar52Mul_l2 mulPlan post post 7
        [Val.int .w64 p6_hi, Val.int .w64 p7_hi, Val.int .w64 p5_hi, Val.int .w64 c1a_lo,
         Val.int .w64 (n0 * 0x2631a5cf5d3ed#64), Val.int .w64 m.l4, Val.int .w64 n0,
         Val.int .w64 0xdea2f79cd6581#64, Val.int .w64 (evalBinOp .mulhU .w64 n0 0x2631a5cf5d3ed#64),
         Val.int .w64 (m.l0 * scalar52RR.l0), Val.int .w64 m.l3, Val.int .w64 scalar52RR.l2,
         Val.int .w64 0xdea2f79cd6581#64, Val.int .w64 w0, Val.int .w64 scalar52RR.l1,
         Val.int .w64 (ab 0 + 176#64), Val.int .w64 0x2631a5cf5d3ed#64, Val.int .w64 57081#64,
         Val.int .w64 m.l2, Val.int .w64 (n0 * 0xdea2f79cd6581#64), Val.int .w64 p5_lo,
         Val.int .w64 c1a_hi]
        [some (.int .w64 p2a_hi), some (.int .w64 p2a_lo),
         r2, r3, r4, r5, r6, r7, r8, r9, r10, r11,
         some (.int .w64 p3_lo), some (.int .w64 p3_hi),
         some (.int .w64 p4a_hi), some (.int .w64 p4a_lo),
         some (.int .w64 p7_lo), some (.int .w64 (evalBinOp .mulhU .w64 m.l0 scalar52RR.l0)),
         some (.int .w64 p6_lo), some (.int .w64 0#64), some (.int .w64 outPtr), r21] := by
  have _ := mulPlan_ok
  have hm52 : Scalar52Limbs52 m := hmCan.1.toLimbs52
  have hRR52 : Scalar52Limbs52 scalar52RR := scalar52RR_canonical.1.toLimbs52
  have hmRR : scalar52Val m * scalar52Val scalar52RR < pow2_260 * edOrderL :=
    mul_lt_pow2_260_edOrderL_of_canonical_right hm52 scalar52RR_canonical
  have ⟨hm0, hm1, hm2, hm3, hm4⟩ := hm52
  have ⟨hR0, hR1, hR2, hR3, hR4⟩ := hRR52
  have hn0_lt : n0.toNat < 2 ^ 52 := hn0 ▸ mask52_lt w0
  -- Block 7: cols 0, 1, 2
  funcm_enter; funcm_pure
  have hR0eq : (0x9d265e952d13b#64 : BitVec 64) = scalar52RR.l0 := rfl
  rw [hR0eq]
  adc_p (evalBinOp .mulhU .w64 n0 0x2631a5cf5d3ed#64, n0 * 0x2631a5cf5d3ed#64,
    v5_mul_L0 hn0_lt)
    (evalBinOp .mulhU .w64 m.l0 scalar52RR.l0, m.l0 * scalar52RR.l0, v5_mul_lt hm0 hR0) => c0s_hi c0s_lo h_c0s
  generalize hq0lo : ((c0s_lo >>> 52) ||| (c0s_hi <<< 12) : BitVec 64) = q0lo
  have ⟨e0, h_q0⟩ := v5_mont_div52_lo (v5_mul_lt hm0 hR0) hw0 hn0 hq0lo h_c0s
  adc_L1 (c1a_hi, c1a_lo, h_c1a) n0, hn0_lt => c1b_hi c1b_lo h_c1b
  cinc_p (c1b_hi, c1b_lo, h_c1b) q0lo, h_q0 => c1_hi c1_lo h_c1
  mont_col (c1_hi, c1_lo, h_c1) => w1 n1 hn1 hn1_lt q1hi q1lo e1 h_q1
  adc_L2 (p2a_hi, p2a_lo, h_p2a) n0, hn0_lt => c2a_hi c2a_lo h_c2a
  adc_m (c2a_hi, c2a_lo, h_c2a) m.l2, scalar52RR.l0, hm2, hR0 => c2b_hi c2b_lo h_c2b
  adc_L1 (c2b_hi, c2b_lo, h_c2b) n1, hn1_lt => c2c_hi c2c_lo h_c2c
  adc_p (c2c_hi, c2c_lo, h_c2c) (q1hi, q1lo, h_q1) => c2_hi c2_lo h_c2
  generalize hw2 : (c2_lo * 0x51da312547e1b#64 : BitVec 64) = w2
  generalize hn2 : (w2 &&& 0x000f_ffff_ffff_ffff#64 : BitVec 64) = n2
  have hn2_lt : n2.toNat < 2 ^ 52 := hn2 ▸ mask52_lt w2
  adc_p (evalBinOp .mulhU .w64 n2 0x2631a5cf5d3ed#64, n2 * 0x2631a5cf5d3ed#64,
    v5_mul_L0 hn2_lt) (c2_hi, c2_lo, h_c2) => c2s_hi c2s_lo h_c2s
  clear h_c0s hq0lo h_q0 h_c1a h_c1b h_c1 h_q1 h_p2a h_c2a h_c2b h_c2c
  -- Block 8: finish col 2, cols 3, 4, 5
  funcm_enter; funcm_pure 75
  generalize hq2lo : ((c2s_lo >>> 52) ||| (c2s_hi <<< 12) : BitVec 64) = q2lo
  generalize hq2hi : (c2s_hi >>> 52 : BitVec 64) = q2hi
  have ⟨e2, h_q2⟩ := v5_mont_div52 h_c2 hw2 hn2 hq2hi hq2lo h_c2s
  adc_L2 (p3_hi, p3_lo, h_p3) n1, hn1_lt => c3a_hi c3a_lo h_c3a
  adc_L1 (c3a_hi, c3a_lo, h_c3a) n2, hn2_lt => c3b_hi c3b_lo h_c3b
  adc_p (c3b_hi, c3b_lo, h_c3b) (q2hi, q2lo, h_q2) => c3_hi c3_lo h_c3
  mont_col (c3_hi, c3_lo, h_c3) => w3 n3 hn3 hn3_lt q3hi q3lo e3 h_q3
  clear hw2 h_c2 h_c2s hq2lo hq2hi h_q2 h_p3 h_c3a h_c3b h_c3
  funcm_pure 65
  adc_l4 (p4a_hi, p4a_lo, h_p4a) w0, hn0 => c4a_hi c4a_lo h_c4a
  adc_m (c4a_hi, c4a_lo, h_c4a) m.l2, scalar52RR.l2, hm2, hR2 => c4b_hi c4b_lo h_c4b
  adc_m (c4b_hi, c4b_lo, h_c4b) m.l3, scalar52RR.l1, hm3, hR1 => c4c_hi c4c_lo h_c4c
  adc_m (c4c_hi, c4c_lo, h_c4c) m.l4, scalar52RR.l0, hm4, hR0 => c4d_hi c4d_lo h_c4d
  adc_L2 (c4d_hi, c4d_lo, h_c4d) n2, hn2_lt => c4e_hi c4e_lo h_c4e
  adc_L1 (c4e_hi, c4e_lo, h_c4e) n3, hn3_lt => c4f_hi c4f_lo h_c4f
  adc_p (c4f_hi, c4f_lo, h_c4f) (q3hi, q3lo, h_q3) => c4_hi c4_lo h_c4
  mont_col (c4_hi, c4_lo, h_c4) => w4 n4 hn4 hn4_lt q4hi q4lo e4 h_q4
  clear h_p4a h_c4a h_c4b h_c4c h_c4d h_c4e h_c4f h_c4 h_q3
  funcm_pure
  adc_l4 (p5_hi, p5_lo, h_p5) w1, hn1 => c5a_hi c5a_lo h_c5a
  adc_L2 (c5a_hi, c5a_lo, h_c5a) n3, hn3_lt => c5b_hi c5b_lo h_c5b
  adc_L1 (c5b_hi, c5b_lo, h_c5b) n4, hn4_lt => c5c_hi c5c_lo h_c5c
  adc_p (c5c_hi, c5c_lo, h_c5c) (q4hi, q4lo, h_q4) => c5_hi c5_lo h_c5
  exact mul_blk9_10_ok (n1N := n1.toNat) hBb hmCan hmMod hn2 hn3 hn4 hn4_lt
    ⟨h_c5.1, Nat.lt_of_lt_of_le h_c5.2 (by decide)⟩
    h_p6 h_p7 (fun e5 e6 e7 e8 =>
      cios_montgomery_mod_spec hn0_lt hn1_lt hn2_lt hn3_lt hn4_lt hmRR e0 e1
        (by rw [e2]; simp only [Nat.add_assoc, Nat.add_left_comm, Nat.add_comm])
        (by rw [e3]; simp only [Nat.add_assoc, Nat.add_left_comm, Nat.add_comm])
        (by rw [e4]; simp only [Nat.add_assoc, Nat.add_left_comm, Nat.add_comm])
        (by rw [e5]; simp only [Nat.add_assoc, Nat.add_left_comm, Nat.add_comm])
        (by rw [e6]; simp only [Nat.add_assoc, Nat.add_left_comm, Nat.add_comm])
        e7 e8) hPost

set_option maxHeartbeats 400000 in
set_option maxRecDepth 4096 in
private theorem mul_blk5_6_ok {onExit : ProcessOutcome → Prop}
    {outPtr s1 mask r2' r3' d4 : BitVec 64}
    {a b m : Scalar52} {F : SepProp} {post : List Val → SepProp}
    {r0 r1 r2 r3 r4 r5 r6 r7 r8 r9 r10 r11 r12 r13 r14 r15 r16 r17 r18 r19 r21 : Option Val}
    {envCtx : Arm64EnvCtx} {ab : ProofLib.V4.AllocaId → BitVec 64}
    (hBb : envCtx.calls 0 1 bbV4Spec)
    (hmCan : Scalar52Canonical m)
    (hmMod : (scalar52Val m * pow2_260) % edOrderL = (scalar52Val a * scalar52Val b) % edOrderL)
    (hs2_def : (r2' + (mask &&& 0x0014def9#64) + (s1 >>> 52)) &&& 0x000f_ffff_ffff_ffff#64 = m.l2)
    (hs3_def : (r3' + ((r2' + (mask &&& 0x0014def9#64) + (s1 >>> 52)) >>> 52)) &&& 0x000f_ffff_ffff_ffff#64 = m.l3)
    (hs4_def : (d4 + (mask &&& 0x100000000000#64) +
      ((r3' + ((r2' + (mask &&& 0x0014def9#64) + (s1 >>> 52)) >>> 52)) >>> 52)) &&& 0x000f_ffff_ffff_ffff#64 = m.l4)
    (hPost : ∀ out : Scalar52, Scalar52Canonical out →
      scalar52Val out = (scalar52Val a * scalar52Val b) % edOrderL →
      (ptsTo outPtr .full (scalar52Bytes out) ∗ F) ⊢ post []) :
    (ptsToUninit outPtr 40 ∗ F) ⊢
      arm64WpPromotedBlock envCtx { tlsBase := 0#64 } ab onExit
        c25519Scalar52Mul_l2 mulPlan post post 5
        [Val.int .w64 s1, Val.int .w64 mask, Val.int .w64 scalar52RR.l0,
         Val.int .w64 (evalBinOp .mulhU .w64 m.l0 scalar52RR.l0), Val.int .w64 scalar52RR.l0,
         Val.int .w64 (m.l0 * scalar52RR.l0), Val.int .w64 m.l0, Val.int .w64 r2',
         Val.int .w64 scalar52RR.l2, Val.int .w64 r3', Val.int .w64 d4,
         Val.int .w64 scalar52RR.l1, Val.int .w64 (ab 0 + 176#64),
         Val.int .w64 0x0000dceec73d217f#64, Val.int .w64 m.l1, Val.int .w64 0x0014def9#64]
        [r0, r1, r2, r3, r4, r5, r6, r7, r8, r9, r10, r11, r12, r13, r14, r15, r16, r17, r18, r19,
         some (.int .w64 outPtr), r21] := by
  have _ := mulPlan_ok
  have hm52 : Scalar52Limbs52 m := hmCan.1.toLimbs52
  have hRR52 : Scalar52Limbs52 scalar52RR := scalar52RR_canonical.1.toLimbs52
  have hmRR : scalar52Val m * scalar52Val scalar52RR < pow2_260 * edOrderL :=
    mul_lt_pow2_260_edOrderL_of_canonical_right hm52 scalar52RR_canonical
  have ⟨hm0, hm1, hm2, hm3, hm4⟩ := hm52
  have ⟨hR0, hR1, hR2, hR3, hR4⟩ := hRR52
  -- Block 5
  funcm_enter; funcm_pure
  rw [hs4_def, hs3_def, hs2_def]
  have hR4eq : (0x009411b7c309a#64 : BitVec 64) = scalar52RR.l4 := rfl
  have hR3eq : (0x3dceec73d217f#64 : BitVec 64) = scalar52RR.l3 := rfl
  rw [hR4eq, hR3eq]
  adc_m (evalBinOp .mulhU .w64 m.l1 scalar52RR.l0, m.l1 * scalar52RR.l0, v5_mul_lt hm1 hR0) m.l0, scalar52RR.l1, hm0, hR1 => c1a_hi c1a_lo h_c1a
  -- Block 6: compute partial products p2a, p3, p4a, p5, p6, p7 and w0, n0
  funcm_enter; funcm_pure
  adc_m (evalBinOp .mulhU .w64 m.l1 scalar52RR.l1, m.l1 * scalar52RR.l1, v5_mul_lt hm1 hR1) m.l0, scalar52RR.l2, hm0, hR2 => p2a_hi p2a_lo h_p2a
  adc_m (evalBinOp .mulhU .w64 m.l1 scalar52RR.l2, m.l1 * scalar52RR.l2, v5_mul_lt hm1 hR2) m.l0, scalar52RR.l3, hm0, hR3 => p3a_hi p3a_lo h_p3a
  adc_m (p3a_hi, p3a_lo, h_p3a) m.l2, scalar52RR.l1, hm2, hR1 => p3b_hi p3b_lo h_p3b
  adc_m (p3b_hi, p3b_lo, h_p3b) m.l3, scalar52RR.l0, hm3, hR0 => p3_hi p3_lo h_p3
  adc_m (evalBinOp .mulhU .w64 m.l1 scalar52RR.l3, m.l1 * scalar52RR.l3, v5_mul_lt hm1 hR3) m.l0, scalar52RR.l4, hm0, hR4 => p4a_hi p4a_lo h_p4a
  adc_m (evalBinOp .mulhU .w64 m.l2 scalar52RR.l3, m.l2 * scalar52RR.l3, v5_mul_lt hm2 hR3) m.l1, scalar52RR.l4, hm1, hR4 => p5a_hi p5a_lo h_p5a
  adc_m (p5a_hi, p5a_lo, h_p5a) m.l3, scalar52RR.l2, hm3, hR2 => p5b_hi p5b_lo h_p5b
  adc_m (p5b_hi, p5b_lo, h_p5b) m.l4, scalar52RR.l1, hm4, hR1 => p5_hi p5_lo h_p5
  adc_m (evalBinOp .mulhU .w64 m.l3 scalar52RR.l3, m.l3 * scalar52RR.l3, v5_mul_lt hm3 hR3) m.l2, scalar52RR.l4, hm2, hR4 => p6a_hi p6a_lo h_p6a
  adc_m (p6a_hi, p6a_lo, h_p6a) m.l4, scalar52RR.l2, hm4, hR2 => p6_hi p6_lo h_p6
  adc_m (evalBinOp .mulhU .w64 m.l4 scalar52RR.l3, m.l4 * scalar52RR.l3, v5_mul_lt hm4 hR3) m.l3, scalar52RR.l4, hm3, hR4 => p7_hi p7_lo h_p7
  generalize hw0 : (m.l0 * scalar52RR.l0 * 0x51da312547e1b#64 : BitVec 64) = w0
  generalize hn0 : (w0 &&& 0x000f_ffff_ffff_ffff#64 : BitVec 64) = n0
  exact mul_blk7_8_ok hBb hmCan hmMod hw0 hn0 h_c1a h_p2a h_p3 h_p4a h_p5 h_p6 h_p7 hPost

set_option maxHeartbeats 400000 in
set_option maxRecDepth 4096 in
private theorem mul_blk4_ok {onExit : ProcessOutcome → Prop}
    {outPtr u0 u1 c7a_lo c7a_hi q6lo q6hi w4 n4 : BitVec 64}
    {a b : Scalar52} {q6 n3N : Nat} {F : SepProp} {post : List Val → SepProp}
    {r0 r1 r2 r3 r4 r5 r6 r7 r8 r9 r10 r11 r12 r13 r14 r15 r16 r17 r18 r19 r21 : Option Val}
    {envCtx : Arm64EnvCtx} {ab : ProofLib.V4.AllocaId → BitVec 64}
    (ha4 : a.l4.toNat < 2 ^ 52) (hb4 : b.l4.toNat < 2 ^ 52)
    (hBb : envCtx.calls 0 1 bbV4Spec)
    (hu0_lt : u0.toNat < 2 ^ 52) (hu1_lt : u1.toNat < 2 ^ 52)
    (hn4 : w4 &&& 0x000f_ffff_ffff_ffff#64 = n4)
    (h_q6 : P128 q6hi q6lo q6 (2 ^ 56))
    (h_c7a : P128 c7a_hi c7a_lo (a.l4.toNat * b.l3.toNat + a.l3.toNat * b.l4.toNat + n3N * 0x100000000000) (2 ^ 104 + 2 ^ 104 + 2 ^ 104))
    (hCios : ∀ {u2 u3 u4 : BitVec 64} {q7 : Nat},
      u2.toNat + q7 * 2 ^ 52 =
        a.l4.toNat * b.l3.toNat + a.l3.toNat * b.l4.toNat + n3N * 0x100000000000 + q6 →
      u3.toNat + u4.toNat * 2 ^ 52 =
        a.l4.toNat * b.l4.toNat + n4.toNat * 0x100000000000 + q7 →
      u4.toNat < 2 ^ 46 ∧ scalar52Val ⟨u0, u1, u2, u3, u4⟩ < 2 * edOrderL ∧
      (scalar52Val ⟨u0, u1, u2, u3, u4⟩ * pow2_260) % edOrderL =
        (scalar52Val a * scalar52Val b) % edOrderL)
    (hPost : ∀ out : Scalar52, Scalar52Canonical out →
      scalar52Val out = (scalar52Val a * scalar52Val b) % edOrderL →
      (ptsTo outPtr .full (scalar52Bytes out) ∗ F) ⊢ post []) :
    (ptsToUninit outPtr 40 ∗ F) ⊢
      arm64WpPromotedBlock envCtx { tlsBase := 0#64 } ab onExit
        c25519Scalar52Mul_l2 mulPlan post post 4
        [Val.int .w64 a.l4, Val.int .w64 b.l4, Val.int .w64 u0, Val.int .w64 q6hi,
         Val.int .w64 u1, Val.int .w64 c7a_hi, Val.int .w64 w4, Val.int .w64 c7a_lo,
         Val.int .w64 q6lo, Val.int .w64 39551#64, Val.int .w64 0x2631a5cf5d3ed#64,
         Val.int .w64 0xdea2f79cd6581#64, Val.int .w64 (ab 0 + 176#64),
         Val.int .w64 (a.l4 * b.l4), Val.int .w64 0x0014def9#64]
        [r0, r1, r2, r3, r4, r5, r6, r7, r8, r9, r10, r11, r12, r13, r14, r15, r16, r17, r18, r19,
         some (.int .w64 outPtr), r21] := by
  have _ := mulPlan_ok
  funcm_enter; funcm_pure
  adc_p (c7a_hi, c7a_lo, h_c7a) (q6hi, q6lo, h_q6) => c7_hi c7_lo h_c7
  split_col (c7_hi, c7_lo, h_c7) => u2 hu2_lt q7hi q7lo e7 h_q7
  generalize hc8a_lo : (a.l4 * b.l4 + (w4 <<< 44) : BitVec 64) = c8a_lo
  generalize hc8a_hi : (evalAdc .w64 ((w4 >>> 20) &&& 0xffff_ffff#64) (evalBinOp .mulhU .w64 a.l4 b.l4)
    (evalOvfPred .addU .w64 (a.l4 * b.l4) (w4 <<< 44)) : BitVec 64) = c8a_hi
  have h_c8a := v5_adc_cross (v5_mul_lt ha4 hb4) (Scalar52Base.pair128_ubfx20_lsl44_lt hn4.symm rfl rfl) hc8a_lo hc8a_hi
  clear hc8a_lo hc8a_hi
  adc_p (c8a_hi, c8a_lo, h_c8a) (q7hi, q7lo, h_q7) => c8_hi c8_lo h_c8
  generalize hu3 : (c8_lo &&& 0x000f_ffff_ffff_ffff#64 : BitVec 64) = u3
  have hu3_lt : u3.toNat < 2 ^ 52 := hu3 ▸ mask52_lt c8_lo
  generalize hu4 : ((c8_lo >>> 52) ||| (c8_hi <<< 12) : BitVec 64) = u4
  have e8 := v5_split52_last h_c8 hu3 hu4
  have ⟨hu4_lt, hU_lt, hU_mod⟩ := hCios e7 e8
  clear hCios e7 e8 h_c7a h_q6 h_c7 h_q7 h_c8a h_c8 hu3 hu4 hn4 ha4 hb4 n3N q6
  step_condsub_bb u0 u1 u2 u3 u4 hBb outPtr F =>
    d0 hd0 r0' hr0 d1 hd1 r1' hr1 d2 hd2 r2' hr2 d3 hd3 r3' hr3 d4 hd4 mask hmask s0 hs0
  generalize hs1 : ((mask &&& 0xdea2f79cd6581#64) + (s0 >>> 52) + r1' : BitVec 64) = s1
  generalize hm0 : (s0 &&& 0x000f_ffff_ffff_ffff#64 : BitVec 64) = m0
  generalize hm1 : (s1 &&& 0x000f_ffff_ffff_ffff#64 : BitVec 64) = m1
  let s2 : BitVec 64 := r2' + (mask &&& 0x0014def9#64) + (s1 >>> 52)
  let s3 : BitVec 64 := r3' + (s2 >>> 52)
  let s4 : BitVec 64 := d4 + (mask &&& 0x100000000000#64) + (s3 >>> 52)
  let m : Scalar52 :=
    ⟨m0, m1, s2 &&& 0x000f_ffff_ffff_ffff#64, s3 &&& 0x000f_ffff_ffff_ffff#64, s4 &&& 0x000f_ffff_ffff_ffff#64⟩
  have ⟨hmCan, hmVal, _, _, _, _, _⟩ := Scalar52Base.condSubL_spec hu0_lt hu1_lt hu2_lt hu3_lt hu4_lt hU_lt
    hd0.symm hd1.symm hd2.symm hd3.symm hd4.symm hr0.symm hr1.symm hr2.symm hr3.symm
    hmask.symm hs0.symm hs1.symm (s2 := s2) rfl (s3 := s3) rfl (s4 := s4) rfl (out := m) (by simp only [m, hm0, hm1])
  have hmMod : (scalar52Val m * pow2_260) % edOrderL = (scalar52Val a * scalar52Val b) % edOrderL := by
    rw [hmVal, Nat.mod_mul_mod]; exact hU_mod
  exact mul_blk5_6_ok (m := m) hBb hmCan hmMod rfl rfl rfl hPost

set_option maxHeartbeats 400000 in
set_option maxRecDepth 4096 in
private theorem mul_blk2_3_ok {onExit : ProcessOutcome → Prop}
    {outPtr p6_lo p6_hi p7_lo p7_hi w0 n0 w1 n1 c2b_lo c2b_hi q1lo q1hi : BitVec 64}
    {a b : Scalar52} {q0 q1 : Nat} {F : SepProp} {post : List Val → SepProp}
    {r0 r1 r2 r3 r4 r5 r8 r21 : Option Val}
    {envCtx : Arm64EnvCtx} {ab : ProofLib.V4.AllocaId → BitVec 64}
    (ha : Scalar52Limbs52 a) (hb : Scalar52Limbs52 b)
    (hab : scalar52Val a * scalar52Val b < pow2_260 * edOrderL)
    (hBb : envCtx.calls 0 1 bbV4Spec)
    (hn0 : w0 &&& 0x000f_ffff_ffff_ffff#64 = n0) (hn0_lt : n0.toNat < 2 ^ 52)
    (hn1 : w1 &&& 0x000f_ffff_ffff_ffff#64 = n1) (hn1_lt : n1.toNat < 2 ^ 52)
    (e0 : q0 * 2 ^ 52 = a.l0.toNat * b.l0.toNat + n0.toNat * 0x2631a5cf5d3ed)
    (e1 : q1 * 2 ^ 52 = a.l1.toNat * b.l0.toNat + a.l0.toNat * b.l1.toNat + n0.toNat * 0xdea2f79cd6581 + q0 + n1.toNat * 0x2631a5cf5d3ed)
    (h_q1 : P128 q1hi q1lo q1 (2 ^ 56))
    (h_p6 : P128 p6_hi p6_lo (a.l2.toNat * b.l4.toNat + a.l3.toNat * b.l3.toNat + a.l4.toNat * b.l2.toNat) (2 ^ 104 + 2 ^ 104 + 2 ^ 104))
    (h_p7 : P128 p7_hi p7_lo (a.l4.toNat * b.l3.toNat + a.l3.toNat * b.l4.toNat) (2 ^ 104 + 2 ^ 104))
    (h_c2b : P128 c2b_hi c2b_lo (a.l0.toNat * b.l2.toNat + a.l1.toNat * b.l1.toNat + a.l2.toNat * b.l0.toNat +
      n0.toNat * 0x0014def9 + n1.toNat * 0xdea2f79cd6581) (2 ^ 104 + 2 ^ 104 + 2 ^ 104 + 2 ^ 52 * 0x0014def9 + 2 ^ 52 * 0xdea2f79cd6581))
    (hPost : ∀ out : Scalar52, Scalar52Canonical out →
      scalar52Val out = (scalar52Val a * scalar52Val b) % edOrderL →
      (ptsTo outPtr .full (scalar52Bytes out) ∗ F) ⊢ post []) :
    (ptsToUninit outPtr 40 ∗ F) ⊢
      arm64WpPromotedBlock envCtx { tlsBase := 0#64 } ab onExit
        c25519Scalar52Mul_l2 mulPlan post post 2
        [Val.int .w64 p6_hi, Val.int .w64 a.l4, Val.int .w64 b.l4, Val.int .w64 w1,
         Val.int .w64 (c2b_lo + q1lo), Val.int .w64 0x0014def9#64, Val.int .w64 0x2631a5cf5d3ed#64,
         Val.int .w64 b.l2, Val.int .w64 a.l1, Val.int .w64 (a.l2 * b.l2),
         Val.int .w64 a.l3, Val.int .w64 b.l0, Val.int .w64 b.l1,
         Val.int .w64 0x2631a5cf5d3ed#64, Val.int .w64 0x51da312547e1b#64, Val.int .w64 0xdea2f79cd6581#64,
         Val.int .w64 (ab 0 + 176#64), Val.int .w64 (evalBinOp .mulhU .w64 n1 0x0014def9#64),
         Val.bool (evalOvfPred .addU .w64 c2b_lo q1lo), Val.int .w64 p6_lo, Val.int .w64 c2b_hi,
         Val.int .w64 n1, Val.int .w64 q1hi, Val.int .w64 (b.l2 * a.l1),
         Val.int .w64 (evalBinOp .mulhU .w64 a.l2 b.l2)]
        [r0, r1, r2, r3, r4, r5,
         some (.int .w64 (a.l2 * b.l1)), some (.int .w64 (evalBinOp .mulhU .w64 a.l2 b.l1)),
         r8, some (.int .w64 w0),
         some (.int .w64 (b.l3 * a.l0)), some (.int .w64 (evalBinOp .mulhU .w64 b.l3 a.l0)),
         some (.int .w64 (b.l3 * a.l1)), some (.int .w64 (evalBinOp .mulhU .w64 b.l3 a.l1)),
         some (.int .w64 (b.l4 * a.l0)), some (.int .w64 (evalBinOp .mulhU .w64 b.l4 a.l0)),
         some (.int .w64 p7_lo), some (.int .w64 p7_hi),
         some (.int .w64 (b.l3 * a.l2)), some (.int .w64 (evalBinOp .mulhU .w64 b.l3 a.l2)),
         some (.int .w64 outPtr), r21] := by
  have _ := mulPlan_ok
  rcases ha with ⟨ha0, ha1, ha2, ha3, ha4⟩; rcases hb with ⟨hb0, hb1, hb2, hb3, hb4⟩
  -- Block 2
  funcm_enter; funcm_pure
  adc_p (c2b_hi, c2b_lo, h_c2b) (q1hi, q1lo, h_q1) => c2_hi c2_lo h_c2
  mont_col (c2_hi, c2_lo, h_c2) => w2 n2 hn2 hn2_lt q2hi q2lo e2 h_q2
  adc_mc (evalBinOp .mulhU .w64 a.l2 b.l1, a.l2 * b.l1, v5_mul_lt ha2 hb1) a.l1, b.l2, ha1, hb2 => c3a_hi c3a_lo h_c3a
  adc_mc (c3a_hi, c3a_lo, h_c3a) a.l0, b.l3, ha0, hb3 => c3b_hi c3b_lo h_c3b
  adc_m (c3b_hi, c3b_lo, h_c3b) a.l3, b.l0, ha3, hb0 => c3c_hi c3c_lo h_c3c
  adc_L2 (c3c_hi, c3c_lo, h_c3c) n1, hn1_lt => c3d_hi c3d_lo h_c3d
  adc_L1 (c3d_hi, c3d_lo, h_c3d) n2, hn2_lt => c3e_hi c3e_lo h_c3e
  adc_p (c3e_hi, c3e_lo, h_c3e) (q2hi, q2lo, h_q2) => c3_hi c3_lo h_c3
  mont_col (c3_hi, c3_lo, h_c3) => w3 n3 hn3 hn3_lt q3hi q3lo e3 h_q3
  adc_m (evalBinOp .mulhU .w64 b.l3 a.l1, b.l3 * a.l1, v5_mulc_lt ha1 hb3) a.l2, b.l2, ha2, hb2 => p4a_hi p4a_lo h_p4a
  adc_l4 (p4a_hi, p4a_lo, h_p4a) w0, hn0 => p4_hi p4_lo h_p4
  adc_m (p4_hi, p4_lo, h_p4) a.l3, b.l1, ha3, hb1 => c4a_hi c4a_lo h_c4a
  adc_mc (c4a_hi, c4a_lo, h_c4a) a.l0, b.l4, ha0, hb4 => c4b_hi c4b_lo h_c4b
  clear h_c2b h_q1 h_c2 h_q2 h_c3a h_c3b h_c3c h_c3d h_c3e h_c3 h_p4a h_p4 h_c4a
  -- Block 3
  funcm_enter; funcm_pure 65
  adc_m (c4b_hi, c4b_lo, h_c4b) a.l4, b.l0, ha4, hb0 => c4c_hi c4c_lo h_c4c
  adc_L2 (c4c_hi, c4c_lo, h_c4c) n2, hn2_lt => c4d_hi c4d_lo h_c4d
  adc_L1 (c4d_hi, c4d_lo, h_c4d) n3, hn3_lt => c4e_hi c4e_lo h_c4e
  adc_p (c4e_hi, c4e_lo, h_c4e) (q3hi, q3lo, h_q3) => c4_hi c4_lo h_c4
  mont_col (c4_hi, c4_lo, h_c4) => w4 n4 hn4 hn4_lt q4hi q4lo e4 h_q4
  clear h_c4b h_c4c h_c4d h_c4e h_c4 h_q3
  funcm_pure
  adc_mc (evalBinOp .mulhU .w64 a.l3 b.l2, a.l3 * b.l2, v5_mul_lt ha3 hb2) a.l2, b.l3, ha2, hb3 => c5a_hi c5a_lo h_c5a
  adc_mc (c5a_hi, c5a_lo, h_c5a) a.l1, b.l4, ha1, hb4 => c5b_hi c5b_lo h_c5b
  adc_m (c5b_hi, c5b_lo, h_c5b) a.l4, b.l1, ha4, hb1 => c5c_hi c5c_lo h_c5c
  adc_l4 (c5c_hi, c5c_lo, h_c5c) w1, hn1 => c5d_hi c5d_lo h_c5d
  adc_L2 (c5d_hi, c5d_lo, h_c5d) n3, hn3_lt => c5e_hi c5e_lo h_c5e
  adc_L1 (c5e_hi, c5e_lo, h_c5e) n4, hn4_lt => c5f_hi c5f_lo h_c5f
  adc_p (c5f_hi, c5f_lo, h_c5f) (q4hi, q4lo, h_q4) => c5_hi c5_lo h_c5
  split_col (c5_hi, c5_lo, h_c5) => u0 hu0_lt q5hi q5lo e5 h_q5
  adc_l4 (p6_hi, p6_lo, h_p6) w2, hn2 => c6a_hi c6a_lo h_c6a
  adc_L2 (c6a_hi, c6a_lo, h_c6a) n4, hn4_lt => c6b_hi c6b_lo h_c6b
  adc_p (c6b_hi, c6b_lo, h_c6b) (q5hi, q5lo, h_q5) => c6_hi c6_lo h_c6
  split_col (c6_hi, c6_lo, h_c6) => u1 hu1_lt q6hi q6lo e6 h_q6
  adc_l4 (p7_hi, p7_lo, h_p7) w3, hn3 => c7a_hi c7a_lo h_c7a
  exact mul_blk4_ok ha4 hb4 hBb hu0_lt hu1_lt hn4 h_q6 h_c7a
    (fun e7 e8 => cios_montgomery_mod_spec hn0_lt hn1_lt hn2_lt hn3_lt hn4_lt hab e0 e1 e2 e3 e4 e5 e6 e7 e8) hPost

set_option maxHeartbeats 400000 in
set_option maxRecDepth 4096 in
private theorem mul_blk0_1_ok {onExit : ProcessOutcome → Prop}
    {outPtr aPtr bPtr : BitVec 64} {dqA dqB : Dfrac} {a b : Scalar52}
    {post : List Val → SepProp}
    (ha : Scalar52Limbs52 a) (hb : Scalar52Limbs52 b)
    (hab : scalar52Val a * scalar52Val b < pow2_260 * edOrderL)
    (envCtx : Arm64EnvCtx) (hBb : envCtx.calls 0 1 bbV4Spec)
    (ab : ProofLib.V4.AllocaId → BitVec 64)
    (hPost : ∀ out : Scalar52, Scalar52Canonical out →
      scalar52Val out = (scalar52Val a * scalar52Val b) % edOrderL →
      (ptsTo outPtr .full (scalar52Bytes out) ∗
        (ptsTo aPtr dqA (scalar52Bytes a) ∗ ptsTo bPtr dqB (scalar52Bytes b))) ⊢ post []) :
    (ptsToUninit outPtr 40 ∗ ptsTo aPtr dqA (scalar52Bytes a) ∗ ptsTo bPtr dqB (scalar52Bytes b)) ⊢
      arm64WpPromotedBlock envCtx { tlsBase := 0#64 } ab onExit
        c25519Scalar52Mul_l2 mulPlan post post
        c25519Scalar52Mul_l2.entry
        [.int .w64 outPtr, .int .w64 aPtr, .int .w64 bPtr]
        (initRegs mulPlan) := by
  have _ := mulPlan_ok
  rw [← Scalar52Base.scalar52_cells_eq aPtr dqA a, ← Scalar52Base.scalar52_cells_eq bPtr dqB b]
  funcm_enter
  fload; fload; fload; fload; fload; fload; fload; fload; fload; fload; funcm_pure
  refine Entails.trans (Entails.of_eq (Q := ptsToUninit outPtr 40 ∗ ptsTo aPtr dqA (scalar52Bytes a) ∗ ptsTo bPtr dqB (scalar52Bytes b))
    (by rw [← Scalar52Base.scalar52_cells_eq aPtr dqA a, ← Scalar52Base.scalar52_cells_eq bPtr dqB b]; sep_perm)) ?_
  have ⟨ha0, ha1, ha2, ha3, ha4⟩ := ha; have ⟨hb0, hb1, hb2, hb3, hb4⟩ := hb
  adc_mc (evalBinOp .mulhU .w64 a.l1 b.l0, a.l1 * b.l0, v5_mul_lt ha1 hb0) a.l0, b.l1, ha0, hb1 => c1a_hi c1a_lo h_c1a
  adc_m (evalBinOp .mulhU .w64 b.l2 a.l0, b.l2 * a.l0, v5_mulc_lt ha0 hb2) a.l1, b.l1, ha1, hb1 => p2a_hi p2a_lo h_p2a
  adc_m (p2a_hi, p2a_lo, h_p2a) a.l2, b.l0, ha2, hb0 => p2_hi p2_lo h_p2
  clear h_p2a
  -- Block 1
  funcm_enter; funcm_pure
  mont_col (evalBinOp .mulhU .w64 b.l0 a.l0, b.l0 * a.l0, v5_mulc_lt ha0 hb0) => w0 n0 hn0 hn0_lt q0hi q0lo e0 h_q0
  adc_L1 (c1a_hi, c1a_lo, h_c1a) n0, hn0_lt => c1b_hi c1b_lo h_c1b
  adc_p (c1b_hi, c1b_lo, h_c1b) (q0hi, q0lo, h_q0) => c1_hi c1_lo h_c1
  mont_col (c1_hi, c1_lo, h_c1) => w1 n1 hn1 hn1_lt q1hi q1lo e1 h_q1
  adc_m (evalBinOp .mulhU .w64 b.l4 a.l2, b.l4 * a.l2, v5_mulc_lt ha2 hb4) a.l3, b.l3, ha3, hb3 => p6a_hi p6a_lo h_p6a
  adc_m (p6a_hi, p6a_lo, h_p6a) a.l4, b.l2, ha4, hb2 => p6_hi p6_lo h_p6
  adc_mc (evalBinOp .mulhU .w64 a.l4 b.l3, a.l4 * b.l3, v5_mul_lt ha4 hb3) a.l3, b.l4, ha3, hb4 => p7_hi p7_lo h_p7
  adc_L2 (p2_hi, p2_lo, h_p2) n0, hn0_lt => c2a_hi c2a_lo h_c2a
  adc_L1 (c2a_hi, c2a_lo, h_c2a) n1, hn1_lt => c2b_hi c2b_lo h_c2b
  exact mul_blk2_3_ok ha hb hab hBb hn0 hn0_lt hn1 hn1_lt e0 e1 h_q1 h_p6 h_p7 h_c2b hPost

/-- `AbiCallOk` on `scalar52MulAtom` via ProofLib V5 (`C25519V5Scalar52MulDecomp`). -/
theorem scalar52_mul_atom_ok {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    (hpl : Scalar52MulPlacement pl)
    (outPtr aPtr bPtr : BitVec 64) (dqA dqB : Dfrac) (a b : Scalar52) :
    AbiCallOk onExit (pl.atomAddr scalar52MulAtom.id)
      (Scalar52MulLoadedCtx pl) (scalar52MulSpec outPtr aPtr bPtr dqA dqB a b) := by
  let ctx := Scalar52MulLoadedCtx pl
  let envCtx : Arm64EnvCtx := ProofLib.Arm64.V5.Arm64EnvCtx.withCall (Arm64EnvCtx.empty (fun _ => 0#64)) 0 1 bbV4Spec
  have hLowerWith := c25519Scalar52Mul_lowerSoundWith onExit pl ctx envCtx 16 (fun _ => 16)
    (AtomSep.sepConj_elim_left _ _) (Entails.trans (by sep_cancel) (mul_ven_ok hpl)) (fun _ _ => Nat.le_refl 16)
    (fun desc calleeCc sig spec hMem hCc hSig hCall => by
      simp only [c25519Scalar52Mul_hints, List.mem_singleton] at hMem; subst hMem
      rcases hCall with ⟨_, _, rfl⟩ | hEmpty
      · refine ⟨rfl, ?_⟩
        dsimp only [AtomSep.ObjLink.LinkPlacement.resolveTarget]
        have hAdd0 : pl.symAddr subtleBlackBoxU8Sym + BitVec.ofInt 64 0 = pl.symAddr subtleBlackBoxU8Sym := BitVec.add_zero _
        change ctx ⊢ FnSpecAt onExit (pl.symAddr subtleBlackBoxU8Sym + BitVec.ofInt 64 0) (ProofLib.Arm64.V4.V4CallSpec.toCallSpec sig bbV4Spec)
        rw [hAdd0, hpl.sym_black_box]
        have hCcEq : calleeCc = c25519SubtleBlackBox_cc := Option.some.inj (hCc.symm.trans (rfl :
          c25519Scalar52Mul_ccTable.lookup 1 = some c25519SubtleBlackBox_cc))
        subst hCcEq; exact bb_fnSpecAt (AtomSep.sepConj_elim_right _ _) hSig
      · exact False.elim hEmpty)
  have hBase := abiCallOk_of_funcIR_promoted_noKept_noTpidr mulPlan_ok rfl hLowerWith.forget
    (mulV4Spec outPtr aPtr bPtr dqA dqB a b) fun args ab _ => by
      dsimp only [mulV4Spec]; apply AtomSep.pure_sepConj_elim_left; rintro ⟨rfl, ha, hb, hab⟩
      exact mul_blk0_1_ok ha hb hab envCtx (Or.inl ⟨rfl, rfl, rfl⟩) ab fun out hCan hOutEq => by
        refine AtomSep.sepConj_mono_left _ (Entails.trans ?_ (AtomSep.sepExists_intro _ out))
        exact Entails.trans (Entails.of_eq (AtomSep.emp_sepConj _).symm)
          (AtomSep.sepConj_mono_left _ (AtomSep.pure_intro ⟨hCan, hOutEq⟩))
  rw [AtomSep.AbiCallOk.def_iff] at hBase ⊢
  intro rb cap hsp hcap
  refine Reaches.conseq ?_ (fun _ => sepConj_mono_right _ (sepExists_mono fun _ =>
    sepConj_mono_right _ (sepConj_mono_right _ (sepConj_mono_right _ (Entails.refl _))))) (hBase rb cap hsp hcap)
  refine sepConj_mono_right _ (sepConj_mono_right _ (sepConj_mono_right _ ?_))
  dsimp only [scalar52MulSpec, ProofLib.Arm64.V4.V4CallSpec.toAbiSpec, mulV4Spec, c25519Scalar52Mul_cc, readCallConvArgs]
  apply AtomSep.pure_sepConj_elim_left; rintro ⟨rfl, rfl, rfl, ha, hb, hab⟩
  exact Entails.trans (by sep_perm : (ptsToUninit rb.x0 40 ∗ ptsTo rb.x1 dqA (scalar52Bytes a) ∗ ptsTo rb.x2 dqB (scalar52Bytes b)) ⊢
      emp ∗ (ptsToUninit rb.x0 40 ∗ ptsTo rb.x1 dqA (scalar52Bytes a) ∗ ptsTo rb.x2 dqB (scalar52Bytes b)))
    (AtomSep.sepConj_mono_left _ (AtomSep.pure_intro ⟨rfl, ha, hb, hab⟩))

/-- Thin `0-sorry` symbol-addressed `AbiCallOk` for `Scalar52::mul`. -/
theorem scalar52_mul_sym_ok {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    (hpl : Scalar52MulPlacement pl)
    (outPtr aPtr bPtr : BitVec 64) (dqA dqB : Dfrac) (a b : Scalar52) :
    AbiCallOk onExit (pl.symAddr scalar52MulSym)
      (Scalar52MulLoadedCtx pl) (scalar52MulSpec outPtr aPtr bPtr dqA dqB a b) := by
  rw [hpl.sym_scalar52_mul]
  exact scalar52_mul_atom_ok hpl outPtr aPtr bPtr dqA dqB a b

end LibsignalBinary.Proofs.Crypto.Curve25519.Scalar52Mul
