/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import ProofLib
public import GeneratedLean.CryptoAtoms -- proof-setup: allow-public-import
public import LibsignalBinary.Specifications.Curve25519
public import LibsignalBinary.Proofs.Crypto.Curve25519.EdwardsModelsDefs
import GeneratedLean.VDec.EdwardsVartimeDoubleMulDecomp
import LibsignalBinary.Proofs.Crypto.Curve25519.EdwardsTablesFromBase
import LibsignalBinary.Proofs.Crypto.Curve25519.EdwardsMulNafBase
import LibsignalBinary.Proofs.Crypto.Curve25519.EdwardsMulMath
import LibsignalBinary.Proofs.HookDischarge.EdwardsPoint.Math.Edwards

/-!
# Verification of `EdwardsPoint::vartime_double_scalar_mul_basepoint` (`EdwardsMulVartime`)

Proves `edwards_vartime_double_scalar_mul_atom_ok` (`0-sorry`) via VDec
(`GeneratedLean.VDec.EdwardsVartimeDoubleMulDecomp`) in `LibsignalBinary`.
-/

set_option autoImplicit false

public section

namespace LibsignalBinary.Proofs.Crypto.Curve25519.EdwardsMulVartime

open Arm64.Process (ProcessOutcome)
open AtomSep (
  SepProp SepPersistent Dfrac AbiCallOk AbiSpec Entails emp
  ptsTo ptsToUninit ptsToU64 ptsToU128 ptsToUninit_add
  sepConj_assoc sepConj_mono_left sepConj_mono_right sepExists bupd_intro
)
open AtomSep.ObjLink (LinkPlacement CodeAtomLoaded RODataAtomLoaded)
open VerifiedLibraries.Common (
  EdPoint edZero edBasepoint edOnCurve edAdd edSub edSmul leBytesToNat fpMul
)
open LibsignalBinary.Generated.Crypto (
  rNvMsw_NtCsk1SDsd9Puwl_16curve25519_dalek7edwardsNtB5_12EdwardsPoint35vartime_double_scalar_mul_basepointAtom
  lanon_77ec82538d828664b8f09b792e1c0ea0_0Atom
  lanon_77ec82538d828664b8f09b792e1c0ea0_36Atom
)
open GeneratedLean.VDec.EdwardsVartimeDoubleMulDecomp (
  edwardsVartimeDoubleMulIR edwardsVartimeDoubleMulMachCFG edwardsVartimeDoubleMulHints
  edwardsVartimeDoubleMul_decompiled edwardsVartimeDoubleMul_all64
)
open LibsignalBinary.Proofs.Crypto.Curve25519.Field51Base (
  Fe51 Fe51Tight Fe51Wide fe51Bytes length_fe51Bytes fe51ToFp
  fe51Zero fe51One fe51MulSym fe51Pow2kSym
)
open LibsignalBinary.Proofs.Crypto.Curve25519.EdwardsDefs (
  Ed51Point ed51Bytes Ed51Valid length_ed51Bytes
  Proj51Point proj51Bytes Proj51Valid length_proj51Bytes
  Completed51Point completed51Bytes Completed51Valid length_completed51Bytes
  ProjNiels51 projNiels51Bytes ProjNiels51Valid length_projNiels51Bytes
  AffineNiels51 affineNiels51Bytes AffineNiels51Valid length_affineNiels51Bytes
)
open LibsignalBinary.Proofs.Crypto.Curve25519.EdwardsModelsDefs (
  iterFpSq fe51MulSpec fe51Pow2kSpec projDoubleSpec
  edAddProjNielsSpec edSubProjNielsSpec edAddAffineNielsSpec edSubAffineNielsSpec
  nafLookup5FromSpec edwardsVartimeDoubleScalarMulSpec
  ProjNielsNafTable8 AffineNielsNafTable64 projNielsTableBytes affineNielsTableBytes
  fe51ProjNielsZero fe51AffineNielsZero
  projDoubleSym edAddProjNielsSym edSubProjNielsSym edAddAffineNielsSym edSubAffineNielsSym
  nafLookup5FromSym
)
open LibsignalBinary.Proofs.Crypto.Curve25519.EdwardsTablesFromBase (
  ed51Valid_onCurve completed51Valid_wide ab_slot_bnd
  ptsTo_ed51Bytes_4 ptsTo_completed51Bytes_4 ptsTo_proj51Bytes_3 ptsTo_fe51_u128x2_u64
  ptsToUninit_160_4x40 ptsToUninit_120_3x40 bupd_ptsTo_uninit bupd_cons
  irReaches_nat_loop_tail
)
open LibsignalBinary.Proofs.Crypto.Curve25519.EdwardsMulNafBase (
  ValidNafDigit getD_replicate_zero nafEval_replicate_zero nafEval_set_of_getD_zero
  nafEval_drop_step nafEval_drop_zero_of_all_zero
  ptsTo_scalar32_u128_pair ptsToU128_u64pair_eq
  addr_off_word_pos extract_single_word_bits extract_seam_word_bits mask5_eq_window uxtb8_eq_window
  even_naf_div_step odd_naf_div_step
  naf5Digit naf5Carry naf8Digit naf8Carry naf5_odd_props naf8_odd_props
  naf5_ir_step naf8_ir_carry naf_bit0_iff
  pos_cc_lt59_iff pos_cc_lt56_iff pos_ne_256_iff pos_cc_lt251_iff pos_cc_lt248_iff
  fe51ProjZero fe51ProjZero_valid length_projNielsNaf8 length_affineNielsNaf64
  straus_double_eq straus_a_pos straus_a_neg straus_b_pos straus_b_neg
  signTag32 signTag32_dispatch naf5_pos_vdec naf5_neg_vdec naf8_pos_vdec naf8_neg_vdec
  ptsToUninit_256_8x32 ptsTo_zero256_16u128 ptsTo_proj51_7u128_u64 ptsToUninit_120_7x16_8
  roData_fe51One_ent roData_oddTab_ent irFnOk_abiSret3
)
open LibsignalBinary.Proofs.Crypto.Curve25519.EdwardsMulMath (
  edZSmul nafEval edZSmul_eq_edSmul ptsTo_flatMap_split_at
  completed51_as_proj51_valid completed51_as_ed51_valid proj51_as_ed51_valid
)
open LibsignalBinary.Proofs.HookDischarge.EdwardsPoint.Math.Edwards (
  edOnCurve_edZero edOnCurve_edBasepoint edAdd_edZero
)

/-- Call-site byte offsets in `EdwardsPoint::vartime_double_scalar_mul_basepoint` (29 calls). -/
@[expose] def vartimeCallOffsets : List Nat :=
  [0x1b8, 0x218, 0x248, 0x258, 0x268, 0x278, 0x294, 0x2c0, 0x2d0, 0x2e0, 0x2f0, 0x318,
   0x348, 0x358, 0x368, 0x378, 0x390, 0x3a4, 0x3b4, 0x3c4, 0x3d4, 0x3f4,
   0x404, 0x414, 0x424, 0x47c, 0x48c, 0x49c, 0x4ac]

attribute [local irreducible]
  Ed51Valid Proj51Valid Completed51Valid ProjNiels51Valid AffineNiels51Valid
  ProjNielsNafTable8 AffineNielsNafTable64 edSmul edZSmul edOnCurve

private abbrev vtAtom :=
  rNvMsw_NtCsk1SDsd9Puwl_16curve25519_dalek7edwardsNtB5_12EdwardsPoint35vartime_double_scalar_mul_basepointAtom

set_option maxRecDepth 2000 in
private theorem vt_sym_ne_panic :
    fe51Pow2kSym ≠ "_RNvNtCs2kXltWtc1W_4core9panicking18panic_bounds_check" ∧
    projDoubleSym ≠ "_RNvNtCs2kXltWtc1W_4core9panicking18panic_bounds_check" ∧
    nafLookup5FromSym ≠ "_RNvNtCs2kXltWtc1W_4core9panicking18panic_bounds_check" ∧
    fe51MulSym ≠ "_RNvNtCs2kXltWtc1W_4core9panicking18panic_bounds_check" ∧
    edAddProjNielsSym ≠ "_RNvNtCs2kXltWtc1W_4core9panicking18panic_bounds_check" ∧
    edSubProjNielsSym ≠ "_RNvNtCs2kXltWtc1W_4core9panicking18panic_bounds_check" ∧
    edAddAffineNielsSym ≠ "_RNvNtCs2kXltWtc1W_4core9panicking18panic_bounds_check" ∧
    edSubAffineNielsSym ≠ "_RNvNtCs2kXltWtc1W_4core9panicking18panic_bounds_check" := by
  decide

private theorem vt_relocs_mem {sym : String}
    (hne : sym ≠ "_RNvNtCs2kXltWtc1W_4core9panicking18panic_bounds_check") :
    ∀ r ∈ vtAtom.relocs,
      (r.kind = .call26 ∨ r.kind = .jump26) →
      r.target = .sym sym false →
      r.offset ∈ vartimeCallOffsets := by
  intro r hr hk htg
  have hall : ∀ r ∈ vtAtom.relocs,
      (r.kind = .call26 ∨ r.kind = .jump26) →
      r.offset ∈ vartimeCallOffsets ∨
        r.target = .sym "_RNvNtCs2kXltWtc1W_4core9panicking18panic_bounds_check" false := by
    decide
  rcases hall r hr hk with hmem | hpanic
  · exact hmem
  · rw [hpanic] at htg
    exact absurd (by injection htg) hne.symm

private def vtCallees (pl : LinkPlacement) : VDec.IR.CalleeEnv :=
  VDec.Lift.calleeEnvOfList pl edwardsVartimeDoubleMulMachCFG.symSigs [
    fun s => ∃ dst src dIn fe k, s = VDec.Lift.abiCallSpecSret 2 0 (fe51Pow2kSpec dst src dIn fe k),
    fun s => ∃ dst src dIn p Q, s = VDec.Lift.abiCallSpecSret 1 0 (projDoubleSpec dst src dIn p Q),
    fun s => ∃ dst src dIn p Q, s = VDec.Lift.abiCallSpecSret 1 0 (nafLookup5FromSpec dst src dIn p Q),
    fun s => ∃ dst pA pB dA dB a b, s = VDec.Lift.abiCallSpecSret 2 0 (fe51MulSpec dst pA pB dA dB a b),
    fun s => ∃ dst sPtr oPtr dS dO p n Q R, s = VDec.Lift.abiCallSpecSret 2 0 (edAddProjNielsSpec dst sPtr oPtr dS dO p n Q R),
    fun s => ∃ dst sPtr oPtr dS dO p n Q R, s = VDec.Lift.abiCallSpecSret 2 0 (edSubProjNielsSpec dst sPtr oPtr dS dO p n Q R),
    fun s => ∃ dst sPtr oPtr dS dO p n Q R, s = VDec.Lift.abiCallSpecSret 2 0 (edAddAffineNielsSpec dst sPtr oPtr dS dO p n Q R),
    fun s => ∃ dst sPtr oPtr dS dO p n Q R, s = VDec.Lift.abiCallSpecSret 2 0 (edSubAffineNielsSpec dst sPtr oPtr dS dO p n Q R),
    fun _ => False,
    fun _ => False
  ]

/-! ## 1. Callee Wrappers & `Completed51Point::as_extended` Helper -/

private theorem wpOps_call_mul {pl ab argIdxs rest env P R dst pA pB dqA dqB a b kCont}
    (ha : Fe51Wide a) (hb : Fe51Wide b)
    (hdst : dst.toNat + 40 ≤ 2 ^ 64) (hpA : pA.toNat + 40 ≤ 2 ^ 64) (hpB : pB.toNat + 40 ≤ 2 ^ 64)
    (hargs : VDec.IR.envGetList env argIdxs = [.i64 dst, .i64 pA, .i64 pB] := by
      simp [VDec.IR.envGetList, VDec.IR.envGet, BitVec.zero_or, BitVec.add_zero])
    (hent : P ⊢ ptsToUninit dst 40 ∗ ptsTo pA dqA (fe51Bytes a) ∗ ptsTo pB dqB (fe51Bytes b) ∗ R)
    (hnext : ∀ t : Fe51, Fe51Tight t → fe51ToFp t = fpMul (fe51ToFp a) (fe51ToFp b) →
      VDec.IR.wpOps (vtCallees pl) ab rest env
        (ptsTo dst .full (fe51Bytes t) ∗ ptsTo pA dqA (fe51Bytes a) ∗ ptsTo pB dqB (fe51Bytes b) ∗ R) kCont) :
    VDec.IR.wpOps (vtCallees pl) ab (.call 3 argIdxs 0 :: rest) env P kCont := by
  refine VDec.IR.wpOps_call0 (spec := VDec.Lift.abiCallSpecSret 2 0 (fe51MulSpec dst pA pB dqA dqB a b)) (R := R)
    ⟨dst, pA, pB, dqA, dqB, a, b, rfl⟩ ?_ ?_
  · rw [hargs]; ir_abi_simp; dsimp only [fe51MulSpec]
    exact Entails.trans hent
      (Entails.trans (by sep_perm)
        (sepConj_mono_left R (AtomSep.pure_sepConj_intro_left ⟨rfl, rfl, rfl, ha, hb, hdst, hpA, hpB⟩ Entails.rfl)))
  · rw [hargs]; ir_abi_simp; dsimp only [fe51MulSpec]
    refine VDec.IR.wpOps.conseq (by sep_perm) ?_
    rw [AtomSep.sepExists_sepConj_left]; apply VDec.IR.wpOps_exists_left; intro t
    rw [sepConj_assoc]; apply VDec.IR.wpOps_pure_left; rintro ⟨ht, hfp⟩
    exact VDec.IR.wpOps.conseq (by sep_perm) (hnext t ht hfp)

private theorem wpOps_call_pow2k {pl ab argIdxs rest env P R dst src dqIn fe k kCont}
    (hk0 : 0 < k) (hk32 : k < 2 ^ 32) (hfe : Fe51Wide fe)
    (hdst : dst.toNat + 40 ≤ 2 ^ 64) (hsrc : src.toNat + 40 ≤ 2 ^ 64)
    (hargs : VDec.IR.envGetList env argIdxs = [.i64 dst, .i64 src, .i64 (BitVec.ofNat 64 k)])
    (hent : P ⊢ ptsToUninit dst 40 ∗ ptsTo src dqIn (fe51Bytes fe) ∗ R)
    (hnext : ∀ t : Fe51, Fe51Tight t → fe51ToFp t = iterFpSq k (fe51ToFp fe) →
      VDec.IR.wpOps (vtCallees pl) ab rest env
        (ptsTo dst .full (fe51Bytes t) ∗ ptsTo src dqIn (fe51Bytes fe) ∗ R) kCont) :
    VDec.IR.wpOps (vtCallees pl) ab (.call 0 argIdxs 0 :: rest) env P kCont := by
  refine VDec.IR.wpOps_call0 (spec := VDec.Lift.abiCallSpecSret 2 0 (fe51Pow2kSpec dst src dqIn fe k)) (R := R)
    ⟨dst, src, dqIn, fe, k, rfl⟩ ?_ ?_
  · rw [hargs]; ir_abi_simp; dsimp only [fe51Pow2kSpec]
    have htr : (BitVec.ofNat 64 k).truncate 32 = BitVec.ofNat 32 k := by
      apply BitVec.eq_of_toNat_eq; simp
    exact Entails.trans hent
      (Entails.trans (by sep_perm)
        (sepConj_mono_left R (AtomSep.pure_sepConj_intro_left ⟨rfl, rfl, htr, hk0, hk32, hfe, hdst, hsrc⟩ Entails.rfl)))
  · rw [hargs]; ir_abi_simp; dsimp only [fe51Pow2kSpec]
    refine VDec.IR.wpOps.conseq (by sep_perm) ?_
    rw [AtomSep.sepExists_sepConj_left]; apply VDec.IR.wpOps_exists_left; intro t
    rw [sepConj_assoc]; apply VDec.IR.wpOps_pure_left; rintro ⟨ht, hfp⟩
    exact VDec.IR.wpOps.conseq (by sep_perm) (hnext t ht hfp)

private theorem wpOps_call_double {pl ab argIdxs rest env P R dst src dqIn p Q kCont}
    (hp : Proj51Valid p Q) (hdst : dst.toNat + 160 ≤ 2 ^ 64) (hsrc : src.toNat + 120 ≤ 2 ^ 64)
    (hargs : VDec.IR.envGetList env argIdxs = [.i64 dst, .i64 src] := by
      simp [VDec.IR.envGetList, VDec.IR.envGet])
    (hent : P ⊢ ptsToUninit dst 160 ∗ ptsTo src dqIn (proj51Bytes p) ∗ R)
    (hnext : ∀ c : Completed51Point, Completed51Valid c (edAdd Q Q) →
      VDec.IR.wpOps (vtCallees pl) ab rest env
        (ptsTo dst .full (completed51Bytes c) ∗ ptsTo src dqIn (proj51Bytes p) ∗ R) kCont) :
    VDec.IR.wpOps (vtCallees pl) ab (.call 1 argIdxs 0 :: rest) env P kCont := by
  refine VDec.IR.wpOps_call0 (spec := VDec.Lift.abiCallSpecSret 1 0 (projDoubleSpec dst src dqIn p Q)) (R := R)
    ⟨dst, src, dqIn, p, Q, rfl⟩ ?_ ?_
  · rw [hargs]; ir_abi_simp; dsimp only [projDoubleSpec]
    exact Entails.trans hent
      (Entails.trans (by sep_perm)
        (sepConj_mono_left R (AtomSep.pure_sepConj_intro_left ⟨rfl, rfl, hp, hdst, hsrc⟩ Entails.rfl)))
  · rw [hargs]; ir_abi_simp; dsimp only [projDoubleSpec]
    refine VDec.IR.wpOps.conseq (by sep_perm) ?_
    rw [AtomSep.sepExists_sepConj_left]; apply VDec.IR.wpOps_exists_left; intro c
    rw [sepConj_assoc]; apply VDec.IR.wpOps_pure_left; intro hc
    exact VDec.IR.wpOps.conseq (by sep_perm) (hnext c hc)

private theorem wpOps_call_edOp {pl ab symIdx argIdxs rest env P R dst sPtr oPtr dqS dqO p n kCont}
    {spec : AtomSep.AbiSpec} {outPt : EdPoint}
    (hmem : (vtCallees pl).2 symIdx (VDec.Lift.abiCallSpecSret 2 0 spec))
    (hpre : ∀ rb, rb.x8 = dst → rb.x0 = sPtr → rb.x1 = oPtr →
      (ptsToUninit dst 160 ∗ ptsTo sPtr dqS (ed51Bytes p) ∗ ptsTo oPtr dqO n) ⊢ spec.pre rb)
    (hpost : ∀ rb rb', spec.post rb rb' ⊢
      (sepExists fun c : Completed51Point => ⌜Completed51Valid c outPt⌝ ∗ ptsTo dst .full (completed51Bytes c)) ∗
      ptsTo sPtr dqS (ed51Bytes p) ∗ ptsTo oPtr dqO n)
    (hargs : VDec.IR.envGetList env argIdxs = [.i64 dst, .i64 sPtr, .i64 oPtr])
    (hent : P ⊢ ptsToUninit dst 160 ∗ ptsTo sPtr dqS (ed51Bytes p) ∗ ptsTo oPtr dqO n ∗ R)
    (hnext : ∀ c : Completed51Point, Completed51Valid c outPt →
      VDec.IR.wpOps (vtCallees pl) ab rest env
        (ptsTo dst .full (completed51Bytes c) ∗ ptsTo sPtr dqS (ed51Bytes p) ∗ ptsTo oPtr dqO n ∗ R) kCont) :
    VDec.IR.wpOps (vtCallees pl) ab (.call symIdx argIdxs 0 :: rest) env P kCont := by
  refine VDec.IR.wpOps_call0 (spec := VDec.Lift.abiCallSpecSret 2 0 spec) (R := R) hmem ?_ ?_
  · rw [hargs]; ir_abi_simp
    exact Entails.trans hent (Entails.trans (by sep_perm) (sepConj_mono_left R (hpre _ rfl rfl rfl)))
  · rw [hargs]; ir_abi_simp
    refine VDec.IR.wpOps.conseq (Entails.trans (sepConj_mono_left R (hpost _ _)) (by sep_perm)) ?_
    rw [AtomSep.sepExists_sepConj_left]; apply VDec.IR.wpOps_exists_left; intro c
    rw [sepConj_assoc]; apply VDec.IR.wpOps_pure_left; intro hc
    exact VDec.IR.wpOps.conseq (by sep_perm) (hnext c hc)

/-- Shared 4×`fe51Mul` step converting `comp` (`ab+1920`) to `edPt` (`ab+2080`), reclaiming `ab+1920`. -/
private theorem wpOps_completed_to_ed {pl ab rest env P R c Q kCont}
    (hab : (ab 0).toNat + 2256 ≤ Arm64.USER_VA_LIMIT)
    (hc : Completed51Valid c Q)
    (hent : P ⊢ ptsTo (ab 0 + 1920#64) .full (completed51Bytes c) ∗ ptsToUninit (ab 0 + 2080#64) 160 ∗ R)
    (hnext : ∀ ed : Ed51Point, Ed51Valid ed Q →
      VDec.IR.wpOps (vtCallees pl) ab rest
        (.i64 (ab 0 + 1960#64) :: .i64 (ab 0 + 1920#64) :: .i64 (ab 0 + 2200#64) ::
         .i64 (ab 0 + 2040#64) :: .i64 (ab 0 + 2000#64) :: .i64 (ab 0 + 2160#64) ::
         .i64 (ab 0 + 2000#64) :: .i64 (ab 0 + 1960#64) :: .i64 (ab 0 + 2120#64) ::
         .i64 (ab 0 + 2040#64) :: .i64 (ab 0 + 1920#64) :: .i64 (ab 0 + 2080#64) :: env)
        (ptsToUninit (ab 0 + 1920#64) 160 ∗ ptsTo (ab 0 + 2080#64) .full (ed51Bytes ed) ∗ R) kCont) :
    VDec.IR.wpOps (vtCallees pl) ab
      (.call 3 [2, 1, 0] 0 ::
       .pure (.allocaAddr 0 2120) [] :: .pure (.allocaAddr 0 1960) [] :: .pure (.allocaAddr 0 2000) [] :: .call 3 [2, 1, 0] 0 ::
       .pure (.allocaAddr 0 2160) [] :: .pure (.allocaAddr 0 2000) [] :: .pure (.allocaAddr 0 2040) [] :: .call 3 [2, 1, 0] 0 ::
       .pure (.allocaAddr 0 2200) [] :: .pure (.allocaAddr 0 1920) [] :: .pure (.allocaAddr 0 1960) [] :: .call 3 [2, 1, 0] 0 ::
       rest)
      (.i64 (ab 0 + BitVec.ofInt 64 2040) :: .i64 (ab 0 + BitVec.ofInt 64 1920) ::
       .i64 (ab 0 + BitVec.ofInt 64 2080) :: env) P kCont := by
  obtain ⟨hcX, hcY, hcZ, hcT⟩ := completed51Valid_wide hc
  refine VDec.IR.wpOps.conseq (Entails.trans hent (by
    rw [ptsTo_completed51Bytes_4 (ab 0 + 1920#64) .full c, ptsToUninit_160_4x40 (ab 0 + 2080#64)]
    simp only [BitVec.add_assoc, BitVec.reduceAdd]; sep_perm)) ?_
  apply wpOps_call_mul hcX hcT (ab_slot_bnd hab (off := 2080) (by decide))
    (ab_slot_bnd hab (off := 1920) (by decide)) (ab_slot_bnd hab (off := 2040) (by decide))
    (hargs := rfl) (hent := by sep_frame; exact Entails.rfl)
  intro X' hXt hXfp; ir_steps_q
  apply wpOps_call_mul hcY hcZ (ab_slot_bnd hab (off := 2120) (by decide))
    (ab_slot_bnd hab (off := 1960) (by decide)) (ab_slot_bnd hab (off := 2000) (by decide))
    (hargs := rfl) (hent := by sep_frame; exact Entails.rfl)
  intro Y' hYt hYfp; ir_steps_q
  apply wpOps_call_mul hcZ hcT (ab_slot_bnd hab (off := 2160) (by decide))
    (ab_slot_bnd hab (off := 2000) (by decide)) (ab_slot_bnd hab (off := 2040) (by decide))
    (hargs := rfl) (hent := by sep_frame; exact Entails.rfl)
  intro Z' hZt hZfp; ir_steps_q
  apply wpOps_call_mul hcX hcY (ab_slot_bnd hab (off := 2200) (by decide))
    (ab_slot_bnd hab (off := 1920) (by decide)) (ab_slot_bnd hab (off := 1960) (by decide))
    (hargs := rfl) (hent := by sep_frame; exact Entails.rfl)
  intro T' hTt hTfp
  let ed : Ed51Point := ⟨X', Y', Z', T'⟩
  have hed : Ed51Valid ed Q := completed51_as_ed51_valid hc hXt hXfp hYt hYfp hZt hZfp hTt hTfp
  have hed_eq :
      (ptsTo (ab 0 + 2080#64) .full (fe51Bytes X') ∗ ptsTo (ab 0 + 2120#64) .full (fe51Bytes Y') ∗
       ptsTo (ab 0 + 2160#64) .full (fe51Bytes Z') ∗ ptsTo (ab 0 + 2200#64) .full (fe51Bytes T')) =
      ptsTo (ab 0 + 2080#64) .full (ed51Bytes ed) := by
    rw [ptsTo_ed51Bytes_4 (ab 0 + 2080#64) .full ed]; simp only [BitVec.add_assoc, BitVec.reduceAdd]; rfl
  refine VDec.IR.wpOps_bupd (Q :=
    ptsToUninit (ab 0 + 1920#64) 160 ∗ ptsTo (ab 0 + 2080#64) .full (ed51Bytes ed) ∗ R)
    (by
      rw [← hed_eq, ptsToUninit_160_4x40 (ab 0 + 1920#64)]
      simp only [BitVec.add_assoc, BitVec.reduceAdd]
      sep_frame <;> simp [length_fe51Bytes]) ?_
  exact hnext ed hed

/-! ## 2. Width-5 NAF Loop (`BLK 1..7 → BLK 8`), Width-8 NAF Loop (`BLK 9..15 → BLK 16`), & Scan (`BLK 17..19 → BLK 20`) -/

private theorem words5_load_at {callees ab rest env P R base w0 w1 w2 w3 q kCont addrIdx}
    (hq : q ≤ 4)
    (haddr : (VDec.IR.envGet env addrIdx).as64 = base + BitVec.ofNat 64 (q * 8))
    (hent : P ⊢
      ptsToU64 base .full w0 ∗ ptsToU64 (base + 8#64) .full w1 ∗
      ptsToU64 (base + 16#64) .full w2 ∗ ptsToU64 (base + 24#64) .full w3 ∗
      ptsToU64 (base + 32#64) .full 0#64 ∗ R)
    (hnext : VDec.IR.wpOps callees ab rest
      (.i64 ([w0, w1, w2, w3, 0#64].getD q 0#64) :: env)
      (ptsToU64 base .full w0 ∗ ptsToU64 (base + 8#64) .full w1 ∗
       ptsToU64 (base + 16#64) .full w2 ∗ ptsToU64 (base + 24#64) .full w3 ∗
       ptsToU64 (base + 32#64) .full 0#64 ∗ R) kCont) :
    VDec.IR.wpOps callees ab (.load .X64 false true addrIdx :: rest) env P kCont := by
  refine VDec.IR.wpOps.conseq hent ?_
  rcases (by omega : q = 0 ∨ q = 1 ∨ q = 2 ∨ q = 3 ∨ q = 4) with rfl | rfl | rfl | rfl | rfl
  · exact VDec.IR.wpOps_load64_at (dq := .full) (v := w0) (by simpa [BitVec.add_zero] using haddr)
      (by sep_perm) (VDec.IR.wpOps.conseq (by sep_perm) hnext)
  · exact VDec.IR.wpOps_load64_at (dq := .full) (v := w1) haddr
      (by sep_perm) (VDec.IR.wpOps.conseq (by sep_perm) hnext)
  · exact VDec.IR.wpOps_load64_at (dq := .full) (v := w2) haddr
      (by sep_perm) (VDec.IR.wpOps.conseq (by sep_perm) hnext)
  · exact VDec.IR.wpOps_load64_at (dq := .full) (v := w3) haddr
      (by sep_perm) (VDec.IR.wpOps.conseq (by sep_perm) hnext)
  · exact VDec.IR.wpOps_load64_at (dq := .full) (v := 0#64) haddr
      (by sep_perm) (VDec.IR.wpOps.conseq (by sep_perm) hnext)

private theorem naf5_vdec_reaches {pl ab post tailPost}
    (bPtr ptPtr outPtr : BitVec 64) (aBytes : List (BitVec 8)) (R : SepProp)
    (ha_len : aBytes.length = 32) (ha_lt : leBytesToNat aBytes < 2 ^ 255)
    (hcont : ∀ aNaf : List (BitVec 8),
      aNaf.length = 256 → (∀ j < 256, ValidNafDigit 16 (aNaf.getD j 0#8)) →
      nafEval aNaf = (leBytesToNat aBytes : Int) →
      VDec.IR.IRReaches edwardsVartimeDoubleMulIR (vtCallees pl) ab post 8
        [.i64 bPtr, .i64 ptPtr, .i64 outPtr]
        (ptsTo (ab 0) .full aNaf ∗
         ptsToU64 (ab 0 + 512#64) .full (Arm64.word64OfBytesLE aBytes 0) ∗
         ptsToU64 (ab 0 + 520#64) .full (Arm64.word64OfBytesLE aBytes 8) ∗
         ptsToU64 (ab 0 + 528#64) .full (Arm64.word64OfBytesLE aBytes 16) ∗
         ptsToU64 (ab 0 + 536#64) .full (Arm64.word64OfBytesLE aBytes 24) ∗
         ptsToU64 (ab 0 + 544#64) .full 0#64 ∗ R) tailPost) :
    VDec.IR.IRReaches edwardsVartimeDoubleMulIR (vtCallees pl) ab post 1
      [.i64 0#64, .i64 0#64, .i64 (BitVec.zeroExtend 64 (0xffffffe0#32 : BitVec 32)),
       .i64 bPtr, .i64 ptPtr, .i64 outPtr]
      (ptsTo (ab 0) .full (List.replicate 256 0#8) ∗
       ptsToU64 (ab 0 + 512#64) .full (Arm64.word64OfBytesLE aBytes 0) ∗
       ptsToU64 (ab 0 + 520#64) .full (Arm64.word64OfBytesLE aBytes 8) ∗
       ptsToU64 (ab 0 + 528#64) .full (Arm64.word64OfBytesLE aBytes 16) ∗
       ptsToU64 (ab 0 + 536#64) .full (Arm64.word64OfBytesLE aBytes 24) ∗
       ptsToU64 (ab 0 + 544#64) .full 0#64 ∗ R) tailPost := by
  let w0 := Arm64.word64OfBytesLE aBytes 0; let w1 := Arm64.word64OfBytesLE aBytes 8
  let w2 := Arm64.word64OfBytesLE aBytes 16; let w3 := Arm64.word64OfBytesLE aBytes 24
  let wordsP := ptsToU64 (ab 0 + 512#64) .full w0 ∗ ptsToU64 (ab 0 + 520#64) .full w1 ∗
    ptsToU64 (ab 0 + 528#64) .full w2 ∗ ptsToU64 (ab 0 + 536#64) .full w3 ∗
    ptsToU64 (ab 0 + 544#64) .full 0#64 ∗ R
  ir_enter; ir_steps_q
  refine VDec.IR.IRReaches.conseq (P' :=
      ⌜0 < 256 ∧ 0 ≤ 1 ∧ (List.replicate 256 0#8).length = 256 ∧
        (∀ j < 256, ValidNafDigit 16 ((List.replicate 256 0#8).getD j 0#8)) ∧
        (∀ j, 0 ≤ j → j < 256 → (List.replicate 256 0#8).getD j 0#8 = 0#8) ∧
        nafEval (List.replicate 256 0#8) + (((leBytesToNat aBytes) / 2 ^ 0 + 0 : Nat) : Int) * (2 ^ 0 : Int) =
          (leBytesToNat aBytes : Int)⌝ ∗
      ptsTo (ab 0) .full (List.replicate 256 0#8) ∗ wordsP)
    (AtomSep.pure_sepConj_intro_left ⟨by decide, by decide, List.length_replicate,
      fun j _ => Or.inl (getD_replicate_zero 256 j), fun j _ _ => getD_replicate_zero 256 j,
      by rw [nafEval_replicate_zero]; simp⟩ Entails.rfl) ?_
  refine irReaches_nat_loop_tail (α := Nat × Nat × List (BitVec 8))
    (measure := fun s => 256 - s.1)
    (argsOf := fun s => [.i64 (BitVec.ofNat 64 s.1), .i64 (BitVec.ofNat 64 s.2.1),
      .i64 (0#64 - BitVec.ofNat 64 s.1), .i64 (BitVec.zeroExtend 64 (0xffffffe0#32 : BitVec 32)),
      .i64 bPtr, .i64 ptPtr, .i64 outPtr])
    (invOf := fun s =>
      ⌜s.1 < 256 ∧ s.2.1 ≤ 1 ∧ s.2.2.length = 256 ∧
        (∀ j < 256, ValidNafDigit 16 (s.2.2.getD j 0#8)) ∧
        (∀ j, s.1 ≤ j → j < 256 → s.2.2.getD j 0#8 = 0#8) ∧
        nafEval s.2.2 + (((leBytesToNat aBytes) / 2 ^ s.1 + s.2.1 : Nat) : Int) * (2 ^ s.1 : Int) =
          (leBytesToNat aBytes : Int)⌝ ∗
      ptsTo (ab 0) .full s.2.2 ∗ wordsP)
    ?_ (0, 0, List.replicate 256 0#8)
  rintro ⟨pos, carry, ds⟩ ih
  apply VDec.IR.IRReaches.pure_left
  rintro ⟨hpos, hcarry, hds_len, hds_val, hds_zero, hinv⟩
  dsimp only at hpos hcarry hds_len hds_val hds_zero hinv
  -- Shared continuation from BLK 4 given any `win : BitVec 64` whose low 5 bits match `(aBytes / 2^pos) % 32`
  have hblk4 : ∀ (win : BitVec 64),
      (∀ b < 5, win.getLsbD b = (leBytesToNat aBytes).testBit (pos + b)) →
      VDec.IR.IRReaches edwardsVartimeDoubleMulIR (vtCallees pl) ab post 4
        [.i64 win, .i64 (BitVec.ofNat 64 carry), .i64 (BitVec.ofNat 64 pos),
         .i64 (BitVec.zeroExtend 64 (0xffffffe0#32 : BitVec 32)),
         .i64 (0#64 - BitVec.ofNat 64 pos), .i64 bPtr, .i64 ptPtr, .i64 outPtr]
        (ptsTo (ab 0) .full ds ∗ wordsP) tailPost := by
    intro win hwin
    let buf := (leBytesToNat aBytes / 2 ^ pos) % 32 + carry
    have hbuf_lt : buf < 33 := by omega
    have hbuf_eq : (win &&& 0x1f#64) + BitVec.ofNat 64 carry = BitVec.ofNat 64 buf := by
      rw [mask5_eq_window hwin]; apply BitVec.eq_of_toNat_eq; simp [buf, Nat.add_mod]
    ir_enter; ir_steps_q
    rw [hbuf_eq]
    constructor
    · -- Taken (`buf` odd) → BLK 7
      intro hodd_b
      have hodd : buf % 2 = 1 := (naf_bit0_iff (by omega)).1.mp hodd_b
      obtain ⟨hc'_le, hd_val, hd_eq, hc'_hi⟩ := naf5_odd_props hbuf_lt hodd
      obtain ⟨_, hc'_ir, hd_ir⟩ := naf5_ir_step hbuf_lt
      ir_enter; ir_pure
      apply VDec.IR.wpOps_store8_byte (base := ab 0) (off := pos) (fullBs := ds)
        (by sep_perm) (by simp [VDec.IR.envGet]) (by omega)
      ir_steps_q
      have hval_st : ((if Arm64.ConditionHolds .HI (AtomSep.subPState (BitVec.ofNat 64 buf) 0xf#64) then
            (BitVec.zeroExtend 64 (0xffffffe0#32 : BitVec 32)).truncate 32 else 0#32) +
          (BitVec.ofNat 64 buf).truncate 32).truncate 8 = naf5Digit buf := hd_ir
      simp only [hval_st, hc'_ir]
      let ds' := ds.set pos (naf5Digit buf)
      have hds'_len : ds'.length = 256 := by simp [ds', hds_len]
      have hds'_val : ∀ j < 256, ValidNafDigit 16 (ds'.getD j 0#8) := by
        intro j hj
        by_cases heq : j = pos
        · subst heq; simpa [ds', List.getD, List.getElem?_set_self (by omega : j < ds.length)] using hd_val
        · rw [show ds'.getD j 0#8 = ds.getD j 0#8 by
            simp [ds', List.getD, List.getElem?_set_ne (Ne.symm heq)]]
          exact hds_val j hj
      have hinv' : nafEval ds' +
          (((leBytesToNat aBytes) / 2 ^ (pos + 5) + naf5Carry buf : Nat) : Int) * (2 ^ (pos + 5) : Int) =
          (leBytesToNat aBytes : Int) := by
        rw [nafEval_set_of_getD_zero ds pos (naf5Digit buf) (by omega) (hds_zero pos (by omega) hpos)]
        have hstep := odd_naf_div_step (leBytesToNat aBytes) pos 5 carry (naf5Carry buf) (naf5Digit buf)
          (by simpa [buf] using hd_eq)
        omega
      constructor
      · -- Taken (`pos < 251`) → BLK 1 → BLK 2 with `pos + 5`
        intro hcc
        have hlt251 : pos < 251 := (pos_cc_lt251_iff hpos).1.mp hcc
        ir_enter; ir_steps_q
        have hpos5 : BitVec.ofNat 64 pos + 5#64 = BitVec.ofNat 64 (pos + 5) := by
          apply BitVec.eq_of_toNat_eq; simp [Nat.add_mod]
        simp only [hpos5]
        refine VDec.IR.IRReaches.conseq ?_ (ih (pos + 5, naf5Carry buf, ds') (by dsimp; omega))
        dsimp only
        refine AtomSep.pure_sepConj_intro_left ⟨by omega, hc'_le, hds'_len, hds'_val, ?_, hinv'⟩ Entails.rfl
        intro j hge hj
        rw [show ds'.getD j 0#8 = ds.getD j 0#8 by
          simp [ds', List.getD, List.getElem?_set_ne (show pos ≠ j by omega)]]
        exact hds_zero j (by omega) hj
      · -- Not taken (`251 ≤ pos`) → BLK 8
        intro hcc
        have hge251 : 251 ≤ pos := (pos_cc_lt251_iff hpos).2.mp hcc
        have hdiv0 : leBytesToNat aBytes / 2 ^ (pos + 5) = 0 :=
          Nat.div_eq_of_lt (Nat.lt_of_lt_of_le ha_lt (Nat.pow_le_pow_right (by decide) (by omega)))
        have hbuf16 : buf ≤ 16 := by
          have hq : leBytesToNat aBytes / 2 ^ pos < 16 := by
            apply Nat.div_lt_of_lt_mul
            exact Nat.lt_of_lt_of_le ha_lt (by rw [show 2 ^ pos * 16 = 2 ^ (pos + 4) by rw [Nat.pow_add]]; exact Nat.pow_le_pow_right (by decide) (by omega))
          have hmod : (leBytesToNat aBytes / 2 ^ pos) % 32 = leBytesToNat aBytes / 2 ^ pos := Nat.mod_eq_of_lt (by omega)
          omega
        have hc0 : naf5Carry buf = 0 := hc'_hi hbuf16
        have heval : nafEval ds' = (leBytesToNat aBytes : Int) := by
          rw [hdiv0, hc0] at hinv'; simpa using hinv'
        exact VDec.IR.IRReaches.conseq (by dsimp only [wordsP, w0, w1, w2, w3]; sep_perm) (hcont ds' hds'_len hds'_val heval)
    · -- Not taken (`buf` even) → BLK 5
      intro heven_b
      have heven : buf % 2 = 0 := (naf_bit0_iff (by omega)).2.mp heven_b
      have hmod2 : (leBytesToNat aBytes / 2 ^ pos + carry) % 2 = 0 := by omega
      have hinv' : nafEval ds +
          (((leBytesToNat aBytes) / 2 ^ (pos + 1) + carry : Nat) : Int) * (2 ^ (pos + 1) : Int) =
          (leBytesToNat aBytes : Int) := by
        rw [← even_naf_div_step (leBytesToNat aBytes) pos carry hcarry hmod2]; exact hinv
      ir_enter; ir_steps_q
      constructor
      · -- Taken (`pos + 1 < 256`) → BLK 2
        intro hne
        have hlt256 : pos + 1 < 256 := (pos_ne_256_iff hpos).1.mp hne
        have hp1 : BitVec.ofNat 64 pos + 1#64 = BitVec.ofNat 64 (pos + 1) := by
          apply BitVec.eq_of_toNat_eq; simp [Nat.add_mod]
        have hnp1 : 0#64 - BitVec.ofNat 64 pos - 1#64 = 0#64 - BitVec.ofNat 64 (pos + 1) := by
          rw [← hp1, BitVec.sub_sub]
        rw [hp1, hnp1]
        refine VDec.IR.IRReaches.conseq ?_ (ih (pos + 1, carry, ds) (by dsimp; omega))
        exact AtomSep.pure_sepConj_intro_left ⟨hlt256, hcarry, hds_len, hds_val,
          fun j hge hj => hds_zero j (by omega) hj, hinv'⟩ Entails.rfl
      · -- Not taken (`pos = 255`) → BLK 6 → BLK 8
        intro hne
        have hp255 : pos = 255 := (pos_ne_256_iff hpos).2.mp hne
        have hdiv0 : leBytesToNat aBytes / 2 ^ 255 = 0 := Nat.div_eq_of_lt ha_lt
        have hc0 : carry = 0 := by subst hp255; omega
        have heval : nafEval ds = (leBytesToNat aBytes : Int) := by
          subst hp255; rw [hdiv0, hc0] at hinv; simpa using hinv
        ir_enter; ir_steps_q
        exact hcont ds hds_len hds_val heval
  -- Execute BLK 2 (and optional BLK 3 seam load)
  ir_enter; ir_pure
  apply words5_load_at (base := ab 0 + 512#64) (w0 := w0) (w1 := w1) (w2 := w2) (w3 := w3) (q := pos / 64)
    (R := ptsTo (ab 0) .full ds ∗ R)
    (by omega) (by simp [VDec.IR.envGet, addr_off_word_pos hpos])
    (by dsimp only [wordsP]; simp only [BitVec.add_assoc, BitVec.reduceAdd]; sep_perm)
  ir_steps_q
  constructor
  · -- Taken (`pos % 64 < 59`): single-word window → BLK 4
    intro hcc
    have hlt59 : pos % 64 < 59 := (pos_cc_lt59_iff hpos).1.mp hcc
    exact VDec.IR.IRReaches.conseq (by dsimp only [wordsP]; simp only [BitVec.add_assoc, BitVec.reduceAdd]; sep_perm)
      (hblk4 _ fun b hb => extract_single_word_bits ha_len ha_lt pos 5 hpos (by omega) b hb)
  · -- Not taken (`59 ≤ pos % 64`): BLK 3 seam load → BLK 4
    intro hcc
    have hge59 : 59 ≤ pos % 64 := (pos_cc_lt59_iff hpos).2.mp hcc
    ir_enter; ir_pure
    apply words5_load_at (base := ab 0 + 512#64) (w0 := w0) (w1 := w1) (w2 := w2) (w3 := w3) (q := pos / 64 + 1)
      (R := ptsTo (ab 0) .full ds ∗ R)
      (by omega) (by
        simp only [VDec.IR.Val.as64, addr_off_word_pos hpos, BitVec.add_assoc]
        congr 1; apply BitVec.eq_of_toNat_eq; simp [Nat.add_mul, Nat.add_mod]) (by sep_perm)
    ir_steps_q
    exact VDec.IR.IRReaches.conseq (by dsimp only [wordsP]; simp only [BitVec.add_assoc, BitVec.reduceAdd]; sep_perm)
      (hblk4 _ fun b hb => extract_seam_word_bits ha_len ha_lt pos hpos (by omega) b (by omega))

private theorem naf8_vdec_reaches {pl ab post tailPost}
    (ptPtr outPtr : BitVec 64) (bBytes : List (BitVec 8)) (R : SepProp)
    (hb_len : bBytes.length = 32) (hb_lt : leBytesToNat bBytes < 2 ^ 255)
    (hcont : ∀ bNaf : List (BitVec 8),
      bNaf.length = 256 → (∀ j < 256, ValidNafDigit 128 (bNaf.getD j 0#8)) →
      nafEval bNaf = (leBytesToNat bBytes : Int) →
      VDec.IR.IRReaches edwardsVartimeDoubleMulIR (vtCallees pl) ab post 16
        [.i64 ptPtr, .i64 outPtr]
        (ptsTo (ab 0 + 256#64) .full bNaf ∗
         ptsToU64 (ab 0 + 512#64) .full (Arm64.word64OfBytesLE bBytes 0) ∗
         ptsToU64 (ab 0 + 520#64) .full (Arm64.word64OfBytesLE bBytes 8) ∗
         ptsToU64 (ab 0 + 528#64) .full (Arm64.word64OfBytesLE bBytes 16) ∗
         ptsToU64 (ab 0 + 536#64) .full (Arm64.word64OfBytesLE bBytes 24) ∗
         ptsToU64 (ab 0 + 544#64) .full 0#64 ∗ R) tailPost) :
    VDec.IR.IRReaches edwardsVartimeDoubleMulIR (vtCallees pl) ab post 9
      [.i64 0#64, .i64 0#64, .i64 ptPtr, .i64 outPtr]
      (ptsTo (ab 0 + 256#64) .full (List.replicate 256 0#8) ∗
       ptsToU64 (ab 0 + 512#64) .full (Arm64.word64OfBytesLE bBytes 0) ∗
       ptsToU64 (ab 0 + 520#64) .full (Arm64.word64OfBytesLE bBytes 8) ∗
       ptsToU64 (ab 0 + 528#64) .full (Arm64.word64OfBytesLE bBytes 16) ∗
       ptsToU64 (ab 0 + 536#64) .full (Arm64.word64OfBytesLE bBytes 24) ∗
       ptsToU64 (ab 0 + 544#64) .full 0#64 ∗ R) tailPost := by
  let w0 := Arm64.word64OfBytesLE bBytes 0; let w1 := Arm64.word64OfBytesLE bBytes 8
  let w2 := Arm64.word64OfBytesLE bBytes 16; let w3 := Arm64.word64OfBytesLE bBytes 24
  let wordsP := ptsToU64 (ab 0 + 512#64) .full w0 ∗ ptsToU64 (ab 0 + 520#64) .full w1 ∗
    ptsToU64 (ab 0 + 528#64) .full w2 ∗ ptsToU64 (ab 0 + 536#64) .full w3 ∗
    ptsToU64 (ab 0 + 544#64) .full 0#64 ∗ R
  ir_enter; ir_steps_q
  refine VDec.IR.IRReaches.conseq (P' :=
      ⌜0 < 256 ∧ 0 ≤ 1 ∧ (List.replicate 256 0#8).length = 256 ∧
        (∀ j < 256, ValidNafDigit 128 ((List.replicate 256 0#8).getD j 0#8)) ∧
        (∀ j, 0 ≤ j → j < 256 → (List.replicate 256 0#8).getD j 0#8 = 0#8) ∧
        nafEval (List.replicate 256 0#8) + (((leBytesToNat bBytes) / 2 ^ 0 + 0 : Nat) : Int) * (2 ^ 0 : Int) =
          (leBytesToNat bBytes : Int)⌝ ∗
      ptsTo (ab 0 + 256#64) .full (List.replicate 256 0#8) ∗ wordsP)
    (AtomSep.pure_sepConj_intro_left ⟨by decide, by decide, List.length_replicate,
      fun j _ => Or.inl (getD_replicate_zero 256 j), fun j _ _ => getD_replicate_zero 256 j,
      by rw [nafEval_replicate_zero]; simp⟩ Entails.rfl) ?_
  refine irReaches_nat_loop_tail (α := Nat × Nat × List (BitVec 8))
    (measure := fun s => 256 - s.1)
    (argsOf := fun s => [.i64 (BitVec.ofNat 64 s.1), .i64 (BitVec.ofNat 64 s.2.1),
      .i64 (0#64 - BitVec.ofNat 64 s.1), .i64 ptPtr, .i64 outPtr])
    (invOf := fun s =>
      ⌜s.1 < 256 ∧ s.2.1 ≤ 1 ∧ s.2.2.length = 256 ∧
        (∀ j < 256, ValidNafDigit 128 (s.2.2.getD j 0#8)) ∧
        (∀ j, s.1 ≤ j → j < 256 → s.2.2.getD j 0#8 = 0#8) ∧
        nafEval s.2.2 + (((leBytesToNat bBytes) / 2 ^ s.1 + s.2.1 : Nat) : Int) * (2 ^ s.1 : Int) =
          (leBytesToNat bBytes : Int)⌝ ∗
      ptsTo (ab 0 + 256#64) .full s.2.2 ∗ wordsP)
    ?_ (0, 0, List.replicate 256 0#8)
  rintro ⟨pos, carry, ds⟩ ih
  apply VDec.IR.IRReaches.pure_left
  rintro ⟨hpos, hcarry, hds_len, hds_val, hds_zero, hinv⟩
  dsimp only at hpos hcarry hds_len hds_val hds_zero hinv
  have hblk12 : ∀ (win : BitVec 64),
      (∀ b < 8, win.getLsbD b = (leBytesToNat bBytes).testBit (pos + b)) →
      VDec.IR.IRReaches edwardsVartimeDoubleMulIR (vtCallees pl) ab post 12
        [.i64 (BitVec.ofNat 64 carry), .i64 win, .i64 (BitVec.ofNat 64 pos),
         .i64 (0#64 - BitVec.ofNat 64 pos), .i64 ptPtr, .i64 outPtr]
        (ptsTo (ab 0 + 256#64) .full ds ∗ wordsP) tailPost := by
    intro win hwin
    let buf := (leBytesToNat bBytes / 2 ^ pos) % 256 + carry
    have hbuf_lt : buf < 257 := by omega
    have hbuf_eq : BitVec.ofNat 64 carry + BitVec.zeroExtend 64 (win.truncate 8) = BitVec.ofNat 64 buf := by
      rw [uxtb8_eq_window hwin]; apply BitVec.eq_of_toNat_eq; simp [buf, Nat.add_comm, Nat.add_mod]
    ir_enter; ir_steps_q
    rw [hbuf_eq]
    constructor
    · -- Taken (`buf` odd) → BLK 15
      intro hodd_b
      have hodd : buf % 2 = 1 := (naf_bit0_iff hbuf_lt).1.mp hodd_b
      obtain ⟨hc'_le, hd_val, hd_eq, hc'_hi⟩ := naf8_odd_props hbuf_lt hodd
      have hc'_ir := naf8_ir_carry hbuf_lt
      ir_enter; ir_pure
      apply VDec.IR.wpOps_store8_byte (base := ab 0 + 256#64) (off := pos) (fullBs := ds)
        (by sep_perm) (by simp [VDec.IR.envGet]) (by omega)
      ir_steps_q
      have hval_st : ((BitVec.ofNat 64 buf).truncate 32).truncate 8 = naf8Digit buf := by
        unfold naf8Digit; apply BitVec.eq_of_getLsbD_eq; intro i hi; simp [hi]
      simp only [hval_st, hc'_ir]
      let ds' := ds.set pos (naf8Digit buf)
      have hds'_len : ds'.length = 256 := by simp [ds', hds_len]
      have hds'_val : ∀ j < 256, ValidNafDigit 128 (ds'.getD j 0#8) := by
        intro j hj
        by_cases heq : j = pos
        · subst heq; simpa [ds', List.getD, List.getElem?_set_self (by omega : j < ds.length)] using hd_val
        · rw [show ds'.getD j 0#8 = ds.getD j 0#8 by
            simp [ds', List.getD, List.getElem?_set_ne (Ne.symm heq)]]
          exact hds_val j hj
      have hinv' : nafEval ds' +
          (((leBytesToNat bBytes) / 2 ^ (pos + 8) + naf8Carry buf : Nat) : Int) * (2 ^ (pos + 8) : Int) =
          (leBytesToNat bBytes : Int) := by
        rw [nafEval_set_of_getD_zero ds pos (naf8Digit buf) (by omega) (hds_zero pos (by omega) hpos)]
        have hstep := odd_naf_div_step (leBytesToNat bBytes) pos 8 carry (naf8Carry buf) (naf8Digit buf)
          (by simpa [buf] using hd_eq)
        omega
      constructor
      · -- Taken (`pos < 248`) → BLK 9 → BLK 10 with `pos + 8`
        intro hcc
        have hlt248 : pos < 248 := (pos_cc_lt248_iff hpos).1.mp hcc
        ir_enter; ir_steps_q
        have hpos8 : BitVec.ofNat 64 pos + 8#64 = BitVec.ofNat 64 (pos + 8) := by
          apply BitVec.eq_of_toNat_eq; simp [Nat.add_mod]
        simp only [hpos8]
        refine VDec.IR.IRReaches.conseq ?_ (ih (pos + 8, naf8Carry buf, ds') (by dsimp; omega))
        dsimp only
        refine AtomSep.pure_sepConj_intro_left ⟨by omega, hc'_le, hds'_len, hds'_val, ?_, hinv'⟩ Entails.rfl
        intro j hge hj
        rw [show ds'.getD j 0#8 = ds.getD j 0#8 by
          simp [ds', List.getD, List.getElem?_set_ne (show pos ≠ j by omega)]]
        exact hds_zero j (by omega) hj
      · -- Not taken (`248 ≤ pos`) → BLK 16
        intro hcc
        have hge248 : 248 ≤ pos := (pos_cc_lt248_iff hpos).2.mp hcc
        have hdiv0 : leBytesToNat bBytes / 2 ^ (pos + 8) = 0 :=
          Nat.div_eq_of_lt (Nat.lt_of_lt_of_le hb_lt (Nat.pow_le_pow_right (by decide) (by omega)))
        have hbuf128 : buf ≤ 128 := by
          have hq : leBytesToNat bBytes / 2 ^ pos < 128 := by
            apply Nat.div_lt_of_lt_mul
            exact Nat.lt_of_lt_of_le hb_lt (by rw [show 2 ^ pos * 128 = 2 ^ (pos + 7) by rw [Nat.pow_add]]; exact Nat.pow_le_pow_right (by decide) (by omega))
          have hmod : (leBytesToNat bBytes / 2 ^ pos) % 256 = leBytesToNat bBytes / 2 ^ pos := Nat.mod_eq_of_lt (by omega)
          omega
        have hc0 : naf8Carry buf = 0 := hc'_hi hbuf128
        have heval : nafEval ds' = (leBytesToNat bBytes : Int) := by
          rw [hdiv0, hc0] at hinv'; simpa using hinv'
        exact VDec.IR.IRReaches.conseq (by dsimp only [wordsP, w0, w1, w2, w3]; sep_perm) (hcont ds' hds'_len hds'_val heval)
    · -- Not taken (`buf` even) → BLK 13
      intro heven_b
      have heven : buf % 2 = 0 := (naf_bit0_iff hbuf_lt).2.mp heven_b
      have hmod2 : (leBytesToNat bBytes / 2 ^ pos + carry) % 2 = 0 := by omega
      have hinv' : nafEval ds +
          (((leBytesToNat bBytes) / 2 ^ (pos + 1) + carry : Nat) : Int) * (2 ^ (pos + 1) : Int) =
          (leBytesToNat bBytes : Int) := by
        rw [← even_naf_div_step (leBytesToNat bBytes) pos carry hcarry hmod2]; exact hinv
      ir_enter; ir_steps_q
      constructor
      · intro hne
        have hlt256 : pos + 1 < 256 := (pos_ne_256_iff hpos).1.mp hne
        have hp1 : BitVec.ofNat 64 pos + 1#64 = BitVec.ofNat 64 (pos + 1) := by
          apply BitVec.eq_of_toNat_eq; simp [Nat.add_mod]
        have hnp1 : 0#64 - BitVec.ofNat 64 pos - 1#64 = 0#64 - BitVec.ofNat 64 (pos + 1) := by
          rw [← hp1, BitVec.sub_sub]
        rw [hp1, hnp1]
        refine VDec.IR.IRReaches.conseq ?_ (ih (pos + 1, carry, ds) (by dsimp; omega))
        exact AtomSep.pure_sepConj_intro_left ⟨hlt256, hcarry, hds_len, hds_val,
          fun j hge hj => hds_zero j (by omega) hj, hinv'⟩ Entails.rfl
      · intro hne
        have hp255 : pos = 255 := (pos_ne_256_iff hpos).2.mp hne
        have hdiv0 : leBytesToNat bBytes / 2 ^ 255 = 0 := Nat.div_eq_of_lt hb_lt
        have hc0 : carry = 0 := by subst hp255; omega
        have heval : nafEval ds = (leBytesToNat bBytes : Int) := by
          subst hp255; rw [hdiv0, hc0] at hinv; simpa using hinv
        ir_enter; ir_steps_q
        exact hcont ds hds_len hds_val heval
  ir_enter; ir_pure
  apply words5_load_at (base := ab 0 + 512#64) (w0 := w0) (w1 := w1) (w2 := w2) (w3 := w3) (q := pos / 64)
    (R := ptsTo (ab 0 + 256#64) .full ds ∗ R)
    (by omega) (by simp [VDec.IR.envGet, addr_off_word_pos hpos])
    (by dsimp only [wordsP]; simp only [BitVec.add_assoc, BitVec.reduceAdd]; sep_perm)
  ir_steps_q
  constructor
  · intro hcc
    have hlt56 : pos % 64 < 56 := (pos_cc_lt56_iff hpos).1.mp hcc
    exact VDec.IR.IRReaches.conseq (by dsimp only [wordsP]; simp only [BitVec.add_assoc, BitVec.reduceAdd]; sep_perm)
      (hblk12 _ fun b hb => extract_single_word_bits hb_len hb_lt pos 8 hpos (by omega) b hb)
  · intro hcc
    have hge56 : 56 ≤ pos % 64 := (pos_cc_lt56_iff hpos).2.mp hcc
    ir_enter; ir_pure
    apply words5_load_at (base := ab 0 + 512#64) (w0 := w0) (w1 := w1) (w2 := w2) (w3 := w3) (q := pos / 64 + 1)
      (R := ptsTo (ab 0 + 256#64) .full ds ∗ R)
      (by omega) (by
        simp only [VDec.IR.Val.as64, addr_off_word_pos hpos, BitVec.add_assoc]
        congr 1; apply BitVec.eq_of_toNat_eq; simp [Nat.add_mul, Nat.add_mod]) (by sep_perm)
    ir_steps_q
    exact VDec.IR.IRReaches.conseq (by dsimp only [wordsP]; simp only [BitVec.add_assoc, BitVec.reduceAdd]; sep_perm)
      (hblk12 _ fun b hb => extract_seam_word_bits hb_len hb_lt pos hpos hge56 b hb)

private theorem scan_top_vdec_reaches {pl ab post tailPost}
    (ptPtr outPtr : BitVec 64) (aNaf bNaf : List (BitVec 8)) (R : SepProp)
    (ha_len : aNaf.length = 256) (hb_len : bNaf.length = 256)
    (hcont : ∀ topIdx : Nat, topIdx < 256 →
      nafEval (aNaf.drop (topIdx + 1)) = 0 → nafEval (bNaf.drop (topIdx + 1)) = 0 →
      VDec.IR.IRReaches edwardsVartimeDoubleMulIR (vtCallees pl) ab post 20
        [.i64 ptPtr, .i64 (BitVec.ofNat 64 topIdx), .i64 outPtr]
        (ptsTo (ab 0) .full aNaf ∗ ptsTo (ab 0 + 256#64) .full bNaf ∗ R) tailPost) :
    VDec.IR.IRReaches edwardsVartimeDoubleMulIR (vtCallees pl) ab post 16
      [.i64 ptPtr, .i64 outPtr]
      (ptsTo (ab 0) .full aNaf ∗ ptsTo (ab 0 + 256#64) .full bNaf ∗ R) tailPost := by
  ir_enter; ir_steps_q
  rw [show BitVec.zeroExtend 64 (0xff#32 : BitVec 32) = BitVec.ofNat 64 255 by decide]
  refine VDec.IR.IRReaches.conseq (P' :=
      ⌜255 < 256 ∧ (∀ j, 255 < j → j < 256 → aNaf.getD j 0#8 = 0#8) ∧
        (∀ j, 255 < j → j < 256 → bNaf.getD j 0#8 = 0#8)⌝ ∗
      ptsTo (ab 0) .full aNaf ∗ ptsTo (ab 0 + 256#64) .full bNaf ∗ R)
    (AtomSep.pure_sepConj_intro_left ⟨by decide, fun _ h1 h2 => by omega, fun _ h1 h2 => by omega⟩ Entails.rfl) ?_
  refine irReaches_nat_loop_tail (α := Nat)
    (measure := id)
    (argsOf := fun idx => [.i64 (BitVec.ofNat 64 idx), .i64 ptPtr, .i64 outPtr])
    (invOf := fun idx =>
      ⌜idx < 256 ∧ (∀ j, idx < j → j < 256 → aNaf.getD j 0#8 = 0#8) ∧
        (∀ j, idx < j → j < 256 → bNaf.getD j 0#8 = 0#8)⌝ ∗
      ptsTo (ab 0) .full aNaf ∗ ptsTo (ab 0 + 256#64) .full bNaf ∗ R)
    ?_ 255
  intro idx ih
  apply VDec.IR.IRReaches.pure_left; rintro ⟨hidx, hza, hzb⟩
  have hdone : VDec.IR.IRReaches edwardsVartimeDoubleMulIR (vtCallees pl) ab post 20
      [.i64 ptPtr, .i64 (BitVec.ofNat 64 idx), .i64 outPtr]
      (ptsTo (ab 0) .full aNaf ∗ ptsTo (ab 0 + 256#64) .full bNaf ∗ R) tailPost :=
    hcont idx hidx
      (nafEval_drop_zero_of_all_zero aNaf (idx + 1) fun j h1 h2 => hza j (by omega) (by omega))
      (nafEval_drop_zero_of_all_zero bNaf (idx + 1) fun j h1 h2 => hzb j (by omega) (by omega))
  ir_enter; ir_pure
  apply VDec.IR.wpOps_load8_u32_byte (base := ab 0) (dq := .full) (off := idx) (fullBs := aNaf)
    (by sep_perm) (by simp [VDec.IR.envGet]) (by omega)
  ir_steps_q
  constructor
  · intro _; exact VDec.IR.IRReaches.conseq (by sep_perm) hdone
  · intro ha0_b
    have ha0 : aNaf.getD idx 0#8 = 0#8 := by
      have hne : (aNaf[idx]'(by omega)).zeroExtend 32 = 0#32 := by simpa using ha0_b
      have h0 : aNaf[idx]'(by omega) = 0#8 := by
        apply BitVec.eq_of_toNat_eq
        have hlt := (aNaf[idx]'(by omega)).isLt
        have hm : (aNaf[idx]'(by omega)).toNat % 2 ^ 32 = 0 := by simpa using congrArg BitVec.toNat hne
        simp only [BitVec.toNat_ofNat]; omega
      simp [List.getD, List.getElem?_eq_getElem (by omega : idx < aNaf.length), h0]
    ir_enter; ir_steps_q
    constructor
    · intro _; exact VDec.IR.IRReaches.conseq (by sep_perm) hdone
    · intro hnz
      have hidx_pos : 0 < idx := by
        cases idx with
        | zero => exact absurd hnz (by decide)
        | succ _ => omega
      ir_enter; ir_pure
      apply VDec.IR.wpOps_load8_u32_byte (base := ab 0 + 256#64) (dq := .full) (off := idx) (fullBs := bNaf)
        (by sep_perm) (by simp [VDec.IR.envGet]) (by omega)
      ir_steps_q
      constructor
      · intro hb0_b
        have hb0 : bNaf.getD idx 0#8 = 0#8 := by
          have hne : (bNaf[idx]'(by omega)).zeroExtend 32 = 0#32 := by simpa using hb0_b
          have h0 : bNaf[idx]'(by omega) = 0#8 := by
            apply BitVec.eq_of_toNat_eq
            have hlt := (bNaf[idx]'(by omega)).isLt
            have hm : (bNaf[idx]'(by omega)).toNat % 2 ^ 32 = 0 := by simpa using congrArg BitVec.toNat hne
            simp only [BitVec.toNat_ofNat]; omega
          simp [List.getD, List.getElem?_eq_getElem (by omega : idx < bNaf.length), h0]
        have hsub : BitVec.ofNat 64 idx - 1#64 = BitVec.ofNat 64 (idx - 1) := by
          apply BitVec.eq_of_toNat_eq; simp [BitVec.toNat_sub]; omega
        rw [hsub]
        refine VDec.IR.IRReaches.conseq ?_ (ih (idx - 1) (by dsimp; omega))
        refine Entails.trans (by sep_perm) (AtomSep.pure_sepConj_intro_left ⟨by omega, ?_, ?_⟩ Entails.rfl)
        · intro j h1 h2; by_cases hj : j = idx
          · subst hj; exact ha0
          · exact hza j (by omega) h2
        · intro j h1 h2; by_cases hj : j = idx
          · subst hj; exact hb0
          · exact hzb j (by omega) h2
      · intro _; exact VDec.IR.IRReaches.conseq (by sep_perm) hdone

/-! ## 3. Straus Descending Loop (`BLK 21..35`) & Final Epilogue (`BLK 36 → ret`) -/

set_option maxHeartbeats 1600000 in
private theorem straus_vdec_reaches {pl ab}
    (outPtr aPtr ptPtr bPtr : BitVec 64) (dqA dqPt dqB : Dfrac)
    (aBytes : List (BitVec 8)) (pt : Ed51Point) (P : EdPoint) (bBytes : List (BitVec 8))
    (aNaf bNaf : List (BitVec 8)) (ns : List ProjNiels51) (oddNs : List AffineNiels51)
    (topIdx : Nat) (r0 : Proj51Point)
    (honP : edOnCurve P = true) (ha_lt : leBytesToNat aBytes < 2 ^ 255) (hb_lt : leBytesToNat bBytes < 2 ^ 255)
    (haNaf_len : aNaf.length = 256) (hbNaf_len : bNaf.length = 256)
    (haNaf_val : ∀ j < 256, ValidNafDigit 16 (aNaf.getD j 0#8))
    (hbNaf_val : ∀ j < 256, ValidNafDigit 128 (bNaf.getD j 0#8))
    (haNaf_eval : nafEval aNaf = (leBytesToNat aBytes : Int))
    (hbNaf_eval : nafEval bNaf = (leBytesToNat bBytes : Int))
    (hns : ProjNielsNafTable8 ns P) (hodd : AffineNielsNafTable64 oddNs edBasepoint)
    (htop : topIdx < 256)
    (hr0 : Proj51Valid r0
      (edAdd (edZSmul (nafEval (aNaf.drop (topIdx + 1))) P)
             (edZSmul (nafEval (bNaf.drop (topIdx + 1))) edBasepoint)))
    (hout_bnd : outPtr.toNat + 160 ≤ 2 ^ 64)
    (hab : (ab 0).toNat + 2256 ≤ Arm64.USER_VA_LIMIT)
    (hodd_bnd : (pl.atomAddr lanon_77ec82538d828664b8f09b792e1c0ea0_36Atom.id).toNat + 7680 ≤ 2 ^ 64) :
    let spec := AbiSpec.withPersCtx
      (RODataAtomLoaded lanon_77ec82538d828664b8f09b792e1c0ea0_36Atom pl ∗
       RODataAtomLoaded lanon_77ec82538d828664b8f09b792e1c0ea0_0Atom pl)
      (edwardsVartimeDoubleScalarMulSpec outPtr aPtr ptPtr bPtr dqA dqPt dqB aBytes pt P bBytes)
    let args := [.i64 outPtr, .i64 aPtr, .i64 ptPtr, .i64 bPtr]
    let oddAddr := pl.atomAddr lanon_77ec82538d828664b8f09b792e1c0ea0_36Atom.id
    VDec.IR.IRReaches edwardsVartimeDoubleMulIR (vtCallees pl) ab
      (fun rv => VDec.Lift.abiCallPostSret spec args 0 rv ∗ ptsToUninit (ab 0) 2256 ∗ emp)
      21 [.i64 (BitVec.ofNat 64 topIdx), .i64 160#64, .i64 120#64, .i64 oddAddr, .i64 outPtr]
      (ptsTo (ab 0) .full aNaf ∗ ptsTo (ab 0 + 256#64) .full bNaf ∗
       ptsTo (ab 0 + 512#64) .full (projNielsTableBytes ns) ∗
       ptsTo (ab 0 + 1792#64) .full (proj51Bytes r0) ∗
       ptsToUninit (ab 0 + 1912#64) 8 ∗ ptsToUninit (ab 0 + 1920#64) 160 ∗
       ptsToUninit (ab 0 + 2080#64) 160 ∗ ptsToUninit (ab 0 + 2240#64) 16 ∗
       ptsTo oddAddr .discarded (affineNielsTableBytes oddNs) ∗
       ptsToUninit outPtr 160 ∗ ptsTo aPtr dqA aBytes ∗
       ptsTo ptPtr dqPt (ed51Bytes pt) ∗ ptsTo bPtr dqB bBytes)
      (VDec.Lift.abiCallPostSret spec args 0) := by
  intro spec args oddAddr
  let R_const :=
    ptsTo (ab 0) .full aNaf ∗ ptsTo (ab 0 + 256#64) .full bNaf ∗
    ptsTo (ab 0 + 512#64) .full (projNielsTableBytes ns) ∗
    ptsToUninit (ab 0 + 1912#64) 8 ∗ ptsToUninit (ab 0 + 2240#64) 16 ∗
    ptsTo oddAddr .discarded (affineNielsTableBytes oddNs) ∗
    ptsToUninit outPtr 160 ∗ ptsTo aPtr dqA aBytes ∗
    ptsTo ptPtr dqPt (ed51Bytes pt) ∗ ptsTo bPtr dqB bBytes
  refine VDec.IR.IRReaches.conseq (P' :=
      ⌜topIdx < 256 ∧ Proj51Valid r0
        (edAdd (edZSmul (nafEval (aNaf.drop (topIdx + 1))) P)
               (edZSmul (nafEval (bNaf.drop (topIdx + 1))) edBasepoint))⌝ ∗
      ptsTo (ab 0 + 1792#64) .full (proj51Bytes r0) ∗
      ptsToUninit (ab 0 + 1920#64) 160 ∗ ptsToUninit (ab 0 + 2080#64) 160 ∗ R_const)
    (Entails.trans (by dsimp only [R_const]; sep_perm)
      (AtomSep.pure_sepConj_intro_left ⟨htop, hr0⟩ Entails.rfl)) ?_
  refine irReaches_nat_loop_tail (α := Nat × Proj51Point)
    (measure := Prod.fst)
    (argsOf := fun s => [.i64 (BitVec.ofNat 64 s.1), .i64 160#64, .i64 120#64, .i64 oddAddr, .i64 outPtr])
    (invOf := fun s =>
      ⌜s.1 < 256 ∧ Proj51Valid s.2
        (edAdd (edZSmul (nafEval (aNaf.drop (s.1 + 1))) P)
               (edZSmul (nafEval (bNaf.drop (s.1 + 1))) edBasepoint))⌝ ∗
      ptsTo (ab 0 + 1792#64) .full (proj51Bytes s.2) ∗
      ptsToUninit (ab 0 + 1920#64) 160 ∗ ptsToUninit (ab 0 + 2080#64) 160 ∗ R_const)
    ?_ (topIdx, r0)
  rintro ⟨idx, rPt⟩ ih
  apply VDec.IR.IRReaches.pure_left; rintro ⟨hidx, hrPt⟩
  dsimp only at hidx hrPt
  have ⟨hns_len, hns_at⟩ : ns.length = 8 ∧
      ∀ j < 8, ProjNiels51Valid (ns.getD j fe51ProjNielsZero) (edSmul (2 * j + 1) P) := by
    unfold ProjNielsNafTable8 at hns; exact hns
  have ⟨hodd_len, hodd_at⟩ : oddNs.length = 64 ∧
      ∀ j < 64, AffineNiels51Valid (oddNs.getD j fe51AffineNielsZero) (edSmul (2 * j + 1) edBasepoint) := by
    unfold AffineNielsNafTable64 at hodd; exact hodd
  have hodd_bnd' : oddAddr.toNat + 7680 ≤ 2 ^ 64 := hodd_bnd
  have hns_bnd : (ab 0 + 512#64).toNat + 1280 ≤ 2 ^ 64 := ab_slot_bnd hab (off := 512) (sz := 1280) (by decide)
  let zA := nafEval (aNaf.drop (idx + 1))
  let zB := nafEval (bNaf.drop (idx + 1))
  let dA := aNaf.getD idx 0#8
  let dB := bNaf.getD idx 0#8
  have hdA_eq : aNaf[idx]'(by omega) = dA := by
    simp [dA, List.getElem?_eq_getElem (by omega : idx < aNaf.length)]
  have hdB_eq : bNaf[idx]'(by omega) = dB := by
    simp [dB, List.getElem?_eq_getElem (by omega : idx < bNaf.length)]
  have hdA_val : ValidNafDigit 16 dA := haNaf_val idx hidx
  have hdB_val : ValidNafDigit 128 dB := hbNaf_val idx hidx
  have hdropA : nafEval (aNaf.drop idx) = dA.toInt + 2 * zA := nafEval_drop_step aNaf idx (by omega)
  have hdropB : nafEval (bNaf.drop idx) = dB.toInt + 2 * zB := nafEval_drop_step bNaf idx (by omega)
  -- Shared continuation from BLK 34 (`as_projective` + 120B copy + loop back or BLK 36 epilogue)
  have hblk34 : ∀ comp : Completed51Point,
      Completed51Valid comp (edAdd (edZSmul (nafEval (aNaf.drop idx)) P) (edZSmul (nafEval (bNaf.drop idx)) edBasepoint)) →
      VDec.IR.IRReaches edwardsVartimeDoubleMulIR (vtCallees pl) ab
        (fun rv => VDec.Lift.abiCallPostSret spec args 0 rv ∗ ptsToUninit (ab 0) 2256 ∗ emp)
        34 [.i64 (BitVec.ofNat 64 idx), .i64 outPtr, .i64 160#64, .i64 120#64, .i64 oddAddr]
        (ptsTo (ab 0 + 1792#64) .full (proj51Bytes rPt) ∗
         ptsTo (ab 0 + 1920#64) .full (completed51Bytes comp) ∗
         ptsToUninit (ab 0 + 2080#64) 160 ∗ R_const)
        (VDec.Lift.abiCallPostSret spec args 0) := by
    intro comp hcomp
    obtain ⟨hcX, hcY, hcZ, hcT⟩ := completed51Valid_wide hcomp
    ir_enter
    refine VDec.IR.wpOps.conseq (by
      rw [ptsTo_completed51Bytes_4 (ab 0 + 1920#64) .full comp, ptsToUninit_160_4x40 (ab 0 + 2080#64)]
      simp only [BitVec.add_assoc, BitVec.reduceAdd]; sep_perm) ?_
    ir_steps_q
    apply wpOps_call_mul hcX hcT (ab_slot_bnd hab (off := 2080) (by decide))
      (ab_slot_bnd hab (off := 1920) (by decide)) (ab_slot_bnd hab (off := 2040) (by decide))
      (hargs := rfl) (hent := by sep_frame; exact Entails.rfl)
    intro Xr hXrt hXrfp; ir_steps_q
    apply wpOps_call_mul hcY hcZ (ab_slot_bnd hab (off := 2120) (by decide))
      (ab_slot_bnd hab (off := 1960) (by decide)) (ab_slot_bnd hab (off := 2000) (by decide))
      (hargs := rfl) (hent := by sep_frame; exact Entails.rfl)
    intro Yr hYrt hYrfp; ir_steps_q
    apply wpOps_call_mul hcZ hcT (ab_slot_bnd hab (off := 2160) (by decide))
      (ab_slot_bnd hab (off := 2000) (by decide)) (ab_slot_bnd hab (off := 2040) (by decide))
      (hargs := rfl) (hent := by sep_frame; exact Entails.rfl)
    intro Zr hZrt hZrfp
    let nextR : Proj51Point := ⟨Xr, Yr, Zr⟩
    have hnextR : Proj51Valid nextR
        (edAdd (edZSmul (nafEval (aNaf.drop idx)) P) (edZSmul (nafEval (bNaf.drop idx)) edBasepoint)) :=
      completed51_as_proj51_valid hcomp hXrt hXrfp hYrt hYrfp hZrt hZrfp
    have hjoin_next :
        (ptsTo (ab 0 + 2080#64) .full (fe51Bytes Xr) ∗ ptsTo (ab 0 + 2120#64) .full (fe51Bytes Yr) ∗
         ptsTo (ab 0 + 2160#64) .full (fe51Bytes Zr)) =
        ptsTo (ab 0 + 2080#64) .full (proj51Bytes nextR) := by
      rw [ptsTo_proj51Bytes_3 (ab 0 + 2080#64) .full nextR]; simp only [BitVec.add_assoc, BitVec.reduceAdd]; rfl
    refine VDec.IR.wpOps_bupd (Q :=
      ptsToUninit (ab 0 + 1792#64) 120 ∗ ptsToUninit (ab 0 + 1920#64) 160 ∗
      ptsTo (ab 0 + 2080#64) .full (proj51Bytes nextR) ∗ ptsToUninit (ab 0 + 2200#64) 40 ∗ R_const)
      (by
        rw [← hjoin_next, ptsToUninit_160_4x40 (ab 0 + 1920#64)]
        simp only [BitVec.add_assoc, BitVec.reduceAdd]
        sep_frame <;> simp [length_fe51Bytes, length_proj51Bytes]) ?_
    conv =>
      arg 5
      rw [ptsTo_proj51_7u128_u64 (ab 0 + 2080#64) .full nextR, ptsToUninit_120_7x16_8 (ab 0 + 1792#64)]
      simp only [BitVec.add_assoc, BitVec.reduceAdd]
    ir_steps_q
    have h2080_split :
        ptsToUninit (ab 0 + 2080#64) 160 =
        ptsToUninit (ab 0 + 2080#64) 120 ∗ ptsToUninit (ab 0 + 2080#64 + 120#64) 40 := by
      rw [show (160 : Nat) = 120 + 40 from rfl]
      exact ptsToUninit_add (by omega)
    refine EdwardsTablesFromBase.irReaches_condBr_bupd (Q :=
      ptsTo (ab 0 + 1792#64) .full (proj51Bytes nextR) ∗
      ptsToUninit (ab 0 + 1920#64) 160 ∗ ptsToUninit (ab 0 + 2080#64) 160 ∗ R_const)
      (by
        rw [ptsTo_proj51_7u128_u64 (ab 0 + 1792#64) .full nextR, h2080_split,
            ptsToUninit_120_7x16_8 (ab 0 + 2080#64)]
        simp only [BitVec.add_assoc, BitVec.reduceAdd]
        sep_frame) ?_ ?_
    · -- Taken (`idx = 0`) → BLK 36 (`nextR.as_extended()` into `outPtr` + `ret []`)
      intro h0_b
      have hidx0 : idx = 0 := by
        have ht := congrArg BitVec.toNat (by simpa using h0_b : BitVec.ofNat 64 idx = 0#64)
        rw [BitVec.toNat_ofNat, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)] at ht; exact ht
      have hfinal : Proj51Valid nextR
          (edAdd (edSmul (leBytesToNat aBytes) P) (edSmul (leBytesToNat bBytes) edBasepoint)) := by
        rw [hidx0] at hnextR
        simpa [haNaf_eval, hbNaf_eval, edZSmul_eq_edSmul (by omega : leBytesToNat aBytes < 2 ^ 256) honP,
               edZSmul_eq_edSmul (by omega : leBytesToNat bBytes < 2 ^ 256) edOnCurve_edBasepoint] using hnextR
      have ⟨hXt, hYt, hZt⟩ : Fe51Tight nextR.X ∧ Fe51Tight nextR.Y ∧ Fe51Tight nextR.Z := by
        unfold Proj51Valid at hfinal; exact hfinal.1
      have hXw := hXt.toWide; have hYw := hYt.toWide; have hZw := hZt.toWide
      have ho40 : (outPtr + 40#64).toNat + 40 ≤ 2 ^ 64 := by
        have := outPtr.isLt; rw [BitVec.toNat_add, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]; omega
      have ho80 : (outPtr + 80#64).toNat + 40 ≤ 2 ^ 64 := by
        have := outPtr.isLt; rw [BitVec.toNat_add, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]; omega
      have ho120 : (outPtr + 120#64).toNat + 40 ≤ 2 ^ 64 := by
        have := outPtr.isLt; rw [BitVec.toNat_add, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]; omega
      ir_enter
      refine VDec.IR.wpOps.conseq (by
        dsimp only [R_const]
        rw [ptsTo_proj51Bytes_3 (ab 0 + 1792#64) .full nextR, ptsToUninit_160_4x40 outPtr]
        simp only [BitVec.add_assoc, BitVec.reduceAdd]; sep_perm) ?_
      ir_steps_q
      apply wpOps_call_mul (dst := outPtr) hXw hZw (by omega)
        (ab_slot_bnd hab (off := 1792) (by decide)) (ab_slot_bnd hab (off := 1872) (by decide))
        (hargs := by simp [VDec.IR.envGetList, VDec.IR.envGet])
        (hent := by sep_frame; exact Entails.rfl)
      intro Xo hXot hXofp; ir_steps_q
      apply wpOps_call_mul (dst := outPtr + 40#64) hYw hZw ho40
        (ab_slot_bnd hab (off := 1832) (by decide)) (ab_slot_bnd hab (off := 1872) (by decide))
        (hargs := by simp [VDec.IR.envGetList, VDec.IR.envGet])
        (hent := by sep_frame; exact Entails.rfl)
      intro Yo hYot hYofp; ir_steps_q
      apply wpOps_call_pow2k (dst := outPtr + 80#64) (k := 1) (by decide) (by decide) hZw ho80
        (ab_slot_bnd hab (off := 1872) (by decide))
        (hargs := by simp [VDec.IR.envGetList, VDec.IR.envGet])
        (hent := by sep_frame; exact Entails.rfl)
      intro Zo hZot hZofp; ir_steps_q
      apply wpOps_call_mul (dst := outPtr + 120#64) hXw hYw ho120
        (ab_slot_bnd hab (off := 1792) (by decide)) (ab_slot_bnd hab (off := 1832) (by decide))
        (hargs := by simp [VDec.IR.envGetList, VDec.IR.envGet])
        (hent := by sep_frame; exact Entails.rfl)
      intro To hTot hTofp
      let outPt : Ed51Point := ⟨Xo, Yo, Zo, To⟩
      have hout_val : Ed51Valid outPt
          (edAdd (edSmul (leBytesToNat aBytes) P) (edSmul (leBytesToNat bBytes) edBasepoint)) :=
        proj51_as_ed51_valid hfinal hXot hXofp hYot hYofp hZot hZofp hTot hTofp
      have hout_eq :
          (ptsTo outPtr .full (fe51Bytes Xo) ∗ ptsTo (outPtr + 40#64) .full (fe51Bytes Yo) ∗
           ptsTo (outPtr + 80#64) .full (fe51Bytes Zo) ∗ ptsTo (outPtr + 120#64) .full (fe51Bytes To)) =
          ptsTo outPtr .full (ed51Bytes outPt) := by
        rw [ptsTo_ed51Bytes_4 outPtr .full outPt]
      have h2256 :
          ptsToUninit (ab 0) 2256 =
            (ptsToUninit (ab 0) 256 ∗ ptsToUninit (ab 0 + 256#64) 256 ∗
             ptsToUninit (ab 0 + 512#64) 1280 ∗ ptsToUninit (ab 0 + 1792#64) 120 ∗
             ptsToUninit (ab 0 + 1912#64) 8 ∗ ptsToUninit (ab 0 + 1920#64) 160 ∗
             ptsToUninit (ab 0 + 2080#64) 160 ∗ ptsToUninit (ab 0 + 2240#64) 16) := by
        rw [show (2256 : Nat) = 256 + (256 + (1280 + (120 + (8 + (160 + (160 + 16)))))) from rfl]
        iterate 7 (rw [ptsToUninit_add (by omega)])
        simp only [BitVec.add_assoc, BitVec.reduceAdd]
      refine VDec.IR.wpOps_bupd (Q :=
        ptsToUninit (ab 0) 2256 ∗ ptsTo outPtr .full (ed51Bytes outPt) ∗
        ptsTo aPtr dqA aBytes ∗ ptsTo ptPtr dqPt (ed51Bytes pt) ∗ ptsTo bPtr dqB bBytes)
        (by
          refine Entails.trans (Q :=
            (ptsTo (ab 0) .full aNaf ∗ ptsTo (ab 0 + 256#64) .full bNaf ∗
             ptsTo (ab 0 + 512#64) .full (projNielsTableBytes ns) ∗
             ptsTo (ab 0 + 1792#64) .full (fe51Bytes nextR.X) ∗
             ptsTo (ab 0 + 1832#64) .full (fe51Bytes nextR.Y) ∗
             ptsTo (ab 0 + 1872#64) .full (fe51Bytes nextR.Z) ∗
             ptsToUninit (ab 0 + 1912#64) 8 ∗ ptsToUninit (ab 0 + 1920#64) 160 ∗
             ptsToUninit (ab 0 + 2080#64) 160 ∗ ptsToUninit (ab 0 + 2240#64) 16 ∗
             ptsTo outPtr .full (ed51Bytes outPt) ∗ ptsTo aPtr dqA aBytes ∗
             ptsTo ptPtr dqPt (ed51Bytes pt) ∗ ptsTo bPtr dqB bBytes))
            (by rw [← hout_eq]; sep_cancel) ?_
          rw [h2256, ptsToUninit_120_3x40 (ab 0 + 1792#64)]
          simp only [BitVec.add_assoc, BitVec.reduceAdd]
          sep_frame <;> first
            | exact haNaf_len | exact hbNaf_len
            | exact length_projNielsNaf8 hns | exact length_fe51Bytes _) ?_
      apply VDec.IR.wpOps_nil_ret_intro; ir_abi_simp
      dsimp only [spec, AbiSpec.withPersCtx, edwardsVartimeDoubleScalarMulSpec]
      have hex : ptsTo outPtr .full (ed51Bytes outPt) ⊢
          sepExists fun out : Ed51Point =>
            ⌜Ed51Valid out (edAdd (edSmul (leBytesToNat aBytes) P) (edSmul (leBytesToNat bBytes) edBasepoint))⌝ ∗
            ptsTo outPtr .full (ed51Bytes out) :=
        Entails.trans (AtomSep.pure_sepConj_intro_left hout_val Entails.rfl)
          (AtomSep.sepExists_intro (fun out : Ed51Point =>
            ⌜Ed51Valid out (edAdd (edSmul (leBytesToNat aBytes) P) (edSmul (leBytesToNat bBytes) edBasepoint))⌝ ∗
            ptsTo outPtr .full (ed51Bytes out)) outPt)
      exact Entails.trans (by sep_perm) (Entails.trans (sepConj_mono_left _ hex) (by sep_perm))
    · -- Not taken (`0 < idx`) → BLK 35 → BLK 21 (`idx - 1`)
      intro hnz
      have hidx_pos : 0 < idx := by
        cases idx with
        | zero => exact absurd hnz (by decide)
        | succ _ => omega
      ir_enter; ir_steps_q
      have hsub : BitVec.ofNat 64 idx - 1#64 = BitVec.ofNat 64 (idx - 1) := by
        apply BitVec.eq_of_toNat_eq; simp [BitVec.toNat_sub]; omega
      rw [hsub]
      refine VDec.IR.IRReaches.conseq ?_ (ih (idx - 1, nextR) (by dsimp; omega))
      exact AtomSep.pure_sepConj_intro_left ⟨by omega, by simpa [show idx - 1 + 1 = idx by omega] using hnextR⟩ Entails.rfl
  -- Shared continuation from BLK 29 (`dB ≠ 0`: add or sub `oddNs[j]` → BLK 34)
  have hblk29 : ∀ comp : Completed51Point, dB ≠ 0#8 →
      Completed51Valid comp (edAdd (edZSmul (nafEval (aNaf.drop idx)) P) (edZSmul (2 * zB) edBasepoint)) →
      VDec.IR.IRReaches edwardsVartimeDoubleMulIR (vtCallees pl) ab
        (fun rv => VDec.Lift.abiCallPostSret spec args 0 rv ∗ ptsToUninit (ab 0) 2256 ∗ emp)
        29 [.i64 ((signTag32 dB &&& 0xff#32).zeroExtend 64), .i64 (dB.signExtend 64),
            .i64 120#64, .i64 oddAddr, .i64 (BitVec.ofNat 64 idx), .i64 outPtr, .i64 160#64]
        (ptsTo (ab 0 + 1792#64) .full (proj51Bytes rPt) ∗
         ptsTo (ab 0 + 1920#64) .full (completed51Bytes comp) ∗
         ptsToUninit (ab 0 + 2080#64) 160 ∗ R_const)
        (VDec.Lift.abiCallPostSret spec args 0) := by
    intro comp hdB_ne hcomp
    obtain ⟨_, _, hdB_sign⟩ := signTag32_dispatch dB
    obtain ⟨hdB_pos_iff, hdB_neg_iff⟩ := hdB_sign hdB_ne
    ir_enter; ir_steps_q
    constructor
    · -- Taken (`dB < 0`) → BLK 32 (`as_extended`) → BLK 33 (`edSubAffineNiels`) → BLK 34
      intro hneg_b
      have hdB_neg : dB.toInt < 0 := hdB_neg_iff.1 hneg_b
      obtain ⟨hj_lt, hj_eq, hbit7, hj_off⟩ := naf8_neg_vdec dB hdB_val hdB_neg
      let j := (dB.toInt.natAbs - 1) / 2
      ir_enter
      apply wpOps_completed_to_ed hab hcomp (by sep_perm)
      intro ed hed; ir_steps_q
      constructor
      · intro hbad; rw [hbit7] at hbad; cases hbad
      · intro _; ir_enter; ir_steps_q
        have hsplit := ptsTo_flatMap_split_at oddAddr .discarded oddNs affineNiels51Bytes fe51AffineNielsZero 120 j
          (fun _ _ => length_affineNiels51Bytes _) (by rw [hodd_len]; exact hj_lt) (by rw [hodd_len]; omega)
        have hsub_bnd : (oddAddr + BitVec.ofNat 64 (j * 120)).toNat + 120 ≤ 2 ^ 64 := by
          have := oddAddr.isLt
          have hj120 : j * 120 < 2 ^ 64 := by dsimp only [j]; omega
          rw [BitVec.toNat_add, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hj120,
              Nat.mod_eq_of_lt (by dsimp only [j]; omega)]; dsimp only [j]; omega
        apply wpOps_call_edOp (symIdx := 7)
          (spec := edSubAffineNielsSpec (ab 0 + 1920#64) (ab 0 + 2080#64) (oddAddr + BitVec.ofNat 64 (j * 120))
            .full .discarded ed (oddNs.getD j fe51AffineNielsZero)
            (edAdd (edZSmul (nafEval (aNaf.drop idx)) P) (edZSmul (2 * zB) edBasepoint))
            (edSmul (2 * j + 1) edBasepoint))
          ⟨ab 0 + 1920#64, ab 0 + 2080#64, oddAddr + BitVec.ofNat 64 (j * 120), .full, .discarded,
            ed, oddNs.getD j fe51AffineNielsZero, _, _, rfl⟩
          (fun _ h8 h0 h1 => AtomSep.pure_sepConj_intro_left
            ⟨h8, h0, h1, hed, hodd_at j hj_lt, ab_slot_bnd hab (off := 1920) (by decide),
             ab_slot_bnd hab (off := 2080) (by decide), hsub_bnd⟩ Entails.rfl)
          (fun _ _ => Entails.rfl)
          (by simp only [VDec.IR.envGetList, VDec.IR.envGet, BitVec.add_comm oddAddr, hj_off]; rfl)
          (by dsimp only [R_const]; unfold affineNielsTableBytes; rw [hsplit]; sep_perm)
        intro c' hc'
        have hc'' : Completed51Valid c'
            (edAdd (edZSmul (nafEval (aNaf.drop idx)) P) (edZSmul (nafEval (bNaf.drop idx)) edBasepoint)) := by
          rw [hdropB, ← straus_b_neg _ _ j dB honP (by omega) hj_eq]; exact hc'
        refine VDec.IR.wpOps_bupd (Q :=
          ptsTo (ab 0 + 1792#64) .full (proj51Bytes rPt) ∗
          ptsTo (ab 0 + 1920#64) .full (completed51Bytes c') ∗
          ptsToUninit (ab 0 + 2080#64) 160 ∗ R_const)
          (by
            dsimp only [R_const]; unfold affineNielsTableBytes; rw [hsplit]
            sep_frame <;> simp [length_ed51Bytes]) ?_
        ir_steps_q; exact hblk34 c' hc''
    · -- Not taken (`0 < dB`) → BLK 30 (`as_extended`) → BLK 31 (`edAddAffineNiels`) → BLK 34
      intro hpos_b
      have hdB_pos : 0 < dB.toInt := hdB_pos_iff.1 hpos_b
      obtain ⟨hj_lt, hj_eq, hbit31, hj_off⟩ := naf8_pos_vdec dB hdB_val hdB_pos
      let j := (dB.toInt.natAbs - 1) / 2
      ir_enter
      apply wpOps_completed_to_ed hab hcomp (by sep_perm)
      intro ed hed; ir_steps_q
      constructor
      · intro hbad; rw [hbit31] at hbad; cases hbad
      · intro _; ir_enter; ir_steps_q
        have hsplit := ptsTo_flatMap_split_at oddAddr .discarded oddNs affineNiels51Bytes fe51AffineNielsZero 120 j
          (fun _ _ => length_affineNiels51Bytes _) (by rw [hodd_len]; exact hj_lt) (by rw [hodd_len]; omega)
        have hsub_bnd : (oddAddr + BitVec.ofNat 64 (j * 120)).toNat + 120 ≤ 2 ^ 64 := by
          have := oddAddr.isLt
          have hj120 : j * 120 < 2 ^ 64 := by dsimp only [j]; omega
          rw [BitVec.toNat_add, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hj120,
              Nat.mod_eq_of_lt (by dsimp only [j]; omega)]; dsimp only [j]; omega
        apply wpOps_call_edOp (symIdx := 6)
          (spec := edAddAffineNielsSpec (ab 0 + 1920#64) (ab 0 + 2080#64) (oddAddr + BitVec.ofNat 64 (j * 120))
            .full .discarded ed (oddNs.getD j fe51AffineNielsZero)
            (edAdd (edZSmul (nafEval (aNaf.drop idx)) P) (edZSmul (2 * zB) edBasepoint))
            (edSmul (2 * j + 1) edBasepoint))
          ⟨ab 0 + 1920#64, ab 0 + 2080#64, oddAddr + BitVec.ofNat 64 (j * 120), .full, .discarded,
            ed, oddNs.getD j fe51AffineNielsZero, _, _, rfl⟩
          (fun _ h8 h0 h1 => AtomSep.pure_sepConj_intro_left
            ⟨h8, h0, h1, hed, hodd_at j hj_lt, ab_slot_bnd hab (off := 1920) (by decide),
             ab_slot_bnd hab (off := 2080) (by decide), hsub_bnd⟩ Entails.rfl)
          (fun _ _ => Entails.rfl)
          (by simp only [VDec.IR.envGetList, VDec.IR.envGet, BitVec.add_comm oddAddr, hj_off]; rfl)
          (by dsimp only [R_const]; unfold affineNielsTableBytes; rw [hsplit]; sep_perm)
        intro c' hc'
        have hc'' : Completed51Valid c'
            (edAdd (edZSmul (nafEval (aNaf.drop idx)) P) (edZSmul (nafEval (bNaf.drop idx)) edBasepoint)) := by
          rw [hdropB, ← straus_b_pos _ _ j dB honP (by omega) hj_eq]; exact hc'
        refine VDec.IR.wpOps_bupd (Q :=
          ptsTo (ab 0 + 1792#64) .full (proj51Bytes rPt) ∗
          ptsTo (ab 0 + 1920#64) .full (completed51Bytes c') ∗
          ptsToUninit (ab 0 + 2080#64) 160 ∗ R_const)
          (by
            dsimp only [R_const]; unfold affineNielsTableBytes; rw [hsplit]
            sep_frame <;> simp [length_ed51Bytes]) ?_
        ir_steps_q; exact hblk34 c' hc''
  -- Shared continuation from BLK 25 (load `bNaf[idx]`, dispatch `dB ≠ 0` → BLK 29 else BLK 26 → BLK 34)
  have hblk25 : ∀ comp : Completed51Point,
      Completed51Valid comp (edAdd (edZSmul (nafEval (aNaf.drop idx)) P) (edZSmul (2 * zB) edBasepoint)) →
      VDec.IR.IRReaches edwardsVartimeDoubleMulIR (vtCallees pl) ab
        (fun rv => VDec.Lift.abiCallPostSret spec args 0 rv ∗ ptsToUninit (ab 0) 2256 ∗ emp)
        25 [.i64 (BitVec.ofNat 64 idx), .i64 120#64, .i64 oddAddr, .i64 outPtr, .i64 160#64]
        (ptsTo (ab 0 + 1792#64) .full (proj51Bytes rPt) ∗
         ptsTo (ab 0 + 1920#64) .full (completed51Bytes comp) ∗
         ptsToUninit (ab 0 + 2080#64) 160 ∗ R_const)
        (VDec.Lift.abiCallPostSret spec args 0) := by
    intro comp hcomp
    obtain ⟨_, hdB_ne_iff, _⟩ := signTag32_dispatch dB
    ir_enter; ir_pure
    apply VDec.IR.wpOps_load8_s64_byte (base := ab 0 + 256#64) (dq := .full) (off := idx) (fullBs := bNaf)
      (by dsimp only [R_const]; sep_perm) (by simp [VDec.IR.envGet]) (by omega)
    rw [hdB_eq]; ir_steps_q
    change (Arm64.ConditionHolds .NE (AtomSep.logicalPState (signTag32 dB &&& 0xff#32)) = true → _) ∧
           (Arm64.ConditionHolds .NE (AtomSep.logicalPState (signTag32 dB &&& 0xff#32)) = false → _)
    constructor
    · intro hne
      exact VDec.IR.IRReaches.conseq (by dsimp only [R_const]; sep_perm)
        (hblk29 comp (hdB_ne_iff.1 hne) hcomp)
    · intro hne_f
      have hdB0 : dB = 0#8 := by
        by_cases h0 : dB = 0#8
        · exact h0
        · exact absurd (hdB_ne_iff.2 h0) (by rw [hne_f]; decide)
      have hcomp' : Completed51Valid comp
          (edAdd (edZSmul (nafEval (aNaf.drop idx)) P) (edZSmul (nafEval (bNaf.drop idx)) edBasepoint)) := by
        rw [hdropB, hdB0]; simpa using hcomp
      ir_enter; ir_steps_q
      exact VDec.IR.IRReaches.conseq (by dsimp only [R_const]; sep_perm) (hblk34 comp hcomp')
  -- Start of BLK 21: `c0 = ProjectivePoint::double(rPt)`, load `aNaf[idx]`, dispatch `dA`
  ir_enter; ir_steps_q
  apply wpOps_call_double hrPt (ab_slot_bnd hab (off := 1920) (by decide))
    (ab_slot_bnd hab (off := 1792) (by decide)) (hargs := rfl) (hent := by sep_frame; exact Entails.rfl)
  intro c0 hc0
  have hc0' : Completed51Valid c0 (edAdd (edZSmul (2 * zA) P) (edZSmul (2 * zB) edBasepoint)) := by
    rw [← straus_double_eq zA zB honP]; exact hc0
  ir_pure
  apply VDec.IR.wpOps_load8_s64_byte (base := ab 0) (dq := .full) (off := idx) (fullBs := aNaf)
    (by dsimp only [R_const]; sep_perm) (by simp [VDec.IR.envGet]) (by omega)
  rw [hdA_eq]; ir_steps_q
  obtain ⟨hdA_eq_iff, _, hdA_sign⟩ := signTag32_dispatch dA
  change (Arm64.ConditionHolds .EQ (AtomSep.logicalPState (signTag32 dA &&& 0xff#32)) = true → _) ∧
         (Arm64.ConditionHolds .EQ (AtomSep.logicalPState (signTag32 dA &&& 0xff#32)) = false → _)
  constructor
  · -- Taken (`dA = 0`) → BLK 25
    intro heq_b
    have hdA0 : dA = 0#8 := hdA_eq_iff.1 heq_b
    have hc0_a : Completed51Valid c0 (edAdd (edZSmul (nafEval (aNaf.drop idx)) P) (edZSmul (2 * zB) edBasepoint)) := by
      rw [hdropA, hdA0]; simpa using hc0'
    exact VDec.IR.IRReaches.conseq (by dsimp only [R_const]; sep_perm) (hblk25 c0 hc0_a)
  · -- Not taken (`dA ≠ 0`) → BLK 22
    intro heq_f
    have hdA_ne : dA ≠ 0#8 := fun h0 => absurd (hdA_eq_iff.2 h0) (by rw [heq_f]; decide)
    obtain ⟨hdA_pos_iff, hdA_neg_iff⟩ := hdA_sign hdA_ne
    ir_enter; ir_steps_q
    constructor
    · -- Taken (`dA < 0`) → BLK 27 (`as_extended`) → BLK 28 (`edSubProjNiels` + load `bNaf[idx]`)
      intro hneg_b
      have hdA_neg : dA.toInt < 0 := hdA_neg_iff.1 hneg_b
      obtain ⟨hj_lt, hj_eq, hcs_f, hj_off⟩ := naf5_neg_vdec dA hdA_val hdA_neg
      let j := (dA.toInt.natAbs - 1) / 2
      ir_enter
      apply wpOps_completed_to_ed hab hc0' (by sep_perm)
      intro ed hed; ir_steps_q
      constructor
      · intro hbad; rw [hcs_f] at hbad; cases hbad
      · intro _; ir_enter; ir_steps_q
        have hsplit := ptsTo_flatMap_split_at (ab 0 + 512#64) .full ns projNiels51Bytes fe51ProjNielsZero 160 j
          (fun _ _ => length_projNiels51Bytes _) (by rw [hns_len]; exact hj_lt) (by rw [hns_len]; omega)
        have hsub_bnd : ((ab 0 + 512#64) + BitVec.ofNat 64 (j * 160)).toNat + 160 ≤ 2 ^ 64 := by
          rw [BitVec.add_assoc, show (512#64 : BitVec 64) + BitVec.ofNat 64 (j * 160) =
            BitVec.ofNat 64 (512 + j * 160) by apply BitVec.eq_of_toNat_eq; simp [Nat.add_mod]]
          exact ab_slot_bnd hab (off := 512 + j * 160) (sz := 160) (by omega)
        apply wpOps_call_edOp (symIdx := 5)
          (spec := edSubProjNielsSpec (ab 0 + 1920#64) (ab 0 + 2080#64) ((ab 0 + 512#64) + BitVec.ofNat 64 (j * 160))
            .full .full ed (ns.getD j fe51ProjNielsZero)
            (edAdd (edZSmul (2 * zA) P) (edZSmul (2 * zB) edBasepoint))
            (edSmul (2 * j + 1) P))
          ⟨ab 0 + 1920#64, ab 0 + 2080#64, (ab 0 + 512#64) + BitVec.ofNat 64 (j * 160), .full, .full,
            ed, ns.getD j fe51ProjNielsZero, _, _, rfl⟩
          (fun _ h8 h0 h1 => AtomSep.pure_sepConj_intro_left
            ⟨h8, h0, h1, hed, hns_at j hj_lt, ab_slot_bnd hab (off := 1920) (by decide),
             ab_slot_bnd hab (off := 2080) (by decide), hsub_bnd⟩ Entails.rfl)
          (fun _ _ => Entails.rfl)
          (by dsimp only [VDec.IR.envGetList, VDec.IR.envGet]; rw [hj_off])
          (by unfold projNielsTableBytes; rw [hsplit]; sep_perm)
        intro c1 hc1
        have hc1' : Completed51Valid c1
            (edAdd (edZSmul (nafEval (aNaf.drop idx)) P) (edZSmul (2 * zB) edBasepoint)) := by
          rw [hdropA, ← straus_a_neg _ _ j dA honP (by omega) hj_eq]; exact hc1
        refine VDec.IR.wpOps_bupd (Q :=
          ptsTo (ab 0 + 1792#64) .full (proj51Bytes rPt) ∗
          ptsTo (ab 0 + 1920#64) .full (completed51Bytes c1) ∗
          ptsToUninit (ab 0 + 2080#64) 160 ∗ R_const)
          (by
            dsimp only [R_const]; unfold projNielsTableBytes; rw [hsplit]
            sep_frame <;> simp [length_ed51Bytes]) ?_
        ir_pure
        apply VDec.IR.wpOps_load8_s64_byte (base := ab 0 + 256#64) (dq := .full) (off := idx) (fullBs := bNaf)
          (by dsimp only [R_const]; sep_perm) (by simp [VDec.IR.envGet]) (by omega)
        rw [hdB_eq]; ir_steps_q
        obtain ⟨hdB_eq_iff, _, _⟩ := signTag32_dispatch dB
        change (Arm64.ConditionHolds .EQ (AtomSep.logicalPState (signTag32 dB &&& 0xff#32)) = true → _) ∧
               (Arm64.ConditionHolds .EQ (AtomSep.logicalPState (signTag32 dB &&& 0xff#32)) = false → _)
        constructor
        · intro hb0_b
          have hdB0 : dB = 0#8 := hdB_eq_iff.1 hb0_b
          have hc1'' : Completed51Valid c1
              (edAdd (edZSmul (nafEval (aNaf.drop idx)) P) (edZSmul (nafEval (bNaf.drop idx)) edBasepoint)) := by
            rw [hdropB, hdB0]; simpa using hc1'
          exact VDec.IR.IRReaches.conseq (by dsimp only [R_const]; sep_perm) (hblk34 c1 hc1'')
        · intro hb0_f
          have hdB_ne : dB ≠ 0#8 := fun h0 => absurd (hdB_eq_iff.2 h0) (by rw [hb0_f]; decide)
          exact VDec.IR.IRReaches.conseq (by dsimp only [R_const]; sep_perm) (hblk29 c1 hdB_ne hc1')
    · -- Not taken (`0 < dA`) → BLK 23 (`as_extended`) → BLK 24 (`edAddProjNiels`) → BLK 25
      intro hpos_b
      have hdA_pos : 0 < dA.toInt := hdA_pos_iff.1 hpos_b
      obtain ⟨hj_lt, hj_eq, hcs_f, hj_off⟩ := naf5_pos_vdec dA hdA_val hdA_pos
      let j := (dA.toInt.natAbs - 1) / 2
      ir_enter
      apply wpOps_completed_to_ed hab hc0' (by sep_perm)
      intro ed hed; ir_steps_q
      constructor
      · intro hbad; rw [hcs_f] at hbad; cases hbad
      · intro _; ir_enter; ir_steps_q
        have hsplit := ptsTo_flatMap_split_at (ab 0 + 512#64) .full ns projNiels51Bytes fe51ProjNielsZero 160 j
          (fun _ _ => length_projNiels51Bytes _) (by rw [hns_len]; exact hj_lt) (by rw [hns_len]; omega)
        have hsub_bnd : ((ab 0 + 512#64) + BitVec.ofNat 64 (j * 160)).toNat + 160 ≤ 2 ^ 64 := by
          rw [BitVec.add_assoc, show (512#64 : BitVec 64) + BitVec.ofNat 64 (j * 160) =
            BitVec.ofNat 64 (512 + j * 160) by apply BitVec.eq_of_toNat_eq; simp [Nat.add_mod]]
          exact ab_slot_bnd hab (off := 512 + j * 160) (sz := 160) (by omega)
        apply wpOps_call_edOp (symIdx := 4)
          (spec := edAddProjNielsSpec (ab 0 + 1920#64) (ab 0 + 2080#64) ((ab 0 + 512#64) + BitVec.ofNat 64 (j * 160))
            .full .full ed (ns.getD j fe51ProjNielsZero)
            (edAdd (edZSmul (2 * zA) P) (edZSmul (2 * zB) edBasepoint))
            (edSmul (2 * j + 1) P))
          ⟨ab 0 + 1920#64, ab 0 + 2080#64, (ab 0 + 512#64) + BitVec.ofNat 64 (j * 160), .full, .full,
            ed, ns.getD j fe51ProjNielsZero, _, _, rfl⟩
          (fun _ h8 h0 h1 => AtomSep.pure_sepConj_intro_left
            ⟨h8, h0, h1, hed, hns_at j hj_lt, ab_slot_bnd hab (off := 1920) (by decide),
             ab_slot_bnd hab (off := 2080) (by decide), hsub_bnd⟩ Entails.rfl)
          (fun _ _ => Entails.rfl)
          (by dsimp only [VDec.IR.envGetList, VDec.IR.envGet]; rw [hj_off])
          (by unfold projNielsTableBytes; rw [hsplit]; sep_perm)
        intro c1 hc1
        have hc1' : Completed51Valid c1
            (edAdd (edZSmul (nafEval (aNaf.drop idx)) P) (edZSmul (2 * zB) edBasepoint)) := by
          rw [hdropA, ← straus_a_pos _ _ j dA honP (by omega) hj_eq]; exact hc1
        refine VDec.IR.wpOps_bupd (Q :=
          ptsTo (ab 0 + 1792#64) .full (proj51Bytes rPt) ∗
          ptsTo (ab 0 + 1920#64) .full (completed51Bytes c1) ∗
          ptsToUninit (ab 0 + 2080#64) 160 ∗ R_const)
          (by
            dsimp only [R_const]; unfold projNielsTableBytes; rw [hsplit]
            sep_frame <;> simp [length_ed51Bytes]) ?_
        ir_steps_q; exact hblk25 c1 hc1'

/-! ## 4. Top-Level `AbiCallOk` Theorem -/

set_option maxHeartbeats 1600000 in
/-- `0-sorry` `AbiCallOk` contract for `EdwardsPoint::vartime_double_scalar_mul_basepoint`. -/
theorem edwards_vartime_double_scalar_mul_atom_ok {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx]
    (outPtr aPtr ptPtr bPtr : BitVec 64) (dqA dqPt dqB : Dfrac)
    (aBytes : List (BitVec 8)) (pt : Ed51Point) (P : EdPoint) (bBytes : List (BitVec 8))
    (hcode : ctx ⊢ CodeAtomLoaded rNvMsw_NtCsk1SDsd9Puwl_16curve25519_dalek7edwardsNtB5_12EdwardsPoint35vartime_double_scalar_mul_basepointAtom pl)
    (hro_odd : ctx ⊢ RODataAtomLoaded lanon_77ec82538d828664b8f09b792e1c0ea0_36Atom pl)
    (hro_one : ctx ⊢ RODataAtomLoaded lanon_77ec82538d828664b8f09b792e1c0ea0_0Atom pl)
    (hOddTab : ∃ oddNs,
      affineNielsTableBytes oddNs = lanon_77ec82538d828664b8f09b792e1c0ea0_36Atom.bytes ∧
      AffineNielsNafTable64 oddNs edBasepoint)
    (hven : ∀ off ∈ vartimeCallOffsets,
      pl.veneerAt rNvMsw_NtCsk1SDsd9Puwl_16curve25519_dalek7edwardsNtB5_12EdwardsPoint35vartime_double_scalar_mul_basepointAtom.id off = none := by
      decide)
    (hnaf5_from : ∀ dst src dIn p Q,
      AbiCallOk onExit (pl.symAddr nafLookup5FromSym) ctx (nafLookup5FromSpec dst src dIn p Q))
    (hdouble : ∀ dst src dIn p Q,
      AbiCallOk onExit (pl.symAddr projDoubleSym) ctx (projDoubleSpec dst src dIn p Q))
    (hmul : ∀ dst pA pB dA dB a b,
      AbiCallOk onExit (pl.symAddr fe51MulSym) ctx (fe51MulSpec dst pA pB dA dB a b))
    (hpow2k : ∀ dst src dIn fe k,
      AbiCallOk onExit (pl.symAddr fe51Pow2kSym) ctx (fe51Pow2kSpec dst src dIn fe k))
    (hadd_proj : ∀ dst sPtr oPtr dS dO p n Q R,
      AbiCallOk onExit (pl.symAddr edAddProjNielsSym) ctx (edAddProjNielsSpec dst sPtr oPtr dS dO p n Q R))
    (hsub_proj : ∀ dst sPtr oPtr dS dO p n Q R,
      AbiCallOk onExit (pl.symAddr edSubProjNielsSym) ctx (edSubProjNielsSpec dst sPtr oPtr dS dO p n Q R))
    (hadd_aff : ∀ dst sPtr oPtr dS dO p n Q R,
      AbiCallOk onExit (pl.symAddr edAddAffineNielsSym) ctx (edAddAffineNielsSpec dst sPtr oPtr dS dO p n Q R))
    (hsub_aff : ∀ dst sPtr oPtr dS dO p n Q R,
      AbiCallOk onExit (pl.symAddr edSubAffineNielsSym) ctx (edSubAffineNielsSpec dst sPtr oPtr dS dO p n Q R)) :
    AbiCallOk onExit
      (pl.atomAddr rNvMsw_NtCsk1SDsd9Puwl_16curve25519_dalek7edwardsNtB5_12EdwardsPoint35vartime_double_scalar_mul_basepointAtom.id)
      ctx
      (edwardsVartimeDoubleScalarMulSpec outPtr aPtr ptPtr bPtr dqA dqPt dqB aBytes pt P bBytes) := by
  rcases hOddTab with ⟨oddNs, hodd_bytes, hodd_val⟩
  have hdup : ctx ⊢ ctx ∗
      (RODataAtomLoaded lanon_77ec82538d828664b8f09b792e1c0ea0_36Atom pl ∗
       RODataAtomLoaded lanon_77ec82538d828664b8f09b792e1c0ea0_0Atom pl) := by
    refine Entails.trans (Entails.of_eq (AtomSep.pers_dup ctx)) (sepConj_mono_right ctx ?_)
    exact Entails.trans (Entails.of_eq (AtomSep.pers_dup ctx)) (AtomSep.sepConj_mono hro_odd hro_one)
  refine AbiCallOk.mono_ctx hdup (AbiCallOk.absorb_pers_ctx ?_)
  have hcallees : VDec.Lift.CalleeAbiEnv onExit vtAtom pl ctx 2640
      edwardsVartimeDoubleMulMachCFG.symSigs (vtCallees pl) edwardsVartimeDoubleMulMachCFG.sretSyms :=
    VDec.Lift.calleeAbiEnv_ofList fun i _ h => by
      match i with
      | 0 =>
        cases h
        exact VDec.Lift.calleeEntryOk_abi_sret rfl
          (fun r hr hk htg => hven r.offset (vt_relocs_mem vt_sym_ne_panic.1 r hr hk htg))
          (fun _ ⟨dst, src, dIn, fe, k, hs⟩ =>
            ⟨_, hs, {}, by dsimp [fe51Pow2kSpec]; decide, hpow2k dst src dIn fe k⟩)
      | 1 =>
        cases h
        exact VDec.Lift.calleeEntryOk_abi_sret rfl
          (fun r hr hk htg => hven r.offset (vt_relocs_mem vt_sym_ne_panic.2.1 r hr hk htg))
          (fun _ ⟨dst, src, dIn, p, Q, hs⟩ =>
            ⟨_, hs, {}, by dsimp [projDoubleSpec]; decide, hdouble dst src dIn p Q⟩)
      | 2 =>
        cases h
        exact VDec.Lift.calleeEntryOk_abi_sret rfl
          (fun r hr hk htg => hven r.offset (vt_relocs_mem vt_sym_ne_panic.2.2.1 r hr hk htg))
          (fun _ ⟨dst, src, dIn, p, Q, hs⟩ =>
            ⟨_, hs, {}, by dsimp [nafLookup5FromSpec]; decide, hnaf5_from dst src dIn p Q⟩)
      | 3 =>
        cases h
        exact VDec.Lift.calleeEntryOk_abi_sret rfl
          (fun r hr hk htg => hven r.offset (vt_relocs_mem vt_sym_ne_panic.2.2.2.1 r hr hk htg))
          (fun _ ⟨dst, pA, pB, dA, dB, a, b, hs⟩ =>
            ⟨_, hs, {}, by dsimp [fe51MulSpec]; decide, hmul dst pA pB dA dB a b⟩)
      | 4 =>
        cases h
        exact VDec.Lift.calleeEntryOk_abi_sret rfl
          (fun r hr hk htg => hven r.offset (vt_relocs_mem vt_sym_ne_panic.2.2.2.2.1 r hr hk htg))
          (fun _ ⟨dst, sPtr, oPtr, dS, dO, p, n, Q, R, hs⟩ =>
            ⟨_, hs, {}, by dsimp [edAddProjNielsSpec]; decide, hadd_proj dst sPtr oPtr dS dO p n Q R⟩)
      | 5 =>
        cases h
        exact VDec.Lift.calleeEntryOk_abi_sret rfl
          (fun r hr hk htg => hven r.offset (vt_relocs_mem vt_sym_ne_panic.2.2.2.2.2.1 r hr hk htg))
          (fun _ ⟨dst, sPtr, oPtr, dS, dO, p, n, Q, R, hs⟩ =>
            ⟨_, hs, {}, by dsimp [edSubProjNielsSpec]; decide, hsub_proj dst sPtr oPtr dS dO p n Q R⟩)
      | 6 =>
        cases h
        exact VDec.Lift.calleeEntryOk_abi_sret rfl
          (fun r hr hk htg => hven r.offset (vt_relocs_mem vt_sym_ne_panic.2.2.2.2.2.2.1 r hr hk htg))
          (fun _ ⟨dst, sPtr, oPtr, dS, dO, p, n, Q, R, hs⟩ =>
            ⟨_, hs, {}, by dsimp [edAddAffineNielsSpec]; decide, hadd_aff dst sPtr oPtr dS dO p n Q R⟩)
      | 7 =>
        cases h
        exact VDec.Lift.calleeEntryOk_abi_sret rfl
          (fun r hr hk htg => hven r.offset (vt_relocs_mem vt_sym_ne_panic.2.2.2.2.2.2.2 r hr hk htg))
          (fun _ ⟨dst, sPtr, oPtr, dS, dO, p, n, Q, R, hs⟩ =>
            ⟨_, hs, {}, by dsimp [edSubAffineNielsSpec]; decide, hsub_aff dst sPtr oPtr dS dO p n Q R⟩)
      | 8 => cases h; exact VDec.Lift.calleeEntryOk_data
      | 9 => cases h; exact VDec.Lift.calleeEntryOk_data
      | _ + 10 => cases h
  refine VDec.Lift.liftFnAtom_abi_sret_sound
    vtAtom edwardsVartimeDoubleMulMachCFG
    { edwardsVartimeDoubleMulHints with layout := { edwardsVartimeDoubleMulHints.layout with maxCalleeStack := 2640 } }
    edwardsVartimeDoubleMulIR (vtCallees pl)
    (AbiSpec.withPersCtx
      (RODataAtomLoaded lanon_77ec82538d828664b8f09b792e1c0ea0_36Atom pl ∗
       RODataAtomLoaded lanon_77ec82538d828664b8f09b792e1c0ea0_0Atom pl)
      (edwardsVartimeDoubleScalarMulSpec outPtr aPtr ptPtr bPtr dqA dqPt dqB aBytes pt P bBytes))
    3 0 hcode
    (VDec.Lift.checkFnDecompiled_withMaxCalleeStack 2640 edwardsVartimeDoubleMul_decompiled)
    (VDec.Lift.allBlockIn64_withMaxCalleeStack 2640 edwardsVartimeDoubleMul_all64)
    rfl rfl rfl (by dsimp [AbiSpec.withPersCtx, edwardsVartimeDoubleScalarMulSpec]; decide) {} hcallees ?_
  apply irFnOk_abiSret3; intro ab a8 a0 a1 a2
  have halloc : VDec.IR.allocasUninit ab edwardsVartimeDoubleMulIR.allocas 0 = ptsToUninit (ab 0) 2256 ∗ emp := rfl
  dsimp only [AbiSpec.withPersCtx, edwardsVartimeDoubleScalarMulSpec]
  rw [halloc]
  refine VDec.IR.IRReaches.conseq (P' :=
      ⌜a8 = outPtr ∧ a0 = aPtr ∧ a1 = ptPtr ∧ a2 = bPtr ∧ Ed51Valid pt P ∧
        aBytes.length = 32 ∧ bBytes.length = 32 ∧ leBytesToNat aBytes < 2 ^ 255 ∧ leBytesToNat bBytes < 2 ^ 255 ∧
        outPtr.toNat + 160 ≤ 2 ^ 64 ∧ aPtr.toNat + 32 ≤ 2 ^ 64 ∧
        ptPtr.toNat + 160 ≤ 2 ^ 64 ∧ bPtr.toNat + 32 ≤ 2 ^ 64⌝ ∗
      RODataAtomLoaded lanon_77ec82538d828664b8f09b792e1c0ea0_36Atom pl ∗
      RODataAtomLoaded lanon_77ec82538d828664b8f09b792e1c0ea0_0Atom pl ∗
      ptsToUninit (ab 0) 2256 ∗ ptsToUninit outPtr 160 ∗
      ptsTo aPtr dqA aBytes ∗ ptsTo ptPtr dqPt (ed51Bytes pt) ∗ ptsTo bPtr dqB bBytes)
    (by sep_perm) ?_
  apply VDec.IR.IRReaches.pure_left
  rintro ⟨rfl, rfl, rfl, rfl, hpt, ha_len, hb_len, ha_lt, hb_lt, hout_bnd, _ha_bnd, hpt_bnd, _hb_bnd⟩
  have honP : edOnCurve P = true := ed51Valid_onCurve hpt
  let oneAddr := pl.atomAddr lanon_77ec82538d828664b8f09b792e1c0ea0_0Atom.id
  let oddAddr := pl.atomAddr lanon_77ec82538d828664b8f09b792e1c0ea0_36Atom.id
  refine VDec.IR.IRReaches.conseq (P' :=
      ⌜oddAddr.toNat + 7680 ≤ 2 ^ 64⌝ ∗ ⌜oneAddr.toNat + 40 ≤ 2 ^ 64⌝ ∗
      ptsToUninit (ab 0) 2256 ∗ ptsTo oddAddr .discarded (affineNielsTableBytes oddNs) ∗
      ptsTo oneAddr .discarded (fe51Bytes fe51One) ∗
      ptsToUninit a8 160 ∗ ptsTo a0 dqA aBytes ∗ ptsTo a1 dqPt (ed51Bytes pt) ∗ ptsTo a2 dqB bBytes)
    (Entails.trans (sepConj_mono_left _ (roData_oddTab_ent pl hodd_bytes hodd_val))
      (Entails.trans (by sep_perm)
        (Entails.trans (sepConj_mono_left _ (roData_fe51One_ent pl)) (by sep_perm)))) ?_
  apply VDec.IR.IRReaches.pure_left; intro hodd_bnd
  apply VDec.IR.IRReaches.pure_left; intro _hone_bnd
  refine VDec.IR.IRReaches.ptsToUninit_va_bound (len := 2256) (by decide) fun hab => ?_
  have h2256_init :
      ptsToUninit (ab 0) 2256 =
        (ptsToUninit (ab 0) 256 ∗ ptsToUninit (ab 0 + 256#64) 256 ∗
         ptsToUninit (ab 0 + 512#64) 32 ∗ ptsToUninit (ab 0 + 544#64) 8 ∗
         ptsToUninit (ab 0 + 552#64) 1240 ∗ ptsToUninit (ab 0 + 1792#64) 120 ∗
         ptsToUninit (ab 0 + 1912#64) 8 ∗ ptsToUninit (ab 0 + 1920#64) 160 ∗
         ptsToUninit (ab 0 + 2080#64) 160 ∗ ptsToUninit (ab 0 + 2240#64) 16) := by
    rw [show (2256 : Nat) = 256 + (256 + (32 + (8 + (1240 + (120 + (8 + (160 + (160 + 16)))))))) from rfl]
    iterate 9 (rw [ptsToUninit_add (by omega)])
    simp only [BitVec.add_assoc, BitVec.reduceAdd]
  -- Block 0: zero-init `aNaf` (`ab+0..256`), copy `aBytes` into `ab+512..544` + `0` at `ab+544`
  ir_enter
  refine VDec.IR.wpOps.conseq (by
    rw [h2256_init, ptsToUninit_256_8x32 (ab 0), ptsTo_scalar32_u128_pair a0 dqA aBytes ha_len]; sep_perm) ?_
  ir_steps_q
  -- Phase 1: width-5 NAF loop (`BLK 1..7 → BLK 8`)
  let R_p1 : SepProp :=
    ptsToUninit (ab 0 + 256#64) 256 ∗ ptsToUninit (ab 0 + 552#64) 1240 ∗
    ptsToUninit (ab 0 + 1792#64) 120 ∗ ptsToUninit (ab 0 + 1912#64) 8 ∗
    ptsToUninit (ab 0 + 1920#64) 160 ∗ ptsToUninit (ab 0 + 2080#64) 160 ∗
    ptsToUninit (ab 0 + 2240#64) 16 ∗ ptsTo oddAddr .discarded (affineNielsTableBytes oddNs) ∗
    ptsTo oneAddr .discarded (fe51Bytes fe51One) ∗
    ptsToUninit a8 160 ∗ ptsTo a0 dqA aBytes ∗ ptsTo a1 dqPt (ed51Bytes pt) ∗ ptsTo a2 dqB bBytes
  refine VDec.IR.IRReaches.conseq ?_ (naf5_vdec_reaches a2 a1 a8 aBytes R_p1 ha_len ha_lt ?_)
  · dsimp only [R_p1]
    rw [← ptsTo_zero256_16u128 (ab 0), ptsTo_scalar32_u128_pair a0 dqA aBytes ha_len,
        ptsToU128_u64pair_eq (ab 0 + 512#64) .full, ptsToU128_u64pair_eq (ab 0 + 512#64 + 16#64) .full]
    simp only [BitVec.add_assoc, BitVec.reduceAdd]; sep_perm
  intro aNaf haNaf_len haNaf_val haNaf_eval
  -- Block 8: reclaim `a_words` (`ab+512..552`), zero-init `bNaf` (`ab+256..512`), copy `bBytes` into `ab+512..544`
  refine VDec.IR.IRReaches.bupd (P' :=
      ptsTo (ab 0) .full aNaf ∗ ptsToUninit (ab 0 + 256#64) 256 ∗
      ptsToUninit (ab 0 + 512#64) 32 ∗ ptsToUninit (ab 0 + 544#64) 8 ∗
      ptsToUninit (ab 0 + 552#64) 1240 ∗ ptsToUninit (ab 0 + 1792#64) 120 ∗
      ptsToUninit (ab 0 + 1912#64) 8 ∗ ptsToUninit (ab 0 + 1920#64) 160 ∗
      ptsToUninit (ab 0 + 2080#64) 160 ∗ ptsToUninit (ab 0 + 2240#64) 16 ∗
      ptsTo oddAddr .discarded (affineNielsTableBytes oddNs) ∗
      ptsTo oneAddr .discarded (fe51Bytes fe51One) ∗
      ptsToUninit a8 160 ∗ ptsTo a0 dqA aBytes ∗ ptsTo a1 dqPt (ed51Bytes pt) ∗ ptsTo a2 dqB bBytes)
    (by
      dsimp only [R_p1]
      rw [show (32 : Nat) = 8 + (8 + (8 + 8)) from rfl]
      iterate 3 (rw [ptsToUninit_add (by omega)])
      simp only [BitVec.add_assoc, BitVec.reduceAdd]; sep_frame) ?_
  ir_enter
  refine VDec.IR.wpOps.conseq (by
    rw [ptsToUninit_256_8x32 (ab 0 + 256#64), ptsTo_scalar32_u128_pair a2 dqB bBytes hb_len]
    simp only [BitVec.add_assoc, BitVec.reduceAdd]; sep_perm) ?_
  ir_steps_q
  -- Phase 2: width-8 NAF loop (`BLK 9..15 → BLK 16`)
  let R_p2 : SepProp :=
    ptsTo (ab 0) .full aNaf ∗ ptsToUninit (ab 0 + 552#64) 1240 ∗
    ptsToUninit (ab 0 + 1792#64) 120 ∗ ptsToUninit (ab 0 + 1912#64) 8 ∗
    ptsToUninit (ab 0 + 1920#64) 160 ∗ ptsToUninit (ab 0 + 2080#64) 160 ∗
    ptsToUninit (ab 0 + 2240#64) 16 ∗ ptsTo oddAddr .discarded (affineNielsTableBytes oddNs) ∗
    ptsTo oneAddr .discarded (fe51Bytes fe51One) ∗
    ptsToUninit a8 160 ∗ ptsTo a0 dqA aBytes ∗ ptsTo a1 dqPt (ed51Bytes pt) ∗ ptsTo a2 dqB bBytes
  refine VDec.IR.IRReaches.conseq ?_ (naf8_vdec_reaches a1 a8 bBytes R_p2 hb_len hb_lt ?_)
  · dsimp only [R_p2]
    rw [← ptsTo_zero256_16u128 (ab 0 + 256#64), ptsTo_scalar32_u128_pair a2 dqB bBytes hb_len,
        ptsToU128_u64pair_eq (ab 0 + 512#64) .full, ptsToU128_u64pair_eq (ab 0 + 512#64 + 16#64) .full]
    simp only [BitVec.add_assoc, BitVec.reduceAdd]; sep_perm
  intro bNaf hbNaf_len hbNaf_val hbNaf_eval
  -- Reclaim `b_words` (`ab+512..552`) + `ab+552..1792` → `ptsToUninit (ab 0 + 512) 1280`
  refine VDec.IR.IRReaches.bupd (P' :=
      ptsTo (ab 0) .full aNaf ∗ ptsTo (ab 0 + 256#64) .full bNaf ∗
      ptsToUninit (ab 0 + 512#64) 1280 ∗ ptsToUninit (ab 0 + 1792#64) 120 ∗
      ptsToUninit (ab 0 + 1912#64) 8 ∗ ptsToUninit (ab 0 + 1920#64) 160 ∗
      ptsToUninit (ab 0 + 2080#64) 160 ∗ ptsToUninit (ab 0 + 2240#64) 16 ∗
      ptsTo oddAddr .discarded (affineNielsTableBytes oddNs) ∗
      ptsTo oneAddr .discarded (fe51Bytes fe51One) ∗
      ptsToUninit a8 160 ∗ ptsTo a0 dqA aBytes ∗ ptsTo a1 dqPt (ed51Bytes pt) ∗ ptsTo a2 dqB bBytes)
    (by
      dsimp only [R_p2]
      rw [show (1280 : Nat) = 8 + (8 + (8 + (8 + (8 + 1240)))) from rfl]
      iterate 5 (rw [ptsToUninit_add (by omega)])
      simp only [BitVec.add_assoc, BitVec.reduceAdd]; sep_frame) ?_
  -- Phase 3: highest-nonzero scan (`BLK 16..19 → BLK 20`)
  apply scan_top_vdec_reaches a1 a8 aNaf bNaf _ haNaf_len hbNaf_len
  intro topIdx htop hza hzb
  -- Block 20: call `NafLookupTable5::from(ab+512, a1)` and initialize `r = fe51ProjZero` at `ab+1792..1912`
  ir_enter; ir_steps_q
  refine VDec.IR.wpOps_call0 (spec := VDec.Lift.abiCallSpecSret 1 0 (nafLookup5FromSpec (ab 0 + 512#64) a1 dqPt pt P))
    (R := ptsTo (ab 0) .full aNaf ∗ ptsTo (ab 0 + 256#64) .full bNaf ∗
          ptsToUninit (ab 0 + 1792#64) 120 ∗ ptsToUninit (ab 0 + 1912#64) 8 ∗
          ptsToUninit (ab 0 + 1920#64) 160 ∗ ptsToUninit (ab 0 + 2080#64) 160 ∗
          ptsToUninit (ab 0 + 2240#64) 16 ∗ ptsTo oddAddr .discarded (affineNielsTableBytes oddNs) ∗
          ptsTo oneAddr .discarded (fe51Bytes fe51One) ∗
          ptsToUninit a8 160 ∗ ptsTo a0 dqA aBytes ∗ ptsTo a2 dqB bBytes)
    ⟨ab 0 + 512#64, a1, dqPt, pt, P, rfl⟩ ?_ ?_
  · ir_abi_simp; dsimp only [nafLookup5FromSpec]
    have hpre : ab 0 + 512#64 = ab 0 + 512#64 ∧ a1 = a1 ∧ Ed51Valid pt P ∧
        (ab 0 + 512#64).toNat + 1280 ≤ 2 ^ 64 ∧ a1.toNat + 160 ≤ 2 ^ 64 :=
      ⟨rfl, rfl, hpt, ab_slot_bnd hab (off := 512) (sz := 1280) (by decide), hpt_bnd⟩
    exact Entails.trans (AtomSep.pure_sepConj_intro_left hpre Entails.rfl) (by sep_perm)
  · ir_abi_simp; dsimp only [nafLookup5FromSpec]
    refine VDec.IR.wpOps.conseq (by sep_perm) ?_
    rw [AtomSep.sepExists_sepConj_left]; apply VDec.IR.wpOps_exists_left; intro ns
    rw [sepConj_assoc]; apply VDec.IR.wpOps_pure_left; intro hns
    refine VDec.IR.wpOps.conseq (by
      rw [ptsTo_fe51_u128x2_u64 oneAddr .discarded fe51One, ptsToUninit_120_3x40 (ab 0 + 1792#64)]
      simp only [BitVec.add_assoc, BitVec.reduceAdd]
      rw [EdwardsTablesFromBase.ptsToUninit_40_16_16_8 (ab 0 + 1792#64),
          EdwardsTablesFromBase.ptsToUninit_40_16_16_8 (ab 0 + 1832#64),
          EdwardsTablesFromBase.ptsToUninit_40_16_16_8 (ab 0 + 1872#64)]
      simp only [BitVec.add_assoc, BitVec.reduceAdd]; sep_perm) ?_
    ir_steps_q
    have hsym8 : (vtCallees pl).1 8 = oneAddr := by
      dsimp only [vtCallees, VDec.Lift.calleeEnvOfList, VDec.Lift.symAddrOfSigs, edwardsVartimeDoubleMulMachCFG, oneAddr]
      exact BitVec.add_zero _
    have hsym9 : (vtCallees pl).1 9 = oddAddr := by
      dsimp only [vtCallees, VDec.Lift.calleeEnvOfList, VDec.Lift.symAddrOfSigs, edwardsVartimeDoubleMulMachCFG, oddAddr]
      exact BitVec.add_zero _
    simp only [hsym8, hsym9]
    apply EdwardsTablesFromBase.wpOps_loadPairQ_u128_at
      (addr1 := oneAddr) (addr2 := oneAddr + 16#64) (dq := .discarded)
      (v1 := fe51One.l1 ++ fe51One.l0) (v2 := fe51One.l3 ++ fe51One.l2)
      rfl rfl (by sep_frame; exact Entails.rfl)
    ir_steps_q
    have hr0_eq :
        (ptsToU128 (ab 0 + 1792#64) .full 0#128 ∗ ptsToU128 (ab 0 + 1808#64) .full 0#128 ∗
         ptsToU64 (ab 0 + 1824#64) .full 0#64 ∗
         ptsToU128 (ab 0 + 1832#64) .full (fe51One.l1 ++ fe51One.l0) ∗
         ptsToU128 (ab 0 + 1848#64) .full (fe51One.l3 ++ fe51One.l2) ∗
         ptsToU64 (ab 0 + 1864#64) .full 0#64 ∗
         ptsToU128 (ab 0 + 1872#64) .full (fe51One.l1 ++ fe51One.l0) ∗
         ptsToU128 (ab 0 + 1888#64) .full (fe51One.l3 ++ fe51One.l2) ∗
         ptsToU64 (ab 0 + 1904#64) .full 0#64) =
        ptsTo (ab 0 + 1792#64) .full (proj51Bytes fe51ProjZero) := by
      rw [ptsTo_proj51Bytes_3 (ab 0 + 1792#64) .full fe51ProjZero]
      dsimp only [fe51ProjZero]
      rw [ptsTo_fe51_u128x2_u64 (ab 0 + 1792#64) .full fe51Zero,
          ptsTo_fe51_u128x2_u64 (ab 0 + 1792#64 + 40#64) .full fe51One,
          ptsTo_fe51_u128x2_u64 (ab 0 + 1792#64 + 80#64) .full fe51One]
      simp only [BitVec.add_assoc, BitVec.reduceAdd, sepConj_assoc]; rfl
    have hr0_val : Proj51Valid fe51ProjZero
        (edAdd (edZSmul (nafEval (aNaf.drop (topIdx + 1))) P)
               (edZSmul (nafEval (bNaf.drop (topIdx + 1))) edBasepoint)) := by
      have hz0 : ∀ Q, edZSmul 0 Q = edZero := fun Q => by unfold edZSmul; rfl
      rw [hza, hzb, hz0, hz0, edAdd_edZero edOnCurve_edZero]; exact fe51ProjZero_valid
    refine VDec.IR.IRReaches.conseq ?_
      (straus_vdec_reaches a8 a0 a1 a2 dqA dqPt dqB aBytes pt P bBytes
        aNaf bNaf ns oddNs topIdx fe51ProjZero honP ha_lt hb_lt
        haNaf_len hbNaf_len haNaf_val hbNaf_val haNaf_eval hbNaf_eval
        hns hodd_val htop hr0_val hout_bnd hab hodd_bnd)
    rw [← hr0_eq]; sep_cancel

end LibsignalBinary.Proofs.Crypto.Curve25519.EdwardsMulVartime
