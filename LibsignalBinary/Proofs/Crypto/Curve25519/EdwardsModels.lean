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
public import LibsignalBinary.Proofs.Crypto.Curve25519.EdwardsModelsMath -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Crypto.Curve25519.EdwardsModelsAdd -- proof-setup: allow-public-import

/-!
# Verification of Twisted Edwards `curve_models` (`EdwardsModels`)

Proves `proj_double_atom_ok`, `ed_add_affine_niels_atom_ok`, and `ed_sub_affine_niels_atom_ok`, and
exports the full `curve_models` surface in `LibsignalBinary`.
-/

set_option autoImplicit false

public section

namespace LibsignalBinary.Proofs.Crypto.Curve25519.EdwardsModels

open Arm64.Process (ProcessOutcome)
open Carbon (
  SepProp SepPersistent Dfrac MachineRegs AbiCallOk Reaches CalleeSavedPreserved
  regsOwn StackBelow ptsTo ptsToUninit ptsToU64 ptsToU128 sepExists
)
open Carbon.ObjLink (LinkPlacement CodeAtomLoaded)
open VerifiedLibraries.Common (EdPoint edAdd edSub)
open LibsignalBinary.Generated.Crypto (
  rNvMsa_NtNtNtCsk1SDsd9Puwl_16curve25519_dalek7backend6serial12curve_modelsNtB5_15ProjectivePoint6doubleAtom
  rNvXsd_NtNtNtCsk1SDsd9Puwl_16curve25519_dalek7backend6serial12curve_modelsRNtNtBb_7edwards12EdwardsPointINtNtNtCs2kXltWtc1W_4core3ops5arith3AddRNtB5_16AffineNielsPointE3addAtom
  rNvXse_NtNtNtCsk1SDsd9Puwl_16curve25519_dalek7backend6serial12curve_modelsRNtNtBb_7edwards12EdwardsPointINtNtNtCs2kXltWtc1W_4core3ops5arith3SubRNtB5_16AffineNielsPointE3subAtom
)
open LibsignalBinary.Proofs.Crypto.Curve25519.Field51Base (
  Fe51 mask51 bias16_0 bias16_k fe51Bytes fe51PtsTo ptsTo_fe51Bytes_eq fe51Add
  fe51Add_wide_of_tight fe51Sub fe51Sub_props fe51WeakReduce fe51MulSym fe51Pow2kSym
)
open LibsignalBinary.Proofs.Crypto.Curve25519.EdwardsDefs (
  Ed51Point ed51Bytes ed51PtsTo ptsTo_ed51Bytes_eq Ed51Valid Proj51Point proj51Bytes Proj51Valid
  Completed51Point completed51Bytes Completed51Valid AffineNiels51 affineNiels51Bytes AffineNiels51Valid
)
open LibsignalBinary.Proofs.Crypto.Curve25519.EdwardsModelsDefs (
  fe51MulSpec fe51MulSpec_frameX16 fe51MulSpec_frameX30 fe51Pow2kSpec fe51Pow2kSpec_frameX16
  fe51Pow2kSpec_frameX30 projDoubleSpec edAddAffineNielsSpec edSubAffineNielsSpec
)
open LibsignalBinary.Proofs.Crypto.Curve25519.EdwardsModelsMath (
  fe51Double projDouble_completed_valid edAddAffineNiels_completed_valid
  edSubAffineNiels_completed_valid ptsTo_proj51Bytes_eq ptsTo_affineNiels51Bytes_eq
  ptsTo_fe51Bytes_u128_eq bv64_sub_add_eq bv64_zext32_trunc32_shr51
)
open LibsignalBinary.Proofs.Crypto.Curve25519.EdwardsModelsAdd (
  edAffineNielsCallOffsets SimdLow8 csp_iff reaches_bind_regs fe51Add_comm lit_bias16_0
  lit_bias16_k lit_mask51 zext64_trunc32_19 ptsToUninit_160_split16 ptsTo_fe51Bytes_stp
  reaches_forget_fe51 join_fe51_add_stp join_fe51_sub_stp slot_sp_bnd slot_sp0_bnd ptr_off_bnd
  sp_fp_sub_eq ptsTo_completed51Bytes_stp10 finish_completed_ret
)

export LibsignalBinary.Proofs.Crypto.Curve25519.EdwardsModelsMath (
  completedAsProjective_valid completedAsExtended_valid edAsProjNiels_valid
)
export LibsignalBinary.Proofs.Crypto.Curve25519.EdwardsModelsAdd (
  edProjNielsCallOffsets edAffineNielsCallOffsets
  ed_add_proj_niels_atom_ok ed_sub_proj_niels_atom_ok
)

attribute [local simp] fe51MulSpec_frameX16 fe51MulSpec_frameX30
  fe51Pow2kSpec_frameX16 fe51Pow2kSpec_frameX30

/-! ## 1. SIMD `add v.2d` & Stack-Split Helpers -/

@[expose] def projDoubleCallOffsets : List Nat := [0x30, 0x40, 0x50, 0xa4]

private def Hide (P : Prop) : Prop := P
private theorem hide_intro {P : Prop} (h : P) : Hide P := h
private theorem hide_pair {P Q : Prop} (hp : P) (hq : Q) : Hide (P ∧ Q) := And.intro hp hq
private theorem hide_elim {P : Prop} (h : Hide P) : P := h
attribute [local irreducible] Hide

private theorem reaches_forget2_after3 {onExit : ProcessOutcome → Prop} {pc a1 a2 : BitVec 64}
    {f1 f2 : Fe51} {A B C T : SepProp} {post : BitVec 64 → SepProp}
    (h : Reaches onExit pc (A ∗ B ∗ C ∗ ptsToUninit a1 40 ∗ ptsToUninit a2 40 ∗ T) post) :
    Reaches onExit pc
      (A ∗ B ∗ C ∗ ptsTo a1 .full (fe51Bytes f1) ∗ ptsTo a2 .full (fe51Bytes f2) ∗ T) post := by
  have p1 : (A ∗ B ∗ C ∗ ptsTo a1 .full (fe51Bytes f1) ∗ ptsTo a2 .full (fe51Bytes f2) ∗ T) ⊢
      (ptsTo a1 .full (fe51Bytes f1) ∗ (ptsTo a2 .full (fe51Bytes f2) ∗ A ∗ B ∗ C ∗ T)) := by sep_perm
  refine Reaches.mono_pre p1 (reaches_forget_fe51 ?_)
  have p2 : (ptsToUninit a1 40 ∗ (ptsTo a2 .full (fe51Bytes f2) ∗ A ∗ B ∗ C ∗ T)) ⊢
      (ptsTo a2 .full (fe51Bytes f2) ∗ (ptsToUninit a1 40 ∗ A ∗ B ∗ C ∗ T)) := by sep_perm
  refine Reaches.mono_pre p2 (reaches_forget_fe51 ?_)
  exact Reaches.mono_pre (by sep_perm) h

private theorem reaches_forget2_after6 {onExit : ProcessOutcome → Prop} {pc a1 a2 : BitVec 64}
    {f1 f2 : Fe51} {A B C D E F T : SepProp} {post : BitVec 64 → SepProp}
    (h : Reaches onExit pc (A ∗ B ∗ C ∗ D ∗ E ∗ F ∗ ptsToUninit a1 40 ∗ ptsToUninit a2 40 ∗ T) post) :
    Reaches onExit pc
      (A ∗ B ∗ C ∗ D ∗ E ∗ F ∗ ptsTo a1 .full (fe51Bytes f1) ∗ ptsTo a2 .full (fe51Bytes f2) ∗ T) post := by
  have p1 : (A ∗ B ∗ C ∗ D ∗ E ∗ F ∗ ptsTo a1 .full (fe51Bytes f1) ∗ ptsTo a2 .full (fe51Bytes f2) ∗ T) ⊢
      (ptsTo a1 .full (fe51Bytes f1) ∗ (ptsTo a2 .full (fe51Bytes f2) ∗ A ∗ B ∗ C ∗ D ∗ E ∗ F ∗ T)) := by
    sep_perm
  refine Reaches.mono_pre p1 (reaches_forget_fe51 ?_)
  have p2 : (ptsToUninit a1 40 ∗ (ptsTo a2 .full (fe51Bytes f2) ∗ A ∗ B ∗ C ∗ D ∗ E ∗ F ∗ T)) ⊢
      (ptsTo a2 .full (fe51Bytes f2) ∗ (ptsToUninit a1 40 ∗ A ∗ B ∗ C ∗ D ∗ E ∗ F ∗ T)) := by
    sep_perm
  exact Reaches.mono_pre p2 (reaches_forget_fe51 (Reaches.mono_pre (by sep_perm) h))

private theorem ptsTo_fe51_off_symm (base off o1 o2 o3 o4 : BitVec 64) (dq : Dfrac) (fe : Fe51)
    (h1 : off + 8#64 = o1) (h2 : off + 16#64 = o2) (h3 : off + 24#64 = o3)
    (h4 : off + 32#64 = o4) :
    (ptsToU64 (base + off) dq fe.l0 ∗ ptsToU64 (base + o1) dq fe.l1 ∗
     ptsToU64 (base + o2) dq fe.l2 ∗ ptsToU64 (base + o3) dq fe.l3 ∗
     ptsToU64 (base + o4) dq fe.l4) = ptsTo (base + off) dq (fe51Bytes fe) := by
  subst h1 h2 h3 h4; rw [ptsTo_fe51Bytes_eq (base + off)]; dsimp only [fe51PtsTo]
  simp only [BitVec.add_assoc]

private def saved320 (rb0 : MachineRegs) : SepProp :=
  ptsTo (rb0.sp - 320#64 + 224#64) .full (Arm64.leBytes64 rb0.x29 ++ Arm64.leBytes64 rb0.x30) ∗
  ptsTo (rb0.sp - 320#64 + 240#64) .full (Arm64.leBytes64 rb0.x28 ++ Arm64.leBytes64 rb0.x27) ∗
  ptsTo (rb0.sp - 320#64 + 256#64) .full (Arm64.leBytes64 rb0.x26 ++ Arm64.leBytes64 rb0.x25) ∗
  ptsTo (rb0.sp - 320#64 + 272#64) .full (Arm64.leBytes64 rb0.x24 ++ Arm64.leBytes64 rb0.x23) ∗
  ptsTo (rb0.sp - 320#64 + 288#64) .full (Arm64.leBytes64 rb0.x22 ++ Arm64.leBytes64 rb0.x21) ∗
  ptsTo (rb0.sp - 320#64 + 304#64) .full (Arm64.leBytes64 rb0.x20 ++ Arm64.leBytes64 rb0.x19)

private def affineInProps (selfPtr otherPtr : BitVec 64) (dqSelf dqOther : Dfrac)
    (pt : Ed51Point) (n : AffineNiels51) : SepProp :=
  ptsToU64 selfPtr dqSelf pt.X.l0 ∗ ptsToU64 (selfPtr + 8#64) dqSelf pt.X.l1 ∗
  ptsToU64 (selfPtr + 16#64) dqSelf pt.X.l2 ∗ ptsToU64 (selfPtr + 24#64) dqSelf pt.X.l3 ∗
  ptsToU64 (selfPtr + 32#64) dqSelf pt.X.l4 ∗ ptsToU64 (selfPtr + 40#64) dqSelf pt.Y.l0 ∗
  ptsToU64 (selfPtr + 48#64) dqSelf pt.Y.l1 ∗ ptsToU64 (selfPtr + 56#64) dqSelf pt.Y.l2 ∗
  ptsToU64 (selfPtr + 64#64) dqSelf pt.Y.l3 ∗ ptsToU64 (selfPtr + 72#64) dqSelf pt.Y.l4 ∗
  ptsTo (selfPtr + 120#64) dqSelf (fe51Bytes pt.T) ∗
  ptsTo otherPtr dqOther (fe51Bytes n.y_plus_x) ∗
  ptsTo (otherPtr + 40#64) dqOther (fe51Bytes n.y_minus_x) ∗
  ptsTo (otherPtr + 80#64) dqOther (fe51Bytes n.xy2d)

private def saved304 (rb0 : MachineRegs) : SepProp :=
  ptsTo (rb0.sp - 304#64 + 208#64) .full (Arm64.leBytes64 rb0.x29 ++ Arm64.leBytes64 rb0.x30) ∗
  ptsTo (rb0.sp - 304#64 + 224#64) .full (Arm64.leBytes64 rb0.x28 ++ Arm64.leBytes64 rb0.x27) ∗
  ptsTo (rb0.sp - 304#64 + 240#64) .full (Arm64.leBytes64 rb0.x26 ++ Arm64.leBytes64 rb0.x25) ∗
  ptsTo (rb0.sp - 304#64 + 256#64) .full (Arm64.leBytes64 rb0.x24 ++ Arm64.leBytes64 rb0.x23) ∗
  ptsTo (rb0.sp - 304#64 + 272#64) .full (Arm64.leBytes64 rb0.x22 ++ Arm64.leBytes64 rb0.x21) ∗
  ptsTo (rb0.sp - 304#64 + 288#64) .full (Arm64.leBytes64 rb0.x20 ++ Arm64.leBytes64 rb0.x19)

private theorem affine_mul_call {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctxMul : SepProp} {id : _}
    (hMul : ∀ (dst pA pB : BitVec 64) (dA dB : Dfrac) (a b : Fe51),
      AbiCallOk onExit (pl.symAddr fe51MulSym) ctxMul (fe51MulSpec dst pA pB dA dB a b))
    (hven : ∀ off ∈ edAffineNielsCallOffsets, pl.veneerAt id off = none)
    (off : Nat) (hm : off ∈ edAffineNielsCallOffsets)
    (dst pA pB : BitVec 64) (dA dB : Dfrac) (a b : Fe51) :
    AbiCallOk onExit
      (pl.callTarget id off
        (.sym "_RNvXs5_NtNtNtNtCsk1SDsd9Puwl_16curve25519_dalek7backend6serial3u645fieldRNtB5_14FieldElement51NtNtNtCs2kXltWtc1W_4core3ops5arith3Mul3mul" false))
      ctxMul (fe51MulSpec dst pA pB dA dB a b) := by
  simpa [LinkPlacement.callTarget, hven off hm, LinkPlacement.targetBase, fe51MulSym] using
    hMul dst pA pB dA dB a b

private theorem ptsToUninit_320_split (ptr : BitVec 64) :
    ptsToUninit ptr 320 =
      (ptsToUninit ptr 8 ∗ ptsToUninit (ptr + 8#64) 40 ∗ ptsToUninit (ptr + 48#64) 40 ∗
       ptsToUninit (ptr + 88#64) 40 ∗ ptsToUninit (ptr + 128#64) 32 ∗ ptsToUninit (ptr + 160#64) 8 ∗
       ptsToUninit (ptr + 168#64) 8 ∗ ptsToUninit (ptr + 176#64) 40 ∗ ptsToUninit (ptr + 216#64) 8 ∗
       ptsToUninit (ptr + 224#64) 16 ∗ ptsToUninit (ptr + 240#64) 16 ∗ ptsToUninit (ptr + 256#64) 16 ∗
       ptsToUninit (ptr + 272#64) 16 ∗ ptsToUninit (ptr + 288#64) 16 ∗ ptsToUninit (ptr + 304#64) 16) := by
  have u := @Carbon.ptsToUninit_add ptr
  rw [u (by decide : 304 + 16 ≤ _), u (by decide : 288 + 16 ≤ _), u (by decide : 272 + 16 ≤ _),
      u (by decide : 256 + 16 ≤ _), u (by decide : 240 + 16 ≤ _), u (by decide : 224 + 16 ≤ _),
      u (by decide : 216 + 8 ≤ _), u (by decide : 176 + 40 ≤ _), u (by decide : 168 + 8 ≤ _),
      u (by decide : 160 + 8 ≤ _), u (by decide : 128 + 32 ≤ _), u (by decide : 88 + 40 ≤ _),
      u (by decide : 48 + 40 ≤ _), u (by decide : 8 + 40 ≤ _)]; simp only [Carbon.sepConj_assoc]

private theorem ptsToUninit_304_split (ptr : BitVec 64) :
    ptsToUninit ptr 304 =
      (ptsToUninit ptr 16 ∗ ptsToUninit (ptr + 16#64) 16 ∗ ptsToUninit (ptr + 32#64) 8 ∗
       ptsToUninit (ptr + 40#64) 16 ∗ ptsToUninit (ptr + 56#64) 16 ∗ ptsToUninit (ptr + 72#64) 8 ∗
       ptsToUninit (ptr + 80#64) 40 ∗ ptsToUninit (ptr + 120#64) 40 ∗ ptsToUninit (ptr + 160#64) 40 ∗
       ptsToUninit (ptr + 200#64) 8 ∗ ptsToUninit (ptr + 208#64) 16 ∗ ptsToUninit (ptr + 224#64) 16 ∗
       ptsToUninit (ptr + 240#64) 16 ∗ ptsToUninit (ptr + 256#64) 16 ∗ ptsToUninit (ptr + 272#64) 16 ∗
       ptsToUninit (ptr + 288#64) 16) := by
  have u := @Carbon.ptsToUninit_add ptr
  rw [u (by decide : 288 + 16 ≤ _), u (by decide : 272 + 16 ≤ _), u (by decide : 256 + 16 ≤ _),
      u (by decide : 240 + 16 ≤ _), u (by decide : 224 + 16 ≤ _), u (by decide : 208 + 16 ≤ _),
      u (by decide : 200 + 8 ≤ _), u (by decide : 160 + 40 ≤ _), u (by decide : 120 + 40 ≤ _),
      u (by decide : 80 + 40 ≤ _), u (by decide : 72 + 8 ≤ _), u (by decide : 56 + 16 ≤ _),
      u (by decide : 40 + 16 ≤ _), u (by decide : 32 + 8 ≤ _), u (by decide : 16 + 16 ≤ _)]
  simp only [Carbon.sepConj_assoc]

private def mask64In128 : BitVec 128 := (1#128 <<< 64) - 1#128

private theorem mask64In128_getLsbD (i : Nat) :
    mask64In128.getLsbD i = decide (i < 64) := by
  have hm : mask64In128 = 0x0000000000000000ffffffffffffffff#128 := rfl
  have hpow : 0x0000000000000000ffffffffffffffff#128 = (BitVec.allOnes 64).zeroExtend 128 := rfl
  rw [hm, hpow]; dsimp only [BitVec.zeroExtend]
  rw [BitVec.getLsbD_setWidth, BitVec.getLsbD_allOnes]
  by_cases hi : i < 64 <;> simp [hi, show i < 64 → i < 128 by omega]

private theorem bv128_lo_mask (hi lo : BitVec 64) :
    ((hi ++ lo : BitVec 128) >>> 0) &&& mask64In128 = lo.zeroExtend 128 := by
  apply BitVec.eq_of_getLsbD_eq; intro i hlt
  dsimp only [BitVec.zeroExtend]
  rw [BitVec.getLsbD_and, BitVec.getLsbD_ushiftRight, Nat.zero_add, mask64In128_getLsbD,
      BitVec.getLsbD_setWidth]
  by_cases h64 : i < 64
  · rw [BitVec.getLsbD_append]; simp [hlt, h64]
  · simp [hlt, h64, BitVec.getLsbD_of_ge lo i (by omega)]

private theorem bv128_hi_mask (hi lo : BitVec 64) :
    ((hi ++ lo : BitVec 128) >>> 64) &&& mask64In128 = hi.zeroExtend 128 := by
  apply BitVec.eq_of_getLsbD_eq; intro i hlt
  dsimp only [BitVec.zeroExtend]
  rw [BitVec.getLsbD_and, BitVec.getLsbD_ushiftRight, mask64In128_getLsbD, BitVec.getLsbD_setWidth]
  by_cases h64 : i < 64
  · rw [BitVec.getLsbD_append]
    simp [hlt, h64, show ¬ (64 + i < 64) by omega, show 64 + i - 64 = i by omega]
  · simp [hlt, h64, BitVec.getLsbD_of_ge hi i (by omega)]

private theorem bv128_zext_add_mask (a b : BitVec 64) :
    (a.zeroExtend 128 + b.zeroExtend 128) &&& mask64In128 = (a + b).zeroExtend 128 := by
  apply BitVec.eq_of_toNat_eq
  have ha := a.isLt; have hb := b.isLt
  have hm : mask64In128.toNat = 2 ^ 64 - 1 := by decide
  have h2_128 : a.toNat + b.toNat < 2 ^ 128 := by
    have : (2 ^ 64 : Nat) < 2 ^ 127 := by decide
    have : (2 ^ 127 : Nat) + 2 ^ 127 = 2 ^ 128 := by decide
    omega
  dsimp only [BitVec.zeroExtend]
  rw [BitVec.toNat_and, hm, Nat.and_two_pow_sub_one_eq_mod, BitVec.toNat_add,
      BitVec.toNat_setWidth_of_le (by omega), BitVec.toNat_setWidth_of_le (by omega),
      Nat.mod_eq_of_lt h2_128, BitVec.toNat_setWidth_of_le (by omega), BitVec.toNat_add]

private theorem bv128_pack_lanes (c0 c1 : BitVec 64) :
    ((0#128 ||| (c0.zeroExtend 128 <<< 0)) ||| (c1.zeroExtend 128 <<< 64)) = c1 ++ c0 := by
  apply BitVec.eq_of_getLsbD_eq; intro i hlt
  dsimp only [BitVec.zeroExtend]
  rw [BitVec.getLsbD_or, BitVec.getLsbD_or, BitVec.getLsbD_zero, Bool.false_or,
      BitVec.getLsbD_shiftLeft, BitVec.getLsbD_shiftLeft, BitVec.getLsbD_append]
  by_cases h64 : i < 64
  · simp [hlt, h64]
  · simp [hlt, h64, show i - 64 < 128 by omega, BitVec.getLsbD_of_ge c0 i (by omega)]

private theorem zipSimdLanes_add_2d (a1 a0 b1 b0 : BitVec 64) :
    Arm64.zipSimdLanes true 64 (a1 ++ a0) (b1 ++ b0) (fun a b => a + b) =
      (a1 + b1) ++ (a0 + b0) := by
  have hunf :
      Arm64.zipSimdLanes true 64 (a1 ++ a0) (b1 ++ b0) (fun a b => a + b) =
      ((0#128 ||| (((((a1 ++ a0) >>> 0) &&& mask64In128) +
          (((b1 ++ b0) >>> 0) &&& mask64In128)) &&& mask64In128) <<< 0) |||
        (((((a1 ++ a0) >>> 64) &&& mask64In128) +
          (((b1 ++ b0) >>> 64) &&& mask64In128)) &&& mask64In128) <<< 64) := by
    dsimp only [Arm64.zipSimdLanes]; simp only [Std.Legacy.Range.forIn_eq_forIn_range']; rfl
  rw [hunf, bv128_lo_mask, bv128_lo_mask, bv128_hi_mask, bv128_hi_mask,
      bv128_zext_add_mask, bv128_zext_add_mask, bv128_pack_lanes]

private theorem leBytes128_append64 (hi lo : BitVec 64) :
    Arm64.leBytes128 (hi ++ lo) = Arm64.leBytes64 lo ++ Arm64.leBytes64 hi := by
  have hlo : (hi ++ lo : BitVec 128).extractLsb' 0 64 = lo := by
    apply BitVec.eq_of_getLsbD_eq; intro i hi_lt
    rw [BitVec.getLsbD_extractLsb', Nat.zero_add, BitVec.getLsbD_append]; simp [hi_lt]
  have hhi : (hi ++ lo : BitVec 128).extractLsb' 64 64 = hi := by
    apply BitVec.eq_of_getLsbD_eq; intro i hi_lt
    rw [BitVec.getLsbD_extractLsb', BitVec.getLsbD_append]
    simp [hi_lt, show ¬ (64 + i < 64) by omega, show 64 + i - 64 = i by omega]
  unfold Arm64.leBytes128; rw [hlo, hhi]

private theorem join_fe51_simd_add (p0 p32 : BitVec 64) (Y X : Fe51) (h32 : p32 = p0 + 32#64) :
    (ptsTo p0 .full
      (Arm64.leBytes128 (Arm64.zipSimdLanes true 64 (Y.l1 ++ Y.l0) (X.l1 ++ X.l0) (fun a b => a + b)) ++
       Arm64.leBytes128 (Arm64.zipSimdLanes true 64 (Y.l3 ++ Y.l2) (X.l3 ++ X.l2) (fun a b => a + b))) ∗
     ptsTo p32 .full (Arm64.leBytes64 (Y.l4 + X.l4))) =
    ptsTo p0 .full (fe51Bytes (fe51Add Y X)) := by
  subst h32
  rw [zipSimdLanes_add_2d, zipSimdLanes_add_2d, leBytes128_append64, leBytes128_append64]
  have hlen8 : ∀ v : BitVec 64, (Arm64.leBytes64 v).length = 8 := fun _ => by simp [Arm64.leBytes64]
  have h32_len :
      (Arm64.leBytes64 (Y.l0 + X.l0) ++ Arm64.leBytes64 (Y.l1 + X.l1) ++
       (Arm64.leBytes64 (Y.l2 + X.l2) ++ Arm64.leBytes64 (Y.l3 + X.l3))).length = 32 := by
    simp [hlen8]
  have happ := (Carbon.ptsTo_append (addr := p0) (dq := .full)
    (bs1 := (Arm64.leBytes64 (Y.l0 + X.l0) ++ Arm64.leBytes64 (Y.l1 + X.l1)) ++
            (Arm64.leBytes64 (Y.l2 + X.l2) ++ Arm64.leBytes64 (Y.l3 + X.l3)))
    (bs2 := Arm64.leBytes64 (Y.l4 + X.l4))
    (by simp [hlen8])).symm
  rw [h32_len] at happ
  exact happ.trans (by simp [fe51Bytes, fe51Add, List.append_assoc])

private theorem bv64_shl1_eq_add (x : BitVec 64) : x <<< 1 = x + x := by
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_shiftLeft, BitVec.toNat_add, Nat.shiftLeft_eq, Nat.pow_one, Nat.mul_two]

private theorem bv64_bias16_0_add_double (x : BitVec 64) :
    bias16_0 + (x + x) = (x + x) + bias16_0 :=
  BitVec.add_comm bias16_0 (x + x)

/-! ## 2. `ProjectivePoint::double` (`proj_double_atom_ok`) -/

set_option maxHeartbeats 400000 in
private theorem proj_double_ret {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctxPow2k inProps : SepProp}
    (outPtr : BitVec 64) (XX YY B : Fe51) (outVal : Completed51Point) (R : EdPoint)
    (rb0 rbMid : MachineRegs)
    (hsp_al : rb0.sp.toNat % 16 = 0) (hsp_bnd : 320 ≤ rb0.sp.toNat)
    (hvalid : Completed51Valid outVal R)
    (hspM : rbMid.sp = rb0.sp - 320#64) (hsimd : SimdLow8 rb0 rbMid) :
    Reaches onExit
      (pl.atomAddr
        rNvMsa_NtNtNtCsk1SDsd9Puwl_16curve25519_dalek7backend6serial12curve_modelsNtB5_15ProjectivePoint6doubleAtom.id +
        0x214#64)
      ((CodeAtomLoaded
          rNvMsa_NtNtNtCsk1SDsd9Puwl_16curve25519_dalek7backend6serial12curve_modelsNtB5_15ProjectivePoint6doubleAtom
          pl ∗ ctxPow2k) ∗
       regsOwn rbMid ∗ StackBelow (rb0.sp - 320#64) 96 ∗
       ptsToUninit (rb0.sp - 320#64) 8 ∗ ptsTo (rb0.sp - 320#64 + 8#64) .full (fe51Bytes XX) ∗
       ptsTo (rb0.sp - 320#64 + 48#64) .full (fe51Bytes YY) ∗ ptsToUninit (rb0.sp - 320#64 + 88#64) 40 ∗
       ptsToUninit (rb0.sp - 320#64 + 128#64) 40 ∗ ptsToUninit (rb0.sp - 320#64 + 168#64) 8 ∗
       ptsTo (rb0.sp - 320#64 + 176#64) .full (fe51Bytes B) ∗ ptsToUninit (rb0.sp - 320#64 + 216#64) 8 ∗
       saved320 rb0 ∗ ptsTo outPtr .full (completed51Bytes outVal) ∗ inProps)
      (fun pc' =>
        ⌜pc' = rb0.x30⌝ ∗ sepExists fun rb' =>
          ⌜CalleeSavedPreserved rb0 rb'⌝ ∗ regsOwn rb' ∗ StackBelow rb0.sp 416 ∗
          (sepExists fun out : Completed51Point =>
            ⌜Completed51Valid out R⌝ ∗ ptsTo outPtr .full (completed51Bytes out)) ∗ inProps) := by
  dsimp only [saved320]
  obtain ⟨hv8, hv9, hv10, hv11, hv12, hv13, hv14, hv15⟩ := hsimd
  have hrbM : rbMid = { rbMid with sp := rb0.sp - 320#64 } := by
    cases rbMid; dsimp only at hspM; subst hspM; rfl
  rw [hrbM]; clear hrbM; have hhid_v := hide_intro hvalid; clear hvalid
  conv =>
    arg 3; arg 2; arg 2
    rw [ptsTo_fe51Bytes_stp (rb0.sp - 320#64 + 8#64), ptsTo_fe51Bytes_stp (rb0.sp - 320#64 + 48#64),
        ptsTo_fe51Bytes_stp (rb0.sp - 320#64 + 176#64)]
    simp only [BitVec.add_assoc]
  sym_block; sym_stack_free
  refine finish_completed_ret (outVal := outVal) (hide_elim hhid_v) ?_
  sym_ret

set_option maxHeartbeats 400000 in
private theorem proj_double_epilogue {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctxPow2k inProps : SepProp}
    (outPtr : BitVec 64) (XX YY ZZ B : Fe51) (R : EdPoint) (rb0 rbMid : MachineRegs)
    (hout_lit : outPtr.toNat ≤ 18446744073709551456)
    (hsp_al : rb0.sp.toNat % 16 = 0) (hsp_bnd : 320 ≤ rb0.sp.toNat)
    (hvalid : Completed51Valid
      ⟨fe51Sub B (fe51Add XX YY), fe51Add XX YY, fe51Sub YY XX,
       fe51Sub (fe51Double ZZ) (fe51Sub YY XX)⟩ R)
    (hx19 : rbMid.x19 = outPtr) (hx20 : rbMid.x20 = ZZ.l3 <<< 1)
    (hx21 : rbMid.x21 = ZZ.l2 <<< 1) (hx22 : rbMid.x22 = ZZ.l1 <<< 1)
    (hx23 : rbMid.x23 = ZZ.l0) (hx24 : rbMid.x24 = ZZ.l4 <<< 1)
    (hx29 : rbMid.x29 = rb0.sp - 320#64 + 224#64) (hspM : rbMid.sp = rb0.sp - 320#64)
    (hsimd : SimdLow8 rb0 rbMid) :
    Reaches onExit
      (pl.atomAddr
        rNvMsa_NtNtNtCsk1SDsd9Puwl_16curve25519_dalek7backend6serial12curve_modelsNtB5_15ProjectivePoint6doubleAtom.id +
        0xa8#64)
      ((CodeAtomLoaded
          rNvMsa_NtNtNtCsk1SDsd9Puwl_16curve25519_dalek7backend6serial12curve_modelsNtB5_15ProjectivePoint6doubleAtom
          pl ∗ ctxPow2k) ∗
       regsOwn rbMid ∗ StackBelow (rb0.sp - 320#64) 96 ∗
       ptsToUninit (rb0.sp - 320#64) 8 ∗ ptsTo (rb0.sp - 320#64 + 8#64) .full (fe51Bytes XX) ∗
       ptsTo (rb0.sp - 320#64 + 48#64) .full (fe51Bytes YY) ∗ ptsToUninit (rb0.sp - 320#64 + 88#64) 40 ∗
       ptsToUninit (rb0.sp - 320#64 + 128#64) 40 ∗ ptsToUninit (rb0.sp - 320#64 + 168#64) 8 ∗
       ptsTo (rb0.sp - 320#64 + 176#64) .full (fe51Bytes B) ∗ ptsToUninit (rb0.sp - 320#64 + 216#64) 8 ∗
       saved320 rb0 ∗ ptsToUninit outPtr 160 ∗ inProps)
      (fun pc' =>
        ⌜pc' = rb0.x30⌝ ∗ sepExists fun rb' =>
          ⌜CalleeSavedPreserved rb0 rb'⌝ ∗ regsOwn rb' ∗ StackBelow rb0.sp 416 ∗
          (sepExists fun out : Completed51Point =>
            ⌜Completed51Valid out R⌝ ∗ ptsTo outPtr .full (completed51Bytes out)) ∗ inProps) := by
  have hrbM : rbMid = { rbMid with
      x19 := outPtr, x20 := ZZ.l3 <<< 1, x21 := ZZ.l2 <<< 1, x22 := ZZ.l1 <<< 1,
      x23 := ZZ.l0, x24 := ZZ.l4 <<< 1, x29 := rb0.sp - 320#64 + 224#64,
      sp := rb0.sp - 320#64 } := by
    cases rbMid; dsimp only at hx19 hx20 hx21 hx22 hx23 hx24 hx29 hspM
    subst hx19 hx20 hx21 hx22 hx23 hx24 hx29 hspM; rfl
  rw [hrbM]; clear hrbM; have hhid_v := hide_intro hvalid; clear hvalid
  conv =>
    arg 3; arg 2; arg 2
    rw [ptsTo_fe51Bytes_eq (rb0.sp - 320#64 + 8#64), ptsTo_fe51Bytes_eq (rb0.sp - 320#64 + 48#64)]
    dsimp only [fe51PtsTo]; simp only [BitVec.add_assoc]
  sym_block to 0x104
  conv in (ptsTo (rb0.sp - 320#64 + 176#64) .full (fe51Bytes B)) =>
    rw [ptsTo_fe51Bytes_eq (rb0.sp - 320#64 + 176#64)]
    dsimp only [fe51PtsTo]; simp only [BitVec.add_assoc]
  sym_block to 0x178
  conv in (ptsToUninit outPtr 160) => rw [ptsToUninit_160_split16 outPtr]
  sym_block to 0x214
  conv =>
    arg 3
    simp only [lit_bias16_0, lit_bias16_k, lit_mask51, bv64_shl1_eq_add,
      bv64_bias16_0_add_double, bv64_sub_add_eq, bv64_zext32_trunc32_shr51,
      zext64_trunc32_19, BitVec.add_assoc]
  sep_rw [ptsTo_fe51_off_symm (rb0.sp - 320#64) 8#64 _ _ _ _ .full XX rfl rfl rfl rfl,
          ptsTo_fe51_off_symm (rb0.sp - 320#64) 48#64 _ _ _ _ .full YY rfl rfl rfl rfl,
          ptsTo_fe51_off_symm (rb0.sp - 320#64) 176#64 _ _ _ _ .full B rfl rfl rfl rfl]
  (conv => arg 3; rw [← Carbon.sepConj_assoc, ← Carbon.sepConj_assoc])
  apply reaches_bind_regs; intro rbMid2 hrbM2
  have hsimd2 : SimdLow8 rb0 rbMid2 := by
    obtain ⟨hv8, hv9, hv10, hv11, hv12, hv13, hv14, hv15⟩ := hsimd
    rw [hrbM2]; clear hrbM2; exact ⟨hv8, hv9, hv10, hv11, hv12, hv13, hv14, hv15⟩
  have hret := proj_double_ret (onExit := onExit) (pl := pl) (ctxPow2k := ctxPow2k)
    (inProps := inProps) outPtr XX YY B _ R rb0 rbMid2 hsp_al hsp_bnd (hide_elim hhid_v)
    (by subst hrbM2; rfl) hsimd2
  conv at hret =>
    arg 3
    rw [ptsTo_completed51Bytes_stp10 outPtr .full]
    dsimp only [fe51Sub, fe51WeakReduce, fe51Add, fe51Double]
    simp only [lit_bias16_0, lit_bias16_k, lit_mask51, bv64_shl1_eq_add, bv64_sub_add_eq,
      bv64_zext32_trunc32_shr51, zext64_trunc32_19, BitVec.add_assoc]
  exact Reaches.mono_pre (by sep_perm) hret

set_option maxHeartbeats 400000 in
theorem proj_double_atom_ok (onExit : ProcessOutcome → Prop) (pl : LinkPlacement)
    {ctxPow2k : SepProp} [SepPersistent ctxPow2k]
    (outPtr inPtr : BitVec 64) (dqIn : Dfrac) (pt : Proj51Point) (P : EdPoint)
    (hPow2k : ∀ (dst src : BitVec 64) (dq : Dfrac) (fe : Fe51) (k : Nat),
      AbiCallOk onExit (pl.symAddr fe51Pow2kSym) ctxPow2k (fe51Pow2kSpec dst src dq fe k))
    (hven : ∀ off ∈ projDoubleCallOffsets,
      pl.veneerAt
        rNvMsa_NtNtNtCsk1SDsd9Puwl_16curve25519_dalek7backend6serial12curve_modelsNtB5_15ProjectivePoint6doubleAtom.id
        off = none) :
    AbiCallOk onExit
      (pl.atomAddr
        rNvMsa_NtNtNtCsk1SDsd9Puwl_16curve25519_dalek7backend6serial12curve_modelsNtB5_15ProjectivePoint6doubleAtom.id)
      (CodeAtomLoaded
          rNvMsa_NtNtNtCsk1SDsd9Puwl_16curve25519_dalek7backend6serial12curve_modelsNtB5_15ProjectivePoint6doubleAtom
          pl ∗ ctxPow2k)
      (projDoubleSpec outPtr inPtr dqIn pt P) := by
  have hpow (off : Nat) (hm : off ∈ projDoubleCallOffsets)
      (dst src : BitVec 64) (dq : Dfrac) (fe : Fe51) (k : Nat) :
      AbiCallOk onExit
        (pl.callTarget
          rNvMsa_NtNtNtCsk1SDsd9Puwl_16curve25519_dalek7backend6serial12curve_modelsNtB5_15ProjectivePoint6doubleAtom.id
          off
          (.sym "_RNvMs8_NtNtNtNtCsk1SDsd9Puwl_16curve25519_dalek7backend6serial3u645fieldNtB5_14FieldElement515pow2k" false))
        ctxPow2k (fe51Pow2kSpec dst src dq fe k) := by
    simpa [LinkPlacement.callTarget, hven off hm, LinkPlacement.targetBase, fe51Pow2kSym] using
      hPow2k dst src dq fe k
  apply AbiCallOk.of_exact_stack; intro rb hsp
  dsimp only [projDoubleSpec]
  sym_open_inv as ⟨hx8, hx0, hpt, hout_bnd, hin_bnd⟩
  have hrb : rb = { rb with x8 := outPtr, x0 := inPtr } := by
    cases rb; dsimp only at hx8 hx0; subst hx8 hx0; rfl
  rw [hrb]; clear hrb hx8 hx0; dsimp only at hsp ⊢
  have h264 : (2 ^ 64 : Nat) = 18446744073709551616 := by decide
  have hout_lit : outPtr.toNat ≤ 18446744073709551456 := by omega
  have bin0 : inPtr.toNat ≤ 18446744073709551576 := by omega
  have bin40 := ptr_off_bnd (off := 40#64) hin_bnd; have bin80 := ptr_off_bnd (off := 80#64) hin_bnd
  clear hout_bnd hin_bnd; have hhid_in := hide_intro hpt; clear hpt
  conv => arg 3; arg 2; arg 2; rw [ptsTo_proj51Bytes_eq inPtr]
  sym_stack_alloc 320
  have hsp320 : (320#64 : BitVec 64).toNat ≤ rb.sp.toNat := by simp only [BitVec.toNat_ofNat]; omega
  have bs8 := slot_sp_bnd (off := 8#64) hsp320; have bs48 := slot_sp_bnd (off := 48#64) hsp320
  have bs88 := slot_sp_bnd (off := 88#64) hsp320; have bs128 := slot_sp_bnd (off := 128#64) hsp320
  have bs176 := slot_sp_bnd (off := 176#64) hsp320
  conv => arg 3; rw [ptsToUninit_320_split (rb.sp - 320#64)]
  sym_block
  have hwX := Field51Base.Fe51Tight.toWide (hide_elim hhid_in).1.1
  sym_call (hpow 0x30 (by decide) (rb.sp - 320#64 + 8#64) inPtr dqIn pt.X 1)
  clear hwX; sym_open_inv as ⟨XX, hXX_t, hXX_fp⟩
  have hhid_XX := hide_pair hXX_t hXX_fp; clear hXX_t hXX_fp
  sym_block
  have hwY := Field51Base.Fe51Tight.toWide (hide_elim hhid_in).1.2.1
  sym_call (hpow 0x40 (by decide) (rb.sp - 320#64 + 48#64) (inPtr + 40#64) dqIn pt.Y 1)
  clear hwY; sym_open_inv as ⟨YY, hYY_t, hYY_fp⟩
  have hhid_YY := hide_pair hYY_t hYY_fp; clear hYY_t hYY_fp
  sym_block
  have hwZ := Field51Base.Fe51Tight.toWide (hide_elim hhid_in).1.2.2
  sym_call (hpow 0x50 (by decide) (rb.sp - 320#64 + 88#64) (inPtr + 80#64) dqIn pt.Z 1)
  clear hwZ; sym_open_inv as ⟨ZZ, hZZ_t, hZZ_fp⟩
  have hhid_ZZ := hide_pair hZZ_t hZZ_fp; clear hZZ_t hZZ_fp
  conv =>
    arg 3; arg 2; arg 2
    rw [ptsTo_fe51Bytes_eq (rb.sp - 320#64 + 88#64),
        ptsTo_fe51Bytes_u128_eq inPtr, ptsTo_fe51Bytes_u128_eq (inPtr + 40#64)]
    dsimp only [fe51PtsTo]; simp only [BitVec.add_assoc]
  sym_block
  have hjoin_zz := ptsTo_fe51_off_symm (rb.sp - 320#64) 88#64 _ _ _ _ .full ZZ rfl rfl rfl rfl
  have hjoin_yx := join_fe51_simd_add (rb.sp - 320#64 + 128#64) (rb.sp - 320#64 + 160#64) pt.Y pt.X
    (by rw [BitVec.add_assoc]; rfl)
  sep_rw [hjoin_zz, hjoin_yx]
  conv =>
    arg 3
    simp only [sp_fp_sub_eq rb.sp 320#64 224#64 96#64 128#64,
               sp_fp_sub_eq rb.sp 320#64 224#64 48#64 176#64]
  have hwYX := (fe51Add_wide_of_tight (hide_elim hhid_in).1.2.1 (hide_elim hhid_in).1.1).1
  sym_call (hpow 0xa4 (by decide) (rb.sp - 320#64 + 176#64) (rb.sp - 320#64 + 128#64)
    .full (fe51Add pt.Y pt.X) 1)
  clear hwYX; sym_open_inv as ⟨B, hB_t, hB_fp⟩
  have hvalid : Completed51Valid
      ⟨fe51Sub B (fe51Add XX YY), fe51Add XX YY, fe51Sub YY XX,
       fe51Sub (fe51Double ZZ) (fe51Sub YY XX)⟩ (edAdd P P) :=
    projDouble_completed_valid (hide_elim hhid_in)
      (hide_elim hhid_XX).1 (hide_elim hhid_YY).1 (hide_elim hhid_ZZ).1 hB_t
      (hide_elim hhid_XX).2 (hide_elim hhid_YY).2 (hide_elim hhid_ZZ).2 hB_fp
  clear hB_t hB_fp hhid_in hhid_XX hhid_YY hhid_ZZ
  conv =>
    arg 4; intro pc'
    rw [ptsTo_proj51Bytes_eq inPtr, ptsTo_fe51Bytes_u128_eq inPtr,
        ptsTo_fe51Bytes_u128_eq (inPtr + 40#64)]
    simp only [BitVec.add_assoc]
  apply reaches_bind_regs; intro rbMid hrbM
  have hsimd : SimdLow8 { rb with x8 := outPtr, x0 := inPtr } rbMid := by
    rw [hrbM]; clear hrbM; simp only [csp_iff, SimdLow8] at *; simp only [*, and_self]
  have hstep := proj_double_epilogue (onExit := onExit) (pl := pl) (ctxPow2k := ctxPow2k)
    (inProps := ptsToU128 inPtr dqIn (pt.X.l1 ++ pt.X.l0) ∗
      ptsToU128 (inPtr + 16#64) dqIn (pt.X.l3 ++ pt.X.l2) ∗ ptsToU64 (inPtr + 32#64) dqIn pt.X.l4 ∗
      ptsToU128 (inPtr + 40#64) dqIn (pt.Y.l1 ++ pt.Y.l0) ∗
      ptsToU128 (inPtr + 56#64) dqIn (pt.Y.l3 ++ pt.Y.l2) ∗ ptsToU64 (inPtr + 72#64) dqIn pt.Y.l4 ∗
      ptsTo (inPtr + 80#64) dqIn (fe51Bytes pt.Z))
    outPtr XX YY ZZ B (edAdd P P)
    { rb with x8 := outPtr, x0 := inPtr } rbMid hout_lit hsp hsp_bound hvalid
    (by subst hrbM; rfl) (by subst hrbM; rfl) (by subst hrbM; rfl) (by subst hrbM; rfl)
    (by subst hrbM; rfl) (by subst hrbM; rfl) (by subst hrbM; rfl) (by subst hrbM; rfl) hsimd
  dsimp only [saved320] at hstep
  exact Reaches.conseq (by sep_perm)
    (fun _ => Carbon.sepConj_mono_right _ (Carbon.sepExists_mono fun _ => by sep_perm))
    (reaches_forget2_after6 (f1 := ZZ) (f2 := fe51Add pt.Y pt.X) hstep)

/-! ## 3. `<&EdwardsPoint as Add<&AffineNielsPoint>>::add` -/

set_option maxHeartbeats 400000 in
private theorem ed_add_affine_niels_epilogue {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctxMul inProps : SepProp}
  (outPtr selfPtr : BitVec 64) (dqSelf : Dfrac) (PP MM Txy2d ptZ : Fe51) (R : EdPoint)
    (rb0 rbMid : MachineRegs) (hout_lit : outPtr.toNat ≤ 18446744073709551456)
    (bself80 : (selfPtr + 80#64).toNat ≤ 18446744073709551576)
    (hsp_al : rb0.sp.toNat % 16 = 0) (hsp_bnd : 304 ≤ rb0.sp.toNat)
    (hvalid : Completed51Valid
      ⟨fe51Sub PP MM, fe51Add MM PP, fe51Add (fe51Double ptZ) Txy2d, fe51Sub (fe51Double ptZ) Txy2d⟩ R)
    (hx19 : rbMid.x19 = outPtr) (hx20 : rbMid.x20 = selfPtr)
    (hx22 : rbMid.x22 = 36028797018963952#64) (hx23 : rbMid.x23 = 19#64)
    (hx24 : rbMid.x24 = 36028797018963664#64) (hx29 : rbMid.x29 = rb0.sp - 304#64 + 208#64)
    (hspM : rbMid.sp = rb0.sp - 304#64) (hsimd : SimdLow8 rb0 rbMid) :
    Reaches onExit
      (pl.atomAddr
        rNvXsd_NtNtNtCsk1SDsd9Puwl_16curve25519_dalek7backend6serial12curve_modelsRNtNtBb_7edwards12EdwardsPointINtNtNtCs2kXltWtc1W_4core3ops5arith3AddRNtB5_16AffineNielsPointE3addAtom.id +
        0x104#64)
      ((CodeAtomLoaded
          rNvXsd_NtNtNtCsk1SDsd9Puwl_16curve25519_dalek7backend6serial12curve_modelsRNtNtBb_7edwards12EdwardsPointINtNtNtCs2kXltWtc1W_4core3ops5arith3AddRNtB5_16AffineNielsPointE3addAtom
          pl ∗ ctxMul) ∗
       regsOwn rbMid ∗ StackBelow (rb0.sp - 304#64) 224 ∗
       ptsToUninit (rb0.sp - 304#64) 40 ∗ ptsToUninit (rb0.sp - 304#64 + 40#64) 40 ∗
       ptsTo (rb0.sp - 304#64 + 80#64) .full (fe51Bytes PP) ∗ ptsTo (rb0.sp - 304#64 + 120#64) .full (fe51Bytes MM) ∗
       ptsTo (rb0.sp - 304#64 + 160#64) .full (fe51Bytes Txy2d) ∗ ptsToUninit (rb0.sp - 304#64 + 200#64) 8 ∗
       saved304 rb0 ∗ ptsToUninit outPtr 160 ∗ ptsTo (selfPtr + 80#64) dqSelf (fe51Bytes ptZ) ∗ inProps)
      (fun pc' => ⌜pc' = rb0.x30⌝ ∗ sepExists fun rb' =>
        ⌜CalleeSavedPreserved rb0 rb'⌝ ∗ regsOwn rb' ∗ StackBelow rb0.sp 528 ∗
        (sepExists fun out : Completed51Point =>
          ⌜Completed51Valid out R⌝ ∗ ptsTo outPtr .full (completed51Bytes out)) ∗
        ptsTo (selfPtr + 80#64) dqSelf (fe51Bytes ptZ) ∗ inProps) := by
  dsimp only [saved304]; obtain ⟨hv8, hv9, hv10, hv11, hv12, hv13, hv14, hv15⟩ := hsimd
  have hrbM : rbMid = { rbMid with
      x19 := outPtr, x20 := selfPtr, x22 := 36028797018963952#64, x23 := 19#64,
      x24 := 36028797018963664#64, x29 := rb0.sp - 304#64 + 208#64, sp := rb0.sp - 304#64 } := by
    cases rbMid; dsimp only at hx19 hx20 hx22 hx23 hx24 hx29 hspM
    subst hx19 hx20 hx22 hx23 hx24 hx29 hspM; rfl
  rw [hrbM]; clear hrbM; have hhid_v := hide_intro hvalid; clear hvalid
  conv =>
    arg 3; arg 2; arg 2
    rw [ptsTo_fe51Bytes_eq (rb0.sp - 304#64 + 80#64), ptsTo_fe51Bytes_eq (rb0.sp - 304#64 + 120#64),
        ptsTo_fe51Bytes_eq (rb0.sp - 304#64 + 160#64), ptsTo_fe51Bytes_eq (selfPtr + 80#64),
        ptsToUninit_160_split16 outPtr]
    dsimp only [fe51PtsTo]; simp only [BitVec.add_assoc]
  sym_block; sym_stack_free
  let outVal : Completed51Point :=
    ⟨fe51Sub PP MM, fe51Add MM PP, fe51Add (fe51Double ptZ) Txy2d, fe51Sub (fe51Double ptZ) Txy2d⟩
  refine finish_completed_ret (outVal := outVal) (hide_elim hhid_v) ?_
  conv =>
    arg 4; intro pc'
    rw [ptsTo_completed51Bytes_stp10 outPtr .full outVal, ptsTo_fe51Bytes_eq (selfPtr + 80#64)]
    dsimp only [outVal]; rw [← fe51Add_comm Txy2d (fe51Double ptZ)]
    dsimp only [fe51PtsTo, fe51Sub, fe51WeakReduce, fe51Add, fe51Double]
    simp only [lit_bias16_0, lit_bias16_k, lit_mask51, bv64_sub_add_eq,
      bv64_zext32_trunc32_shr51, zext64_trunc32_19, BitVec.add_assoc]
  conv =>
    arg 3; arg 2; arg 2
    simp only [lit_bias16_0, lit_bias16_k, lit_mask51, bv64_sub_add_eq,
      bv64_zext32_trunc32_shr51, zext64_trunc32_19, BitVec.add_assoc]
  sym_ret

set_option maxHeartbeats 400000 in
theorem ed_add_affine_niels_atom_ok (onExit : ProcessOutcome → Prop) (pl : LinkPlacement)
    {ctxMul : SepProp} [SepPersistent ctxMul]
    (outPtr selfPtr otherPtr : BitVec 64) (dqSelf dqOther : Dfrac)
    (pt : Ed51Point) (n : AffineNiels51) (P Q : EdPoint)
    (hMul : ∀ (dst pA pB : BitVec 64) (dA dB : Dfrac) (a b : Fe51),
      AbiCallOk onExit (pl.symAddr fe51MulSym) ctxMul (fe51MulSpec dst pA pB dA dB a b))
    (hven : ∀ off ∈ edAffineNielsCallOffsets,
      pl.veneerAt
        rNvXsd_NtNtNtCsk1SDsd9Puwl_16curve25519_dalek7backend6serial12curve_modelsRNtNtBb_7edwards12EdwardsPointINtNtNtCs2kXltWtc1W_4core3ops5arith3AddRNtB5_16AffineNielsPointE3addAtom.id
        off = none) :
    AbiCallOk onExit
      (pl.atomAddr
        rNvXsd_NtNtNtCsk1SDsd9Puwl_16curve25519_dalek7backend6serial12curve_modelsRNtNtBb_7edwards12EdwardsPointINtNtNtCs2kXltWtc1W_4core3ops5arith3AddRNtB5_16AffineNielsPointE3addAtom.id)
      (CodeAtomLoaded
          rNvXsd_NtNtNtCsk1SDsd9Puwl_16curve25519_dalek7backend6serial12curve_modelsRNtNtBb_7edwards12EdwardsPointINtNtNtCs2kXltWtc1W_4core3ops5arith3AddRNtB5_16AffineNielsPointE3addAtom
          pl ∗ ctxMul)
      (edAddAffineNielsSpec outPtr selfPtr otherPtr dqSelf dqOther pt n P Q) := by
  have hmul := affine_mul_call hMul hven
  apply AbiCallOk.of_exact_stack; intro rb hsp
  dsimp only [edAddAffineNielsSpec]
  sym_open_inv as ⟨hx8, hx0, hx1, hpt, hn, hout_bnd, hself_bnd, hother_bnd⟩
  have hrb : rb = { rb with x8 := outPtr, x0 := selfPtr, x1 := otherPtr } := by
    cases rb; dsimp only at hx8 hx0 hx1; subst hx8 hx0 hx1; rfl
  rw [hrb]; clear hrb hx8 hx0 hx1; dsimp only at hsp ⊢
  have h264 : (2 ^ 64 : Nat) = 18446744073709551616 := by decide
  have hout_lit : outPtr.toNat ≤ 18446744073709551456 := by omega
  have bself80 := ptr_off_bnd (off := 80#64) hself_bnd; have bself120 := ptr_off_bnd (off := 120#64) hself_bnd
  have bother0 : otherPtr.toNat ≤ 18446744073709551576 := by omega
  have bother40 := ptr_off_bnd (off := 40#64) hother_bnd; have bother80 := ptr_off_bnd (off := 80#64) hother_bnd
  clear hout_bnd hself_bnd hother_bnd; have hhid_in := hide_pair hpt hn; clear hpt hn
  conv =>
    arg 3; arg 2; arg 2
    rw [ptsTo_ed51Bytes_eq selfPtr, ptsTo_affineNiels51Bytes_eq otherPtr]; dsimp only [ed51PtsTo]
    rw [ptsTo_fe51Bytes_eq selfPtr, ptsTo_fe51Bytes_eq (selfPtr + 40#64)]
    dsimp only [fe51PtsTo]; simp only [BitVec.add_assoc]
  sym_stack_alloc 304
  have hsp304 : (304#64 : BitVec 64).toNat ≤ rb.sp.toNat := by simp only [BitVec.toNat_ofNat]; omega
  have bs0 := slot_sp0_bnd hsp304; have bs40 := slot_sp_bnd (off := 40#64) hsp304
  have bs80 := slot_sp_bnd (off := 80#64) hsp304; have bs120 := slot_sp_bnd (off := 120#64) hsp304
  have bs160 := slot_sp_bnd (off := 160#64) hsp304
  conv => arg 3; rw [ptsToUninit_304_split (rb.sp - 304#64)]
  sym_block
  have hslot_add := join_fe51_add_stp
    (rb.sp - 304#64) (rb.sp - 304#64 + 16#64) (rb.sp - 304#64 + 32#64) pt.X pt.Y rfl rfl
  have hslot_sub := join_fe51_sub_stp
    (rb.sp - 304#64 + 40#64) (rb.sp - 304#64 + 56#64) (rb.sp - 304#64 + 72#64) pt.Y pt.X
    (by rw [BitVec.add_assoc]; rfl) (by rw [BitVec.add_assoc]; rfl)
  sep_rw [hslot_add, hslot_sub]
  have ha0 := (fe51Add_wide_of_tight (hide_elim hhid_in).1.1.1 (hide_elim hhid_in).1.1.2.1).1
  have hb0 := Field51Base.Fe51Tight.toWide (hide_elim hhid_in).2.1.1
  sym_call (hmul 0xe0 (by decide) (rb.sp - 304#64 + 80#64) (rb.sp - 304#64) otherPtr
    .full dqOther (fe51Add pt.X pt.Y) n.y_plus_x)
  clear ha0 hb0; sym_open_inv as ⟨PP, hPP_t, hPP_fp⟩
  have hhid_PP := hide_pair hPP_t hPP_fp; clear hPP_t hPP_fp
  sym_block
  (conv => arg 3; arg 2; arg 1; simp only [sp_fp_sub_eq rb.sp 304#64 208#64 88#64 120#64])
  have ha1 := Field51Base.Fe51Tight.toWide
    (fe51Sub_props (Field51Base.Fe51Tight.toWide (hide_elim hhid_in).1.1.2.1)
      (Field51Base.Fe51Tight.toWide (hide_elim hhid_in).1.1.1)).1
  have hb1 := Field51Base.Fe51Tight.toWide (hide_elim hhid_in).2.1.2.1
  sym_call (hmul 0xf0 (by decide) (rb.sp - 304#64 + 120#64) (rb.sp - 304#64 + 40#64) (otherPtr + 40#64)
    .full dqOther (fe51Sub pt.Y pt.X) n.y_minus_x)
  clear ha1 hb1; sym_open_inv as ⟨MM, hMM_t, hMM_fp⟩
  have hhid_MM := hide_pair hMM_t hMM_fp; clear hMM_t hMM_fp
  sym_block
  (conv => arg 3; arg 2; arg 1; simp only [sp_fp_sub_eq rb.sp 304#64 208#64 48#64 160#64])
  have ha2 := Field51Base.Fe51Tight.toWide (hide_elim hhid_in).1.1.2.2.2
  have hb2 := Field51Base.Fe51Tight.toWide (hide_elim hhid_in).2.1.2.2
  sym_call (hmul 0x100 (by decide) (rb.sp - 304#64 + 160#64) (selfPtr + 120#64) (otherPtr + 80#64)
    dqSelf dqOther pt.T n.xy2d)
  clear ha2 hb2; sym_open_inv as ⟨Txy2d, hTxy2d_t, hTxy2d_fp⟩
  have hvalid : Completed51Valid
      ⟨fe51Sub PP MM, fe51Add MM PP, fe51Add (fe51Double pt.Z) Txy2d,
       fe51Sub (fe51Double pt.Z) Txy2d⟩ (edAdd P Q) :=
    edAddAffineNiels_completed_valid (hide_elim hhid_in).1 (hide_elim hhid_in).2
      (hide_elim hhid_PP).1 (hide_elim hhid_MM).1 hTxy2d_t
      (hide_elim hhid_PP).2 (hide_elim hhid_MM).2 hTxy2d_fp
  clear hTxy2d_t hTxy2d_fp hhid_in hhid_PP hhid_MM
  conv =>
    arg 4; intro pc'
    rw [ptsTo_ed51Bytes_eq selfPtr, ptsTo_affineNiels51Bytes_eq otherPtr]; dsimp only [ed51PtsTo]
    rw [ptsTo_fe51Bytes_eq selfPtr, ptsTo_fe51Bytes_eq (selfPtr + 40#64)]
    dsimp only [fe51PtsTo]; simp only [BitVec.add_assoc]
  apply reaches_bind_regs; intro rbMid hrbM
  have hsimd : SimdLow8 { rb with x8 := outPtr, x0 := selfPtr, x1 := otherPtr } rbMid := by
    rw [hrbM]; clear hrbM; simp only [csp_iff, SimdLow8] at *; simp only [*, and_self]
  have hstep := ed_add_affine_niels_epilogue (onExit := onExit) (pl := pl) (ctxMul := ctxMul)
    (inProps := affineInProps selfPtr otherPtr dqSelf dqOther pt n)
    outPtr selfPtr dqSelf PP MM Txy2d pt.Z (edAdd P Q)
    { rb with x8 := outPtr, x0 := selfPtr, x1 := otherPtr } rbMid
    hout_lit bself80 hsp hsp_bound hvalid
    (by subst hrbM; rfl) (by subst hrbM; rfl) (by subst hrbM; rfl) (by subst hrbM; rfl)
    (by subst hrbM; rfl) (by subst hrbM; rfl) (by subst hrbM; rfl) hsimd
  dsimp only [saved304, affineInProps] at hstep
  exact Reaches.conseq (by sep_perm)
    (fun _ => Carbon.sepConj_mono_right _ (Carbon.sepExists_mono fun _ => by sep_perm))
    (reaches_forget2_after3 (f1 := fe51Add pt.X pt.Y) (f2 := fe51Sub pt.Y pt.X) hstep)

/-! ## 4. `<&EdwardsPoint as Sub<&AffineNielsPoint>>::sub` -/

set_option maxHeartbeats 400000 in
private theorem ed_sub_affine_niels_epilogue {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctxMul inProps : SepProp}
    (outPtr selfPtr : BitVec 64) (dqSelf : Dfrac) (PM MP Txy2d ptZ : Fe51) (R : EdPoint)
    (rb0 rbMid : MachineRegs) (hout_lit : outPtr.toNat ≤ 18446744073709551456)
    (bself80 : (selfPtr + 80#64).toNat ≤ 18446744073709551576)
    (hsp_al : rb0.sp.toNat % 16 = 0) (hsp_bnd : 304 ≤ rb0.sp.toNat)
    (hvalid : Completed51Valid
      ⟨fe51Sub PM MP, fe51Add MP PM, fe51Sub (fe51Double ptZ) Txy2d, fe51Add (fe51Double ptZ) Txy2d⟩ R)
    (hx19 : rbMid.x19 = outPtr) (hx20 : rbMid.x20 = selfPtr)
    (hx22 : rbMid.x22 = 36028797018963952#64) (hx23 : rbMid.x23 = 19#64)
    (hx24 : rbMid.x24 = 36028797018963664#64) (hx29 : rbMid.x29 = rb0.sp - 304#64 + 208#64)
    (hspM : rbMid.sp = rb0.sp - 304#64) (hsimd : SimdLow8 rb0 rbMid) :
    Reaches onExit
      (pl.atomAddr
        rNvXse_NtNtNtCsk1SDsd9Puwl_16curve25519_dalek7backend6serial12curve_modelsRNtNtBb_7edwards12EdwardsPointINtNtNtCs2kXltWtc1W_4core3ops5arith3SubRNtB5_16AffineNielsPointE3subAtom.id +
        0x104#64)
      ((CodeAtomLoaded
          rNvXse_NtNtNtCsk1SDsd9Puwl_16curve25519_dalek7backend6serial12curve_modelsRNtNtBb_7edwards12EdwardsPointINtNtNtCs2kXltWtc1W_4core3ops5arith3SubRNtB5_16AffineNielsPointE3subAtom
          pl ∗ ctxMul) ∗
       regsOwn rbMid ∗ StackBelow (rb0.sp - 304#64) 224 ∗
       ptsToUninit (rb0.sp - 304#64) 40 ∗ ptsToUninit (rb0.sp - 304#64 + 40#64) 40 ∗
       ptsTo (rb0.sp - 304#64 + 80#64) .full (fe51Bytes PM) ∗ ptsTo (rb0.sp - 304#64 + 120#64) .full (fe51Bytes MP) ∗
       ptsTo (rb0.sp - 304#64 + 160#64) .full (fe51Bytes Txy2d) ∗ ptsToUninit (rb0.sp - 304#64 + 200#64) 8 ∗
       saved304 rb0 ∗ ptsToUninit outPtr 160 ∗ ptsTo (selfPtr + 80#64) dqSelf (fe51Bytes ptZ) ∗ inProps)
      (fun pc' => ⌜pc' = rb0.x30⌝ ∗ sepExists fun rb' =>
        ⌜CalleeSavedPreserved rb0 rb'⌝ ∗ regsOwn rb' ∗ StackBelow rb0.sp 528 ∗
        (sepExists fun out : Completed51Point =>
          ⌜Completed51Valid out R⌝ ∗ ptsTo outPtr .full (completed51Bytes out)) ∗
        ptsTo (selfPtr + 80#64) dqSelf (fe51Bytes ptZ) ∗ inProps) := by
  dsimp only [saved304]; obtain ⟨hv8, hv9, hv10, hv11, hv12, hv13, hv14, hv15⟩ := hsimd
  have hrbM : rbMid = { rbMid with
      x19 := outPtr, x20 := selfPtr, x22 := 36028797018963952#64, x23 := 19#64,
      x24 := 36028797018963664#64, x29 := rb0.sp - 304#64 + 208#64, sp := rb0.sp - 304#64 } := by
    cases rbMid; dsimp only at hx19 hx20 hx22 hx23 hx24 hx29 hspM
    subst hx19 hx20 hx22 hx23 hx24 hx29 hspM; rfl
  rw [hrbM]; clear hrbM; have hhid_v := hide_intro hvalid; clear hvalid
  conv =>
    arg 3; arg 2; arg 2
    rw [ptsTo_fe51Bytes_eq (rb0.sp - 304#64 + 80#64), ptsTo_fe51Bytes_eq (rb0.sp - 304#64 + 120#64),
        ptsTo_fe51Bytes_eq (rb0.sp - 304#64 + 160#64), ptsTo_fe51Bytes_eq (selfPtr + 80#64),
        ptsToUninit_160_split16 outPtr]
    dsimp only [fe51PtsTo]; simp only [BitVec.add_assoc]
  sym_block; sym_stack_free
  let outVal : Completed51Point :=
    ⟨fe51Sub PM MP, fe51Add MP PM, fe51Sub (fe51Double ptZ) Txy2d, fe51Add (fe51Double ptZ) Txy2d⟩
  refine finish_completed_ret (outVal := outVal) (hide_elim hhid_v) ?_
  conv =>
    arg 4; intro pc'
    rw [ptsTo_completed51Bytes_stp10 outPtr .full outVal, ptsTo_fe51Bytes_eq (selfPtr + 80#64)]
    dsimp only [outVal]; rw [← fe51Add_comm Txy2d (fe51Double ptZ)]
    dsimp only [fe51PtsTo, fe51Sub, fe51WeakReduce, fe51Add, fe51Double]
    simp only [lit_bias16_0, lit_bias16_k, lit_mask51, bv64_sub_add_eq,
      bv64_zext32_trunc32_shr51, zext64_trunc32_19, BitVec.add_assoc]
  conv =>
    arg 3; arg 2; arg 2
    simp only [lit_bias16_0, lit_bias16_k, lit_mask51, bv64_sub_add_eq,
      bv64_zext32_trunc32_shr51, zext64_trunc32_19, BitVec.add_assoc]
  sym_ret

set_option maxHeartbeats 400000 in
theorem ed_sub_affine_niels_atom_ok (onExit : ProcessOutcome → Prop) (pl : LinkPlacement)
    {ctxMul : SepProp} [SepPersistent ctxMul]
    (outPtr selfPtr otherPtr : BitVec 64) (dqSelf dqOther : Dfrac)
    (pt : Ed51Point) (n : AffineNiels51) (P Q : EdPoint)
    (hMul : ∀ (dst pA pB : BitVec 64) (dA dB : Dfrac) (a b : Fe51),
      AbiCallOk onExit (pl.symAddr fe51MulSym) ctxMul (fe51MulSpec dst pA pB dA dB a b))
    (hven : ∀ off ∈ edAffineNielsCallOffsets,
      pl.veneerAt
        rNvXse_NtNtNtCsk1SDsd9Puwl_16curve25519_dalek7backend6serial12curve_modelsRNtNtBb_7edwards12EdwardsPointINtNtNtCs2kXltWtc1W_4core3ops5arith3SubRNtB5_16AffineNielsPointE3subAtom.id
        off = none) :
    AbiCallOk onExit
      (pl.atomAddr
        rNvXse_NtNtNtCsk1SDsd9Puwl_16curve25519_dalek7backend6serial12curve_modelsRNtNtBb_7edwards12EdwardsPointINtNtNtCs2kXltWtc1W_4core3ops5arith3SubRNtB5_16AffineNielsPointE3subAtom.id)
      (CodeAtomLoaded
          rNvXse_NtNtNtCsk1SDsd9Puwl_16curve25519_dalek7backend6serial12curve_modelsRNtNtBb_7edwards12EdwardsPointINtNtNtCs2kXltWtc1W_4core3ops5arith3SubRNtB5_16AffineNielsPointE3subAtom
          pl ∗ ctxMul)
      (edSubAffineNielsSpec outPtr selfPtr otherPtr dqSelf dqOther pt n P Q) := by
  have hmul := affine_mul_call hMul hven
  apply AbiCallOk.of_exact_stack; intro rb hsp
  dsimp only [edSubAffineNielsSpec]
  sym_open_inv as ⟨hx8, hx0, hx1, hpt, hn, hout_bnd, hself_bnd, hother_bnd⟩
  have hrb : rb = { rb with x8 := outPtr, x0 := selfPtr, x1 := otherPtr } := by
    cases rb; dsimp only at hx8 hx0 hx1; subst hx8 hx0 hx1; rfl
  rw [hrb]; clear hrb hx8 hx0 hx1; dsimp only at hsp ⊢
  have h264 : (2 ^ 64 : Nat) = 18446744073709551616 := by decide
  have hout_lit : outPtr.toNat ≤ 18446744073709551456 := by omega
  have bself80 := ptr_off_bnd (off := 80#64) hself_bnd; have bself120 := ptr_off_bnd (off := 120#64) hself_bnd
  have bother0 : otherPtr.toNat ≤ 18446744073709551576 := by omega
  have bother40 := ptr_off_bnd (off := 40#64) hother_bnd; have bother80 := ptr_off_bnd (off := 80#64) hother_bnd
  clear hout_bnd hself_bnd hother_bnd; have hhid_in := hide_pair hpt hn; clear hpt hn
  conv =>
    arg 3; arg 2; arg 2
    rw [ptsTo_ed51Bytes_eq selfPtr, ptsTo_affineNiels51Bytes_eq otherPtr]; dsimp only [ed51PtsTo]
    rw [ptsTo_fe51Bytes_eq selfPtr, ptsTo_fe51Bytes_eq (selfPtr + 40#64)]
    dsimp only [fe51PtsTo]; simp only [BitVec.add_assoc]
  sym_stack_alloc 304
  have hsp304 : (304#64 : BitVec 64).toNat ≤ rb.sp.toNat := by simp only [BitVec.toNat_ofNat]; omega
  have bs0 := slot_sp0_bnd hsp304; have bs40 := slot_sp_bnd (off := 40#64) hsp304
  have bs80 := slot_sp_bnd (off := 80#64) hsp304; have bs120 := slot_sp_bnd (off := 120#64) hsp304
  have bs160 := slot_sp_bnd (off := 160#64) hsp304
  conv => arg 3; rw [ptsToUninit_304_split (rb.sp - 304#64)]
  sym_block
  have hslot_add := join_fe51_add_stp
    (rb.sp - 304#64) (rb.sp - 304#64 + 16#64) (rb.sp - 304#64 + 32#64) pt.X pt.Y rfl rfl
  have hslot_sub := join_fe51_sub_stp
    (rb.sp - 304#64 + 40#64) (rb.sp - 304#64 + 56#64) (rb.sp - 304#64 + 72#64) pt.Y pt.X
    (by rw [BitVec.add_assoc]; rfl) (by rw [BitVec.add_assoc]; rfl)
  sep_rw [hslot_add, hslot_sub]
  have ha0 := (fe51Add_wide_of_tight (hide_elim hhid_in).1.1.1 (hide_elim hhid_in).1.1.2.1).1
  have hb0 := Field51Base.Fe51Tight.toWide (hide_elim hhid_in).2.1.2.1
  sym_call (hmul 0xe0 (by decide) (rb.sp - 304#64 + 80#64) (rb.sp - 304#64) (otherPtr + 40#64)
    .full dqOther (fe51Add pt.X pt.Y) n.y_minus_x)
  clear ha0 hb0; sym_open_inv as ⟨PM, hPM_t, hPM_fp⟩
  have hhid_PM := hide_pair hPM_t hPM_fp; clear hPM_t hPM_fp
  sym_block
  (conv => arg 3; arg 2; arg 1; simp only [sp_fp_sub_eq rb.sp 304#64 208#64 88#64 120#64])
  have ha1 := Field51Base.Fe51Tight.toWide
    (fe51Sub_props (Field51Base.Fe51Tight.toWide (hide_elim hhid_in).1.1.2.1)
      (Field51Base.Fe51Tight.toWide (hide_elim hhid_in).1.1.1)).1
  have hb1 := Field51Base.Fe51Tight.toWide (hide_elim hhid_in).2.1.1
  sym_call (hmul 0xf0 (by decide) (rb.sp - 304#64 + 120#64) (rb.sp - 304#64 + 40#64) otherPtr
    .full dqOther (fe51Sub pt.Y pt.X) n.y_plus_x)
  clear ha1 hb1; sym_open_inv as ⟨MP, hMP_t, hMP_fp⟩
  have hhid_MP := hide_pair hMP_t hMP_fp; clear hMP_t hMP_fp
  sym_block
  (conv => arg 3; arg 2; arg 1; simp only [sp_fp_sub_eq rb.sp 304#64 208#64 48#64 160#64])
  have ha2 := Field51Base.Fe51Tight.toWide (hide_elim hhid_in).1.1.2.2.2
  have hb2 := Field51Base.Fe51Tight.toWide (hide_elim hhid_in).2.1.2.2
  sym_call (hmul 0x100 (by decide) (rb.sp - 304#64 + 160#64) (selfPtr + 120#64) (otherPtr + 80#64)
    dqSelf dqOther pt.T n.xy2d)
  clear ha2 hb2; sym_open_inv as ⟨Txy2d, hTxy2d_t, hTxy2d_fp⟩
  have hvalid : Completed51Valid
      ⟨fe51Sub PM MP, fe51Add MP PM, fe51Sub (fe51Double pt.Z) Txy2d,
       fe51Add (fe51Double pt.Z) Txy2d⟩ (edSub P Q) :=
    edSubAffineNiels_completed_valid (hide_elim hhid_in).1 (hide_elim hhid_in).2
      (hide_elim hhid_PM).1 (hide_elim hhid_MP).1 hTxy2d_t
      (hide_elim hhid_PM).2 (hide_elim hhid_MP).2 hTxy2d_fp
  clear hTxy2d_t hTxy2d_fp hhid_in hhid_PM hhid_MP
  conv =>
    arg 4; intro pc'
    rw [ptsTo_ed51Bytes_eq selfPtr, ptsTo_affineNiels51Bytes_eq otherPtr]; dsimp only [ed51PtsTo]
    rw [ptsTo_fe51Bytes_eq selfPtr, ptsTo_fe51Bytes_eq (selfPtr + 40#64)]
    dsimp only [fe51PtsTo]; simp only [BitVec.add_assoc]
  apply reaches_bind_regs; intro rbMid hrbM
  have hsimd : SimdLow8 { rb with x8 := outPtr, x0 := selfPtr, x1 := otherPtr } rbMid := by
    rw [hrbM]; clear hrbM; simp only [csp_iff, SimdLow8] at *; simp only [*, and_self]
  have hstep := ed_sub_affine_niels_epilogue (onExit := onExit) (pl := pl) (ctxMul := ctxMul)
    (inProps := affineInProps selfPtr otherPtr dqSelf dqOther pt n)
    outPtr selfPtr dqSelf PM MP Txy2d pt.Z (edSub P Q)
    { rb with x8 := outPtr, x0 := selfPtr, x1 := otherPtr } rbMid
    hout_lit bself80 hsp hsp_bound hvalid
    (by subst hrbM; rfl) (by subst hrbM; rfl) (by subst hrbM; rfl) (by subst hrbM; rfl)
    (by subst hrbM; rfl) (by subst hrbM; rfl) (by subst hrbM; rfl) hsimd
  dsimp only [saved304, affineInProps] at hstep
  exact Reaches.conseq (by sep_perm)
    (fun _ => Carbon.sepConj_mono_right _ (Carbon.sepExists_mono fun _ => by sep_perm))
    (reaches_forget2_after3 (f1 := fe51Add pt.X pt.Y) (f2 := fe51Sub pt.Y pt.X) hstep)

end LibsignalBinary.Proofs.Crypto.Curve25519.EdwardsModels
