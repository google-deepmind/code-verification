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
import LibsignalBinary.Proofs.Crypto.Curve25519.EdwardsMulMath

/-!
# Verification of `EdwardsPoint::mul_by_pow_2` (`EdwardsMulPow2`)

Proves `0-sorry` `AbiCallOk` contract `edwards_mul_by_pow_2_atom_ok` (`LibsignalBinary`).
-/

set_option autoImplicit false

public section

namespace LibsignalBinary.Proofs.Crypto.Curve25519.EdwardsMulPow2

open Arm64.Process (ProcessOutcome)
open Carbon (
  SepProp SepPersistent Dfrac MachineRegs AbiCallOk Reaches CalleeSavedPreserved
  regsOwn StackBelow ptsTo ptsToUninit ptsToU64 ptsToU128 sepExists
)
open Carbon.ObjLink (LinkPlacement CodeAtomLoaded)
open VerifiedLibraries.Common (EdPoint edAdd)
open LibsignalBinary.Proofs.Crypto.Curve25519.Field51Base (Fe51 fe51Bytes fe51MulSym)
open LibsignalBinary.Proofs.Crypto.Curve25519.EdwardsDefs (
  Ed51Point ed51Bytes Ed51Valid Proj51Point proj51Bytes Proj51Valid
  completed51Bytes
)
open LibsignalBinary.Proofs.Crypto.Curve25519.EdwardsModelsDefs (
  fe51MulSpec projDoubleSpec edwardsMulByPow2Spec iterEdDouble projDoubleSym
)
open LibsignalBinary.Proofs.Crypto.Curve25519.EdwardsMulMath (
  ed51Valid_to_proj51Valid completed51_as_proj51_valid completed51_as_ed51_valid
  ptsTo_proj51_fields ptsTo_ed51_fields ptsTo_completed51_fields
  fe51Bytes_ptsToU128_eq proj51Bytes_ptsToSimd_eq reaches_forget_head
)
open LibsignalBinary.Generated.Crypto (
  rNvMsx_NtCsk1SDsd9Puwl_16curve25519_dalek7edwardsNtB5_12EdwardsPoint12mul_by_pow_2Atom
)

/-- Call-site byte offsets in `EdwardsPoint::mul_by_pow_2`. -/
@[expose] def mulByPow2CallOffsets : List Nat :=
  [0x70, 0x80, 0x90, 0xa0, 0xe0, 0xf0, 0x100, 0x110, 0x120]

private theorem reaches_bind_regs {onExit : ProcessOutcome → Prop} {pc : BitVec 64}
    {C R : SepProp} {rbExp : MachineRegs} {post : BitVec 64 → SepProp}
    (h : ∀ rbMid : MachineRegs, rbMid = rbExp →
      Reaches onExit pc (C ∗ regsOwn rbMid ∗ R) post) :
    Reaches onExit pc (C ∗ regsOwn rbExp ∗ R) post :=
  h rbExp rfl

private def SimdCalleeSaved (a b : MachineRegs) : Prop :=
  b.x23 = a.x23 ∧ b.x24 = a.x24 ∧ b.x25 = a.x25 ∧ b.x26 = a.x26 ∧ b.x27 = a.x27 ∧
  b.simd.v8.truncate 64 = a.simd.v8.truncate 64 ∧
  b.simd.v9.truncate 64 = a.simd.v9.truncate 64 ∧
  b.simd.v10.truncate 64 = a.simd.v10.truncate 64 ∧
  b.simd.v11.truncate 64 = a.simd.v11.truncate 64 ∧
  b.simd.v12.truncate 64 = a.simd.v12.truncate 64 ∧
  b.simd.v13.truncate 64 = a.simd.v13.truncate 64 ∧
  b.simd.v14.truncate 64 = a.simd.v14.truncate 64 ∧
  b.simd.v15.truncate 64 = a.simd.v15.truncate 64

private theorem simdCalleeSaved_refl (a : MachineRegs) : SimdCalleeSaved a a :=
  ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

private theorem sp512_x29_sub160 (sp : BitVec 64) :
    (sp - 64#64) - 160#64 = (sp - 512#64) + 288#64 := by
  rw [BitVec.sub_eq_add_neg, BitVec.sub_eq_add_neg, BitVec.sub_eq_add_neg,
      BitVec.add_assoc, BitVec.add_assoc]
  rfl

private theorem bv32_sub1_zext_trunc (m : Nat) :
    (BitVec.zeroExtend 64 (BitVec.ofNat 32 (m + 2) - 1#32)).truncate 32 =
      BitVec.ofNat 32 (m + 1) := by
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.truncate_eq_setWidth, BitVec.toNat_setWidth, BitVec.toNat_setWidth,
      BitVec.toNat_sub, BitVec.toNat_ofNat, BitVec.toNat_ofNat, BitVec.toNat_ofNat]
  omega

private theorem ptsTo_pair128_eq (ptr : BitVec 64) (dq : Dfrac) (q0 q1 : BitVec 128) :
    ptsTo ptr dq (Arm64.leBytes128 q0 ++ Arm64.leBytes128 q1) =
      (ptsToU128 ptr dq q0 ∗ ptsToU128 (ptr + 16#64) dq q1) := by
  have hl : ∀ v : BitVec 128, (Arm64.leBytes128 v).length = 16 := fun _ => by simp [Arm64.leBytes128]
  dsimp only [ptsToU128]
  rw [Carbon.ptsTo_append (by simp [hl]), hl]

private theorem reaches_forget2_after3 {onExit : ProcessOutcome → Prop} {pc : BitVec 64}
    {A B C R : SepProp} {a1 a2 : BitVec 64} {bs1 bs2 : List (BitVec 8)} {n1 n2 : Nat}
    {post : BitVec 64 → SepProp}
    (h1 : bs1.length = n1) (h2 : bs2.length = n2)
    (h : Reaches onExit pc (A ∗ B ∗ C ∗ ptsToUninit a1 n1 ∗ ptsToUninit a2 n2 ∗ R) post) :
    Reaches onExit pc (A ∗ B ∗ C ∗ ptsTo a1 .full bs1 ∗ ptsTo a2 .full bs2 ∗ R) post := by
  have hp1 : (A ∗ B ∗ C ∗ ptsTo a1 .full bs1 ∗ ptsTo a2 .full bs2 ∗ R) ⊢
      (ptsTo a1 .full bs1 ∗ (ptsTo a2 .full bs2 ∗ (A ∗ B ∗ C ∗ R))) := by sep_perm
  refine Reaches.mono_pre hp1 (reaches_forget_head h1 ?_)
  have hp2 : (ptsToUninit a1 n1 ∗ (ptsTo a2 .full bs2 ∗ (A ∗ B ∗ C ∗ R))) ⊢
      (ptsTo a2 .full bs2 ∗ (ptsToUninit a1 n1 ∗ (A ∗ B ∗ C ∗ R))) := by sep_perm
  refine Reaches.mono_pre hp2 (reaches_forget_head h2 ?_)
  exact Reaches.mono_pre (by sep_perm) h

private theorem csp_simd_iff (a b : MachineRegs) :
    CalleeSavedPreserved a b ↔
      (b.x19 = a.x19 ∧ b.x20 = a.x20 ∧ b.x21 = a.x21 ∧ b.x22 = a.x22 ∧
       b.x23 = a.x23 ∧ b.x24 = a.x24 ∧ b.x25 = a.x25 ∧ b.x26 = a.x26 ∧
       b.x27 = a.x27 ∧ b.x28 = a.x28 ∧ b.x29 = a.x29 ∧ b.sp = a.sp ∧
       b.simd.v8.truncate 64 = a.simd.v8.truncate 64 ∧
       b.simd.v9.truncate 64 = a.simd.v9.truncate 64 ∧
       b.simd.v10.truncate 64 = a.simd.v10.truncate 64 ∧
       b.simd.v11.truncate 64 = a.simd.v11.truncate 64 ∧
       b.simd.v12.truncate 64 = a.simd.v12.truncate 64 ∧
       b.simd.v13.truncate 64 = a.simd.v13.truncate 64 ∧
       b.simd.v14.truncate 64 = a.simd.v14.truncate 64 ∧
       b.simd.v15.truncate 64 = a.simd.v15.truncate 64) := by
  constructor
  · rintro ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13, h14, h15, h16, h17, h18, h19, h20⟩
    exact ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13, h14, h15, h16, h17, h18, h19, h20⟩
  · rintro ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13, h14, h15, h16, h17, h18, h19, h20⟩
    exact ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13, h14, h15, h16, h17, h18, h19, h20⟩

private theorem ptsToUninit_160_split40 (ptr : BitVec 64) :
    ptsToUninit ptr 160 =
      (ptsToUninit ptr 40 ∗ ptsToUninit (ptr + 40#64) 40 ∗
       ptsToUninit (ptr + 80#64) 40 ∗ ptsToUninit (ptr + 120#64) 40) := by
  rw [Carbon.ptsToUninit_add (addr := ptr) (m := 120) (n := 40) (by decide),
      Carbon.ptsToUninit_add (addr := ptr) (m := 80) (n := 40) (by decide),
      Carbon.ptsToUninit_add (addr := ptr) (m := 40) (n := 40) (by decide)]
  simp only [Carbon.sepConj_assoc]

private theorem ptsToUninit_512_frame (b : BitVec 64) :
    ptsToUninit b 512 =
      (ptsToUninit b 160 ∗ ptsToUninit (b + 160#64) 120 ∗ ptsToUninit (b + 280#64) 8 ∗
       ptsToUninit (b + 288#64) 40 ∗ ptsToUninit (b + 328#64) 40 ∗
       ptsToUninit (b + 368#64) 40 ∗ ptsToUninit (b + 408#64) 40 ∗
       ptsToUninit (b + 448#64) 16 ∗ ptsToUninit (b + 464#64) 8 ∗
       ptsToUninit (b + 472#64) 8 ∗ ptsToUninit (b + 480#64) 16 ∗
       ptsToUninit (b + 496#64) 16) := by
  rw [Carbon.ptsToUninit_add (addr := b) (m := 496) (n := 16) (by decide),
      Carbon.ptsToUninit_add (addr := b) (m := 480) (n := 16) (by decide),
      Carbon.ptsToUninit_add (addr := b) (m := 472) (n := 8) (by decide),
      Carbon.ptsToUninit_add (addr := b) (m := 464) (n := 8) (by decide),
      Carbon.ptsToUninit_add (addr := b) (m := 448) (n := 16) (by decide),
      Carbon.ptsToUninit_add (addr := b) (m := 408) (n := 40) (by decide),
      Carbon.ptsToUninit_add (addr := b) (m := 368) (n := 40) (by decide),
      Carbon.ptsToUninit_add (addr := b) (m := 328) (n := 40) (by decide),
      Carbon.ptsToUninit_add (addr := b) (m := 288) (n := 40) (by decide),
      Carbon.ptsToUninit_add (addr := b) (m := 280) (n := 8) (by decide),
      Carbon.ptsToUninit_add (addr := b) (m := 160) (n := 120) (by decide)]
  simp only [Carbon.sepConj_assoc]

private theorem sp_sub64_sub448 (sp : BitVec 64) :
    (sp - 64#64) - 448#64 = sp - 512#64 := by
  rw [BitVec.sub_eq_add_neg, BitVec.sub_eq_add_neg, BitVec.sub_eq_add_neg, BitVec.add_assoc]; rfl

set_option maxHeartbeats 400000 in
private theorem mul_by_pow_2_from_0d4_reaches {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx]
    (outPtr selfPtr : BitVec 64) (dqSelf : Dfrac) (pt : Ed51Point)
    (acc : Proj51Point) (Q : EdPoint)
    (rbOrig rb : MachineRegs)
    (hcode : ctx ⊢ CodeAtomLoaded rNvMsx_NtCsk1SDsd9Puwl_16curve25519_dalek7edwardsNtB5_12EdwardsPoint12mul_by_pow_2Atom pl)
    (hdbl : ∀ off ∈ mulByPow2CallOffsets, ∀ dst src dIn p R,
      AbiCallOk onExit
        (pl.callTarget rNvMsx_NtCsk1SDsd9Puwl_16curve25519_dalek7edwardsNtB5_12EdwardsPoint12mul_by_pow_2Atom.id
          off (.sym "_RNvMsa_NtNtNtCsk1SDsd9Puwl_16curve25519_dalek7backend6serial12curve_modelsNtB5_15ProjectivePoint6double" false))
        ctx (projDoubleSpec dst src dIn p R))
    (hmul : ∀ off ∈ mulByPow2CallOffsets, ∀ dst pA pB dA dB a b,
      AbiCallOk onExit
        (pl.callTarget rNvMsx_NtCsk1SDsd9Puwl_16curve25519_dalek7edwardsNtB5_12EdwardsPoint12mul_by_pow_2Atom.id
          off (.sym "_RNvXs5_NtNtNtNtCsk1SDsd9Puwl_16curve25519_dalek7backend6serial3u645fieldRNtB5_14FieldElement51NtNtNtCs2kXltWtc1W_4core3ops5arith3Mul3mul" false))
        ctx (fe51MulSpec dst pA pB dA dB a b))
    (hacc : Proj51Valid acc Q)
    (hout_bnd : outPtr.toNat + 160 ≤ 2 ^ 64)
    (hsp_al : rbOrig.sp.toNat % 16 = 0)
    (hsp_bnd : 512 ≤ rbOrig.sp.toNat)
    (hx19 : rb.x19 = outPtr)
    (hx29 : rb.x29 = rbOrig.sp - 64#64)
    (hsp : rb.sp = rbOrig.sp - 512#64)
    (hsimd : SimdCalleeSaved rbOrig rb) :
    Reaches onExit
      (pl.atomAddr rNvMsx_NtCsk1SDsd9Puwl_16curve25519_dalek7edwardsNtB5_12EdwardsPoint12mul_by_pow_2Atom.id + 0x0d4#64)
      (ctx ∗ regsOwn rb ∗ StackBelow (rbOrig.sp - 512#64) 416 ∗
       ptsToUninit (rbOrig.sp - 512#64) 160 ∗
       ptsToUninit (rbOrig.sp - 512#64 + 288#64) 160 ∗
       ptsTo (rbOrig.sp - 512#64 + 160#64) .full (proj51Bytes acc) ∗
       ptsToUninit (rbOrig.sp - 512#64 + 280#64) 8 ∗
       ptsTo (rbOrig.sp - 512#64 + 448#64) .full (Arm64.leBytes64 rbOrig.x29 ++ Arm64.leBytes64 rbOrig.x30) ∗
       ptsToU64 (rbOrig.sp - 512#64 + 464#64) .full rbOrig.x28 ∗
       ptsToUninit (rbOrig.sp - 512#64 + 472#64) 8 ∗
       ptsTo (rbOrig.sp - 512#64 + 480#64) .full (Arm64.leBytes64 rbOrig.x22 ++ Arm64.leBytes64 rbOrig.x21) ∗
       ptsTo (rbOrig.sp - 512#64 + 496#64) .full (Arm64.leBytes64 rbOrig.x20 ++ Arm64.leBytes64 rbOrig.x19) ∗
       ptsToUninit outPtr 160 ∗
       ptsTo selfPtr dqSelf (ed51Bytes pt))
      (fun pc' =>
        ⌜pc' = rbOrig.x30⌝ ∗
        sepExists fun rb' =>
          ⌜CalleeSavedPreserved rbOrig rb'⌝ ∗
          regsOwn rb' ∗ StackBelow rbOrig.sp 928 ∗
          (sepExists fun out : Ed51Point =>
            ⌜Ed51Valid out (edAdd Q Q)⌝ ∗
            ptsTo outPtr .full (ed51Bytes out)) ∗
          ptsTo selfPtr dqSelf (ed51Bytes pt)) := by
  have hrb : rb = { rb with x19 := outPtr, x29 := rbOrig.sp - 64#64, sp := rbOrig.sp - 512#64 } := by
    cases rb; dsimp only at hx19 hx29 hsp; subst hx19 hx29 hsp; rfl
  rw [hrb]; clear hrb
  have htmp_eq : (rbOrig.sp - 64#64) - 160#64 = (rbOrig.sp - 512#64) + 288#64 := sp512_x29_sub160 rbOrig.sp
  have hcode' := hcode
  sym_block; rw [htmp_eq]
  sym_call (hdbl 0x0e0 (by decide) (rbOrig.sp - 512#64 + 288#64) (rbOrig.sp - 512#64 + 160#64) .full acc Q)
  sym_open_inv as ⟨c, hc_val⟩
  rw [ptsTo_completed51_fields (rbOrig.sp - 512#64 + 288#64) .full c, ptsToUninit_160_split40 outPtr]
  simp only [BitVec.add_assoc]
  have ⟨⟨hwX, hwY, hwZ, hwT⟩, _⟩ := hc_val
  sym_block; rw [htmp_eq]
  sym_call (hmul 0x0f0 (by decide) outPtr (rbOrig.sp - 512#64 + 288#64) (rbOrig.sp - 512#64 + 408#64) .full .full c.X c.T)
  sym_open_inv as ⟨X', hX't, hX'fp⟩
  sym_block
  sym_call (hmul 0x100 (by decide) (outPtr + 40#64) (rbOrig.sp - 512#64 + 328#64) (rbOrig.sp - 512#64 + 368#64) .full .full c.Y c.Z)
  sym_open_inv as ⟨Y', hY't, hY'fp⟩
  sym_block
  sym_call (hmul 0x110 (by decide) (outPtr + 80#64) (rbOrig.sp - 512#64 + 368#64) (rbOrig.sp - 512#64 + 408#64) .full .full c.Z c.T)
  sym_open_inv as ⟨Z', hZ't, hZ'fp⟩
  sym_block; rw [htmp_eq]
  sym_call (hmul 0x120 (by decide) (outPtr + 120#64) (rbOrig.sp - 512#64 + 288#64) (rbOrig.sp - 512#64 + 328#64) .full .full c.X c.Y)
  sym_open_inv as ⟨T', hT't, hT'fp⟩
  let outPt : Ed51Point := ⟨X', Y', Z', T'⟩
  have hout_valid : Ed51Valid outPt (edAdd Q Q) :=
    completed51_as_ed51_valid hc_val hX't hX'fp hY't hY'fp hZ't hZ'fp hT't hT'fp
  sym_block
  apply reaches_bind_regs; intro rbExit hrbExit
  have hsimd_exit : SimdCalleeSaved rbOrig rbExit := by
    rw [hrbExit]; clear hrbExit
    simp only [csp_simd_iff, SimdCalleeSaved] at *
    simp only [*, and_self]
  obtain ⟨hx23, hx24, hx25, hx26, hx27, hv8, hv9, hv10, hv11, hv12, hv13, hv14, hv15⟩ := hsimd_exit
  have hout_join := (ptsTo_ed51_fields outPtr .full outPt).symm
  sep_rw [hout_join]
  refine Reaches.bupd_left
    (Q := StackBelow (rbOrig.sp - 512#64) 416 ∗
          ptsToUninit (rbOrig.sp - 512#64) 512 ∗
          ctx ∗ regsOwn rbExit ∗
          ptsTo outPtr .full (ed51Bytes outPt) ∗
          ptsTo selfPtr dqSelf (ed51Bytes pt))
    (by
      rw [ptsToUninit_512_frame (rbOrig.sp - 512#64)]
      dsimp only [ptsToU64]
      sep_frame <;> simp [EdwardsDefs.length_proj51Bytes, Field51Base.length_fe51Bytes, Arm64.leBytes64])
    (Carbon.Reaches.free_stack_frame_uninit_eq hsp_bnd (by rfl : 416 + 512 = 928) ?_)
  rw [hrbExit] at hx23 hx24 hx25 hx26 hx27 hv8 hv9 hv10 hv11 hv12 hv13 hv14 hv15 ⊢
  refine Reaches.mono_post
    (post' := fun pc' =>
      ⌜pc' = rbOrig.x30⌝ ∗
      sepExists fun rb' =>
        ⌜CalleeSavedPreserved rbOrig rb'⌝ ∗
        regsOwn rb' ∗ StackBelow rbOrig.sp 928 ∗
        ptsTo outPtr .full (ed51Bytes outPt) ∗
        ptsTo selfPtr dqSelf (ed51Bytes pt))
    ?hpost ?hreach
  case hreach =>
    sym_ret
  case hpost =>
    intro pc'
    refine Carbon.sepConj_mono_right _ (Carbon.sepExists_mono fun rb' => ?_)
    refine Carbon.sepConj_mono_right _ (Carbon.sepConj_mono_right _ (Carbon.sepConj_mono_right _ ?_))
    refine Carbon.sepConj_mono_left _ ?_
    exact Carbon.Entails.trans
      (Carbon.pure_sepConj_intro_left hout_valid Carbon.Entails.rfl)
      (Carbon.sepExists_intro (fun y => ⌜Ed51Valid y (edAdd Q Q)⌝ ∗ ptsTo outPtr .full (ed51Bytes y)) outPt)

set_option maxHeartbeats 400000 in
private theorem mul_by_pow_2_step_reaches {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx]
    (m : Nat) (outPtr selfPtr : BitVec 64) (dqSelf : Dfrac) (pt : Ed51Point)
    (acc : Proj51Point) (Q : EdPoint)
    (rbOrig rb : MachineRegs)
    (hcode : ctx ⊢ CodeAtomLoaded rNvMsx_NtCsk1SDsd9Puwl_16curve25519_dalek7edwardsNtB5_12EdwardsPoint12mul_by_pow_2Atom pl)
    (hdbl : ∀ off ∈ mulByPow2CallOffsets, ∀ dst src dIn p R,
      AbiCallOk onExit
        (pl.callTarget rNvMsx_NtCsk1SDsd9Puwl_16curve25519_dalek7edwardsNtB5_12EdwardsPoint12mul_by_pow_2Atom.id
          off (.sym "_RNvMsa_NtNtNtCsk1SDsd9Puwl_16curve25519_dalek7backend6serial12curve_modelsNtB5_15ProjectivePoint6double" false))
        ctx (projDoubleSpec dst src dIn p R))
    (hmul : ∀ off ∈ mulByPow2CallOffsets, ∀ dst pA pB dA dB a b,
      AbiCallOk onExit
        (pl.callTarget rNvMsx_NtCsk1SDsd9Puwl_16curve25519_dalek7edwardsNtB5_12EdwardsPoint12mul_by_pow_2Atom.id
          off (.sym "_RNvXs5_NtNtNtNtCsk1SDsd9Puwl_16curve25519_dalek7backend6serial3u645fieldRNtB5_14FieldElement51NtNtNtCs2kXltWtc1W_4core3ops5arith3Mul3mul" false))
        ctx (fe51MulSpec dst pA pB dA dB a b))
    (hm_lt : m + 2 < 2 ^ 32)
    (hacc : Proj51Valid acc Q)
    (hout_bnd : outPtr.toNat + 160 ≤ 2 ^ 64)
    (hsp_al : rbOrig.sp.toNat % 16 = 0)
    (hsp_bnd : 512 ≤ rbOrig.sp.toNat)
    (hx19 : rb.x19 = outPtr)
    (hx20 : rb.x20.truncate 32 = BitVec.ofNat 32 (m + 1))
    (hx21 : rb.x21 = rbOrig.sp - 512#64)
    (hx22 : rb.x22 = rbOrig.sp - 512#64 + 288#64)
    (hx29 : rb.x29 = rbOrig.sp - 64#64)
    (hsp : rb.sp = rbOrig.sp - 512#64)
    (hsimd : SimdCalleeSaved rbOrig rb)
    (hcont : m > 0 → ∀ nextAcc rbNext,
      Proj51Valid nextAcc (edAdd Q Q) →
      rbNext.x19 = outPtr →
      rbNext.x20.truncate 32 = BitVec.ofNat 32 m →
      rbNext.x21 = rbOrig.sp - 512#64 →
      rbNext.x22 = rbOrig.sp - 512#64 + 288#64 →
      rbNext.x29 = rbOrig.sp - 64#64 →
      rbNext.sp = rbOrig.sp - 512#64 →
      SimdCalleeSaved rbOrig rbNext →
      Reaches onExit
        (pl.atomAddr rNvMsx_NtCsk1SDsd9Puwl_16curve25519_dalek7edwardsNtB5_12EdwardsPoint12mul_by_pow_2Atom.id + 0x068#64)
        (ctx ∗ regsOwn rbNext ∗ StackBelow (rbOrig.sp - 512#64) 416 ∗
         ptsToUninit (rbOrig.sp - 512#64) 160 ∗
         ptsToUninit (rbOrig.sp - 512#64 + 288#64) 160 ∗
         ptsTo (rbOrig.sp - 512#64 + 160#64) .full (proj51Bytes nextAcc) ∗
         ptsToUninit (rbOrig.sp - 512#64 + 280#64) 8 ∗
         ptsTo (rbOrig.sp - 512#64 + 448#64) .full (Arm64.leBytes64 rbOrig.x29 ++ Arm64.leBytes64 rbOrig.x30) ∗
         ptsToU64 (rbOrig.sp - 512#64 + 464#64) .full rbOrig.x28 ∗
         ptsToUninit (rbOrig.sp - 512#64 + 472#64) 8 ∗
         ptsTo (rbOrig.sp - 512#64 + 480#64) .full (Arm64.leBytes64 rbOrig.x22 ++ Arm64.leBytes64 rbOrig.x21) ∗
         ptsTo (rbOrig.sp - 512#64 + 496#64) .full (Arm64.leBytes64 rbOrig.x20 ++ Arm64.leBytes64 rbOrig.x19) ∗
         ptsToUninit outPtr 160 ∗
         ptsTo selfPtr dqSelf (ed51Bytes pt))
        (fun pc' =>
          ⌜pc' = rbOrig.x30⌝ ∗
          sepExists fun rb' =>
            ⌜CalleeSavedPreserved rbOrig rb'⌝ ∗
            regsOwn rb' ∗ StackBelow rbOrig.sp 928 ∗
            (sepExists fun out : Ed51Point =>
              ⌜Ed51Valid out (iterEdDouble (m + 2) Q)⌝ ∗
              ptsTo outPtr .full (ed51Bytes out)) ∗
            ptsTo selfPtr dqSelf (ed51Bytes pt))) :
    Reaches onExit
      (pl.atomAddr rNvMsx_NtCsk1SDsd9Puwl_16curve25519_dalek7edwardsNtB5_12EdwardsPoint12mul_by_pow_2Atom.id + 0x068#64)
      (ctx ∗ regsOwn rb ∗ StackBelow (rbOrig.sp - 512#64) 416 ∗
       ptsToUninit (rbOrig.sp - 512#64) 160 ∗
       ptsToUninit (rbOrig.sp - 512#64 + 288#64) 160 ∗
       ptsTo (rbOrig.sp - 512#64 + 160#64) .full (proj51Bytes acc) ∗
       ptsToUninit (rbOrig.sp - 512#64 + 280#64) 8 ∗
       ptsTo (rbOrig.sp - 512#64 + 448#64) .full (Arm64.leBytes64 rbOrig.x29 ++ Arm64.leBytes64 rbOrig.x30) ∗
       ptsToU64 (rbOrig.sp - 512#64 + 464#64) .full rbOrig.x28 ∗
       ptsToUninit (rbOrig.sp - 512#64 + 472#64) 8 ∗
       ptsTo (rbOrig.sp - 512#64 + 480#64) .full (Arm64.leBytes64 rbOrig.x22 ++ Arm64.leBytes64 rbOrig.x21) ∗
       ptsTo (rbOrig.sp - 512#64 + 496#64) .full (Arm64.leBytes64 rbOrig.x20 ++ Arm64.leBytes64 rbOrig.x19) ∗
       ptsToUninit outPtr 160 ∗
       ptsTo selfPtr dqSelf (ed51Bytes pt))
      (fun pc' =>
        ⌜pc' = rbOrig.x30⌝ ∗
        sepExists fun rb' =>
          ⌜CalleeSavedPreserved rbOrig rb'⌝ ∗
          regsOwn rb' ∗ StackBelow rbOrig.sp 928 ∗
          (sepExists fun out : Ed51Point =>
            ⌜Ed51Valid out (iterEdDouble (m + 2) Q)⌝ ∗
            ptsTo outPtr .full (ed51Bytes out)) ∗
          ptsTo selfPtr dqSelf (ed51Bytes pt)) := by
  have hrb : rb = { rb with
      x19 := outPtr, x21 := rbOrig.sp - 512#64, x22 := rbOrig.sp - 512#64 + 288#64,
      x29 := rbOrig.sp - 64#64, sp := rbOrig.sp - 512#64 } := by
    cases rb; dsimp only at hx19 hx21 hx22 hx29 hsp; subst hx19 hx21 hx22 hx29 hsp; rfl
  rw [hrb]; clear hrb
  have htmp_eq : (rbOrig.sp - 64#64) - 160#64 = (rbOrig.sp - 512#64) + 288#64 := sp512_x29_sub160 rbOrig.sp
  sym_block
  sym_call (hdbl 0x070 (by decide) (rbOrig.sp - 512#64) (rbOrig.sp - 512#64 + 160#64) .full acc Q)
  sym_open_inv as ⟨c, hc_val⟩
  rw [ptsTo_completed51_fields (rbOrig.sp - 512#64) .full c,
      ptsToUninit_160_split40 (rbOrig.sp - 512#64 + 288#64)]
  simp only [BitVec.add_assoc]
  have ⟨⟨hwX, hwY, hwZ, hwT⟩, _⟩ := hc_val
  sym_block; rw [htmp_eq]
  sym_call (hmul 0x080 (by decide) (rbOrig.sp - 512#64 + 288#64) (rbOrig.sp - 512#64) (rbOrig.sp - 512#64 + 120#64) .full .full c.X c.T)
  sym_open_inv as ⟨X', hX't, hX'fp⟩
  sym_block
  sym_call (hmul 0x090 (by decide) (rbOrig.sp - 512#64 + 328#64) (rbOrig.sp - 512#64 + 40#64) (rbOrig.sp - 512#64 + 80#64) .full .full c.Y c.Z)
  sym_open_inv as ⟨Y', hY't, hY'fp⟩
  sym_block
  sym_call (hmul 0x0a0 (by decide) (rbOrig.sp - 512#64 + 368#64) (rbOrig.sp - 512#64 + 80#64) (rbOrig.sp - 512#64 + 120#64) .full .full c.Z c.T)
  sym_open_inv as ⟨Z', hZ't, hZ'fp⟩
  let nextAcc : Proj51Point := ⟨X', Y', Z'⟩
  have hnext_val : Proj51Valid nextAcc (edAdd Q Q) :=
    completed51_as_proj51_valid hc_val hX't hX'fp hY't hY'fp hZ't hZ'fp
  have hjoin_tmp := (ptsTo_proj51_fields (rbOrig.sp - 512#64 + 288#64) .full nextAcc).symm
  simp only [BitVec.add_assoc] at hjoin_tmp
  sep_rw [hjoin_tmp]
  rw [proj51Bytes_ptsToSimd_eq (rbOrig.sp - 512#64 + 288#64) .full nextAcc,
      proj51Bytes_ptsToSimd_eq (rbOrig.sp - 512#64 + 160#64) .full acc]
  simp only [BitVec.add_assoc]
  sym_block
  have hjoin_c := (ptsTo_completed51_fields (rbOrig.sp - 512#64) .full c).symm
  have hjoin_288 := (proj51Bytes_ptsToSimd_eq (rbOrig.sp - 512#64 + 288#64) .full nextAcc).symm
  have hjoin_160 := (proj51Bytes_ptsToSimd_eq (rbOrig.sp - 512#64 + 160#64) .full nextAcc).symm
  simp only [BitVec.add_assoc] at hjoin_c hjoin_288 hjoin_160
  sep_rw [hjoin_c, hjoin_288, hjoin_160]
  have hu288 : ptsToUninit (rbOrig.sp - 512#64 + 288#64) 160 =
      (ptsToUninit (rbOrig.sp - 512#64 + 288#64) 120 ∗ ptsToUninit (rbOrig.sp - 512#64 + 408#64) 40) := by
    simpa [BitVec.add_assoc] using
      Carbon.ptsToUninit_add (addr := rbOrig.sp - 512#64 + 288#64) (m := 120) (n := 40) (by decide)
  sym_branch hbr
  · have hm_pos : m > 0 := by
      rcases m with _ | m'
      · rw [hx20] at hbr; exact absurd hbr (by decide)
      · omega
    apply reaches_bind_regs; intro rbNext hnext
    have hx20_next : rbNext.x20.truncate 32 = BitVec.ofNat 32 m := by
      rcases m with _ | m'
      · omega
      · rw [hnext]; dsimp only; rw [hx20]; exact bv32_sub1_zext_trunc m'
    have hsimd_next : SimdCalleeSaved rbOrig rbNext := by
      rw [hnext]; clear hnext
      simp only [csp_simd_iff, SimdCalleeSaved] at *
      simp only [*, and_self]
    have hr := hcont hm_pos nextAcc rbNext hnext_val
      (by rw [hnext]) hx20_next (by rw [hnext]) (by rw [hnext]) (by rw [hnext]) (by rw [hnext]) hsimd_next
    rw [hu288, Carbon.sepConj_assoc (ptsToUninit (rbOrig.sp - 512#64 + 288#64) 120)] at hr
    have hr' := reaches_forget2_after3
      (EdwardsDefs.length_completed51Bytes c) (EdwardsDefs.length_proj51Bytes nextAcc) hr
    exact Reaches.conseq (by sep_perm) (fun _ => Carbon.Entails.rfl) hr'
  · have hm0 : m = 0 := by
      rw [hx20] at hbr
      have ht := congrArg BitVec.toNat (bne_eq_false_iff_eq.mp hbr)
      simp only [BitVec.truncate_eq_setWidth, BitVec.toNat_setWidth, BitVec.toNat_ofNat] at ht; omega
    subst hm0
    apply reaches_bind_regs; intro rbNext hnext
    have hsimd_next : SimdCalleeSaved rbOrig rbNext := by
      rw [hnext]; clear hnext
      simp only [csp_simd_iff, SimdCalleeSaved] at *
      simp only [*, and_self]
    have hr := mul_by_pow_2_from_0d4_reaches outPtr selfPtr dqSelf pt nextAcc (edAdd Q Q)
      rbOrig rbNext hcode hdbl hmul hnext_val hout_bnd hsp_al hsp_bnd
      (by rw [hnext]) (by rw [hnext]) (by rw [hnext]) hsimd_next
    rw [hu288, Carbon.sepConj_assoc (ptsToUninit (rbOrig.sp - 512#64 + 288#64) 120)] at hr
    have hr' := reaches_forget2_after3
      (EdwardsDefs.length_completed51Bytes c) (EdwardsDefs.length_proj51Bytes nextAcc) hr
    exact Reaches.conseq (by sep_perm) (fun _ => Carbon.Entails.rfl) hr'

private theorem mul_by_pow_2_loop_reaches {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx]
    (m : Nat) (outPtr selfPtr : BitVec 64) (dqSelf : Dfrac) (pt : Ed51Point)
    (acc : Proj51Point) (Q : EdPoint)
    (rbOrig rb : MachineRegs)
    (hcode : ctx ⊢ CodeAtomLoaded rNvMsx_NtCsk1SDsd9Puwl_16curve25519_dalek7edwardsNtB5_12EdwardsPoint12mul_by_pow_2Atom pl)
    (hdbl : ∀ off ∈ mulByPow2CallOffsets, ∀ dst src dIn p R,
      AbiCallOk onExit
        (pl.callTarget rNvMsx_NtCsk1SDsd9Puwl_16curve25519_dalek7edwardsNtB5_12EdwardsPoint12mul_by_pow_2Atom.id
          off (.sym "_RNvMsa_NtNtNtCsk1SDsd9Puwl_16curve25519_dalek7backend6serial12curve_modelsNtB5_15ProjectivePoint6double" false))
        ctx (projDoubleSpec dst src dIn p R))
    (hmul : ∀ off ∈ mulByPow2CallOffsets, ∀ dst pA pB dA dB a b,
      AbiCallOk onExit
        (pl.callTarget rNvMsx_NtCsk1SDsd9Puwl_16curve25519_dalek7edwardsNtB5_12EdwardsPoint12mul_by_pow_2Atom.id
          off (.sym "_RNvXs5_NtNtNtNtCsk1SDsd9Puwl_16curve25519_dalek7backend6serial3u645fieldRNtB5_14FieldElement51NtNtNtCs2kXltWtc1W_4core3ops5arith3Mul3mul" false))
        ctx (fe51MulSpec dst pA pB dA dB a b))
    (hm_lt : m + 2 < 2 ^ 32)
    (hacc : Proj51Valid acc Q)
    (hout_bnd : outPtr.toNat + 160 ≤ 2 ^ 64)
    (hsp_al : rbOrig.sp.toNat % 16 = 0)
    (hsp_bnd : 512 ≤ rbOrig.sp.toNat)
    (hx19 : rb.x19 = outPtr)
    (hx20 : rb.x20.truncate 32 = BitVec.ofNat 32 (m + 1))
    (hx21 : rb.x21 = rbOrig.sp - 512#64)
    (hx22 : rb.x22 = rbOrig.sp - 512#64 + 288#64)
    (hx29 : rb.x29 = rbOrig.sp - 64#64)
    (hsp : rb.sp = rbOrig.sp - 512#64)
    (hsimd : SimdCalleeSaved rbOrig rb) :
    Reaches onExit
      (pl.atomAddr rNvMsx_NtCsk1SDsd9Puwl_16curve25519_dalek7edwardsNtB5_12EdwardsPoint12mul_by_pow_2Atom.id + 0x068#64)
      (ctx ∗ regsOwn rb ∗ StackBelow (rbOrig.sp - 512#64) 416 ∗
       ptsToUninit (rbOrig.sp - 512#64) 160 ∗
       ptsToUninit (rbOrig.sp - 512#64 + 288#64) 160 ∗
       ptsTo (rbOrig.sp - 512#64 + 160#64) .full (proj51Bytes acc) ∗
       ptsToUninit (rbOrig.sp - 512#64 + 280#64) 8 ∗
       ptsTo (rbOrig.sp - 512#64 + 448#64) .full (Arm64.leBytes64 rbOrig.x29 ++ Arm64.leBytes64 rbOrig.x30) ∗
       ptsToU64 (rbOrig.sp - 512#64 + 464#64) .full rbOrig.x28 ∗
       ptsToUninit (rbOrig.sp - 512#64 + 472#64) 8 ∗
       ptsTo (rbOrig.sp - 512#64 + 480#64) .full (Arm64.leBytes64 rbOrig.x22 ++ Arm64.leBytes64 rbOrig.x21) ∗
       ptsTo (rbOrig.sp - 512#64 + 496#64) .full (Arm64.leBytes64 rbOrig.x20 ++ Arm64.leBytes64 rbOrig.x19) ∗
       ptsToUninit outPtr 160 ∗
       ptsTo selfPtr dqSelf (ed51Bytes pt))
      (fun pc' =>
        ⌜pc' = rbOrig.x30⌝ ∗
        sepExists fun rb' =>
          ⌜CalleeSavedPreserved rbOrig rb'⌝ ∗
          regsOwn rb' ∗ StackBelow rbOrig.sp 928 ∗
          (sepExists fun out : Ed51Point =>
            ⌜Ed51Valid out (iterEdDouble (m + 2) Q)⌝ ∗
            ptsTo outPtr .full (ed51Bytes out)) ∗
          ptsTo selfPtr dqSelf (ed51Bytes pt)) := by
  induction m generalizing acc Q rb with
  | zero =>
    exact mul_by_pow_2_step_reaches 0 outPtr selfPtr dqSelf pt acc Q rbOrig rb
      hcode hdbl hmul hm_lt hacc hout_bnd hsp_al hsp_bnd hx19 hx20 hx21 hx22 hx29 hsp hsimd
      (fun h => absurd h (by decide))
  | succ m' ih =>
    exact mul_by_pow_2_step_reaches (m' + 1) outPtr selfPtr dqSelf pt acc Q rbOrig rb
      hcode hdbl hmul hm_lt hacc hout_bnd hsp_al hsp_bnd hx19 hx20 hx21 hx22 hx29 hsp hsimd
      (fun _ nextAcc rbNext hval hx19' hx20' hx21' hx22' hx29' hsp' hsimd' =>
        ih nextAcc (edAdd Q Q) rbNext (by omega) hval hx19' hx20' hx21' hx22' hx29' hsp' hsimd')

set_option maxHeartbeats 400000 in
/-- `AbiCallOk` contract for `EdwardsPoint::mul_by_pow_2`. -/
theorem edwards_mul_by_pow_2_atom_ok {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx]
    (outPtr selfPtr : BitVec 64) (dqSelf : Dfrac) (pt : Ed51Point) (P : EdPoint) (k : Nat)
    (hcode : ctx ⊢ CodeAtomLoaded rNvMsx_NtCsk1SDsd9Puwl_16curve25519_dalek7edwardsNtB5_12EdwardsPoint12mul_by_pow_2Atom pl)
    (hven : ∀ off ∈ mulByPow2CallOffsets,
      pl.veneerAt rNvMsx_NtCsk1SDsd9Puwl_16curve25519_dalek7edwardsNtB5_12EdwardsPoint12mul_by_pow_2Atom.id off = none := by
      decide)
    (hdouble : ∀ dst src dIn p Q,
      AbiCallOk onExit (pl.symAddr projDoubleSym) ctx (projDoubleSpec dst src dIn p Q))
    (hmul : ∀ dst pA pB dA dB a b,
      AbiCallOk onExit (pl.symAddr fe51MulSym) ctx (fe51MulSpec dst pA pB dA dB a b)) :
    AbiCallOk onExit
      (pl.atomAddr rNvMsx_NtCsk1SDsd9Puwl_16curve25519_dalek7edwardsNtB5_12EdwardsPoint12mul_by_pow_2Atom.id)
      ctx
      (edwardsMulByPow2Spec outPtr selfPtr dqSelf pt P k) := by
  have hdbl_site : ∀ off ∈ mulByPow2CallOffsets, ∀ dst src dIn p Q,
      AbiCallOk onExit
        (pl.callTarget rNvMsx_NtCsk1SDsd9Puwl_16curve25519_dalek7edwardsNtB5_12EdwardsPoint12mul_by_pow_2Atom.id
          off (.sym "_RNvMsa_NtNtNtCsk1SDsd9Puwl_16curve25519_dalek7backend6serial12curve_modelsNtB5_15ProjectivePoint6double" false))
        ctx (projDoubleSpec dst src dIn p Q) := by
    intro off hm dst src dIn p Q
    simpa [LinkPlacement.callTarget, hven off hm, LinkPlacement.targetBase, projDoubleSym] using
      hdouble dst src dIn p Q
  have hmul_site : ∀ off ∈ mulByPow2CallOffsets, ∀ dst pA pB dA dB a b,
      AbiCallOk onExit
        (pl.callTarget rNvMsx_NtCsk1SDsd9Puwl_16curve25519_dalek7edwardsNtB5_12EdwardsPoint12mul_by_pow_2Atom.id
          off (.sym "_RNvXs5_NtNtNtNtCsk1SDsd9Puwl_16curve25519_dalek7backend6serial3u645fieldRNtB5_14FieldElement51NtNtNtCs2kXltWtc1W_4core3ops5arith3Mul3mul" false))
        ctx (fe51MulSpec dst pA pB dA dB a b) := by
    intro off hm dst pA pB dA dB a b
    simpa [LinkPlacement.callTarget, hven off hm, LinkPlacement.targetBase, fe51MulSym] using
      hmul dst pA pB dA dB a b
  apply AbiCallOk.of_exact_stack
  intro rb hsp_al
  dsimp only [edwardsMulByPow2Spec]
  sym_open_inv as ⟨hx8, hx0, hx1, hk_pos, hk_lt, hpt_val, hout_bnd, _hself_bnd⟩
  rcases rb with ⟨x0, x1, x2, x3, x4, x5, x6, x7, x8, x9, x10, x11, x12, x13, x14, x15,
    x16, x17, x18, x19, x20, x21, x22, x23, x24, x25, x26, x27, x28, x29, x30, sp, pstate, fpsr, simd⟩
  dsimp only at hx8 hx0 hx1 hsp_al
  subst x8 x0
  sym_stack_alloc 512
  dsimp only at hsp_bound ⊢
  stack_frame split (sp - 512#64) [160, 32, 8, 16, 16, 8, 32, 8, 8, 160, 16, 8, 8, 16, 16]
  conv =>
    arg 3
    rw [ptsTo_ed51_fields selfPtr dqSelf pt,
        fe51Bytes_ptsToU128_eq selfPtr dqSelf pt.X,
        fe51Bytes_ptsToU128_eq (selfPtr + 40#64) dqSelf pt.Y,
        fe51Bytes_ptsToU128_eq (selfPtr + 80#64) dqSelf pt.Z]
    simp only [BitVec.add_assoc]
  let acc0 : Proj51Point := ⟨pt.X, pt.Y, pt.Z⟩
  have hacc0 : Proj51Valid acc0 P := ed51Valid_to_proj51Valid hpt_val
  sym_block
  rw [ptsTo_pair128_eq (sp - 512#64 + 160#64) .full,
      ptsTo_pair128_eq (sp - 512#64 + 240#64) .full]
  sym_branch hbr_eq
  · have hk1 : k = 1 := by
      rw [hx1] at hbr_eq
      have ht := congrArg BitVec.toNat (beq_iff_eq.mp hbr_eq)
      simp only [BitVec.truncate_eq_setWidth, BitVec.toNat_setWidth, BitVec.toNat_ofNat] at ht; omega
    subst hk1
    dsimp only [iterEdDouble]
    apply reaches_bind_regs; intro rbMid hmid
    have hsimd0 : SimdCalleeSaved
        { x0 := selfPtr, x1 := x1, x2 := x2, x3 := x3, x4 := x4, x5 := x5, x6 := x6, x7 := x7,
          x8 := outPtr, x9 := x9, x10 := x10, x11 := x11, x12 := x12, x13 := x13, x14 := x14,
          x15 := x15, x16 := x16, x17 := x17, x18 := x18, x19 := x19, x20 := x20, x21 := x21,
          x22 := x22, x23 := x23, x24 := x24, x25 := x25, x26 := x26, x27 := x27, x28 := x28,
          x29 := x29, x30 := x30, sp := sp, pstate := pstate, fpsr := fpsr, simd := simd }
        rbMid := by
      rw [hmid]; exact simdCalleeSaved_refl _
    have hreach0 := mul_by_pow_2_from_0d4_reaches outPtr selfPtr dqSelf pt acc0 P
      { x0 := selfPtr, x1 := x1, x2 := x2, x3 := x3, x4 := x4, x5 := x5, x6 := x6, x7 := x7,
        x8 := outPtr, x9 := x9, x10 := x10, x11 := x11, x12 := x12, x13 := x13, x14 := x14,
        x15 := x15, x16 := x16, x17 := x17, x18 := x18, x19 := x19, x20 := x20, x21 := x21,
        x22 := x22, x23 := x23, x24 := x24, x25 := x25, x26 := x26, x27 := x27, x28 := x28,
        x29 := x29, x30 := x30, sp := sp, pstate := pstate, fpsr := fpsr, simd := simd }
      rbMid hcode hdbl_site hmul_site hacc0 hout_bnd hsp_al hsp_bound
      (by rw [hmid]) (by rw [hmid]) (by rw [hmid]; exact sp_sub64_sub448 sp) hsimd0
    dsimp only at hreach0
    refine Reaches.conseq ?_ (fun _ => Carbon.Entails.rfl) hreach0
    rw [ptsTo_ed51_fields selfPtr dqSelf pt,
        fe51Bytes_ptsToU128_eq selfPtr dqSelf pt.X,
        fe51Bytes_ptsToU128_eq (selfPtr + 40#64) dqSelf pt.Y,
        fe51Bytes_ptsToU128_eq (selfPtr + 80#64) dqSelf pt.Z,
        ptsTo_proj51_fields (sp - 512#64 + 160#64) .full acc0,
        fe51Bytes_ptsToU128_eq (sp - 512#64 + 160#64) .full pt.X,
        fe51Bytes_ptsToU128_eq (sp - 512#64 + 160#64 + 40#64) .full pt.Y,
        fe51Bytes_ptsToU128_eq (sp - 512#64 + 160#64 + 80#64) .full pt.Z]
    simp only [BitVec.add_assoc]
    sep_perm
  · have hk_ne1 : k ≠ 1 := fun h => by
      subst h; rw [hx1] at hbr_eq; exact absurd hbr_eq (by decide)
    have hk_eq : k = (k - 2) + 2 := by omega
    rw [hk_eq]
    sym_block to 0x068
    apply reaches_bind_regs; intro rbMid hmid
    have htmp_eq : (sp - 64#64) - 160#64 = (sp - 512#64) + 288#64 := sp512_x29_sub160 sp
    have hsimd0 : SimdCalleeSaved
        { x0 := selfPtr, x1 := x1, x2 := x2, x3 := x3, x4 := x4, x5 := x5, x6 := x6, x7 := x7,
          x8 := outPtr, x9 := x9, x10 := x10, x11 := x11, x12 := x12, x13 := x13, x14 := x14,
          x15 := x15, x16 := x16, x17 := x17, x18 := x18, x19 := x19, x20 := x20, x21 := x21,
          x22 := x22, x23 := x23, x24 := x24, x25 := x25, x26 := x26, x27 := x27, x28 := x28,
          x29 := x29, x30 := x30, sp := sp, pstate := pstate, fpsr := fpsr, simd := simd }
        rbMid := by
      rw [hmid]; exact simdCalleeSaved_refl _
    have hreach_loop := mul_by_pow_2_loop_reaches (k - 2) outPtr selfPtr dqSelf pt acc0 P
      { x0 := selfPtr, x1 := x1, x2 := x2, x3 := x3, x4 := x4, x5 := x5, x6 := x6, x7 := x7,
        x8 := outPtr, x9 := x9, x10 := x10, x11 := x11, x12 := x12, x13 := x13, x14 := x14,
        x15 := x15, x16 := x16, x17 := x17, x18 := x18, x19 := x19, x20 := x20, x21 := x21,
        x22 := x22, x23 := x23, x24 := x24, x25 := x25, x26 := x26, x27 := x27, x28 := x28,
        x29 := x29, x30 := x30, sp := sp, pstate := pstate, fpsr := fpsr, simd := simd }
      rbMid hcode hdbl_site hmul_site (by omega) hacc0 hout_bnd hsp_al hsp_bound
      (by rw [hmid])
      (by rw [hmid]; dsimp only; rw [hx1, hk_eq]; exact bv32_sub1_zext_trunc (k - 2))
      (by rw [hmid]; exact sp_sub64_sub448 sp)
      (by rw [hmid]; exact htmp_eq)
      (by rw [hmid]) (by rw [hmid]; exact sp_sub64_sub448 sp) hsimd0
    dsimp only at hreach_loop
    refine Reaches.conseq ?_ (fun _ => Carbon.Entails.rfl) hreach_loop
    rw [ptsTo_ed51_fields selfPtr dqSelf pt,
        fe51Bytes_ptsToU128_eq selfPtr dqSelf pt.X,
        fe51Bytes_ptsToU128_eq (selfPtr + 40#64) dqSelf pt.Y,
        fe51Bytes_ptsToU128_eq (selfPtr + 80#64) dqSelf pt.Z,
        ptsTo_proj51_fields (sp - 512#64 + 160#64) .full acc0,
        fe51Bytes_ptsToU128_eq (sp - 512#64 + 160#64) .full pt.X,
        fe51Bytes_ptsToU128_eq (sp - 512#64 + 160#64 + 40#64) .full pt.Y,
        fe51Bytes_ptsToU128_eq (sp - 512#64 + 160#64 + 80#64) .full pt.Z]
    simp only [BitVec.add_assoc]
    sep_perm

end LibsignalBinary.Proofs.Crypto.Curve25519.EdwardsMulPow2
