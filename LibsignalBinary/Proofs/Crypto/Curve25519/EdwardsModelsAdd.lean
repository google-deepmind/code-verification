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
import LibsignalBinary.Proofs.Crypto.Curve25519.EdwardsModelsMath

/-!
# Verification of Twisted Edwards Projective Niels `add` & `sub` (`EdwardsModelsAdd`)

Proves shared curve-model stack/memory helpers and `0-sorry` `AbiCallOk` contracts for:
1. `<&EdwardsPoint as Add<&ProjectiveNielsPoint>>::add` (`ed_add_proj_niels_atom_ok`), and
2. `<&EdwardsPoint as Sub<&ProjectiveNielsPoint>>::sub` (`ed_sub_proj_niels_atom_ok`)
in `LibsignalBinary`.
-/

set_option autoImplicit false

public section

namespace LibsignalBinary.Proofs.Crypto.Curve25519.EdwardsModelsAdd

open Arm64.Process (ProcessOutcome)
open Carbon (
  SepProp SepPersistent Dfrac MachineRegs AbiCallOk Reaches CalleeSavedPreserved
  regsOwn StackBelow ptsTo ptsToUninit sepExists
)
open Carbon.ObjLink (LinkPlacement CodeAtomLoaded)
open VerifiedLibraries.Common (EdPoint edAdd edSub)
open LibsignalBinary.Generated.Crypto (
  rNvXsb_NtNtNtCsk1SDsd9Puwl_16curve25519_dalek7backend6serial12curve_modelsRNtNtBb_7edwards12EdwardsPointINtNtNtCs2kXltWtc1W_4core3ops5arith3AddRNtB5_20ProjectiveNielsPointE3addAtom
  rNvXsc_NtNtNtCsk1SDsd9Puwl_16curve25519_dalek7backend6serial12curve_modelsRNtNtBb_7edwards12EdwardsPointINtNtNtCs2kXltWtc1W_4core3ops5arith3SubRNtB5_20ProjectiveNielsPointE3subAtom
)
open LibsignalBinary.Proofs.Crypto.Curve25519.Field51Base (
  Fe51 mask51 bias16_0 bias16_k fe51Bytes fe51PtsTo ptsTo_fe51Bytes_eq
  fe51Add fe51Add_wide_of_tight fe51Sub fe51Sub_props fe51WeakReduce
  fe51MulSym
)
open LibsignalBinary.Proofs.Crypto.Curve25519.EdwardsDefs (
  Ed51Point ed51Bytes ed51PtsTo ptsTo_ed51Bytes_eq Ed51Valid
  Completed51Point completed51Bytes Completed51Valid
  ProjNiels51 projNiels51Bytes ProjNiels51Valid
)
open LibsignalBinary.Proofs.Crypto.Curve25519.EdwardsModelsDefs (
  fe51MulSpec fe51MulSpec_frameX16 fe51MulSpec_frameX30
  edAddProjNielsSpec edSubProjNielsSpec
)
open LibsignalBinary.Proofs.Crypto.Curve25519.EdwardsModelsMath (
  fe51Double
  edAddProjNiels_completed_valid edSubProjNiels_completed_valid
  ptsTo_projNiels51Bytes_eq
  bv64_sub_add_eq bv64_zext32_trunc32_shr51
)

attribute [local simp] fe51MulSpec_frameX16 fe51MulSpec_frameX30

/-! ## 1. Call-Site Offset Lists, Stack Splits, & `stp` Memory Helpers -/

@[expose] def edProjNielsCallOffsets : List Nat := [0xe0, 0xf0, 0x100, 0x110]

@[expose] def edAffineNielsCallOffsets : List Nat := [0xe0, 0xf0, 0x100]

@[expose] def SimdLow8 (a b : MachineRegs) : Prop :=
  b.simd.v8.truncate 64 = a.simd.v8.truncate 64 ∧
  b.simd.v9.truncate 64 = a.simd.v9.truncate 64 ∧
  b.simd.v10.truncate 64 = a.simd.v10.truncate 64 ∧
  b.simd.v11.truncate 64 = a.simd.v11.truncate 64 ∧
  b.simd.v12.truncate 64 = a.simd.v12.truncate 64 ∧
  b.simd.v13.truncate 64 = a.simd.v13.truncate 64 ∧
  b.simd.v14.truncate 64 = a.simd.v14.truncate 64 ∧
  b.simd.v15.truncate 64 = a.simd.v15.truncate 64

theorem csp_iff (a b : MachineRegs) :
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

theorem reaches_bind_regs {onExit : ProcessOutcome → Prop} {pc : BitVec 64}
    {C1 C2 R : SepProp} {rbExp : MachineRegs} {post : BitVec 64 → SepProp}
    (h : ∀ rbMid : MachineRegs, rbMid = rbExp →
      Reaches onExit pc (C1 ∗ C2 ∗ regsOwn rbMid ∗ R) post) :
    Reaches onExit pc (C1 ∗ C2 ∗ regsOwn rbExp ∗ R) post :=
  h rbExp rfl

theorem fe51Add_comm (a b : Fe51) : fe51Add a b = fe51Add b a := by
  dsimp only [fe51Add]; congr 1 <;> exact BitVec.add_comm _ _

theorem zext64_trunc32_19 : BitVec.zeroExtend 64 (BitVec.truncate 32 19#64) = 19#64 := rfl
theorem lit_bias16_0 : (36028797018963664#64 : BitVec 64) = bias16_0 := rfl
theorem lit_bias16_k : (36028797018963952#64 : BitVec 64) = bias16_k := rfl
theorem lit_mask51 : (2251799813685247#64 : BitVec 64) = mask51 := rfl

theorem ptsToUninit_160_split16 (ptr : BitVec 64) :
    ptsToUninit ptr 160 =
      (ptsToUninit ptr 16 ∗ ptsToUninit (ptr + 16#64) 16 ∗
       ptsToUninit (ptr + 32#64) 16 ∗ ptsToUninit (ptr + 48#64) 16 ∗
       ptsToUninit (ptr + 64#64) 16 ∗ ptsToUninit (ptr + 80#64) 16 ∗
       ptsToUninit (ptr + 96#64) 16 ∗ ptsToUninit (ptr + 112#64) 16 ∗
       ptsToUninit (ptr + 128#64) 16 ∗ ptsToUninit (ptr + 144#64) 16) := by
  rw [Carbon.ptsToUninit_add (addr := ptr) (m := 144) (n := 16) (by decide),
      Carbon.ptsToUninit_add (addr := ptr) (m := 128) (n := 16) (by decide),
      Carbon.ptsToUninit_add (addr := ptr) (m := 112) (n := 16) (by decide),
      Carbon.ptsToUninit_add (addr := ptr) (m := 96) (n := 16) (by decide),
      Carbon.ptsToUninit_add (addr := ptr) (m := 80) (n := 16) (by decide),
      Carbon.ptsToUninit_add (addr := ptr) (m := 64) (n := 16) (by decide),
      Carbon.ptsToUninit_add (addr := ptr) (m := 48) (n := 16) (by decide),
      Carbon.ptsToUninit_add (addr := ptr) (m := 32) (n := 16) (by decide),
      Carbon.ptsToUninit_add (addr := ptr) (m := 16) (n := 16) (by decide)]
  simp only [Carbon.sepConj_assoc]

theorem ptsToUninit_352_split (ptr : BitVec 64) :
    ptsToUninit ptr 352 =
      (ptsToUninit ptr 8 ∗
       ptsToUninit (ptr + 8#64) 16 ∗ ptsToUninit (ptr + 24#64) 16 ∗ ptsToUninit (ptr + 40#64) 8 ∗
       ptsToUninit (ptr + 48#64) 16 ∗ ptsToUninit (ptr + 64#64) 16 ∗ ptsToUninit (ptr + 80#64) 8 ∗
       ptsToUninit (ptr + 88#64) 40 ∗ ptsToUninit (ptr + 128#64) 40 ∗
       ptsToUninit (ptr + 168#64) 40 ∗ ptsToUninit (ptr + 208#64) 40 ∗
       ptsToUninit (ptr + 248#64) 8 ∗
       ptsToUninit (ptr + 256#64) 16 ∗ ptsToUninit (ptr + 272#64) 16 ∗
       ptsToUninit (ptr + 288#64) 16 ∗ ptsToUninit (ptr + 304#64) 16 ∗
       ptsToUninit (ptr + 320#64) 16 ∗ ptsToUninit (ptr + 336#64) 16) := by
  rw [Carbon.ptsToUninit_add (addr := ptr) (m := 336) (n := 16) (by decide),
      Carbon.ptsToUninit_add (addr := ptr) (m := 320) (n := 16) (by decide),
      Carbon.ptsToUninit_add (addr := ptr) (m := 304) (n := 16) (by decide),
      Carbon.ptsToUninit_add (addr := ptr) (m := 288) (n := 16) (by decide),
      Carbon.ptsToUninit_add (addr := ptr) (m := 272) (n := 16) (by decide),
      Carbon.ptsToUninit_add (addr := ptr) (m := 256) (n := 16) (by decide),
      Carbon.ptsToUninit_add (addr := ptr) (m := 248) (n := 8) (by decide),
      Carbon.ptsToUninit_add (addr := ptr) (m := 208) (n := 40) (by decide),
      Carbon.ptsToUninit_add (addr := ptr) (m := 168) (n := 40) (by decide),
      Carbon.ptsToUninit_add (addr := ptr) (m := 128) (n := 40) (by decide),
      Carbon.ptsToUninit_add (addr := ptr) (m := 88) (n := 40) (by decide),
      Carbon.ptsToUninit_add (addr := ptr) (m := 80) (n := 8) (by decide),
      Carbon.ptsToUninit_add (addr := ptr) (m := 64) (n := 16) (by decide),
      Carbon.ptsToUninit_add (addr := ptr) (m := 48) (n := 16) (by decide),
      Carbon.ptsToUninit_add (addr := ptr) (m := 40) (n := 8) (by decide),
      Carbon.ptsToUninit_add (addr := ptr) (m := 24) (n := 16) (by decide),
      Carbon.ptsToUninit_add (addr := ptr) (m := 8) (n := 16) (by decide)]
  simp only [Carbon.sepConj_assoc]

theorem ptsTo_fe51Bytes_stp (ptr : BitVec 64) (dq : Dfrac) (fe : Fe51) :
    ptsTo ptr dq (fe51Bytes fe) =
      (ptsTo ptr dq (Arm64.leBytes64 fe.l0 ++ Arm64.leBytes64 fe.l1) ∗
       ptsTo (ptr + 16#64) dq (Arm64.leBytes64 fe.l2 ++ Arm64.leBytes64 fe.l3) ∗
       ptsTo (ptr + 32#64) dq (Arm64.leBytes64 fe.l4)) := by
  have hlen8 : ∀ v : BitVec 64, (Arm64.leBytes64 v).length = 8 := fun _ => by
    simp [Arm64.leBytes64]
  have hpair (p : BitVec 64) (a b : BitVec 64) (rest : List (BitVec 8))
      (hr : 16 + rest.length ≤ 2 ^ 64) :
      ptsTo p dq ((Arm64.leBytes64 a ++ Arm64.leBytes64 b) ++ rest) =
        (ptsTo p dq (Arm64.leBytes64 a ++ Arm64.leBytes64 b) ∗ ptsTo (p + 16#64) dq rest) := by
    have h16 : (Arm64.leBytes64 a ++ Arm64.leBytes64 b).length = 16 := by simp [hlen8]
    rw [Carbon.ptsTo_append (by rw [h16]; exact hr), h16]
  dsimp only [fe51Bytes]
  have hgrp :
      Arm64.leBytes64 fe.l0 ++ Arm64.leBytes64 fe.l1 ++
        Arm64.leBytes64 fe.l2 ++ Arm64.leBytes64 fe.l3 ++ Arm64.leBytes64 fe.l4 =
      (Arm64.leBytes64 fe.l0 ++ Arm64.leBytes64 fe.l1) ++
        ((Arm64.leBytes64 fe.l2 ++ Arm64.leBytes64 fe.l3) ++ Arm64.leBytes64 fe.l4) := by
    simp only [List.append_assoc]
  rw [hgrp, hpair _ _ _ _ (by simp [hlen8]), hpair _ _ _ _ (by simp [hlen8])]
  have o32 : ptr + 16#64 + 16#64 = ptr + 32#64 := by rw [BitVec.add_assoc]; rfl
  rw [o32]

theorem join_fe51_stp (p0 p16 p32 : BitVec 64) (fe : Fe51)
    (l0 l1 l2 l3 l4 : BitVec 64)
    (h16 : p16 = p0 + 16#64) (h32 : p32 = p0 + 32#64)
    (hfe : Fe51.mk l0 l1 l2 l3 l4 = fe) :
    (ptsTo p0 .full (Arm64.leBytes64 l0 ++ Arm64.leBytes64 l1) ∗
     ptsTo p16 .full (Arm64.leBytes64 l2 ++ Arm64.leBytes64 l3) ∗
     ptsTo p32 .full (Arm64.leBytes64 l4)) =
    ptsTo p0 .full (fe51Bytes fe) := by
  subst h16 h32 hfe
  simpa using (ptsTo_fe51Bytes_stp p0 .full ⟨l0, l1, l2, l3, l4⟩).symm

theorem join_fe51_add_stp (p0 p16 p32 : BitVec 64) (X Y : Fe51)
    (h16 : p16 = p0 + 16#64) (h32 : p32 = p0 + 32#64) :
    (ptsTo p0 .full (Arm64.leBytes64 (X.l0 + Y.l0) ++ Arm64.leBytes64 (X.l1 + Y.l1)) ∗
     ptsTo p16 .full (Arm64.leBytes64 (X.l2 + Y.l2) ++ Arm64.leBytes64 (X.l3 + Y.l3)) ∗
     ptsTo p32 .full (Arm64.leBytes64 (X.l4 + Y.l4))) =
    ptsTo p0 .full (fe51Bytes (fe51Add X Y)) :=
  join_fe51_stp p0 p16 p32 (fe51Add X Y) _ _ _ _ _ h16 h32 rfl

theorem join_fe51_sub_stp (p0 p16 p32 : BitVec 64) (Y X : Fe51)
    (h16 : p16 = p0 + 16#64) (h32 : p32 = p0 + 32#64) :
    (ptsTo p0 .full
      (Arm64.leBytes64
        ((Y.l0 + 36028797018963664#64 - X.l0 &&& 2251799813685247#64) +
          BitVec.zeroExtend 64 (BitVec.truncate 32 ((Y.l4 - X.l4 + 36028797018963952#64) >>> 51)) *
            BitVec.zeroExtend 64 (BitVec.truncate 32 19#64)) ++
       Arm64.leBytes64
        ((Y.l1 - X.l1 + 36028797018963952#64 &&& 2251799813685247#64) +
          ((Y.l0 + 36028797018963664#64 - X.l0) >>> 51))) ∗
     ptsTo p16 .full
      (Arm64.leBytes64
        ((Y.l2 - X.l2 + 36028797018963952#64 &&& 2251799813685247#64) +
          ((Y.l1 - X.l1 + 36028797018963952#64) >>> 51)) ++
       Arm64.leBytes64
        ((Y.l3 - X.l3 + 36028797018963952#64 &&& 2251799813685247#64) +
          ((Y.l2 - X.l2 + 36028797018963952#64) >>> 51))) ∗
     ptsTo p32 .full
      (Arm64.leBytes64
        ((Y.l4 - X.l4 + 36028797018963952#64 &&& 2251799813685247#64) +
          ((Y.l3 - X.l3 + 36028797018963952#64) >>> 51)))) =
    ptsTo p0 .full (fe51Bytes (fe51Sub Y X)) :=
  join_fe51_stp p0 p16 p32 (fe51Sub Y X) _ _ _ _ _ h16 h32
    (by simp only [fe51Sub, fe51WeakReduce, lit_bias16_0, lit_bias16_k, lit_mask51,
          bv64_sub_add_eq, bv64_zext32_trunc32_shr51, zext64_trunc32_19])

private def Hide (P : Prop) : Prop := P

private theorem hide_pair {P Q : Prop} (hp : P) (hq : Q) : Hide (P ∧ Q) :=
  And.intro hp hq

private theorem hide_elim {P : Prop} (h : Hide P) : P := h

attribute [local irreducible] Hide

theorem slot_sp_bnd {sp frame off : BitVec 64}
    (hsp : frame.toNat ≤ sp.toNat) (hoff : off.toNat + 40 ≤ frame.toNat := by decide) :
    (sp - frame + off).toNat ≤ 18446744073709551576 := by
  have := sp.isLt; have := frame.isLt; have := off.isLt
  have : (2 ^ 64 : Nat) = 18446744073709551616 := by decide
  rw [BitVec.toNat_add, BitVec.toNat_sub]; omega

theorem slot_sp0_bnd {sp frame : BitVec 64}
    (hsp : frame.toNat ≤ sp.toNat) (hf : 40 ≤ frame.toNat := by decide) :
    (sp - frame).toNat ≤ 18446744073709551576 := by
  have := sp.isLt; have := frame.isLt
  have : (2 ^ 64 : Nat) = 18446744073709551616 := by decide
  rw [BitVec.toNat_sub_of_le (BitVec.le_def.mpr hsp)]; omega

theorem ptr_off_bnd {ptr off : BitVec 64} {sz : Nat}
    (hb : ptr.toNat + sz ≤ 2 ^ 64) (hoff : off.toNat + 40 ≤ sz := by decide) :
    (ptr + off).toNat ≤ 18446744073709551576 := by
  have := ptr.isLt; have := off.isLt
  have : (2 ^ 64 : Nat) = 18446744073709551616 := by decide
  rw [BitVec.toNat_add]; omega

theorem sp_fp_sub_eq (sp frame fpOff subOff slotOff : BitVec 64)
    (h : slotOff = fpOff - subOff := by rfl) :
    sp - frame + fpOff - subOff = sp - frame + slotOff := by
  subst h
  rw [BitVec.sub_eq_add_neg (sp - frame + fpOff), BitVec.add_assoc (sp - frame),
      ← BitVec.sub_eq_add_neg fpOff]

theorem reaches_forget_fe51 {onExit : ProcessOutcome → Prop} {pc addr : BitVec 64}
    {fe : Fe51} {R : SepProp} {post : BitVec 64 → SepProp}
    (h : Reaches onExit pc (ptsToUninit addr 40 ∗ R) post) :
    Reaches onExit pc (ptsTo addr .full (fe51Bytes fe) ∗ R) post := by
  have hl : (fe51Bytes fe).length = 40 := Field51Base.length_fe51Bytes fe
  rw [← hl] at h
  exact Reaches.bupd_left
    (Carbon.Entails.trans
      (Carbon.sepConj_mono (Carbon.ptsTo_uninit_of_full addr (fe51Bytes fe)) Carbon.Entails.rfl)
      (Carbon.bupd_frame_r (ptsToUninit addr (fe51Bytes fe).length) R))
    h

theorem reaches_forget2_after4 {onExit : ProcessOutcome → Prop} {pc a1 a2 : BitVec 64}
    {f1 f2 : Fe51} {A B C D T : SepProp} {post : BitVec 64 → SepProp}
    (h : Reaches onExit pc (A ∗ B ∗ C ∗ D ∗ ptsToUninit a1 40 ∗ ptsToUninit a2 40 ∗ T) post) :
    Reaches onExit pc
      (A ∗ B ∗ C ∗ D ∗ ptsTo a1 .full (fe51Bytes f1) ∗ ptsTo a2 .full (fe51Bytes f2) ∗ T) post := by
  have p1 : (A ∗ B ∗ C ∗ D ∗ ptsTo a1 .full (fe51Bytes f1) ∗ ptsTo a2 .full (fe51Bytes f2) ∗ T) ⊢
      (ptsTo a1 .full (fe51Bytes f1) ∗ (ptsTo a2 .full (fe51Bytes f2) ∗ A ∗ B ∗ C ∗ D ∗ T)) := by
    sep_perm
  refine Reaches.mono_pre p1 (reaches_forget_fe51 ?_)
  have p2 : (ptsToUninit a1 40 ∗ (ptsTo a2 .full (fe51Bytes f2) ∗ A ∗ B ∗ C ∗ D ∗ T)) ⊢
      (ptsTo a2 .full (fe51Bytes f2) ∗ (ptsToUninit a1 40 ∗ A ∗ B ∗ C ∗ D ∗ T)) := by
    sep_perm
  refine Reaches.mono_pre p2 (reaches_forget_fe51 ?_)
  exact Reaches.mono_pre (by sep_perm) h

theorem finish_completed_ret {onExit : ProcessOutcome → Prop}
    {pc x30 sp outPtr : BitVec 64} {stackNeed : Nat}
    {pre inProps : SepProp} {rb0 : MachineRegs}
    {outVal : Completed51Point} {R : EdPoint}
    (hvalid : Completed51Valid outVal R)
    (hreach : Reaches onExit pc pre (fun pc' =>
      ⌜pc' = x30⌝ ∗
      sepExists fun rb' =>
        ⌜CalleeSavedPreserved rb0 rb'⌝ ∗
        regsOwn rb' ∗ StackBelow sp stackNeed ∗
        ptsTo outPtr .full (completed51Bytes outVal) ∗ inProps)) :
    Reaches onExit pc pre (fun pc' =>
      ⌜pc' = x30⌝ ∗
      sepExists fun rb' =>
        ⌜CalleeSavedPreserved rb0 rb'⌝ ∗
        regsOwn rb' ∗ StackBelow sp stackNeed ∗
        (sepExists fun out : Completed51Point =>
          ⌜Completed51Valid out R⌝ ∗
          ptsTo outPtr .full (completed51Bytes out)) ∗ inProps) := by
  refine Reaches.mono_post ?_ hreach
  intro pc'
  refine Carbon.sepConj_mono_right _ (Carbon.sepExists_mono fun _ => ?_)
  refine Carbon.sepConj_mono_right _ (Carbon.sepConj_mono_right _ ?_)
  refine Carbon.sepConj_mono_right _ (Carbon.sepConj_mono_left _ ?_)
  exact Carbon.Entails.trans
    (Carbon.pure_sepConj_intro_left hvalid Carbon.Entails.rfl)
    (Carbon.sepExists_intro
      (fun out => ⌜Completed51Valid out R⌝ ∗ ptsTo outPtr .full (completed51Bytes out)) outVal)

theorem ptsTo_completed51Bytes_stp10 (ptr : BitVec 64) (dq : Dfrac) (c : Completed51Point) :
    ptsTo ptr dq (completed51Bytes c) =
      (ptsTo ptr dq (Arm64.leBytes64 c.X.l0 ++ Arm64.leBytes64 c.X.l1) ∗
       ptsTo (ptr + 16#64) dq (Arm64.leBytes64 c.X.l2 ++ Arm64.leBytes64 c.X.l3) ∗
       ptsTo (ptr + 32#64) dq (Arm64.leBytes64 c.X.l4 ++ Arm64.leBytes64 c.Y.l0) ∗
       ptsTo (ptr + 48#64) dq (Arm64.leBytes64 c.Y.l1 ++ Arm64.leBytes64 c.Y.l2) ∗
       ptsTo (ptr + 64#64) dq (Arm64.leBytes64 c.Y.l3 ++ Arm64.leBytes64 c.Y.l4) ∗
       ptsTo (ptr + 80#64) dq (Arm64.leBytes64 c.Z.l0 ++ Arm64.leBytes64 c.Z.l1) ∗
       ptsTo (ptr + 96#64) dq (Arm64.leBytes64 c.Z.l2 ++ Arm64.leBytes64 c.Z.l3) ∗
       ptsTo (ptr + 112#64) dq (Arm64.leBytes64 c.Z.l4 ++ Arm64.leBytes64 c.T.l0) ∗
       ptsTo (ptr + 128#64) dq (Arm64.leBytes64 c.T.l1 ++ Arm64.leBytes64 c.T.l2) ∗
       ptsTo (ptr + 144#64) dq (Arm64.leBytes64 c.T.l3 ++ Arm64.leBytes64 c.T.l4)) := by
  have hlen8 : ∀ v : BitVec 64, (Arm64.leBytes64 v).length = 8 := fun _ => by
    simp [Arm64.leBytes64]
  have hpair (p : BitVec 64) (a b : BitVec 64) (rest : List (BitVec 8))
      (hr : 16 + rest.length ≤ 2 ^ 64) :
      ptsTo p dq ((Arm64.leBytes64 a ++ Arm64.leBytes64 b) ++ rest) =
        (ptsTo p dq (Arm64.leBytes64 a ++ Arm64.leBytes64 b) ∗ ptsTo (p + 16#64) dq rest) := by
    have h16 : (Arm64.leBytes64 a ++ Arm64.leBytes64 b).length = 16 := by simp [hlen8]
    rw [Carbon.ptsTo_append (by rw [h16]; exact hr), h16]
  dsimp only [completed51Bytes, fe51Bytes]
  have hgrp :
      (Arm64.leBytes64 c.X.l0 ++ Arm64.leBytes64 c.X.l1 ++ Arm64.leBytes64 c.X.l2 ++
        Arm64.leBytes64 c.X.l3 ++ Arm64.leBytes64 c.X.l4) ++
      (Arm64.leBytes64 c.Y.l0 ++ Arm64.leBytes64 c.Y.l1 ++ Arm64.leBytes64 c.Y.l2 ++
        Arm64.leBytes64 c.Y.l3 ++ Arm64.leBytes64 c.Y.l4) ++
      (Arm64.leBytes64 c.Z.l0 ++ Arm64.leBytes64 c.Z.l1 ++ Arm64.leBytes64 c.Z.l2 ++
        Arm64.leBytes64 c.Z.l3 ++ Arm64.leBytes64 c.Z.l4) ++
      (Arm64.leBytes64 c.T.l0 ++ Arm64.leBytes64 c.T.l1 ++ Arm64.leBytes64 c.T.l2 ++
        Arm64.leBytes64 c.T.l3 ++ Arm64.leBytes64 c.T.l4) =
      (Arm64.leBytes64 c.X.l0 ++ Arm64.leBytes64 c.X.l1) ++
      ((Arm64.leBytes64 c.X.l2 ++ Arm64.leBytes64 c.X.l3) ++
      ((Arm64.leBytes64 c.X.l4 ++ Arm64.leBytes64 c.Y.l0) ++
      ((Arm64.leBytes64 c.Y.l1 ++ Arm64.leBytes64 c.Y.l2) ++
      ((Arm64.leBytes64 c.Y.l3 ++ Arm64.leBytes64 c.Y.l4) ++
      ((Arm64.leBytes64 c.Z.l0 ++ Arm64.leBytes64 c.Z.l1) ++
      ((Arm64.leBytes64 c.Z.l2 ++ Arm64.leBytes64 c.Z.l3) ++
      ((Arm64.leBytes64 c.Z.l4 ++ Arm64.leBytes64 c.T.l0) ++
      ((Arm64.leBytes64 c.T.l1 ++ Arm64.leBytes64 c.T.l2) ++
       (Arm64.leBytes64 c.T.l3 ++ Arm64.leBytes64 c.T.l4))))))))) := by
    simp only [List.append_assoc]
  rw [hgrp, hpair _ _ _ _ (by simp [hlen8]), hpair _ _ _ _ (by simp [hlen8]),
      hpair _ _ _ _ (by simp [hlen8]), hpair _ _ _ _ (by simp [hlen8]),
      hpair _ _ _ _ (by simp [hlen8]), hpair _ _ _ _ (by simp [hlen8]),
      hpair _ _ _ _ (by simp [hlen8]), hpair _ _ _ _ (by simp [hlen8]),
      hpair _ _ _ _ (by simp [hlen8])]
  have o32 : ptr + 16#64 + 16#64 = ptr + 32#64 := by rw [BitVec.add_assoc]; rfl
  have o48 : ptr + 32#64 + 16#64 = ptr + 48#64 := by rw [BitVec.add_assoc]; rfl
  have o64 : ptr + 48#64 + 16#64 = ptr + 64#64 := by rw [BitVec.add_assoc]; rfl
  have o80 : ptr + 64#64 + 16#64 = ptr + 80#64 := by rw [BitVec.add_assoc]; rfl
  have o96 : ptr + 80#64 + 16#64 = ptr + 96#64 := by rw [BitVec.add_assoc]; rfl
  have o112 : ptr + 96#64 + 16#64 = ptr + 112#64 := by rw [BitVec.add_assoc]; rfl
  have o128 : ptr + 112#64 + 16#64 = ptr + 128#64 := by rw [BitVec.add_assoc]; rfl
  have o144 : ptr + 128#64 + 16#64 = ptr + 144#64 := by rw [BitVec.add_assoc]; rfl
  rw [o32, o48, o64, o80, o96, o112, o128, o144]

/-! ## 2. `<&EdwardsPoint as Add<&ProjectiveNielsPoint>>::add` -/

set_option maxHeartbeats 400000 in
private theorem ed_add_proj_niels_epilogue {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctxMul inProps : SepProp}
    (outPtr : BitVec 64) (PP MM TT2d ZZ : Fe51) (R : EdPoint)
    (rb0 rbMid : MachineRegs)
    (hout_lit : outPtr.toNat ≤ 18446744073709551456)
    (hsp_al : rb0.sp.toNat % 16 = 0)
    (hsp_bnd : 352 ≤ rb0.sp.toNat)
    (hvalid : Completed51Valid
      ⟨fe51Sub PP MM, fe51Add MM PP, fe51Add (fe51Double ZZ) TT2d, fe51Sub (fe51Double ZZ) TT2d⟩ R)
    (hx19 : rbMid.x19 = outPtr)
    (hx22 : rbMid.x22 = 36028797018963952#64)
    (hx23 : rbMid.x23 = 19#64)
    (hx24 : rbMid.x24 = 36028797018963664#64)
    (hx29 : rbMid.x29 = rb0.sp - 352#64 + 256#64)
    (hspM : rbMid.sp = rb0.sp - 352#64)
    (hsimd : SimdLow8 rb0 rbMid) :
    Reaches onExit
      (pl.atomAddr
        rNvXsb_NtNtNtCsk1SDsd9Puwl_16curve25519_dalek7backend6serial12curve_modelsRNtNtBb_7edwards12EdwardsPointINtNtNtCs2kXltWtc1W_4core3ops5arith3AddRNtB5_20ProjectiveNielsPointE3addAtom.id +
        0x114#64)
      ((CodeAtomLoaded
          rNvXsb_NtNtNtCsk1SDsd9Puwl_16curve25519_dalek7backend6serial12curve_modelsRNtNtBb_7edwards12EdwardsPointINtNtNtCs2kXltWtc1W_4core3ops5arith3AddRNtB5_20ProjectiveNielsPointE3addAtom
          pl ∗ ctxMul) ∗
       regsOwn rbMid ∗
       StackBelow (rb0.sp - 352#64) 224 ∗
       ptsToUninit (rb0.sp - 352#64) 8 ∗
       ptsToUninit (rb0.sp - 352#64 + 8#64) 40 ∗
       ptsToUninit (rb0.sp - 352#64 + 48#64) 40 ∗
       ptsTo (rb0.sp - 352#64 + 88#64) .full (fe51Bytes PP) ∗
       ptsTo (rb0.sp - 352#64 + 128#64) .full (fe51Bytes MM) ∗
       ptsTo (rb0.sp - 352#64 + 168#64) .full (fe51Bytes TT2d) ∗
       ptsTo (rb0.sp - 352#64 + 208#64) .full (fe51Bytes ZZ) ∗
       ptsToUninit (rb0.sp - 352#64 + 248#64) 8 ∗
       ptsTo (rb0.sp - 352#64 + 256#64) .full (Arm64.leBytes64 rb0.x29 ++ Arm64.leBytes64 rb0.x30) ∗
       ptsTo (rb0.sp - 352#64 + 272#64) .full (Arm64.leBytes64 rb0.x28 ++ Arm64.leBytes64 rb0.x27) ∗
       ptsTo (rb0.sp - 352#64 + 288#64) .full (Arm64.leBytes64 rb0.x26 ++ Arm64.leBytes64 rb0.x25) ∗
       ptsTo (rb0.sp - 352#64 + 304#64) .full (Arm64.leBytes64 rb0.x24 ++ Arm64.leBytes64 rb0.x23) ∗
       ptsTo (rb0.sp - 352#64 + 320#64) .full (Arm64.leBytes64 rb0.x22 ++ Arm64.leBytes64 rb0.x21) ∗
       ptsTo (rb0.sp - 352#64 + 336#64) .full (Arm64.leBytes64 rb0.x20 ++ Arm64.leBytes64 rb0.x19) ∗
       ptsToUninit outPtr 160 ∗
       inProps)
      (fun pc' =>
        ⌜pc' = rb0.x30⌝ ∗
        sepExists fun rb' =>
          ⌜CalleeSavedPreserved rb0 rb'⌝ ∗
          regsOwn rb' ∗ StackBelow rb0.sp 576 ∗
          (sepExists fun out : Completed51Point =>
            ⌜Completed51Valid out R⌝ ∗
            ptsTo outPtr .full (completed51Bytes out)) ∗
          inProps) := by
  obtain ⟨hv8, hv9, hv10, hv11, hv12, hv13, hv14, hv15⟩ := hsimd
  have hrbM : rbMid = { rbMid with
      x19 := outPtr, x22 := 36028797018963952#64, x23 := 19#64,
      x24 := 36028797018963664#64, x29 := rb0.sp - 352#64 + 256#64,
      sp := rb0.sp - 352#64 } := by
    cases rbMid; dsimp only at hx19 hx22 hx23 hx24 hx29 hspM
    subst hx19 hx22 hx23 hx24 hx29 hspM; rfl
  rw [hrbM]; clear hrbM
  have hhid_v := hide_pair hvalid True.intro; clear hvalid
  conv =>
    arg 3; arg 2; arg 2
    rw [ptsTo_fe51Bytes_eq (rb0.sp - 352#64 + 88#64),
        ptsTo_fe51Bytes_eq (rb0.sp - 352#64 + 128#64),
        ptsTo_fe51Bytes_eq (rb0.sp - 352#64 + 168#64),
        ptsTo_fe51Bytes_eq (rb0.sp - 352#64 + 208#64),
        ptsToUninit_160_split16 outPtr]
    dsimp only [fe51PtsTo]
    simp only [BitVec.add_assoc]
  sym_block
  sym_stack_free
  let outVal : Completed51Point :=
    ⟨fe51Sub PP MM, fe51Add MM PP, fe51Add (fe51Double ZZ) TT2d, fe51Sub (fe51Double ZZ) TT2d⟩
  refine finish_completed_ret (outVal := outVal) (hide_elim hhid_v).1 ?_
  conv =>
    arg 4; intro pc'
    rw [ptsTo_completed51Bytes_stp10 outPtr .full outVal]
    dsimp only [outVal]
    rw [← fe51Add_comm TT2d (fe51Double ZZ)]
    dsimp only [fe51Sub, fe51WeakReduce, fe51Add, fe51Double]
    simp only [lit_bias16_0, lit_bias16_k, lit_mask51, bv64_sub_add_eq,
      bv64_zext32_trunc32_shr51, zext64_trunc32_19, BitVec.add_assoc]
  conv =>
    arg 3; arg 2; arg 2
    simp only [lit_bias16_0, lit_bias16_k, lit_mask51, bv64_sub_add_eq,
      bv64_zext32_trunc32_shr51, zext64_trunc32_19, BitVec.add_assoc]
  sym_ret

set_option maxHeartbeats 400000 in
theorem ed_add_proj_niels_atom_ok (onExit : ProcessOutcome → Prop) (pl : LinkPlacement)
    {ctxMul : SepProp} [SepPersistent ctxMul]
    (outPtr selfPtr otherPtr : BitVec 64) (dqSelf dqOther : Dfrac)
    (pt : Ed51Point) (n : ProjNiels51) (P Q : EdPoint)
    (hMul : ∀ (dst pA pB : BitVec 64) (dA dB : Dfrac) (a b : Fe51),
      AbiCallOk onExit (pl.symAddr fe51MulSym) ctxMul (fe51MulSpec dst pA pB dA dB a b))
    (hven : ∀ off ∈ edProjNielsCallOffsets,
      pl.veneerAt
        rNvXsb_NtNtNtCsk1SDsd9Puwl_16curve25519_dalek7backend6serial12curve_modelsRNtNtBb_7edwards12EdwardsPointINtNtNtCs2kXltWtc1W_4core3ops5arith3AddRNtB5_20ProjectiveNielsPointE3addAtom.id
        off = none) :
    AbiCallOk onExit
      (pl.atomAddr
        rNvXsb_NtNtNtCsk1SDsd9Puwl_16curve25519_dalek7backend6serial12curve_modelsRNtNtBb_7edwards12EdwardsPointINtNtNtCs2kXltWtc1W_4core3ops5arith3AddRNtB5_20ProjectiveNielsPointE3addAtom.id)
      (CodeAtomLoaded
          rNvXsb_NtNtNtCsk1SDsd9Puwl_16curve25519_dalek7backend6serial12curve_modelsRNtNtBb_7edwards12EdwardsPointINtNtNtCs2kXltWtc1W_4core3ops5arith3AddRNtB5_20ProjectiveNielsPointE3addAtom
          pl ∗
        ctxMul)
      (edAddProjNielsSpec outPtr selfPtr otherPtr dqSelf dqOther pt n P Q) := by
  have hmul (off : Nat) (hm : off ∈ edProjNielsCallOffsets)
      (dst pA pB : BitVec 64) (dA dB : Dfrac) (a b : Fe51) :
      AbiCallOk onExit
        (pl.callTarget
          rNvXsb_NtNtNtCsk1SDsd9Puwl_16curve25519_dalek7backend6serial12curve_modelsRNtNtBb_7edwards12EdwardsPointINtNtNtCs2kXltWtc1W_4core3ops5arith3AddRNtB5_20ProjectiveNielsPointE3addAtom.id
          off
          (.sym "_RNvXs5_NtNtNtNtCsk1SDsd9Puwl_16curve25519_dalek7backend6serial3u645fieldRNtB5_14FieldElement51NtNtNtCs2kXltWtc1W_4core3ops5arith3Mul3mul" false))
        ctxMul
        (fe51MulSpec dst pA pB dA dB a b) := by
    have hv := hven off hm
    simpa [LinkPlacement.callTarget, hv, LinkPlacement.targetBase, fe51MulSym] using
      hMul dst pA pB dA dB a b
  apply AbiCallOk.of_exact_stack
  intro rb hsp
  dsimp only [edAddProjNielsSpec]
  sym_open_inv as ⟨hx8, hx0, hx1, hpt, hn, hout_bnd, hself_bnd, hother_bnd⟩
  have hrb : rb = { rb with x8 := outPtr, x0 := selfPtr, x1 := otherPtr } := by
    cases rb; dsimp only at hx8 hx0 hx1; subst hx8 hx0 hx1; rfl
  rw [hrb]; clear hrb hx8 hx0 hx1
  dsimp only at hsp ⊢
  have h264 : (2 ^ 64 : Nat) = 18446744073709551616 := by decide
  have hout_lit : outPtr.toNat ≤ 18446744073709551456 := by omega
  have bself80 := ptr_off_bnd (off := 80#64) hself_bnd
  have bself120 := ptr_off_bnd (off := 120#64) hself_bnd
  have bother0 : otherPtr.toNat ≤ 18446744073709551576 := by omega
  have bother40 := ptr_off_bnd (off := 40#64) hother_bnd
  have bother80 := ptr_off_bnd (off := 80#64) hother_bnd
  have bother120 := ptr_off_bnd (off := 120#64) hother_bnd
  clear hout_bnd hself_bnd hother_bnd
  have hhid_in := hide_pair hpt hn
  clear hpt hn
  conv =>
    arg 3; arg 2; arg 2
    rw [ptsTo_ed51Bytes_eq selfPtr, ptsTo_projNiels51Bytes_eq otherPtr]
    dsimp only [ed51PtsTo]
    rw [ptsTo_fe51Bytes_eq selfPtr, ptsTo_fe51Bytes_eq (selfPtr + 40#64)]
    dsimp only [fe51PtsTo]
    simp only [BitVec.add_assoc]
  sym_stack_alloc 352
  have hsp352 : (352#64 : BitVec 64).toNat ≤ rb.sp.toNat := by simp only [BitVec.toNat_ofNat]; omega
  have bs8 := slot_sp_bnd (off := 8#64) hsp352
  have bs48 := slot_sp_bnd (off := 48#64) hsp352
  have bs88 := slot_sp_bnd (off := 88#64) hsp352
  have bs128 := slot_sp_bnd (off := 128#64) hsp352
  have bs168 := slot_sp_bnd (off := 168#64) hsp352
  have bs208 := slot_sp_bnd (off := 208#64) hsp352
  conv => arg 3; rw [ptsToUninit_352_split (rb.sp - 352#64)]
  sym_block
  have hslot_add := join_fe51_add_stp
    (rb.sp - 352#64 + 8#64) (rb.sp - 352#64 + 24#64) (rb.sp - 352#64 + 40#64) pt.X pt.Y
    (by rw [BitVec.add_assoc]; rfl) (by rw [BitVec.add_assoc]; rfl)
  have hslot_sub := join_fe51_sub_stp
    (rb.sp - 352#64 + 48#64) (rb.sp - 352#64 + 64#64) (rb.sp - 352#64 + 80#64) pt.Y pt.X
    (by rw [BitVec.add_assoc]; rfl) (by rw [BitVec.add_assoc]; rfl)
  sep_rw [hslot_add, hslot_sub]
  have ha0 := (fe51Add_wide_of_tight (hide_elim hhid_in).1.1.1 (hide_elim hhid_in).1.1.2.1).1
  have hb0 := EdwardsDefs.Fe51Med.toWide (hide_elim hhid_in).2.1.1
  sym_call (hmul 0xe0 (by decide) (rb.sp - 352#64 + 88#64) (rb.sp - 352#64 + 8#64) otherPtr
    .full dqOther (fe51Add pt.X pt.Y) n.Y_plus_X)
  clear ha0 hb0
  sym_open_inv as ⟨PP, hPP_t, hPP_fp⟩
  have hhid_PP := hide_pair hPP_t hPP_fp; clear hPP_t hPP_fp
  sym_block
  have ha1 := Field51Base.Fe51Tight.toWide
    (fe51Sub_props (Field51Base.Fe51Tight.toWide (hide_elim hhid_in).1.1.2.1)
      (Field51Base.Fe51Tight.toWide (hide_elim hhid_in).1.1.1)).1
  have hb1 := EdwardsDefs.Fe51Med.toWide (hide_elim hhid_in).2.1.2.1
  sym_call (hmul 0xf0 (by decide) (rb.sp - 352#64 + 128#64) (rb.sp - 352#64 + 48#64) (otherPtr + 40#64)
    .full dqOther (fe51Sub pt.Y pt.X) n.Y_minus_X)
  clear ha1 hb1
  sym_open_inv as ⟨MM, hMM_t, hMM_fp⟩
  have hhid_MM := hide_pair hMM_t hMM_fp; clear hMM_t hMM_fp
  sym_block
  (conv => arg 3; arg 2; arg 1; simp only [sp_fp_sub_eq rb.sp 352#64 256#64 88#64 168#64])
  have ha2 := Field51Base.Fe51Tight.toWide (hide_elim hhid_in).1.1.2.2.2
  have hb2 := Field51Base.Fe51Tight.toWide (hide_elim hhid_in).2.1.2.2.2
  sym_call (hmul 0x100 (by decide) (rb.sp - 352#64 + 168#64) (selfPtr + 120#64) (otherPtr + 120#64)
    dqSelf dqOther pt.T n.T2d)
  clear ha2 hb2
  sym_open_inv as ⟨TT2d, hTT2d_t, hTT2d_fp⟩
  have hhid_TT := hide_pair hTT2d_t hTT2d_fp; clear hTT2d_t hTT2d_fp
  sym_block
  (conv => arg 3; arg 2; arg 1; simp only [sp_fp_sub_eq rb.sp 352#64 256#64 48#64 208#64])
  have ha3 := Field51Base.Fe51Tight.toWide (hide_elim hhid_in).1.1.2.2.1
  have hb3 := Field51Base.Fe51Tight.toWide (hide_elim hhid_in).2.1.2.2.1
  sym_call (hmul 0x110 (by decide) (rb.sp - 352#64 + 208#64) (selfPtr + 80#64) (otherPtr + 80#64)
    dqSelf dqOther pt.Z n.Z)
  clear ha3 hb3
  sym_open_inv as ⟨ZZ, hZZ_t, hZZ_fp⟩
  have hvalid : Completed51Valid
      ⟨fe51Sub PP MM, fe51Add MM PP, fe51Add (fe51Double ZZ) TT2d, fe51Sub (fe51Double ZZ) TT2d⟩
      (edAdd P Q) :=
    edAddProjNiels_completed_valid (hide_elim hhid_in).1 (hide_elim hhid_in).2
      (hide_elim hhid_PP).1 (hide_elim hhid_MM).1 (hide_elim hhid_TT).1 hZZ_t
      (hide_elim hhid_PP).2 (hide_elim hhid_MM).2 (hide_elim hhid_TT).2 hZZ_fp
  clear hZZ_t hZZ_fp hhid_in hhid_PP hhid_MM hhid_TT
  conv =>
    arg 4; intro pc'
    rw [ptsTo_ed51Bytes_eq selfPtr, ptsTo_projNiels51Bytes_eq otherPtr]
    dsimp only [ed51PtsTo]
    rw [ptsTo_fe51Bytes_eq selfPtr, ptsTo_fe51Bytes_eq (selfPtr + 40#64)]
    dsimp only [fe51PtsTo]
    simp only [BitVec.add_assoc]
  apply reaches_bind_regs; intro rbMid hrbM
  have hsimd : SimdLow8 { rb with x8 := outPtr, x0 := selfPtr, x1 := otherPtr } rbMid := by
    rw [hrbM]; clear hrbM
    simp only [csp_iff, SimdLow8] at *
    simp only [*, and_self]
  refine Reaches.mono_pre ?_
    (reaches_forget2_after4 (f1 := fe51Add pt.X pt.Y) (f2 := fe51Sub pt.Y pt.X)
      (ed_add_proj_niels_epilogue (ctxMul := ctxMul) outPtr PP MM TT2d ZZ (edAdd P Q)
        { rb with x8 := outPtr, x0 := selfPtr, x1 := otherPtr } rbMid
        hout_lit hsp hsp_bound hvalid
        (by rw [hrbM]) (by rw [hrbM]) (by rw [hrbM]; rfl)
        (by rw [hrbM]) (by rw [hrbM]) (by rw [hrbM]) hsimd))
  sep_perm

/-! ## 3. `<&EdwardsPoint as Sub<&ProjectiveNielsPoint>>::sub` -/

set_option maxHeartbeats 400000 in
private theorem ed_sub_proj_niels_epilogue {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctxMul inProps : SepProp}
    (outPtr : BitVec 64) (PM MP TT2d ZZ : Fe51) (R : EdPoint)
    (rb0 rbMid : MachineRegs)
    (hout_lit : outPtr.toNat ≤ 18446744073709551456)
    (hsp_al : rb0.sp.toNat % 16 = 0)
    (hsp_bnd : 352 ≤ rb0.sp.toNat)
    (hvalid : Completed51Valid
      ⟨fe51Sub PM MP, fe51Add MP PM, fe51Sub (fe51Double ZZ) TT2d, fe51Add (fe51Double ZZ) TT2d⟩ R)
    (hx19 : rbMid.x19 = outPtr)
    (hx22 : rbMid.x22 = 36028797018963952#64)
    (hx23 : rbMid.x23 = 19#64)
    (hx24 : rbMid.x24 = 36028797018963664#64)
    (hx29 : rbMid.x29 = rb0.sp - 352#64 + 256#64)
    (hspM : rbMid.sp = rb0.sp - 352#64)
    (hsimd : SimdLow8 rb0 rbMid) :
    Reaches onExit
      (pl.atomAddr
        rNvXsc_NtNtNtCsk1SDsd9Puwl_16curve25519_dalek7backend6serial12curve_modelsRNtNtBb_7edwards12EdwardsPointINtNtNtCs2kXltWtc1W_4core3ops5arith3SubRNtB5_20ProjectiveNielsPointE3subAtom.id +
        0x114#64)
      ((CodeAtomLoaded
          rNvXsc_NtNtNtCsk1SDsd9Puwl_16curve25519_dalek7backend6serial12curve_modelsRNtNtBb_7edwards12EdwardsPointINtNtNtCs2kXltWtc1W_4core3ops5arith3SubRNtB5_20ProjectiveNielsPointE3subAtom
          pl ∗ ctxMul) ∗
       regsOwn rbMid ∗
       StackBelow (rb0.sp - 352#64) 224 ∗
       ptsToUninit (rb0.sp - 352#64) 8 ∗
       ptsToUninit (rb0.sp - 352#64 + 8#64) 40 ∗
       ptsToUninit (rb0.sp - 352#64 + 48#64) 40 ∗
       ptsTo (rb0.sp - 352#64 + 88#64) .full (fe51Bytes PM) ∗
       ptsTo (rb0.sp - 352#64 + 128#64) .full (fe51Bytes MP) ∗
       ptsTo (rb0.sp - 352#64 + 168#64) .full (fe51Bytes TT2d) ∗
       ptsTo (rb0.sp - 352#64 + 208#64) .full (fe51Bytes ZZ) ∗
       ptsToUninit (rb0.sp - 352#64 + 248#64) 8 ∗
       ptsTo (rb0.sp - 352#64 + 256#64) .full (Arm64.leBytes64 rb0.x29 ++ Arm64.leBytes64 rb0.x30) ∗
       ptsTo (rb0.sp - 352#64 + 272#64) .full (Arm64.leBytes64 rb0.x28 ++ Arm64.leBytes64 rb0.x27) ∗
       ptsTo (rb0.sp - 352#64 + 288#64) .full (Arm64.leBytes64 rb0.x26 ++ Arm64.leBytes64 rb0.x25) ∗
       ptsTo (rb0.sp - 352#64 + 304#64) .full (Arm64.leBytes64 rb0.x24 ++ Arm64.leBytes64 rb0.x23) ∗
       ptsTo (rb0.sp - 352#64 + 320#64) .full (Arm64.leBytes64 rb0.x22 ++ Arm64.leBytes64 rb0.x21) ∗
       ptsTo (rb0.sp - 352#64 + 336#64) .full (Arm64.leBytes64 rb0.x20 ++ Arm64.leBytes64 rb0.x19) ∗
       ptsToUninit outPtr 160 ∗
       inProps)
      (fun pc' =>
        ⌜pc' = rb0.x30⌝ ∗
        sepExists fun rb' =>
          ⌜CalleeSavedPreserved rb0 rb'⌝ ∗
          regsOwn rb' ∗ StackBelow rb0.sp 576 ∗
          (sepExists fun out : Completed51Point =>
            ⌜Completed51Valid out R⌝ ∗
            ptsTo outPtr .full (completed51Bytes out)) ∗
          inProps) := by
  obtain ⟨hv8, hv9, hv10, hv11, hv12, hv13, hv14, hv15⟩ := hsimd
  have hrbM : rbMid = { rbMid with
      x19 := outPtr, x22 := 36028797018963952#64, x23 := 19#64,
      x24 := 36028797018963664#64, x29 := rb0.sp - 352#64 + 256#64,
      sp := rb0.sp - 352#64 } := by
    cases rbMid; dsimp only at hx19 hx22 hx23 hx24 hx29 hspM
    subst hx19 hx22 hx23 hx24 hx29 hspM; rfl
  rw [hrbM]; clear hrbM
  have hhid_v := hide_pair hvalid True.intro; clear hvalid
  conv =>
    arg 3; arg 2; arg 2
    rw [ptsTo_fe51Bytes_eq (rb0.sp - 352#64 + 88#64),
        ptsTo_fe51Bytes_eq (rb0.sp - 352#64 + 128#64),
        ptsTo_fe51Bytes_eq (rb0.sp - 352#64 + 168#64),
        ptsTo_fe51Bytes_eq (rb0.sp - 352#64 + 208#64),
        ptsToUninit_160_split16 outPtr]
    dsimp only [fe51PtsTo]
    simp only [BitVec.add_assoc]
  sym_block
  sym_stack_free
  let outVal : Completed51Point :=
    ⟨fe51Sub PM MP, fe51Add MP PM, fe51Sub (fe51Double ZZ) TT2d, fe51Add (fe51Double ZZ) TT2d⟩
  refine finish_completed_ret (outVal := outVal) (hide_elim hhid_v).1 ?_
  conv =>
    arg 4; intro pc'
    rw [ptsTo_completed51Bytes_stp10 outPtr .full outVal]
    dsimp only [outVal]
    rw [← fe51Add_comm TT2d (fe51Double ZZ)]
    dsimp only [fe51Sub, fe51WeakReduce, fe51Add, fe51Double]
    simp only [lit_bias16_0, lit_bias16_k, lit_mask51, bv64_sub_add_eq,
      bv64_zext32_trunc32_shr51, zext64_trunc32_19, BitVec.add_assoc]
  conv =>
    arg 3; arg 2; arg 2
    simp only [lit_bias16_0, lit_bias16_k, lit_mask51, bv64_sub_add_eq,
      bv64_zext32_trunc32_shr51, zext64_trunc32_19, BitVec.add_assoc]
  sym_ret

set_option maxHeartbeats 400000 in
theorem ed_sub_proj_niels_atom_ok (onExit : ProcessOutcome → Prop) (pl : LinkPlacement)
    {ctxMul : SepProp} [SepPersistent ctxMul]
    (outPtr selfPtr otherPtr : BitVec 64) (dqSelf dqOther : Dfrac)
    (pt : Ed51Point) (n : ProjNiels51) (P Q : EdPoint)
    (hMul : ∀ (dst pA pB : BitVec 64) (dA dB : Dfrac) (a b : Fe51),
      AbiCallOk onExit (pl.symAddr fe51MulSym) ctxMul (fe51MulSpec dst pA pB dA dB a b))
    (hven : ∀ off ∈ edProjNielsCallOffsets,
      pl.veneerAt
        rNvXsc_NtNtNtCsk1SDsd9Puwl_16curve25519_dalek7backend6serial12curve_modelsRNtNtBb_7edwards12EdwardsPointINtNtNtCs2kXltWtc1W_4core3ops5arith3SubRNtB5_20ProjectiveNielsPointE3subAtom.id
        off = none) :
    AbiCallOk onExit
      (pl.atomAddr
        rNvXsc_NtNtNtCsk1SDsd9Puwl_16curve25519_dalek7backend6serial12curve_modelsRNtNtBb_7edwards12EdwardsPointINtNtNtCs2kXltWtc1W_4core3ops5arith3SubRNtB5_20ProjectiveNielsPointE3subAtom.id)
      (CodeAtomLoaded
          rNvXsc_NtNtNtCsk1SDsd9Puwl_16curve25519_dalek7backend6serial12curve_modelsRNtNtBb_7edwards12EdwardsPointINtNtNtCs2kXltWtc1W_4core3ops5arith3SubRNtB5_20ProjectiveNielsPointE3subAtom
          pl ∗
        ctxMul)
      (edSubProjNielsSpec outPtr selfPtr otherPtr dqSelf dqOther pt n P Q) := by
  have hmul (off : Nat) (hm : off ∈ edProjNielsCallOffsets)
      (dst pA pB : BitVec 64) (dA dB : Dfrac) (a b : Fe51) :
      AbiCallOk onExit
        (pl.callTarget
          rNvXsc_NtNtNtCsk1SDsd9Puwl_16curve25519_dalek7backend6serial12curve_modelsRNtNtBb_7edwards12EdwardsPointINtNtNtCs2kXltWtc1W_4core3ops5arith3SubRNtB5_20ProjectiveNielsPointE3subAtom.id
          off
          (.sym "_RNvXs5_NtNtNtNtCsk1SDsd9Puwl_16curve25519_dalek7backend6serial3u645fieldRNtB5_14FieldElement51NtNtNtCs2kXltWtc1W_4core3ops5arith3Mul3mul" false))
        ctxMul
        (fe51MulSpec dst pA pB dA dB a b) := by
    have hv := hven off hm
    simpa [LinkPlacement.callTarget, hv, LinkPlacement.targetBase, fe51MulSym] using
      hMul dst pA pB dA dB a b
  apply AbiCallOk.of_exact_stack
  intro rb hsp
  dsimp only [edSubProjNielsSpec]
  sym_open_inv as ⟨hx8, hx0, hx1, hpt, hn, hout_bnd, hself_bnd, hother_bnd⟩
  have hrb : rb = { rb with x8 := outPtr, x0 := selfPtr, x1 := otherPtr } := by
    cases rb; dsimp only at hx8 hx0 hx1; subst hx8 hx0 hx1; rfl
  rw [hrb]; clear hrb hx8 hx0 hx1
  dsimp only at hsp ⊢
  have h264 : (2 ^ 64 : Nat) = 18446744073709551616 := by decide
  have hout_lit : outPtr.toNat ≤ 18446744073709551456 := by omega
  have bself80 := ptr_off_bnd (off := 80#64) hself_bnd
  have bself120 := ptr_off_bnd (off := 120#64) hself_bnd
  have bother0 : otherPtr.toNat ≤ 18446744073709551576 := by omega
  have bother40 := ptr_off_bnd (off := 40#64) hother_bnd
  have bother80 := ptr_off_bnd (off := 80#64) hother_bnd
  have bother120 := ptr_off_bnd (off := 120#64) hother_bnd
  clear hout_bnd hself_bnd hother_bnd
  have hhid_in := hide_pair hpt hn
  clear hpt hn
  conv =>
    arg 3; arg 2; arg 2
    rw [ptsTo_ed51Bytes_eq selfPtr, ptsTo_projNiels51Bytes_eq otherPtr]
    dsimp only [ed51PtsTo]
    rw [ptsTo_fe51Bytes_eq selfPtr, ptsTo_fe51Bytes_eq (selfPtr + 40#64)]
    dsimp only [fe51PtsTo]
    simp only [BitVec.add_assoc]
  sym_stack_alloc 352
  have hsp352 : (352#64 : BitVec 64).toNat ≤ rb.sp.toNat := by simp only [BitVec.toNat_ofNat]; omega
  have bs8 := slot_sp_bnd (off := 8#64) hsp352
  have bs48 := slot_sp_bnd (off := 48#64) hsp352
  have bs88 := slot_sp_bnd (off := 88#64) hsp352
  have bs128 := slot_sp_bnd (off := 128#64) hsp352
  have bs168 := slot_sp_bnd (off := 168#64) hsp352
  have bs208 := slot_sp_bnd (off := 208#64) hsp352
  conv => arg 3; rw [ptsToUninit_352_split (rb.sp - 352#64)]
  sym_block
  have hslot_add := join_fe51_add_stp
    (rb.sp - 352#64 + 8#64) (rb.sp - 352#64 + 24#64) (rb.sp - 352#64 + 40#64) pt.X pt.Y
    (by rw [BitVec.add_assoc]; rfl) (by rw [BitVec.add_assoc]; rfl)
  have hslot_sub := join_fe51_sub_stp
    (rb.sp - 352#64 + 48#64) (rb.sp - 352#64 + 64#64) (rb.sp - 352#64 + 80#64) pt.Y pt.X
    (by rw [BitVec.add_assoc]; rfl) (by rw [BitVec.add_assoc]; rfl)
  sep_rw [hslot_add, hslot_sub]
  have ha0 := (fe51Add_wide_of_tight (hide_elim hhid_in).1.1.1 (hide_elim hhid_in).1.1.2.1).1
  have hb0 := EdwardsDefs.Fe51Med.toWide (hide_elim hhid_in).2.1.2.1
  sym_call (hmul 0xe0 (by decide) (rb.sp - 352#64 + 88#64) (rb.sp - 352#64 + 8#64) (otherPtr + 40#64)
    .full dqOther (fe51Add pt.X pt.Y) n.Y_minus_X)
  clear ha0 hb0
  sym_open_inv as ⟨PM, hPM_t, hPM_fp⟩
  have hhid_PM := hide_pair hPM_t hPM_fp; clear hPM_t hPM_fp
  sym_block
  have ha1 := Field51Base.Fe51Tight.toWide
    (fe51Sub_props (Field51Base.Fe51Tight.toWide (hide_elim hhid_in).1.1.2.1)
      (Field51Base.Fe51Tight.toWide (hide_elim hhid_in).1.1.1)).1
  have hb1 := EdwardsDefs.Fe51Med.toWide (hide_elim hhid_in).2.1.1
  sym_call (hmul 0xf0 (by decide) (rb.sp - 352#64 + 128#64) (rb.sp - 352#64 + 48#64) otherPtr
    .full dqOther (fe51Sub pt.Y pt.X) n.Y_plus_X)
  clear ha1 hb1
  sym_open_inv as ⟨MP, hMP_t, hMP_fp⟩
  have hhid_MP := hide_pair hMP_t hMP_fp; clear hMP_t hMP_fp
  sym_block
  (conv => arg 3; arg 2; arg 1; simp only [sp_fp_sub_eq rb.sp 352#64 256#64 88#64 168#64])
  have ha2 := Field51Base.Fe51Tight.toWide (hide_elim hhid_in).1.1.2.2.2
  have hb2 := Field51Base.Fe51Tight.toWide (hide_elim hhid_in).2.1.2.2.2
  sym_call (hmul 0x100 (by decide) (rb.sp - 352#64 + 168#64) (selfPtr + 120#64) (otherPtr + 120#64)
    dqSelf dqOther pt.T n.T2d)
  clear ha2 hb2
  sym_open_inv as ⟨TT2d, hTT2d_t, hTT2d_fp⟩
  have hhid_TT := hide_pair hTT2d_t hTT2d_fp; clear hTT2d_t hTT2d_fp
  sym_block
  (conv => arg 3; arg 2; arg 1; simp only [sp_fp_sub_eq rb.sp 352#64 256#64 48#64 208#64])
  have ha3 := Field51Base.Fe51Tight.toWide (hide_elim hhid_in).1.1.2.2.1
  have hb3 := Field51Base.Fe51Tight.toWide (hide_elim hhid_in).2.1.2.2.1
  sym_call (hmul 0x110 (by decide) (rb.sp - 352#64 + 208#64) (selfPtr + 80#64) (otherPtr + 80#64)
    dqSelf dqOther pt.Z n.Z)
  clear ha3 hb3
  sym_open_inv as ⟨ZZ, hZZ_t, hZZ_fp⟩
  have hvalid : Completed51Valid
      ⟨fe51Sub PM MP, fe51Add MP PM, fe51Sub (fe51Double ZZ) TT2d, fe51Add (fe51Double ZZ) TT2d⟩
      (edSub P Q) :=
    edSubProjNiels_completed_valid (hide_elim hhid_in).1 (hide_elim hhid_in).2
      (hide_elim hhid_PM).1 (hide_elim hhid_MP).1 (hide_elim hhid_TT).1 hZZ_t
      (hide_elim hhid_PM).2 (hide_elim hhid_MP).2 (hide_elim hhid_TT).2 hZZ_fp
  clear hZZ_t hZZ_fp hhid_in hhid_PM hhid_MP hhid_TT
  conv =>
    arg 4; intro pc'
    rw [ptsTo_ed51Bytes_eq selfPtr, ptsTo_projNiels51Bytes_eq otherPtr]
    dsimp only [ed51PtsTo]
    rw [ptsTo_fe51Bytes_eq selfPtr, ptsTo_fe51Bytes_eq (selfPtr + 40#64)]
    dsimp only [fe51PtsTo]
    simp only [BitVec.add_assoc]
  apply reaches_bind_regs; intro rbMid hrbM
  have hsimd : SimdLow8 { rb with x8 := outPtr, x0 := selfPtr, x1 := otherPtr } rbMid := by
    rw [hrbM]; clear hrbM
    simp only [csp_iff, SimdLow8] at *
    simp only [*, and_self]
  refine Reaches.mono_pre ?_
    (reaches_forget2_after4 (f1 := fe51Add pt.X pt.Y) (f2 := fe51Sub pt.Y pt.X)
      (ed_sub_proj_niels_epilogue (ctxMul := ctxMul) outPtr PM MP TT2d ZZ (edSub P Q)
        { rb with x8 := outPtr, x0 := selfPtr, x1 := otherPtr } rbMid
        hout_lit hsp hsp_bound hvalid
        (by rw [hrbM]) (by rw [hrbM]) (by rw [hrbM]; rfl)
        (by rw [hrbM]) (by rw [hrbM]) (by rw [hrbM]) hsimd))
  sep_perm

end LibsignalBinary.Proofs.Crypto.Curve25519.EdwardsModelsAdd
