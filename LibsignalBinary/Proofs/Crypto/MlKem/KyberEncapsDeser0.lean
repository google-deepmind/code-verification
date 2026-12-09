/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import ProofLib
public import LibsignalBinary.Proofs.HookDischarge.CryptoMlKem.Poly.Lane16 -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Crypto.MlKem.Ntt1024Base -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Crypto.MlKem.KyberEncapsCtx -- proof-setup: allow-public-import
import GeneratedLean.CryptoAtoms
import VerifiedLibraries.MuslRust.Proofs.Leaves.Memcpy
import LibsignalBinary.Proofs.Crypto.MlKem.Ntt1024Rodata
import LibsignalBinary.Proofs.Crypto.MlKem.KyberEncapsGlue0
import LibsignalBinary.Proofs.Crypto.MlKem.KyberEncapsGlueInit0
import LibsignalBinary.Proofs.Crypto.MlKem.KyberSampleStep0
import LibsignalBinary.Proofs.Crypto.MlKem.KyberSampleBridge0
import LibsignalBinary.Proofs.Crypto.MlKem.KyberSampleBridge1
import LibsignalBinary.Proofs.Crypto.MlKem.SimdStep
import LibsignalBinary.Proofs.Crypto.MlKem.Ntt1024Step
import LibsignalBinary.Proofs.Crypto.MlKem.Ntt1024Deser12Base
meta import Lean
meta import ProofLib
meta import LibsignalBinary.Proofs.Crypto.MlKem.SimdStep
meta import LibsignalBinary.Proofs.Crypto.MlKem.Ntt1024Base
meta import LibsignalBinary.Proofs.Crypto.MlKem.Ntt1024Step
meta import LibsignalBinary.Proofs.Crypto.MlKem.Ntt1024Deser12Base

/-!
# Straight-Line & `memcpy` Helpers for Encaps Public-Key Deserialization (`KyberEncapsDeser0`)

Proves the straight-line zero-fill / pointer-setup segments and 512-byte `memcpy` steppers across
`kyberEncapsNeonAtom` `+0x02c0 .. +0x072c` (`LibsignalBinary`).
-/

set_option autoImplicit false

public section

namespace LibsignalBinary.Proofs.Crypto.MlKem.KyberEncapsDeser0

open Arm64 (leBytes128 word32OfBytesLE)
open Arm64.Process (ProcessOutcome)
open AtomSep (CalleeSavedPreserved Entails MachineRegs Reaches SepProp emp ptsTo
  ptsToUninit regsOwn sepConj_assoc sepConj_mono_left sepConj_mono_right)
open AtomSep.ObjLink (CodeAtom CodeAtomLoaded LinkPlacement RODataAtomLoaded relocSiteAt)
open VerifiedLibraries.MuslRust (memcpyAtom)
open LibsignalBinary.Generated.Crypto (cst16_off2540Atom)
open LibsignalBinary.Proofs.HookDischarge.CryptoMlKem.Poly.Lane16 (dup8x16)
open LibsignalBinary.Proofs.Crypto.MlKem.Ntt1024Base (
  kyberEncapsNeonAtom kyberEncapsNeonAtom_bytes_len
  subAtom shiftPl codeAtomLoaded_subslice_noRelocs
  uninitSlots ptsToUninit_eq_uninitSlots dup4x32
)
open LibsignalBinary.Proofs.Crypto.MlKem.Ntt1024Rodata (
  KyberEncapsRodataCtx cst16_off2540_word128
)
open LibsignalBinary.Proofs.Crypto.MlKem.KyberEncapsCtx (
  encapsNeonCallOffs Kyber1024Placement Kyber1024LoadedCtx
)
open LibsignalBinary.Proofs.Crypto.MlKem.KyberEncapsGlue0 (bind_regs with_subAtom)
open LibsignalBinary.Proofs.Crypto.MlKem.KyberEncapsGlueInit0 (
  bupd_step_left bupd_step_right ptsTo_uninit_of_full_len reaches_demote_ptsTo
)
open LibsignalBinary.Proofs.Crypto.MlKem.KyberSampleStep0 (sp_off_no_wrap)
open LibsignalBinary.Proofs.Crypto.MlKem.KyberSampleBridge0 (step_sample_memcpy_overwrite)
open LibsignalBinary.Proofs.Crypto.MlKem.KyberSampleBridge1 (
  shiftAtomPl shiftAtomPl_atomAddr_self checkSubCodeAtom
  codeAtomLoaded_subAtom roDataAtomLoaded_shiftAtomPl_eq
)

/-! ## 1. Constants, Zero-Slot Helpers, & Sub-Atom Slices -/

@[expose] def tbl2540Val : BitVec 128 := 0x0b0a0a09080707060504040302010100#128

private theorem mapSimdLanes_dup_3329 :
    (Arm64.mapSimdLanes true 16 0#128 fun _ =>
      BitVec.zeroExtend 128 (BitVec.zeroExtend 64 (BitVec.truncate 32 3329#64)) &&& 65535#128) =
    dup8x16 3329#16 := by
  dsimp only [Arm64.mapSimdLanes]; simp only [Std.Legacy.Range.forIn_eq_forIn_range']; decide

private theorem mvni_msl16_3_eq :
    (340261597812727650982291982701393870848#128 : BitVec 128) =
    dup4x32 0xfffc0000#32 := by decide

private def zeroSlots16 (base : BitVec 64) (startOff : Nat) : Nat → SepProp
  | 0 => emp
  | n + 1 =>
    ptsTo (base + BitVec.ofNat 64 startOff) .full (leBytes128 0#128) ∗
      zeroSlots16 base (startOff + 16) n

private theorem zeroSlots16_bupd_uninitSlots (base : BitVec 64) (startOff n : Nat) :
    zeroSlots16 base startOff n ⊢ |==> uninitSlots base startOff 16 n := by
  induction n generalizing startOff with
  | zero => exact AtomSep.bupd_intro emp
  | succ k ih =>
    dsimp only [zeroSlots16, uninitSlots]
    exact AtomSep.goal_bupd_trans _ _ _
      (bupd_step_left (ptsTo_uninit_of_full_len _ _ 16 (AtomSep.length_leBytes128 0#128)))
      (bupd_step_right (ih (startOff + 16)))

private theorem reaches_zeroSlots32_to_uninit512 {onExit : ProcessOutcome → Prop}
    {pc spF : BitVec 64} {P : SepProp} (R : SepProp) {post : BitVec 64 → SepProp}
    (hperm : P ⊢ zeroSlots16 spF 0xa30 32 ∗ R)
    (hcont : Reaches onExit pc (ptsToUninit (spF + 0xa30#64) 512 ∗ R) post) :
    Reaches onExit pc P post := by
  refine AtomSep.Reaches.bupd_left (Q := ptsToUninit (spF + 0xa30#64) 512 ∗ R) ?_ hcont
  refine Entails.trans hperm ?_
  rw [show (512 : Nat) = 16 * 32 from rfl,
      ptsToUninit_eq_uninitSlots spF 0xa30 16 32 (by decide)]
  exact bupd_step_left (zeroSlots16_bupd_uninitSlots spF 0xa30 32)

theorem kyberCtx_code (pl : LinkPlacement) :
    Kyber1024LoadedCtx pl ⊢ CodeAtomLoaded kyberEncapsNeonAtom pl := by
  dsimp only [Kyber1024LoadedCtx]; sep_cancel

private theorem kyberCtx_memcpy_atom (pl : LinkPlacement) :
    Kyber1024LoadedCtx pl ⊢ CodeAtomLoaded memcpyAtom pl := by
  dsimp only [Kyber1024LoadedCtx]; sep_cancel

private theorem kyberCtx_cst2540 (pl : LinkPlacement) :
    Kyber1024LoadedCtx pl ⊢ RODataAtomLoaded cst16_off2540Atom pl := by
  have hro : Kyber1024LoadedCtx pl ⊢ KyberEncapsRodataCtx pl := by
    dsimp only [Kyber1024LoadedCtx]; sep_cancel
  refine Entails.trans hro ?_
  dsimp only [KyberEncapsRodataCtx]; sep_cancel

private theorem kyberEncapsNeonAtom_al : Nat.max kyberEncapsNeonAtom.align 4 % 4 = 0 := by
  decide +kernel

private def segDeser0A : CodeAtom := subAtom 5100 (kyber_slice_bytes% kyberEncapsNeonAtom 0x02c0 0x0090)
private def segDeser0B : CodeAtom :=
  { id := { unit := "mlkem_kyber1024_deser", idx := 5101 }, align := 4
    bytes := kyber_slice_bytes% kyberEncapsNeonAtom 0x0350 0x0014
    relocs := [
      { offset := 0x00, kind := .adrpHi21, target := .atom cst16_off2540Atom.id 0, addend := 0 },
      { offset := 0x04, kind := .ldst128Lo12, target := .atom cst16_off2540Atom.id 0, addend := 0 } ] }
private def segDeser0Post : CodeAtom := subAtom 5102 (kyber_slice_bytes% kyberEncapsNeonAtom 0x03c4 0x0014)
private def segDeser1Pre : CodeAtom := subAtom 5103 (kyber_slice_bytes% kyberEncapsNeonAtom 0x03dc 0x009c)
private def segDeser1Post : CodeAtom := subAtom 5104 (kyber_slice_bytes% kyberEncapsNeonAtom 0x04d8 0x001c)
private def segDeser2Pre : CodeAtom := subAtom 5105 (kyber_slice_bytes% kyberEncapsNeonAtom 0x04f8 0x009c)
private def segDeser2Post : CodeAtom := subAtom 5106 (kyber_slice_bytes% kyberEncapsNeonAtom 0x05f4 0x001c)
private def segDeser3Pre : CodeAtom := subAtom 5107 (kyber_slice_bytes% kyberEncapsNeonAtom 0x0614 0x0098)
private def segDeser3Post : CodeAtom := subAtom 5108 (kyber_slice_bytes% kyberEncapsNeonAtom 0x070c 0x001c)

private theorem segDeser0A_len : segDeser0A.bytes.length = 0x0090 := by decide +kernel
private theorem segDeser0A_norel : segDeser0A.relocs = [] := rfl
private theorem segDeser0A_al : Nat.max segDeser0A.align 4 % 4 = 0 := rfl
private theorem segDeser0B_ok : checkSubCodeAtom kyberEncapsNeonAtom segDeser0B 0x0350 = true := by decide +kernel
private theorem segDeser0Post_len : segDeser0Post.bytes.length = 0x0014 := by decide +kernel
private theorem segDeser0Post_norel : segDeser0Post.relocs = [] := rfl
private theorem segDeser0Post_al : Nat.max segDeser0Post.align 4 % 4 = 0 := rfl
private theorem segDeser1Pre_len : segDeser1Pre.bytes.length = 0x009c := by decide +kernel
private theorem segDeser1Pre_norel : segDeser1Pre.relocs = [] := rfl
private theorem segDeser1Pre_al : Nat.max segDeser1Pre.align 4 % 4 = 0 := rfl
private theorem segDeser1Post_len : segDeser1Post.bytes.length = 0x001c := by decide +kernel
private theorem segDeser1Post_norel : segDeser1Post.relocs = [] := rfl
private theorem segDeser1Post_al : Nat.max segDeser1Post.align 4 % 4 = 0 := rfl
private theorem segDeser2Pre_len : segDeser2Pre.bytes.length = 0x009c := by decide +kernel
private theorem segDeser2Pre_norel : segDeser2Pre.relocs = [] := rfl
private theorem segDeser2Pre_al : Nat.max segDeser2Pre.align 4 % 4 = 0 := rfl
private theorem segDeser2Post_len : segDeser2Post.bytes.length = 0x001c := by decide +kernel
private theorem segDeser2Post_norel : segDeser2Post.relocs = [] := rfl
private theorem segDeser2Post_al : Nat.max segDeser2Post.align 4 % 4 = 0 := rfl
private theorem segDeser3Pre_len : segDeser3Pre.bytes.length = 0x0098 := by decide +kernel
private theorem segDeser3Pre_norel : segDeser3Pre.relocs = [] := rfl
private theorem segDeser3Pre_al : Nat.max segDeser3Pre.align 4 % 4 = 0 := rfl
private theorem segDeser3Post_len : segDeser3Post.bytes.length = 0x001c := by decide +kernel
private theorem segDeser3Post_norel : segDeser3Post.relocs = [] := rfl
private theorem segDeser3Post_al : Nat.max segDeser3Post.align 4 % 4 = 0 := rfl

set_option maxRecDepth 2000 in
private theorem subslice_deser0A (pl : LinkPlacement) :
    CodeAtomLoaded kyberEncapsNeonAtom pl ⊢
      CodeAtomLoaded segDeser0A (shiftPl pl (pl.atomAddr kyberEncapsNeonAtom.id + 0x02c0#64)) :=
  codeAtomLoaded_subslice_noRelocs (start := 0x02c0) (len := 0x0090) kyberEncapsNeonAtom_bytes_len
    (by decide +kernel) (hrel := by decide +kernel)
set_option maxRecDepth 2000 in
private theorem subslice_deser0Post (pl : LinkPlacement) :
    CodeAtomLoaded kyberEncapsNeonAtom pl ⊢
      CodeAtomLoaded segDeser0Post (shiftPl pl (pl.atomAddr kyberEncapsNeonAtom.id + 0x03c4#64)) :=
  codeAtomLoaded_subslice_noRelocs (start := 0x03c4) (len := 0x0014) kyberEncapsNeonAtom_bytes_len
    (by decide +kernel) (hrel := by decide +kernel)
set_option maxRecDepth 2000 in
private theorem subslice_deser1Pre (pl : LinkPlacement) :
    CodeAtomLoaded kyberEncapsNeonAtom pl ⊢
      CodeAtomLoaded segDeser1Pre (shiftPl pl (pl.atomAddr kyberEncapsNeonAtom.id + 0x03dc#64)) :=
  codeAtomLoaded_subslice_noRelocs (start := 0x03dc) (len := 0x009c) kyberEncapsNeonAtom_bytes_len
    (by decide +kernel) (hrel := by decide +kernel)
set_option maxRecDepth 2000 in
private theorem subslice_deser1Post (pl : LinkPlacement) :
    CodeAtomLoaded kyberEncapsNeonAtom pl ⊢
      CodeAtomLoaded segDeser1Post (shiftPl pl (pl.atomAddr kyberEncapsNeonAtom.id + 0x04d8#64)) :=
  codeAtomLoaded_subslice_noRelocs (start := 0x04d8) (len := 0x001c) kyberEncapsNeonAtom_bytes_len
    (by decide +kernel) (hrel := by decide +kernel)
set_option maxRecDepth 2000 in
private theorem subslice_deser2Pre (pl : LinkPlacement) :
    CodeAtomLoaded kyberEncapsNeonAtom pl ⊢
      CodeAtomLoaded segDeser2Pre (shiftPl pl (pl.atomAddr kyberEncapsNeonAtom.id + 0x04f8#64)) :=
  codeAtomLoaded_subslice_noRelocs (start := 0x04f8) (len := 0x009c) kyberEncapsNeonAtom_bytes_len
    (by decide +kernel) (hrel := by decide +kernel)
set_option maxRecDepth 2000 in
private theorem subslice_deser2Post (pl : LinkPlacement) :
    CodeAtomLoaded kyberEncapsNeonAtom pl ⊢
      CodeAtomLoaded segDeser2Post (shiftPl pl (pl.atomAddr kyberEncapsNeonAtom.id + 0x05f4#64)) :=
  codeAtomLoaded_subslice_noRelocs (start := 0x05f4) (len := 0x001c) kyberEncapsNeonAtom_bytes_len
    (by decide +kernel) (hrel := by decide +kernel)
set_option maxRecDepth 2000 in
private theorem subslice_deser3Pre (pl : LinkPlacement) :
    CodeAtomLoaded kyberEncapsNeonAtom pl ⊢
      CodeAtomLoaded segDeser3Pre (shiftPl pl (pl.atomAddr kyberEncapsNeonAtom.id + 0x0614#64)) :=
  codeAtomLoaded_subslice_noRelocs (start := 0x0614) (len := 0x0098) kyberEncapsNeonAtom_bytes_len
    (by decide +kernel) (hrel := by decide +kernel)
set_option maxRecDepth 2000 in
private theorem subslice_deser3Post (pl : LinkPlacement) :
    CodeAtomLoaded kyberEncapsNeonAtom pl ⊢
      CodeAtomLoaded segDeser3Post (shiftPl pl (pl.atomAddr kyberEncapsNeonAtom.id + 0x070c#64)) :=
  codeAtomLoaded_subslice_noRelocs (start := 0x070c) (len := 0x001c) kyberEncapsNeonAtom_bytes_len
    (by decide +kernel) (hrel := by decide +kernel)

theorem enc_rel_03d8 : relocSiteAt kyberEncapsNeonAtom.relocs 0x03d8 =
    some { offset := 0x03d8, kind := .call26, target := .sym "memcpy" false, addend := 0 } := by decide +kernel
theorem enc_rel_04f4 : relocSiteAt kyberEncapsNeonAtom.relocs 0x04f4 =
    some { offset := 0x04f4, kind := .call26, target := .sym "memcpy" false, addend := 0 } := by decide +kernel
theorem enc_rel_0610 : relocSiteAt kyberEncapsNeonAtom.relocs 0x0610 =
    some { offset := 0x0610, kind := .call26, target := .sym "memcpy" false, addend := 0 } := by decide +kernel
theorem enc_rel_0728 : relocSiteAt kyberEncapsNeonAtom.relocs 0x0728 =
    some { offset := 0x0728, kind := .call26, target := .sym "memcpy" false, addend := 0 } := by decide +kernel
theorem enc_w0_03d8 :
    (word32OfBytesLE kyberEncapsNeonAtom.bytes 0x03d8) &&& 0xfc000000#32 = 0x94000000#32 := by decide +kernel
theorem enc_w0_04f4 :
    (word32OfBytesLE kyberEncapsNeonAtom.bytes 0x04f4) &&& 0xfc000000#32 = 0x94000000#32 := by decide +kernel
theorem enc_w0_0610 :
    (word32OfBytesLE kyberEncapsNeonAtom.bytes 0x0610) &&& 0xfc000000#32 = 0x94000000#32 := by decide +kernel
theorem enc_w0_0728 :
    (word32OfBytesLE kyberEncapsNeonAtom.bytes 0x0728) &&& 0xfc000000#32 = 0x94000000#32 := by decide +kernel

/-! ## 2. Per-Phase Straight-Line & `memcpy` Steppers (`+0x02c0 .. +0x0728`) -/

theorem step_deser_memcpy {onExit : ProcessOutcome → Prop}
    {pl : LinkPlacement} (hpl : Kyber1024Placement pl)
    {off dstOff : Nat} {rb : MachineRegs} {spF : BitVec 64}
    {srcBs : List (BitVec 8)} {R : SepProp} {post : BitVec 64 → SepProp}
    (hrel : relocSiteAt kyberEncapsNeonAtom.relocs off =
      some { offset := off, kind := .call26, target := .sym "memcpy" false, addend := 0 })
    (hw0 : (word32OfBytesLE kyberEncapsNeonAtom.bytes off) &&& 0xfc000000#32 = 0x94000000#32)
    (hmem : off ∈ encapsNeonCallOffs := by decide)
    (hspF_va : spF.toNat + 32992 ≤ 2 ^ 64) (hspF_al : spF.toNat % 16 = 0)
    (hdst_bnd : dstOff + 512 ≤ 32992 := by decide)
    (hlen : srcBs.length = 512)
    (hsp : rb.sp = spF) (hx0 : rb.x0 = spF + BitVec.ofNat 64 dstOff)
    (hx1 : rb.x1 = spF + 0xa30#64) (hx2 : rb.x2 = 512#64)
    (hcont : ∀ rb', CalleeSavedPreserved rb rb' →
      Reaches onExit (pl.atomAddr kyberEncapsNeonAtom.id + BitVec.ofNat 64 (off + 4))
        (Kyber1024LoadedCtx pl ∗ regsOwn rb' ∗
          ptsTo (spF + BitVec.ofNat 64 dstOff) .full srcBs ∗
          ptsToUninit (spF + 0xa30#64) 512 ∗ R) post) :
    Reaches onExit (pl.atomAddr kyberEncapsNeonAtom.id + BitVec.ofNat 64 off)
      (Kyber1024LoadedCtx pl ∗ regsOwn rb ∗
        ptsTo (spF + BitVec.ofNat 64 dstOff) .full (List.replicate 512 0#8) ∗
        ptsTo (spF + 0xa30#64) .full srcBs ∗ R) post := by
  refine step_sample_memcpy_overwrite
    (kyberCtx_code pl) (kyberCtx_memcpy_atom pl) hpl.sym_memcpy
    (hpl.veneer_encaps off hmem) hrel hw0 kyberEncapsNeonAtom_al
    (by rw [hsp]; exact hspF_al) hx0 hx1 (by rw [hx2]; rfl)
    List.length_replicate hlen
    (sp_off_no_wrap hspF_va hdst_bnd) (sp_off_no_wrap hspF_va (by decide))
    fun rb' hcs _ => ?_
  refine reaches_demote_ptsTo (addr := spF + 0xa30#64)
    (R := Kyber1024LoadedCtx pl ∗ regsOwn rb' ∗
      ptsTo (spF + BitVec.ofNat 64 dstOff) .full srcBs ∗ R) hlen (by sep_perm) ?_
  refine Reaches.mono_pre ?_ (hcont rb' hcs)
  sep_perm

theorem step_deser0_pre {onExit : ProcessOutcome → Prop}
    {pl : LinkPlacement} {R : SepProp}
    {rb : MachineRegs} {spF pkPtr : BitVec 64} {post : BitVec 64 → SepProp}
    (hsp : rb.sp = spF) (hsp_al : spF.toNat % 16 = 0) (hx20 : rb.x20 = pkPtr)
    (hcont : ∀ rb1 : MachineRegs,
      rb1.sp = spF → rb1.x8 = 0#64 → rb1.x9 = pkPtr →
      rb1.x19 = rb.x19 → rb1.x20 = pkPtr → rb1.x21 = rb.x21 →
      rb1.x22 = rb.x22 → rb1.x23 = rb.x23 → rb1.x24 = rb.x24 →
      rb1.x26 = rb.x26 → rb1.x29 = rb.x29 →
      rb1.simd.v0 = dup8x16 3329#16 → rb1.simd.v1 = dup4x32 0xfffc0000#32 →
      rb1.simd.v6 = tbl2540Val →
      Reaches onExit (pl.atomAddr kyberEncapsNeonAtom.id + 0x0364#64)
        (Kyber1024LoadedCtx pl ∗ regsOwn rb1 ∗ ptsToUninit (spF + 0xa30#64) 512 ∗ R) post) :
    Reaches onExit (pl.atomAddr kyberEncapsNeonAtom.id + 0x02c0#64)
      (Kyber1024LoadedCtx pl ∗ regsOwn rb ∗ ptsToUninit (spF + 0xa30#64) 512 ∗ R) post := by
  subst hsp hx20
  have hcode := kyberCtx_code pl
  have hro := kyberCtx_cst2540 pl
  let plSub := shiftAtomPl pl kyberEncapsNeonAtom.id segDeser0B.id 0x0350
  let subCtx := CodeAtomLoaded segDeser0B plSub ∗ RODataAtomLoaded cst16_off2540Atom plSub
  have hro_sub : RODataAtomLoaded cst16_off2540Atom pl ⊢ RODataAtomLoaded cst16_off2540Atom plSub := by
    dsimp only [plSub]; rw [roDataAtomLoaded_shiftAtomPl_eq (datom := cst16_off2540Atom)]; exact Entails.rfl
  have hpers : Kyber1024LoadedCtx pl ⊢ (subCtx ∗ Kyber1024LoadedCtx pl) := by
    have hc := AtomSep.extract_pers (Entails.trans hcode (codeAtomLoaded_subAtom segDeser0B_ok))
    have hr := AtomSep.extract_pers (Entails.trans hro hro_sub)
    refine Entails.trans hc (Entails.trans (sepConj_mono_right _ hr) ?_)
    dsimp only [subCtx]; simp only [sepConj_assoc]; exact Entails.rfl
  refine Reaches.mono_pre
    (P' := Kyber1024LoadedCtx pl ∗ regsOwn rb ∗ ptsToUninit (rb.sp + 0xa30#64) 512 ∗ subCtx ∗ R)
    (by refine Entails.trans (sepConj_mono_left _ hpers) ?_; sep_perm) ?_
  rw [show (512 : Nat) = 16 * 32 from rfl,
      ptsToUninit_eq_uninitSlots rb.sp 0xa30 16 32 (by decide)]
  refine with_subAtom hcode (subslice_deser0A pl) ?_
  dsimp only [uninitSlots]
  sym_kyber_seg segDeser0A segDeser0A_len segDeser0A_norel segDeser0A_al to 0x0090
  apply bind_regs; intro rbA hrbA
  have hpcA : (shiftPl pl (pl.atomAddr kyberEncapsNeonAtom.id + 0x02c0#64)).atomAddr segDeser0A.id + 0x0090#64 =
      pl.atomAddr kyberEncapsNeonAtom.id + 0x0350#64 := by
    dsimp [shiftPl]; rw [BitVec.add_assoc]; rfl
  have hpcB_in : pl.atomAddr kyberEncapsNeonAtom.id + 0x0350#64 =
      plSub.atomAddr segDeser0B.id + 0#64 := by
    dsimp only [plSub]; rw [shiftAtomPl_atomAddr_self, BitVec.add_zero]
  rw [hpcA, hpcB_in]
  refine Reaches.mono_pre (AtomSep.sepConj_elim_right _ _) ?_
  refine Reaches.mono_pre (P' := subCtx ∗ regsOwn rbA ∗
      ptsToUninit (rb.sp + 0xa30#64) 16 ∗
      ptsToUninit (rb.sp + 0xa40#64) 16 ∗
      (zeroSlots16 rb.sp 0xa50 30 ∗ Kyber1024LoadedCtx pl ∗ R))
    (by simp only [zeroSlots16, AtomSep.emp_sepConj, sepConj_assoc, Nat.reduceAdd]; sep_perm) ?_
  dsimp only [subCtx]
  have hspA : rbA.sp = rb.sp := by subst hrbA; rfl
  have hspA_al : rbA.sp.toNat % 16 = 0 := by rw [hspA]; exact hsp_al
  have hv2A : rbA.simd.v2 = 0#128 := by subst hrbA; rfl
  rw [show rb.sp + 0xa30#64 = rbA.sp + 0xa30#64 by rw [hspA],
      show rb.sp + 0xa40#64 = rbA.sp + 0xa40#64 by rw [hspA]]
  mlkem_chunk_steps (maxChunks := 2) to 0x14
  apply bind_regs; intro rb1 hrb1
  have hpcB_out : plSub.atomAddr segDeser0B.id + 0x14#64 =
      pl.atomAddr kyberEncapsNeonAtom.id + 0x0364#64 := by
    dsimp only [plSub]; rw [shiftAtomPl_atomAddr_self]
    exact AtomSep.atomAddr_add_off_add (pl.atomAddr kyberEncapsNeonAtom.id) 0x0350 0x14
  rw [hpcB_out, hspA, hv2A]
  refine Reaches.mono_pre (AtomSep.sepConj_elim_right _ _) ?_
  refine Reaches.mono_pre
    (P' := RODataAtomLoaded cst16_off2540Atom plSub ∗
      (zeroSlots16 rb.sp 0xa30 32 ∗ (Kyber1024LoadedCtx pl ∗ regsOwn rb1 ∗ R)))
    (by simp only [zeroSlots16, AtomSep.emp_sepConj, sepConj_assoc, Nat.reduceAdd]; sep_perm) ?_
  refine Reaches.mono_pre (AtomSep.sepConj_elim_right _ _) ?_
  refine reaches_zeroSlots32_to_uninit512 (spF := rb.sp) (Kyber1024LoadedCtx pl ∗ regsOwn rb1 ∗ R)
    Entails.rfl ?_
  refine Reaches.mono_pre ?_
    (hcont rb1
      (by subst hrb1 hrbA; rfl) (by subst hrb1 hrbA; rfl) (by subst hrb1 hrbA; rfl)
      (by subst hrb1 hrbA; rfl) (by subst hrb1 hrbA; rfl) (by subst hrb1 hrbA; rfl)
      (by subst hrb1 hrbA; rfl) (by subst hrb1 hrbA; rfl) (by subst hrb1 hrbA; rfl)
      (by subst hrb1 hrbA; rfl) (by subst hrb1 hrbA; rfl)
      (by subst hrb1 hrbA; exact mapSimdLanes_dup_3329)
      (by subst hrb1 hrbA; exact mvni_msl16_3_eq)
      (by subst hrb1; simp [cst16_off2540_word128, tbl2540Val]))
  sep_perm

theorem step_deser0_post {onExit : ProcessOutcome → Prop}
    {pl : LinkPlacement} {R : SepProp}
    {rb : MachineRegs} {spF : BitVec 64} {post : BitVec 64 → SepProp}
    (hsp : rb.sp = spF) (hsp_al : spF.toNat % 16 = 0)
    (hx26 : rb.x26 = spF + 0x3250#64) (hv6 : rb.simd.v6 = tbl2540Val)
    (hcont : ∀ rb1 : MachineRegs,
      rb1.sp = spF → rb1.x0 = spF + 0x5250#64 → rb1.x1 = spF + 0xa30#64 →
      rb1.x2 = 512#64 → rb1.x19 = rb.x19 → rb1.x20 = rb.x20 → rb1.x21 = rb.x21 →
      rb1.x22 = rb.x22 → rb1.x24 = rb.x24 → rb1.x26 = spF + 0xa30#64 → rb1.x29 = rb.x29 →
      Reaches onExit (pl.atomAddr kyberEncapsNeonAtom.id + 0x03d8#64)
        (Kyber1024LoadedCtx pl ∗ regsOwn rb1 ∗
          ptsTo (spF + 0x9a0#64) .full (leBytes128 tbl2540Val) ∗ R) post) :
    Reaches onExit (pl.atomAddr kyberEncapsNeonAtom.id + 0x03c4#64)
      (Kyber1024LoadedCtx pl ∗ regsOwn rb ∗ ptsToUninit (spF + 0x9a0#64) 16 ∗ R) post := by
  subst hsp
  refine with_subAtom (kyberCtx_code pl) (subslice_deser0Post pl) ?_
  refine Reaches.mono_pre
    (P' := CodeAtomLoaded segDeser0Post (shiftPl pl (pl.atomAddr kyberEncapsNeonAtom.id + 0x03c4#64)) ∗
      regsOwn rb ∗ ptsToUninit (rb.sp + 0x9a0#64) 16 ∗ Kyber1024LoadedCtx pl ∗ R) (by sep_perm) ?_
  conv in regsOwn _ => rw [show rb = { rb with x26 := rb.sp + 0x3250#64, simd := { rb.simd with v6 := tbl2540Val } } by
    cases rb with | mk _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ sv =>
    cases sv; dsimp only at hx26 hv6; subst hx26 hv6; rfl]
  sym_kyber_seg segDeser0Post segDeser0Post_len segDeser0Post_norel segDeser0Post_al to 0x0014
  apply bind_regs; intro rb1 hrb1
  have hpc : (shiftPl pl (pl.atomAddr kyberEncapsNeonAtom.id + 0x03c4#64)).atomAddr segDeser0Post.id + 0x0014#64 =
      pl.atomAddr kyberEncapsNeonAtom.id + 0x03d8#64 := by
    dsimp [shiftPl]; rw [BitVec.add_assoc]; rfl
  rw [hpc]
  refine Reaches.mono_pre (AtomSep.sepConj_elim_right _ _) ?_
  refine Reaches.mono_pre ?_
    (hcont rb1
      (by rw [hrb1]) (by rw [hrb1])
      (by rw [hrb1]) (by rw [hrb1]; rfl) (by rw [hrb1]) (by rw [hrb1]) (by rw [hrb1])
      (by rw [hrb1]) (by rw [hrb1]) (by rw [hrb1]) (by rw [hrb1]))
  sep_perm

theorem step_deser1_pre {onExit : ProcessOutcome → Prop}
    {pl : LinkPlacement} {R : SepProp}
    {rb : MachineRegs} {spF pkPtr : BitVec 64} {post : BitVec 64 → SepProp}
    (hsp : rb.sp = spF) (hsp_al : spF.toNat % 16 = 0) (hx19 : rb.x19 = pkPtr + 0x180#64)
    (hcont : ∀ rb1 : MachineRegs,
      rb1.sp = spF → rb1.x8 = 0#64 → rb1.x19 = pkPtr + 0x180#64 →
      rb1.x20 = rb.x20 → rb1.x21 = rb.x21 → rb1.x22 = rb.x22 →
      rb1.x23 = pkPtr + 0x300#64 → rb1.x24 = rb.x24 → rb1.x26 = rb.x26 → rb1.x29 = rb.x29 →
      rb1.simd.v0 = dup4x32 0xfffc0000#32 → rb1.simd.v1 = dup8x16 3329#16 →
      rb1.simd.v6 = tbl2540Val →
      Reaches onExit (pl.atomAddr kyberEncapsNeonAtom.id + 0x0478#64)
        (Kyber1024LoadedCtx pl ∗ regsOwn rb1 ∗
          ptsTo (spF + 0x9a0#64) .full (leBytes128 tbl2540Val) ∗
          ptsToUninit (spF + 0xa30#64) 512 ∗ R) post) :
    Reaches onExit (pl.atomAddr kyberEncapsNeonAtom.id + 0x03dc#64)
      (Kyber1024LoadedCtx pl ∗ regsOwn rb ∗
        ptsTo (spF + 0x9a0#64) .full (leBytes128 tbl2540Val) ∗
        ptsToUninit (spF + 0xa30#64) 512 ∗ R) post := by
  subst hsp
  rw [show (512 : Nat) = 16 * 32 from rfl,
      ptsToUninit_eq_uninitSlots rb.sp 0xa30 16 32 (by decide)]
  refine with_subAtom (kyberCtx_code pl) (subslice_deser1Pre pl) ?_
  dsimp only [uninitSlots]
  sym_kyber_seg segDeser1Pre segDeser1Pre_len segDeser1Pre_norel segDeser1Pre_al to 0x009c
  apply bind_regs; intro rb1 hrb1
  have hpc : (shiftPl pl (pl.atomAddr kyberEncapsNeonAtom.id + 0x03dc#64)).atomAddr segDeser1Pre.id + 0x009c#64 =
      pl.atomAddr kyberEncapsNeonAtom.id + 0x0478#64 := by
    dsimp [shiftPl]; rw [BitVec.add_assoc]; rfl
  rw [hpc]
  refine Reaches.mono_pre (AtomSep.sepConj_elim_right _ _) ?_
  refine reaches_zeroSlots32_to_uninit512 (spF := rb.sp)
    (Kyber1024LoadedCtx pl ∗ regsOwn rb1 ∗ ptsTo (rb.sp + 0x9a0#64) .full (leBytes128 tbl2540Val) ∗ R)
    (by simp only [zeroSlots16, AtomSep.emp_sepConj, sepConj_assoc, Nat.reduceAdd]; sep_perm) ?_
  refine Reaches.mono_pre ?_
    (hcont rb1
      (by rw [hrb1]) (by rw [hrb1]) (by subst hrb1; exact hx19)
      (by subst hrb1; rfl) (by subst hrb1; rfl) (by subst hrb1; rfl)
      (by subst hrb1; dsimp only; rw [hx19, BitVec.add_assoc]; rfl)
      (by subst hrb1; rfl) (by subst hrb1; rfl) (by subst hrb1; rfl)
      (by subst hrb1; exact mvni_msl16_3_eq)
      (by subst hrb1; exact mapSimdLanes_dup_3329)
      (by subst hrb1; rfl))
  sep_perm

set_option maxRecDepth 2000 in
theorem step_deser1_post {onExit : ProcessOutcome → Prop}
    {pl : LinkPlacement} {R : SepProp}
    {rb : MachineRegs} {spF : BitVec 64} {post : BitVec 64 → SepProp} (hsp : rb.sp = spF)
    (hcont : ∀ rb1 : MachineRegs,
      rb1.sp = spF → rb1.x0 = spF + 0x5450#64 → rb1.x1 = spF + 0xa30#64 →
      rb1.x2 = 512#64 → rb1.x19 = rb.x19 → rb1.x20 = rb.x20 →
      rb1.x21 = spF + 0xa30#64 → rb1.x22 = rb.x22 → rb1.x23 = rb.x23 →
      rb1.x24 = rb.x24 → rb1.x29 = rb.x29 →
      Reaches onExit (pl.atomAddr kyberEncapsNeonAtom.id + 0x04f4#64)
        (Kyber1024LoadedCtx pl ∗ regsOwn rb1 ∗ R) post) :
    Reaches onExit (pl.atomAddr kyberEncapsNeonAtom.id + 0x04d8#64)
      (Kyber1024LoadedCtx pl ∗ regsOwn rb ∗ R) post := by
  subst hsp
  refine with_subAtom (kyberCtx_code pl) (subslice_deser1Post pl) ?_
  refine Reaches.mono_pre
    (P' := CodeAtomLoaded segDeser1Post (shiftPl pl (pl.atomAddr kyberEncapsNeonAtom.id + 0x04d8#64)) ∗
      regsOwn rb ∗ Kyber1024LoadedCtx pl ∗ R) (by sep_perm) ?_
  sym_kyber_seg segDeser1Post segDeser1Post_len segDeser1Post_norel segDeser1Post_al to 0x001c
  apply bind_regs; intro rb1 hrb1
  have hpc : (shiftPl pl (pl.atomAddr kyberEncapsNeonAtom.id + 0x04d8#64)).atomAddr segDeser1Post.id + 0x001c#64 =
      pl.atomAddr kyberEncapsNeonAtom.id + 0x04f4#64 := by
    dsimp [shiftPl]; rw [BitVec.add_assoc]; rfl
  rw [hpc]
  refine Reaches.mono_pre (AtomSep.sepConj_elim_right _ _) ?_
  refine Reaches.mono_pre ?_
    (hcont rb1
      (by subst hrb1; rfl)
      (by subst hrb1; dsimp only; bv_omega)
      (by subst hrb1; rfl) (by subst hrb1; rfl) (by subst hrb1; rfl) (by subst hrb1; rfl)
      (by subst hrb1; rfl) (by subst hrb1; rfl) (by subst hrb1; rfl) (by subst hrb1; rfl)
      (by subst hrb1; rfl))
  sep_perm

theorem step_deser2_pre {onExit : ProcessOutcome → Prop}
    {pl : LinkPlacement} {R : SepProp}
    {rb : MachineRegs} {spF pkPtr : BitVec 64} {post : BitVec 64 → SepProp}
    (hsp : rb.sp = spF) (hsp_al : spF.toNat % 16 = 0) (hx19 : rb.x19 = pkPtr + 0x180#64)
    (hcont : ∀ rb1 : MachineRegs,
      rb1.sp = spF → rb1.x8 = 0#64 → rb1.x19 = pkPtr + 0x480#64 →
      rb1.x20 = rb.x20 → rb1.x21 = rb.x21 → rb1.x22 = rb.x22 →
      rb1.x23 = rb.x23 → rb1.x24 = rb.x24 → rb1.x29 = rb.x29 →
      rb1.simd.v0 = dup8x16 3329#16 → rb1.simd.v1 = dup4x32 0xfffc0000#32 →
      rb1.simd.v6 = tbl2540Val →
      Reaches onExit (pl.atomAddr kyberEncapsNeonAtom.id + 0x0594#64)
        (Kyber1024LoadedCtx pl ∗ regsOwn rb1 ∗
          ptsTo (spF + 0x9a0#64) .full (leBytes128 tbl2540Val) ∗
          ptsToUninit (spF + 0xa30#64) 512 ∗ R) post) :
    Reaches onExit (pl.atomAddr kyberEncapsNeonAtom.id + 0x04f8#64)
      (Kyber1024LoadedCtx pl ∗ regsOwn rb ∗
        ptsTo (spF + 0x9a0#64) .full (leBytes128 tbl2540Val) ∗
        ptsToUninit (spF + 0xa30#64) 512 ∗ R) post := by
  subst hsp
  rw [show (512 : Nat) = 16 * 32 from rfl,
      ptsToUninit_eq_uninitSlots rb.sp 0xa30 16 32 (by decide)]
  refine with_subAtom (kyberCtx_code pl) (subslice_deser2Pre pl) ?_
  dsimp only [uninitSlots]
  sym_kyber_seg segDeser2Pre segDeser2Pre_len segDeser2Pre_norel segDeser2Pre_al to 0x009c
  apply bind_regs; intro rb1 hrb1
  have hpc : (shiftPl pl (pl.atomAddr kyberEncapsNeonAtom.id + 0x04f8#64)).atomAddr segDeser2Pre.id + 0x009c#64 =
      pl.atomAddr kyberEncapsNeonAtom.id + 0x0594#64 := by
    dsimp [shiftPl]; rw [BitVec.add_assoc]; rfl
  rw [hpc]
  refine Reaches.mono_pre (AtomSep.sepConj_elim_right _ _) ?_
  refine reaches_zeroSlots32_to_uninit512 (spF := rb.sp)
    (Kyber1024LoadedCtx pl ∗ regsOwn rb1 ∗ ptsTo (rb.sp + 0x9a0#64) .full (leBytes128 tbl2540Val) ∗ R)
    (by simp only [zeroSlots16, AtomSep.emp_sepConj, sepConj_assoc, Nat.reduceAdd]; sep_perm) ?_
  refine Reaches.mono_pre ?_
    (hcont rb1
      (by rw [hrb1]) (by rw [hrb1])
      (by subst hrb1; dsimp only; rw [hx19, BitVec.add_assoc]; rfl)
      (by subst hrb1; rfl) (by subst hrb1; rfl) (by subst hrb1; rfl)
      (by subst hrb1; rfl) (by subst hrb1; rfl) (by subst hrb1; rfl)
      (by subst hrb1; exact mapSimdLanes_dup_3329)
      (by subst hrb1; exact mvni_msl16_3_eq)
      (by subst hrb1; rfl))
  sep_perm

set_option maxRecDepth 2000 in
theorem step_deser2_post {onExit : ProcessOutcome → Prop}
    {pl : LinkPlacement} {R : SepProp}
    {rb : MachineRegs} {spF : BitVec 64} {post : BitVec 64 → SepProp} (hsp : rb.sp = spF)
    (hcont : ∀ rb1 : MachineRegs,
      rb1.sp = spF → rb1.x0 = spF + 0x5650#64 → rb1.x1 = spF + 0xa30#64 →
      rb1.x2 = 512#64 → rb1.x19 = rb.x19 → rb1.x20 = rb.x20 →
      rb1.x21 = spF + 0xa30#64 → rb1.x22 = rb.x22 → rb1.x24 = rb.x24 → rb1.x29 = rb.x29 →
      Reaches onExit (pl.atomAddr kyberEncapsNeonAtom.id + 0x0610#64)
        (Kyber1024LoadedCtx pl ∗ regsOwn rb1 ∗ R) post) :
    Reaches onExit (pl.atomAddr kyberEncapsNeonAtom.id + 0x05f4#64)
      (Kyber1024LoadedCtx pl ∗ regsOwn rb ∗ R) post := by
  subst hsp
  refine with_subAtom (kyberCtx_code pl) (subslice_deser2Post pl) ?_
  refine Reaches.mono_pre
    (P' := CodeAtomLoaded segDeser2Post (shiftPl pl (pl.atomAddr kyberEncapsNeonAtom.id + 0x05f4#64)) ∗
      regsOwn rb ∗ Kyber1024LoadedCtx pl ∗ R) (by sep_perm) ?_
  sym_kyber_seg segDeser2Post segDeser2Post_len segDeser2Post_norel segDeser2Post_al to 0x001c
  apply bind_regs; intro rb1 hrb1
  have hpc : (shiftPl pl (pl.atomAddr kyberEncapsNeonAtom.id + 0x05f4#64)).atomAddr segDeser2Post.id + 0x001c#64 =
      pl.atomAddr kyberEncapsNeonAtom.id + 0x0610#64 := by
    dsimp [shiftPl]; rw [BitVec.add_assoc]; rfl
  rw [hpc]
  refine Reaches.mono_pre (AtomSep.sepConj_elim_right _ _) ?_
  refine Reaches.mono_pre ?_
    (hcont rb1
      (by subst hrb1; rfl)
      (by subst hrb1; dsimp only; bv_omega)
      (by subst hrb1; rfl) (by subst hrb1; rfl) (by subst hrb1; rfl) (by subst hrb1; rfl)
      (by subst hrb1; rfl) (by subst hrb1; rfl) (by subst hrb1; rfl) (by subst hrb1; rfl))
  sep_perm

theorem step_deser3_pre {onExit : ProcessOutcome → Prop}
    {pl : LinkPlacement} {R : SepProp}
    {rb : MachineRegs} {spF : BitVec 64} {post : BitVec 64 → SepProp}
    (hsp : rb.sp = spF) (hsp_al : spF.toNat % 16 = 0)
    (hcont : ∀ rb1 : MachineRegs,
      rb1.sp = spF → rb1.x8 = 0#64 → rb1.x19 = rb.x19 →
      rb1.x20 = rb.x20 → rb1.x21 = rb.x21 → rb1.x22 = rb.x22 →
      rb1.x24 = rb.x24 → rb1.x29 = rb.x29 →
      rb1.simd.v0 = dup8x16 3329#16 → rb1.simd.v1 = dup4x32 0xfffc0000#32 →
      rb1.simd.v6 = tbl2540Val →
      Reaches onExit (pl.atomAddr kyberEncapsNeonAtom.id + 0x06ac#64)
        (Kyber1024LoadedCtx pl ∗ regsOwn rb1 ∗
          ptsTo (spF + 0x9a0#64) .full (leBytes128 tbl2540Val) ∗
          ptsToUninit (spF + 0xa30#64) 512 ∗ R) post) :
    Reaches onExit (pl.atomAddr kyberEncapsNeonAtom.id + 0x0614#64)
      (Kyber1024LoadedCtx pl ∗ regsOwn rb ∗
        ptsTo (spF + 0x9a0#64) .full (leBytes128 tbl2540Val) ∗
        ptsToUninit (spF + 0xa30#64) 512 ∗ R) post := by
  subst hsp
  rw [show (512 : Nat) = 16 * 32 from rfl,
      ptsToUninit_eq_uninitSlots rb.sp 0xa30 16 32 (by decide)]
  refine with_subAtom (kyberCtx_code pl) (subslice_deser3Pre pl) ?_
  dsimp only [uninitSlots]
  sym_kyber_seg segDeser3Pre segDeser3Pre_len segDeser3Pre_norel segDeser3Pre_al to 0x0098
  apply bind_regs; intro rb1 hrb1
  have hpc : (shiftPl pl (pl.atomAddr kyberEncapsNeonAtom.id + 0x0614#64)).atomAddr segDeser3Pre.id + 0x0098#64 =
      pl.atomAddr kyberEncapsNeonAtom.id + 0x06ac#64 := by
    dsimp [shiftPl]; rw [BitVec.add_assoc]; rfl
  rw [hpc]
  refine Reaches.mono_pre (AtomSep.sepConj_elim_right _ _) ?_
  refine reaches_zeroSlots32_to_uninit512 (spF := rb.sp)
    (Kyber1024LoadedCtx pl ∗ regsOwn rb1 ∗ ptsTo (rb.sp + 0x9a0#64) .full (leBytes128 tbl2540Val) ∗ R)
    (by simp only [zeroSlots16, AtomSep.emp_sepConj, sepConj_assoc, Nat.reduceAdd]; sep_perm) ?_
  refine Reaches.mono_pre ?_
    (hcont rb1
      (by rw [hrb1]) (by rw [hrb1]) (by subst hrb1; rfl)
      (by subst hrb1; rfl) (by subst hrb1; rfl) (by subst hrb1; rfl)
      (by subst hrb1; rfl) (by subst hrb1; rfl)
      (by subst hrb1; exact mapSimdLanes_dup_3329)
      (by subst hrb1; exact mvni_msl16_3_eq)
      (by subst hrb1; rfl))
  sep_perm

set_option maxRecDepth 2000 in
theorem step_deser3_post {onExit : ProcessOutcome → Prop}
    {pl : LinkPlacement} {R : SepProp}
    {rb : MachineRegs} {spF : BitVec 64} {post : BitVec 64 → SepProp} (hsp : rb.sp = spF)
    (hcont : ∀ rb1 : MachineRegs,
      rb1.sp = spF → rb1.x0 = spF + 0x5850#64 → rb1.x1 = spF + 0xa30#64 →
      rb1.x2 = 512#64 → rb1.x19 = spF + 0xa30#64 → rb1.x20 = rb.x20 →
      rb1.x22 = rb.x22 → rb1.x24 = rb.x24 → rb1.x29 = rb.x29 →
      Reaches onExit (pl.atomAddr kyberEncapsNeonAtom.id + 0x0728#64)
        (Kyber1024LoadedCtx pl ∗ regsOwn rb1 ∗ R) post) :
    Reaches onExit (pl.atomAddr kyberEncapsNeonAtom.id + 0x070c#64)
      (Kyber1024LoadedCtx pl ∗ regsOwn rb ∗ R) post := by
  subst hsp
  refine with_subAtom (kyberCtx_code pl) (subslice_deser3Post pl) ?_
  refine Reaches.mono_pre
    (P' := CodeAtomLoaded segDeser3Post (shiftPl pl (pl.atomAddr kyberEncapsNeonAtom.id + 0x070c#64)) ∗
      regsOwn rb ∗ Kyber1024LoadedCtx pl ∗ R) (by sep_perm) ?_
  sym_kyber_seg segDeser3Post segDeser3Post_len segDeser3Post_norel segDeser3Post_al to 0x001c
  apply bind_regs; intro rb1 hrb1
  have hpc : (shiftPl pl (pl.atomAddr kyberEncapsNeonAtom.id + 0x070c#64)).atomAddr segDeser3Post.id + 0x001c#64 =
      pl.atomAddr kyberEncapsNeonAtom.id + 0x0728#64 := by
    dsimp [shiftPl]; rw [BitVec.add_assoc]; rfl
  rw [hpc]
  refine Reaches.mono_pre (AtomSep.sepConj_elim_right _ _) ?_
  refine Reaches.mono_pre ?_
    (hcont rb1
      (by subst hrb1; rfl)
      (by subst hrb1; dsimp only; bv_omega)
      (by subst hrb1; rfl) (by subst hrb1; rfl) (by subst hrb1; rfl) (by subst hrb1; rfl)
      (by subst hrb1; rfl) (by subst hrb1; rfl) (by subst hrb1; rfl))
  sep_perm

end LibsignalBinary.Proofs.Crypto.MlKem.KyberEncapsDeser0
