/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/


module

public import ProofLib
public import GeneratedLean.CryptoAtoms -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Crypto.MlKem.Ntt768SimdBase -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Crypto.MlKem.Decaps768SubReloc -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Crypto.MlKem.Decaps768Defs -- proof-setup: allow-public-import
import VerifiedLibraries.MuslRust
import LibsignalBinary.Proofs.Crypto.MlKem.StackProbe
import LibsignalBinary.Proofs.Crypto.MlKem.Decaps768DecodePure
meta import Lean
meta import ProofLib
meta import LibsignalBinary.Proofs.Crypto.MlKem.Decaps768SubReloc

/-!
# Prologue & Initial `ct1 || ct2` Staging (`+0x0000 .. +0x00e8`) (`Decaps768DecodeInit`)

Verifies `[0x0000 .. 0x00e8]` on `decapsulateNeonAtom` (`LibsignalBinary`).
-/

set_option autoImplicit false
set_option maxHeartbeats 400000
set_option maxRecDepth 262144

public section

namespace LibsignalBinary.Proofs.Crypto.MlKem.Decaps768DecodeInit

open Arm64 (leBytes64 leBytes128 word128OfBytesLE)
open Arm64.Process (ProcessOutcome)
open AtomSep (AbiCallOk CalleeSavedAt CalleeSavedBytes Dfrac Entails MachineRegs Reaches
  SepProp StackBelow mod16_sub_aligned ptsTo ptsToU128 ptsToUninit ptsToUninit_add ptsTo_append regsOwn)
open AtomSep.ObjLink (CodeAtom CodeAtomLoaded LinkPlacement RelocSite step_atom_call26_frameX30)
open VerifiedLibraries.MuslRust (memcpyUninitSpec memcpyUninitSpec_frameX30
  memsetUninitSpec memsetUninitSpec_frameX30)
open LibsignalBinary.Generated.Crypto
  (rINvNtNtNtCsfhQiQHXAZCx_14libcrux_ml_kem7ind_cca11incremental4neon26decapsulate_compressed_keyKj3_Kj480_Kj960_KB1z_Kj4a0_Kj440_KB1z_Kj3c0_Kj80_Kja_Kj4_Kj140_Kj2_KB2d_KB2w_KB2d_Kj460_EB8Atom)
open LibsignalBinary.Proofs.Crypto.MlKem.StackProbe (probe_decapsulate_compressed_key)
open LibsignalBinary.Proofs.Crypto.MlKem.Ntt768SimdBase
  (subAtom shiftPl codeAtomLoaded_subslice_noRelocs)
open LibsignalBinary.Proofs.Crypto.MlKem.Decaps768SubReloc
  (subRelId subAtomRel shiftPlSub codeAtomLoaded_subslice)
open LibsignalBinary.Proofs.Crypto.MlKem.Decaps768Defs
  (decapsulateNeonAtom decapsulateNeonAtom_len Decaps768Placement Decaps768LoadedCtx
   decapsCtx_memset_uninit_ok decapsCtx_memcpy_uninit_ok reaches_with_subCtx reaches_forget_ptsTo
   uninitSlots ptsToUninit_eq_uninitSlots)
open LibsignalBinary.Proofs.Crypto.MlKem.Decaps768DecodePure (decapsCtx_neonCode)

/-! ## 0. Shared Stack-Slice, Sub-Atom, & `call26` Helpers -/

theorem reaches_of_cur_regs {onExit : ProcessOutcome → Prop} {pc : BitVec 64}
    {ctx rest : SepProp} {rb : MachineRegs} {post : BitVec 64 → SepProp}
    (k : let rbCur := rb; Reaches onExit pc (ctx ∗ regsOwn rbCur ∗ rest) post) :
    Reaches onExit pc (ctx ∗ regsOwn rb ∗ rest) post := k

theorem reaches_frame {onExit : ProcessOutcome → Prop} {pc : BitVec 64} {P P' : SepProp}
    {post : BitVec 64 → SepProp} (hr : Reaches onExit pc P' post) (h : P ⊢ P') :
    Reaches onExit pc P post := Reaches.mono_pre h hr

theorem sp_off_bnd {sp : BitVec 64} (hsp_bnd : sp.toNat + 0x6560 ≤ 2 ^ 64)
    (off len : Nat) (hle : off + len ≤ 0x6560 := by decide) :
    (sp + BitVec.ofNat 64 off).toNat + len ≤ 2 ^ 64 := by
  have h264 : (2 : Nat) ^ 64 = 18446744073709551616 := rfl
  rw [BitVec.toNat_add, BitVec.toNat_ofNat]
  rw [h264] at hsp_bnd ⊢
  omega

theorem uninit_split_at (sp : BitVec 64) (off len1 len2 : Nat)
    (hbnd : len1 + len2 ≤ 2 ^ 64 := by decide) :
    ptsToUninit (sp + BitVec.ofNat 64 off) (len1 + len2) =
      (ptsToUninit (sp + BitVec.ofNat 64 off) len1 ∗
       ptsToUninit (sp + BitVec.ofNat 64 (off + len1)) len2) := by
  rw [ptsToUninit_add hbnd, BitVec.add_assoc, ← BitVec.ofNat_add]

theorem subslice_rel_ok (idx start len : Nat)
    {pl : LinkPlacement} {bs : List (BitVec 8)} {rels : List RelocSite}
    (hbs : ((decapsulateNeonAtom.bytes.drop start).take len) = bs)
    (hrels : Decaps768SubReloc.shiftRelocs decapsulateNeonAtom.relocs start len = rels)
    (hlen4 : len % 4 = 0 := by decide) (hstart4 : start % 4 = 0 := by decide)
    (hbnd : start + len ≤ 56724 := by decide)
    (hrel_ok : rels.all (fun r => r.offset % 4 == 0 && decide (r.offset + 4 ≤ len)) = true := by decide)
    (htgt : decapsulateNeonAtom.relocs.all (fun r => Decaps768SubReloc.targetNotId (subRelId idx) r.target) = true := by decide)
    (hpre : (!decide (4 ≤ start) ||
      ((AtomSep.ObjLink.relaxableAdrpAddAt decapsulateNeonAtom (start - 4)).isNone &&
       (AtomSep.ObjLink.relaxableGotPairAt decapsulateNeonAtom (start - 4)).isNone)) = true := by decide)
    (hpost : (!decide (4 ≤ len) ||
      ((AtomSep.ObjLink.relaxableAdrpAddAt decapsulateNeonAtom (start + len - 4)).isNone &&
       (AtomSep.ObjLink.relaxableGotPairAt decapsulateNeonAtom (start + len - 4)).isNone)) = true := by decide) :
    Decaps768LoadedCtx pl ⊢
      CodeAtomLoaded (subAtomRel idx bs rels) (shiftPlSub pl (subRelId idx) decapsulateNeonAtom.id start) :=
  Entails.trans (decapsCtx_neonCode pl)
    (codeAtomLoaded_subslice hbs.symm hrels.symm hlen4 hstart4 (by decide)
      (by rw [decapsulateNeonAtom_len]; exact hbnd) hrel_ok htgt hpre hpost)

attribute [local irreducible] Decaps768LoadedCtx List.replicate


/-! ## 1. Prologue (`+0x0000 .. +0x0044`): Callee-Saved Spill & 6-Page Stack Probe -/

/-- Callee-saved register spill block at `[sp + 0x64c0 .. sp + 0x6560)` (`160` B). -/
@[expose] def DecapsSaveArea (sp : BitVec 64) (rb0 : MachineRegs) : SepProp :=
  CalleeSavedAt (sp + 0x64c0#64) [rb0.simd.v15.truncate 64, rb0.simd.v14.truncate 64] ∗
  CalleeSavedAt (sp + 0x64d0#64) [rb0.simd.v13.truncate 64, rb0.simd.v12.truncate 64] ∗
  CalleeSavedAt (sp + 0x64e0#64) [rb0.simd.v11.truncate 64, rb0.simd.v10.truncate 64] ∗
  CalleeSavedAt (sp + 0x64f0#64) [rb0.simd.v9.truncate 64, rb0.simd.v8.truncate 64] ∗
  CalleeSavedAt (sp + 0x6500#64) [rb0.x29, rb0.x30] ∗
  CalleeSavedAt (sp + 0x6510#64) [rb0.x28, rb0.x27] ∗
  CalleeSavedAt (sp + 0x6520#64) [rb0.x26, rb0.x25] ∗
  CalleeSavedAt (sp + 0x6530#64) [rb0.x24, rb0.x23] ∗
  CalleeSavedAt (sp + 0x6540#64) [rb0.x22, rb0.x21] ∗
  CalleeSavedAt (sp + 0x6550#64) [rb0.x20, rb0.x19]

private def segPrologueSave : CodeAtom :=
  subAtom 530 (slice_atom_bytes% rINvNtNtNtCsfhQiQHXAZCx_14libcrux_ml_kem7ind_cca11incremental4neon26decapsulate_compressed_keyKj3_Kj480_Kj960_KB1z_Kj4a0_Kj440_KB1z_Kj3c0_Kj80_Kja_Kj4_Kj140_Kj2_KB2d_KB2w_KB2d_Kj460_EB8Atom 0x0000 0x002c)

private def segPrologueSub : CodeAtom :=
  subAtom 531 (slice_atom_bytes% rINvNtNtNtCsfhQiQHXAZCx_14libcrux_ml_kem7ind_cca11incremental4neon26decapsulate_compressed_keyKj3_Kj480_Kj960_KB1z_Kj4a0_Kj440_KB1z_Kj3c0_Kj80_Kja_Kj4_Kj140_Kj2_KB2d_KB2w_KB2d_Kj460_EB8Atom 0x0040 0x0004)

private theorem split_uninit_160 (base : BitVec 64) :
    ptsToUninit base 160 =
      (ptsToUninit base 16 ∗ ptsToUninit (base + 0x10#64) 16 ∗
       ptsToUninit (base + 0x20#64) 16 ∗ ptsToUninit (base + 0x30#64) 16 ∗
       ptsToUninit (base + 0x40#64) 16 ∗ ptsToUninit (base + 0x50#64) 16 ∗
       ptsToUninit (base + 0x60#64) 16 ∗ ptsToUninit (base + 0x70#64) 16 ∗
       ptsToUninit (base + 0x80#64) 16 ∗ ptsToUninit (base + 0x90#64) 16) := by
  have heq := ptsToUninit_eq_uninitSlots base 0 16 10 (by decide)
  rw [BitVec.add_zero] at heq
  rw [heq]; dsimp only [uninitSlots]
  simp only [AtomSep.sepConj_emp, BitVec.add_zero]

private theorem saveArea_shift (sp0 : BitVec 64) (rb0 : MachineRegs) :
    let spSave := sp0 - 160#64; let sp := sp0 - 25952#64
    (CalleeSavedAt spSave [rb0.simd.v15.truncate 64, rb0.simd.v14.truncate 64] ∗
     CalleeSavedAt (spSave + 0x10#64) [rb0.simd.v13.truncate 64, rb0.simd.v12.truncate 64] ∗
     CalleeSavedAt (spSave + 0x20#64) [rb0.simd.v11.truncate 64, rb0.simd.v10.truncate 64] ∗
     CalleeSavedAt (spSave + 0x30#64) [rb0.simd.v9.truncate 64, rb0.simd.v8.truncate 64] ∗
     CalleeSavedAt (spSave + 0x40#64) [rb0.x29, rb0.x30] ∗
     CalleeSavedAt (spSave + 0x50#64) [rb0.x28, rb0.x27] ∗
     CalleeSavedAt (spSave + 0x60#64) [rb0.x26, rb0.x25] ∗
     CalleeSavedAt (spSave + 0x70#64) [rb0.x24, rb0.x23] ∗
     CalleeSavedAt (spSave + 0x80#64) [rb0.x22, rb0.x21] ∗
     CalleeSavedAt (spSave + 0x90#64) [rb0.x20, rb0.x19]) =
    DecapsSaveArea sp rb0 := by
  intro spSave sp
  have s0 : spSave = sp + 0x64c0#64 := by
    dsimp [spSave, sp]; rw [BitVec.sub_eq_add_neg, BitVec.sub_eq_add_neg, BitVec.add_assoc]; rfl
  have add_s : ∀ k : Nat, spSave + BitVec.ofNat 64 k = sp + BitVec.ofNat 64 (0x64c0 + k) := by
    intro k; rw [s0, BitVec.add_assoc, ← BitVec.ofNat_add]
  unfold DecapsSaveArea
  rw [add_s 0x10, add_s 0x20, add_s 0x30, add_s 0x40, add_s 0x50,
      add_s 0x60, add_s 0x70, add_s 0x80, add_s 0x90, s0]

/-- Prologue contract (`+0x0000 .. +0x0044`): allocates `25,952` B (`0x6560`), saves callee-saved
    registers in `DecapsSaveArea sp rb0`, and exposes `ptsToUninit sp 0x64c0`. -/
theorem step_decode_prologue {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    (rb0 : MachineRegs) {cap : Nat} {R : SepProp} {post : BitVec 64 → SepProp}
    (hsp0 : rb0.sp.toNat % 16 = 0) (hcap : 25952 ≤ cap)
    (hcont : ∀ (sp : BitVec 64) (rbP : MachineRegs),
      rb0.sp - 25952#64 = sp → 25952 ≤ rb0.sp.toNat →
      sp.toNat % 16 = 0 → sp.toNat + 25952 ≤ 2 ^ 64 →
      rbP.sp = sp → rbP.x0 = rb0.x0 → rbP.x1 = rb0.x1 →
      rbP.x2 = rb0.x2 → rbP.x3 = rb0.x3 → rbP.x29 = sp + 0x6500#64 →
      Reaches onExit (pl.atomAddr decapsulateNeonAtom.id + 0x0044#64)
        (Decaps768LoadedCtx pl ∗ regsOwn rbP ∗ StackBelow sp (cap - 25952) ∗
          ptsToUninit sp 0x64c0 ∗ DecapsSaveArea sp rb0 ∗ R) post) :
    Reaches onExit (pl.atomAddr decapsulateNeonAtom.id)
      (Decaps768LoadedCtx pl ∗ regsOwn rb0 ∗ StackBelow rb0.sp cap ∗ R) post := by
  have hperm_sb :
      (Decaps768LoadedCtx pl ∗ regsOwn rb0 ∗ StackBelow rb0.sp cap ∗ R) =
      (StackBelow rb0.sp cap ∗ (Decaps768LoadedCtx pl ∗ regsOwn rb0 ∗ R)) := by sep_perm
  rw [hperm_sb]
  refine Reaches.alloc_stack_frame (frame := 25952) hcap fun hsp_ge =>
    Reaches.free_stack_frame_uninit_eq hsp_ge (Nat.sub_add_cancel hcap) ?_
  rw [← hperm_sb]; sym_stack_alloc 160
  rw [show BitVec.ofNat 64 160 = 160#64 from rfl, split_uninit_160 (rb0.sp - 160#64)]
  have hSub0 : Decaps768LoadedCtx pl ⊢
      CodeAtomLoaded segPrologueSave (shiftPl pl (pl.atomAddr decapsulateNeonAtom.id + 0#64)) :=
    Entails.trans (decapsCtx_neonCode pl)
      (codeAtomLoaded_subslice_noRelocs (start := 0x0000) (len := 0x002c)
        rfl (by decide) (by decide) (by decide) (by rw [decapsulateNeonAtom_len]; omega) (by decide))
  refine reaches_frame (reaches_with_subCtx hSub0 ?_) (by sep_frame; exact Entails.rfl)
  rw [show pl.atomAddr decapsulateNeonAtom.id =
      (shiftPl pl (pl.atomAddr decapsulateNeonAtom.id + 0#64)).atomAddr segPrologueSave.id by
        dsimp [shiftPl]; rw [BitVec.add_zero]]
  sym_block to 0x002c
  dsimp only [shiftPl]
  rw [BitVec.add_zero]
  have hspSave_al : (rb0.sp - 160#64).toNat % 16 = 0 := mod16_sub_aligned hsp0 rfl
  refine reaches_frame
    (probe_decapsulate_compressed_key (ctx := Decaps768LoadedCtx pl) (pl := pl)
      (cap := cap - 160) (decapsCtx_neonCode pl) hspSave_al (by omega) ?_)
    (by sep_frame; exact Entails.rfl)
  dsimp only
  sym_stack_alloc 1216
  have hSub1 : Decaps768LoadedCtx pl ⊢
      CodeAtomLoaded segPrologueSub (shiftPl pl (pl.atomAddr decapsulateNeonAtom.id + 0x0040#64)) :=
    Entails.trans (decapsCtx_neonCode pl)
      (codeAtomLoaded_subslice_noRelocs (start := 0x0040) (len := 0x0004)
        rfl (by decide) (by decide) (by decide) (by rw [decapsulateNeonAtom_len]; omega) (by decide))
  refine reaches_frame (reaches_with_subCtx hSub1 ?_) (by sep_frame; exact Entails.rfl)
  rw [show pl.atomAddr decapsulateNeonAtom.id + 0x0040#64 =
      (shiftPl pl (pl.atomAddr decapsulateNeonAtom.id + 0x0040#64)).atomAddr segPrologueSub.id from rfl]
  sym_steps
  dsimp only [shiftPl]
  rw [show (pl.atomAddr decapsulateNeonAtom.id + 0x0040#64) + 4#64 =
      pl.atomAddr decapsulateNeonAtom.id + 0x0044#64 by rw [BitVec.add_assoc]; rfl]
  set sp := rb0.sp - 25952#64
  have hsp_eq : ((rb0.sp - 160#64) - 24576#64) - 1216#64 = sp := by
    dsimp [sp]; rw [BitVec.sub_sub, BitVec.sub_sub]; rfl
  have hx29_eq : (rb0.sp - 160#64) + 64#64 = sp + 0x6500#64 := by
    have hs : rb0.sp - 160#64 = sp + 25792#64 := by
      dsimp [sp]; rw [BitVec.sub_eq_add_neg, BitVec.sub_eq_add_neg, BitVec.add_assoc]; rfl
    rw [hs, BitVec.add_assoc]; rfl
  have hcap_eq : cap - 160 - 24576 - 1216 = cap - 25952 := by omega
  have hsp_al : sp.toNat % 16 = 0 := mod16_sub_aligned hsp0 rfl
  have hsp_bnd : sp.toNat + 25952 ≤ 2 ^ 64 := by
    have hlt := rb0.sp.isLt
    have hle : 25952#64 ≤ rb0.sp := BitVec.le_def.mpr (by change 25952 ≤ rb0.sp.toNat; exact hsp_ge)
    rw [show sp = rb0.sp - 25952#64 from rfl, BitVec.toNat_sub_of_le hle]
    change rb0.sp.toNat - 25952 + 25952 ≤ 2 ^ 64; omega
  have hm_frame : (ptsToUninit sp 1216 ∗ ptsToUninit ((rb0.sp - 160#64) - 24576#64) 24576) =
      ptsToUninit sp 0x64c0 := by
    have hs1 : (rb0.sp - 160#64) - 24576#64 = sp + 1216#64 := by
      rw [← hsp_eq, BitVec.sub_add_cancel]
    rw [hs1]; exact (ptsToUninit_add (by decide)).symm
  have hsa := saveArea_shift rb0.sp rb0; dsimp only at hsa
  refine reaches_of_cur_regs ?_; intro rbCur
  refine Reaches.mono_pre ?_
    (hcont sp rbCur rfl hsp_ge hsp_al hsp_bnd hsp_eq rfl rfl rfl rfl hx29_eq)
  rw [show BitVec.ofNat 64 1216 = 1216#64 from rfl, hsp_eq, hcap_eq, ← hm_frame, ← hsa]
  dsimp only [CalleeSavedAt, CalleeSavedBytes]
  sep_cancel

/-! ## 2. Initial Spills & `ct1 || ct2` Copy (`+0x0044 .. +0x00e8`) -/

private def segInit0Bytes : List (BitVec 8) :=
  slice_atom_bytes% rINvNtNtNtCsfhQiQHXAZCx_14libcrux_ml_kem7ind_cca11incremental4neon26decapsulate_compressed_keyKj3_Kj480_Kj960_KB1z_Kj4a0_Kj440_KB1z_Kj3c0_Kj80_Kja_Kj4_Kj140_Kj2_KB2d_KB2w_KB2d_Kj460_EB8Atom 0x0044 0x0044
private def segInit0Relocs : List RelocSite :=
  slice_atom_relocs% rINvNtNtNtCsfhQiQHXAZCx_14libcrux_ml_kem7ind_cca11incremental4neon26decapsulate_compressed_keyKj3_Kj480_Kj960_KB1z_Kj4a0_Kj440_KB1z_Kj3c0_Kj80_Kja_Kj4_Kj140_Kj2_KB2d_KB2w_KB2d_Kj460_EB8Atom 0x0044 0x0044
private def segInit0 : CodeAtom := subAtomRel 532 segInit0Bytes segInit0Relocs

private def segInit1Bytes : List (BitVec 8) :=
  slice_atom_bytes% rINvNtNtNtCsfhQiQHXAZCx_14libcrux_ml_kem7ind_cca11incremental4neon26decapsulate_compressed_keyKj3_Kj480_Kj960_KB1z_Kj4a0_Kj440_KB1z_Kj3c0_Kj80_Kja_Kj4_Kj140_Kj2_KB2d_KB2w_KB2d_Kj460_EB8Atom 0x0088 0x0040
private def segInit1Relocs : List RelocSite :=
  slice_atom_relocs% rINvNtNtNtCsfhQiQHXAZCx_14libcrux_ml_kem7ind_cca11incremental4neon26decapsulate_compressed_keyKj3_Kj480_Kj960_KB1z_Kj4a0_Kj440_KB1z_Kj3c0_Kj80_Kja_Kj4_Kj140_Kj2_KB2d_KB2w_KB2d_Kj460_EB8Atom 0x0088 0x0040
private def segInit1 : CodeAtom := subAtomRel 533 segInit1Bytes segInit1Relocs

private def segInit2Bytes : List (BitVec 8) :=
  slice_atom_bytes% rINvNtNtNtCsfhQiQHXAZCx_14libcrux_ml_kem7ind_cca11incremental4neon26decapsulate_compressed_keyKj3_Kj480_Kj960_KB1z_Kj4a0_Kj440_KB1z_Kj3c0_Kj80_Kja_Kj4_Kj140_Kj2_KB2d_KB2w_KB2d_Kj460_EB8Atom 0x00c8 0x0020
private def segInit2Relocs : List RelocSite :=
  slice_atom_relocs% rINvNtNtNtCsfhQiQHXAZCx_14libcrux_ml_kem7ind_cca11incremental4neon26decapsulate_compressed_keyKj3_Kj480_Kj960_KB1z_Kj4a0_Kj440_KB1z_Kj3c0_Kj80_Kja_Kj4_Kj140_Kj2_KB2d_KB2w_KB2d_Kj460_EB8Atom 0x00c8 0x0020
private def segInit2 : CodeAtom := subAtomRel 534 segInit2Bytes segInit2Relocs

private theorem ptsTo128_split4Pairs {p : BitVec 64} {dq : Dfrac} {bs : List (BitVec 8)}
    (hbs : bs.length = 128) :
    ptsTo p dq bs =
      (ptsTo p dq (leBytes128 (word128OfBytesLE bs 0) ++ leBytes128 (word128OfBytesLE bs 16)) ∗
       ptsTo (p + 0x20#64) dq (leBytes128 (word128OfBytesLE bs 32) ++ leBytes128 (word128OfBytesLE bs 48)) ∗
       ptsTo (p + 0x40#64) dq (leBytes128 (word128OfBytesLE bs 64) ++ leBytes128 (word128OfBytesLE bs 80)) ∗
       ptsTo (p + 0x60#64) dq (leBytes128 (word128OfBytesLE bs 96) ++ leBytes128 (word128OfBytesLE bs 112))) := by
  have hs (off : Nat) (h : off + 16 ≤ 128) :
      (bs.drop off).take 16 = leBytes128 (word128OfBytesLE bs off) :=
    (AtomSep.Pure.leBytes128_word128OfBytesLE (xs := bs) (off := off) (by omega)).symm
  have hp (off : Nat) (h : off + 32 ≤ 128) :
      (bs.drop off).take 32 = leBytes128 (word128OfBytesLE bs off) ++ leBytes128 (word128OfBytesLE bs (off + 16)) := by
    rw [show (32 : Nat) = 16 + 16 from rfl, List.take_add, List.drop_drop, hs off (by omega), hs (off + 16) h]
  have hbs_eq : bs = (bs.drop 0).take 32 ++ ((bs.drop 32).take 32 ++ ((bs.drop 64).take 32 ++ (bs.drop 96).take 32)) := by
    have h1 := (List.take_append_drop 32 bs).symm
    have h2 := (List.take_append_drop 32 (bs.drop 32)).symm
    have h3 := (List.take_append_drop 32 (bs.drop 64)).symm
    rw [List.drop_drop] at h2 h3
    have h4 : bs.drop 96 = (bs.drop 96).take 32 := (List.take_of_length_le (by simp [List.length_drop, hbs])).symm
    simp only [List.drop_zero]; rw [← h4, ← h3, ← h2, ← h1]
  conv_lhs => rw [hbs_eq]
  rw [hp 0 (by decide), hp 32 (by decide), hp 64 (by decide), hp 96 (by decide)]
  have hl32 (a b : BitVec 128) : (leBytes128 a ++ leBytes128 b).length = 32 := by
    rw [List.length_append, AtomSep.length_leBytes128, AtomSep.length_leBytes128]
  have hsp32 (q : BitVec 64) (x y : List (BitVec 8)) (hx : x.length = 32) (hy : y.length ≤ 96) :
      ptsTo q dq (x ++ y) = (ptsTo q dq x ∗ ptsTo (q + 0x20#64) dq y) := by
    rw [ptsTo_append (by omega), hx]
  rw [hsp32 p _ _ (hl32 _ _) (by simp [hl32]),
      hsp32 (p + 0x20#64) _ _ (hl32 _ _) (by simp [hl32]),
      hsp32 ((p + 0x20#64) + 0x20#64) _ _ (hl32 _ _) (by simp [hl32])]
  simp only [BitVec.add_assoc]; rfl

private theorem ptsTo128_from8Slots (p : BitVec 64) {bs : List (BitVec 8)} (hbs : bs.length = 128) :
    (ptsTo p .full (leBytes128 (word128OfBytesLE bs 0)) ∗
     ptsTo (p + 0x10#64) .full (leBytes128 (word128OfBytesLE bs 16)) ∗
     ptsTo (p + 0x20#64) .full (leBytes128 (word128OfBytesLE bs 32)) ∗
     ptsTo (p + 0x30#64) .full (leBytes128 (word128OfBytesLE bs 48)) ∗
     ptsTo (p + 0x40#64) .full (leBytes128 (word128OfBytesLE bs 64)) ∗
     ptsTo (p + 0x50#64) .full (leBytes128 (word128OfBytesLE bs 80)) ∗
     ptsTo (p + 0x60#64) .full (leBytes128 (word128OfBytesLE bs 96)) ∗
     ptsTo (p + 0x70#64) .full (leBytes128 (word128OfBytesLE bs 112))) =
    ptsTo p .full bs := by
  have hm (q : BitVec 64) (a b : BitVec 128) :
      (ptsTo q .full (leBytes128 a) ∗ ptsTo (q + 0x10#64) .full (leBytes128 b)) =
      ptsTo q .full (leBytes128 a ++ leBytes128 b) := by
    rw [ptsTo_append (by rw [AtomSep.length_leBytes128, AtomSep.length_leBytes128]; decide),
        AtomSep.length_leBytes128]
  rw [ptsTo128_split4Pairs hbs, ← hm p, ← hm (p + 0x20#64), ← hm (p + 0x40#64), ← hm (p + 0x60#64)]
  simp only [BitVec.add_assoc, AtomSep.sepConj_assoc]; rfl

theorem step_decode_init_ct {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    (hpl : Decaps768Placement pl) {rb : MachineRegs}
    {sp sretPtr dkPtr ct1Ptr ct2Ptr : BitVec 64} {dqCt1 dqCt2 : Dfrac}
    {ct1Bs ct2Bs : List (BitVec 8)} {R : SepProp} {post : BitVec 64 → SepProp}
    (hct1 : ct1Bs.length = 960) (hct2 : ct2Bs.length = 128)
    (hct1_bnd : ct1Ptr.toNat + 960 ≤ 2 ^ 64)
    (hsp_align : sp.toNat % 16 = 0) (hsp_bnd : sp.toNat + 0x6560 ≤ 2 ^ 64)
    (hsp : rb.sp = sp) (hx0 : rb.x0 = sretPtr) (hx1 : rb.x1 = dkPtr)
    (hx2 : rb.x2 = ct1Ptr) (hx3 : rb.x3 = ct2Ptr) (hx29 : rb.x29 = sp + 0x6500#64)
    (hNext : ∀ rb1 : MachineRegs,
      rb1.sp = sp → rb1.x19 = dkPtr + 0x180#64 → rb1.x20 = sp + 0x5800#64 →
      rb1.x22 = dkPtr → rb1.x23 = dkPtr + 0x180#64 → rb1.x25 = sp + 0x5268#64 →
      rb1.x28 = sp + 0x5160#64 → rb1.x29 = sp + 0x6500#64 →
      Reaches onExit (pl.atomAddr decapsulateNeonAtom.id + 0x00e8#64)
        (Decaps768LoadedCtx pl ∗ regsOwn rb1 ∗
          ptsTo ct1Ptr dqCt1 ct1Bs ∗ ptsTo ct2Ptr dqCt2 ct2Bs ∗
          ptsToUninit sp 8 ∗
          ptsTo (sp + 0x088#64) .full (leBytes64 sretPtr) ∗
          ptsTo (sp + 0x0f8#64) .full (leBytes64 (sp + 0x5908#64)) ∗
          ptsTo (sp + 0x7f0#64) .full (leBytes64 (dkPtr + 0x920#64)) ∗
          ptsTo (sp + 0x800#64) .full (leBytes64 (dkPtr + 0x940#64)) ∗
          ptsToUninit (sp + 0x950#64) 0x440 ∗
          ptsTo (sp + 0xd90#64) .full (ct1Bs ++ ct2Bs) ∗
          ptsToUninit (sp + 0x5a00#64) 0x400 ∗ R) post) :
    Reaches onExit (pl.atomAddr decapsulateNeonAtom.id + 0x0044#64)
      (Decaps768LoadedCtx pl ∗ regsOwn rb ∗
        ptsTo ct1Ptr dqCt1 ct1Bs ∗ ptsTo ct2Ptr dqCt2 ct2Bs ∗
        ptsToUninit sp 8 ∗ ptsToUninit (sp + 0x088#64) 8 ∗ ptsToUninit (sp + 0x0f8#64) 8 ∗
        ptsToUninit (sp + 0x7f0#64) 8 ∗ ptsToUninit (sp + 0x800#64) 8 ∗
        ptsToUninit (sp + 0x950#64) 0x440 ∗ ptsToUninit (sp + 0xd90#64) 0x440 ∗
        ptsToUninit (sp + 0x5a00#64) 0x400 ∗ R) post := by
  -- Step 2a (`+0x0044 .. +0x0088`): initial spills + `memcpy(sp + 0x950, ct1Ptr, 960)`
  let pl0 := shiftPlSub pl (subRelId 532) decapsulateNeonAtom.id 0x0044
  have hSub0 : Decaps768LoadedCtx pl ⊢ CodeAtomLoaded segInit0 pl0 := subslice_rel_ok 532 0x0044 0x0044 rfl rfl
  rw [show ptsToUninit (sp + 0x950#64) 0x440 = (ptsToUninit (sp + 0x950#64) 960 ∗ ptsToUninit (sp + 0xd10#64) 128) by
    rw [show (0x440 : Nat) = 960 + 128 from rfl, ptsToUninit_add (by decide), BitVec.add_assoc]; rfl]
  refine reaches_with_subCtx hSub0 ?_
  rw [show pl.atomAddr decapsulateNeonAtom.id + 0x0044#64 = pl0.atomAddr segInit0.id by
    simp [pl0, segInit0, subAtomRel, shiftPlSub]]
  rcases rb with ⟨rx0, rx1, rx2, rx3, x4, x5, x6, x7, x8, x9, x10, x11, x12, x13, x14, x15,
    x16, x17, x18, x19, x20, x21, x22, x23, x24, x25, x26, x27, x28, rx29, x30, rsp, pst, fpsr, sr⟩
  dsimp only at hsp hx0 hx1 hx2 hx3 hx29
  subst hsp; subst rx0 rx1 rx2 rx3 rx29
  sym_chunk_steps (chunk := 16, maxChunks := 2, latch := false) to 0x0040
  have h950_bnd : (rsp + 0x950#64).toNat + 960 ≤ 2 ^ 64 := sp_off_bnd hsp_bnd 0x950 960
  refine reaches_of_cur_regs ?_; intro rbC0
  refine Reaches.mono_pre
    (P' := (CodeAtomLoaded segInit0 pl0 ∗ Decaps768LoadedCtx pl) ∗ regsOwn rbC0 ∗
      StackBelow rbC0.sp 0 ∗ (memcpyUninitSpec dqCt1 ct1Bs).pre rbC0 ∗
      (ptsTo ct2Ptr dqCt2 ct2Bs ∗ ptsTo rsp .full (leBytes64 0#64) ∗
        ptsTo (rsp + 0x088#64) .full (leBytes64 sretPtr) ∗
        ptsTo (rsp + 0x0f8#64) .full (leBytes64 (rsp + 0x5908#64)) ∗
        ptsToUninit (rsp + 0x7f0#64) 8 ∗ ptsToUninit (rsp + 0x800#64) 8 ∗
        ptsToUninit (rsp + 0xd10#64) 128 ∗ ptsToUninit (rsp + 0xd90#64) 0x440 ∗
        ptsToUninit (rsp + 0x5a00#64) 0x400 ∗ R))
    (by
      dsimp only [memcpyUninitSpec, rbC0, AtomSep.ptsToU64]
      rw [show (BitVec.zeroExtend 64 (BitVec.truncate 32 960#64)).toNat = 960 by decide,
          AtomSep.stackBelow_zero]
      simp only [hct1, h950_bnd, hct1_bnd, and_self, AtomSep.pure_true, AtomSep.emp_sepConj]
      sep_cancel) ?_
  refine step_atom_call26_frameX30 (atom := segInit0) (pl := pl0) (off := 0x0040)
    (r := { offset := 0x0040, kind := .call26, target := .sym "memcpy" false, addend := 0 })
    (cap := 0) (memcpyUninitSpec_frameX30 dqCt1 ct1Bs)
    (AtomSep.sepConj_elim_left _ _) (by decide) (by decide) (by decide) rfl (by decide) (by decide) hsp_align (Nat.le_refl 0)
    (by
      have hven : pl0.veneerAt segInit0.id 0x0040 = none := hpl.veneer_neon 0x0084
      rw [LinkPlacement.callTarget_of_veneerAt_none _ _ _ _ hven]
      exact AbiCallOk.mono_ctx (AtomSep.sepConj_elim_right (CodeAtomLoaded segInit0 pl0) (Decaps768LoadedCtx pl))
        (decapsCtx_memcpy_uninit_ok hpl dqCt1 ct1Bs))
    fun rbA hcsA => ?_
  dsimp only [memcpyUninitSpec, rbC0]
  have hEnd0 : (pl0.atomAddr segInit0.id + 0x0040#64) + 4#64 = pl.atomAddr decapsulateNeonAtom.id + 0x0088#64 := by
    simp only [pl0, segInit0, subAtomRel, shiftPlSub, beq_self_eq_true, ↓reduceIte]
    rw [BitVec.add_assoc, BitVec.add_assoc]; rfl
  rw [AtomSep.stackBelow_zero, hEnd0]
  refine reaches_forget_ptsTo (addr := rsp) (bs := leBytes64 0#64) (by sep_frame; exact Entails.rfl) ?_
  rw [show (leBytes64 0#64).length = 8 from rfl]
  -- Step 2b (`+0x0088 .. +0x00c8`): copy `128`-B `ct2Bs` to `sp + 0xd10` + `memcpy(sp + 0xd90, sp + 0x950, 1088)`
  let pl1 := shiftPlSub pl (subRelId 533) decapsulateNeonAtom.id 0x0088
  have hSub1 : Decaps768LoadedCtx pl ⊢ CodeAtomLoaded segInit1 pl1 := subslice_rel_ok 533 0x0088 0x0040 rfl rfl
  refine Reaches.mono_pre
    (P' := Decaps768LoadedCtx pl ∗ regsOwn rbA ∗ ptsTo ct1Ptr dqCt1 ct1Bs ∗ ptsTo ct2Ptr dqCt2 ct2Bs ∗
      ptsTo (rsp + 0x950#64) .full ct1Bs ∗ ptsToUninit (rsp + 0xd10#64) 128 ∗ ptsToUninit (rsp + 0xd90#64) 1088 ∗
      (ptsToUninit rsp 8 ∗ ptsTo (rsp + 0x088#64) .full (leBytes64 sretPtr) ∗
        ptsTo (rsp + 0x0f8#64) .full (leBytes64 (rsp + 0x5908#64)) ∗
        ptsToUninit (rsp + 0x7f0#64) 8 ∗ ptsToUninit (rsp + 0x800#64) 8 ∗
        ptsToUninit (rsp + 0x5a00#64) 0x400 ∗ R))
    (by sep_cancel) ?_
  refine reaches_with_subCtx hSub1 ?_
  rw [show pl.atomAddr decapsulateNeonAtom.id + 0x0088#64 = pl1.atomAddr segInit1.id by
        simp [pl1, segInit1, subAtomRel, shiftPlSub],
      ptsTo128_split4Pairs (p := ct2Ptr) hct2,
      ptsToUninit_eq_uninitSlots rsp 0xd10 16 8 (by decide)]
  dsimp only [uninitSlots]
  have haSp : rbA.sp = rsp := hcsA.sp_eq
  have ha19 : rbA.x19 = dkPtr + 0x180#64 := hcsA.x19_eq
  have ha20 : rbA.x20 = rsp + 0x5800#64 := hcsA.x20_eq
  have ha21 : rbA.x21 = ct2Ptr := hcsA.x21_eq
  have ha22 : rbA.x22 = dkPtr := hcsA.x22_eq
  have ha23 : rbA.x23 = dkPtr + 0x180#64 := hcsA.x23_eq
  have ha25 : rbA.x25 = rsp + 0x5268#64 := hcsA.x25_eq
  have ha28 : rbA.x28 = rsp + 0x5160#64 := hcsA.x28_eq
  have ha29 : rbA.x29 = rsp + 0x6500#64 := hcsA.x29_eq
  rcases rbA with ⟨ax0, ax1, ax2, ax3, ax4, ax5, ax6, ax7, ax8, ax9, ax10, ax11, ax12, ax13, ax14, ax15,
    ax16, ax17, ax18, ax19, ax20, ax21, ax22, ax23, ax24, ax25, ax26, ax27, ax28, ax29, ax30, arsp, apst, afpsr, asr⟩
  dsimp only at haSp ha19 ha20 ha21 ha22 ha23 ha25 ha28 ha29
  subst arsp ax19 ax20 ax21 ax22 ax23 ax25 ax28 ax29
  sym_chunk_steps (chunk := 16, maxChunks := 2, latch := false) to 0x003c
  have hd90_bnd : (rsp + 0xd90#64).toNat + 1088 ≤ 2 ^ 64 := sp_off_bnd hsp_bnd 0xd90 1088
  have h950_full_bnd : (rsp + 0x950#64).toNat + 1088 ≤ 2 ^ 64 := sp_off_bnd hsp_bnd 0x950 1088
  have hct_len : (ct1Bs ++ ct2Bs).length = 1088 := by rw [List.length_append, hct1, hct2]
  have hMergeCt : (ptsTo (rsp + 0x950#64) .full ct1Bs ∗ ptsTo (rsp + 0xd10#64) .full ct2Bs) =
      ptsTo (rsp + 0x950#64) .full (ct1Bs ++ ct2Bs) := by
    rw [ptsTo_append (by rw [hct1, hct2]; decide), hct1, BitVec.add_assoc]; rfl
  refine reaches_of_cur_regs ?_; intro rbC1
  refine Reaches.mono_pre
    (P' := (CodeAtomLoaded segInit1 pl1 ∗ Decaps768LoadedCtx pl) ∗ regsOwn rbC1 ∗
      StackBelow rbC1.sp 0 ∗ (memcpyUninitSpec .full (ct1Bs ++ ct2Bs)).pre rbC1 ∗
      (ptsTo ct1Ptr dqCt1 ct1Bs ∗ ptsTo ct2Ptr dqCt2 ct2Bs ∗
        ptsToUninit rsp 8 ∗ ptsTo (rsp + 0x088#64) .full (leBytes64 sretPtr) ∗
        ptsTo (rsp + 0x0f8#64) .full (leBytes64 (rsp + 0x5908#64)) ∗
        ptsToUninit (rsp + 0x7f0#64) 8 ∗ ptsToUninit (rsp + 0x800#64) 8 ∗
        ptsToUninit (rsp + 0x5a00#64) 0x400 ∗ R))
    (by
      dsimp only [memcpyUninitSpec, rbC1, ptsToU128]
      rw [show (BitVec.zeroExtend 64 (BitVec.truncate 32 1088#64)).toNat = 1088 by decide,
          AtomSep.stackBelow_zero, ← hMergeCt, ← ptsTo128_from8Slots (rsp + 0xd10#64) hct2,
          ptsTo128_split4Pairs (p := ct2Ptr) hct2]
      simp only [hct_len, hd90_bnd, h950_full_bnd, BitVec.add_assoc, and_self,
        AtomSep.pure_true, AtomSep.emp_sepConj]
      sep_cancel) ?_
  refine step_atom_call26_frameX30 (atom := segInit1) (pl := pl1) (off := 0x003c)
    (r := { offset := 0x003c, kind := .call26, target := .sym "memcpy" false, addend := 0 })
    (cap := 0) (memcpyUninitSpec_frameX30 .full (ct1Bs ++ ct2Bs))
    (AtomSep.sepConj_elim_left _ _) (by decide) (by decide) (by decide) rfl (by decide) (by decide) hsp_align (Nat.le_refl 0)
    (by
      have hven : pl1.veneerAt segInit1.id 0x003c = none := hpl.veneer_neon 0x00c4
      rw [LinkPlacement.callTarget_of_veneerAt_none _ _ _ _ hven]
      exact AbiCallOk.mono_ctx (AtomSep.sepConj_elim_right (CodeAtomLoaded segInit1 pl1) (Decaps768LoadedCtx pl))
        (decapsCtx_memcpy_uninit_ok hpl .full _))
    fun rbB hcsB => ?_
  dsimp only [memcpyUninitSpec, rbC1]
  have hEnd1 : (pl1.atomAddr segInit1.id + 0x003c#64) + 4#64 = pl.atomAddr decapsulateNeonAtom.id + 0x00c8#64 := by
    simp only [pl1, segInit1, subAtomRel, shiftPlSub, beq_self_eq_true, ↓reduceIte]
    rw [BitVec.add_assoc, BitVec.add_assoc]; rfl
  rw [AtomSep.stackBelow_zero, hEnd1]
  refine reaches_forget_ptsTo (addr := rsp + 0x950#64) (bs := ct1Bs ++ ct2Bs) (by sep_frame; exact Entails.rfl) ?_
  rw [hct_len]
  -- Step 2c (`+0x00c8 .. +0x00e8`): spill `dkPtr + 0x920`, `dkPtr + 0x940` + `memset(sp + 0x5a00, 0, 1024)`
  let pl2 := shiftPlSub pl (subRelId 534) decapsulateNeonAtom.id 0x00c8
  have hSub2 : Decaps768LoadedCtx pl ⊢ CodeAtomLoaded segInit2 pl2 := subslice_rel_ok 534 0x00c8 0x0020 rfl rfl
  refine Reaches.mono_pre
    (P' := Decaps768LoadedCtx pl ∗ regsOwn rbB ∗
      ptsToUninit (rsp + 0x7f0#64) 8 ∗ ptsToUninit (rsp + 0x800#64) 8 ∗ ptsToUninit (rsp + 0x5a00#64) 1024 ∗
      (ptsTo ct1Ptr dqCt1 ct1Bs ∗ ptsTo ct2Ptr dqCt2 ct2Bs ∗ ptsToUninit rsp 8 ∗
        ptsTo (rsp + 0x088#64) .full (leBytes64 sretPtr) ∗
        ptsTo (rsp + 0x0f8#64) .full (leBytes64 (rsp + 0x5908#64)) ∗
        ptsToUninit (rsp + 0x950#64) 0x440 ∗ ptsTo (rsp + 0xd90#64) .full (ct1Bs ++ ct2Bs) ∗ R))
    (by sep_cancel) ?_
  refine reaches_with_subCtx hSub2 ?_
  rw [show pl.atomAddr decapsulateNeonAtom.id + 0x00c8#64 = pl2.atomAddr segInit2.id by
    simp [pl2, segInit2, subAtomRel, shiftPlSub]]
  have hbSp : rbB.sp = rsp := hcsB.sp_eq
  have hb19 : rbB.x19 = dkPtr + 0x180#64 := hcsB.x19_eq
  have hb20 : rbB.x20 = rsp + 0x5800#64 := hcsB.x20_eq
  have hb22 : rbB.x22 = dkPtr := hcsB.x22_eq
  have hb23 : rbB.x23 = dkPtr + 0x180#64 := hcsB.x23_eq
  have hb25 : rbB.x25 = rsp + 0x5268#64 := hcsB.x25_eq
  have hb28 : rbB.x28 = rsp + 0x5160#64 := hcsB.x28_eq
  have hb29 : rbB.x29 = rsp + 0x6500#64 := hcsB.x29_eq
  rcases rbB with ⟨bx0, bx1, bx2, bx3, bx4, bx5, bx6, bx7, bx8, bx9, bx10, bx11, bx12, bx13, bx14, bx15,
    bx16, bx17, bx18, bx19, bx20, bx21, bx22, bx23, bx24, bx25, bx26, bx27, bx28, bx29, bx30, brsp, bpst, bfpsr, bsr⟩
  dsimp only at hbSp hb19 hb20 hb22 hb23 hb25 hb28 hb29
  subst brsp bx19 bx20 bx22 bx23 bx25 bx28 bx29
  sym_chunk_steps (chunk := 8, maxChunks := 2, latch := false) to 0x001c
  have h5a00_bnd : (rsp + 0x5a00#64).toNat + 1024 ≤ 2 ^ 64 := sp_off_bnd hsp_bnd 0x5a00 1024
  refine reaches_of_cur_regs ?_; intro rbC2
  refine Reaches.mono_pre
    (P' := (CodeAtomLoaded segInit2 pl2 ∗ Decaps768LoadedCtx pl) ∗ regsOwn rbC2 ∗
      StackBelow rbC2.sp 0 ∗ memsetUninitSpec.pre rbC2 ∗
      (ptsTo ct1Ptr dqCt1 ct1Bs ∗ ptsTo ct2Ptr dqCt2 ct2Bs ∗ ptsToUninit rsp 8 ∗
        ptsTo (rsp + 0x088#64) .full (leBytes64 sretPtr) ∗
        ptsTo (rsp + 0x0f8#64) .full (leBytes64 (rsp + 0x5908#64)) ∗
        ptsTo (rsp + 0x7f0#64) .full (leBytes64 (dkPtr + 0x920#64)) ∗
        ptsTo (rsp + 0x800#64) .full (leBytes64 (dkPtr + 0x940#64)) ∗
        ptsToUninit (rsp + 0x950#64) 0x440 ∗ ptsTo (rsp + 0xd90#64) .full (ct1Bs ++ ct2Bs) ∗ R))
    (by
      dsimp only [memsetUninitSpec, rbC2, AtomSep.ptsToU64]
      rw [show (BitVec.zeroExtend 64 (BitVec.truncate 32 1024#64)).toNat = 1024 by decide,
          AtomSep.stackBelow_zero, eq_true h5a00_bnd, AtomSep.pure_true, AtomSep.emp_sepConj]
      sep_cancel) ?_
  refine step_atom_call26_frameX30 (atom := segInit2) (pl := pl2) (off := 0x001c)
    (r := { offset := 0x001c, kind := .call26, target := .sym "memset" false, addend := 0 })
    (cap := 0) memsetUninitSpec_frameX30
    (AtomSep.sepConj_elim_left _ _) (by decide) (by decide) (by decide) rfl (by decide) (by decide) hsp_align (Nat.le_refl 0)
    (by
      have hven : pl2.veneerAt segInit2.id 0x001c = none := hpl.veneer_neon 0x00e4
      rw [LinkPlacement.callTarget_of_veneerAt_none _ _ _ _ hven]
      exact AbiCallOk.mono_ctx (AtomSep.sepConj_elim_right (CodeAtomLoaded segInit2 pl2) (Decaps768LoadedCtx pl))
        (decapsCtx_memset_uninit_ok hpl))
    fun rbD hcsD => ?_
  dsimp only [memsetUninitSpec, rbC2]
  have hEnd2 : (pl2.atomAddr segInit2.id + 0x001c#64) + 4#64 = pl.atomAddr decapsulateNeonAtom.id + 0x00e8#64 := by
    simp only [pl2, segInit2, subAtomRel, shiftPlSub, beq_self_eq_true, ↓reduceIte]
    rw [BitVec.add_assoc, BitVec.add_assoc]; rfl
  rw [AtomSep.stackBelow_zero,
      show (BitVec.zeroExtend 64 (BitVec.truncate 32 1024#64)).toNat = 1024 by decide, hEnd2]
  refine reaches_forget_ptsTo (addr := rsp + 0x5a00#64)
    (bs := List.replicate 1024 (BitVec.truncate 8 (BitVec.zeroExtend 64 (BitVec.truncate 32
      (BitVec.zeroExtend 64 (BitVec.truncate 32 0#64) ||| BitVec.zeroExtend 64 (BitVec.truncate 32 0#64))))))
    (by sep_frame; exact Entails.rfl) ?_
  rw [List.length_replicate]
  exact Reaches.mono_pre (by sep_cancel)
    (hNext rbD hcsD.sp_eq hcsD.x19_eq hcsD.x20_eq hcsD.x22_eq hcsD.x23_eq hcsD.x25_eq hcsD.x28_eq hcsD.x29_eq)

/-! ## 3. Shared Sub-Atom Slices for `Decaps768DecodeSk` (`535..545`) & `Decaps768DecodeCt2` (`546..549`) -/

@[expose] def segSkPre0Bytes : List (BitVec 8) :=
  slice_atom_bytes% rINvNtNtNtCsfhQiQHXAZCx_14libcrux_ml_kem7ind_cca11incremental4neon26decapsulate_compressed_keyKj3_Kj480_Kj960_KB1z_Kj4a0_Kj440_KB1z_Kj3c0_Kj80_Kja_Kj4_Kj140_Kj2_KB2d_KB2w_KB2d_Kj460_EB8Atom 0x00e8 0x0024
@[expose] def segSkPre0Relocs : List RelocSite :=
  slice_atom_relocs% rINvNtNtNtCsfhQiQHXAZCx_14libcrux_ml_kem7ind_cca11incremental4neon26decapsulate_compressed_keyKj3_Kj480_Kj960_KB1z_Kj4a0_Kj440_KB1z_Kj3c0_Kj80_Kja_Kj4_Kj140_Kj2_KB2d_KB2w_KB2d_Kj460_EB8Atom 0x00e8 0x0024
@[expose] def segSkPre0 : CodeAtom := subAtomRel 535 segSkPre0Bytes segSkPre0Relocs

@[expose] def segZero2ed0 : CodeAtom :=
  subAtom 536 (slice_atom_bytes% rINvNtNtNtCsfhQiQHXAZCx_14libcrux_ml_kem7ind_cca11incremental4neon26decapsulate_compressed_keyKj3_Kj480_Kj960_KB1z_Kj4a0_Kj440_KB1z_Kj3c0_Kj80_Kja_Kj4_Kj140_Kj2_KB2d_KB2w_KB2d_Kj460_EB8Atom 0x010c 0x0080)
theorem segZero2ed0_len : segZero2ed0.bytes.length = 0x80 := rfl
theorem segZero2ed0_norel : segZero2ed0.relocs = [] := rfl
theorem segZero2ed0_al : Nat.max segZero2ed0.align 4 % 4 = 0 := rfl

@[expose] def raw12Loop0Atom : CodeAtom :=
  subAtom 537 (slice_atom_bytes% rINvNtNtNtCsfhQiQHXAZCx_14libcrux_ml_kem7ind_cca11incremental4neon26decapsulate_compressed_keyKj3_Kj480_Kj960_KB1z_Kj4a0_Kj440_KB1z_Kj3c0_Kj80_Kja_Kj4_Kj140_Kj2_KB2d_KB2w_KB2d_Kj460_EB8Atom 0x018c 0x0048)
theorem raw12Loop0_len : raw12Loop0Atom.bytes.length = 0x48 := rfl
theorem raw12Loop0_norel : raw12Loop0Atom.relocs = [] := rfl
theorem raw12Loop0_al : Nat.max raw12Loop0Atom.align 4 % 4 = 0 := rfl

@[expose] def segSkPost0Bytes : List (BitVec 8) :=
  slice_atom_bytes% rINvNtNtNtCsfhQiQHXAZCx_14libcrux_ml_kem7ind_cca11incremental4neon26decapsulate_compressed_keyKj3_Kj480_Kj960_KB1z_Kj4a0_Kj440_KB1z_Kj3c0_Kj80_Kja_Kj4_Kj140_Kj2_KB2d_KB2w_KB2d_Kj460_EB8Atom 0x01d4 0x0024
@[expose] def segSkPost0Relocs : List RelocSite :=
  slice_atom_relocs% rINvNtNtNtCsfhQiQHXAZCx_14libcrux_ml_kem7ind_cca11incremental4neon26decapsulate_compressed_keyKj3_Kj480_Kj960_KB1z_Kj4a0_Kj440_KB1z_Kj3c0_Kj80_Kja_Kj4_Kj140_Kj2_KB2d_KB2w_KB2d_Kj460_EB8Atom 0x01d4 0x0024
@[expose] def segSkPost0 : CodeAtom := subAtomRel 538 segSkPost0Bytes segSkPost0Relocs

@[expose] def segSkPre1 : CodeAtom :=
  subAtom 539 (slice_atom_bytes% rINvNtNtNtCsfhQiQHXAZCx_14libcrux_ml_kem7ind_cca11incremental4neon26decapsulate_compressed_keyKj3_Kj480_Kj960_KB1z_Kj4a0_Kj440_KB1z_Kj3c0_Kj80_Kja_Kj4_Kj140_Kj2_KB2d_KB2w_KB2d_Kj460_EB8Atom 0x01f8 0x0010)

@[expose] def raw12Loop1Atom : CodeAtom :=
  subAtom 540 (slice_atom_bytes% rINvNtNtNtCsfhQiQHXAZCx_14libcrux_ml_kem7ind_cca11incremental4neon26decapsulate_compressed_keyKj3_Kj480_Kj960_KB1z_Kj4a0_Kj440_KB1z_Kj3c0_Kj80_Kja_Kj4_Kj140_Kj2_KB2d_KB2w_KB2d_Kj460_EB8Atom 0x0288 0x0048)
theorem raw12Loop1_len : raw12Loop1Atom.bytes.length = 0x48 := rfl
theorem raw12Loop1_norel : raw12Loop1Atom.relocs = [] := rfl
theorem raw12Loop1_al : Nat.max raw12Loop1Atom.align 4 % 4 = 0 := rfl

@[expose] def segSkPost1Bytes : List (BitVec 8) :=
  slice_atom_bytes% rINvNtNtNtCsfhQiQHXAZCx_14libcrux_ml_kem7ind_cca11incremental4neon26decapsulate_compressed_keyKj3_Kj480_Kj960_KB1z_Kj4a0_Kj440_KB1z_Kj3c0_Kj80_Kja_Kj4_Kj140_Kj2_KB2d_KB2w_KB2d_Kj460_EB8Atom 0x02d0 0x0024
@[expose] def segSkPost1Relocs : List RelocSite :=
  slice_atom_relocs% rINvNtNtNtCsfhQiQHXAZCx_14libcrux_ml_kem7ind_cca11incremental4neon26decapsulate_compressed_keyKj3_Kj480_Kj960_KB1z_Kj4a0_Kj440_KB1z_Kj3c0_Kj80_Kja_Kj4_Kj140_Kj2_KB2d_KB2w_KB2d_Kj460_EB8Atom 0x02d0 0x0024
@[expose] def segSkPost1 : CodeAtom := subAtomRel 541 segSkPost1Bytes segSkPost1Relocs

@[expose] def segSkPre2 : CodeAtom :=
  subAtom 542 (slice_atom_bytes% rINvNtNtNtCsfhQiQHXAZCx_14libcrux_ml_kem7ind_cca11incremental4neon26decapsulate_compressed_keyKj3_Kj480_Kj960_KB1z_Kj4a0_Kj440_KB1z_Kj3c0_Kj80_Kja_Kj4_Kj140_Kj2_KB2d_KB2w_KB2d_Kj460_EB8Atom 0x02f4 0x0018)

@[expose] def raw12Loop2Atom : CodeAtom :=
  subAtom 543 (slice_atom_bytes% rINvNtNtNtCsfhQiQHXAZCx_14libcrux_ml_kem7ind_cca11incremental4neon26decapsulate_compressed_keyKj3_Kj480_Kj960_KB1z_Kj4a0_Kj440_KB1z_Kj3c0_Kj80_Kja_Kj4_Kj140_Kj2_KB2d_KB2w_KB2d_Kj460_EB8Atom 0x038c 0x0048)
theorem raw12Loop2_len : raw12Loop2Atom.bytes.length = 0x48 := rfl
theorem raw12Loop2_norel : raw12Loop2Atom.relocs = [] := rfl
theorem raw12Loop2_al : Nat.max raw12Loop2Atom.align 4 % 4 = 0 := rfl

@[expose] def segSkPost2Bytes : List (BitVec 8) :=
  slice_atom_bytes% rINvNtNtNtCsfhQiQHXAZCx_14libcrux_ml_kem7ind_cca11incremental4neon26decapsulate_compressed_keyKj3_Kj480_Kj960_KB1z_Kj4a0_Kj440_KB1z_Kj3c0_Kj80_Kja_Kj4_Kj140_Kj2_KB2d_KB2w_KB2d_Kj460_EB8Atom 0x03d4 0x0024
@[expose] def segSkPost2Relocs : List RelocSite :=
  slice_atom_relocs% rINvNtNtNtCsfhQiQHXAZCx_14libcrux_ml_kem7ind_cca11incremental4neon26decapsulate_compressed_keyKj3_Kj480_Kj960_KB1z_Kj4a0_Kj440_KB1z_Kj3c0_Kj80_Kja_Kj4_Kj140_Kj2_KB2d_KB2w_KB2d_Kj460_EB8Atom 0x03d4 0x0024
@[expose] def segSkPost2 : CodeAtom := subAtomRel 544 segSkPost2Bytes segSkPost2Relocs

@[expose] def segSkZeroEndBytes : List (BitVec 8) :=
  slice_atom_bytes% rINvNtNtNtCsfhQiQHXAZCx_14libcrux_ml_kem7ind_cca11incremental4neon26decapsulate_compressed_keyKj3_Kj480_Kj960_KB1z_Kj4a0_Kj440_KB1z_Kj3c0_Kj80_Kja_Kj4_Kj140_Kj2_KB2d_KB2w_KB2d_Kj460_EB8Atom 0x03f8 0x0014
@[expose] def segSkZeroEndRelocs : List RelocSite :=
  slice_atom_relocs% rINvNtNtNtCsfhQiQHXAZCx_14libcrux_ml_kem7ind_cca11incremental4neon26decapsulate_compressed_keyKj3_Kj480_Kj960_KB1z_Kj4a0_Kj440_KB1z_Kj3c0_Kj80_Kja_Kj4_Kj140_Kj2_KB2d_KB2w_KB2d_Kj460_EB8Atom 0x03f8 0x0014
@[expose] def segSkZeroEnd : CodeAtom := subAtomRel 545 segSkZeroEndBytes segSkZeroEndRelocs

@[expose] def segCt2Setup : CodeAtom :=
  subAtom 546 (slice_atom_bytes% rINvNtNtNtCsfhQiQHXAZCx_14libcrux_ml_kem7ind_cca11incremental4neon26decapsulate_compressed_keyKj3_Kj480_Kj960_KB1z_Kj4a0_Kj440_KB1z_Kj3c0_Kj80_Kja_Kj4_Kj140_Kj2_KB2d_KB2w_KB2d_Kj460_EB8Atom 0x1828 0x001c)
@[expose] def segZero4b60 : CodeAtom :=
  subAtom 547 (slice_atom_bytes% rINvNtNtNtCsfhQiQHXAZCx_14libcrux_ml_kem7ind_cca11incremental4neon26decapsulate_compressed_keyKj3_Kj480_Kj960_KB1z_Kj4a0_Kj440_KB1z_Kj3c0_Kj80_Kja_Kj4_Kj140_Kj2_KB2d_KB2w_KB2d_Kj460_EB8Atom 0x1844 0x0080)
theorem segZero4b60_len : segZero4b60.bytes.length = 0x80 := rfl
theorem segZero4b60_norel : segZero4b60.relocs = [] := rfl
theorem segZero4b60_al : Nat.max segZero4b60.align 4 % 4 = 0 := rfl

@[expose] def segCt2PreBytes : List (BitVec 8) :=
  slice_atom_bytes% rINvNtNtNtCsfhQiQHXAZCx_14libcrux_ml_kem7ind_cca11incremental4neon26decapsulate_compressed_keyKj3_Kj480_Kj960_KB1z_Kj4a0_Kj440_KB1z_Kj3c0_Kj80_Kja_Kj4_Kj140_Kj2_KB2d_KB2w_KB2d_Kj460_EB8Atom 0x18c4 0x0014
@[expose] def segCt2PreRelocs : List RelocSite :=
  slice_atom_relocs% rINvNtNtNtCsfhQiQHXAZCx_14libcrux_ml_kem7ind_cca11incremental4neon26decapsulate_compressed_keyKj3_Kj480_Kj960_KB1z_Kj4a0_Kj440_KB1z_Kj3c0_Kj80_Kja_Kj4_Kj140_Kj2_KB2d_KB2w_KB2d_Kj460_EB8Atom 0x18c4 0x0014
@[expose] def segCt2Pre : CodeAtom := subAtomRel 548 segCt2PreBytes segCt2PreRelocs

@[expose] def segCt2Post : CodeAtom :=
  subAtom 549 (slice_atom_bytes% rINvNtNtNtCsfhQiQHXAZCx_14libcrux_ml_kem7ind_cca11incremental4neon26decapsulate_compressed_keyKj3_Kj480_Kj960_KB1z_Kj4a0_Kj440_KB1z_Kj3c0_Kj80_Kja_Kj4_Kj140_Kj2_KB2d_KB2w_KB2d_Kj460_EB8Atom 0x18d8 0x0068)
theorem segCt2Post_len : segCt2Post.bytes.length = 0x68 := rfl
theorem segCt2Post_norel : segCt2Post.relocs = [] := rfl
theorem segCt2Post_al : Nat.max segCt2Post.align 4 % 4 = 0 := rfl

end LibsignalBinary.Proofs.Crypto.MlKem.Decaps768DecodeInit
