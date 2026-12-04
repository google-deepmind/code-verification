/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import ProofLib
public import LibsignalBinary.Proofs.HookDischarge.CryptoMlKem.Poly.Lane16 -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.HookDischarge.CryptoMlKem.Poly.InvNtt -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Crypto.MlKem.Ntt768SimdBase -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Crypto.MlKem.SampleNttLoopKeccakBase -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Crypto.MlKem.Decaps768Defs -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Crypto.MlKem.Decaps768InvNttPure -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Crypto.MlKem.Decaps768InvNttB -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Crypto.MlKem.Decaps768InvNttLoops -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Crypto.MlKem.Decaps768InvNttVHead -- proof-setup: allow-public-import
public meta import LibsignalBinary.Proofs.Crypto.MlKem.Ntt768Step -- proof-setup: allow-public-import
public meta import LibsignalBinary.Proofs.Crypto.MlKem.Decaps768FastStep -- proof-setup: allow-public-import
import GeneratedLean.CryptoAtoms
import LibsignalBinary.Proofs.Crypto.MlKem.Ntt768Step
import LibsignalBinary.Proofs.Crypto.MlKem.Decaps768FastStep

/-!
# Full `InvNTT(v')` Hardware Block `[0xc17c .. 0xdaf8]` (`Decaps768InvNttV`)

Assembles pre-Stage-1 setup (`+0xc17c..+0xc1a8`), `step_stage1_v` (`+0xc1a8..+0xc218`),
inter-Stage setup (`+0xc218..+0xc240`), `step_stage2_v` (`+0xc240..+0xc298`), `step_vHead`
(`+0xc298..+0xccb8`), and `step_invNttB_v` (`+0xccb8..+0xdaf8`) into a clean `Poly16`-level
`neonInvNttMontgomery16` contract (`LibsignalBinary`).
-/

set_option autoImplicit false
set_option maxHeartbeats 400000
set_option maxRecDepth 500000

public section

namespace LibsignalBinary.Proofs.Crypto.MlKem.Decaps768InvNttV

open Arm64 (leBytes128)
open Arm64.Process (ProcessOutcome)
open Carbon (Dfrac SepProp Entails MachineRegs Reaches regsOwn ptsTo ptsToUninit)
open Carbon.ObjLink (AtomId CodeAtom LinkPlacement CodeAtomLoaded RODataAtomLoaded)
open LibsignalBinary.Generated.Crypto (
  rINvNtNtNtCsfhQiQHXAZCx_14libcrux_ml_kem7ind_cca11incremental4neon26decapsulate_compressed_keyKj3_Kj480_Kj960_KB1z_Kj4a0_Kj440_KB1z_Kj3c0_Kj80_Kja_Kj4_Kj140_Kj2_KB2d_KB2w_KB2d_Kj460_EB8Atom
  libcrux_ml_kem_cst16_off3f0Atom libcrux_ml_kem_cst16_off400Atom
)
open LibsignalBinary.Proofs.HookDischarge.CryptoMlKem.Spec (Poly16 neonInvNttMontgomery16)
open LibsignalBinary.Proofs.HookDischarge.CryptoMlKem.Poly.Lane16 (PolyVec128 dup8x16)
open LibsignalBinary.Proofs.Crypto.MlKem.Ntt768SimdBase (
  subAtom shiftPl codeAtomLoaded_subslice_noRelocs
)
open LibsignalBinary.Proofs.Crypto.MlKem.SampleNttLoopKeccakBase (scratchSlot)
open LibsignalBinary.Proofs.Crypto.MlKem.Decaps768Defs (
  decapsulateNeonAtom zetasAtom Decaps768Placement Decaps768LoadedCtx
  Decaps768RodataCtx reaches_with_subCtx
  reaches_forget_scratchSlot vec32ToBytes poly16ToBytes uninitSlots ptsToUninit_eq_uninitSlots
)
open LibsignalBinary.Proofs.Crypto.MlKem.Decaps768InvNttPure (Vec32)
open LibsignalBinary.Proofs.Crypto.MlKem.Decaps768InvNttB (
  poly5160Slots poly5160Slots_of_ptsTo
  invNttBEntryRegs invNttBExitRegs invNttBEntryStack step_invNttB_v
)
open LibsignalBinary.Proofs.Crypto.MlKem.Decaps768InvNttLoops (
  hwStage1Vecs hwStage2Vecs hwInvNttTail_stage12_eq
  stage1Mask16 stage1Regs step_stage1_v stage2Mask7 stage2Regs step_stage2_v
)
open LibsignalBinary.Proofs.Crypto.MlKem.Decaps768InvNttVHead (
  vHeadEntryRegs vHeadEntryStackS2 vHeadExitRegs vHeadOutTail step_vHead
)

private theorem parent_len : decapsulateNeonAtom.bytes.length = 56724 := rfl

@[expose] def invNttScratch7 (sp : BitVec 64) : SepProp :=
  scratchSlot (sp + 0x8e0#64) ∗
  scratchSlot (sp + 0x8f0#64) ∗
  scratchSlot (sp + 0x900#64) ∗
  scratchSlot (sp + 0x910#64) ∗
  scratchSlot (sp + 0x920#64) ∗
  scratchSlot (sp + 0x930#64) ∗
  scratchSlot (sp + 0x940#64)

private def keepNeon (pl0 : LinkPlacement) : SepProp :=
  CodeAtomLoaded decapsulateNeonAtom pl0
attribute [local irreducible] keepNeon

private theorem with_subAtom_h {onExit : ProcessOutcome → Prop} {pl0 : LinkPlacement}
    {idx start len endOff : Nat} {bs : List (BitVec 8)} {R : SepProp} {post : BitVec 64 → SepProp}
    (hSub : CodeAtomLoaded decapsulateNeonAtom pl0 ⊢
      CodeAtomLoaded (subAtom idx bs)
        (shiftPl pl0 (pl0.atomAddr decapsulateNeonAtom.id + BitVec.ofNat 64 start)))
    (hend : start + len = endOff := by decide)
    (hstep : ∀ plSub : LinkPlacement,
      (∀ (P Q : SepProp),
        (P ⊢ CodeAtomLoaded (subAtom idx bs) plSub ∗ keepNeon pl0 ∗ Q) →
        Reaches onExit (pl0.atomAddr decapsulateNeonAtom.id + BitVec.ofNat 64 endOff)
          (CodeAtomLoaded decapsulateNeonAtom pl0 ∗ Q) post →
        Reaches onExit (plSub.atomAddr (subAtom idx bs).id + BitVec.ofNat 64 len) P post) →
      Reaches onExit (plSub.atomAddr (subAtom idx bs).id + 0#64)
        (CodeAtomLoaded (subAtom idx bs) plSub ∗ keepNeon pl0 ∗ R) post) :
    Reaches onExit (pl0.atomAddr decapsulateNeonAtom.id + BitVec.ofNat 64 start)
      (CodeAtomLoaded decapsulateNeonAtom pl0 ∗ R) post := by
  let plSub := shiftPl pl0 (pl0.atomAddr decapsulateNeonAtom.id + BitVec.ofNat 64 start)
  have hdup : (CodeAtomLoaded decapsulateNeonAtom pl0 ∗ R) ⊢
      CodeAtomLoaded (subAtom idx bs) plSub ∗ keepNeon pl0 ∗ R := by
    unfold keepNeon
    conv => lhs; rw [Carbon.pers_dup (CodeAtomLoaded decapsulateNeonAtom pl0), Carbon.sepConj_assoc]
    exact Carbon.sepConj_mono hSub (Entails.refl _)
  refine Reaches.mono_pre hdup ?_
  have h0 : plSub.atomAddr (subAtom idx bs).id + 0#64 =
      pl0.atomAddr decapsulateNeonAtom.id + BitVec.ofNat 64 start := by
    change (pl0.atomAddr decapsulateNeonAtom.id + BitVec.ofNat 64 start) + 0#64 = _
    exact BitVec.add_zero _
  rw [← h0]
  refine hstep plSub fun P Q hPQ hcont => ?_
  have hpc : plSub.atomAddr (subAtom idx bs).id + BitVec.ofNat 64 len =
      pl0.atomAddr decapsulateNeonAtom.id + BitVec.ofNat 64 endOff := by
    change (pl0.atomAddr decapsulateNeonAtom.id + BitVec.ofNat 64 start) + BitVec.ofNat 64 len = _
    rw [BitVec.add_assoc, ← BitVec.ofNat_add, hend]
  rw [hpc]
  refine Reaches.mono_pre (Entails.trans hPQ ?_) hcont
  unfold keepNeon
  exact Carbon.sepConj_elim_right _ _

private theorem reaches_trans_pre {onExit : ProcessOutcome → Prop} {pc : BitVec 64}
    {A B P Q R : SepProp} {post : BitVec 64 → SepProp}
    (hpull : P ⊢ A ∗ R) (hAB : A ⊢ B) (hpush : B ∗ R ⊢ Q)
    (hcont : Reaches onExit pc Q post) :
    Reaches onExit pc P post :=
  Reaches.mono_pre (Entails.trans hpull (Entails.trans (Carbon.sepConj_mono hAB (Entails.refl R)) hpush)) hcont

private theorem align_regs {onExit : ProcessOutcome → Prop} {pc : BitVec 64}
    {rb1 rb2 : MachineRegs} {P Q R : SepProp} {post : BitVec 64 → SepProp}
    (hpull : P ⊢ regsOwn rb1 ∗ R) (hrb : rb1 = rb2) (hpush : regsOwn rb2 ∗ R ⊢ Q)
    (hcont : Reaches onExit pc Q post) :
    Reaches onExit pc P post := by
  rw [hrb] at hpull
  exact Reaches.mono_pre (Entails.trans hpull hpush) hcont

private theorem scratches4_to_uninit64 {onExit : ProcessOutcome → Prop} {pc : BitVec 64}
    {sp : BitVec 64} {R : SepProp} {post : BitVec 64 → SepProp}
    (hNext : Reaches onExit pc (ptsToUninit (sp + 0x8f0#64) 64 ∗ R) post) :
    Reaches onExit pc
      (scratchSlot (sp + 0x8f0#64) ∗
        scratchSlot (sp + 0x900#64) ∗
        scratchSlot (sp + 0x910#64) ∗
        scratchSlot (sp + 0x920#64) ∗ R) post := by
  refine reaches_forget_scratchSlot (addr := sp + 0x8f0#64) (by sep_cancel; exact Entails.refl _) ?_
  refine reaches_forget_scratchSlot (addr := sp + 0x900#64) (by sep_cancel; exact Entails.refl _) ?_
  refine reaches_forget_scratchSlot (addr := sp + 0x910#64) (by sep_cancel; exact Entails.refl _) ?_
  refine reaches_forget_scratchSlot (addr := sp + 0x920#64) (by sep_cancel; exact Entails.refl _) ?_
  have h4 : uninitSlots sp 0x8f0 16 4 = ptsToUninit (sp + 0x8f0#64) 64 :=
    (ptsToUninit_eq_uninitSlots sp 0x8f0 16 4 (by decide)).symm
  refine Reaches.mono_pre ?_ hNext
  rw [← h4]
  dsimp only [uninitSlots]
  simp only [Nat.reduceAdd, Carbon.sepConj_emp]
  sep_perm

private theorem resolve_atom_248 (pl0 : LinkPlacement) (id : AtomId) :
    pl0.resolveTarget (.atom id 0) 248 = pl0.atomAddr id + 248#64 := by
  dsimp only [LinkPlacement.resolveTarget, LinkPlacement.targetBase]
  simp only [BitVec.add_zero]
  rfl

private theorem resolve_atom_124 (pl0 : LinkPlacement) (id : AtomId) :
    pl0.resolveTarget (.atom id 0) 124 = pl0.atomAddr id + 124#64 := by
  dsimp only [LinkPlacement.resolveTarget, LinkPlacement.targetBase]
  simp only [BitVec.add_zero]
  rfl


@[expose] def invNttVExitRegs (rb0 rbS : MachineRegs) (sp : BitVec 64) : MachineRegs :=
  { rb0 with
    sp := sp
    x0 := sp + 0x5e00#64
    x1 := sp + 0x5160#64
    x2 := 0x200#64
    x8 := 64778#64
    x9 := 573#64
    x10 := sp + 0x5160#64
    x11 := rbS.x11
    x12 := 62209#64
    x13 := 3329#64
    x14 := rbS.x14
    x19 := sp + 0x5e00#64
    pstate := rbS.pstate
    fpsr := rbS.fpsr
    simd := rbS.simd }

private def vPre1ABytes : List (BitVec 8) :=
  slice_atom_bytes% rINvNtNtNtCsfhQiQHXAZCx_14libcrux_ml_kem7ind_cca11incremental4neon26decapsulate_compressed_keyKj3_Kj480_Kj960_KB1z_Kj4a0_Kj440_KB1z_Kj3c0_Kj80_Kja_Kj4_Kj140_Kj2_KB2d_KB2w_KB2d_Kj460_EB8Atom 0xc17c 0x14

private def vPre1BBytes : List (BitVec 8) :=
  slice_atom_bytes% rINvNtNtNtCsfhQiQHXAZCx_14libcrux_ml_kem7ind_cca11incremental4neon26decapsulate_compressed_keyKj3_Kj480_Kj960_KB1z_Kj4a0_Kj440_KB1z_Kj3c0_Kj80_Kja_Kj4_Kj140_Kj2_KB2d_KB2w_KB2d_Kj460_EB8Atom 0xc198 0x10

private def vInterABytes : List (BitVec 8) :=
  slice_atom_bytes% rINvNtNtNtCsfhQiQHXAZCx_14libcrux_ml_kem7ind_cca11incremental4neon26decapsulate_compressed_keyKj3_Kj480_Kj960_KB1z_Kj4a0_Kj440_KB1z_Kj3c0_Kj80_Kja_Kj4_Kj140_Kj2_KB2d_KB2w_KB2d_Kj460_EB8Atom 0xc218 0x1c

private def vInterBBytes : List (BitVec 8) :=
  slice_atom_bytes% rINvNtNtNtCsfhQiQHXAZCx_14libcrux_ml_kem7ind_cca11incremental4neon26decapsulate_compressed_keyKj3_Kj480_Kj960_KB1z_Kj4a0_Kj440_KB1z_Kj3c0_Kj80_Kja_Kj4_Kj140_Kj2_KB2d_KB2w_KB2d_Kj460_EB8Atom 0xc23c 0x04

private theorem vPre1A_sub {pl0 : LinkPlacement} :
    CodeAtomLoaded decapsulateNeonAtom pl0 ⊢
      CodeAtomLoaded (subAtom 306 vPre1ABytes)
        (shiftPl pl0 (pl0.atomAddr decapsulateNeonAtom.id + BitVec.ofNat 64 0xc17c)) :=
  codeAtomLoaded_subslice_noRelocs (len := 0x14) rfl (by decide) (by decide) (by decide)
    (by rw [parent_len]; omega) (by decide)

private theorem vPre1B_sub {pl0 : LinkPlacement} :
    CodeAtomLoaded decapsulateNeonAtom pl0 ⊢
      CodeAtomLoaded (subAtom 307 vPre1BBytes)
        (shiftPl pl0 (pl0.atomAddr decapsulateNeonAtom.id + BitVec.ofNat 64 0xc198)) :=
  codeAtomLoaded_subslice_noRelocs (len := 0x10) rfl (by decide) (by decide) (by decide)
    (by rw [parent_len]; omega) (by decide)

private theorem vInterA_sub {pl0 : LinkPlacement} :
    CodeAtomLoaded decapsulateNeonAtom pl0 ⊢
      CodeAtomLoaded (subAtom 308 vInterABytes)
        (shiftPl pl0 (pl0.atomAddr decapsulateNeonAtom.id + BitVec.ofNat 64 0xc218)) :=
  codeAtomLoaded_subslice_noRelocs (len := 0x1c) rfl (by decide) (by decide) (by decide)
    (by rw [parent_len]; omega) (by decide)

private theorem vInterB_sub {pl0 : LinkPlacement} :
    CodeAtomLoaded decapsulateNeonAtom pl0 ⊢
      CodeAtomLoaded (subAtom 321 vInterBBytes)
        (shiftPl pl0 (pl0.atomAddr decapsulateNeonAtom.id + BitVec.ofNat 64 0xc23c)) :=
  codeAtomLoaded_subslice_noRelocs (len := 0x04) rfl (by decide) (by decide) (by decide)
    (by rw [parent_len]; omega) (by decide)

private theorem step_reloc_c190 {onExit : ProcessOutcome → Prop} {pl0 : LinkPlacement}
    (hpl : Decaps768Placement pl0) (rb : MachineRegs)
    {R : SepProp} {post : BitVec 64 → SepProp}
    (hNext : Reaches onExit (pl0.atomAddr decapsulateNeonAtom.id + 0xc198#64)
      (CodeAtomLoaded decapsulateNeonAtom pl0 ∗
        regsOwn { rb with x9 := pl0.atomAddr zetasAtom.id + 248#64 } ∗ R) post) :
    Reaches onExit (pl0.atomAddr decapsulateNeonAtom.id + 0xc190#64)
      (CodeAtomLoaded decapsulateNeonAtom pl0 ∗ regsOwn rb ∗ R) post := by
  have hzBnd : (pl0.atomAddr zetasAtom.id).toNat + 256 ≤ 2 ^ 64 := hpl.zetas_bound
  ntt768_chunk_steps (chunk := 4, latch := false) to 0xc198
  rw [resolve_atom_248]
  exact Reaches.mono_pre (by sep_perm) hNext

private theorem step_reloc_c234 {onExit : ProcessOutcome → Prop} {pl0 : LinkPlacement}
    (hpl : Decaps768Placement pl0) (rb : MachineRegs)
    {R : SepProp} {post : BitVec 64 → SepProp}
    (hNext : Reaches onExit (pl0.atomAddr decapsulateNeonAtom.id + 0xc23c#64)
      (CodeAtomLoaded decapsulateNeonAtom pl0 ∗
        regsOwn { rb with x9 := pl0.atomAddr zetasAtom.id + 124#64 } ∗ R) post) :
    Reaches onExit (pl0.atomAddr decapsulateNeonAtom.id + 0xc234#64)
      (CodeAtomLoaded decapsulateNeonAtom pl0 ∗ regsOwn rb ∗ R) post := by
  have hzBnd : (pl0.atomAddr zetasAtom.id).toNat + 256 ≤ 2 ^ 64 := hpl.zetas_bound
  ntt768_chunk_steps (chunk := 4, latch := false) to 0xc23c
  rw [resolve_atom_124]
  exact Reaches.mono_pre (by sep_perm) hNext

private theorem step_pre_stage1_v {onExit : ProcessOutcome → Prop} {pl0 : LinkPlacement}
    (hpl : Decaps768Placement pl0) (rb0 : MachineRegs) {sp : BitVec 64} {dqA0 : Dfrac}
    {R : SepProp} {post : BitVec 64 → SepProp}
    (hrbSp : rb0.sp = sp) (hsp : sp.toNat % 16 = 0)
    (hNext : Reaches onExit (pl0.atomAddr decapsulateNeonAtom.id + 0xc1a8#64)
      (CodeAtomLoaded decapsulateNeonAtom pl0 ∗
        regsOwn (stage1Regs rb0 rb0 sp 0#64 (pl0.atomAddr zetasAtom.id + 248#64)) ∗
        ptsTo (sp + 0xa0#64) dqA0 libcrux_ml_kem_cst16_off3f0Atom.bytes ∗ R) post) :
    Reaches onExit (pl0.atomAddr decapsulateNeonAtom.id + 0xc17c#64)
      (CodeAtomLoaded decapsulateNeonAtom pl0 ∗
        regsOwn rb0 ∗
        ptsTo (sp + 0xa0#64) dqA0 libcrux_ml_kem_cst16_off3f0Atom.bytes ∗ R) post := by
  subst hrbSp
  have hb3f0 : libcrux_ml_kem_cst16_off3f0Atom.bytes = leBytes128 stage1Mask16 := rfl
  rw [hb3f0]
  refine with_subAtom_h (len := 0x14) (endOff := 0xc190) vPre1A_sub rfl fun plSub exitSub => ?_
  ntt768_chunk_steps (chunk := 8, latch := false) to 0x14
  refine exitSub _ _ (by sep_cancel; exact Entails.refl _) ?_
  refine Reaches.mono_pre (by sep_cancel; exact Entails.refl _) (step_reloc_c190 hpl _ ?_)
  refine with_subAtom_h (len := 0x10) (endOff := 0xc1a8) vPre1B_sub rfl fun plSub exitSub => ?_
  ntt768_chunk_steps (chunk := 8, latch := false) to 0x10
  refine exitSub _ _ (by sep_cancel; exact Entails.refl _) ?_
  rw [← hb3f0]
  refine align_regs (by sep_cancel; exact Entails.refl _) ?_ (by sep_cancel) hNext
  unfold stage1Regs
  have h10 : Add.add (rb0.sp + 0x5000#64) 0x160#64 = rb0.sp + 0x5160#64 := by
    change (rb0.sp + 0x5000#64) + 0x160#64 = _; rw [BitVec.add_assoc]; rfl
  rw [h10]
  rfl

private theorem step_inter_stage_v {onExit : ProcessOutcome → Prop} {pl0 : LinkPlacement}
    (hpl : Decaps768Placement pl0) (rb0 rbS1 : MachineRegs) {sp : BitVec 64} {dq90 : Dfrac}
    {R : SepProp} {post : BitVec 64 → SepProp}
    (hsp : sp.toNat % 16 = 0)
    (hNext : ∀ rbS1' : MachineRegs,
      Reaches onExit (pl0.atomAddr decapsulateNeonAtom.id + 0xc240#64)
        (CodeAtomLoaded decapsulateNeonAtom pl0 ∗
          regsOwn (stage2Regs
            { rb0 with
              x11 := 20159#64, x12 := 62209#64, x13 := 3329#64, x14 := rbS1.x14 }
            rbS1' sp 0#64 (pl0.atomAddr zetasAtom.id + 124#64)) ∗
          ptsTo (sp + 0x90#64) dq90 libcrux_ml_kem_cst16_off400Atom.bytes ∗ R) post) :
    Reaches onExit (pl0.atomAddr decapsulateNeonAtom.id + 0xc218#64)
      (CodeAtomLoaded decapsulateNeonAtom pl0 ∗
        regsOwn (stage1Regs rb0 rbS1 sp 0x200#64 (pl0.atomAddr zetasAtom.id + 120#64)) ∗
        ptsTo (sp + 0x90#64) dq90 libcrux_ml_kem_cst16_off400Atom.bytes ∗ R) post := by
  have hb400 : libcrux_ml_kem_cst16_off400Atom.bytes = leBytes128 stage2Mask7 := rfl
  rw [hb400]
  unfold stage1Regs
  refine with_subAtom_h (len := 0x1c) (endOff := 0xc234) vInterA_sub rfl fun plSub exitSub => ?_
  ntt768_chunk_steps (chunk := 8, latch := false) to 0x1c
  refine exitSub _ _ (by sep_cancel; exact Entails.refl _) ?_
  refine Reaches.mono_pre (by sep_cancel; exact Entails.refl _) (step_reloc_c234 hpl _ ?_)
  refine with_subAtom_h (len := 0x04) (endOff := 0xc240) vInterB_sub rfl fun plSub exitSub => ?_
  ntt768_chunk_steps (chunk := 8, latch := false) to 0x04
  refine exitSub _ _ (by sep_cancel; exact Entails.refl _) ?_
  rw [← hb400]
  refine align_regs (by sep_cancel; exact Entails.refl _) ?_ (by sep_cancel)
    (hNext
      { rbS1 with
        x11 := 20159#64,
        simd :=
          { rbS1.simd with
            v0 := dup8x16 62209#16, v1 := dup8x16 3329#16,
            v7 := stage2Mask7, v16 := stage1Mask16 } })
  unfold stage2Regs
  have h10 : Add.add (sp + 0x5000#64) 0x160#64 = sp + 0x5160#64 := by
    change (sp + 0x5000#64) + 0x160#64 = _; rw [BitVec.add_assoc]; rfl
  rw [h10]
  rfl

/-- Full `InvNTT(v')` hardware contract (`+0xc17c` -> `+0xdaf8`) on `Poly16`. -/
theorem step_invNtt_v {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    (hpl : Decaps768Placement pl) (rb0 : MachineRegs) {sp : BitVec 64} {dq90 dqA0 : Dfrac}
    (p0 : Poly16) {R : SepProp} {post : BitVec 64 → SepProp}
    (hrbSp : rb0.sp = sp) (hsp : sp.toNat % 16 = 0) (hp0 : p0.size = 256)
    (hNext : ∀ rbS' : MachineRegs,
      Reaches onExit (pl.atomAddr decapsulateNeonAtom.id + 0xdaf8#64)
        (Decaps768LoadedCtx pl ∗
          regsOwn (invNttVExitRegs rb0 rbS' sp) ∗
          ptsTo (sp + 0x90#64) dq90 libcrux_ml_kem_cst16_off400Atom.bytes ∗
          ptsTo (sp + 0xa0#64) dqA0 libcrux_ml_kem_cst16_off3f0Atom.bytes ∗
          ptsTo (sp + 0x8e0#64) .full (leBytes128 (dup8x16 20159#16)) ∗
          ptsToUninit (sp + 0x8f0#64) 64 ∗
          ptsTo (sp + 0x930#64) .full (leBytes128 (dup8x16 3329#16)) ∗
          ptsToUninit (sp + 0x940#64) 16 ∗
          ptsTo (sp + 0x5160#64) .full (poly16ToBytes (neonInvNttMontgomery16 p0)) ∗ R) post) :
    Reaches onExit (pl.atomAddr decapsulateNeonAtom.id + 0xc17c#64)
      (Decaps768LoadedCtx pl ∗
        regsOwn rb0 ∗
        ptsTo (sp + 0x90#64) dq90 libcrux_ml_kem_cst16_off400Atom.bytes ∗
        ptsTo (sp + 0xa0#64) dqA0 libcrux_ml_kem_cst16_off3f0Atom.bytes ∗
        invNttScratch7 sp ∗
        ptsTo (sp + 0x5160#64) .full (poly16ToBytes p0) ∗ R) post := by
  refine reaches_with_subCtx
    (subCtx := CodeAtomLoaded decapsulateNeonAtom pl ∗ RODataAtomLoaded zetasAtom pl)
    (by unfold Decaps768LoadedCtx Decaps768RodataCtx; sep_cancel) ?_
  refine Reaches.mono_pre (by sep_cancel; exact Entails.refl _) (step_pre_stage1_v hpl rb0 hrbSp hsp ?_)
  have hp0Bytes : poly16ToBytes p0 = vec32ToBytes (PolyVec128 p0) := rfl
  rw [hp0Bytes]
  refine Reaches.mono_pre (by sep_cancel; exact Entails.refl _)
    (step_stage1_v rb0 rb0 (PolyVec128 p0) fun rbS1 => ?_)
  refine Reaches.mono_pre (by sep_cancel; exact Entails.refl _)
    (step_inter_stage_v hpl rb0 rbS1 hsp fun rbS1' => ?_)
  let rbBase2 : MachineRegs :=
    { rb0 with
      x11 := 20159#64, x12 := 62209#64, x13 := 3329#64, x14 := rbS1.x14 }
  refine Reaches.mono_pre (by sep_cancel; exact Entails.refl _)
    (step_stage2_v rbBase2 rbS1' (hwStage1Vecs (PolyVec128 p0)) fun rbS2 => ?_)
  let v2 := hwStage2Vecs (hwStage1Vecs (PolyVec128 p0))
  let rbBase3 : MachineRegs :=
    { rbBase2 with
      x8 := 0x200#64, x9 := pl.atomAddr zetasAtom.id + 60#64,
      x10 := sp + 0x5160#64, x11 := rbS2.x11, pstate := rbS2.pstate, fpsr := rbS2.fpsr }
  let rbSimd3 : MachineRegs :=
    { rbS2 with
      simd := { rbS2.simd with v0 := dup8x16 62209#16, v1 := dup8x16 3329#16, v7 := stage2Mask7 } }
  have hrg3 : stage2Regs rbBase2 rbS2 sp 0x200#64 (pl.atomAddr zetasAtom.id + 60#64) =
      vHeadEntryRegs rbBase3 rbSimd3 sp := rfl
  rw [hrg3]
  have hentry :
      (invNttScratch7 sp ∗
        ptsTo (sp + 0x5160#64) .full (vec32ToBytes v2)) ⊢
      (scratchSlot (sp + 0x8e0#64) ∗ vHeadEntryStackS2 sp (Vec32.ofFn v2)) := by
    refine Entails.trans
      (Carbon.sepConj_mono (Entails.refl _) (poly5160Slots_of_ptsTo sp .full v2)) ?_
    unfold invNttScratch7 vHeadEntryStackS2 poly5160Slots Vec32.ofFn
    dsimp only
    sep_perm
  refine reaches_trans_pre (by sep_cancel; exact Entails.refl _) hentry
    (by sep_cancel; exact Entails.refl _)
    (step_vHead rbBase3 rbSimd3 v2 hsp fun rbS3 => ?_)
  let rbBase4 : MachineRegs :=
    { rbBase3 with
      x0 := sp + 0x5e00#64, x1 := sp + 0x5160#64, x2 := 0x200#64,
      x9 := 573#64, x19 := sp + 0x5e00#64, fpsr := rbS3.fpsr }
  have hrg4 : vHeadExitRegs rbBase3 rbS3 sp v2 = invNttBEntryRegs rbBase4 sp v2 rbS3.simd.v1 := rfl
  have hst4 : (scratchSlot (sp + 0x8e0#64) ∗ vHeadOutTail sp v2) = invNttBEntryStack sp v2 := rfl
  rw [hrg4]
  refine reaches_trans_pre (by sep_cancel; exact Entails.refl _) (Entails.of_eq hst4)
    (by sep_cancel; exact Entails.refl _)
    (step_invNttB_v rbBase4 v2 rbS3.simd.v1 hsp fun rbS4 => ?_)
  rw [hwInvNttTail_stage12_eq hp0]
  have hrg5 : invNttBExitRegs rbBase4 rbS4 sp =
      invNttVExitRegs rb0
        { rbS4 with x11 := rbS2.x11, x14 := rbS1.x14, pstate := rbS2.pstate }
        sp := rfl
  rw [hrg5]
  refine Reaches.mono_pre (by sep_cancel; exact Entails.refl _) (scratches4_to_uninit64 ?_)
  refine reaches_forget_scratchSlot (addr := sp + 0x940#64) (by sep_cancel; exact Entails.refl _) ?_
  have hpOut : vec32ToBytes (PolyVec128 (neonInvNttMontgomery16 p0)) =
      poly16ToBytes (neonInvNttMontgomery16 p0) := rfl
  rw [hpOut]
  exact Reaches.mono_pre (by sep_cancel) (hNext _)

end LibsignalBinary.Proofs.Crypto.MlKem.Decaps768InvNttV
