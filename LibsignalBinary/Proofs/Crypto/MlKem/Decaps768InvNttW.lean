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
public import LibsignalBinary.Proofs.Crypto.MlKem.Decaps768InvNttWHead -- proof-setup: allow-public-import
public meta import LibsignalBinary.Proofs.Crypto.MlKem.Ntt768Step -- proof-setup: allow-public-import
public meta import LibsignalBinary.Proofs.Crypto.MlKem.Decaps768FastStep -- proof-setup: allow-public-import
import GeneratedLean.CryptoAtoms
import LibsignalBinary.Proofs.Crypto.MlKem.Ntt768Step
import LibsignalBinary.Proofs.Crypto.MlKem.Decaps768FastStep

/-!
# Full `InvNTT(w)` Hardware Block `[0x1e54 .. 0x37e4]` (`Decaps768InvNttW`)

Assembles pre-Stage-1 setup (`+0x1e54..+0x1e84`), `step_stage1_w` (`+0x1e84..+0x1ef4`),
inter-Stage setup (`+0x1ef4..+0x1f28`), `step_stage2_w` (`+0x1f28..+0x1f80`), `step_wHead`
(`+0x1f80..+0x29a4`), and `step_invNttB_w` (`+0x29a4..+0x37e4`) into a clean `Poly16`-level
`neonInvNttMontgomery16` contract (`LibsignalBinary`).
-/

set_option autoImplicit false
set_option maxHeartbeats 400000
set_option maxRecDepth 500000

public section

namespace LibsignalBinary.Proofs.Crypto.MlKem.Decaps768InvNttW

open Arm64 (leBytes64 leBytes128)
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
  decapsulateNeonAtom zetasAtom decapsRodata16Ids Decaps768Placement Decaps768LoadedCtx
  Decaps768RodataCtx Decaps768RodataMisc16Ctx reaches_with_subCtx
  reaches_forget_scratchSlot vec32ToBytes poly16ToBytes uninitSlots ptsToUninit_eq_uninitSlots
)
open LibsignalBinary.Proofs.Crypto.MlKem.Decaps768InvNttPure (Vec32)
open LibsignalBinary.Proofs.Crypto.MlKem.Decaps768InvNttB (
  poly5160Slots poly5160Slots_of_ptsTo
  invNttBEntryRegs invNttBExitRegs invNttBEntryStack step_invNttB_w
)
open LibsignalBinary.Proofs.Crypto.MlKem.Decaps768InvNttLoops (
  hwStage1Vecs hwStage2Vecs hwInvNttTail_stage12_eq
  stage1Mask16 stage1Regs step_stage1_w stage2Mask7 stage2Regs step_stage2_w
)
open LibsignalBinary.Proofs.Crypto.MlKem.Decaps768InvNttWHead (
  wHeadEntryRegs wHeadEntryStackS2 wHeadExitRegs wHeadOutTail step_wHead
)

private theorem parent_len : decapsulateNeonAtom.bytes.length = 56724 := rfl

private theorem rodata16_align_bound {pl : LinkPlacement} (hpl : Decaps768Placement pl)
    (id : AtomId) (hmem : id ∈ decapsRodata16Ids := by decide) :
    (pl.atomAddr id).toNat % 16 = 0 ∧ (pl.atomAddr id).toNat + 16 ≤ 2 ^ 64 :=
  of_decide_eq_true (List.all_eq_true.mp hpl.rodata16_ok id hmem)

private theorem drop_discarded {onExit : ProcessOutcome → Prop} {pc a : BitVec 64}
    {bs : List (BitVec 8)} {P R : SepProp} {post : BitVec 64 → SepProp}
    (hpull : P ⊢ ptsTo a .discarded bs ∗ R)
    (hcont : Reaches onExit pc R post) :
    Reaches onExit pc P post :=
  Reaches.mono_pre (Entails.trans hpull (Carbon.sepConj_elim_right _ R)) hcont

private theorem roData_off3f0 (pl0 : LinkPlacement) :
    RODataAtomLoaded libcrux_ml_kem_cst16_off3f0Atom pl0 ⊢
      RODataAtomLoaded libcrux_ml_kem_cst16_off3f0Atom pl0 ∗
        ptsTo (pl0.atomAddr libcrux_ml_kem_cst16_off3f0Atom.id) .discarded (leBytes128 stage1Mask16) := by
  conv => lhs; rw [Carbon.pers_dup (RODataAtomLoaded libcrux_ml_kem_cst16_off3f0Atom pl0)]
  have hex := Carbon.ObjLink.roDataAtomLoaded_extract_slice
    (atom := libcrux_ml_kem_cst16_off3f0Atom) (pl := pl0) (off := 0) (len := 16) (by decide) rfl rfl
  have h0 : pl0.atomAddr libcrux_ml_kem_cst16_off3f0Atom.id + BitVec.ofNat 64 0 =
      pl0.atomAddr libcrux_ml_kem_cst16_off3f0Atom.id := BitVec.add_zero _
  have hs : (libcrux_ml_kem_cst16_off3f0Atom.bytes.drop 0).take 16 =
      leBytes128 stage1Mask16 := rfl
  rw [h0, hs] at hex
  exact Carbon.sepConj_mono_right _ hex

private theorem roData_off400 (pl0 : LinkPlacement) :
    RODataAtomLoaded libcrux_ml_kem_cst16_off400Atom pl0 ⊢
      RODataAtomLoaded libcrux_ml_kem_cst16_off400Atom pl0 ∗
        ptsTo (pl0.atomAddr libcrux_ml_kem_cst16_off400Atom.id) .discarded (leBytes128 stage2Mask7) := by
  conv => lhs; rw [Carbon.pers_dup (RODataAtomLoaded libcrux_ml_kem_cst16_off400Atom pl0)]
  have hex := Carbon.ObjLink.roDataAtomLoaded_extract_slice
    (atom := libcrux_ml_kem_cst16_off400Atom) (pl := pl0) (off := 0) (len := 16) (by decide) rfl rfl
  have h0 : pl0.atomAddr libcrux_ml_kem_cst16_off400Atom.id + BitVec.ofNat 64 0 =
      pl0.atomAddr libcrux_ml_kem_cst16_off400Atom.id := BitVec.add_zero _
  have hs : (libcrux_ml_kem_cst16_off400Atom.bytes.drop 0).take 16 =
      leBytes128 stage2Mask7 := rfl
  rw [h0, hs] at hex
  exact Carbon.sepConj_mono_right _ hex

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


@[expose] def invNttWExitRegs (rb0 rbS : MachineRegs) (sp x23Val : BitVec 64) : MachineRegs :=
  { rb0 with
    sp := sp
    x0 := sp + 0x2ed0#64
    x1 := sp + 0x5160#64
    x2 := 0x200#64
    x8 := 64778#64
    x9 := 573#64
    x10 := sp + 0x5160#64
    x11 := rbS.x11
    x12 := 62209#64
    x13 := 3329#64
    x14 := rbS.x14
    x19 := sp + 0x2ed0#64
    x23 := x23Val
    pstate := rbS.pstate
    fpsr := rbS.fpsr
    simd := rbS.simd }

private def wPre1TailBytes : List (BitVec 8) :=
  slice_atom_bytes% rINvNtNtNtCsfhQiQHXAZCx_14libcrux_ml_kem7ind_cca11incremental4neon26decapsulate_compressed_keyKj3_Kj480_Kj960_KB1z_Kj4a0_Kj440_KB1z_Kj3c0_Kj80_Kja_Kj4_Kj140_Kj2_KB2d_KB2w_KB2d_Kj460_EB8Atom 0x1e6c 0x18

private def wInter1Bytes : List (BitVec 8) :=
  slice_atom_bytes% rINvNtNtNtCsfhQiQHXAZCx_14libcrux_ml_kem7ind_cca11incremental4neon26decapsulate_compressed_keyKj3_Kj480_Kj960_KB1z_Kj4a0_Kj440_KB1z_Kj3c0_Kj80_Kja_Kj4_Kj140_Kj2_KB2d_KB2w_KB2d_Kj460_EB8Atom 0x1ef4 0x08

private def wInter3Bytes : List (BitVec 8) :=
  slice_atom_bytes% rINvNtNtNtCsfhQiQHXAZCx_14libcrux_ml_kem7ind_cca11incremental4neon26decapsulate_compressed_keyKj3_Kj480_Kj960_KB1z_Kj4a0_Kj440_KB1z_Kj3c0_Kj80_Kja_Kj4_Kj140_Kj2_KB2d_KB2w_KB2d_Kj460_EB8Atom 0x1f0c 0x0c

private def wInter4Bytes : List (BitVec 8) :=
  slice_atom_bytes% rINvNtNtNtCsfhQiQHXAZCx_14libcrux_ml_kem7ind_cca11incremental4neon26decapsulate_compressed_keyKj3_Kj480_Kj960_KB1z_Kj4a0_Kj440_KB1z_Kj3c0_Kj80_Kja_Kj4_Kj140_Kj2_KB2d_KB2w_KB2d_Kj460_EB8Atom 0x1f20 0x08

private theorem wPre1Tail_sub {pl0 : LinkPlacement} :
    CodeAtomLoaded decapsulateNeonAtom pl0 ⊢
      CodeAtomLoaded (subAtom 305 wPre1TailBytes)
        (shiftPl pl0 (pl0.atomAddr decapsulateNeonAtom.id + BitVec.ofNat 64 0x1e6c)) :=
  codeAtomLoaded_subslice_noRelocs (len := 0x18) rfl (by decide) (by decide) (by decide)
    (by rw [parent_len]; omega) (by decide)

private theorem wInter1_sub {pl0 : LinkPlacement} :
    CodeAtomLoaded decapsulateNeonAtom pl0 ⊢
      CodeAtomLoaded (subAtom 309 wInter1Bytes)
        (shiftPl pl0 (pl0.atomAddr decapsulateNeonAtom.id + BitVec.ofNat 64 0x1ef4)) :=
  codeAtomLoaded_subslice_noRelocs (len := 0x08) rfl (by decide) (by decide) (by decide)
    (by rw [parent_len]; omega) (by decide)

private theorem wInter3_sub {pl0 : LinkPlacement} :
    CodeAtomLoaded decapsulateNeonAtom pl0 ⊢
      CodeAtomLoaded (subAtom 319 wInter3Bytes)
        (shiftPl pl0 (pl0.atomAddr decapsulateNeonAtom.id + BitVec.ofNat 64 0x1f0c)) :=
  codeAtomLoaded_subslice_noRelocs (len := 0x0c) rfl (by decide) (by decide) (by decide)
    (by rw [parent_len]; omega) (by decide)

private theorem wInter4_sub {pl0 : LinkPlacement} :
    CodeAtomLoaded decapsulateNeonAtom pl0 ⊢
      CodeAtomLoaded (subAtom 320 wInter4Bytes)
        (shiftPl pl0 (pl0.atomAddr decapsulateNeonAtom.id + BitVec.ofNat 64 0x1f20)) :=
  codeAtomLoaded_subslice_noRelocs (len := 0x08) rfl (by decide) (by decide) (by decide)
    (by rw [parent_len]; omega) (by decide)

private theorem step_reloc_1e54 {onExit : ProcessOutcome → Prop} {pl0 : LinkPlacement}
    (hpl : Decaps768Placement pl0) (rb : MachineRegs) {R : SepProp} {post : BitVec 64 → SepProp}
    (hNext : ∀ x11' : BitVec 64,
      Reaches onExit (pl0.atomAddr decapsulateNeonAtom.id + 0x1e64#64)
        (CodeAtomLoaded decapsulateNeonAtom pl0 ∗
          RODataAtomLoaded libcrux_ml_kem_cst16_off3f0Atom pl0 ∗
          regsOwn { rb with
            x8 := 0#64,
            x10 := rb.sp + 0x5000#64,
            x11 := x11',
            simd := { rb.simd with v16 := stage1Mask16 } } ∗ R) post) :
    Reaches onExit (pl0.atomAddr decapsulateNeonAtom.id + 0x1e54#64)
      (CodeAtomLoaded decapsulateNeonAtom pl0 ∗
        RODataAtomLoaded libcrux_ml_kem_cst16_off3f0Atom pl0 ∗
        regsOwn rb ∗ R) post := by
  have ⟨hal3f0, hbnd3f0⟩ := rodata16_align_bound hpl libcrux_ml_kem_cst16_off3f0Atom.id
  have hro := roData_off3f0 pl0
  refine Reaches.mono_pre
    (Carbon.sepConj_mono (Entails.refl _) (Carbon.sepConj_mono hro (Entails.refl _))) ?_
  ntt768_chunk_steps (chunk := 4, latch := false) to 0x1e64
  refine drop_discarded (a := pl0.atomAddr libcrux_ml_kem_cst16_off3f0Atom.id)
    (by sep_cancel; exact Entails.refl _) ?_
  exact Reaches.mono_pre (by sep_perm)
    (hNext (Arm64.Obj.pageOf (pl0.atomAddr libcrux_ml_kem_cst16_off3f0Atom.id)))

private theorem step_reloc_1e64 {onExit : ProcessOutcome → Prop} {pl0 : LinkPlacement}
    (hpl : Decaps768Placement pl0) (rb : MachineRegs) {R : SepProp} {post : BitVec 64 → SepProp}
    (hNext : Reaches onExit (pl0.atomAddr decapsulateNeonAtom.id + 0x1e6c#64)
      (CodeAtomLoaded decapsulateNeonAtom pl0 ∗
        regsOwn { rb with x9 := pl0.atomAddr zetasAtom.id + 248#64 } ∗ R) post) :
    Reaches onExit (pl0.atomAddr decapsulateNeonAtom.id + 0x1e64#64)
      (CodeAtomLoaded decapsulateNeonAtom pl0 ∗ regsOwn rb ∗ R) post := by
  have hzBnd : (pl0.atomAddr zetasAtom.id).toNat + 256 ≤ 2 ^ 64 := hpl.zetas_bound
  ntt768_chunk_steps (chunk := 4, latch := false) to 0x1e6c
  rw [resolve_atom_248]
  exact Reaches.mono_pre (by sep_perm) hNext

private theorem step_pre_stage1_w {onExit : ProcessOutcome → Prop} {pl0 : LinkPlacement}
    (hpl : Decaps768Placement pl0) (rb0 : MachineRegs) {sp : BitVec 64}
    {R : SepProp} {post : BitVec 64 → SepProp}
    (hrbSp : rb0.sp = sp)
    (hNext : Reaches onExit (pl0.atomAddr decapsulateNeonAtom.id + 0x1e84#64)
      (CodeAtomLoaded decapsulateNeonAtom pl0 ∗
        RODataAtomLoaded libcrux_ml_kem_cst16_off3f0Atom pl0 ∗
        regsOwn (stage1Regs rb0 rb0 sp 0#64 (pl0.atomAddr zetasAtom.id + 248#64)) ∗ R) post) :
    Reaches onExit (pl0.atomAddr decapsulateNeonAtom.id + 0x1e54#64)
      (CodeAtomLoaded decapsulateNeonAtom pl0 ∗
        RODataAtomLoaded libcrux_ml_kem_cst16_off3f0Atom pl0 ∗
        regsOwn rb0 ∗ R) post := by
  subst hrbSp
  refine Reaches.mono_pre (by sep_cancel; exact Entails.refl _) (step_reloc_1e54 hpl rb0 fun x11' => ?_)
  refine Reaches.mono_pre (by sep_cancel; exact Entails.refl _) (step_reloc_1e64 hpl _ ?_)
  refine Reaches.mono_pre (by sep_cancel; exact Entails.refl _)
    (with_subAtom_h (len := 0x18) (endOff := 0x1e84) wPre1Tail_sub rfl fun plSub exitSub => ?_)
  ntt768_chunk_steps (chunk := 8, latch := false) to 0x18
  refine exitSub _ _ (by sep_cancel; exact Entails.refl _) ?_
  refine align_regs (by sep_cancel; exact Entails.refl _) ?_ (by sep_cancel) hNext
  unfold stage1Regs
  have h10 : Add.add (rb0.sp + 0x5000#64) 0x160#64 = rb0.sp + 0x5160#64 := by
    change (rb0.sp + 0x5000#64) + 0x160#64 = _; rw [BitVec.add_assoc]; rfl
  rw [h10]
  rfl

private theorem step_reloc_1efc {onExit : ProcessOutcome → Prop} {pl0 : LinkPlacement}
    (hpl : Decaps768Placement pl0) (rb : MachineRegs) {R : SepProp} {post : BitVec 64 → SepProp}
    (hx9 : rb.x9 = 62209#64) (hx10 : rb.x10 = 3329#64)
    (hNext : ∀ x11' : BitVec 64,
      Reaches onExit (pl0.atomAddr decapsulateNeonAtom.id + 0x1f0c#64)
        (CodeAtomLoaded decapsulateNeonAtom pl0 ∗
          RODataAtomLoaded libcrux_ml_kem_cst16_off400Atom pl0 ∗
          regsOwn { rb with
            x11 := x11',
            simd := { rb.simd with
              v0 := dup8x16 62209#16,
              v1 := dup8x16 3329#16,
              v7 := stage2Mask7 } } ∗ R) post) :
    Reaches onExit (pl0.atomAddr decapsulateNeonAtom.id + 0x1efc#64)
      (CodeAtomLoaded decapsulateNeonAtom pl0 ∗
        RODataAtomLoaded libcrux_ml_kem_cst16_off400Atom pl0 ∗
        regsOwn rb ∗ R) post := by
  have ⟨hal400, hbnd400⟩ := rodata16_align_bound hpl libcrux_ml_kem_cst16_off400Atom.id
  have hro := roData_off400 pl0
  refine Reaches.mono_pre
    (Carbon.sepConj_mono (Entails.refl _) (Carbon.sepConj_mono hro (Entails.refl _))) ?_
  rw [show rb = { rb with x9 := 62209#64, x10 := 3329#64 }
    by cases rb; subst hx9 hx10; rfl]
  ntt768_chunk_steps (chunk := 4, latch := false) to 0x1f0c
  refine drop_discarded (a := pl0.atomAddr libcrux_ml_kem_cst16_off400Atom.id)
    (by sep_cancel; exact Entails.refl _) ?_
  refine align_regs (by sep_cancel; exact Entails.refl _) ?_ (by sep_cancel)
    (hNext (Arm64.Obj.pageOf (pl0.atomAddr libcrux_ml_kem_cst16_off400Atom.id)))
  cases rb; subst hx9 hx10; rfl

private theorem step_reloc_1f18 {onExit : ProcessOutcome → Prop} {pl0 : LinkPlacement}
    (hpl : Decaps768Placement pl0) (rb : MachineRegs) {R : SepProp} {post : BitVec 64 → SepProp}
    (hNext : Reaches onExit (pl0.atomAddr decapsulateNeonAtom.id + 0x1f20#64)
      (CodeAtomLoaded decapsulateNeonAtom pl0 ∗
        regsOwn { rb with x9 := pl0.atomAddr zetasAtom.id + 124#64 } ∗ R) post) :
    Reaches onExit (pl0.atomAddr decapsulateNeonAtom.id + 0x1f18#64)
      (CodeAtomLoaded decapsulateNeonAtom pl0 ∗ regsOwn rb ∗ R) post := by
  have hzBnd : (pl0.atomAddr zetasAtom.id).toNat + 256 ≤ 2 ^ 64 := hpl.zetas_bound
  ntt768_chunk_steps (chunk := 4, latch := false) to 0x1f20
  rw [resolve_atom_124]
  exact Reaches.mono_pre (by sep_perm) hNext

private theorem step_inter_stage_w {onExit : ProcessOutcome → Prop} {pl0 : LinkPlacement}
    (hpl : Decaps768Placement pl0) (rb0 rbS1 : MachineRegs) {sp x23Val : BitVec 64} {dq810 : Dfrac}
    {R : SepProp} {post : BitVec 64 → SepProp}
    (hsp : sp.toNat % 16 = 0)
    (hNext : ∀ rbS1' : MachineRegs,
      Reaches onExit (pl0.atomAddr decapsulateNeonAtom.id + 0x1f28#64)
        (CodeAtomLoaded decapsulateNeonAtom pl0 ∗
          RODataAtomLoaded libcrux_ml_kem_cst16_off400Atom pl0 ∗
          regsOwn (stage2Regs
            { rb0 with
              x12 := 62209#64, x13 := 3329#64, x14 := rbS1.x14, x23 := x23Val }
            rbS1' sp 0#64 (pl0.atomAddr zetasAtom.id + 124#64)) ∗
          ptsTo (sp + 0xa0#64) .full libcrux_ml_kem_cst16_off3f0Atom.bytes ∗
          ptsTo (sp + 0x810#64) dq810 (leBytes64 x23Val) ∗ R) post) :
    Reaches onExit (pl0.atomAddr decapsulateNeonAtom.id + 0x1ef4#64)
      (CodeAtomLoaded decapsulateNeonAtom pl0 ∗
        RODataAtomLoaded libcrux_ml_kem_cst16_off400Atom pl0 ∗
        regsOwn (stage1Regs rb0 rbS1 sp 0x200#64 (pl0.atomAddr zetasAtom.id + 120#64)) ∗
        ptsToUninit (sp + 0xa0#64) 16 ∗
        ptsTo (sp + 0x810#64) dq810 (leBytes64 x23Val) ∗ R) post := by
  unfold stage1Regs
  refine Reaches.mono_pre (by sep_cancel; exact Entails.refl _)
    (with_subAtom_h (len := 0x08) (endOff := 0x1efc) wInter1_sub rfl fun plSub exitSub => ?_)
  ntt768_chunk_steps (chunk := 8, latch := false) to 0x08
  refine exitSub _ _ (by sep_cancel; exact Entails.refl _) ?_
  refine Reaches.mono_pre (by sep_cancel; exact Entails.refl _) (step_reloc_1efc hpl _ rfl rfl fun x11' => ?_)
  refine Reaches.mono_pre (by sep_cancel; exact Entails.refl _)
    (with_subAtom_h (len := 0x0c) (endOff := 0x1f18) wInter3_sub rfl fun plSub exitSub => ?_)
  ntt768_chunk_steps (chunk := 8, latch := false) to 0x0c
  refine exitSub _ _ (by sep_cancel; exact Entails.refl _) ?_
  refine Reaches.mono_pre (by sep_cancel; exact Entails.refl _) (step_reloc_1f18 hpl _ ?_)
  refine with_subAtom_h (len := 0x08) (endOff := 0x1f28) wInter4_sub rfl fun plSub exitSub => ?_
  ntt768_chunk_steps (chunk := 8, latch := false) to 0x08
  refine exitSub _ _ (by sep_cancel; exact Entails.refl _) ?_
  have hb3f0 : leBytes128 stage1Mask16 = libcrux_ml_kem_cst16_off3f0Atom.bytes := rfl
  rw [hb3f0]
  refine align_regs (by sep_cancel; exact Entails.refl _) ?_ (by sep_cancel)
    (hNext
      { rbS1 with
        x11 := x11',
        simd :=
          { rbS1.simd with
            v0 := dup8x16 62209#16, v1 := dup8x16 3329#16,
            v7 := stage2Mask7, v16 := stage1Mask16 } })
  unfold stage2Regs
  have h10 : Add.add (sp + 0x5000#64) 0x160#64 = sp + 0x5160#64 := by
    change (sp + 0x5000#64) + 0x160#64 = _; rw [BitVec.add_assoc]; rfl
  rw [h10]

/-- Full `InvNTT(w)` hardware contract (`+0x1e54` -> `+0x37e4`) on `Poly16`. -/
theorem step_invNtt_w {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    (hpl : Decaps768Placement pl) (rb0 : MachineRegs) {sp x23Val : BitVec 64} {dq810 : Dfrac}
    (p0 : Poly16) {R : SepProp} {post : BitVec 64 → SepProp}
    (hrbSp : rb0.sp = sp) (hsp : sp.toNat % 16 = 0) (hp0 : p0.size = 256)
    (hNext : ∀ rbS' : MachineRegs,
      Reaches onExit (pl.atomAddr decapsulateNeonAtom.id + 0x37e4#64)
        (Decaps768LoadedCtx pl ∗
          regsOwn (invNttWExitRegs rb0 rbS' sp x23Val) ∗
          ptsTo (sp + 0x90#64) .full libcrux_ml_kem_cst16_off400Atom.bytes ∗
          ptsTo (sp + 0xa0#64) .full libcrux_ml_kem_cst16_off3f0Atom.bytes ∗
          ptsTo (sp + 0x810#64) dq810 (leBytes64 x23Val) ∗
          ptsTo (sp + 0x8e0#64) .full (leBytes128 (dup8x16 20159#16)) ∗
          ptsToUninit (sp + 0x8f0#64) 64 ∗
          ptsTo (sp + 0x930#64) .full (leBytes128 (dup8x16 3329#16)) ∗
          ptsToUninit (sp + 0x940#64) 16 ∗
          ptsTo (sp + 0x5160#64) .full (poly16ToBytes (neonInvNttMontgomery16 p0)) ∗ R) post) :
    Reaches onExit (pl.atomAddr decapsulateNeonAtom.id + 0x1e54#64)
      (Decaps768LoadedCtx pl ∗
        regsOwn rb0 ∗
        ptsToUninit (sp + 0x90#64) 16 ∗
        ptsToUninit (sp + 0xa0#64) 16 ∗
        ptsTo (sp + 0x810#64) dq810 (leBytes64 x23Val) ∗
        invNttScratch7 sp ∗
        ptsTo (sp + 0x5160#64) .full (poly16ToBytes p0) ∗ R) post := by
  refine reaches_with_subCtx
    (subCtx := CodeAtomLoaded decapsulateNeonAtom pl ∗
      RODataAtomLoaded zetasAtom pl ∗
      RODataAtomLoaded libcrux_ml_kem_cst16_off3f0Atom pl ∗
      RODataAtomLoaded libcrux_ml_kem_cst16_off400Atom pl)
    (by unfold Decaps768LoadedCtx Decaps768RodataCtx Decaps768RodataMisc16Ctx; sep_cancel) ?_
  refine Reaches.mono_pre (by sep_cancel; exact Entails.refl _) (step_pre_stage1_w hpl rb0 hrbSp ?_)
  have hp0Bytes : poly16ToBytes p0 = vec32ToBytes (PolyVec128 p0) := rfl
  rw [hp0Bytes]
  refine Reaches.mono_pre (by sep_cancel; exact Entails.refl _)
    (step_stage1_w rb0 rb0 (PolyVec128 p0) fun rbS1 => ?_)
  refine Reaches.mono_pre (by sep_cancel; exact Entails.refl _)
    (step_inter_stage_w hpl rb0 rbS1 hsp fun rbS1' => ?_)
  let rbBase2 : MachineRegs :=
    { rb0 with
      x12 := 62209#64, x13 := 3329#64, x14 := rbS1.x14, x23 := x23Val }
  refine Reaches.mono_pre (by sep_cancel; exact Entails.refl _)
    (step_stage2_w rbBase2 rbS1' (hwStage1Vecs (PolyVec128 p0)) fun rbS2 => ?_)
  let v2 := hwStage2Vecs (hwStage1Vecs (PolyVec128 p0))
  let rbBase3 : MachineRegs :=
    { rbBase2 with
      x8 := 0x200#64, x9 := pl.atomAddr zetasAtom.id + 60#64,
      x10 := sp + 0x5160#64, x11 := rbS2.x11, pstate := rbS2.pstate, fpsr := rbS2.fpsr }
  let rbSimd3 : MachineRegs :=
    { rbS2 with
      simd := { rbS2.simd with v0 := dup8x16 62209#16, v1 := dup8x16 3329#16 } }
  have hrg3 : stage2Regs rbBase2 rbS2 sp 0x200#64 (pl.atomAddr zetasAtom.id + 60#64) =
      wHeadEntryRegs rbBase3 rbSimd3 sp := rfl
  rw [hrg3]
  have hentry :
      (ptsToUninit (sp + 0x90#64) 16 ∗
        invNttScratch7 sp ∗
        ptsTo (sp + 0x5160#64) .full (vec32ToBytes v2)) ⊢
      (scratchSlot (sp + 0x8e0#64) ∗ wHeadEntryStackS2 sp (Vec32.ofFn v2)) := by
    refine Entails.trans
      (Carbon.sepConj_mono (Entails.refl _)
        (Carbon.sepConj_mono (Entails.refl _) (poly5160Slots_of_ptsTo sp .full v2))) ?_
    unfold invNttScratch7 wHeadEntryStackS2 poly5160Slots Vec32.ofFn
    dsimp only
    sep_perm
  refine reaches_trans_pre (by sep_cancel; exact Entails.refl _) hentry
    (by sep_cancel; exact Entails.refl _)
    (step_wHead rbBase3 rbSimd3 v2 hsp fun rbS3 => ?_)
  let rbBase4 : MachineRegs :=
    { rbBase3 with
      x0 := sp + 0x2ed0#64, x1 := sp + 0x5160#64, x2 := 0x200#64,
      x9 := 573#64, x19 := sp + 0x2ed0#64, fpsr := rbS3.fpsr }
  have hrg4 : wHeadExitRegs rbBase3 rbS3 sp v2 = invNttBEntryRegs rbBase4 sp v2 rbS3.simd.v1 := rfl
  have hst4 : (scratchSlot (sp + 0x8e0#64) ∗ wHeadOutTail sp v2) = invNttBEntryStack sp v2 := rfl
  rw [hrg4]
  refine reaches_trans_pre (by sep_cancel; exact Entails.refl _) (Entails.of_eq hst4)
    (by sep_cancel; exact Entails.refl _)
    (step_invNttB_w rbBase4 v2 rbS3.simd.v1 hsp fun rbS4 => ?_)
  rw [hwInvNttTail_stage12_eq hp0]
  have hrg5 : invNttBExitRegs rbBase4 rbS4 sp =
      invNttWExitRegs rb0
        { rbS4 with x11 := rbS2.x11, x14 := rbS1.x14, pstate := rbS2.pstate }
        sp x23Val := rfl
  rw [hrg5]
  refine Reaches.mono_pre (by sep_cancel; exact Entails.refl _) (scratches4_to_uninit64 ?_)
  refine reaches_forget_scratchSlot (addr := sp + 0x940#64) (by sep_cancel; exact Entails.refl _) ?_
  have hpOut : vec32ToBytes (PolyVec128 (neonInvNttMontgomery16 p0)) =
      poly16ToBytes (neonInvNttMontgomery16 p0) := rfl
  rw [hpOut]
  exact Reaches.mono_pre (by sep_cancel) (hNext _)

end LibsignalBinary.Proofs.Crypto.MlKem.Decaps768InvNttW
