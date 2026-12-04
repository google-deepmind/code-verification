/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import ProofLib
public import VerifiedLibraries.Mallocng
public import VerifiedLibraries.MuslRust
public import VerifiedLibraries.RustStd
public import LibsignalBinary.Specifications.LibsignalSpqrV1.Poly
public import LibsignalBinary.Proofs.Spqr.Defs -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Spqr.PolyBase -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Spqr.PolyDropBase -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Spqr.PolyCodecFromPbBase -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Spqr.PolyCodecEncFromPbLoop -- proof-setup: allow-public-import
public import GeneratedLean.SpqrAtoms -- proof-setup: allow-public-import

/-!
# SPQR v1.6.0 `PolyEncoder::from_pb` 16-`Poly` Allocator (`PolyCodecEncFromPbAlloc`)

Proves `enc_polys_alloc16`: the 16-way `Poly::with_capacity(1)` allocation (`0x22c..0x3a8`) and
`.rodata.cst16+0x180` SIMD header initialization (`0x3ac..0x468 -> 0x490`) for
`PolyEncoder::from_pb` (`polyEncoderFromPbAtom`).
-/

set_option autoImplicit false

public section

namespace LibsignalBinary.Proofs.Spqr.PolyCodecEncFromPbAlloc

open Arm64
open Arm64.Process (ProcessOutcome)
open Carbon (
  SepProp SepPersistent Entails MachineRegs CalleeSavedPreserved
  emp ptsTo ptsToU64 ptsToUninit regsOwn StackBelow Reaches
  sepConj_assoc sepConj_emp emp_sepConj sepConj_mono sepConj_mono_right
  sepExists_intro pure_sepConj_intro_left sepConj_elim_right
  bupd_intro bupd_mono bupd_sepConj
  ptsTo_append ptsTo_uninit_of_full ptsToUninit_add
)
open Carbon.ObjLink (LinkPlacement CodeAtomLoaded RODataAtomLoaded)
open LibsignalBinary.Proofs.Common.AllocIfaceDefs (
  unifiedRdlAllocSpec_frameX16 unifiedRdlAllocSpec_frameX30
)
open LibsignalBinary.Proofs.Spqr.Defs (
  SpqrFlatVecOwn PolyOwn PolySliceOwn reaches_pull_pure_4
)
open LibsignalBinary.Proofs.Spqr.PolyBase (
  polyEncoderFromPbAtom gf16ListLeBytes_nil
)
open LibsignalBinary.Proofs.Spqr.PolyDropBase (bupd_rest)
open LibsignalBinary.Proofs.Spqr.PolyCodecFromPbBase (
  SpqrPolyFromPbPlacement SpqrFromPbDeps reaches_with_cst16_off180
  mono_rest add_ofNat_bound bv_add_ofNat_add
  SimdCalleeSaved simdCalleeSaved_eq simdCalleeSaved_trans simdCalleeSaved_of_cs
)
open LibsignalBinary.Proofs.Spqr.PolyCodecEncFromPbLoop (UninitSizes uninit_to_sizes)
open LibsignalBinary.Generated.Spqr (cst16_off180Atom)

attribute [local simp] unifiedRdlAllocSpec_frameX16 unifiedRdlAllocSpec_frameX30

/-! ## 16-Way `Poly::with_capacity(1)` Allocation & `.rodata` Initialization (`0x22c..0x490`) -/

/-- Freshly allocated 2-byte `GF16` buffer witness (`p ≠ 0, p % 16 = 0, p + 2 ≤ 2^64`). -/
@[expose] def Cap1Buf (block : BitVec 64 → Nat → SepProp) (p : BitVec 64) : SepProp :=
  ⌜p ≠ 0#64 ∧ p.toNat % 16 = 0 ∧ p.toNat + 2 ≤ 2 ^ 64⌝ ∗ ptsToUninit p 2 ∗ block p 2

private def Cap1Poly (block : BitVec 64 → Nat → SepProp) (slot : BitVec 64) : SepProp :=
  PolyOwn block slot .full { coefficients := [] }

private theorem fold_cap1_poly (block : BitVec 64 → Nat → SepProp) (slot p : BitVec 64)
    (hslot : slot.toNat + 24 ≤ 2 ^ 64) :
    (ptsTo slot .full (leBytes64 1#64) ∗ ptsTo (slot + 8#64) .full (leBytes64 p) ∗
      ptsTo (slot + 16#64) .full (leBytes64 0#64) ∗ Cap1Buf block p) ⊢
      Cap1Poly block slot := by
  unfold Cap1Buf Cap1Poly PolyOwn SpqrFlatVecOwn; rw [gf16ListLeBytes_nil]
  refine Entails.trans (by
    sep_perm : _ ⊢ ⌜p ≠ 0#64 ∧ p.toNat % 16 = 0 ∧ p.toNat + 2 ≤ 2 ^ 64⌝ ∗
      (ptsTo slot .full (leBytes64 1#64) ∗ ptsTo (slot + 8#64) .full (leBytes64 p) ∗
        ptsTo (slot + 16#64) .full (leBytes64 0#64) ∗ ptsToUninit p 2 ∗ block p 2)) ?_
  apply Carbon.pure_sepConj_elim_left; rintro ⟨hp_ne, hp_al, hp_bnd⟩
  refine Entails.trans ?_ (sepExists_intro _ 1)
  refine Entails.trans ?_ (sepExists_intro _ p)
  simp only [List.length_nil, Nat.zero_div, Nat.zero_mul, Nat.sub_zero, Nat.one_mul,
    BitVec.add_zero, show (1 : Nat) ≠ 0 by decide, ↓reduceIte]
  refine pure_sepConj_intro_left ⟨hslot, trivial, Nat.zero_le 1, by decide, by decide,
    hp_ne, by omega, hp_bnd⟩ ?_
  unfold ptsToU64
  rw [Carbon.ptsTo_nil, emp_sepConj]; sep_cancel

private theorem cap1Poly_eq (block : BitVec 64 → Nat → SepProp) (slot : BitVec 64) :
    Cap1Poly block slot = PolyOwn block slot .full { coefficients := [] } := rfl

attribute [local irreducible] Cap1Poly

set_option hygiene false in
local macro "step_alloc2_spill" shOff:num "," alOff:num "," remCnt:num "," pId:ident : tactic =>
  `(tactic| (
    have _hvsh := hpl.ven_enc_from_pb $shOff (by decide)
    have _hval := hpl.ven_enc_from_pb $alOff (by decide)
    sym_call D.shim_ok
    have hcs_s := ‹CalleeSavedPreserved _ _›
    have hsimd_cur := simdCalleeSaved_trans (simdCalleeSaved_of_cs hsimd_cur hcs_s) simdCalleeSaved_eq
    clear hcs_s
    sym_steps
    simp only [show BitVec.zeroExtend 64 (BitVec.truncate 32 2#64) = 2#64 from rfl]
    have _h1 : 1 ≤ (2#64 : BitVec 64).toNat := by decide
    have _h2 : (2#64 : BitVec 64).toNat ≤ D.A.maxReq := h2_max
    have _h3 : (2#64 : BitVec 64).toNat ≤ 16 := by decide
    have _h4 : (2#64 : BitVec 64).toNat ≤ (2#64 : BitVec 64).toNat := by decide
    have _h5 : D.A.allocPhys (2#64 : BitVec 64).toNat ≤ remP - (16 - $remCnt) * D.A.allocPhys 2 := by
      change D.A.allocPhys 2 ≤ _; omega
    have _h6 : D.A.allocSlots (2#64 : BitVec 64).toNat ≤ remS - (16 - $remCnt) * D.A.allocSlots 2 := by
      change D.A.allocSlots 2 ≤ _; omega
    sym_call (D.A.alloc_ok (remP - (16 - $remCnt) * D.A.allocPhys 2)
      (remS - (16 - $remCnt) * D.A.allocSlots 2))
    have hcs_a := ‹CalleeSavedPreserved _ _›
    have hsimd_cur := simdCalleeSaved_trans (simdCalleeSaved_of_cs hsimd_cur hcs_a) simdCalleeSaved_eq
    clear hcs_a
    rw [show remP - (16 - $remCnt) * D.A.allocPhys 2 - D.A.allocPhys 2 =
          remP - (16 - ($remCnt - 1)) * D.A.allocPhys 2 by omega,
        show remS - (16 - $remCnt) * D.A.allocSlots 2 - D.A.allocSlots 2 =
          remS - (16 - ($remCnt - 1)) * D.A.allocSlots 2 by omega]
    refine reaches_pull_pure_4 fun ⟨hne, hal16, _, hbnd2⟩ => ?_
    let $pId := (fun {p : BitVec 64} (_ : p ≠ 0#64) => p) hne
    have hcap1_cur : (ptsToUninit _ 2 ∗ D.A.Block _ 2) ⊢ Cap1Buf D.A.Block _ :=
      pure_sepConj_intro_left ⟨hne, hal16, by omega⟩ (by sep_cancel)
    sep_rw [hcap1_cur]; clear hcap1_cur
    sym_steps; sym_branch hcbz_p
    on_goal 1 => exfalso; exact hne (beq_iff_eq.mp hcbz_p)))

set_option hygiene false in
local macro "step_alloc2_reg" shOff:num "," alOff:num "," remCnt:num : tactic =>
  `(tactic| (
    have _hvsh := hpl.ven_enc_from_pb $shOff (by decide)
    have _hval := hpl.ven_enc_from_pb $alOff (by decide)
    sym_call D.shim_ok
    have hcs_s := ‹CalleeSavedPreserved _ _›
    have hsimd_cur := simdCalleeSaved_trans (simdCalleeSaved_of_cs hsimd_cur hcs_s) simdCalleeSaved_eq
    clear hcs_s
    sym_steps
    simp only [show BitVec.zeroExtend 64 (BitVec.truncate 32 2#64) = 2#64 from rfl]
    have _h1 : 1 ≤ (2#64 : BitVec 64).toNat := by decide
    have _h2 : (2#64 : BitVec 64).toNat ≤ D.A.maxReq := h2_max
    have _h3 : (2#64 : BitVec 64).toNat ≤ 16 := by decide
    have _h4 : (2#64 : BitVec 64).toNat ≤ (2#64 : BitVec 64).toNat := by decide
    have _h5 : D.A.allocPhys (2#64 : BitVec 64).toNat ≤ remP - (16 - $remCnt) * D.A.allocPhys 2 := by
      change D.A.allocPhys 2 ≤ _; omega
    have _h6 : D.A.allocSlots (2#64 : BitVec 64).toNat ≤ remS - (16 - $remCnt) * D.A.allocSlots 2 := by
      change D.A.allocSlots 2 ≤ _; omega
    sym_call (D.A.alloc_ok (remP - (16 - $remCnt) * D.A.allocPhys 2)
      (remS - (16 - $remCnt) * D.A.allocSlots 2))
    have hcs_a := ‹CalleeSavedPreserved _ _›
    have hsimd_cur := simdCalleeSaved_trans (simdCalleeSaved_of_cs hsimd_cur hcs_a) simdCalleeSaved_eq
    clear hcs_a
    rw [show remP - (16 - $remCnt) * D.A.allocPhys 2 - D.A.allocPhys 2 =
          remP - (16 - ($remCnt - 1)) * D.A.allocPhys 2 by omega,
        show remS - (16 - $remCnt) * D.A.allocSlots 2 - D.A.allocSlots 2 =
          remS - (16 - ($remCnt - 1)) * D.A.allocSlots 2 by omega]
    refine reaches_pull_pure_4 fun ⟨hne, hal16, _, hbnd2⟩ => ?_
    have hcap1_cur : (ptsToUninit _ 2 ∗ D.A.Block _ 2) ⊢ Cap1Buf D.A.Block _ :=
      pure_sepConj_intro_left ⟨hne, hal16, by omega⟩ (by sep_cancel)
    sep_rw [hcap1_cur]; clear hcap1_cur
    sym_branch hcbz_p
    on_goal 1 => exfalso; exact hne (beq_iff_eq.mp hcbz_p)
    sym_steps))

set_option maxHeartbeats 380000 in
private theorem enc_polys_alloc_first8 {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx]
    (D : SpqrFromPbDeps onExit pl ctx) (rb rb_cur : MachineRegs) (spFrame outPtr pbPtr : BitVec 64)
    (remP remS stackMax : Nat)
    (frameR : SepProp) (postGoal : BitVec 64 → SepProp)
    (hpl : SpqrPolyFromPbPlacement pl) (hcode : ctx ⊢ CodeAtomLoaded polyEncoderFromPbAtom pl)
    (hsp_al : spFrame.toNat % 16 = 0) (halloc_le : D.A.allocStackNeed ≤ stackMax)
    (h2_max : 2 ≤ D.A.maxReq)
    (hp16 : 16 * D.A.allocPhys 2 ≤ remP) (hs16 : 16 * D.A.allocSlots 2 ≤ remS)
    (hx0 : rb_cur.x0 = outPtr) (hx1 : rb_cur.x1 = pbPtr)
    (hx29 : rb_cur.x29 = spFrame + 0x3a0#64) (hsp_c : rb_cur.sp = spFrame)
    (hsimd : SimdCalleeSaved rb rb_cur)
    (hnext : ∀ (p0 p1 p2 p3 p4 p5 p6 p7 : BitVec 64) (rb8 : MachineRegs),
      rb8.x20 = p0 → rb8.x29 = spFrame + 0x3a0#64 → rb8.sp = spFrame →
      SimdCalleeSaved rb rb8 →
      Reaches onExit (pl.atomAddr polyEncoderFromPbAtom.id + BitVec.ofNat 64 0x2f0)
        (ctx ∗ regsOwn rb8 ∗ StackBelow spFrame stackMax ∗
          ptsToU64 spFrame .full p7 ∗ ptsToU64 (spFrame + 8#64) .full p6 ∗
          ptsToU64 (spFrame + 16#64) .full p5 ∗ ptsToU64 (spFrame + 24#64) .full p4 ∗
          ptsToU64 (spFrame + 32#64) .full p3 ∗ ptsToU64 (spFrame + 40#64) .full p2 ∗
          ptsToU64 (spFrame + 48#64) .full p1 ∗
          ptsToU64 (spFrame + 0x38#64) .full outPtr ∗ ptsToU64 (spFrame + 0x40#64) .full pbPtr ∗
          (Cap1Buf D.A.Block p0 ∗ Cap1Buf D.A.Block p1 ∗ Cap1Buf D.A.Block p2 ∗ Cap1Buf D.A.Block p3 ∗
            Cap1Buf D.A.Block p4 ∗ Cap1Buf D.A.Block p5 ∗ Cap1Buf D.A.Block p6 ∗ Cap1Buf D.A.Block p7) ∗
          D.A.Heap (remP - 8 * D.A.allocPhys 2) (remS - 8 * D.A.allocSlots 2) ∗ frameR) postGoal) :
    Reaches onExit (pl.atomAddr polyEncoderFromPbAtom.id + BitVec.ofNat 64 0x22c)
      (ctx ∗ regsOwn rb_cur ∗ StackBelow spFrame stackMax ∗
        ptsToUninit spFrame 0x38 ∗ ptsToUninit (spFrame + 0x38#64) 16 ∗
        D.A.Heap remP remS ∗ frameR) postGoal := by
  have h56 : ptsToUninit spFrame 0x38 = UninitSizes spFrame [8, 8, 8, 8, 8, 8, 8] := by
    simpa using uninit_to_sizes [8, 8, 8, 8, 8, 8, 8] spFrame (by decide)
  rw [h56]; dsimp only [UninitSizes]; simp only [bv_add_ofNat_add, Nat.reduceAdd, sepConj_emp]
  have hrb_norm : rb_cur = { rb_cur with
      x0 := outPtr, x1 := pbPtr, x29 := spFrame + 0x3a0#64, sp := spFrame } := by
    cases rb_cur; simp at hx0 hx1 hx29 hsp_c; subst hx0 hx1 hx29 hsp_c; rfl
  rw [hrb_norm]; clear hrb_norm
  have hsimd_cur := hsimd
  sym_steps
  have hpair38 : ptsTo (spFrame + 0x38#64) .full (leBytes64 outPtr ++ leBytes64 pbPtr) =
      (ptsToU64 (spFrame + 0x38#64) .full outPtr ∗ ptsToU64 (spFrame + 0x40#64) .full pbPtr) := by
    unfold ptsToU64
    rw [ptsTo_append (by simp), Carbon.Pure.leBytes64_length,
      show spFrame + 0x38#64 + BitVec.ofNat 64 8 = spFrame + 0x40#64 by rw [BitVec.add_assoc]; rfl]
  rw [hpair38, show remP = remP - (16 - 16) * D.A.allocPhys 2 by simp,
    show remS = remS - (16 - 16) * D.A.allocSlots 2 by simp]
  step_alloc2_reg 0x230, 0x23c, 16
  step_alloc2_spill 0x248, 0x254, 15, p1
  step_alloc2_spill 0x260, 0x26c, 14, p2
  step_alloc2_spill 0x278, 0x284, 13, p3
  step_alloc2_spill 0x290, 0x29c, 12, p4
  step_alloc2_spill 0x2a8, 0x2b4, 11, p5
  step_alloc2_spill 0x2c0, 0x2cc, 10, p6
  step_alloc2_spill 0x2d8, 0x2e4, 9, p7
  refine mono_rest (hnext _ p1 p2 p3 p4 p5 p6 p7 _ rfl rfl rfl (simdCalleeSaved_trans hsimd_cur simdCalleeSaved_eq)) ?_
  dsimp only [p1, p2, p3, p4, p5, p6, p7]; unfold ptsToU64; sep_perm

set_option maxHeartbeats 380000 in
private theorem enc_polys_alloc_second8 {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx]
    (D : SpqrFromPbDeps onExit pl ctx) (rb rb_cur : MachineRegs) (spFrame p0 : BitVec 64)
    (remP remS stackMax : Nat)
    (frameR : SepProp) (postGoal : BitVec 64 → SepProp)
    (hpl : SpqrPolyFromPbPlacement pl) (hcode : ctx ⊢ CodeAtomLoaded polyEncoderFromPbAtom pl)
    (hsp_al : spFrame.toNat % 16 = 0) (halloc_le : D.A.allocStackNeed ≤ stackMax)
    (h2_max : 2 ≤ D.A.maxReq)
    (hp16 : 16 * D.A.allocPhys 2 ≤ remP) (hs16 : 16 * D.A.allocSlots 2 ≤ remS)
    (hx20 : rb_cur.x20 = p0) (hx29 : rb_cur.x29 = spFrame + 0x3a0#64) (hsp_c : rb_cur.sp = spFrame)
    (hsimd : SimdCalleeSaved rb rb_cur)
    (hnext : ∀ (p8 p9 p10 p11 p12 p13 p14 p15 : BitVec 64) (rb16 : MachineRegs),
      rb16.x0 = p15 → rb16.x19 = p8 → rb16.x20 = p0 → rb16.x21 = p9 →
      rb16.x23 = p10 → rb16.x24 = p11 → rb16.x25 = p12 → rb16.x26 = p13 →
      rb16.x27 = p14 → rb16.x29 = spFrame + 0x3a0#64 → rb16.sp = spFrame →
      SimdCalleeSaved rb rb16 →
      Reaches onExit (pl.atomAddr polyEncoderFromPbAtom.id + BitVec.ofNat 64 0x3ac)
        (ctx ∗ regsOwn rb16 ∗ StackBelow spFrame stackMax ∗
          (Cap1Buf D.A.Block p8 ∗ Cap1Buf D.A.Block p9 ∗ Cap1Buf D.A.Block p10 ∗ Cap1Buf D.A.Block p11 ∗
            Cap1Buf D.A.Block p12 ∗ Cap1Buf D.A.Block p13 ∗ Cap1Buf D.A.Block p14 ∗ Cap1Buf D.A.Block p15) ∗
          D.A.Heap (remP - 16 * D.A.allocPhys 2) (remS - 16 * D.A.allocSlots 2) ∗ frameR) postGoal) :
    Reaches onExit (pl.atomAddr polyEncoderFromPbAtom.id + BitVec.ofNat 64 0x2f0)
      (ctx ∗ regsOwn rb_cur ∗ StackBelow spFrame stackMax ∗
        D.A.Heap (remP - 8 * D.A.allocPhys 2) (remS - 8 * D.A.allocSlots 2) ∗ frameR) postGoal := by
  have hrb_norm : rb_cur = { rb_cur with x20 := p0, x29 := spFrame + 0x3a0#64, sp := spFrame } := by
    cases rb_cur; simp at hx20 hx29 hsp_c; subst hx20 hx29 hsp_c; rfl
  rw [hrb_norm]; clear hrb_norm
  have hsimd_cur := hsimd
  rw [show remP - 8 * D.A.allocPhys 2 = remP - (16 - 8) * D.A.allocPhys 2 by rfl,
    show remS - 8 * D.A.allocSlots 2 = remS - (16 - 8) * D.A.allocSlots 2 by rfl]
  step_alloc2_reg 0x2f0, 0x2fc, 8
  step_alloc2_reg 0x308, 0x314, 7
  step_alloc2_reg 0x320, 0x32c, 6
  step_alloc2_reg 0x338, 0x344, 5
  step_alloc2_reg 0x350, 0x35c, 4
  step_alloc2_reg 0x368, 0x374, 3
  step_alloc2_reg 0x380, 0x38c, 2
  -- Slot 15 (`0x398..0x3ac`): stops right after `3a8: cbz x0, 0x67c` (`x0 = p15`)
  have _hvsh := hpl.ven_enc_from_pb 0x398 (by decide)
  have _hval := hpl.ven_enc_from_pb 0x3a4 (by decide)
  sym_call D.shim_ok
  have hcs_s := ‹CalleeSavedPreserved _ _›
  have hsimd_cur := simdCalleeSaved_trans (simdCalleeSaved_of_cs hsimd_cur hcs_s) simdCalleeSaved_eq
  clear hcs_s
  sym_steps
  simp only [show BitVec.zeroExtend 64 (BitVec.truncate 32 2#64) = 2#64 from rfl]
  have _h1 : 1 ≤ (2#64 : BitVec 64).toNat := by decide
  have _h2 : (2#64 : BitVec 64).toNat ≤ D.A.maxReq := h2_max
  have _h3 : (2#64 : BitVec 64).toNat ≤ 16 := by decide
  have _h4 : (2#64 : BitVec 64).toNat ≤ (2#64 : BitVec 64).toNat := by decide
  have _h5 : D.A.allocPhys (2#64 : BitVec 64).toNat ≤ remP - (16 - 1) * D.A.allocPhys 2 := by
    change D.A.allocPhys 2 ≤ _; omega
  have _h6 : D.A.allocSlots (2#64 : BitVec 64).toNat ≤ remS - (16 - 1) * D.A.allocSlots 2 := by
    change D.A.allocSlots 2 ≤ _; omega
  sym_call (D.A.alloc_ok (remP - (16 - 1) * D.A.allocPhys 2)
    (remS - (16 - 1) * D.A.allocSlots 2))
  have hcs_a := ‹CalleeSavedPreserved _ _›
  have hsimd_cur := simdCalleeSaved_trans (simdCalleeSaved_of_cs hsimd_cur hcs_a) simdCalleeSaved_eq
  clear hcs_a
  rw [show remP - (16 - 1) * D.A.allocPhys 2 - D.A.allocPhys 2 = remP - 16 * D.A.allocPhys 2 by omega,
      show remS - (16 - 1) * D.A.allocSlots 2 - D.A.allocSlots 2 = remS - 16 * D.A.allocSlots 2 by omega]
  refine reaches_pull_pure_4 fun ⟨hne, hal16, _, hbnd2⟩ => ?_
  have hcap1_cur : (ptsToUninit _ 2 ∗ D.A.Block _ 2) ⊢ Cap1Buf D.A.Block _ :=
    pure_sepConj_intro_left ⟨hne, hal16, by omega⟩ (by sep_cancel)
  sep_rw [hcap1_cur]; clear hcap1_cur
  sym_branch hcbz_p
  · exfalso; exact hne (beq_iff_eq.mp hcbz_p)
  · refine mono_rest (hnext _ _ _ _ _ _ _ _ _ rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl
      (simdCalleeSaved_trans hsimd_cur simdCalleeSaved_eq)) ?_
    sep_perm

attribute [local irreducible] Cap1Buf

private theorem fold_alloc8 (block : BitVec 64 → Nat → SepProp) (spFrame : BitVec 64)
    (off : Nat) (p0 p1 p2 p3 p4 p5 p6 p7 : BitVec 64)
    (hsp_bnd : spFrame.toNat + 0x3a0 ≤ 2 ^ 64) (ho : off + 192 ≤ 0x3a0 := by decide) :
    ((ptsTo (spFrame + BitVec.ofNat 64 (off + 0)) .full (leBytes64 1#64) ∗
        ptsTo (spFrame + BitVec.ofNat 64 (off + 8)) .full (leBytes64 p0) ∗
        ptsTo (spFrame + BitVec.ofNat 64 (off + 16)) .full (leBytes64 0#64) ∗ Cap1Buf block p0) ∗
      (ptsTo (spFrame + BitVec.ofNat 64 (off + 24)) .full (leBytes64 1#64) ∗
        ptsTo (spFrame + BitVec.ofNat 64 (off + 32)) .full (leBytes64 p1) ∗
        ptsTo (spFrame + BitVec.ofNat 64 (off + 40)) .full (leBytes64 0#64) ∗ Cap1Buf block p1) ∗
      (ptsTo (spFrame + BitVec.ofNat 64 (off + 48)) .full (leBytes64 1#64) ∗
        ptsTo (spFrame + BitVec.ofNat 64 (off + 56)) .full (leBytes64 p2) ∗
        ptsTo (spFrame + BitVec.ofNat 64 (off + 64)) .full (leBytes64 0#64) ∗ Cap1Buf block p2) ∗
      (ptsTo (spFrame + BitVec.ofNat 64 (off + 72)) .full (leBytes64 1#64) ∗
        ptsTo (spFrame + BitVec.ofNat 64 (off + 80)) .full (leBytes64 p3) ∗
        ptsTo (spFrame + BitVec.ofNat 64 (off + 88)) .full (leBytes64 0#64) ∗ Cap1Buf block p3) ∗
      (ptsTo (spFrame + BitVec.ofNat 64 (off + 96)) .full (leBytes64 1#64) ∗
        ptsTo (spFrame + BitVec.ofNat 64 (off + 104)) .full (leBytes64 p4) ∗
        ptsTo (spFrame + BitVec.ofNat 64 (off + 112)) .full (leBytes64 0#64) ∗ Cap1Buf block p4) ∗
      (ptsTo (spFrame + BitVec.ofNat 64 (off + 120)) .full (leBytes64 1#64) ∗
        ptsTo (spFrame + BitVec.ofNat 64 (off + 128)) .full (leBytes64 p5) ∗
        ptsTo (spFrame + BitVec.ofNat 64 (off + 136)) .full (leBytes64 0#64) ∗ Cap1Buf block p5) ∗
      (ptsTo (spFrame + BitVec.ofNat 64 (off + 144)) .full (leBytes64 1#64) ∗
        ptsTo (spFrame + BitVec.ofNat 64 (off + 152)) .full (leBytes64 p6) ∗
        ptsTo (spFrame + BitVec.ofNat 64 (off + 160)) .full (leBytes64 0#64) ∗ Cap1Buf block p6) ∗
      (ptsTo (spFrame + BitVec.ofNat 64 (off + 168)) .full (leBytes64 1#64) ∗
        ptsTo (spFrame + BitVec.ofNat 64 (off + 176)) .full (leBytes64 p7) ∗
        ptsTo (spFrame + BitVec.ofNat 64 (off + 184)) .full (leBytes64 0#64) ∗ Cap1Buf block p7)) ⊢
      (Cap1Poly block (spFrame + BitVec.ofNat 64 (off + 0)) ∗
        Cap1Poly block (spFrame + BitVec.ofNat 64 (off + 24)) ∗
        Cap1Poly block (spFrame + BitVec.ofNat 64 (off + 48)) ∗
        Cap1Poly block (spFrame + BitVec.ofNat 64 (off + 72)) ∗
        Cap1Poly block (spFrame + BitVec.ofNat 64 (off + 96)) ∗
        Cap1Poly block (spFrame + BitVec.ofNat 64 (off + 120)) ∗
        Cap1Poly block (spFrame + BitVec.ofNat 64 (off + 144)) ∗
        Cap1Poly block (spFrame + BitVec.ofNat 64 (off + 168))) := by
  have hf (d : Nat) (p : BitVec 64) (hd : d + 24 ≤ 192 := by decide) :
      (ptsTo (spFrame + BitVec.ofNat 64 (off + d)) .full (leBytes64 1#64) ∗
        ptsTo (spFrame + BitVec.ofNat 64 (off + (d + 8))) .full (leBytes64 p) ∗
        ptsTo (spFrame + BitVec.ofNat 64 (off + (d + 16))) .full (leBytes64 0#64) ∗ Cap1Buf block p) ⊢
        Cap1Poly block (spFrame + BitVec.ofNat 64 (off + d)) := by
    have hb24 : (spFrame + BitVec.ofNat 64 (off + d)).toNat + 24 ≤ 2 ^ 64 :=
      add_ofNat_bound (n1 := off + d) (n2 := 24) (by omega)
    simpa only [bv_add_ofNat_add, Nat.add_assoc] using
      fold_cap1_poly block (spFrame + BitVec.ofNat 64 (off + d)) p hb24
  exact sepConj_mono (hf 0 p0) (sepConj_mono (hf 24 p1) (sepConj_mono (hf 48 p2)
    (sepConj_mono (hf 72 p3) (sepConj_mono (hf 96 p4) (sepConj_mono (hf 120 p5)
      (sepConj_mono (hf 144 p6) (hf 168 p7)))))))

set_option maxHeartbeats 400000 in
/-- Full 16-`Poly` initial allocation and header initialization (`0x22c..0x468 -> 0x490`). -/
theorem enc_polys_alloc16 {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx]
    (D : SpqrFromPbDeps onExit pl ctx) (rb rb_cur : MachineRegs)
    (spFrame outPtr pbPtr polysOuterBuf : BitVec 64)
    (remP remS stackMax : Nat)
    (frameR : SepProp) (postGoal : BitVec 64 → SepProp)
    (hpl : SpqrPolyFromPbPlacement pl)
    (hcode : ctx ⊢ CodeAtomLoaded polyEncoderFromPbAtom pl)
    (hro : ctx ⊢ RODataAtomLoaded cst16_off180Atom pl)
    (hsp_al : spFrame.toNat % 16 = 0) (hsp_bnd : spFrame.toNat + 0x3a0 ≤ 2 ^ 64)
    (halloc_le : D.A.allocStackNeed ≤ stackMax)
    (h2_max : 2 ≤ D.A.maxReq)
    (hp16 : 16 * D.A.allocPhys 2 ≤ remP) (hs16 : 16 * D.A.allocSlots 2 ≤ remS)
    (hx0 : rb_cur.x0 = outPtr) (hx1 : rb_cur.x1 = pbPtr)
    (hx29 : rb_cur.x29 = spFrame + 0x3a0#64) (hsp_c : rb_cur.sp = spFrame)
    (hsimd : SimdCalleeSaved rb rb_cur)
    (hnext : ∀ rb_loop : MachineRegs,
      rb_loop.x22 = 0#64 → rb_loop.x23 = spFrame + 0x360#64 →
      rb_loop.x24 = polysOuterBuf → rb_loop.x28 = 0#64 →
      rb_loop.x29 = spFrame + 0x3a0#64 → rb_loop.sp = spFrame →
      SimdCalleeSaved rb rb_loop →
      Reaches onExit (pl.atomAddr polyEncoderFromPbAtom.id + BitVec.ofNat 64 0x490)
        (ctx ∗ regsOwn rb_loop ∗ StackBelow spFrame stackMax ∗
          ptsToUninit spFrame 0x38 ∗
          ptsToU64 (spFrame + 0x38#64) .full outPtr ∗ ptsToU64 (spFrame + 0x40#64) .full pbPtr ∗
          ptsToU64 (pbPtr + 0x20#64) .full polysOuterBuf ∗
          PolySliceOwn D.A.Block (spFrame + 0x1e0#64) .full (List.replicate 16 { coefficients := [] }) ∗
          D.A.Heap (remP - 16 * D.A.allocPhys 2) (remS - 16 * D.A.allocSlots 2) ∗ frameR) postGoal) :
    Reaches onExit (pl.atomAddr polyEncoderFromPbAtom.id + BitVec.ofNat 64 0x22c)
      (ctx ∗ regsOwn rb_cur ∗ StackBelow spFrame stackMax ∗
        ptsToUninit spFrame 0x38 ∗ ptsToUninit (spFrame + 0x38#64) 16 ∗
        ptsToU64 (pbPtr + 0x20#64) .full polysOuterBuf ∗
        ptsToUninit (spFrame + 0x1e0#64) 384 ∗
        D.A.Heap remP remS ∗ frameR) postGoal := by
  refine mono_rest ?_ (by
    sep_perm : _ ⊢ StackBelow spFrame stackMax ∗
      ptsToUninit spFrame 0x38 ∗ ptsToUninit (spFrame + 0x38#64) 16 ∗ D.A.Heap remP remS ∗
      (ptsToU64 (pbPtr + 0x20#64) .full polysOuterBuf ∗
        ptsToUninit (spFrame + 0x1e0#64) 384 ∗ frameR))
  refine enc_polys_alloc_first8 D rb rb_cur spFrame outPtr pbPtr remP remS stackMax
    _ postGoal hpl hcode hsp_al halloc_le h2_max hp16 hs16
    hx0 hx1 hx29 hsp_c hsimd ?_
  intro p0 p1 p2 p3 p4 p5 p6 p7 rb8 h8_20 h8_29 h8_sp h8_simd
  refine mono_rest ?_ (by
    sep_perm : _ ⊢ StackBelow spFrame stackMax ∗
      D.A.Heap (remP - 8 * D.A.allocPhys 2) (remS - 8 * D.A.allocSlots 2) ∗
      (ptsToU64 spFrame .full p7 ∗ ptsToU64 (spFrame + 8#64) .full p6 ∗
        ptsToU64 (spFrame + 16#64) .full p5 ∗ ptsToU64 (spFrame + 24#64) .full p4 ∗
        ptsToU64 (spFrame + 32#64) .full p3 ∗ ptsToU64 (spFrame + 40#64) .full p2 ∗
        ptsToU64 (spFrame + 48#64) .full p1 ∗
        ptsToU64 (spFrame + 0x38#64) .full outPtr ∗ ptsToU64 (spFrame + 0x40#64) .full pbPtr ∗
        (Cap1Buf D.A.Block p0 ∗ Cap1Buf D.A.Block p1 ∗ Cap1Buf D.A.Block p2 ∗ Cap1Buf D.A.Block p3 ∗
          Cap1Buf D.A.Block p4 ∗ Cap1Buf D.A.Block p5 ∗ Cap1Buf D.A.Block p6 ∗ Cap1Buf D.A.Block p7) ∗
        ptsToU64 (pbPtr + 0x20#64) .full polysOuterBuf ∗
        ptsToUninit (spFrame + 0x1e0#64) 384 ∗ frameR))
  refine enc_polys_alloc_second8 D rb rb8 spFrame p0 remP remS stackMax
    _ postGoal hpl hcode hsp_al halloc_le h2_max hp16 hs16
    h8_20 h8_29 h8_sp h8_simd ?_
  intro p8 p9 p10 p11 p12 p13 p14 p15 rb16 h16_0 h16_19 h16_20 h16_21 h16_23 h16_24
    h16_25 h16_26 h16_27 h16_29 h16_sp h16_simd
  have hrb16 : rb16 = { rb16 with
      x0 := p15, x19 := p8, x20 := p0, x21 := p9, x23 := p10, x24 := p11,
      x25 := p12, x26 := p13, x27 := p14, x29 := spFrame + 0x3a0#64, sp := spFrame } := by
    cases rb16; simp at h16_0 h16_19 h16_20 h16_21 h16_23 h16_24 h16_25 h16_26 h16_27 h16_29 h16_sp
    subst h16_0 h16_19 h16_20 h16_21 h16_23 h16_24 h16_25 h16_26 h16_27 h16_29 h16_sp; rfl
  rw [hrb16]; clear hrb16
  have hpair_sp (off1 off2 : Nat) (a b : BitVec 64) (ho : off1 + 8 = off2 := by decide) :
      (ptsToU64 (spFrame + BitVec.ofNat 64 off1) .full a ∗
        ptsToU64 (spFrame + BitVec.ofNat 64 off2) .full b) =
        ptsTo (spFrame + BitVec.ofNat 64 off1) .full (leBytes64 a ++ leBytes64 b) := by
    subst ho; unfold ptsToU64; rw [ptsTo_append (by simp), Carbon.Pure.leBytes64_length, bv_add_ofNat_add]
  have h384_grid : ptsToUninit (spFrame + 0x1e0#64) 384 =
      UninitSizes (spFrame + 0x1e0#64)
        [16, 16, 8, 16, 8, 16, 8, 16, 8, 16, 8, 16, 8, 16, 8, 16, 8, 16, 8, 16, 8, 16, 8, 8,
         8, 8, 16, 8, 8, 8, 8, 16, 8, 8] := by
    simpa using uninit_to_sizes
      [16, 16, 8, 16, 8, 16, 8, 16, 8, 16, 8, 16, 8, 16, 8, 16, 8, 16, 8, 16, 8, 16, 8, 8,
       8, 8, 16, 8, 8, 8, 8, 16, 8, 8] (spFrame + 0x1e0#64) (by decide)
  rw [h384_grid]; dsimp only [UninitSizes]; simp only [bv_add_ofNat_add, Nat.reduceAdd, sepConj_emp]
  rw [← sepConj_assoc (ptsToU64 (spFrame + 8#64) _ _), hpair_sp 8 16 p6 p5,
    ← sepConj_assoc (ptsToU64 (spFrame + 24#64) _ _), hpair_sp 24 32 p4 p3,
    ← sepConj_assoc (ptsToU64 (spFrame + 40#64) _ _), hpair_sp 40 48 p2 p1]
  refine reaches_with_cst16_off180 hro fun _hcst_al _hcst_bnd => ?_
  sym_steps to 0x490
  simp only [
    show BitVec.zeroExtend 64 (BitVec.truncate 32 1#64) = 1#64 from rfl,
    show leBytes128 18446744073709551616#128 = leBytes64 0#64 ++ leBytes64 1#64 by decide,
    show (spFrame + 0x3a0#64) - 0x40#64 = spFrame + 0x360#64 by
      rw [BitVec.sub_eq_add_neg, BitVec.add_assoc]; rfl]
  have hreclaim56 : (ptsToU64 spFrame .full p7 ∗
      ptsTo (spFrame + 8#64) .full (leBytes64 p6 ++ leBytes64 p5) ∗
      ptsTo (spFrame + 24#64) .full (leBytes64 p4 ++ leBytes64 p3) ∗
      ptsTo (spFrame + 40#64) .full (leBytes64 p2 ++ leBytes64 p1)) ⊢
      |==> ptsToUninit spFrame 0x38 := by
    have hu0 : ptsToU64 spFrame .full p7 ⊢ |==> ptsToUninit spFrame 8 := ptsTo_uninit_of_full _ _
    have hu1 : ptsTo (spFrame + 8#64) .full (leBytes64 p6 ++ leBytes64 p5) ⊢
        |==> ptsToUninit (spFrame + 8#64) 16 := ptsTo_uninit_of_full _ _
    have hu2 : ptsTo (spFrame + 24#64) .full (leBytes64 p4 ++ leBytes64 p3) ⊢
        |==> ptsToUninit (spFrame + 24#64) 16 := ptsTo_uninit_of_full _ _
    have hu3 : ptsTo (spFrame + 40#64) .full (leBytes64 p2 ++ leBytes64 p1) ⊢
        |==> ptsToUninit (spFrame + 40#64) 16 := ptsTo_uninit_of_full _ _
    refine Entails.trans (sepConj_mono hu0 (sepConj_mono hu1 (sepConj_mono hu2 hu3))) ?_
    refine Entails.trans (sepConj_mono_right _ (sepConj_mono_right _ (bupd_sepConj _ _))) ?_
    refine Entails.trans (sepConj_mono_right _ (bupd_sepConj _ _)) ?_
    refine Entails.trans (bupd_sepConj _ _) (bupd_mono ?_)
    rw [show spFrame + 40#64 = (spFrame + 24#64) + 16#64 by rw [BitVec.add_assoc]; rfl,
      ← ptsToUninit_add (by decide : 16 + 16 ≤ 2 ^ 64),
      show spFrame + 24#64 = (spFrame + 8#64) + 16#64 by rw [BitVec.add_assoc]; rfl,
      ← ptsToUninit_add (by decide : 16 + 32 ≤ 2 ^ 64),
      ← ptsToUninit_add (by decide : 8 + 48 ≤ 2 ^ 64)]
    exact Entails.rfl
  have hsplit16_01 (off : Nat) :
      ptsTo (spFrame + BitVec.ofNat 64 off) .full (leBytes64 0#64 ++ leBytes64 1#64) =
        (ptsTo (spFrame + BitVec.ofNat 64 off) .full (leBytes64 0#64) ∗
          ptsTo (spFrame + BitVec.ofNat 64 (off + 8)) .full (leBytes64 1#64)) := by
    rw [ptsTo_append (by simp), Carbon.Pure.leBytes64_length, bv_add_ofNat_add]
  have hsplit_p0 : ptsTo (spFrame + 480#64) .full (leBytes64 1#64 ++ leBytes64 p0) =
      (ptsTo (spFrame + 480#64) .full (leBytes64 1#64) ∗
        ptsTo (spFrame + 488#64) .full (leBytes64 p0)) := by
    rw [ptsTo_append (by simp), Carbon.Pure.leBytes64_length, bv_add_ofNat_add]
  rw [hsplit_p0,
    hsplit16_01 496, hsplit16_01 520, hsplit16_01 544, hsplit16_01 568, hsplit16_01 592,
    hsplit16_01 616, hsplit16_01 640, hsplit16_01 664, hsplit16_01 688, hsplit16_01 712,
    hsplit16_01 736, hsplit16_01 784, hsplit16_01 832]
  simp only [Nat.reduceAdd]
  have hlo8 : ((ptsTo (spFrame + 480#64) .full (leBytes64 1#64) ∗
        ptsTo (spFrame + 488#64) .full (leBytes64 p0) ∗
        ptsTo (spFrame + 496#64) .full (leBytes64 0#64) ∗ Cap1Buf D.A.Block p0) ∗
      (ptsTo (spFrame + 504#64) .full (leBytes64 1#64) ∗
        ptsTo (spFrame + 512#64) .full (leBytes64 p1) ∗
        ptsTo (spFrame + 520#64) .full (leBytes64 0#64) ∗ Cap1Buf D.A.Block p1) ∗
      (ptsTo (spFrame + 528#64) .full (leBytes64 1#64) ∗
        ptsTo (spFrame + 536#64) .full (leBytes64 p2) ∗
        ptsTo (spFrame + 544#64) .full (leBytes64 0#64) ∗ Cap1Buf D.A.Block p2) ∗
      (ptsTo (spFrame + 552#64) .full (leBytes64 1#64) ∗
        ptsTo (spFrame + 560#64) .full (leBytes64 p3) ∗
        ptsTo (spFrame + 568#64) .full (leBytes64 0#64) ∗ Cap1Buf D.A.Block p3) ∗
      (ptsTo (spFrame + 576#64) .full (leBytes64 1#64) ∗
        ptsTo (spFrame + 584#64) .full (leBytes64 p4) ∗
        ptsTo (spFrame + 592#64) .full (leBytes64 0#64) ∗ Cap1Buf D.A.Block p4) ∗
      (ptsTo (spFrame + 600#64) .full (leBytes64 1#64) ∗
        ptsTo (spFrame + 608#64) .full (leBytes64 p5) ∗
        ptsTo (spFrame + 616#64) .full (leBytes64 0#64) ∗ Cap1Buf D.A.Block p5) ∗
      (ptsTo (spFrame + 624#64) .full (leBytes64 1#64) ∗
        ptsTo (spFrame + 632#64) .full (leBytes64 p6) ∗
        ptsTo (spFrame + 640#64) .full (leBytes64 0#64) ∗ Cap1Buf D.A.Block p6) ∗
      (ptsTo (spFrame + 648#64) .full (leBytes64 1#64) ∗
        ptsTo (spFrame + 656#64) .full (leBytes64 p7) ∗
        ptsTo (spFrame + 664#64) .full (leBytes64 0#64) ∗ Cap1Buf D.A.Block p7)) ⊢
      (Cap1Poly D.A.Block (spFrame + 480#64) ∗ Cap1Poly D.A.Block (spFrame + 504#64) ∗
        Cap1Poly D.A.Block (spFrame + 528#64) ∗ Cap1Poly D.A.Block (spFrame + 552#64) ∗
        Cap1Poly D.A.Block (spFrame + 576#64) ∗ Cap1Poly D.A.Block (spFrame + 600#64) ∗
        Cap1Poly D.A.Block (spFrame + 624#64) ∗ Cap1Poly D.A.Block (spFrame + 648#64)) := by
    simpa only [Nat.reduceAdd] using
      fold_alloc8 D.A.Block spFrame 480 p0 p1 p2 p3 p4 p5 p6 p7 hsp_bnd
  have hhi8 : ((ptsTo (spFrame + 672#64) .full (leBytes64 1#64) ∗
        ptsTo (spFrame + 680#64) .full (leBytes64 p8) ∗
        ptsTo (spFrame + 688#64) .full (leBytes64 0#64) ∗ Cap1Buf D.A.Block p8) ∗
      (ptsTo (spFrame + 696#64) .full (leBytes64 1#64) ∗
        ptsTo (spFrame + 704#64) .full (leBytes64 p9) ∗
        ptsTo (spFrame + 712#64) .full (leBytes64 0#64) ∗ Cap1Buf D.A.Block p9) ∗
      (ptsTo (spFrame + 720#64) .full (leBytes64 1#64) ∗
        ptsTo (spFrame + 728#64) .full (leBytes64 p10) ∗
        ptsTo (spFrame + 736#64) .full (leBytes64 0#64) ∗ Cap1Buf D.A.Block p10) ∗
      (ptsTo (spFrame + 744#64) .full (leBytes64 1#64) ∗
        ptsTo (spFrame + 752#64) .full (leBytes64 p11) ∗
        ptsTo (spFrame + 760#64) .full (leBytes64 0#64) ∗ Cap1Buf D.A.Block p11) ∗
      (ptsTo (spFrame + 768#64) .full (leBytes64 1#64) ∗
        ptsTo (spFrame + 776#64) .full (leBytes64 p12) ∗
        ptsTo (spFrame + 784#64) .full (leBytes64 0#64) ∗ Cap1Buf D.A.Block p12) ∗
      (ptsTo (spFrame + 792#64) .full (leBytes64 1#64) ∗
        ptsTo (spFrame + 800#64) .full (leBytes64 p13) ∗
        ptsTo (spFrame + 808#64) .full (leBytes64 0#64) ∗ Cap1Buf D.A.Block p13) ∗
      (ptsTo (spFrame + 816#64) .full (leBytes64 1#64) ∗
        ptsTo (spFrame + 824#64) .full (leBytes64 p14) ∗
        ptsTo (spFrame + 832#64) .full (leBytes64 0#64) ∗ Cap1Buf D.A.Block p14) ∗
      (ptsTo (spFrame + 840#64) .full (leBytes64 1#64) ∗
        ptsTo (spFrame + 848#64) .full (leBytes64 p15) ∗
        ptsTo (spFrame + 856#64) .full (leBytes64 0#64) ∗ Cap1Buf D.A.Block p15)) ⊢
      (Cap1Poly D.A.Block (spFrame + 672#64) ∗ Cap1Poly D.A.Block (spFrame + 696#64) ∗
        Cap1Poly D.A.Block (spFrame + 720#64) ∗ Cap1Poly D.A.Block (spFrame + 744#64) ∗
        Cap1Poly D.A.Block (spFrame + 768#64) ∗ Cap1Poly D.A.Block (spFrame + 792#64) ∗
        Cap1Poly D.A.Block (spFrame + 816#64) ∗ Cap1Poly D.A.Block (spFrame + 840#64)) := by
    simpa only [Nat.reduceAdd] using
      fold_alloc8 D.A.Block spFrame 672 p8 p9 p10 p11 p12 p13 p14 p15 hsp_bnd
  have hdrop_ro : ptsTo (pl.atomAddr cst16_off180Atom.id) .discarded
      (leBytes64 0#64 ++ leBytes64 1#64) ⊢ emp :=
    Entails.trans (Entails.of_eq (sepConj_emp _).symm) (sepConj_elim_right _ emp)
  refine bupd_rest
    (StackBelow spFrame stackMax ∗ ptsToUninit spFrame 0x38 ∗
      ptsToU64 (spFrame + 0x38#64) .full outPtr ∗ ptsToU64 (spFrame + 0x40#64) .full pbPtr ∗
      ptsToU64 (pbPtr + 0x20#64) .full polysOuterBuf ∗
      PolySliceOwn D.A.Block (spFrame + 0x1e0#64) .full (List.replicate 16 { coefficients := [] }) ∗
      D.A.Heap (remP - 16 * D.A.allocPhys 2) (remS - 16 * D.A.allocSlots 2) ∗ frameR)
    (by
      dsimp only [List.replicate, PolySliceOwn]
      simp only [← cap1Poly_eq, bv_add_ofNat_add, Nat.reduceAdd, sepConj_emp]
      refine Entails.trans (by
        sep_perm : _ ⊢
          (ptsToU64 spFrame .full p7 ∗
            ptsTo (spFrame + 8#64) .full (leBytes64 p6 ++ leBytes64 p5) ∗
            ptsTo (spFrame + 24#64) .full (leBytes64 p4 ++ leBytes64 p3) ∗
            ptsTo (spFrame + 40#64) .full (leBytes64 p2 ++ leBytes64 p1)) ∗
          (((ptsTo (spFrame + 480#64) .full (leBytes64 1#64) ∗
                ptsTo (spFrame + 488#64) .full (leBytes64 p0) ∗
                ptsTo (spFrame + 496#64) .full (leBytes64 0#64) ∗ Cap1Buf D.A.Block p0) ∗
              (ptsTo (spFrame + 504#64) .full (leBytes64 1#64) ∗
                ptsTo (spFrame + 512#64) .full (leBytes64 p1) ∗
                ptsTo (spFrame + 520#64) .full (leBytes64 0#64) ∗ Cap1Buf D.A.Block p1) ∗
              (ptsTo (spFrame + 528#64) .full (leBytes64 1#64) ∗
                ptsTo (spFrame + 536#64) .full (leBytes64 p2) ∗
                ptsTo (spFrame + 544#64) .full (leBytes64 0#64) ∗ Cap1Buf D.A.Block p2) ∗
              (ptsTo (spFrame + 552#64) .full (leBytes64 1#64) ∗
                ptsTo (spFrame + 560#64) .full (leBytes64 p3) ∗
                ptsTo (spFrame + 568#64) .full (leBytes64 0#64) ∗ Cap1Buf D.A.Block p3) ∗
              (ptsTo (spFrame + 576#64) .full (leBytes64 1#64) ∗
                ptsTo (spFrame + 584#64) .full (leBytes64 p4) ∗
                ptsTo (spFrame + 592#64) .full (leBytes64 0#64) ∗ Cap1Buf D.A.Block p4) ∗
              (ptsTo (spFrame + 600#64) .full (leBytes64 1#64) ∗
                ptsTo (spFrame + 608#64) .full (leBytes64 p5) ∗
                ptsTo (spFrame + 616#64) .full (leBytes64 0#64) ∗ Cap1Buf D.A.Block p5) ∗
              (ptsTo (spFrame + 624#64) .full (leBytes64 1#64) ∗
                ptsTo (spFrame + 632#64) .full (leBytes64 p6) ∗
                ptsTo (spFrame + 640#64) .full (leBytes64 0#64) ∗ Cap1Buf D.A.Block p6) ∗
              (ptsTo (spFrame + 648#64) .full (leBytes64 1#64) ∗
                ptsTo (spFrame + 656#64) .full (leBytes64 p7) ∗
                ptsTo (spFrame + 664#64) .full (leBytes64 0#64) ∗ Cap1Buf D.A.Block p7)) ∗
            ((ptsTo (spFrame + 672#64) .full (leBytes64 1#64) ∗
                ptsTo (spFrame + 680#64) .full (leBytes64 p8) ∗
                ptsTo (spFrame + 688#64) .full (leBytes64 0#64) ∗ Cap1Buf D.A.Block p8) ∗
              (ptsTo (spFrame + 696#64) .full (leBytes64 1#64) ∗
                ptsTo (spFrame + 704#64) .full (leBytes64 p9) ∗
                ptsTo (spFrame + 712#64) .full (leBytes64 0#64) ∗ Cap1Buf D.A.Block p9) ∗
              (ptsTo (spFrame + 720#64) .full (leBytes64 1#64) ∗
                ptsTo (spFrame + 728#64) .full (leBytes64 p10) ∗
                ptsTo (spFrame + 736#64) .full (leBytes64 0#64) ∗ Cap1Buf D.A.Block p10) ∗
              (ptsTo (spFrame + 744#64) .full (leBytes64 1#64) ∗
                ptsTo (spFrame + 752#64) .full (leBytes64 p11) ∗
                ptsTo (spFrame + 760#64) .full (leBytes64 0#64) ∗ Cap1Buf D.A.Block p11) ∗
              (ptsTo (spFrame + 768#64) .full (leBytes64 1#64) ∗
                ptsTo (spFrame + 776#64) .full (leBytes64 p12) ∗
                ptsTo (spFrame + 784#64) .full (leBytes64 0#64) ∗ Cap1Buf D.A.Block p12) ∗
              (ptsTo (spFrame + 792#64) .full (leBytes64 1#64) ∗
                ptsTo (spFrame + 800#64) .full (leBytes64 p13) ∗
                ptsTo (spFrame + 808#64) .full (leBytes64 0#64) ∗ Cap1Buf D.A.Block p13) ∗
              (ptsTo (spFrame + 816#64) .full (leBytes64 1#64) ∗
                ptsTo (spFrame + 824#64) .full (leBytes64 p14) ∗
                ptsTo (spFrame + 832#64) .full (leBytes64 0#64) ∗ Cap1Buf D.A.Block p14) ∗
              (ptsTo (spFrame + 840#64) .full (leBytes64 1#64) ∗
                ptsTo (spFrame + 848#64) .full (leBytes64 p15) ∗
                ptsTo (spFrame + 856#64) .full (leBytes64 0#64) ∗ Cap1Buf D.A.Block p15)) ∗
            ptsTo (pl.atomAddr cst16_off180Atom.id) .discarded (leBytes64 0#64 ++ leBytes64 1#64) ∗
            (StackBelow spFrame stackMax ∗ ptsToU64 (spFrame + 0x38#64) .full outPtr ∗
              ptsToU64 (spFrame + 0x40#64) .full pbPtr ∗
              ptsToU64 (pbPtr + 0x20#64) .full polysOuterBuf ∗
              D.A.Heap (remP - 16 * D.A.allocPhys 2) (remS - 16 * D.A.allocSlots 2) ∗ frameR))) ?_
      refine Entails.trans (sepConj_mono hreclaim56
        (sepConj_mono hlo8 (sepConj_mono hhi8 (sepConj_mono hdrop_ro Entails.rfl)))) ?_
      refine Entails.trans (sepConj_mono_right _ (bupd_intro _)) ?_
      refine Entails.trans (bupd_sepConj _ _) (bupd_mono ?_)
      rw [emp_sepConj]; sep_perm) ?_
  exact hnext _ rfl rfl rfl rfl rfl rfl (simdCalleeSaved_trans h16_simd simdCalleeSaved_eq)

end LibsignalBinary.Proofs.Spqr.PolyCodecEncFromPbAlloc
