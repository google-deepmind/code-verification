/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import ProofLib
public import VerifiedLibraries.Mallocng
public import LibsignalBinary.Proofs.Spqr.PolyBase -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Spqr.PolyNextChunkPure -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Spqr.PolyNextChunkNeon -- proof-setup: allow-public-import
public import GeneratedLean.SpqrAtoms -- proof-setup: allow-public-import

/-!
# SPQR v1.6.0 `PolyEncoder::next_chunk` 16-Slot Staging Init (`PolyNextChunkInit`)

Verifies `0x0264 .. 0x04ac` of `polyEncoderNextChunkAtom`: saving `(x26, x25, x24)` to
`[sp + 0x10 .. 0x28]`, allocating 16 2-byte buffers `Poly::zero()` (`cap = 1, len = 0`), packing
`DummyPoly1SliceOwn m.Block (sp + 0x1e0) 16`, and reclaiming scratch `[sp + 0x170 .. 0x1b8]` in
[LibsignalBinary](../../../README.md).
-/

set_option autoImplicit false

public section

namespace LibsignalBinary.Proofs.Spqr.PolyNextChunkInit

open Arm64
open Arm64.Process (ProcessOutcome)
open Carbon (
  SepProp SepPersistent Entails MachineRegs CalleeSavedPreserved
  emp ptsTo ptsToU64 ptsToU128 ptsToUninit regsOwn StackBelow Reaches
  sepConj_assoc sepConj_emp
  sepConj_mono sepConj_mono_left sepConj_mono_right
  sepExists_intro pure_sepConj_elim_left pure_sepConj_intro_left
  bupd_intro bupd_mono bupd_frame_l bupd_frame_r bupd_sepConj
  ptsTo_uninit_of_full ptsToUninit_add ptsToUninit_zero
)
open Carbon.ObjLink (LinkPlacement CodeAtomLoaded)
open VerifiedLibraries.Mallocng (MallocngIface)
open VerifiedLibraries.Mallocng.Pure (MAX_MALLOC_REQ mallocPhysCost mallocSlotsCost)
open LibsignalBinary.Proofs.Spqr.PolyBase (polyEncoderNextChunkAtom SpqrPolyExtDeps)
open LibsignalBinary.Proofs.Spqr.PolyNextChunkPure (SpqrPolyNextChunkPlacement d11To15 d11To15_of_cs)
open LibsignalBinary.Proofs.Spqr.PolyNextChunkNeon (
  DummyPoly1Own DummyPoly1SliceOwn bv_add_ofNat_add ptsTo_u64_pair ptsTo_q01_pair
)

/-! ## 1. Internal 2-Byte Buffer, Uninit Grid, & Stack-Spill Helpers -/

private structure Simd9To15Preserved (a b : MachineRegs) : Prop where
  d9 : b.simd.v9.truncate 64 = a.simd.v9.truncate 64
  d10 : b.simd.v10.truncate 64 = a.simd.v10.truncate 64
  d11_15 : d11To15 b = d11To15 a

private theorem simd9To15_refl (rb : MachineRegs) : Simd9To15Preserved rb rb :=
  ⟨rfl, rfl, rfl⟩

private theorem simd9To15_of_cs {a b b' c : MachineRegs}
    (h1 : Simd9To15Preserved a b) (hcs : CalleeSavedPreserved b' c)
    (hb9 : b'.simd.v9 = b.simd.v9 := by rfl) (hb10 : b'.simd.v10 = b.simd.v10 := by rfl)
    (hb11 : d11To15 b' = d11To15 b := by rfl) :
    Simd9To15Preserved a c := by
  refine ⟨?_, ?_, ?_⟩
  · rw [hcs.d9_eq, hb9, h1.d9]
  · rw [hcs.d10_eq, hb10, h1.d10]
  · exact (d11To15_of_cs hcs).trans (hb11.trans h1.d11_15)

private def Buf2Own (block : BitVec 64 → Nat → SepProp) (p : BitVec 64) : SepProp :=
  ⌜p ≠ 0#64 ∧ p.toNat % 2 = 0 ∧ p.toNat + 2 ≤ 2 ^ 64⌝ ∗ ptsToUninit p 2 ∗ block p 2

private abbrev Buf2Own6 (block : BitVec 64 → Nat → SepProp)
    (p0 p1 p2 p3 p4 p5 : BitVec 64) : SepProp :=
  Buf2Own block p0 ∗ Buf2Own block p1 ∗ Buf2Own block p2 ∗
  Buf2Own block p3 ∗ Buf2Own block p4 ∗ Buf2Own block p5

private abbrev Spill5Own (sp' p0 p2 p3 p4 p5 : BitVec 64) : SepProp :=
  ptsToU64 (sp' + 0x170#64) .full p5 ∗ ptsToUninit (sp' + 0x178#64) 8 ∗
  ptsToU64 (sp' + 0x180#64) .full p4 ∗ ptsToUninit (sp' + 0x188#64) 8 ∗
  ptsToU64 (sp' + 0x190#64) .full p3 ∗ ptsToUninit (sp' + 0x198#64) 8 ∗
  ptsToU64 (sp' + 0x1a0#64) .full p2 ∗ ptsToUninit (sp' + 0x1a8#64) 8 ∗
  ptsToU64 (sp' + 0x1b0#64) .full p0

private def uninitChunks (sp' : BitVec 64) : Nat → List Nat → SepProp
  | _, [] => emp
  | off, sz :: rest =>
    ptsToUninit (sp' + BitVec.ofNat 64 off) sz ∗ uninitChunks sp' (off + sz) rest

private theorem ptsToUninit_eq_uninitChunks (sp' : BitVec 64) :
    ∀ (off : Nat) (szs : List Nat),
      off + szs.sum ≤ 0x5b0 →
      ptsToUninit (sp' + BitVec.ofNat 64 off) szs.sum = uninitChunks sp' off szs
  | off, [], _ => by simp [uninitChunks, ptsToUninit_zero]
  | off, sz :: rest, hb => by
    rw [List.sum_cons] at hb ⊢
    dsimp only [uninitChunks]
    rw [ptsToUninit_add (by omega), bv_add_ofNat_add,
        ptsToUninit_eq_uninitChunks sp' (off + sz) rest (by omega)]

private def polys16StoreSizes : List Nat :=
  [ 16, 16, 8, 16, 8, 16, 8, 16, 8, 16, 8, 16, 8, 16, 8, 16, 8, 16, 8, 16, 8, 16,
    8, 8, 8, 8, 16, 8, 8, 8, 8, 16, 8, 8 ]

private theorem buf2Own_of_alloc {block : BitVec 64 → Nat → SepProp} {p : BitVec 64}
    (hne : p ≠ 0#64) (hal16 : p.toNat % 16 = 0) (hbnd : p.toNat + 2 ≤ 2 ^ 64) :
    (ptsToUninit p 2 ∗ block p 2) ⊢ Buf2Own block p :=
  pure_sepConj_intro_left ⟨hne, by omega, hbnd⟩ Entails.rfl

private theorem pack1_dummy {block : BitVec 64 → Nat → SepProp} {sp' : BitVec 64}
    (o0 : Nat) (bufPtr : BitVec 64) (hbnd : (sp' + BitVec.ofNat 64 o0).toNat + 24 ≤ 2 ^ 64)
    (o1 o2 : Nat) (h1 : o0 + 8 = o1 := by rfl) (h2 : o0 + 16 = o2 := by rfl) :
    (ptsToU64 (sp' + BitVec.ofNat 64 o0) .full 1#64 ∗
     ptsToU64 (sp' + BitVec.ofNat 64 o1) .full bufPtr ∗
     ptsToU64 (sp' + BitVec.ofNat 64 o2) .full 0#64 ∗
     Buf2Own block bufPtr) ⊢
      DummyPoly1Own block (sp' + BitVec.ofNat 64 o0) := by
  subst h1 h2
  have ha1 : sp' + BitVec.ofNat 64 (o0 + 8) = (sp' + BitVec.ofNat 64 o0) + 8#64 :=
    (bv_add_ofNat_add sp' o0 8).symm
  have ha2 : sp' + BitVec.ofNat 64 (o0 + 16) = (sp' + BitVec.ofNat 64 o0) + 16#64 :=
    (bv_add_ofNat_add sp' o0 16).symm
  rw [ha1, ha2]
  refine Entails.trans (by sep_perm : _ ⊢ Buf2Own block bufPtr ∗
    (ptsToU64 (sp' + BitVec.ofNat 64 o0) .full 1#64 ∗
     ptsToU64 (sp' + BitVec.ofNat 64 o0 + 8#64) .full bufPtr ∗
     ptsToU64 (sp' + BitVec.ofNat 64 o0 + 16#64) .full 0#64)) ?_
  unfold Buf2Own DummyPoly1Own
  rw [sepConj_assoc]
  apply pure_sepConj_elim_left; rintro ⟨hne, hal2, hb2⟩
  refine Entails.trans ?_ (sepExists_intro _ bufPtr)
  exact pure_sepConj_intro_left ⟨hbnd, hne, hal2, hb2⟩ (by sep_cancel)

private theorem spill5_to_uninit (sp' p0 p2 p3 p4 p5 : BitVec 64) :
    Spill5Own sp' p0 p2 p3 p4 p5 ⊢ |==> ptsToUninit (sp' + 0x170#64) 72 := by
  dsimp only [Spill5Own]
  have u8 (a w : BitVec 64) : ptsToU64 a .full w ⊢ |==> ptsToUninit a 8 :=
    ptsTo_uninit_of_full a (leBytes64 w)
  have step {A A' B B' : SepProp} (hA : A ⊢ |==> A') (hB : B ⊢ |==> B') :
      (A ∗ B) ⊢ |==> (A' ∗ B') := Entails.trans (sepConj_mono hA hB) (bupd_sepConj _ _)
  refine Entails.trans
    (step (u8 _ _) (step (bupd_intro _) (step (u8 _ _) (step (bupd_intro _)
      (step (u8 _ _) (step (bupd_intro _) (step (u8 _ _) (step (bupd_intro _) (u8 _ _)))))))))
    (bupd_mono ?_)
  have hm (o n : Nat) (h : o + n ≤ 72) :
      (ptsToUninit (sp' + 0x170#64) o ∗
       ptsToUninit (sp' + BitVec.ofNat 64 (0x170 + o)) n) =
        ptsToUninit (sp' + 0x170#64) (o + n) := by
    have ha : (sp' + 0x170#64) + BitVec.ofNat 64 o = sp' + BitVec.ofNat 64 (0x170 + o) :=
      bv_add_ofNat_add sp' 0x170 o
    rw [← ha, ← ptsToUninit_add (by omega)]
  rw [← sepConj_assoc, hm 8 8 (by decide), ← sepConj_assoc, hm 16 8 (by decide),
      ← sepConj_assoc, hm 24 8 (by decide), ← sepConj_assoc, hm 32 8 (by decide),
      ← sepConj_assoc, hm 40 8 (by decide), ← sepConj_assoc, hm 48 8 (by decide),
      ← sepConj_assoc, hm 56 8 (by decide), hm 64 8 (by decide)]
  exact Entails.rfl

private theorem alloc2_pure_lem {physAvail slotsAvail : Nat}
    (hphys : 16 * mallocPhysCost 2 ≤ physAvail) (hslots : 16 * mallocSlotsCost 2 ≤ slotsAvail)
    (k : Nat) (hk : k < 16) :
    1 ≤ (2#64 : BitVec 64).toNat ∧ (2#64 : BitVec 64).toNat ≤ MAX_MALLOC_REQ ∧
      (2#64 : BitVec 64).toNat ≤ 16 ∧ (2#64 : BitVec 64).toNat ≤ (2#64 : BitVec 64).toNat ∧
      mallocPhysCost (2#64 : BitVec 64).toNat ≤ physAvail - k * mallocPhysCost 2 ∧
      mallocSlotsCost (2#64 : BitVec 64).toNat ≤ slotsAvail - k * mallocSlotsCost 2 := by
  change 1 ≤ 2 ∧ 2 ≤ MAX_MALLOC_REQ ∧ 2 ≤ 16 ∧ 2 ≤ 2 ∧
    mallocPhysCost 2 ≤ physAvail - k * mallocPhysCost 2 ∧
    mallocSlotsCost 2 ≤ slotsAvail - k * mallocSlotsCost 2
  have hp := Nat.mul_le_mul_right (mallocPhysCost 2) (show k + 1 ≤ 16 by omega)
  have hs := Nat.mul_le_mul_right (mallocSlotsCost 2) (show k + 1 ≤ 16 by omega)
  rw [Nat.add_mul, Nat.one_mul] at hp hs
  exact ⟨by decide, by decide, by decide, by decide, by omega, by omega⟩

private theorem reaches_pull_alloc {onExit : ProcessOutcome → Prop} {pc : BitVec 64}
    {A B C rest : SepProp} {ptr : BitVec 64} {Q : Prop} {post : BitVec 64 → SepProp}
    (hk : ∀ p : BitVec 64, ptr = p → (p ≠ 0#64 ∧ Q) → Reaches onExit pc (A ∗ B ∗ C ∗ rest) post) :
    Reaches onExit pc (A ∗ B ∗ C ∗ ⌜ptr ≠ 0#64 ∧ Q⌝ ∗ rest) post :=
  Reaches.mono_pre (by sep_perm) (Reaches.pure_left fun h => hk ptr rfl h)

private theorem reaches_perm_from_2nd {onExit : ProcessOutcome → Prop} {pc : BitVec 64}
    {ctx : SepProp} {rb : MachineRegs} {P_rest Q_rest : SepProp} {post : BitVec 64 → SepProp}
    (hk : Reaches onExit pc (ctx ∗ regsOwn rb ∗ Q_rest) post) (hp : P_rest ⊢ Q_rest) :
    Reaches onExit pc (ctx ∗ regsOwn rb ∗ P_rest) post :=
  Reaches.mono_pre (sepConj_mono_right _ (sepConj_mono_right _ hp)) hk

private theorem reaches_bupd_from_2nd {onExit : ProcessOutcome → Prop} {pc : BitVec 64}
    {ctx : SepProp} {rb : MachineRegs} {P_rest Q_rest : SepProp} {post : BitVec 64 → SepProp}
    (hk : Reaches onExit pc (ctx ∗ regsOwn rb ∗ Q_rest) post) (hb : P_rest ⊢ |==> Q_rest) :
    Reaches onExit pc (ctx ∗ regsOwn rb ∗ P_rest) post :=
  Reaches.bupd_left
    (Entails.trans (sepConj_mono_right _ (sepConj_mono_right _ hb))
      (Entails.trans (sepConj_mono_right _ (bupd_frame_l _ _)) (bupd_frame_l _ _)))
    hk

private theorem slot_bnd24 {sp' : BitVec 64} (hbnd : sp'.toNat + 0x5b0 ≤ 2 ^ 64)
    (off : Nat) (hoff : off + 24 ≤ 0x5b0 := by decide) :
    (sp' + BitVec.ofNat 64 off).toNat + 24 ≤ 2 ^ 64 := by
  rw [BitVec.toNat_add, BitVec.toNat_ofNat,
      Nat.mod_eq_of_lt (by omega : off < 2 ^ 64),
      Nat.mod_eq_of_lt (by omega : sp'.toNat + off < 2 ^ 64)]
  omega

set_option hygiene false in
local macro "alloc2_core" pId:ident off1:num off2:num k:num : tactic => `(tactic| (
  have _hv1 := hpl.ven_next_chunk $off1 (by decide)
  have _hv2 := hpl.ven_next_chunk $off2 (by decide)
  sym_call hdeps.shim_ok
  have hsimd := simd9To15_of_cs hsimd ‹CalleeSavedPreserved _ _›
  sym_steps
  have _hpure_a := alloc2_pure_lem hphys hslots $k (by decide)
  have hall := hdeps.alloc_ok (physAvail - $k * cP) (slotsAvail - $k * cS)
  sym_call hall
  have hsimd := simd9To15_of_cs hsimd ‹CalleeSavedPreserved _ _›
  refine reaches_pull_alloc fun $pId _hp_eq _hpure => ?_
  rcases _hpure with ⟨hne, hal16, _, hbnd⟩
  rw [_hp_eq] at *; clear _hp_eq
  change Reaches _ _
    (_ ∗ _ ∗ _ ∗ _ ∗ _ ∗ m.Heap (physAvail - $k * cP - cP) (slotsAvail - $k * cS - cS) ∗ _) _
  rw [Nat.sub_sub, show $k * cP + cP = ($k + 1) * cP by omega,
      Nat.sub_sub, show $k * cS + cS = ($k + 1) * cS by omega]
  refine Reaches.mono_pre (by sep_rw [buf2Own_of_alloc (block := m.Block) hne hal16 hbnd]; exact Entails.rfl) ?_))

set_option hygiene false in
local macro "alloc2_spill" pId:ident off1:num off2:num k:num : tactic => `(tactic| (
  alloc2_core $pId $off1 $off2 $k
  sym_steps
  (try simp only [bv_add_ofNat_add, Nat.reduceAdd])
  sym_branch hbr_oom
  · exfalso; simp at hbr_oom; exact hne hbr_oom))

set_option hygiene false in
local macro "alloc2_reg" pId:ident off1:num off2:num k:num : tactic => `(tactic| (
  alloc2_core $pId $off1 $off2 $k
  sym_branch hbr_oom
  · exfalso; simp at hbr_oom; exact hne hbr_oom
  sym_steps))

/-! ## 2. Three-Stage Proof of `0x0264 .. 0x04ac` -/

section InitStages
variable {onExit : ProcessOutcome → Prop} {pl : LinkPlacement} {ctx : SepProp} [SepPersistent ctx]
  (m : MallocngIface onExit pl)

set_option maxHeartbeats 400000 in
private theorem init_polys_0_5 (sp' selfPtr sretPtr idx16 : BitVec 64)
    (physAvail slotsAvail allocSN deallocSN reallocSN : Nat)
    (frameR : SepProp) (rb0 rb_in : MachineRegs) (postGoal : BitVec 64 → SepProp)
    (hpl : SpqrPolyNextChunkPlacement pl)
    (hcode : ctx ⊢ CodeAtomLoaded polyEncoderNextChunkAtom pl)
    (hdeps : SpqrPolyExtDeps onExit pl ctx m allocSN deallocSN reallocSN)
    (hsp_align : sp'.toNat % 16 = 0) (_hsp_bnd : sp'.toNat + 0x5b0 ≤ 2 ^ 64)
    (hphys : 16 * mallocPhysCost 2 ≤ physAvail) (hslots : 16 * mallocSlotsCost 2 ≤ slotsAvail)
    (hsp_c : rb_in.sp = sp') (hx24_in : rb_in.x24 = selfPtr)
    (hx25_in : rb_in.x25 = sretPtr) (hx26_in : rb_in.x26 = idx16)
    (hsimd : Simd9To15Preserved rb0 rb_in)
    (hk : ∀ (p0 p1 p2 p3 p4 p5 : BitVec 64) (rb1 : MachineRegs),
      rb1.sp = sp' → rb1.x29 = rb_in.x29 → rb1.x22 = p1 → Simd9To15Preserved rb0 rb1 →
      Reaches onExit (pl.atomAddr polyEncoderNextChunkAtom.id + BitVec.ofNat 64 0x2fc)
        (ctx ∗ regsOwn rb1 ∗ StackBelow sp' allocSN ∗
         ptsToU64 (sp' + 0x10#64) .full idx16 ∗
         ptsToU64 (sp' + 0x18#64) .full sretPtr ∗
         ptsToU64 (sp' + 0x20#64) .full selfPtr ∗
         Spill5Own sp' p0 p2 p3 p4 p5 ∗
         Buf2Own6 m.Block p0 p1 p2 p3 p4 p5 ∗
         m.Heap (physAvail - 6 * mallocPhysCost 2) (slotsAvail - 6 * mallocSlotsCost 2) ∗
         frameR) postGoal) :
    Reaches onExit (pl.atomAddr polyEncoderNextChunkAtom.id + BitVec.ofNat 64 0x264)
      (ctx ∗ regsOwn rb_in ∗ StackBelow sp' allocSN ∗
       ptsToUninit (sp' + 0x10#64) 24 ∗ ptsToUninit (sp' + 0x170#64) 72 ∗
       m.Heap physAvail slotsAvail ∗ frameR) postGoal := by
  let cP := mallocPhysCost 2; let cS := mallocSlotsCost 2
  have hrb : rb_in = { rb_in with sp := sp', x24 := selfPtr, x25 := sretPtr, x26 := idx16 } := by
    clear hsimd; cases rb_in; simp_all
  rw [hrb]; clear hrb hsp_c hx24_in hx25_in hx26_in
  sym_steps
  simp only [bv_add_ofNat_add, Nat.reduceAdd, ptsTo_u64_pair]
  alloc2_spill p0 0x26c 0x278 0
  alloc2_reg   p1 0x284 0x290 1
  alloc2_spill p2 0x29c 0x2a8 2
  alloc2_spill p3 0x2b4 0x2c0 3
  alloc2_spill p4 0x2cc 0x2d8 4
  alloc2_spill p5 0x2e4 0x2f0 5
  refine reaches_perm_from_2nd
    (hk p0 p1 p2 p3 p4 p5 _ rfl rfl rfl ⟨hsimd.d9, hsimd.d10, hsimd.d11_15⟩) ?_
  dsimp only [Spill5Own, Buf2Own6, ptsToU64]
  sep_perm

set_option maxHeartbeats 400000 in
private theorem init_polys_6_11 (sp' p1 : BitVec 64)
    (physAvail slotsAvail allocSN deallocSN reallocSN : Nat)
    (frameR : SepProp) (rb0 rb1 : MachineRegs) (postGoal : BitVec 64 → SepProp)
    (hpl : SpqrPolyNextChunkPlacement pl)
    (hcode : ctx ⊢ CodeAtomLoaded polyEncoderNextChunkAtom pl)
    (hdeps : SpqrPolyExtDeps onExit pl ctx m allocSN deallocSN reallocSN)
    (hsp_align : sp'.toNat % 16 = 0) (_hsp_bnd : sp'.toNat + 0x5b0 ≤ 2 ^ 64)
    (hphys : 16 * mallocPhysCost 2 ≤ physAvail) (hslots : 16 * mallocSlotsCost 2 ≤ slotsAvail)
    (hsp_c : rb1.sp = sp') (hx22_in : rb1.x22 = p1) (hsimd : Simd9To15Preserved rb0 rb1)
    (hk : ∀ (p6 p7 p8 p9 p10 p11 : BitVec 64) (rb2 : MachineRegs),
      rb2.sp = sp' → rb2.x29 = rb1.x29 → rb2.x22 = p1 →
      rb2.x21 = p6 → rb2.x27 = p7 → rb2.x19 = p8 →
      rb2.x28 = p9 → rb2.x20 = p10 → rb2.x23 = p11 →
      Simd9To15Preserved rb0 rb2 →
      Reaches onExit (pl.atomAddr polyEncoderNextChunkAtom.id + BitVec.ofNat 64 0x38c)
        (ctx ∗ regsOwn rb2 ∗ StackBelow sp' allocSN ∗
         Buf2Own6 m.Block p6 p7 p8 p9 p10 p11 ∗
         m.Heap (physAvail - 12 * mallocPhysCost 2) (slotsAvail - 12 * mallocSlotsCost 2) ∗
         frameR) postGoal) :
    Reaches onExit (pl.atomAddr polyEncoderNextChunkAtom.id + BitVec.ofNat 64 0x2fc)
      (ctx ∗ regsOwn rb1 ∗ StackBelow sp' allocSN ∗
       m.Heap (physAvail - 6 * mallocPhysCost 2) (slotsAvail - 6 * mallocSlotsCost 2) ∗
       frameR) postGoal := by
  let cP := mallocPhysCost 2; let cS := mallocSlotsCost 2
  have hrb : rb1 = { rb1 with sp := sp', x22 := p1 } := by
    clear hsimd; cases rb1; simp_all
  rw [hrb]; clear hrb hsp_c hx22_in
  alloc2_reg p6  0x2fc 0x308 6
  alloc2_reg p7  0x314 0x320 7
  alloc2_reg p8  0x32c 0x338 8
  alloc2_reg p9  0x344 0x350 9
  alloc2_reg p10 0x35c 0x368 10
  alloc2_reg p11 0x374 0x380 11
  refine reaches_perm_from_2nd
    (hk p6 p7 p8 p9 p10 p11 _ rfl rfl rfl rfl rfl rfl rfl rfl rfl ⟨hsimd.d9, hsimd.d10, hsimd.d11_15⟩) ?_
  dsimp only [Buf2Own6]
  sep_perm

set_option maxHeartbeats 400000 in
private theorem init_polys_12_15_pack (sp' selfPtr p0 p1 p2 p3 p4 p5 p6 p7 p8 p9 p10 p11 : BitVec 64)
    (physAvail slotsAvail allocSN deallocSN reallocSN : Nat)
    (frameR : SepProp) (rb0 rb2 : MachineRegs) (postGoal : BitVec 64 → SepProp)
    (hpl : SpqrPolyNextChunkPlacement pl)
    (hcode : ctx ⊢ CodeAtomLoaded polyEncoderNextChunkAtom pl)
    (hdeps : SpqrPolyExtDeps onExit pl ctx m allocSN deallocSN reallocSN)
    (hsp_align : sp'.toNat % 16 = 0) (hsp_bnd : sp'.toNat + 0x5b0 ≤ 2 ^ 64)
    (hphys : 16 * mallocPhysCost 2 ≤ physAvail) (hslots : 16 * mallocSlotsCost 2 ≤ slotsAvail)
    (hsp_c : rb2.sp = sp') (hx22_in : rb2.x22 = p1)
    (hx21_in : rb2.x21 = p6) (hx27_in : rb2.x27 = p7) (hx19_in : rb2.x19 = p8)
    (hx28_in : rb2.x28 = p9) (hx20_in : rb2.x20 = p10) (hx23_in : rb2.x23 = p11)
    (hsimd : Simd9To15Preserved rb0 rb2)
    (hk : ∀ rb_out : MachineRegs,
      rb_out.sp = sp' → rb_out.x29 = rb2.x29 → rb_out.x14 = 0#64 →
      rb_out.x19 = selfPtr + 8#64 → rb_out.x25 = 0x7ffffffffffffffe#64 →
      rb_out.x27 = 24#64 → rb_out.simd.v4 = 0x00080008000800080008000800080008#128 →
      rb_out.simd.v9.truncate 64 = rb0.simd.v9.truncate 64 →
      rb_out.simd.v10.truncate 64 = rb0.simd.v10.truncate 64 →
      d11To15 rb_out = d11To15 rb0 →
      Reaches onExit (pl.atomAddr polyEncoderNextChunkAtom.id + BitVec.ofNat 64 0x4ac)
        (ctx ∗ regsOwn rb_out ∗ StackBelow sp' allocSN ∗
         ptsToU128 (sp' + 0x60#64) .full 0x00000000000000010000000000000000#128 ∗
         ptsToU64 (sp' + 0x88#64) .full (selfPtr + 8#64) ∗
         ptsToUninit (sp' + 0x170#64) 72 ∗
         DummyPoly1SliceOwn m.Block (sp' + 0x1e0#64) 16 ∗
         m.Heap (physAvail - 16 * mallocPhysCost 2) (slotsAvail - 16 * mallocSlotsCost 2) ∗
         frameR) postGoal) :
    Reaches onExit (pl.atomAddr polyEncoderNextChunkAtom.id + BitVec.ofNat 64 0x38c)
      (ctx ∗ regsOwn rb2 ∗ StackBelow sp' allocSN ∗
       ptsToU128 (sp' + 0x60#64) .full 0x00000000000000010000000000000000#128 ∗
       ptsToU64 (sp' + 0x88#64) .full (selfPtr + 8#64) ∗
       Spill5Own sp' p0 p2 p3 p4 p5 ∗
       ptsToUninit (sp' + 0x1e0#64) 384 ∗
       Buf2Own6 m.Block p0 p1 p2 p3 p4 p5 ∗
       Buf2Own6 m.Block p6 p7 p8 p9 p10 p11 ∗
       m.Heap (physAvail - 12 * mallocPhysCost 2) (slotsAvail - 12 * mallocSlotsCost 2) ∗
       frameR) postGoal := by
  let cP := mallocPhysCost 2; let cS := mallocSlotsCost 2
  have hrb : rb2 = { rb2 with
      sp := sp', x22 := p1, x21 := p6, x27 := p7, x19 := p8,
      x28 := p9, x20 := p10, x23 := p11 } := by
    clear hsimd; cases rb2; simp_all
  rw [hrb]; clear hrb hsp_c hx22_in hx21_in hx27_in hx19_in hx28_in hx20_in hx23_in
  alloc2_reg p12 0x38c 0x398 12
  alloc2_reg p13 0x3a4 0x3b0 13
  alloc2_reg p14 0x3bc 0x3c8 14
  alloc2_core p15 0x3d4 0x3e0 15
  sym_branch hbr_oom
  · exfalso; simp at hbr_oom; exact hne hbr_oom
  have hsum : polys16StoreSizes.sum = 384 := by decide
  rw [show (384 : Nat) = polys16StoreSizes.sum from hsum.symm,
      ptsToUninit_eq_uninitChunks sp' 0x1e0 polys16StoreSizes (by rw [hsum]; decide)]
  dsimp only [polys16StoreSizes, uninitChunks, Spill5Own, Buf2Own6]
  simp only [Nat.reduceAdd, sepConj_emp, sepConj_assoc]
  sym_steps to 0x4ac
  refine reaches_bupd_from_2nd
    (hk _ rfl rfl rfl rfl rfl rfl rfl hsimd.d9 hsimd.d10 hsimd.d11_15) ?_
  have hw1 : BitVec.zeroExtend 64 (BitVec.truncate 32 1#64) = 1#64 := rfl
  have hu64 (a w : BitVec 64) : ptsTo a .full (leBytes64 w) = ptsToU64 a .full w := rfl
  simp only [hw1, BitVec.add_assoc, ptsTo_u64_pair, ptsTo_q01_pair, hu64]
  sep_rw [pack1_dummy (block := m.Block) 0x348 p15 (slot_bnd24 hsp_bnd 0x348) 0x350 0x358]
  sep_rw [pack1_dummy (block := m.Block) 0x330 p14 (slot_bnd24 hsp_bnd 0x330) 0x338 0x340]
  sep_rw [pack1_dummy (block := m.Block) 0x318 p13 (slot_bnd24 hsp_bnd 0x318) 0x320 0x328]
  sep_rw [pack1_dummy (block := m.Block) 0x300 p12 (slot_bnd24 hsp_bnd 0x300) 0x308 0x310]
  sep_rw [pack1_dummy (block := m.Block) 0x2e8 p11 (slot_bnd24 hsp_bnd 0x2e8) 0x2f0 0x2f8]
  sep_rw [pack1_dummy (block := m.Block) 0x2d0 p10 (slot_bnd24 hsp_bnd 0x2d0) 0x2d8 0x2e0]
  sep_rw [pack1_dummy (block := m.Block) 0x2b8 p9  (slot_bnd24 hsp_bnd 0x2b8) 0x2c0 0x2c8]
  sep_rw [pack1_dummy (block := m.Block) 0x2a0 p8  (slot_bnd24 hsp_bnd 0x2a0) 0x2a8 0x2b0]
  sep_rw [pack1_dummy (block := m.Block) 0x288 p7  (slot_bnd24 hsp_bnd 0x288) 0x290 0x298]
  sep_rw [pack1_dummy (block := m.Block) 0x270 p6  (slot_bnd24 hsp_bnd 0x270) 0x278 0x280]
  sep_rw [pack1_dummy (block := m.Block) 0x258 p5  (slot_bnd24 hsp_bnd 0x258) 0x260 0x268]
  sep_rw [pack1_dummy (block := m.Block) 0x240 p4  (slot_bnd24 hsp_bnd 0x240) 0x248 0x250]
  sep_rw [pack1_dummy (block := m.Block) 0x228 p3  (slot_bnd24 hsp_bnd 0x228) 0x230 0x238]
  sep_rw [pack1_dummy (block := m.Block) 0x210 p2  (slot_bnd24 hsp_bnd 0x210) 0x218 0x220]
  sep_rw [pack1_dummy (block := m.Block) 0x1f8 p1  (slot_bnd24 hsp_bnd 0x1f8) 0x200 0x208]
  sep_rw [pack1_dummy (block := m.Block) 0x1e0 p0  (slot_bnd24 hsp_bnd 0x1e0) 0x1e8 0x1f0]
  refine Entails.trans
    (show _ ⊢ Spill5Own sp' p0 p2 p3 p4 p5 ∗
      (StackBelow sp' allocSN ∗
       ptsToU128 (sp' + 0x60#64) .full 0x00000000000000010000000000000000#128 ∗
       ptsToU64 (sp' + 0x88#64) .full (selfPtr + 8#64) ∗
       DummyPoly1SliceOwn m.Block (sp' + 0x1e0#64) 16 ∗
       m.Heap (physAvail - 16 * cP) (slotsAvail - 16 * cS) ∗ frameR) by
      dsimp only [Spill5Own, DummyPoly1SliceOwn]
      simp only [BitVec.add_assoc, sepConj_emp]
      sep_perm)
    (Entails.trans (sepConj_mono_left _ (spill5_to_uninit sp' p0 p2 p3 p4 p5))
      (Entails.trans (bupd_frame_r _ _) (bupd_mono (by sep_perm))))

/-- Top-level block contract for `0x0264 .. 0x04ac` (16-slot `Poly::zero()` staging init). -/
theorem next_chunk_init_polys16 (sp' selfPtr sretPtr idx16 : BitVec 64)
    (physAvail slotsAvail allocSN deallocSN reallocSN : Nat)
    (frameR : SepProp) (rb_in : MachineRegs) (postGoal : BitVec 64 → SepProp)
    (hpl : SpqrPolyNextChunkPlacement pl)
    (hcode : ctx ⊢ CodeAtomLoaded polyEncoderNextChunkAtom pl)
    (hdeps : SpqrPolyExtDeps onExit pl ctx m allocSN deallocSN reallocSN)
    (hsp_align : sp'.toNat % 16 = 0) (hsp_bnd : sp'.toNat + 0x5b0 ≤ 2 ^ 64)
    (hphys : 16 * mallocPhysCost 2 ≤ physAvail) (hslots : 16 * mallocSlotsCost 2 ≤ slotsAvail)
    (hsp_c : rb_in.sp = sp') (hx24 : rb_in.x24 = selfPtr)
    (hx25 : rb_in.x25 = sretPtr) (hx26 : rb_in.x26 = idx16)
    (hk : ∀ rb_out : MachineRegs,
      rb_out.sp = sp' → rb_out.x29 = rb_in.x29 → rb_out.x14 = 0#64 →
      rb_out.x19 = selfPtr + 8#64 → rb_out.x25 = 0x7ffffffffffffffe#64 →
      rb_out.x27 = 24#64 → rb_out.simd.v4 = 0x00080008000800080008000800080008#128 →
      rb_out.simd.v9.truncate 64 = rb_in.simd.v9.truncate 64 →
      rb_out.simd.v10.truncate 64 = rb_in.simd.v10.truncate 64 →
      d11To15 rb_out = d11To15 rb_in →
      Reaches onExit (pl.atomAddr polyEncoderNextChunkAtom.id + BitVec.ofNat 64 0x4ac)
        (ctx ∗ regsOwn rb_out ∗ StackBelow sp' allocSN ∗
         ptsToU64 (sp' + 0x10#64) .full idx16 ∗
         ptsToU64 (sp' + 0x18#64) .full sretPtr ∗
         ptsToU64 (sp' + 0x20#64) .full selfPtr ∗
         ptsToU128 (sp' + 0x60#64) .full 0x00000000000000010000000000000000#128 ∗
         ptsToU64 (sp' + 0x88#64) .full (selfPtr + 8#64) ∗
         ptsToUninit (sp' + 0x170#64) 72 ∗
         DummyPoly1SliceOwn m.Block (sp' + 0x1e0#64) 16 ∗
         m.Heap (physAvail - 16 * mallocPhysCost 2) (slotsAvail - 16 * mallocSlotsCost 2) ∗
         frameR) postGoal) :
    Reaches onExit (pl.atomAddr polyEncoderNextChunkAtom.id + BitVec.ofNat 64 0x264)
      (ctx ∗ regsOwn rb_in ∗ StackBelow sp' allocSN ∗
       ptsToUninit (sp' + 0x10#64) 24 ∗
       ptsToU128 (sp' + 0x60#64) .full 0x00000000000000010000000000000000#128 ∗
       ptsToU64 (sp' + 0x88#64) .full (selfPtr + 8#64) ∗
       ptsToUninit (sp' + 0x170#64) 72 ∗
       ptsToUninit (sp' + 0x1e0#64) 384 ∗
       m.Heap physAvail slotsAvail ∗ frameR) postGoal := by
  refine Reaches.mono_pre (by sep_perm)
    (init_polys_0_5 m sp' selfPtr sretPtr idx16 physAvail slotsAvail allocSN deallocSN reallocSN
      (ptsToU128 (sp' + 0x60#64) .full 0x00000000000000010000000000000000#128 ∗
       ptsToU64 (sp' + 0x88#64) .full (selfPtr + 8#64) ∗
       ptsToUninit (sp' + 0x1e0#64) 384 ∗ frameR)
      rb_in rb_in postGoal hpl hcode hdeps hsp_align hsp_bnd hphys hslots
      hsp_c hx24 hx25 hx26 (simd9To15_refl rb_in)
      fun p0 p1 p2 p3 p4 p5 rb1 hsp1 hx29_1 hx22_1 hsimd1 => ?_)
  refine Reaches.mono_pre (by sep_perm)
    (init_polys_6_11 m sp' p1 physAvail slotsAvail allocSN deallocSN reallocSN
      (ptsToU64 (sp' + 0x10#64) .full idx16 ∗
       ptsToU64 (sp' + 0x18#64) .full sretPtr ∗
       ptsToU64 (sp' + 0x20#64) .full selfPtr ∗
       Spill5Own sp' p0 p2 p3 p4 p5 ∗
       Buf2Own6 m.Block p0 p1 p2 p3 p4 p5 ∗
       ptsToU128 (sp' + 0x60#64) .full 0x00000000000000010000000000000000#128 ∗
       ptsToU64 (sp' + 0x88#64) .full (selfPtr + 8#64) ∗
       ptsToUninit (sp' + 0x1e0#64) 384 ∗ frameR)
      rb_in rb1 postGoal hpl hcode hdeps hsp_align hsp_bnd hphys hslots
      hsp1 hx22_1 hsimd1
      fun p6 p7 p8 p9 p10 p11 rb2 hsp2 hx29_2 hx22_2 hx21_2 hx27_2 hx19_2 hx28_2 hx20_2 hx23_2 hsimd2 => ?_)
  refine Reaches.mono_pre (by sep_perm)
    (init_polys_12_15_pack m sp' selfPtr p0 p1 p2 p3 p4 p5 p6 p7 p8 p9 p10 p11
      physAvail slotsAvail allocSN deallocSN reallocSN
      (ptsToU64 (sp' + 0x10#64) .full idx16 ∗
       ptsToU64 (sp' + 0x18#64) .full sretPtr ∗
       ptsToU64 (sp' + 0x20#64) .full selfPtr ∗ frameR)
      rb_in rb2 postGoal hpl hcode hdeps hsp_align hsp_bnd hphys hslots
      hsp2 hx22_2 hx21_2 hx27_2 hx19_2 hx28_2 hx20_2 hx23_2 hsimd2
      fun rb_out hsp_o hx29_o hx14_o hx19_o hx25_o hx27_o hv4_o hd9_o hd10_o hd11_o => ?_)
  refine Reaches.mono_pre (by sep_perm)
    (hk rb_out hsp_o (hx29_o.trans (hx29_2.trans hx29_1)) hx14_o hx19_o hx25_o hx27_o hv4_o hd9_o hd10_o hd11_o)

end InitStages

end LibsignalBinary.Proofs.Spqr.PolyNextChunkInit
