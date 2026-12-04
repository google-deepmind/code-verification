/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import ProofLib
public import VerifiedLibraries.Mallocng
public import VerifiedLibraries.RustStd
public import LibsignalBinary.Specifications.LibsignalSpqrV1.Poly
public import LibsignalBinary.Proofs.Common.AllocIfaceDefs
public import LibsignalBinary.Proofs.Spqr.Defs -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Spqr.Gf16Accel -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Spqr.PolyBase -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Spqr.PolyDropBase -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Spqr.PolyDrop16 -- proof-setup: allow-public-import
public import GeneratedLean.SpqrAtoms -- proof-setup: allow-public-import

/-!
# SPQR v1.6.0 Polynomial Drop Glues (`LibsignalBinary.Proofs.Spqr.PolyDrop`)

Re-exports the 16-way slice & `PolyEncoder` drop glues from `PolyDropBase` / `PolyDrop16` and proves
the `0-sorry` `AbiCallOk` (`Reaches`) contract for `core::ptr::drop_in_place::<pqrpb::PolynomialEncoder>`
(`dropGlueProtoPolyEncoderAtom`).
-/

set_option autoImplicit false

public section

namespace LibsignalBinary.Proofs.Spqr.PolyDrop

open Arm64
open Arm64.Process (ProcessOutcome)
open Carbon (
  AbiSpec AbiCallOk SepProp SepPersistent Entails MachineRegs CalleeSavedPreserved
  emp ptsTo ptsToU32 ptsToU64 ptsToUninit regsOwn StackBelow Reaches
  sepConj_assoc emp_sepConj sepConj_mono_right
  sepExists_sepConj_left
  ptsTo_append ptsToUninit_add ptsToUninit_zero
)
open Carbon.ObjLink (LinkPlacement CodeAtomLoaded)
open VerifiedLibraries.Mallocng (MallocngIface freeBlockBudgetSpec)
open VerifiedLibraries.RustStd (rustDeallocSym)
open CryptoVerification.LibsignalSpqrV1 (ProtoPolynomialEncoder)
open LibsignalBinary.Proofs.Common.AllocIfaceDefs (
  unifiedRdlDeallocNoRefundSpec
  unifiedRdlDeallocNoRefundSpec_frameX16 unifiedRdlDeallocNoRefundSpec_frameX30
)
open LibsignalBinary.Proofs.Spqr.Defs (
  SpqrByteVecSliceOwn SpqrNestedByteVecOwn ProtoPolyEncoderOwn
)
open LibsignalBinary.Proofs.Spqr.Gf16Accel (
  reaches_pure_4th
)
open LibsignalBinary.Proofs.Spqr.PolyBase (
  dropGlueProtoPolyEncoderAtom
)
open LibsignalBinary.Proofs.Spqr.PolyDropBase (
  SpqrDropPlacement SpqrDropCodeCtx dealloc_noRefund_of_mallocng
  DropSliceReady byteVecSliceOwn_to_dropSliceReady_gen
  merge_slot_uninit join_slot_bupd bupd_rest dropSliceReady_zero
  unpack_dropSlotReady5 proto_hdr56_to_uninit
  cap_ofNat64_eq_zero_iff callee_saved_regs_eq cs_trans mul24_cap_toNat
)

export LibsignalBinary.Proofs.Spqr.PolyDropBase (
  SpqrDropPlacement SpqrDropCodeCtx
)
export LibsignalBinary.Proofs.Spqr.PolyDrop16 (
  dropGlueFlat16Spec dropGluePolyEncoderSpec
  drop_glue_poly16_atom_ok drop_glue_sorted_set16_atom_ok drop_glue_poly_encoder_atom_ok
)
export LibsignalBinary.Proofs.Spqr.PolyDrop16 (
  dropGlueFlat16UnifiedSpec dropGluePolyEncoderUnifiedSpec
  drop_glue_poly16_unified_atom_ok drop_glue_sorted_set16_unified_atom_ok
  drop_glue_poly_encoder_unified_atom_ok
)

attribute [local simp] unifiedRdlDeallocNoRefundSpec_frameX16 unifiedRdlDeallocNoRefundSpec_frameX30

private theorem mono_rest {onExit : ProcessOutcome → Prop} {pc : BitVec 64}
    {ctx : SepProp} {rb_cur : MachineRegs} {P_rest Q_rest : SepProp}
    {post : BitVec 64 → SepProp}
    (hreach : Reaches onExit pc (ctx ∗ regsOwn rb_cur ∗ Q_rest) post)
    (hmono : P_rest ⊢ Q_rest) :
    Reaches onExit pc (ctx ∗ regsOwn rb_cur ∗ P_rest) post :=
  Reaches.mono_pre (sepConj_mono_right _ (sepConj_mono_right _ hmono)) hreach

/-! ## 1. Inner `Vec<u8>` Deallocation Loops (`0x30` & `0x80`) -/

private theorem inner_off0 (k : Nat) : k * 24 + 24 = (k + 0 + 1) * 24 := by omega

private theorem inner_addr_next0 (outerBuf : BitVec 64) (k : Nat) :
    outerBuf + BitVec.ofNat 64 (k * 24) + 24#64 =
      outerBuf + BitVec.ofNat 64 ((k + 0 + 1) * 24) := by
  rw [BitVec.add_assoc, ← inner_off0 k, BitVec.ofNat_add]

private theorem inner_x22_32 (outerBuf : BitVec 64) (k : Nat) :
    outerBuf + BitVec.ofNat 64 (k * 24) + 32#64 =
      outerBuf + BitVec.ofNat 64 ((k + 0 + 1) * 24) + 8#64 := by
  rw [← inner_addr_next0 outerBuf k, BitVec.add_assoc (outerBuf + BitVec.ofNat 64 (k * 24))]
  rfl

private theorem inner_off1 (k : Nat) : k * 24 + 24 = (k + 1) * 24 := by omega

private theorem inner_sub1 (r : Nat) :
    BitVec.ofNat 64 (r + 2) - 1#64 = BitVec.ofNat 64 (r + 1) := by
  change BitVec.ofNat 64 ((r + 1) + 1) - BitVec.ofNat 64 1 = BitVec.ofNat 64 (r + 1)
  rw [BitVec.ofNat_add, BitVec.add_sub_cancel]

private theorem inner_ne_one {k r : Nat} (hlt63 : k + (r + 1) + 1 < 2 ^ 63) :
    (BitVec.ofNat 64 (r + 2) == 1#64) = false := by
  rw [beq_eq_false_iff_ne]; intro heq
  have ht := congrArg BitVec.toNat heq
  rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega : r + 2 < 2 ^ 64)] at ht
  change r + 2 = 1 at ht
  omega

private theorem inner_bnd_k1 {baseNat k r n : Nat}
    (hbnd : baseNat + (k + (r + 1) + 1) * 24 ≤ n) :
    baseNat + (k + 1) * 24 ≤ n :=
  Nat.le_trans
    (Nat.add_le_add_left
      (Nat.mul_le_mul_right 24 (Nat.add_le_add_right (Nat.le_add_right k (r + 1)) 1)) baseNat)
    hbnd

private theorem inner_addr_next (outerBuf : BitVec 64) (k : Nat) :
    outerBuf + BitVec.ofNat 64 (k * 24) + 24#64 =
      outerBuf + BitVec.ofNat 64 ((k + 1) * 24) := by
  rw [BitVec.add_assoc, ← inner_off1 k, BitVec.ofNat_add]

private theorem inner_x22_next (outerBuf : BitVec 64) (k : Nat) :
    outerBuf + BitVec.ofNat 64 (k * 24) + 32#64 =
      outerBuf + BitVec.ofNat 64 ((k + 1) * 24) + 8#64 := by
  rw [← inner_addr_next outerBuf k, BitVec.add_assoc (outerBuf + BitVec.ofNat 64 (k * 24))]
  rfl

private theorem inner_idx_eq (k r : Nat) : (k + 1) + r + 1 = k + (r + 1) + 1 := by omega

private theorem inner_bnd_ih {baseNat k r : Nat}
    (hbnd : baseNat + (k + (r + 1) + 1) * 24 ≤ 2 ^ 64) :
    baseNat + ((k + 1) + r + 1) * 24 ≤ 2 ^ 64 := by
  rwa [inner_idx_eq k r]

private theorem inner_lt63_ih {k r : Nat} (hlt63 : k + (r + 1) + 1 < 2 ^ 63) :
    (k + 1) + r + 1 < 2 ^ 63 := by
  rwa [inner_idx_eq k r]

-- Local macro generating the inductive proof for both identical inner `Vec<u8>` loops
-- (`0x30 -> 0x48` for `pb.pts` and `0x80 -> 0x98` for `pb.polys`).
set_option hygiene false in
local macro "prove_proto_inner_loop" hvenIdent:ident : tactic => `(tactic| (
  intro rem
  induction rem with
  | zero =>
    intro k rb_cur hbnd _hlt63 hx19 hx20 hx21 hx22 hsp_eq hdone
    have hrb_eq : rb_cur = { rb_cur with
        x19 := pbPtr, x20 := outerBuf, x21 := 1#64,
        x22 := outerBuf + BitVec.ofNat 64 (k * 24) + 8#64, sp := spFrame } := by
      cases rb_cur; dsimp only at hx19 hx20 hx21 hx22 hsp_eq
      subst hx19 hx20 hx21 hx22 hsp_eq; rfl
    rw [hrb_eq]; clear hrb_eq
    refine unpack_dropSlotReady5 fun cap bufPtr lenWord _h24 hcap63 _hreq63 hne => ?_
    clear _h24 _hreq63
    rw [dropSliceReady_zero]
    have _hv := $hvenIdent
    have hx22_32 := inner_x22_32 outerBuf k
    generalize hsl : outerBuf + BitVec.ofNat 64 (k * 24) = slotPtr
    sym_steps
    sym_branch hcbz
    · have hcap0 : cap = 0 := (cap_ofNat64_eq_zero_iff hcap63).mp hcbz
      subst hcap0
      simp only [↓reduceIte, emp_sepConj]
      sym_steps
      subst hsl
      refine join_slot_bupd ?_ hdone ?_
      · constructor <;> first | rfl | exact hx22_32
      · sep_rw [merge_slot_uninit outerBuf (outerBuf + BitVec.ofNat 64 (k * 24))
          0#64 bufPtr lenWord (k * 24) ((k + 0 + 1) * 24) rfl (inner_off0 k) hbnd]
        sep_cancel
    · have hcap0 : cap ≠ 0 := by rintro rfl; simp at hcbz
      simp only [hcap0, ↓reduceIte, Nat.mul_one]
      sym_steps
      have hdealloc := hdealloc_ok bufPtr cap physAvail slotsAvail
      sym_call hdealloc
      sym_steps
      subst hsl
      refine join_slot_bupd ?_ hdone ?_
      · repeat (cases ‹CalleeSavedPreserved _ _›)
        constructor <;> first | rfl | exact hx22_32 | (try dsimp only at *; simp only [*])
      · sep_rw [merge_slot_uninit outerBuf (outerBuf + BitVec.ofNat 64 (k * 24))
          (BitVec.ofNat 64 cap) bufPtr lenWord (k * 24) ((k + 0 + 1) * 24) rfl (inner_off0 k) hbnd]
        sep_frame
  | succ r ih =>
    intro k rb_cur hbnd hlt63 hx19 hx20 hx21 hx22 hsp_eq hdone
    have hrb_eq : rb_cur = { rb_cur with
        x19 := pbPtr, x20 := outerBuf, x21 := BitVec.ofNat 64 (r + 2),
        x22 := outerBuf + BitVec.ofNat 64 (k * 24) + 8#64, sp := spFrame } := by
      cases rb_cur; dsimp only at hx19 hx20 hx21 hx22 hsp_eq
      subst hx19 hx20 hx21 hx22 hsp_eq; rfl
    rw [hrb_eq]; clear hrb_eq
    refine unpack_dropSlotReady5 fun cap bufPtr lenWord _h24 hcap63 _hreq63 hne => ?_
    clear _h24 _hreq63
    have _hv := $hvenIdent
    have hsub1 := inner_sub1 r
    have hne_one := inner_ne_one hlt63
    have hbnd_k1 := inner_bnd_k1 hbnd
    have hx22_next := inner_x22_next outerBuf k
    have hbnd_ih := inner_bnd_ih hbnd
    have hlt63_ih := inner_lt63_ih hlt63
    rw [inner_addr_next outerBuf k]
    generalize hsl : outerBuf + BitVec.ofNat 64 (k * 24) = slotPtr
    generalize hcnt : BitVec.ofNat 64 (r + 2) = cnt
    sym_steps
    sym_branch hcbz
    · have hcap0 : cap = 0 := (cap_ofNat64_eq_zero_iff hcap63).mp hcbz
      subst hcap0
      simp only [↓reduceIte, emp_sepConj]
      sym_steps
      sym_branch hbeq
      · exfalso
        subst hcnt
        simp [hne_one] at hbeq
      · subst hcnt hsl
        refine bupd_rest
          (StackBelow spFrame deallocSN ∗
            ptsToUninit outerBuf ((k + 1) * 24) ∗
            DropSliceReady Block 1 (outerBuf + BitVec.ofNat 64 ((k + 1) * 24)) (r + 1) ∗
            Heap physAvail slotsAvail ∗ frameR) ?_ ?_
        · sep_rw [merge_slot_uninit outerBuf (outerBuf + BitVec.ofNat 64 (k * 24))
            0#64 bufPtr lenWord (k * 24) ((k + 1) * 24) rfl (inner_off1 k) hbnd_k1]
          sep_cancel
        · refine ih (k + 1) _ hbnd_ih hlt63_ih rfl rfl hsub1 hx22_next rfl ?_
          intro rb_done hcs_done
          rw [inner_idx_eq k r] at hcs_done ⊢
          exact hdone rb_done (cs_trans (by constructor <;> rfl) hcs_done)
    · have hcap0 : cap ≠ 0 := by rintro rfl; simp at hcbz
      simp only [hcap0, ↓reduceIte, Nat.mul_one]
      sym_steps
      have hdealloc := hdealloc_ok bufPtr cap physAvail slotsAvail
      sym_call hdealloc
      sym_steps
      sym_branch hbeq
      · exfalso
        subst hcnt
        simp [hne_one] at hbeq
      · subst hcnt hsl
        refine bupd_rest
          (StackBelow spFrame deallocSN ∗
            ptsToUninit outerBuf ((k + 1) * 24) ∗
            DropSliceReady Block 1 (outerBuf + BitVec.ofNat 64 ((k + 1) * 24)) (r + 1) ∗
            Heap physAvail slotsAvail ∗ frameR) ?_ ?_
        · sep_rw [merge_slot_uninit outerBuf (outerBuf + BitVec.ofNat 64 (k * 24))
            (BitVec.ofNat 64 cap) bufPtr lenWord (k * 24) ((k + 1) * 24) rfl (inner_off1 k) hbnd_k1]
          sep_frame
        · refine ih (k + 1) _ hbnd_ih hlt63_ih rfl rfl hsub1 hx22_next rfl ?_
          intro rb_done hcs_done
          rw [inner_idx_eq k r] at hcs_done ⊢
          exact hdone rb_done (cs_trans (by
            repeat (cases ‹CalleeSavedPreserved _ _›)
            constructor <;> first | rfl | (try dsimp only at *; simp only [*])) hcs_done)
))

set_option maxHeartbeats 300000 in
private theorem proto_enc_pts_inner_loop {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx]
    (Heap : Nat → Nat → SepProp) (Block : BitVec 64 → Nat → SepProp)
    (pbPtr outerBuf spFrame : BitVec 64) (physAvail slotsAvail deallocSN : Nat)
    (frameR : SepProp) (postGoal : BitVec 64 → SepProp)
    (hven40 : pl.veneerAt dropGlueProtoPolyEncoderAtom.id 0x40 = none)
    (hcode : ctx ⊢ CodeAtomLoaded dropGlueProtoPolyEncoderAtom pl)
    (hdealloc_ok : ∀ (ptr : BitVec 64) (req phys slots : Nat),
      AbiCallOk onExit (pl.symAddr rustDeallocSym) ctx
        (unifiedRdlDeallocNoRefundSpec Heap Block ptr req phys slots deallocSN))
    (hsp_frame : spFrame.toNat % 16 = 0) :
    ∀ (rem k : Nat) (rb_cur : MachineRegs),
      outerBuf.toNat + (k + rem + 1) * 24 ≤ 2 ^ 64 →
      k + rem + 1 < 2 ^ 63 →
      rb_cur.x19 = pbPtr →
      rb_cur.x20 = outerBuf →
      rb_cur.x21 = BitVec.ofNat 64 (rem + 1) →
      rb_cur.x22 = outerBuf + BitVec.ofNat 64 (k * 24) + 8#64 →
      rb_cur.sp = spFrame →
      (∀ rb_done : MachineRegs,
        CalleeSavedPreserved
          { rb_cur with
            x19 := pbPtr, x20 := outerBuf, x21 := 0#64,
            x22 := outerBuf + BitVec.ofNat 64 ((k + rem + 1) * 24) + 8#64, sp := spFrame }
          rb_done →
        Reaches onExit (pl.atomAddr dropGlueProtoPolyEncoderAtom.id + BitVec.ofNat 64 0x48)
          (ctx ∗ regsOwn rb_done ∗ StackBelow spFrame deallocSN ∗
            ptsToUninit outerBuf ((k + rem + 1) * 24) ∗ Heap physAvail slotsAvail ∗ frameR)
          postGoal) →
      Reaches onExit (pl.atomAddr dropGlueProtoPolyEncoderAtom.id + BitVec.ofNat 64 0x30)
        (ctx ∗ regsOwn rb_cur ∗ StackBelow spFrame deallocSN ∗
          ptsToUninit outerBuf (k * 24) ∗
          DropSliceReady Block 1 (outerBuf + BitVec.ofNat 64 (k * 24)) (rem + 1) ∗
          Heap physAvail slotsAvail ∗ frameR)
        postGoal := by
  prove_proto_inner_loop hven40

set_option maxHeartbeats 300000 in
private theorem proto_enc_polys_inner_loop {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx]
    (Heap : Nat → Nat → SepProp) (Block : BitVec 64 → Nat → SepProp)
    (pbPtr outerBuf spFrame : BitVec 64) (physAvail slotsAvail deallocSN : Nat)
    (frameR : SepProp) (postGoal : BitVec 64 → SepProp)
    (hven90 : pl.veneerAt dropGlueProtoPolyEncoderAtom.id 0x90 = none)
    (hcode : ctx ⊢ CodeAtomLoaded dropGlueProtoPolyEncoderAtom pl)
    (hdealloc_ok : ∀ (ptr : BitVec 64) (req phys slots : Nat),
      AbiCallOk onExit (pl.symAddr rustDeallocSym) ctx
        (unifiedRdlDeallocNoRefundSpec Heap Block ptr req phys slots deallocSN))
    (hsp_frame : spFrame.toNat % 16 = 0) :
    ∀ (rem k : Nat) (rb_cur : MachineRegs),
      outerBuf.toNat + (k + rem + 1) * 24 ≤ 2 ^ 64 →
      k + rem + 1 < 2 ^ 63 →
      rb_cur.x19 = pbPtr →
      rb_cur.x20 = outerBuf →
      rb_cur.x21 = BitVec.ofNat 64 (rem + 1) →
      rb_cur.x22 = outerBuf + BitVec.ofNat 64 (k * 24) + 8#64 →
      rb_cur.sp = spFrame →
      (∀ rb_done : MachineRegs,
        CalleeSavedPreserved
          { rb_cur with
            x19 := pbPtr, x20 := outerBuf, x21 := 0#64,
            x22 := outerBuf + BitVec.ofNat 64 ((k + rem + 1) * 24) + 8#64, sp := spFrame }
          rb_done →
        Reaches onExit (pl.atomAddr dropGlueProtoPolyEncoderAtom.id + BitVec.ofNat 64 0x98)
          (ctx ∗ regsOwn rb_done ∗ StackBelow spFrame deallocSN ∗
            ptsToUninit outerBuf ((k + rem + 1) * 24) ∗ Heap physAvail slotsAvail ∗ frameR)
          postGoal) →
      Reaches onExit (pl.atomAddr dropGlueProtoPolyEncoderAtom.id + BitVec.ofNat 64 0x80)
        (ctx ∗ regsOwn rb_cur ∗ StackBelow spFrame deallocSN ∗
          ptsToUninit outerBuf (k * 24) ∗
          DropSliceReady Block 1 (outerBuf + BitVec.ofNat 64 (k * 24)) (rem + 1) ∗
          Heap physAvail slotsAvail ∗ frameR)
        postGoal := by
  prove_proto_inner_loop hven90

/-! ## 2. `pqrpb::PolynomialEncoder` Drop Glue (`dropGlueProtoPolyEncoderAtom`) -/

/-- Parametric AAPCS64 contract for `core::ptr::drop_in_place::<pqrpb::PolynomialEncoder>`
(`dropGlueProtoPolyEncoderAtom`). -/
@[expose] def dropGlueProtoPolyEncoderUnifiedSpec
    (Heap : Nat → Nat → SepProp) (Block : BitVec 64 → Nat → SepProp)
    (pbPtr : BitVec 64)
    (pb : ProtoPolynomialEncoder) (physAvail slotsAvail deallocSN : Nat) : AbiSpec where
  stackNeed := 48 + deallocSN
  pre := fun rb =>
    ⌜rb.x0 = pbPtr⌝ ∗
    ProtoPolyEncoderOwn Block pbPtr .full pb ∗
    Heap physAvail slotsAvail
  post := fun _ _ =>
    ptsToUninit pbPtr 0x38 ∗
    Heap physAvail slotsAvail

theorem dropGlueProtoPolyEncoderUnifiedSpec_frameX16
    (Heap : Nat → Nat → SepProp) (Block : BitVec 64 → Nat → SepProp)
    (pbPtr : BitVec 64)
    (pb : ProtoPolynomialEncoder) (physAvail slotsAvail deallocSN : Nat) :
    (dropGlueProtoPolyEncoderUnifiedSpec Heap Block pbPtr pb physAvail slotsAvail deallocSN).FrameX16 :=
  ⟨fun _ _ => rfl, fun _ _ _ => rfl⟩

theorem dropGlueProtoPolyEncoderUnifiedSpec_frameX30
    (Heap : Nat → Nat → SepProp) (Block : BitVec 64 → Nat → SepProp)
    (pbPtr : BitVec 64)
    (pb : ProtoPolynomialEncoder) (physAvail slotsAvail deallocSN : Nat) :
    (dropGlueProtoPolyEncoderUnifiedSpec Heap Block pbPtr pb physAvail slotsAvail deallocSN).FrameX30 :=
  ⟨fun _ _ => rfl, fun _ _ _ => rfl⟩

/-- AAPCS64 contract for `core::ptr::drop_in_place::<pqrpb::PolynomialEncoder>`
(`dropGlueProtoPolyEncoderAtom`). -/
@[expose] def dropGlueProtoPolyEncoderSpec {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    (m : MallocngIface onExit pl) (pbPtr : BitVec 64)
    (pb : ProtoPolynomialEncoder) (physAvail slotsAvail deallocSN : Nat) : AbiSpec where
  stackNeed := 48 + deallocSN
  pre := fun rb =>
    ⌜rb.x0 = pbPtr⌝ ∗
    ProtoPolyEncoderOwn m.Block pbPtr .full pb ∗
    m.Heap physAvail slotsAvail
  post := fun _ _ =>
    ptsToUninit pbPtr 0x38 ∗
    m.Heap physAvail slotsAvail

theorem dropGlueProtoPolyEncoderSpec_frameX16 {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    (m : MallocngIface onExit pl) (pbPtr : BitVec 64)
    (pb : ProtoPolynomialEncoder) (physAvail slotsAvail deallocSN : Nat) :
    (dropGlueProtoPolyEncoderSpec m pbPtr pb physAvail slotsAvail deallocSN).FrameX16 :=
  ⟨fun _ _ => rfl, fun _ _ _ => rfl⟩

theorem dropGlueProtoPolyEncoderSpec_frameX30 {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    (m : MallocngIface onExit pl) (pbPtr : BitVec 64)
    (pb : ProtoPolynomialEncoder) (physAvail slotsAvail deallocSN : Nat) :
    (dropGlueProtoPolyEncoderSpec m pbPtr pb physAvail slotsAvail deallocSN).FrameX30 :=
  ⟨fun _ _ => rfl, fun _ _ _ => rfl⟩

set_option maxHeartbeats 400000 in
/-- Parametric atom-level `AbiCallOk` for `core::ptr::drop_in_place::<pqrpb::PolynomialEncoder>`
(`dropGlueProtoPolyEncoderAtom`). -/
theorem drop_glue_proto_poly_encoder_unified_atom_ok {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx]
    (Heap : Nat → Nat → SepProp) (Block : BitVec 64 → Nat → SepProp)
    (pbPtr : BitVec 64)
    (pb : ProtoPolynomialEncoder) (physAvail slotsAvail deallocSN : Nat)
    (hpl : SpqrDropPlacement pl)
    (hcode : ctx ⊢ CodeAtomLoaded dropGlueProtoPolyEncoderAtom pl)
    (hdealloc_ok : ∀ (ptr : BitVec 64) (req phys slots : Nat),
      AbiCallOk onExit (pl.symAddr rustDeallocSym) ctx
        (unifiedRdlDeallocNoRefundSpec Heap Block ptr req phys slots deallocSN)) :
    AbiCallOk onExit (pl.atomAddr dropGlueProtoPolyEncoderAtom.id) ctx
      (dropGlueProtoPolyEncoderUnifiedSpec Heap Block pbPtr pb physAvail slotsAvail deallocSN) := by
  apply AbiCallOk.of_exact_stack
  intro rb hsp
  dsimp only [dropGlueProtoPolyEncoderUnifiedSpec]
  refine reaches_pure_4th fun hx0 => ?_
  subst hx0
  set pbPtr := rb.x0
  set postGoal : BitVec 64 → SepProp := fun pc' =>
    ⌜pc' = rb.x30⌝ ∗ ∃ₛ rb', ⌜CalleeSavedPreserved rb rb'⌝ ∗
      regsOwn rb' ∗ StackBelow rb.sp (48 + deallocSN) ∗
      (ptsToUninit pbPtr 0x38 ∗ Heap physAvail slotsAvail)
  have hfront :
      (ctx ∗ regsOwn rb ∗ StackBelow rb.sp (48 + deallocSN) ∗
        (ProtoPolyEncoderOwn Block pbPtr .full pb ∗ Heap physAvail slotsAvail)) =
      (ProtoPolyEncoderOwn Block pbPtr .full pb ∗
        (ctx ∗ regsOwn rb ∗ StackBelow rb.sp (48 + deallocSN) ∗ Heap physAvail slotsAvail)) := by
    sep_perm
  rw [hfront]
  unfold ProtoPolyEncoderOwn
  rw [sepExists_sepConj_left]
  refine Reaches.exists_left fun pad => ?_
  rw [sepConj_assoc]
  refine Reaches.pure_left fun ⟨hbnd56, hpad4⟩ => ?_
  unfold SpqrNestedByteVecOwn
  rw [sepConj_assoc, sepExists_sepConj_left]
  refine Reaches.exists_left fun cap1 => ?_
  rw [sepExists_sepConj_left]
  refine Reaches.exists_left fun buf1 => ?_
  simp only [↓reduceIte]
  rw [sepConj_assoc]
  refine Reaches.pure_left fun ⟨_, hle1, _hreq1, hne1, _, hbnd1⟩ => ?_
  refine Reaches.mono_pre
    (P' := (∃ₛ cap2 : Nat, ∃ₛ buf2 : BitVec 64,
        ⌜(pbPtr + 0x18#64).toNat + 24 ≤ 2 ^ 64 ∧ pb.polys.length ≤ cap2 ∧ cap2 * 24 < 2 ^ 63 ∧
          buf2 ≠ 0#64 ∧ buf2.toNat % 8 = 0 ∧ buf2.toNat + cap2 * 24 ≤ 2 ^ 64⌝ ∗
        ptsToU64 (pbPtr + 0x18#64) .full (BitVec.ofNat 64 cap2) ∗
        ptsToU64 ((pbPtr + 0x18#64) + 8#64) .full buf2 ∗
        ptsToU64 ((pbPtr + 0x18#64) + 16#64) .full (BitVec.ofNat 64 pb.polys.length) ∗
        (if cap2 = 0 then emp
         else SpqrByteVecSliceOwn Block buf2 .full pb.polys ∗
           ptsToUninit (buf2 + BitVec.ofNat 64 (pb.polys.length * 24)) ((cap2 - pb.polys.length) * 24) ∗
           Block buf2 (cap2 * 24))) ∗
      (ctx ∗ regsOwn rb ∗ StackBelow rb.sp (48 + deallocSN) ∗ Heap physAvail slotsAvail ∗
        ptsToU64 pbPtr .full (BitVec.ofNat 64 cap1) ∗
        ptsToU64 (pbPtr + 8#64) .full buf1 ∗
        ptsToU64 (pbPtr + 16#64) .full (BitVec.ofNat 64 pb.pts.length) ∗
        (if cap1 = 0 then emp
         else SpqrByteVecSliceOwn Block buf1 .full pb.pts ∗
           ptsToUninit (buf1 + BitVec.ofNat 64 (pb.pts.length * 24)) ((cap1 - pb.pts.length) * 24) ∗
           Block buf1 (cap1 * 24)) ∗
        ptsToU32 (pbPtr + 0x30#64) .full pb.idx ∗
        ptsTo (pbPtr + 0x34#64) .full pad))
    (by sep_perm) ?_
  rw [sepExists_sepConj_left]
  refine Reaches.exists_left fun cap2 => ?_
  rw [sepExists_sepConj_left]
  refine Reaches.exists_left fun buf2 => ?_
  rw [sepConj_assoc]
  refine Reaches.pure_left fun ⟨_, hle2, _hreq2, hne2, _, hbnd2⟩ => ?_
  have ha20 : (pbPtr + 0x18#64) + 8#64 = pbPtr + 0x20#64 := by rw [BitVec.add_assoc]; rfl
  have ha28 : (pbPtr + 0x18#64) + 16#64 = pbPtr + 0x28#64 := by rw [BitVec.add_assoc]; rfl
  rw [ha20, ha28]
  have hpair1 :
      ptsTo (pbPtr + 8#64) .full (leBytes64 buf1 ++ leBytes64 (BitVec.ofNat 64 pb.pts.length)) =
      (ptsToU64 (pbPtr + 8#64) .full buf1 ∗
        ptsToU64 (pbPtr + 16#64) .full (BitVec.ofNat 64 pb.pts.length)) := by
    unfold ptsToU64
    rw [ptsTo_append (by simp : (leBytes64 buf1).length +
          (leBytes64 (BitVec.ofNat 64 pb.pts.length)).length ≤ 2 ^ 64),
      show (leBytes64 buf1).length = 8 from rfl, BitVec.add_assoc]
    rfl
  have hpair2 :
      ptsTo (pbPtr + 0x20#64) .full (leBytes64 buf2 ++ leBytes64 (BitVec.ofNat 64 pb.polys.length)) =
      (ptsToU64 (pbPtr + 0x20#64) .full buf2 ∗
        ptsToU64 (pbPtr + 0x28#64) .full (BitVec.ofNat 64 pb.polys.length)) := by
    unfold ptsToU64
    rw [ptsTo_append (by simp : (leBytes64 buf2).length +
          (leBytes64 (BitVec.ofNat 64 pb.polys.length)).length ≤ 2 ^ 64),
      show (leBytes64 buf2).length = 8 from rfl, BitVec.add_assoc]
    rfl
  refine Reaches.mono_pre
    (P' := ctx ∗ regsOwn rb ∗ StackBelow rb.sp (48 + deallocSN) ∗ Heap physAvail slotsAvail ∗
      ptsToU64 pbPtr .full (BitVec.ofNat 64 cap1) ∗
      ptsTo (pbPtr + 8#64) .full (leBytes64 buf1 ++ leBytes64 (BitVec.ofNat 64 pb.pts.length)) ∗
      (if cap1 = 0 then emp
       else SpqrByteVecSliceOwn Block buf1 .full pb.pts ∗
         ptsToUninit (buf1 + BitVec.ofNat 64 (pb.pts.length * 24)) ((cap1 - pb.pts.length) * 24) ∗
         Block buf1 (cap1 * 24)) ∗
      ptsToU64 (pbPtr + 0x18#64) .full (BitVec.ofNat 64 cap2) ∗
      ptsTo (pbPtr + 0x20#64) .full (leBytes64 buf2 ++ leBytes64 (BitVec.ofNat 64 pb.polys.length)) ∗
      (if cap2 = 0 then emp
       else SpqrByteVecSliceOwn Block buf2 .full pb.polys ∗
         ptsToUninit (buf2 + BitVec.ofNat 64 (pb.polys.length * 24)) ((cap2 - pb.polys.length) * 24) ∗
         Block buf2 (cap2 * 24)) ∗
      ptsToU32 (pbPtr + 0x30#64) .full pb.idx ∗
      ptsTo (pbPtr + 0x34#64) .full pad)
    (by rw [hpair1, hpair2]; sep_perm) ?_
  have hven40 : pl.veneerAt dropGlueProtoPolyEncoderAtom.id 0x40 = none := hpl.ven_proto_enc 0x40 (by decide)
  have hven60 : pl.veneerAt dropGlueProtoPolyEncoderAtom.id 0x60 = none := hpl.ven_proto_enc 0x60 (by decide)
  have hven90 : pl.veneerAt dropGlueProtoPolyEncoderAtom.id 0x90 = none := hpl.ven_proto_enc 0x90 (by decide)
  have hvenbc : pl.veneerAt dropGlueProtoPolyEncoderAtom.id 0xbc = none := hpl.ven_proto_enc 0xbc (by decide)
  have hcap1_63 : cap1 < 2 ^ 63 := by omega
  have hcap2_63 : cap2 < 2 ^ 63 := by omega
  have hlen1_63 : pb.pts.length < 2 ^ 63 := by omega
  have hlen2_63 : pb.polys.length < 2 ^ 63 := by omega
  sym_stack_alloc 48
  rw [Nat.add_sub_cancel_left]
  sym_steps
  let spFrame : BitVec 64 := rb.sp - 48#64
  have hsp_frame : spFrame.toNat % 16 = 0 := by
    dsimp only [spFrame]
    rw [BitVec.toNat_sub_of_le (by rw [BitVec.le_def]; exact hsp_bound)]
    change (rb.sp.toNat - 48) % 16 = 0
    omega
  let stackSaved : SepProp :=
    ptsTo spFrame .full (leBytes64 rb.x29 ++ leBytes64 rb.x30) ∗
    ptsTo (spFrame + 16#64) .full (leBytes64 rb.x22 ++ leBytes64 rb.x21) ∗
    ptsTo (spFrame + 32#64) .full (leBytes64 rb.x20 ++ leBytes64 rb.x19)
  let pbHdrOwn : SepProp :=
    (ptsToU64 pbPtr .full (BitVec.ofNat 64 cap1) ∗
      ptsTo (pbPtr + 8#64) .full (leBytes64 buf1 ++ leBytes64 (BitVec.ofNat 64 pb.pts.length))) ∗
    (ptsToU64 (pbPtr + 0x18#64) .full (BitVec.ofNat 64 cap2) ∗
      ptsTo (pbPtr + 0x20#64) .full (leBytes64 buf2 ++ leBytes64 (BitVec.ofNat 64 pb.polys.length))) ∗
    (ptsToU32 (pbPtr + 0x30#64) .full pb.idx ∗
      ptsTo (pbPtr + 0x34#64) .full pad)
  let polysBufOwn : SepProp :=
    if cap2 = 0 then emp
    else SpqrByteVecSliceOwn Block buf2 .full pb.polys ∗
      ptsToUninit (buf2 + BitVec.ofNat 64 (pb.polys.length * 24)) ((cap2 - pb.polys.length) * 24) ∗
      Block buf2 (cap2 * 24)
  -- Join point 1: at `0x48` after `pb.pts` inner elements are freed
  suffices h_at_48 : ∀ rb48 : MachineRegs,
      CalleeSavedPreserved
        { rb with
          x19 := pbPtr, x20 := buf1, x21 := rb48.x21, x22 := rb48.x22,
          x29 := spFrame, sp := spFrame } rb48 →
      Reaches onExit (pl.atomAddr dropGlueProtoPolyEncoderAtom.id + BitVec.ofNat 64 0x48)
        (ctx ∗ regsOwn rb48 ∗ StackBelow spFrame deallocSN ∗ Heap physAvail slotsAvail ∗
          stackSaved ∗ pbHdrOwn ∗ polysBufOwn ∗
          (if cap1 = 0 then emp else ptsToUninit buf1 (cap1 * 24) ∗ Block buf1 (cap1 * 24)))
        postGoal by
    sym_branch hcbz_len1
    · have hlen1_0 : pb.pts.length = 0 := (cap_ofNat64_eq_zero_iff hlen1_63).mp hcbz_len1
      have hpts_nil : pb.pts = [] := List.eq_nil_of_length_eq_zero hlen1_0
      have hconv1 :
          (if cap1 = 0 then emp
           else SpqrByteVecSliceOwn Block buf1 .full pb.pts ∗
             ptsToUninit (buf1 + BitVec.ofNat 64 (pb.pts.length * 24)) ((cap1 - pb.pts.length) * 24) ∗
             Block buf1 (cap1 * 24)) =
          (if cap1 = 0 then emp else ptsToUninit buf1 (cap1 * 24) ∗ Block buf1 (cap1 * 24)) := by
        by_cases hc1 : cap1 = 0
        · simp [hc1]
        · simp [hc1, hpts_nil, SpqrByteVecSliceOwn, emp_sepConj]
      rw [hconv1]
      refine mono_rest (h_at_48 _ ?_) ?_
      · constructor <;> rfl
      · dsimp only [stackSaved, pbHdrOwn, polysBufOwn, spFrame]; sep_perm
    · have hlen1_ne : pb.pts.length ≠ 0 := by intro h; simp [h] at hcbz_len1
      have hcap1_ne : cap1 ≠ 0 := by omega
      obtain ⟨rem1, hrem1⟩ : ∃ rem1, pb.pts.length = rem1 + 1 := Nat.exists_eq_succ_of_ne_zero hlen1_ne
      simp only [hcap1_ne, ↓reduceIte]
      sym_step
      sym_step
      refine bupd_rest
        (StackBelow spFrame deallocSN ∗
          ptsToUninit buf1 (0 * 24) ∗
          DropSliceReady Block 1 (buf1 + BitVec.ofNat 64 (0 * 24)) (rem1 + 1) ∗
          Heap physAvail slotsAvail ∗
          (stackSaved ∗ pbHdrOwn ∗ polysBufOwn ∗
            ptsToUninit (buf1 + BitVec.ofNat 64 (pb.pts.length * 24)) ((cap1 - pb.pts.length) * 24) ∗
            Block buf1 (cap1 * 24))) ?_ ?_
      · dsimp only [stackSaved, pbHdrOwn, polysBufOwn, spFrame]
        rw [show 0 * 24 = 0 from rfl, ptsToUninit_zero buf1,
          show buf1 + BitVec.ofNat 64 0 = buf1 by simp, ← hrem1]
        sep_rw [byteVecSliceOwn_to_dropSliceReady_gen Block buf1 pb.pts]
        sep_cancel
      · refine proto_enc_pts_inner_loop Heap Block pbPtr buf1 spFrame physAvail slotsAvail deallocSN
          (stackSaved ∗ pbHdrOwn ∗ polysBufOwn ∗
            ptsToUninit (buf1 + BitVec.ofNat 64 (pb.pts.length * 24)) ((cap1 - pb.pts.length) * 24) ∗
            Block buf1 (cap1 * 24))
          postGoal hven40 hcode hdealloc_ok hsp_frame rem1 0 _
          (by omega) (by omega) rfl rfl (by rw [← hrem1]) (by simp) rfl ?_
        intro rb_done hcs_done
        have hsum1 : pb.pts.length * 24 + (cap1 - pb.pts.length) * 24 = cap1 * 24 := by
          rw [← Nat.add_mul, Nat.add_sub_of_le hle1]
        have hmerge1 :
            (ptsToUninit buf1 ((0 + rem1 + 1) * 24) ∗
              ptsToUninit (buf1 + BitVec.ofNat 64 (pb.pts.length * 24)) ((cap1 - pb.pts.length) * 24)) =
            ptsToUninit buf1 (cap1 * 24) := by
          rw [show 0 + rem1 + 1 = pb.pts.length by omega,
            ← ptsToUninit_add (by omega : pb.pts.length * 24 + (cap1 - pb.pts.length) * 24 ≤ 2 ^ 64),
            hsum1]
        refine Reaches.mono_pre ?_ (h_at_48 rb_done ?_)
        · simp only [hcap1_ne, ↓reduceIte]
          rw [← hmerge1]
          sep_perm
        · cases hcs_done
          constructor <;> first | rfl | (try dsimp only [spFrame] at *; simp only [*])
  intro rb48 hcs48
  rw [← callee_saved_regs_eq hcs48]
  -- Join point 2: at `0x64` after `pb.pts` outer buffer is freed
  suffices h_at_64 : ∀ rb64 : MachineRegs,
      CalleeSavedPreserved
        { rb with
          x19 := pbPtr, x20 := rb64.x20, x21 := rb64.x21, x22 := rb64.x22,
          x29 := spFrame, sp := spFrame } rb64 →
      Reaches onExit (pl.atomAddr dropGlueProtoPolyEncoderAtom.id + BitVec.ofNat 64 0x64)
        (ctx ∗ regsOwn rb64 ∗ StackBelow spFrame deallocSN ∗ Heap physAvail slotsAvail ∗
          stackSaved ∗ pbHdrOwn ∗ polysBufOwn)
        postGoal by
    dsimp only [pbHdrOwn]
    sym_steps
    sym_branch hcbz_c1
    · have hc1_0 : cap1 = 0 := (cap_ofNat64_eq_zero_iff hcap1_63).mp hcbz_c1
      simp only [hc1_0, ↓reduceIte]
      refine mono_rest (h_at_64 _ ?_) ?_
      · repeat (cases ‹CalleeSavedPreserved _ _›)
        constructor <;> first | rfl | (try dsimp only [spFrame] at *; simp only [*])
      · dsimp only [pbHdrOwn]; simp only [hc1_0]; sep_cancel
    · have hc1_ne : cap1 ≠ 0 := by rintro rfl; simp at hcbz_c1
      simp only [hc1_ne, ↓reduceIte]
      sym_steps
      have _hmul1 : _ = cap1 * 24 := mul24_cap_toNat _hreq1
      have hdealloc1 := hdealloc_ok buf1 (cap1 * 24) physAvail slotsAvail
      sym_call hdealloc1
      refine mono_rest (h_at_64 _ ?_) ?_
      · repeat (cases ‹CalleeSavedPreserved _ _›)
        constructor <;> first | rfl | (try dsimp only [spFrame] at *; simp only [*])
      · dsimp only [pbHdrOwn]
        sep_frame
  clear hcs48
  intro rb64 hcs64
  rw [← callee_saved_regs_eq hcs64]
  dsimp only [pbHdrOwn, polysBufOwn]
  sym_steps
  -- Join point 3: at `0x98` after `pb.polys` inner elements are freed
  suffices h_at_98 : ∀ rb98 : MachineRegs,
      CalleeSavedPreserved
        { rb with
          x19 := pbPtr, x20 := buf2, x21 := rb98.x21, x22 := rb98.x22,
          x29 := spFrame, sp := spFrame } rb98 →
      Reaches onExit (pl.atomAddr dropGlueProtoPolyEncoderAtom.id + BitVec.ofNat 64 0x98)
        (ctx ∗ regsOwn rb98 ∗ StackBelow spFrame deallocSN ∗ Heap physAvail slotsAvail ∗
          stackSaved ∗ pbHdrOwn ∗
          (if cap2 = 0 then emp else ptsToUninit buf2 (cap2 * 24) ∗ Block buf2 (cap2 * 24)))
        postGoal by
    sym_branch hcbz_len2
    · have hlen2_0 : pb.polys.length = 0 := (cap_ofNat64_eq_zero_iff hlen2_63).mp hcbz_len2
      have hpolys_nil : pb.polys = [] := List.eq_nil_of_length_eq_zero hlen2_0
      have hconv2 :
          (if cap2 = 0 then emp
           else SpqrByteVecSliceOwn Block buf2 .full pb.polys ∗
             ptsToUninit (buf2 + BitVec.ofNat 64 (pb.polys.length * 24)) ((cap2 - pb.polys.length) * 24) ∗
             Block buf2 (cap2 * 24)) =
          (if cap2 = 0 then emp else ptsToUninit buf2 (cap2 * 24) ∗ Block buf2 (cap2 * 24)) := by
        by_cases hc2 : cap2 = 0
        · simp [hc2]
        · simp [hc2, hpolys_nil, SpqrByteVecSliceOwn, emp_sepConj]
      rw [hconv2]
      refine mono_rest (h_at_98 _ ?_) ?_
      · repeat (cases ‹CalleeSavedPreserved _ _›)
        constructor <;> first | rfl | (try dsimp only [spFrame] at *; simp only [*])
      · dsimp only [pbHdrOwn]; sep_perm
    · have hlen2_ne : pb.polys.length ≠ 0 := by intro h; simp [h] at hcbz_len2
      have hcap2_ne : cap2 ≠ 0 := by omega
      obtain ⟨rem2, hrem2⟩ : ∃ rem2, pb.polys.length = rem2 + 1 := Nat.exists_eq_succ_of_ne_zero hlen2_ne
      simp only [hcap2_ne, ↓reduceIte]
      sym_step
      sym_step
      refine bupd_rest
        (StackBelow spFrame deallocSN ∗
          ptsToUninit buf2 (0 * 24) ∗
          DropSliceReady Block 1 (buf2 + BitVec.ofNat 64 (0 * 24)) (rem2 + 1) ∗
          Heap physAvail slotsAvail ∗
          (stackSaved ∗ pbHdrOwn ∗
            ptsToUninit (buf2 + BitVec.ofNat 64 (pb.polys.length * 24)) ((cap2 - pb.polys.length) * 24) ∗
            Block buf2 (cap2 * 24))) ?_ ?_
      · dsimp only [pbHdrOwn]
        rw [show 0 * 24 = 0 from rfl, ptsToUninit_zero buf2,
          show buf2 + BitVec.ofNat 64 0 = buf2 by simp, ← hrem2]
        sep_rw [byteVecSliceOwn_to_dropSliceReady_gen Block buf2 pb.polys]
        sep_cancel
      · refine proto_enc_polys_inner_loop Heap Block pbPtr buf2 spFrame physAvail slotsAvail deallocSN
          (stackSaved ∗ pbHdrOwn ∗
            ptsToUninit (buf2 + BitVec.ofNat 64 (pb.polys.length * 24)) ((cap2 - pb.polys.length) * 24) ∗
            Block buf2 (cap2 * 24))
          postGoal hven90 hcode hdealloc_ok hsp_frame rem2 0 _
          (by omega) (by omega) rfl rfl (by rw [← hrem2]) (by simp) rfl ?_
        intro rb_done hcs_done
        have hsum2 : pb.polys.length * 24 + (cap2 - pb.polys.length) * 24 = cap2 * 24 := by
          rw [← Nat.add_mul, Nat.add_sub_of_le hle2]
        have hmerge2 :
            (ptsToUninit buf2 ((0 + rem2 + 1) * 24) ∗
              ptsToUninit (buf2 + BitVec.ofNat 64 (pb.polys.length * 24)) ((cap2 - pb.polys.length) * 24)) =
            ptsToUninit buf2 (cap2 * 24) := by
          rw [show 0 + rem2 + 1 = pb.polys.length by omega,
            ← ptsToUninit_add (by omega : pb.polys.length * 24 + (cap2 - pb.polys.length) * 24 ≤ 2 ^ 64),
            hsum2]
        refine Reaches.mono_pre ?_ (h_at_98 rb_done ?_)
        · simp only [hcap2_ne, ↓reduceIte]
          rw [← hmerge2]
          sep_perm
        · repeat (cases ‹CalleeSavedPreserved _ _›)
          constructor <;> first | rfl | (try dsimp only [spFrame] at *; simp only [*])
  clear hcs64
  intro rb98 hcs98
  rw [← callee_saved_regs_eq hcs98]
  dsimp only [pbHdrOwn, stackSaved, spFrame]
  have hsp_restore : rb.sp - 48#64 + 48#64 = rb.sp := BitVec.sub_add_cancel rb.sp 48#64
  sym_steps
  sym_branch hcbz_c2
  · have hc2_0 : cap2 = 0 := (cap_ofNat64_eq_zero_iff hcap2_63).mp hcbz_c2
    simp only [hc2_0, ↓reduceIte]
    sym_steps
    refine bupd_rest
      (StackBelow spFrame deallocSN ∗
        ptsTo spFrame .full (leBytes64 rb.x29 ++ leBytes64 rb.x30) ∗
        ptsTo (spFrame + 16#64) .full (leBytes64 rb.x22 ++ leBytes64 rb.x21) ∗
        ptsTo (spFrame + 32#64) .full (leBytes64 rb.x20 ++ leBytes64 rb.x19) ∗
        ptsToUninit pbPtr 0x38 ∗ Heap physAvail slotsAvail)
      (by
        dsimp only [spFrame]
        rw [hpair1, hpair2]
        have hhdr := proto_hdr56_to_uninit pbPtr
          (BitVec.ofNat 64 cap1) buf1 (BitVec.ofNat 64 pb.pts.length)
          0#64 buf2 (BitVec.ofNat 64 pb.polys.length)
          pb.idx pad hpad4 hbnd56
        sep_rw [hhdr]
        sep_frame) ?_
    dsimp only [postGoal, spFrame]
    sym_stack_free
    sym_ret
  · have hc2_ne : cap2 ≠ 0 := by rintro rfl; simp at hcbz_c2
    simp only [hc2_ne, ↓reduceIte]
    sym_steps to 0xbc
    refine bupd_rest
      (StackBelow spFrame deallocSN ∗
        ptsTo spFrame .full (leBytes64 rb.x29 ++ leBytes64 rb.x30) ∗
        ptsTo (spFrame + 16#64) .full (leBytes64 rb.x22 ++ leBytes64 rb.x21) ∗
        ptsTo (spFrame + 32#64) .full (leBytes64 rb.x20 ++ leBytes64 rb.x19) ∗
        ptsToUninit buf2 (cap2 * 24) ∗ Block buf2 (cap2 * 24) ∗
        ptsToUninit pbPtr 0x38 ∗ Heap physAvail slotsAvail)
      (by
        dsimp only [spFrame]
        rw [hpair1, hpair2]
        have hhdr := proto_hdr56_to_uninit pbPtr
          (BitVec.ofNat 64 cap1) buf1 (BitVec.ofNat 64 pb.pts.length)
          (BitVec.ofNat 64 cap2) buf2 (BitVec.ofNat 64 pb.polys.length)
          pb.idx pad hpad4 hbnd56
        sep_rw [hhdr]
        sep_frame) ?_
    dsimp only [postGoal, spFrame]
    sym_stack_free
    have _hmul2 : _ = cap2 * 24 := mul24_cap_toNat _hreq2
    have hdealloc2 := hdealloc_ok buf2 (cap2 * 24) physAvail slotsAvail
    sym_call hdealloc2
    sep_frame

/-- Atom-level `AbiCallOk` for `core::ptr::drop_in_place::<pqrpb::PolynomialEncoder>`
(`dropGlueProtoPolyEncoderAtom`). -/
theorem drop_glue_proto_poly_encoder_atom_ok {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx]
    (m : MallocngIface onExit pl) (pbPtr : BitVec 64)
    (pb : ProtoPolynomialEncoder) (physAvail slotsAvail deallocSN : Nat)
    (hpl : SpqrDropPlacement pl)
    (hcode : ctx ⊢ CodeAtomLoaded dropGlueProtoPolyEncoderAtom pl)
    (hdealloc_ok : ∀ (ptr : BitVec 64) (req phys slots : Nat),
      AbiCallOk onExit (pl.symAddr rustDeallocSym) ctx
        (freeBlockBudgetSpec m.Heap m.Block ptr req phys slots deallocSN)) :
    AbiCallOk onExit (pl.atomAddr dropGlueProtoPolyEncoderAtom.id) ctx
      (dropGlueProtoPolyEncoderSpec m pbPtr pb physAvail slotsAvail deallocSN) :=
  drop_glue_proto_poly_encoder_unified_atom_ok m.Heap m.Block pbPtr pb physAvail slotsAvail deallocSN
    hpl hcode (dealloc_noRefund_of_mallocng m hdealloc_ok)

end LibsignalBinary.Proofs.Spqr.PolyDrop
