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
public import LibsignalBinary.Specifications.LibsignalSpqrV1.Chain
public import LibsignalBinary.Proofs.Spqr.Defs
public import LibsignalBinary.Proofs.Spqr.ChainDefs
public import LibsignalBinary.Proofs.Spqr.KeyHistoryDrop -- proof-setup: allow-public-import

/-!
# SPQR v1.6.0 `pqrpb::chain::Epoch` & `Option<pqrpb::Chain>` Drop Glues (`KeyHistoryDropPb`)

Proves `0-sorry` `AbiCallOk` contracts for the protobuf chain drop glues in `LibsignalBinary`:
1. `drop_slice_epoch_pb_atom_ok`: `drop_in_place<&mut [pqrpb::chain::Epoch]>`
2. `drop_opt_chain_pb_atom_ok`: `drop_in_place<Option<pqrpb::Chain>>`
-/

set_option autoImplicit false

public section

namespace LibsignalBinary.Proofs.Spqr.KeyHistoryDropPb

open Arm64
open Arm64.Process (ProcessOutcome)
open Carbon (
  AbiSpec AbiCallOk SepProp SepPersistent Entails MachineRegs CalleeSavedPreserved
  ptsTo ptsToU32 ptsToU64 ptsToUninit regsOwn StackBelow Reaches ReachesAt
  sepConj_mono_left bupd_frame_r
  ptsTo_append ptsTo_uninit_of_full ptsToUninit_zero
)
open Carbon.ObjLink (LinkPlacement CodeAtomLoaded)
open VerifiedLibraries.Mallocng (MallocngIface freeBlockBudgetSpec)
open VerifiedLibraries.RustStd (rustDeallocSym)
open CryptoVerification.LibsignalSpqrV1 (
  ChainParamsPB ChainEpochPB ChainPB
)
open LibsignalBinary.Proofs.Spqr.Defs (
  vecNoneNicheWord SpqrByteVecOwn EpochDirectionPBOwn OptEpochDirectionPBOwn
  ChainEpochPBOwn ChainEpochPBSliceOwn OptChainParamsPBOwn ChainPBOwn OptChainPBOwn
)
open LibsignalBinary.Proofs.Spqr.ChainDefs (
  dropSliceEpochPbAtom dropOptChainPbAtom
  SpqrChainPlacement SpqrChainCodeCtx add_ofNat_bound addr_add_nat_add
)
open LibsignalBinary.Proofs.Spqr.KeyHistoryDrop (
  dealloc_no_refund_ok CsAboveX20
  regs_with_sp regs_with_sp_x20 regs_with_sp_x19_x20
  reaches_bind_framed
  reaches_forget_ptsTo reaches_forget_vecHdr24 reaches_prep_buf_dealloc
  reaches_forget_dir_shell reaches_forget_optDir_none reaches_merge_uninit
  lsl7_sub_lsl4 ofNat64_eq_zero_iff ofNat64_eq_one_iff ofNat64_add_one_ne_zero ofNat64_sub_one
)

/-! ## 1. `drop_in_place<&mut [pqrpb::chain::Epoch]>` (`dropSliceEpochPbAtom`) -/

/-- `AbiSpec` for `core::ptr::drop_in_place<&mut [pqrpb::chain::Epoch]>(basePtr @ x0, len @ x1)`. -/
@[expose] def dropSliceEpochPbSpec (heap : Nat → Nat → SepProp)
    (block : BitVec 64 → Nat → SepProp)
    (basePtr : BitVec 64) (es : List ChainEpochPB)
    (physAvail slotsAvail freeStackNeed : Nat) : AbiSpec where
  stackNeed := 32 + freeStackNeed
  pre := fun rb =>
    ⌜rb.x0 = basePtr ∧ rb.x1 = BitVec.ofNat 64 es.length ∧
      es.length < 2 ^ 63 ∧ basePtr.toNat + es.length * 112 ≤ 2 ^ 64⌝ ∗
    ChainEpochPBSliceOwn block basePtr .full es ∗
    heap physAvail slotsAvail
  post := fun _ _ =>
    ptsToUninit basePtr (es.length * 112) ∗
    heap physAvail slotsAvail

theorem dropSliceEpochPbSpec_frameX16 (heap : Nat → Nat → SepProp)
    (block : BitVec 64 → Nat → SepProp) (basePtr : BitVec 64) (es : List ChainEpochPB)
    (physAvail slotsAvail freeStackNeed : Nat) :
    (dropSliceEpochPbSpec heap block basePtr es
      physAvail slotsAvail freeStackNeed).FrameX16 :=
  ⟨fun _ _ => rfl, fun _ _ _ => rfl⟩

theorem dropSliceEpochPbSpec_frameX30 (heap : Nat → Nat → SepProp)
    (block : BitVec 64 → Nat → SepProp) (basePtr : BitVec 64) (es : List ChainEpochPB)
    (physAvail slotsAvail freeStackNeed : Nat) :
    (dropSliceEpochPbSpec heap block basePtr es
      physAvail slotsAvail freeStackNeed).FrameX30 :=
  ⟨fun _ _ => rfl, fun _ _ _ => rfl⟩

local macro "drop_epb_vec_body" m:ident phys:ident slots:ident fsn:ident hdealloc:ident
    hspIn:ident hx20In:ident hcsIn:ident hcsCall:ident
    "(" hdrAddr:term ")" "(" bs:term ")" branchPc:num callPc:num
    preBranch:tactic "|" extraDone:tactic "|" postCall:tactic : tactic =>
  `(tactic| (
    dsimp only [SpqrByteVecOwn]
    sym_open_inv as ⟨cap, bufPtr, _, hle, hcap63, hne, hbnd⟩
    conv in regsOwn _ => rw [regs_with_sp_x20 $hspIn $hx20In]
    sym_steps to $branchPc
    $preBranch
    sym_branch hcbz
    · have hc : cap = 0 := (ofNat64_eq_zero_iff (by omega)).mp hcbz
      subst hc; simp only [ite_true]
      refine reaches_forget_vecHdr24 $hdrAddr _ _ _ (by sep_frame; exact Entails.rfl) ?_
      $extraDone
      sym_bind_regs rbCur; sym_pack_post [rbCur]; exact ($hcsIn).of_step rbCur
    · have hc_ne : cap ≠ 0 := fun h0 => by subst h0; simp at hcbz
      simp only [hc_ne, ite_false, ite_true]
      refine reaches_prep_buf_dealloc bufPtr $bs cap hle (by omega)
        (by sep_frame; exact Entails.rfl) ?_
      sym_steps to $callPc
      sym_call (dealloc_no_refund_ok $m bufPtr cap $phys $slots $fsn $hdealloc)
      $postCall
      refine reaches_forget_vecHdr24 $hdrAddr _ _ _ (by sep_frame; exact Entails.rfl) ?_
      $extraDone
      sym_bind_regs rbCur; sym_pack_post [rbCur]; exact ($hcsIn).of_sym_call rbCur $hcsCall))

private theorem drop_epb_one {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx]
    (m : MallocngIface onExit pl) (physAvail slotsAvail freeStackNeed : Nat)
    (hpl : SpqrChainPlacement pl)
    (hcode : ctx ⊢ CodeAtomLoaded dropSliceEpochPbAtom pl)
    (hdealloc : ∀ (ptr : BitVec 64) (req pa sa : Nat),
      AbiCallOk onExit (pl.symAddr rustDeallocSym) ctx
        (freeBlockBudgetSpec m.Heap m.Block ptr req pa sa freeStackNeed))
    (e : ChainEpochPB) (elemPtr spFrame : BitVec 64) (rem : Nat) (rb0 rb : MachineRegs)
    (hsp_al : spFrame.toNat % 16 = 0)
    (hsp_rb : rb.sp = spFrame)
    (hx19 : rb.x19 = BitVec.ofNat 64 rem)
    (hx20 : rb.x20 = elemPtr + 0x38#64)
    (hcs0 : CsAboveX20 rb0 rb) :
    ReachesAt onExit
      (pl.atomAddr dropSliceEpochPbAtom.id + 0x28#64)
      (pl.atomAddr dropSliceEpochPbAtom.id + 0x1c#64)
      (ctx ∗ regsOwn rb ∗ StackBelow spFrame freeStackNeed ∗
        ChainEpochPBOwn m.Block elemPtr .full e ∗ m.Heap physAvail slotsAvail)
      (∃ₛ rb1 : MachineRegs,
        ⌜rb1.sp = spFrame ∧ rb1.x19 = BitVec.ofNat 64 rem ∧ rb1.x20 = elemPtr + 0x38#64 ∧
          CsAboveX20 rb0 rb1⌝ ∗
        regsOwn rb1 ∗ StackBelow spFrame freeStackNeed ∗
        ptsToUninit elemPtr 112 ∗ m.Heap physAvail slotsAvail) := by
  unfold ReachesAt
  have hven1 := hpl.ven_drop_slice_epb_dealloc1
  have hven2 := hpl.ven_drop_slice_epb_dealloc2
  have hven3 := hpl.ven_drop_slice_epb_dealloc3
  have hven4 := hpl.ven_drop_slice_epb_dealloc4
  sym_open_inv [ChainEpochPBOwn]
  have hhalf1 : ReachesAt onExit (pl.atomAddr dropSliceEpochPbAtom.id + 0x28#64)
      (pl.atomAddr dropSliceEpochPbAtom.id + 0x58#64)
      (ctx ∗ regsOwn rb ∗ StackBelow spFrame freeStackNeed ∗
        OptEpochDirectionPBOwn m.Block elemPtr .full e.send ∗ m.Heap physAvail slotsAvail)
      (∃ₛ rb1 : MachineRegs,
        ⌜rb1.sp = spFrame ∧ rb1.x19 = BitVec.ofNat 64 rem ∧ rb1.x20 = elemPtr + 0x38#64 ∧
          CsAboveX20 rb0 rb1⌝ ∗
        regsOwn rb1 ∗ StackBelow spFrame freeStackNeed ∗
        ptsToUninit elemPtr 56 ∗ m.Heap physAvail slotsAvail) := by
    unfold ReachesAt
    cases hsend : e.send with
    | none =>
      dsimp only [OptEpochDirectionPBOwn]; sym_open_inv
      conv in regsOwn _ => rw [regs_with_sp_x20 hsp_rb hx20]
      sym_steps to 0x58
      refine reaches_forget_optDir_none elemPtr ‹tail.length = 48›
        (by sep_frame; exact Entails.rfl) ?_
      sym_bind_regs rbCur; sym_pack_post [rbCur]; exact hcs0.of_step rbCur
    | some pb =>
      dsimp only [OptEpochDirectionPBOwn]; sym_open_inv [EpochDirectionPBOwn]
      have hs1 : ReachesAt onExit (pl.atomAddr dropSliceEpochPbAtom.id + 0x28#64)
          (pl.atomAddr dropSliceEpochPbAtom.id + 0x44#64)
          (ctx ∗ regsOwn rb ∗ StackBelow spFrame freeStackNeed ∗
            SpqrByteVecOwn m.Block elemPtr .full pb.next ∗ m.Heap physAvail slotsAvail)
          (∃ₛ rbA : MachineRegs,
            ⌜rbA.sp = spFrame ∧ rbA.x19 = BitVec.ofNat 64 rem ∧ rbA.x20 = elemPtr + 0x38#64 ∧
              CsAboveX20 rb0 rbA⌝ ∗
            regsOwn rbA ∗ StackBelow spFrame freeStackNeed ∗
            ptsToUninit elemPtr 24 ∗ m.Heap physAvail slotsAvail) := by
        unfold ReachesAt
        drop_epb_vec_body m physAvail slotsAvail freeStackNeed hdealloc hsp_rb hx20 hcs0 hcs
          (elemPtr) (pb.next) 0x30 0x40
          (sym_branch hcmn; · exfalso; rw [ofNat64_add_one_ne_zero ‹_ < 2 ^ 63›] at hcmn; exact Bool.false_ne_true hcmn) |
          skip | skip
      refine reaches_bind_framed (by sep_frame; exact Entails.rfl) hs1 ?_
      sym_open_inv as ⟨rbA, hspA, hx19_A, hx20_A, hcsA⟩
      drop_epb_vec_body m physAvail slotsAvail freeStackNeed hdealloc hspA hx20_A hcsA hcs
        (elemPtr + 0x18#64) (pb.prev) 0x48 0x54 skip |
        (refine reaches_forget_dir_shell elemPtr pb.ctr ‹pad.length = 4›
          (by sep_frame; exact Entails.rfl) ?_) | skip
  refine reaches_bind_framed (by sep_frame; exact Entails.rfl) hhalf1 ?_
  sym_open_inv as ⟨rb1, hsp1, hx19_1, hx20_1, hcs1⟩
  cases hrecv : e.recv with
  | none =>
    dsimp only [OptEpochDirectionPBOwn]; sym_open_inv
    conv in regsOwn _ => rw [regs_with_sp_x20 hsp1 hx20_1]
    sym_steps to 0x1c
    refine reaches_forget_optDir_none (elemPtr + 0x38#64) ‹tail.length = 48›
      (by sep_frame; exact Entails.rfl) ?_
    refine reaches_merge_uninit elemPtr 56 56 (by decide) (by sep_frame; exact Entails.rfl) ?_
    sym_bind_regs rbCur; sym_pack_post [rbCur]; exact hcs1.of_step rbCur
  | some pb =>
    dsimp only [OptEpochDirectionPBOwn]; sym_open_inv [EpochDirectionPBOwn]
    have hs3 : ReachesAt onExit (pl.atomAddr dropSliceEpochPbAtom.id + 0x58#64)
        (pl.atomAddr dropSliceEpochPbAtom.id + 0x74#64)
        (ctx ∗ regsOwn rb1 ∗ StackBelow spFrame freeStackNeed ∗
          SpqrByteVecOwn m.Block (elemPtr + 0x38#64) .full pb.next ∗ m.Heap physAvail slotsAvail)
        (∃ₛ rbB : MachineRegs,
          ⌜rbB.sp = spFrame ∧ rbB.x19 = BitVec.ofNat 64 rem ∧ rbB.x20 = elemPtr + 0x38#64 ∧
            CsAboveX20 rb0 rbB⌝ ∗
          regsOwn rbB ∗ StackBelow spFrame freeStackNeed ∗
          ptsToUninit (elemPtr + 0x38#64) 24 ∗ m.Heap physAvail slotsAvail) := by
      unfold ReachesAt
      drop_epb_vec_body m physAvail slotsAvail freeStackNeed hdealloc hsp1 hx20_1 hcs1 hcs
        (elemPtr + 0x38#64) (pb.next) 0x60 0x70
        (sym_branch hcmn; · exfalso; rw [ofNat64_add_one_ne_zero ‹_ < 2 ^ 63›] at hcmn; exact Bool.false_ne_true hcmn) |
        skip | skip
    refine reaches_bind_framed (by sep_frame; exact Entails.rfl) hs3 ?_
    sym_open_inv as ⟨rbB, hspB, hx19_B, hx20_B, hcsB⟩
    drop_epb_vec_body m physAvail slotsAvail freeStackNeed hdealloc hspB hx20_B hcsB hcs
      ((elemPtr + 0x38#64) + 0x18#64) (pb.prev) 0x78 0x84 skip |
      (refine reaches_forget_dir_shell (elemPtr + 0x38#64) pb.ctr ‹pad.length = 4›
         (by sep_frame; exact Entails.rfl) ?_;
       refine reaches_merge_uninit elemPtr 56 56 (by decide) (by sep_frame; exact Entails.rfl) ?_) |
      (sym_steps to 0x1c)

private theorem drop_epb_loop {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx]
    (m : MallocngIface onExit pl) (physAvail slotsAvail freeStackNeed : Nat)
    (hpl : SpqrChainPlacement pl)
    (hcode : ctx ⊢ CodeAtomLoaded dropSliceEpochPbAtom pl)
    (hdealloc : ∀ (ptr : BitVec 64) (req pa sa : Nat),
      AbiCallOk onExit (pl.symAddr rustDeallocSym) ctx
        (freeBlockBudgetSpec m.Heap m.Block ptr req pa sa freeStackNeed))
    (spFrame : BitVec 64) (rb0 : MachineRegs) (hsp_al : spFrame.toNat % 16 = 0) :
    ∀ (e : ChainEpochPB) (rest : List ChainEpochPB) (elemPtr : BitVec 64) (rb : MachineRegs),
      (e :: rest).length < 2 ^ 63 →
      elemPtr.toNat + (e :: rest).length * 112 ≤ 2 ^ 64 →
      rb.sp = spFrame →
      rb.x19 = BitVec.ofNat 64 (e :: rest).length →
      rb.x20 = elemPtr + 0x38#64 →
      CsAboveX20 rb0 rb →
      ReachesAt onExit
        (pl.atomAddr dropSliceEpochPbAtom.id + 0x28#64)
        (pl.atomAddr dropSliceEpochPbAtom.id + 0x8c#64)
        (ctx ∗ regsOwn rb ∗ StackBelow spFrame freeStackNeed ∗
          ChainEpochPBOwn m.Block elemPtr .full e ∗
          ChainEpochPBSliceOwn m.Block (elemPtr + 0x70#64) .full rest ∗
          m.Heap physAvail slotsAvail)
        (∃ₛ rb' : MachineRegs,
          ⌜rb'.sp = spFrame ∧ CsAboveX20 rb0 rb'⌝ ∗
          regsOwn rb' ∗ StackBelow spFrame freeStackNeed ∗
          ptsToUninit elemPtr ((e :: rest).length * 112) ∗
          m.Heap physAvail slotsAvail)
  | e, rest, elemPtr, rb, hlen, hbnd, hsp_rb, hx19, hx20, hcs0 => by
    unfold ReachesAt
    have hone := drop_epb_one m physAvail slotsAvail freeStackNeed hpl hcode hdealloc
      e elemPtr spFrame (e :: rest).length rb0 rb hsp_al hsp_rb hx19 hx20 hcs0
    refine reaches_bind_framed (by sep_frame; exact Entails.rfl) hone ?_
    sym_open_inv as ⟨rb1, hsp1, hx19_1, hx20_1, hcs1⟩
    conv in regsOwn _ => rw [regs_with_sp_x19_x20 hsp1 hx19_1 hx20_1]
    cases rest with
    | nil =>
      sym_steps to 0x8c
      simp only [ChainEpochPBSliceOwn, List.length_singleton, Nat.one_mul]
      sym_bind_regs rbCur; sym_pack_post [rbCur]; exact hcs1.of_step rbCur
    | cons e2 rest2 =>
      sym_steps to 0x24
      sym_branch hbeq
      · exfalso; simp only [List.length_cons] at hlen hbeq
        have := (ofNat64_eq_one_iff (by omega)).mp hbeq; omega
      · dsimp only [ChainEpochPBSliceOwn]
        have hsub := ofNat64_sub_one (n := (e :: e2 :: rest2).length) (by simp) (by omega)
        sym_bind_regs rbNext
        have hnext20 : rbNext.x20 = (elemPtr + 0x70#64) + 0x38#64 := by
          change elemPtr + 168#64 = (elemPtr + 112#64) + 56#64; rw [BitVec.add_assoc]; rfl
        have hih := drop_epb_loop m physAvail slotsAvail freeStackNeed hpl hcode hdealloc
          spFrame rb0 hsp_al e2 rest2 (elemPtr + 0x70#64) rbNext
          (by simp only [List.length_cons] at hlen ⊢; omega)
          (add_ofNat_bound (n1 := 112) (n2 := (e2 :: rest2).length * 112)
            (by simp only [List.length_cons] at hbnd ⊢; omega))
          rfl (by simpa [List.length_cons] using hsub) hnext20 (hcs1.of_step rbNext)
        refine reaches_bind_framed (by sep_frame; exact Entails.rfl) hih ?_
        sym_open_inv as ⟨rb', hsp_rb', hcs'⟩
        refine reaches_merge_uninit elemPtr 112 ((e2 :: rest2).length * 112)
          (by simp only [List.length_cons] at hbnd ⊢; omega) (by sep_frame; exact Entails.rfl) ?_
        rw [show 112 + (e2 :: rest2).length * 112 = (e :: e2 :: rest2).length * 112 by
          simp only [List.length_cons]; omega]
        sym_pack_post [rb']

/-- Verified `AbiCallOk` contract for `drop_in_place<&mut [pqrpb::chain::Epoch]>`. -/
theorem drop_slice_epoch_pb_atom_ok {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx]
    (m : MallocngIface onExit pl) (basePtr : BitVec 64) (es : List ChainEpochPB)
    (physAvail slotsAvail freeStackNeed : Nat)
    (hpl : SpqrChainPlacement pl)
    (hctx : ctx ⊢ SpqrChainCodeCtx pl)
    (hdealloc : ∀ (ptr : BitVec 64) (req pa sa : Nat),
      AbiCallOk onExit (pl.symAddr rustDeallocSym) ctx
        (freeBlockBudgetSpec m.Heap m.Block ptr req pa sa freeStackNeed)) :
    AbiCallOk onExit (pl.atomAddr dropSliceEpochPbAtom.id) ctx
      (dropSliceEpochPbSpec m.Heap m.Block basePtr es physAvail slotsAvail freeStackNeed) := by
  have hcode : ctx ⊢ CodeAtomLoaded dropSliceEpochPbAtom pl :=
    Entails.trans hctx (by unfold SpqrChainCodeCtx; sep_cancel)
  apply AbiCallOk.of_exact_stack
  intro rb0 hsp0
  dsimp only [dropSliceEpochPbSpec]
  sym_open_inv as ⟨hx0, hx1, hlen, hbnd⟩; subst hx0
  have hrb0 : rb0 = { rb0 with x1 := BitVec.ofNat 64 es.length } := by cases rb0; subst hx1; rfl
  cases es with
  | nil =>
    simp only [ChainEpochPBSliceOwn, List.length_nil, Nat.zero_mul, ptsToUninit_zero] at hrb0 ⊢
    conv in regsOwn _ => rw [hrb0]
    sym_steps; sym_ret
  | cons e rest =>
    dsimp only [ChainEpochPBSliceOwn]; conv in regsOwn _ => rw [hrb0]
    sym_branch hcbz
    · exfalso; simp only [List.length_cons] at hlen hcbz
      have := (ofNat64_eq_zero_iff (by omega)).mp hcbz; omega
    · sym_stack_alloc 32; sym_steps to 0x28
      have hsp_al : (rb0.sp - 32#64).toNat % 16 = 0 := by
        rw [BitVec.toNat_sub_of_le (by rw [BitVec.le_def]; change 32 ≤ rb0.sp.toNat; omega)]
        change (rb0.sp.toNat - 32) % 16 = 0; omega
      sym_bind_regs rbEntry
      have hloop := drop_epb_loop m physAvail slotsAvail freeStackNeed hpl hcode hdealloc
        (rb0.sp - 32#64) rb0 hsp_al e rest rb0.x0 rbEntry hlen hbnd rfl rfl rfl {}
      refine reaches_bind_framed (by sep_frame; exact Entails.rfl) hloop ?_
      sym_open_inv as ⟨rb', hsp_rb', hcs'⟩; unfold CsAboveX20 at hcs'
      conv in regsOwn _ => rw [regs_with_sp hsp_rb']
      sym_steps to 0x94; sym_stack_free; sym_ret

/-! ## 2. `drop_in_place<Option<pqrpb::Chain>>` (`dropOptChainPbAtom`) -/

private theorem uninit_of_optChainParamsPb (p : BitVec 64) (opt : Option ChainParamsPB) :
    OptChainParamsPBOwn p .full opt ⊢ |==> ptsToUninit p 12 := by
  cases opt with
  | none =>
    dsimp only [OptChainParamsPBOwn]
    apply Carbon.sepExists_elim; intro tail
    apply Carbon.pure_sepConj_elim_left; rintro ⟨_, htail⟩
    have heq : (ptsToU32 p .full 0#32 ∗ ptsTo (p + 4#64) .full tail) =
        ptsTo p .full (leBytes32 0#32 ++ tail) := by rw [ptsTo_append (by simp [htail])]; rfl
    rw [heq]; exact (by simp [htail] : (leBytes32 0#32 ++ tail).length = 12) ▸ ptsTo_uninit_of_full p _
  | some params =>
    dsimp only [OptChainParamsPBOwn]
    apply Carbon.pure_sepConj_elim_left; intro _
    have heq : (ptsToU32 p .full 1#32 ∗ ptsToU32 (p + 4#64) .full params.maxJump ∗
        ptsToU32 (p + 8#64) .full params.maxOooKeys) =
        ptsTo p .full (leBytes32 1#32 ++ leBytes32 params.maxJump ++ leBytes32 params.maxOooKeys) := by
      rw [List.append_assoc,
        ptsTo_append (by simp), show BitVec.ofNat 64 (leBytes32 1#32).length = 4#64 from rfl,
        ptsTo_append (by simp), show BitVec.ofNat 64 (leBytes32 params.maxJump).length = 4#64 from rfl,
        show p + 4#64 + 4#64 = p + 8#64 from addr_add_nat_add p 4 4]; rfl
    rw [heq]
    exact (by simp : (leBytes32 1#32 ++ leBytes32 params.maxJump ++ leBytes32 params.maxOooKeys).length = 12) ▸
      ptsTo_uninit_of_full p _

private theorem uninit_of_optChainPb_none (p : BitVec 64) {tail : List (BitVec 8)}
    (htail : tail.length = 72) :
    (ptsToU64 p .full vecNoneNicheWord ∗ ptsTo (p + 8#64) .full tail) ⊢
      |==> ptsToUninit p 80 := by
  have heq : (ptsToU64 p .full vecNoneNicheWord ∗ ptsTo (p + 8#64) .full tail) =
      ptsTo p .full (leBytes64 vecNoneNicheWord ++ tail) := by rw [ptsTo_append (by simp [htail])]; rfl
  rw [heq]
  exact (by simp [htail] : (leBytes64 vecNoneNicheWord ++ tail).length = 80) ▸ ptsTo_uninit_of_full p _

private theorem uninit_of_u64x2 (p w0 w1 : BitVec 64) :
    (ptsToU64 p .full w0 ∗ ptsToU64 (p + 8#64) .full w1) ⊢ |==> ptsToUninit p 16 := by
  have heq : (ptsToU64 p .full w0 ∗ ptsToU64 (p + 8#64) .full w1) =
      ptsTo p .full (leBytes64 w0 ++ leBytes64 w1) := by rw [ptsTo_append (by simp)]; rfl
  rw [heq]; exact (by simp : (leBytes64 w0 ++ leBytes64 w1).length = 16) ▸ ptsTo_uninit_of_full p _

private theorem reaches_forget_chainPb_shell {onExit : ProcessOutcome → Prop} {pc : BitVec 64}
    {P R : SepProp} (ptr w0 w1 w2 w3 w4 w5 ep0 ep1 : BitVec 64)
    (optParams : Option ChainParamsPB) (dir : BitVec 32) {post : BitVec 64 → SepProp}
    (hperm : P ⊢ (ptsToU64 ptr .full w0 ∗ ptsToU64 (ptr + 8#64) .full w1 ∗
      ptsToU64 (ptr + 0x10#64) .full w2 ∗
      ptsToU64 (ptr + 0x18#64) .full w3 ∗ ptsToU64 (ptr + 0x18#64 + 8#64) .full w4 ∗
      ptsToU64 (ptr + 0x18#64 + 16#64) .full w5 ∗
      ptsToU64 (ptr + 0x30#64) .full ep0 ∗ ptsToU64 (ptr + 0x38#64) .full ep1 ∗
      OptChainParamsPBOwn (ptr + 0x40#64) .full optParams ∗
      ptsToU32 (ptr + 0x4c#64) .full dir) ∗ R)
    (hk : Reaches onExit pc (ptsToUninit ptr 80 ∗ R) post) :
    Reaches onExit pc P post := by
  refine Reaches.mono_pre hperm ?_
  refine reaches_forget_vecHdr24 ptr w0 w1 w2 (by sep_frame; exact Entails.rfl) ?_
  refine reaches_forget_vecHdr24 (ptr + 0x18#64) w3 w4 w5 (by sep_frame; exact Entails.rfl) ?_
  rw [← addr_add_nat_add ptr 48 8]
  refine Reaches.bupd_left
    (Entails.trans (by sep_frame; exact Entails.rfl)
      (Entails.trans (sepConj_mono_left _ (uninit_of_u64x2 (ptr + 0x30#64) ep0 ep1))
        (bupd_frame_r _ _))) ?_
  refine Reaches.bupd_left
    (Entails.trans (by sep_frame; exact Entails.rfl)
      (Entails.trans (sepConj_mono_left _ (uninit_of_optChainParamsPb (ptr + 0x40#64) optParams))
        (bupd_frame_r _ _))) ?_
  refine reaches_forget_ptsTo (ptr + 0x4c#64) 4 (by sep_frame; exact Entails.rfl) (by simp) ?_
  refine reaches_merge_uninit ptr 24 24 (by decide) (by sep_frame; exact Entails.rfl) ?_
  refine reaches_merge_uninit ptr 48 16 (by decide) (by sep_frame; exact Entails.rfl) ?_
  refine reaches_merge_uninit ptr 64 12 (by decide) (by sep_frame; exact Entails.rfl) ?_
  refine reaches_merge_uninit ptr 76 4 (by decide) (by sep_frame; exact Entails.rfl) ?_
  exact Reaches.mono_pre (by sep_frame) hk

@[expose] def dropSliceEpochPbEmptySpec (heap : Nat → Nat → SepProp)
    (basePtr : BitVec 64) (physAvail slotsAvail freeStackNeed : Nat) : AbiSpec where
  stackNeed := 32 + freeStackNeed
  pre := fun rb =>
    ⌜rb.x0 = basePtr ∧ rb.x1 = 0#64⌝ ∗
    heap physAvail slotsAvail
  post := fun _ _ =>
    heap physAvail slotsAvail

theorem drop_slice_epoch_pb_empty_atom_ok {onExit : ProcessOutcome → Prop}
    {pl : LinkPlacement} {ctx : SepProp} [SepPersistent ctx]
    (m : MallocngIface onExit pl) (basePtr : BitVec 64)
    (physAvail slotsAvail freeStackNeed : Nat)
    (hpl : SpqrChainPlacement pl)
    (hctx : ctx ⊢ SpqrChainCodeCtx pl)
    (hdealloc : ∀ (ptr : BitVec 64) (req pa sa : Nat),
      AbiCallOk onExit (pl.symAddr rustDeallocSym) ctx
        (freeBlockBudgetSpec m.Heap m.Block ptr req pa sa freeStackNeed)) :
    AbiCallOk onExit (pl.atomAddr dropSliceEpochPbAtom.id) ctx
      (dropSliceEpochPbEmptySpec m.Heap basePtr physAvail slotsAvail freeStackNeed) := by
  refine AbiCallOk.conseq
    (spec := dropSliceEpochPbSpec m.Heap m.Block basePtr [] physAvail slotsAvail freeStackNeed)
    (Nat.le_refl _) (fun rb => ?_) (fun _ _ => ?_)
    (drop_slice_epoch_pb_atom_ok m basePtr [] physAvail slotsAvail freeStackNeed hpl hctx hdealloc)
  · dsimp only [dropSliceEpochPbEmptySpec, dropSliceEpochPbSpec, ChainEpochPBSliceOwn]
    sym_open_inv as ⟨hx0, hx1⟩; rw [Carbon.emp_sepConj]
    exact Carbon.Entails.trans Entails.rfl (Carbon.assert_pure_left (Carbon.pure_intro
      ⟨hx0, hx1, by decide, by simpa using Nat.le_of_lt basePtr.isLt⟩))
  · dsimp only [dropSliceEpochPbEmptySpec, dropSliceEpochPbSpec]
    simp only [List.length_nil, Nat.zero_mul, ptsToUninit_zero, Carbon.emp_sepConj]
    exact Entails.rfl

/-- `AbiSpec` for `core::ptr::drop_in_place<Option<pqrpb::Chain>>(ptr @ x0)`. -/
@[expose] def dropOptChainPbSpec (heap : Nat → Nat → SepProp)
    (block : BitVec 64 → Nat → SepProp)
    (ptr : BitVec 64) (opt : Option ChainPB)
    (physAvail slotsAvail freeStackNeed : Nat) : AbiSpec where
  stackNeed := 80 + freeStackNeed
  pre := fun rb =>
    ⌜rb.x0 = ptr⌝ ∗
    OptChainPBOwn block ptr .full opt ∗
    heap physAvail slotsAvail
  post := fun _ _ =>
    ptsToUninit ptr 80 ∗
    heap physAvail slotsAvail

theorem dropOptChainPbSpec_frameX16 (heap : Nat → Nat → SepProp)
    (block : BitVec 64 → Nat → SepProp) (ptr : BitVec 64) (opt : Option ChainPB)
    (physAvail slotsAvail freeStackNeed : Nat) :
    (dropOptChainPbSpec heap block ptr opt physAvail slotsAvail freeStackNeed).FrameX16 :=
  ⟨fun _ _ => rfl, fun _ _ _ => rfl⟩

theorem dropOptChainPbSpec_frameX30 (heap : Nat → Nat → SepProp)
    (block : BitVec 64 → Nat → SepProp) (ptr : BitVec 64) (opt : Option ChainPB)
    (physAvail slotsAvail freeStackNeed : Nat) :
    (dropOptChainPbSpec heap block ptr opt physAvail slotsAvail freeStackNeed).FrameX30 :=
  ⟨fun _ _ => rfl, fun _ _ _ => rfl⟩

local macro "drop_pb_nextroot_tail" m:ident rb0:ident pb:ident capNr:ident bufNr:ident
    phys:ident slots:ident fsn:ident hdealloc:ident : tactic =>
  `(tactic| (
    sym_steps to 0x48
    sym_branch hcbz_nr
    · have hnr0 : $capNr = 0 := (ofNat64_eq_zero_iff (by omega)).mp hcbz_nr
      subst hnr0; simp only [ite_true]
      sym_steps to 0x70; sym_stack_free
      refine reaches_forget_chainPb_shell ($rb0).x0 _ _ _ _ _ _ ($pb).currentEpoch ($pb).sendEpoch
        ($pb).params ($pb).direction (by sep_frame; exact Entails.rfl) ?_
      sym_ret
    · have hnr_ne : $capNr ≠ 0 := fun h0 => by subst h0; simp at hcbz_nr
      simp only [hnr_ne, ite_false]
      refine reaches_prep_buf_dealloc $bufNr ($pb).nextRoot $capNr (by omega) (by omega)
        (by sep_frame; exact Entails.rfl) ?_
      sym_steps to 0x60; sym_stack_free
      refine reaches_forget_chainPb_shell ($rb0).x0 _ _ _ _ _ _ ($pb).currentEpoch ($pb).sendEpoch
        ($pb).params ($pb).direction (by sep_frame; exact Entails.rfl) ?_
      sym_call (dealloc_no_refund_ok $m $bufNr $capNr $phys $slots $fsn $hdealloc)))

/-- Verified `AbiCallOk` contract for `drop_in_place<Option<pqrpb::Chain>>`. -/
theorem drop_opt_chain_pb_atom_ok {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx]
    (m : MallocngIface onExit pl) (ptr : BitVec 64) (opt : Option ChainPB)
    (physAvail slotsAvail freeStackNeed : Nat)
    (hpl : SpqrChainPlacement pl)
    (hctx : ctx ⊢ SpqrChainCodeCtx pl)
    (hdealloc : ∀ (p : BitVec 64) (req pa sa : Nat),
      AbiCallOk onExit (pl.symAddr rustDeallocSym) ctx
        (freeBlockBudgetSpec m.Heap m.Block p req pa sa freeStackNeed)) :
    AbiCallOk onExit (pl.atomAddr dropOptChainPbAtom.id) ctx
      (dropOptChainPbSpec m.Heap m.Block ptr opt physAvail slotsAvail freeStackNeed) := by
  have hcode : ctx ⊢ CodeAtomLoaded dropOptChainPbAtom pl :=
    Entails.trans hctx (by unfold SpqrChainCodeCtx; sep_cancel)
  have hven_sl := hpl.ven_drop_opt_cpb_slice
  have hven_d1 := hpl.ven_drop_opt_cpb_dealloc1
  have hven_d2 := hpl.ven_drop_opt_cpb_dealloc2
  apply AbiCallOk.of_exact_stack
  intro rb0 hsp0
  dsimp only [dropOptChainPbSpec]
  sym_open_inv as ⟨hx0⟩; subst hx0
  cases opt with
  | none =>
    dsimp only [OptChainPBOwn]; sym_open_inv
    sym_stack_alloc 48; sym_steps to 0x70; sym_stack_free
    refine Reaches.bupd_left
      (Entails.trans (by sep_frame; exact Entails.rfl)
        (Entails.trans (sepConj_mono_left _ (uninit_of_optChainPb_none rb0.x0 ‹tail.length = 72›))
          (bupd_frame_r _ _))) ?_
    sym_ret
  | some pb =>
    dsimp only [OptChainPBOwn]; sym_open_inv [ChainPBOwn, SpqrByteVecOwn]
    have hcap63 : cap < 2 ^ 63 := by omega
    sym_stack_alloc 48; sym_steps to 0x18
    sym_branch hcmn
    · exfalso; rw [ofNat64_add_one_ne_zero hcap63] at hcmn; exact Bool.false_ne_true hcmn
    · sym_steps to 0x28
      by_cases hcap0 : cap = 0
      · subst hcap0
        have hlen0 : pb.links = [] := List.eq_nil_of_length_eq_zero (by omega)
        rw [hlen0]; simp only [ite_true, List.length_nil]
        sym_call (drop_slice_epoch_pb_empty_atom_ok m bufPtr physAvail slotsAvail
          freeStackNeed hpl hctx hdealloc)
        drop_pb_nextroot_tail m rb0 pb cap_1 bufPtr_1 physAvail slotsAvail freeStackNeed hdealloc
      · simp only [hcap0, ite_false, ite_true]
        sym_call (drop_slice_epoch_pb_atom_ok m bufPtr pb.links physAvail slotsAvail
          freeStackNeed hpl hctx hdealloc)
        sym_branch hcbz_cap
        · exfalso; exact hcap0 ((ofNat64_eq_zero_iff (by omega)).mp hcbz_cap)
        · refine reaches_merge_uninit bufPtr (pb.links.length * 112) ((cap - pb.links.length) * 112)
            (by omega) (by sep_frame; exact Entails.rfl) ?_
          rw [show pb.links.length * 112 + (cap - pb.links.length) * 112 = cap * 112 by
            rw [← Nat.add_mul, Nat.add_sub_of_le ‹pb.links.length ≤ cap›]]
          sym_steps to 0x40
          rw [lsl7_sub_lsl4 ‹cap * 112 < 2 ^ 63›]
          sym_call (dealloc_no_refund_ok m bufPtr (cap * 112) physAvail slotsAvail freeStackNeed hdealloc)
          drop_pb_nextroot_tail m rb0 pb cap_1 bufPtr_1 physAvail slotsAvail freeStackNeed hdealloc

end LibsignalBinary.Proofs.Spqr.KeyHistoryDropPb
