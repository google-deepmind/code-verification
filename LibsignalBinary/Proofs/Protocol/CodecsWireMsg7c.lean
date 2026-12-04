/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import ProofLib
public import VerifiedLibraries.Mallocng
public import LibsignalBinary.Specifications.LibsignalSignalMessage
public import LibsignalBinary.Proofs.Runtime.Spec -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Protocol.Placement -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Protocol.DefsLayout -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Protocol.CodecsWireMsg6b -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Protocol.CodecsWireMsg6d -- proof-setup: allow-public-import
import LibsignalBinary.Proofs.Protocol.DropGlue
import LibsignalBinary.Proofs.Protocol.CodecsWireMsg6a
import LibsignalBinary.Proofs.Protocol.CodecsWireMsg6c
import LibsignalBinary.Proofs.Protocol.CodecsWireMsg7a
import LibsignalBinary.Proofs.Protocol.CodecsWireMsg7b
import GeneratedLean.ProtocolAtoms

/-!
# `P035` (`SignalMessage::try_from`) Protobuf Decode Error Join (`Protocol.CodecsWireMsg7c`)

Proves the `x24 ≠ 0` protobuf decode error path `sm_proto_err_at_3b8` (`+0x3b8..+0x470`) for
[LibsignalBinary](../../../README.md).
-/

set_option autoImplicit false

public section

namespace LibsignalBinary.Proofs.Protocol.CodecsWireMsg7c

open Arm64
open Arm64.Process (ProcessOutcome)
open Classical
open Carbon (
  SepProp SepPersistent Dfrac Entails MachineRegs CalleeSavedPreserved
  StackBelow regsOwn ptsTo ptsToU64 ptsToUninit
  ptsTo_append ptsToUninit_add Reaches sepConj_assoc
)
open Carbon.ObjLink (LinkPlacement CodeAtomLoaded)
open VerifiedLibraries.Mallocng (MallocngIface)
open CryptoGames.LibsignalSession (ProtoSignalMessage)
open LibsignalBinary.Proofs.Runtime.Spec (RuntimeLoadedCtx)
open LibsignalBinary.Proofs.Protocol.Placement (
  ProtocolPlacementCore ProtocolCodecsCtx ProtocolAllocDropCtx
)
open LibsignalBinary.Proofs.Protocol.DefsLayout (
  vecNoneNicheWord ProstDecodeErrorBoxOwn SignalMessageResultOwn
)
open LibsignalBinary.Proofs.Protocol.DropGlue (
  dropGlueDecodeErrorBoxSpec_frameX16 dropGlueDecodeErrorBoxSpec_frameX30
  drop_glue_decode_error_box_atom_ok
)
open LibsignalBinary.Proofs.Protocol.CodecsWireMsg6a (
  freeBlockNoRefundSpec_frameX16 freeBlockNoRefundSpec_frameX30
  dealloc_no_refund_in_runtime_ctx
)
open LibsignalBinary.Proofs.Protocol.CodecsWireMsg6b (
  SmCalleeSavedArea SmProtoFieldsOwn Simd9To15Eq
  smSubStackNeed smTryFromStackNeed
)
open LibsignalBinary.Proofs.Protocol.CodecsWireMsg6c (reaches_forget_any)
open LibsignalBinary.Proofs.Protocol.CodecsWireMsg6d (
  smTryFromAtom SmPostLoopRegs reaches_with_regs
)
open LibsignalBinary.Proofs.Protocol.CodecsWireMsg7a (
  ro16SpeTag ro_cst16_4f0_pts ro16_4f0_ok
  CleanupVecOwn reaches_optVecHeap_to_cleanup
  slt_one_of_pos_cap
)
open LibsignalBinary.Proofs.Protocol.CodecsWireMsg7b (
  sm_post_stack_bounds simd9To15_after_sym_call simd9To15_of_eq smNonDup_invalidProtobuf
  reaches_merge_uninit reaches_forget_u64 reaches_forget_optU32
  reaches_optVecU8_unpack reaches_cleanup_elim sm_epilogue_q0_at_44c
)
open LibsignalBinary.Generated.Protocol (cst16_off4f0Atom)

attribute [local simp]
  freeBlockNoRefundSpec_frameX16 freeBlockNoRefundSpec_frameX30
  dropGlueDecodeErrorBoxSpec_frameX16 dropGlueDecodeErrorBoxSpec_frameX30

attribute [local irreducible] smSubStackNeed smTryFromStackNeed

private theorem slt_one_false_of_pos {cap : Nat} (h1 : 1 ≤ cap) (h63 : cap < 2 ^ 63) :
    BitVec.slt (BitVec.ofNat 64 cap) 1#64 = false := by
  have hd := slt_one_of_pos_cap h1 h63
  cases hs : BitVec.slt (BitVec.ofNat 64 cap) 1#64
  · rfl
  · rw [hs] at hd; cases hd

private theorem slt_one_true_of_zero_or_neg1 {capW : BitVec 64}
    (h : capW = vecNoneNicheWord ∨ capW = 0#64) :
    BitVec.slt capW 1#64 = true := by
  rcases h with rfl | rfl <;> rfl

/-- Protobuf decode error join (`+0x3b8..+0x470`, `r.x24 ≠ 0`): drops any partially-decoded
`Vec<u8>` fields, drops `Box<prost::DecodeError>`, writes `Err(InvalidProtobufEncoding)` to
`sretPtr`, and runs the shared epilogue. -/
theorem sm_proto_err_at_3b8 {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx] (m : MallocngIface onExit pl)
    (rb0 r : MachineRegs) (spF sretPtr slicePtr : BitVec 64)
    (bsLen pa sa : Nat) (verByte : BitVec 8) (pErr : ProtoSignalMessage)
    (Rest Post : SepProp)
    (hpl : ProtocolPlacementCore pl) (hcodecs : ctx ⊢ ProtocolCodecsCtx pl)
    (hadrop : ctx ⊢ ProtocolAllocDropCtx pl)
    (hrt : ctx ⊢ RuntimeLoadedCtx pl) (hm : ctx ⊢ m.Ctx)
    (hsp0 : rb0.sp.toNat % 16 = 0) (h432_le : 432 ≤ rb0.sp.toNat)
    (hspF_def : spF = rb0.sp - 432#64) (hsret : sretPtr.toNat + 120 ≤ 2 ^ 64)
    (hs : SmPostLoopRegs rb0 r spF sretPtr slicePtr bsLen verByte)
    (hx24 : r.x24 ≠ 0#64)
    (hpost : SignalMessageResultOwn m.Block sretPtr .full (.error .invalidProtobufEncoding) ∗
      m.Heap pa sa ∗ Rest ⊢ Post) :
    Reaches onExit (pl.atomAddr smTryFromAtom.id + 0x3b8#64)
      (ctx ∗ regsOwn r ∗ StackBelow spF (smSubStackNeed m) ∗
        SmCalleeSavedArea spF rb0 ∗
        ptsToUninit spF 136 ∗ ptsToUninit (spF + 0x88#64) 16 ∗
        SmProtoFieldsOwn m.Block spF pErr ∗
        ptsToUninit (spF + 0x108#64) 56 ∗ ptsToUninit (spF + 0x148#64) 8 ∗
        ProstDecodeErrorBoxOwn m.Block 4 r.x24 ∗
        ptsToUninit sretPtr 120 ∗ m.Heap pa sa ∗ Rest)
      (fun pc' => ⌜pc' = rb0.x30⌝ ∗
        ∃ₛ rb', ⌜CalleeSavedPreserved rb0 rb'⌝ ∗
          regsOwn rb' ∗ StackBelow rb0.sp (smTryFromStackNeed m) ∗ Post) := by
  have hcode : ctx ⊢ CodeAtomLoaded smTryFromAtom pl :=
    Entails.trans hcodecs (by unfold ProtocolCodecsCtx; sep_cancel)
  have hven3e0 := hpl.no_veneers smTryFromAtom.id 0x3e0
  have hven3f8 := hpl.no_veneers smTryFromAtom.id 0x3f8
  have hven410 := hpl.no_veneers smTryFromAtom.id 0x410
  have hven428 := hpl.no_veneers smTryFromAtom.id 0x428
  have hven440 := hpl.no_veneers smTryFromAtom.id 0x440
  obtain ⟨hsb_free, hsb_drop, _, _⟩ := sm_post_stack_bounds m
  have hsp_al : spF.toNat % 16 = 0 := by
    rw [hspF_def, BitVec.toNat_sub_of_le (by rw [BitVec.le_def]; exact h432_le)]
    change (rb0.sp.toNat - 432) % 16 = 0; omega
  let boxPtr := r.x24
  have hbox_nz : boxPtr ≠ 0#64 := hx24
  unfold SmProtoFieldsOwn
  refine reaches_optVecU8_unpack m.Block (spF + 0x98#64) pErr.ratchetKey
    (by sep_frame; exact Entails.rfl) fun rkCapW rkPtrW rkLenW _ _ => ?_
  refine reaches_optVecHeap_to_cleanup m.Block rkCapW rkPtrW pErr.ratchetKey
    (by sep_frame; exact Entails.rfl) ?_
  refine reaches_optVecU8_unpack m.Block (spF + 0xb0#64) pErr.ciphertext
    (by sep_frame; exact Entails.rfl) fun ctCapW ctPtrW ctLenW _ _ => ?_
  refine reaches_optVecHeap_to_cleanup m.Block ctCapW ctPtrW pErr.ciphertext
    (by sep_frame; exact Entails.rfl) ?_
  refine reaches_optVecU8_unpack m.Block (spF + 0xc8#64) pErr.pqRatchet
    (by sep_frame; exact Entails.rfl) fun pqCapW pqPtrW pqLenW _ _ => ?_
  refine reaches_optVecHeap_to_cleanup m.Block pqCapW pqPtrW pErr.pqRatchet
    (by sep_frame; exact Entails.rfl) ?_
  refine reaches_optVecU8_unpack m.Block (spF + 0xe0#64) pErr.addresses
    (by sep_frame; exact Entails.rfl) fun addrCapW addrPtrW addrLenW _ _ => ?_
  refine reaches_optVecHeap_to_cleanup m.Block addrCapW addrPtrW pErr.addresses
    (by sep_frame; exact Entails.rfl) ?_
  refine reaches_forget_optU32 (spF + 0xf8#64) pErr.counter (by sep_frame; exact Entails.rfl) ?_
  refine reaches_forget_optU32 (spF + 0x100#64) pErr.previousCounter (by sep_frame; exact Entails.rfl) ?_
  have h136 : ptsToUninit spF 136 =
      (ptsToUninit spF 64 ∗ ptsToUninit (spF + 0x40#64) 16 ∗ ptsToUninit (spF + 0x50#64) 56) := by
    rw [ptsToUninit_add (addr := spF) (m := 64) (n := 72) (by decide),
      ptsToUninit_add (addr := spF + 0x40#64) (m := 16) (n := 56) (by decide)]
    simp only [BitVec.add_assoc]
    rfl
  rw [h136]
  have hr_eq : r = { r with sp := spF, x19 := sretPtr, x24 := boxPtr } := by
    rcases hs with ⟨hsp, _, hx19, _⟩; cases r; dsimp [boxPtr] at hsp hx19 ⊢; subst hsp hx19; rfl
  refine Reaches.mono_pre
    (show _ ⊢ ctx ∗ regsOwn { r with sp := spF, x19 := sretPtr, x24 := boxPtr } ∗
      ptsTo (spF + 0x98#64) .full (leBytes64 rkCapW ++ leBytes64 rkPtrW) ∗
      ptsTo (spF + 0xb0#64) .full (leBytes64 ctCapW ++ leBytes64 ctPtrW) ∗
      ptsTo (spF + 0xc8#64) .full (leBytes64 pqCapW ++ leBytes64 pqPtrW) ∗
      ptsTo (spF + 0xe0#64) .full (leBytes64 addrCapW ++ leBytes64 addrPtrW) ∗
      ptsToUninit (spF + 0x40#64) 16 ∗
      ptsToU64 (spF + 0x98#64 + 16#64) .full rkLenW ∗
      ptsToU64 (spF + 0xb0#64 + 16#64) .full ctLenW ∗
      ptsToU64 (spF + 0xc8#64 + 16#64) .full pqLenW ∗
      ptsToU64 (spF + 0xe0#64 + 16#64) .full addrLenW ∗
      StackBelow spF (smSubStackNeed m) ∗ SmCalleeSavedArea spF rb0 ∗
      ptsToUninit spF 64 ∗ ptsToUninit (spF + 0x50#64) 56 ∗ ptsToUninit (spF + 0x88#64) 16 ∗
      ptsToUninit (spF + 0xf8#64) 8 ∗ ptsToUninit (spF + 0x100#64) 8 ∗
      ptsToUninit (spF + 0x108#64) 56 ∗ ptsToUninit (spF + 0x148#64) 8 ∗
      CleanupVecOwn m.Block rkCapW rkPtrW ∗ CleanupVecOwn m.Block ctCapW ctPtrW ∗
      CleanupVecOwn m.Block pqCapW pqPtrW ∗ CleanupVecOwn m.Block addrCapW addrPtrW ∗
      ProstDecodeErrorBoxOwn m.Block 4 boxPtr ∗ ptsToUninit sretPtr 120 ∗ m.Heap pa sa ∗ Rest by
      sep_rw [Entails.of_eq (congrArg regsOwn hr_eq)]; sep_frame) ?_
  sym_steps to 0x3cc
  sym_branch hcbz24
  · exact absurd (beq_iff_eq.mp hcbz24) hbox_nz
  · have h40_split : ptsTo (spF + 0x40#64) .full (leBytes64 addrPtrW ++ leBytes64 pqPtrW) =
        (ptsToU64 (spF + 0x40#64) .full addrPtrW ∗ ptsToU64 (spF + 0x48#64) .full pqPtrW) := by
      rw [ptsTo_append (by dsimp [leBytes64]; omega),
        show (leBytes64 addrPtrW).length = 8 from rfl,
        show (spF + 0x40#64) + 8#64 = spF + 0x48#64 by bv_omega]; rfl
    rw [h40_split]
    refine reaches_forget_any (spF + 0x98#64) (leBytes64 rkCapW ++ leBytes64 rkPtrW) 16
      (by simp [leBytes64]) (by sep_frame; exact Entails.rfl) ?_
    refine reaches_forget_u64 (spF + 0x98#64 + 16#64) rkLenW (by sep_frame; exact Entails.rfl) ?_
    refine reaches_forget_any (spF + 0xb0#64) (leBytes64 ctCapW ++ leBytes64 ctPtrW) 16
      (by simp [leBytes64]) (by sep_frame; exact Entails.rfl) ?_
    refine reaches_forget_u64 (spF + 0xb0#64 + 16#64) ctLenW (by sep_frame; exact Entails.rfl) ?_
    refine reaches_forget_any (spF + 0xc8#64) (leBytes64 pqCapW ++ leBytes64 pqPtrW) 16
      (by simp [leBytes64]) (by sep_frame; exact Entails.rfl) ?_
    refine reaches_forget_u64 (spF + 0xc8#64 + 16#64) pqLenW (by sep_frame; exact Entails.rfl) ?_
    refine reaches_forget_any (spF + 0xe0#64) (leBytes64 addrCapW ++ leBytes64 addrPtrW) 16
      (by simp [leBytes64]) (by sep_frame; exact Entails.rfl) ?_
    refine reaches_forget_u64 (spF + 0xe0#64 + 16#64) addrLenW (by sep_frame; exact Entails.rfl) ?_
    have hm240 :
        (ptsToUninit (spF + 0x50#64) 56 ∗ ptsToUninit (spF + 0x88#64) 16 ∗
          ptsToUninit (spF + 0x98#64) 16 ∗ ptsToUninit (spF + 0x98#64 + 16#64) 8 ∗
          ptsToUninit (spF + 0xb0#64) 16 ∗ ptsToUninit (spF + 0xb0#64 + 16#64) 8 ∗
          ptsToUninit (spF + 0xc8#64) 16 ∗ ptsToUninit (spF + 0xc8#64 + 16#64) 8 ∗
          ptsToUninit (spF + 0xe0#64) 16 ∗ ptsToUninit (spF + 0xe0#64 + 16#64) 8 ∗
          ptsToUninit (spF + 0xf8#64) 8 ∗ ptsToUninit (spF + 0x100#64) 8 ∗
          ptsToUninit (spF + 0x108#64) 56) = ptsToUninit (spF + 0x50#64) 240 := by
      have u1 : (ptsToUninit (spF + 0x50#64) 56 ∗ ptsToUninit (spF + 0x88#64) 16) =
          ptsToUninit (spF + 0x50#64) 72 := by
        simpa [BitVec.add_assoc] using (ptsToUninit_add (addr := spF + 0x50#64) (m := 56) (n := 16) (by decide)).symm
      have u2 : (ptsToUninit (spF + 0x50#64) 72 ∗ ptsToUninit (spF + 0x98#64) 16) =
          ptsToUninit (spF + 0x50#64) 88 := by
        simpa [BitVec.add_assoc] using (ptsToUninit_add (addr := spF + 0x50#64) (m := 72) (n := 16) (by decide)).symm
      have u3 : (ptsToUninit (spF + 0x50#64) 88 ∗ ptsToUninit (spF + 0x98#64 + 16#64) 8) =
          ptsToUninit (spF + 0x50#64) 96 := by
        rw [show spF + 0x98#64 + 16#64 = (spF + 0x50#64) + 88#64 by bv_omega]
        exact (ptsToUninit_add (addr := spF + 0x50#64) (m := 88) (n := 8) (by decide)).symm
      have u4 : (ptsToUninit (spF + 0x50#64) 96 ∗ ptsToUninit (spF + 0xb0#64) 16) =
          ptsToUninit (spF + 0x50#64) 112 := by
        simpa [BitVec.add_assoc] using (ptsToUninit_add (addr := spF + 0x50#64) (m := 96) (n := 16) (by decide)).symm
      have u5 : (ptsToUninit (spF + 0x50#64) 112 ∗ ptsToUninit (spF + 0xb0#64 + 16#64) 8) =
          ptsToUninit (spF + 0x50#64) 120 := by
        rw [show spF + 0xb0#64 + 16#64 = (spF + 0x50#64) + 112#64 by bv_omega]
        exact (ptsToUninit_add (addr := spF + 0x50#64) (m := 112) (n := 8) (by decide)).symm
      have u6 : (ptsToUninit (spF + 0x50#64) 120 ∗ ptsToUninit (spF + 0xc8#64) 16) =
          ptsToUninit (spF + 0x50#64) 136 := by
        simpa [BitVec.add_assoc] using (ptsToUninit_add (addr := spF + 0x50#64) (m := 120) (n := 16) (by decide)).symm
      have u7 : (ptsToUninit (spF + 0x50#64) 136 ∗ ptsToUninit (spF + 0xc8#64 + 16#64) 8) =
          ptsToUninit (spF + 0x50#64) 144 := by
        rw [show spF + 0xc8#64 + 16#64 = (spF + 0x50#64) + 136#64 by bv_omega]
        exact (ptsToUninit_add (addr := spF + 0x50#64) (m := 136) (n := 8) (by decide)).symm
      have u8 : (ptsToUninit (spF + 0x50#64) 144 ∗ ptsToUninit (spF + 0xe0#64) 16) =
          ptsToUninit (spF + 0x50#64) 160 := by
        simpa [BitVec.add_assoc] using (ptsToUninit_add (addr := spF + 0x50#64) (m := 144) (n := 16) (by decide)).symm
      have u9 : (ptsToUninit (spF + 0x50#64) 160 ∗ ptsToUninit (spF + 0xe0#64 + 16#64) 8) =
          ptsToUninit (spF + 0x50#64) 168 := by
        rw [show spF + 0xe0#64 + 16#64 = (spF + 0x50#64) + 160#64 by bv_omega]
        exact (ptsToUninit_add (addr := spF + 0x50#64) (m := 160) (n := 8) (by decide)).symm
      have u10 : (ptsToUninit (spF + 0x50#64) 168 ∗ ptsToUninit (spF + 0xf8#64) 8) =
          ptsToUninit (spF + 0x50#64) 176 := by
        simpa [BitVec.add_assoc] using (ptsToUninit_add (addr := spF + 0x50#64) (m := 168) (n := 8) (by decide)).symm
      have u11 : (ptsToUninit (spF + 0x50#64) 176 ∗ ptsToUninit (spF + 0x100#64) 8) =
          ptsToUninit (spF + 0x50#64) 184 := by
        simpa [BitVec.add_assoc] using (ptsToUninit_add (addr := spF + 0x50#64) (m := 176) (n := 8) (by decide)).symm
      have u12 : (ptsToUninit (spF + 0x50#64) 184 ∗ ptsToUninit (spF + 0x108#64) 56) =
          ptsToUninit (spF + 0x50#64) 240 := by
        simpa [BitVec.add_assoc] using (ptsToUninit_add (addr := spF + 0x50#64) (m := 184) (n := 56) (by decide)).symm
      simp only [← sepConj_assoc]
      rw [u1, u2, u3, u4, u5, u6, u7, u8, u9, u10, u11, u12]
    sep_rw [Entails.of_eq hm240]
    suffices h43c : ∀ (rD : MachineRegs),
        rD.sp = spF → rD.x19 = sretPtr → rD.x24 = boxPtr → Simd9To15Eq rb0 rD →
        Reaches onExit (pl.atomAddr smTryFromAtom.id + 0x43c#64)
          (ctx ∗ regsOwn rD ∗ StackBelow spF (smSubStackNeed m) ∗
            SmCalleeSavedArea spF rb0 ∗ ptsToUninit spF 64 ∗
            ptsToU64 (spF + 0x40#64) .full addrPtrW ∗
            ptsToU64 (spF + 0x48#64) .full pqPtrW ∗
            ptsToUninit (spF + 0x50#64) 240 ∗ ptsToUninit (spF + 0x148#64) 8 ∗
            ProstDecodeErrorBoxOwn m.Block 4 boxPtr ∗
            ptsToUninit sretPtr 120 ∗ m.Heap pa sa ∗ Rest)
          (fun pc' => ⌜pc' = rb0.x30⌝ ∗
            ∃ₛ rb', ⌜CalleeSavedPreserved rb0 rb'⌝ ∗
              regsOwn rb' ∗ StackBelow rb0.sp (smTryFromStackNeed m) ∗ Post) by
      suffices h414 : ∀ (r4 : MachineRegs),
          r4.sp = spF → r4.x19 = sretPtr → r4.x24 = boxPtr → r4.x22 = addrCapW →
          Simd9To15Eq rb0 r4 →
          Reaches onExit (pl.atomAddr smTryFromAtom.id + 0x414#64)
            (ctx ∗ regsOwn r4 ∗ StackBelow spF (smSubStackNeed m) ∗
              SmCalleeSavedArea spF rb0 ∗ ptsToUninit spF 64 ∗
              ptsToU64 (spF + 0x40#64) .full addrPtrW ∗
              ptsToU64 (spF + 0x48#64) .full pqPtrW ∗
              ptsToUninit (spF + 0x50#64) 240 ∗ ptsToUninit (spF + 0x148#64) 8 ∗
              CleanupVecOwn m.Block addrCapW addrPtrW ∗
              ProstDecodeErrorBoxOwn m.Block 4 boxPtr ∗
              ptsToUninit sretPtr 120 ∗ m.Heap pa sa ∗ Rest)
            (fun pc' => ⌜pc' = rb0.x30⌝ ∗
              ∃ₛ rb', ⌜CalleeSavedPreserved rb0 rb'⌝ ∗
                regsOwn rb' ∗ StackBelow rb0.sp (smTryFromStackNeed m) ∗ Post) by
        suffices h3fc : ∀ (r3 : MachineRegs),
            r3.sp = spF → r3.x19 = sretPtr → r3.x24 = boxPtr →
            r3.x25 = pqCapW → r3.x22 = addrCapW → Simd9To15Eq rb0 r3 →
            Reaches onExit (pl.atomAddr smTryFromAtom.id + 0x3fc#64)
              (ctx ∗ regsOwn r3 ∗ StackBelow spF (smSubStackNeed m) ∗
                SmCalleeSavedArea spF rb0 ∗ ptsToUninit spF 64 ∗
                ptsToU64 (spF + 0x40#64) .full addrPtrW ∗
                ptsToU64 (spF + 0x48#64) .full pqPtrW ∗
                ptsToUninit (spF + 0x50#64) 240 ∗ ptsToUninit (spF + 0x148#64) 8 ∗
                CleanupVecOwn m.Block pqCapW pqPtrW ∗
                CleanupVecOwn m.Block addrCapW addrPtrW ∗
                ProstDecodeErrorBoxOwn m.Block 4 boxPtr ∗
                ptsToUninit sretPtr 120 ∗ m.Heap pa sa ∗ Rest)
              (fun pc' => ⌜pc' = rb0.x30⌝ ∗
                ∃ₛ rb', ⌜CalleeSavedPreserved rb0 rb'⌝ ∗
                  regsOwn rb' ∗ StackBelow rb0.sp (smTryFromStackNeed m) ∗ Post) by
          suffices h3e4 : ∀ (r2 : MachineRegs),
              r2.sp = spF → r2.x19 = sretPtr → r2.x24 = boxPtr →
              r2.x27 = ctCapW → r2.x28 = ctPtrW → r2.x25 = pqCapW → r2.x22 = addrCapW →
              Simd9To15Eq rb0 r2 →
              Reaches onExit (pl.atomAddr smTryFromAtom.id + 0x3e4#64)
                (ctx ∗ regsOwn r2 ∗ StackBelow spF (smSubStackNeed m) ∗
                  SmCalleeSavedArea spF rb0 ∗ ptsToUninit spF 64 ∗
                  ptsToU64 (spF + 0x40#64) .full addrPtrW ∗
                  ptsToU64 (spF + 0x48#64) .full pqPtrW ∗
                  ptsToUninit (spF + 0x50#64) 240 ∗ ptsToUninit (spF + 0x148#64) 8 ∗
                  CleanupVecOwn m.Block ctCapW ctPtrW ∗
                  CleanupVecOwn m.Block pqCapW pqPtrW ∗
                  CleanupVecOwn m.Block addrCapW addrPtrW ∗
                  ProstDecodeErrorBoxOwn m.Block 4 boxPtr ∗
                  ptsToUninit sretPtr 120 ∗ m.Heap pa sa ∗ Rest)
                (fun pc' => ⌜pc' = rb0.x30⌝ ∗
                  ∃ₛ rb', ⌜CalleeSavedPreserved rb0 rb'⌝ ∗
                    regsOwn rb' ∗ StackBelow rb0.sp (smTryFromStackNeed m) ∗ Post) by
            refine reaches_cleanup_elim m.Block rkCapW rkPtrW (by sep_frame; exact Entails.rfl)
              (fun h0 => ?_) (fun rkCap h1 h63 hcw hnz _hbnd => ?_)
            · sym_steps; sym_branch hlt
              · refine reaches_with_regs fun r2 hr2 => ?_
                exact Reaches.mono_pre (by sep_frame)
                  (h3e4 r2 (by rw [hr2]) (by rw [hr2]) (by rw [hr2]) (by rw [hr2]) (by rw [hr2])
                    (by rw [hr2]) (by rw [hr2])
                    (simd9To15_of_eq hs.2.2.2.2.2.2 (by rw [hr2]; exact ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩)))
              · rw [slt_one_true_of_zero_or_neg1 h0] at hlt; cases hlt
            · subst hcw; sym_steps; sym_branch hlt
              · rw [slt_one_false_of_pos h1 h63] at hlt; cases hlt
              · sym_steps
                have hpure_free : rkPtrW = rkPtrW ∧ rkPtrW ≠ 0#64 := ⟨rfl, hnz⟩
                sym_call (dealloc_no_refund_in_runtime_ctx m rkPtrW rkCap pa sa hpl hrt hm)
                have hcs_d : CalleeSavedPreserved _ _ := ‹_›
                refine reaches_with_regs fun r2 hr2 => ?_
                exact Reaches.mono_pre (by sep_frame)
                  (h3e4 r2 (by rw [hr2]) (by rw [hr2]) (by rw [hr2]) (by rw [hr2]) (by rw [hr2])
                    (by rw [hr2]) (by rw [hr2])
                    (simd9To15_after_sym_call hs.2.2.2.2.2.2 hcs_d ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
                      (by rw [hr2]; exact ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩)))
          intro r2 hsp2 hx19_2 hx24_2 hx27_2 hx28_2 hx25_2 hx22_2 hsimd2
          have hr2_eq : r2 =
              { r2 with sp := spF, x19 := sretPtr, x24 := boxPtr, x27 := ctCapW,
                        x28 := ctPtrW, x25 := pqCapW, x22 := addrCapW } := by
            cases r2; dsimp at hsp2 hx19_2 hx24_2 hx27_2 hx28_2 hx25_2 hx22_2
            subst hsp2 hx19_2 hx24_2 hx27_2 hx28_2 hx25_2 hx22_2; rfl
          refine reaches_cleanup_elim m.Block ctCapW ctPtrW (by sep_frame; exact Entails.rfl)
            (fun h0 => ?_) (fun ctCap h1 h63 hcw hnz _hbnd => ?_)
          · rw [hr2_eq]; sym_steps; sym_branch hlt
            · refine reaches_with_regs fun r3 hr3 => ?_
              exact Reaches.mono_pre (by sep_frame)
                (h3fc r3 (by rw [hr3]) (by rw [hr3]) (by rw [hr3]) (by rw [hr3]) (by rw [hr3])
                  (simd9To15_of_eq hsimd2 (by rw [hr3]; exact ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩)))
            · rw [slt_one_true_of_zero_or_neg1 h0] at hlt; cases hlt
          · subst hcw; rw [hr2_eq]; sym_steps; sym_branch hlt
            · rw [slt_one_false_of_pos h1 h63] at hlt; cases hlt
            · sym_steps
              have hpure_free : ctPtrW = ctPtrW ∧ ctPtrW ≠ 0#64 := ⟨rfl, hnz⟩
              sym_call (dealloc_no_refund_in_runtime_ctx m ctPtrW ctCap pa sa hpl hrt hm)
              have hcs_d : CalleeSavedPreserved _ _ := ‹_›
              refine reaches_with_regs fun r3 hr3 => ?_
              exact Reaches.mono_pre (by sep_frame)
                (h3fc r3 (by rw [hr3]) (by rw [hr3]) (by rw [hr3]) (by rw [hr3]) (by rw [hr3])
                  (simd9To15_after_sym_call hsimd2 hcs_d ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
                    (by rw [hr3]; exact ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩)))
        intro r3 hsp3 hx19_3 hx24_3 hx25_3 hx22_3 hsimd3
        have hr3_eq : r3 =
            { r3 with sp := spF, x19 := sretPtr, x24 := boxPtr, x25 := pqCapW, x22 := addrCapW } := by
          cases r3; dsimp at hsp3 hx19_3 hx24_3 hx25_3 hx22_3
          subst hsp3 hx19_3 hx24_3 hx25_3 hx22_3; rfl
        refine reaches_cleanup_elim m.Block pqCapW pqPtrW (by sep_frame; exact Entails.rfl)
          (fun h0 => ?_) (fun pqCap h1 h63 hcw hnz _hbnd => ?_)
        · rw [hr3_eq]; sym_steps; sym_branch hlt
          · refine reaches_with_regs fun r4 hr4 => ?_
            exact Reaches.mono_pre (by sep_frame)
              (h414 r4 (by rw [hr4]) (by rw [hr4]) (by rw [hr4]) (by rw [hr4])
                (simd9To15_of_eq hsimd3 (by rw [hr4]; exact ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩)))
          · rw [slt_one_true_of_zero_or_neg1 h0] at hlt; cases hlt
        · subst hcw; rw [hr3_eq]; sym_steps; sym_branch hlt
          · rw [slt_one_false_of_pos h1 h63] at hlt; cases hlt
          · sym_steps
            have hpure_free : pqPtrW = pqPtrW ∧ pqPtrW ≠ 0#64 := ⟨rfl, hnz⟩
            sym_call (dealloc_no_refund_in_runtime_ctx m pqPtrW pqCap pa sa hpl hrt hm)
            have hcs_d : CalleeSavedPreserved _ _ := ‹_›
            refine reaches_with_regs fun r4 hr4 => ?_
            exact Reaches.mono_pre (by sep_frame)
              (h414 r4 (by rw [hr4]) (by rw [hr4]) (by rw [hr4]) (by rw [hr4])
                (simd9To15_after_sym_call hsimd3 hcs_d ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
                  (by rw [hr4]; exact ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩)))
      intro r4 hsp4 hx19_4 hx24_4 hx22_4 hsimd4
      have hr4_eq : r4 =
          { r4 with sp := spF, x19 := sretPtr, x24 := boxPtr, x22 := addrCapW } := by
        cases r4; dsimp at hsp4 hx19_4 hx24_4 hx22_4
        subst hsp4 hx19_4 hx24_4 hx22_4; rfl
      refine reaches_cleanup_elim m.Block addrCapW addrPtrW (by sep_frame; exact Entails.rfl)
        (fun h0 => ?_) (fun addrCap h1 h63 hcw hnz _hbnd => ?_)
      · rw [hr4_eq]; sym_steps; sym_branch hlt
        · refine reaches_with_regs fun rD hrD => ?_
          exact Reaches.mono_pre (by sep_frame)
            (h43c rD (by rw [hrD]) (by rw [hrD]) (by rw [hrD])
              (simd9To15_of_eq hsimd4 (by rw [hrD]; exact ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩)))
        · rw [slt_one_true_of_zero_or_neg1 h0] at hlt; cases hlt
      · subst hcw; rw [hr4_eq]; sym_steps; sym_branch hlt
        · rw [slt_one_false_of_pos h1 h63] at hlt; cases hlt
        · sym_steps
          have hpure_free : addrPtrW = addrPtrW ∧ addrPtrW ≠ 0#64 := ⟨rfl, hnz⟩
          sym_call (dealloc_no_refund_in_runtime_ctx m addrPtrW addrCap pa sa hpl hrt hm)
          have hcs_d : CalleeSavedPreserved _ _ := ‹_›
          sym_steps to 0x43c
          refine reaches_with_regs fun rD hrD => ?_
          exact Reaches.mono_pre (by sep_frame)
            (h43c rD (by rw [hrD]) (by rw [hrD]) (by rw [hrD])
              (simd9To15_after_sym_call hsimd4 hcs_d ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
                (by rw [hrD]; exact ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩)))
    intro rD hspD hx19D hx24D hsimdD
    have hrD_eq : rD = { rD with sp := spF, x19 := sretPtr, x24 := boxPtr } := by
      cases rD; dsimp at hspD hx19D hx24D; subst hspD hx19D hx24D; rfl
    refine Reaches.mono_pre
      (show _ ⊢ ctx ∗ regsOwn { rD with sp := spF, x19 := sretPtr, x24 := boxPtr } ∗
        StackBelow spF (smSubStackNeed m) ∗
        ProstDecodeErrorBoxOwn m.Block 4 boxPtr ∗ m.Heap pa sa ∗
        SmCalleeSavedArea spF rb0 ∗ ptsToUninit spF 64 ∗
        ptsToU64 (spF + 0x40#64) .full addrPtrW ∗ ptsToU64 (spF + 0x48#64) .full pqPtrW ∗
        ptsToUninit (spF + 0x50#64) 240 ∗ ptsToUninit (spF + 0x148#64) 8 ∗
        ptsToUninit sretPtr 120 ∗ Rest by
        sep_rw [Entails.of_eq (congrArg regsOwn hrD_eq)]; sep_frame) ?_
    sym_steps
    have hpure_drop : boxPtr = boxPtr := rfl
    sym_call (drop_glue_decode_error_box_atom_ok m boxPtr 4 pa sa hpl hadrop hrt hm)
    have hcs_drop : CalleeSavedPreserved _ _ := ‹_›
    sym_steps to 0x448
    apply Reaches.with_ctx_ptsTo_discarded (ro_cst16_4f0_pts hpl hcodecs)
    sym_step
    apply Reaches.drop_discarded_after_regs
    refine reaches_with_regs fun r44c hr44c => ?_
    refine reaches_forget_u64 (spF + 0x40#64) addrPtrW (by sep_frame; exact Entails.rfl) ?_
    refine reaches_forget_u64 (spF + 0x48#64) pqPtrW (by sep_frame; exact Entails.rfl) ?_
    refine reaches_merge_uninit (spF + 0x48#64) 8 240 (by decide)
      (by rw [show (spF + 0x48#64) + 8#64 = spF + 0x50#64 by bv_omega]; sep_frame; exact Entails.rfl) ?_
    refine reaches_merge_uninit (spF + 0x40#64) 8 248 (by decide)
      (by rw [show (spF + 0x40#64) + 8#64 = spF + 0x48#64 by bv_omega]; sep_frame; exact Entails.rfl) ?_
    refine reaches_merge_uninit spF 64 256 (by decide) (by sep_frame; exact Entails.rfl) ?_
    have hsimd44c : Simd9To15Eq rb0 r44c :=
      simd9To15_after_sym_call hsimdD hcs_drop ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
        (by rw [hr44c]; exact ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩)
    exact Reaches.mono_pre (by sep_frame)
      (sm_epilogue_q0_at_44c m rb0 r44c spF sretPtr (ro16SpeTag cst16_off4f0Atom)
        .invalidProtobufEncoding (m.Heap pa sa ∗ Rest) Post hcodecs hsp0 h432_le hspF_def
        hsret ro16_4f0_ok.1 ro16_4f0_ok.2 smNonDup_invalidProtobuf
        (by rw [hr44c]) (by rw [hr44c]) hsimd44c (by rw [hr44c]; dsimp only; decide)
        hpost)

end LibsignalBinary.Proofs.Protocol.CodecsWireMsg7c
