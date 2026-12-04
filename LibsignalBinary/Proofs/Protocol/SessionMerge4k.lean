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
public import LibsignalBinary.Proofs.Runtime.Spec
public import LibsignalBinary.Proofs.Protocol.Placement -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Protocol.DefsLayout -- proof-setup: allow-public-import
import LibsignalBinary.Proofs.Protocol.DefsSpecsWire
import LibsignalBinary.Proofs.Protocol.DropGlue
public import LibsignalBinary.Proofs.Protocol.SessionMerge1a -- proof-setup: allow-public-import
import LibsignalBinary.Proofs.Protocol.SessionMerge1
public import LibsignalBinary.Proofs.Protocol.SessionMerge2a -- proof-setup: allow-public-import
import LibsignalBinary.Proofs.Protocol.SessionMerge3e
public import LibsignalBinary.Proofs.Protocol.SessionMerge4a -- proof-setup: allow-public-import
public import GeneratedLean.ProtocolAtoms -- proof-setup: allow-public-import

/-!
# `P029` (`SessionStructure::merge_field`) Tag 7 Framing, Errors & Stack Drop (`SessionMerge4k`)

Proves `SsWithoutRecvOwn` framing, `recv_err_push_at_414`, `recv_wt_err_at_3f4` (`+0x3f4..+0x428`),
and `drop_stack_chain_to_414` (`+0x2c8..+0x318`) for [LibsignalBinary](../../../README.md).
-/

set_option autoImplicit false

public section

namespace LibsignalBinary.Proofs.Protocol.SessionMerge4k

open Arm64
open Arm64.Process (ProcessOutcome)
open Carbon (CalleeSavedPreserved StackBelow MachineRegs SepProp SepPersistent Dfrac Entails
  ptsTo ptsToU32 ptsToU64 ptsToUninit regsOwn Reaches ReachesAt
  ptsTo_append ptsToUninit_add ptsTo_uninit_of_full sepConj_mono_left bupd_frame_r
  pure_sepConj_intro_left pure_sepConj_elim_left)
open Carbon.ObjLink (LinkPlacement CodeAtomLoaded)
open VerifiedLibraries.Mallocng (MallocngIface)
open VerifiedLibraries.Mallocng.Pure (mallocPhysCost mallocSlotsCost)
open LibsignalBinary.Proofs.Runtime.Spec (RuntimeLoadedCtx)
open LibsignalBinary.Proofs.Protocol.Placement (ProtocolPlacementCore ProtocolAllocDropCtx)
open LibsignalBinary.Proofs.Protocol.DefsLayout (vecNoneNicheWord RustVecU8Own VecProtoChainOwn
  OptProtoChainKeyOwn ProtoChainData ProtoChainOwn OptProtoChainOwn OptPendingPreKeyOwn
  OptPendingKyberOwn ProtoSessionData SessionStructureOwn)
open LibsignalBinary.Proofs.Protocol.DefsSpecsWire (
  prostDecodeErrorFromCallSpec_frameX16 prostDecodeErrorFromCallSpec_frameX30)
open LibsignalBinary.Proofs.Protocol.DropGlue (
  dropGlueVecMkSpec_frameX16 dropGlueVecMkSpec_frameX30 drop_glue_vec_message_key_atom_ok)
open LibsignalBinary.Proofs.Protocol.SessionMerge1a (varintErrPhys varintErrSlots)
open LibsignalBinary.Proofs.Protocol.SessionMerge1 (ProstDecodeErrLeOwn prostKindNonOwning_of_word)
open LibsignalBinary.Proofs.Protocol.SessionMerge2a (ProtocolMergeExtDeps chainMergeSubStack
  reaches_bind_framed reaches_materialize_any reaches_forget_any uninit_split ofNat64_eq_zero_iff
  dealloc_no_refund_ok prostDecodeErrLe_of_inner0)
open LibsignalBinary.Proofs.Protocol.SessionMerge3e (ptsTo_join_wt_tail38)
open LibsignalBinary.Proofs.Protocol.SessionMerge4a (sessionStructureMergeFieldAtom ssSubStack
  ssSubStack_bounds ss_sub240_bound ss_sp0_aligned SsSavedRegs ssSavedRegs_upd ssSavedRegs_post_call
  SsSavedArea SsMergePost ss_stackNeed_eq ss_uninit160_8_8_144 ss_err_push_le2_at_758)
open LibsignalBinary.Generated.Protocol (cst16_off6d0Atom
  lanon_c518ed943afc4d1f65a73b0e5cb56628_156Atom)

attribute [local simp]
  prostDecodeErrorFromCallSpec_frameX16 prostDecodeErrorFromCallSpec_frameX30
  dropGlueVecMkSpec_frameX16 dropGlueVecMkSpec_frameX30

attribute [local irreducible] chainMergeSubStack ssSubStack

/-! ## 1. `SsWithoutRecvOwn` Framing & `tag = 7` Error Epilogues (`+0x414`, `+0x3f4`) -/

/-- All 12 non-`receiverChains` fields of `SessionStructureOwn`. -/
@[expose] def SsWithoutRecvOwn (block : BitVec 64 → Nat → SepProp)
    (ptr : BitVec 64) (sd : ProtoSessionData) : SepProp :=
  RustVecU8Own block ptr .full sd.localIdentityPublic ∗
  RustVecU8Own block (ptr + 0x18#64) .full sd.remoteIdentityPublic ∗
  RustVecU8Own block (ptr + 0x30#64) .full sd.rootKey ∗
  RustVecU8Own block (ptr + 0x60#64) .full sd.aliceBaseKey ∗
  RustVecU8Own block (ptr + 0x78#64) .full sd.pqRatchetState ∗
  OptProtoChainOwn block (ptr + 0x90#64) .full sd.senderChain ∗
  OptPendingPreKeyOwn block (ptr + 0xf8#64) .full sd.pendingPreKey ∗
  OptPendingKyberOwn block (ptr + 0x128#64) .full sd.pendingKyberPreKey ∗
  ptsToU32 (ptr + 0x148#64) .full sd.sessionVersion ∗
  ptsToU32 (ptr + 0x14c#64) .full sd.previousCounter ∗
  ptsToU32 (ptr + 0x150#64) .full sd.remoteRegistrationId ∗
  ptsToU32 (ptr + 0x154#64) .full sd.localRegistrationId

theorem unpack_session_recv (block : BitVec 64 → Nat → SepProp) (ptr : BitVec 64)
    (sd : ProtoSessionData) :
    SessionStructureOwn block ptr .full sd ⊢
      ⌜ptr.toNat + 344 ≤ 2 ^ 64⌝ ∗ SsWithoutRecvOwn block ptr sd ∗
        VecProtoChainOwn block (ptr + 0x48#64) .full sd.receiverChains := by
  unfold SessionStructureOwn SsWithoutRecvOwn
  exact pure_sepConj_elim_left fun h344 => pure_sepConj_intro_left h344 (by sep_frame)

theorem pack_session_with_recv (block : BitVec 64 → Nat → SepProp) (selfPtr : BitVec 64)
    (sd : ProtoSessionData) (chs : List ProtoChainData) (h344 : selfPtr.toNat + 344 ≤ 2 ^ 64) :
    (SsWithoutRecvOwn block selfPtr sd ∗ VecProtoChainOwn block (selfPtr + 0x48#64) .full chs) ⊢
    SessionStructureOwn block selfPtr .full { sd with receiverChains := chs } := by
  unfold SessionStructureOwn SsWithoutRecvOwn; dsimp only
  exact pure_sepConj_intro_left h344 (by sep_frame)

attribute [local irreducible] SsWithoutRecvOwn

theorem recv_err_push_at_414 {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx] {r : MachineRegs}
    (m : MallocngIface onExit pl) (depth : Nat)
    (selfPtr bufPtrPtr slicePtr dataPtr errPtr : BitVec 64)
    (dq : Dfrac) (sdCur : ProtoSessionData) (bs : List (BitVec 8))
    (res : Option (ProtoSessionData × List (BitVec 8))) (paCur saCur physOut slotsOut : Nat) (rb : MachineRegs)
    (hsp : rb.sp.toNat % 16 = 0) (hsp512 : 512 + chainMergeSubStack depth m ≤ rb.sp.toNat)
    (hd2 : 2 ≤ depth) (hres : res = none)
    (hpa128 : mallocPhysCost 128 ≤ paCur) (hsa128 : mallocSlotsCost 128 ≤ saCur)
    (hpa : physOut ≤ paCur - mallocPhysCost 128) (hsa : slotsOut ≤ saCur - mallocSlotsCost 128)
    (hpl : ProtocolPlacementCore pl) (hcode : ctx ⊢ CodeAtomLoaded sessionStructureMergeFieldAtom pl)
    (hext : ProtocolMergeExtDeps onExit pl ctx m) (hs : SsSavedRegs rb r) (hx0 : r.x0 = errPtr) :
    Reaches onExit (pl.atomAddr sessionStructureMergeFieldAtom.id + 0x414#64)
      (ctx ∗ regsOwn r ∗ SsSavedArea rb (ssSubStack depth m) ∗ ptsToUninit (rb.sp - 240#64) 160 ∗
        SessionStructureOwn m.Block selfPtr .full sdCur ∗ ptsToU64 bufPtrPtr .full slicePtr ∗
        ptsToUninit slicePtr 16 ∗ ptsTo dataPtr dq bs ∗ ProstDecodeErrLeOwn m.Block 2 errPtr ∗ m.Heap paCur saCur)
      (SsMergePost m depth selfPtr bufPtrPtr slicePtr dataPtr dq bs res physOut slotsOut rb) := by
  have hsp240 : 240 + ssSubStack depth m ≤ rb.sp.toNat := by rw [Nat.add_comm, ss_stackNeed_eq]; exact hsp512
  have hsp0_bd := ss_sub240_bound hsp240; have hsp_al := ss_sp0_aligned hsp hsp240
  rw [ss_uninit160_8_8_144 (rb.sp - 240#64) hsp0_bd]; dsimp only [SsSavedArea]
  have hsp_r := hs.1; have hx29_r := hs.2.1
  have hr_eq : r = { r with
      x0 := errPtr, x29 := (rb.sp - 240#64) + 176#64, sp := rb.sp - 240#64 } := by
    cases r; dsimp at hsp_r hx29_r hx0; subst hsp_r hx29_r hx0; rfl
  rw [hr_eq]; sym_steps to 0x758; sym_bind_regs rErr
  exact Reaches.mono_pre (by dsimp only [SsSavedArea, ptsToU64]; sep_frame)
    (ss_err_push_le2_at_758 (r := rErr) m depth selfPtr bufPtrPtr slicePtr dataPtr errPtr
      (pl.atomAddr cst16_off6d0Atom.id) 16#64 (pl.atomAddr lanon_c518ed943afc4d1f65a73b0e5cb56628_156Atom.id) 15#64
      dq sdCur bs res paCur saCur physOut slotsOut rb hsp hsp512 hd2 hres hpa128 hsa128 hpa hsa hpl hcode hext
      (ssSavedRegs_upd rErr hs) rfl rfl rfl rfl rfl)

theorem recv_wt_err_at_3f4 {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx] {r : MachineRegs}
    (m : MallocngIface onExit pl) (depth : Nat)
    (selfPtr bufPtrPtr slicePtr dataPtr : BitVec 64) (dq : Dfrac)
    (sdCur : ProtoSessionData) (bs : List (BitVec 8))
    (res : Option (ProtoSessionData × List (BitVec 8))) (paCur saCur physOut slotsOut : Nat) (rb : MachineRegs)
    (hsp : rb.sp.toNat % 16 = 0) (hsp512 : 512 + chainMergeSubStack depth m ≤ rb.sp.toNat)
    (hd2 : 2 ≤ depth) (hres : res = none)
    (hpa_in : varintErrPhys ≤ paCur) (hsa_in : varintErrSlots ≤ saCur)
    (hpa : physOut ≤ paCur - varintErrPhys) (hsa : slotsOut ≤ saCur - varintErrSlots)
    (hpl : ProtocolPlacementCore pl) (hcode : ctx ⊢ CodeAtomLoaded sessionStructureMergeFieldAtom pl)
    (hext : ProtocolMergeExtDeps onExit pl ctx m) (hs : SsSavedRegs rb r) :
    Reaches onExit (pl.atomAddr sessionStructureMergeFieldAtom.id + 0x3f4#64)
      (ctx ∗ regsOwn r ∗ SsSavedArea rb (ssSubStack depth m) ∗ ptsToUninit (rb.sp - 240#64) 160 ∗
        SessionStructureOwn m.Block selfPtr .full sdCur ∗ ptsToU64 bufPtrPtr .full slicePtr ∗
        ptsToUninit slicePtr 16 ∗ ptsTo dataPtr dq bs ∗ m.Heap paCur saCur)
      (SsMergePost m depth selfPtr bufPtrPtr slicePtr dataPtr dq bs res physOut slotsOut rb) := by
  have hsp240 : 240 + ssSubStack depth m ≤ rb.sp.toNat := by rw [Nat.add_comm, ss_stackNeed_eq]; exact hsp512
  have hsp0_bd := ss_sub240_bound hsp240; have hsp_al := ss_sp0_aligned hsp hsp240
  have hfrom_st := (ssSubStack_bounds depth m hd2).2.2.2.2.2.2.2.2.1
  have hv410 := hpl.no_veneers sessionStructureMergeFieldAtom.id 0x410
  have hu160 : ptsToUninit (rb.sp - 240#64) 160 =
      (ptsToUninit (rb.sp - 240#64) 112 ∗ ptsToUninit (rb.sp - 240#64 + 112#64) 8 ∗
       ptsToUninit (rb.sp - 240#64 + 120#64) 1 ∗ ptsToUninit (rb.sp - 240#64 + 121#64) 1 ∗
       ptsToUninit (rb.sp - 240#64 + 122#64) 38) := by
    have h0 : ptsToUninit (rb.sp - 240#64) 160 = ptsToUninit ((rb.sp - 240#64) + 0#64) (160 - 0) := by rw [BitVec.add_zero]
    rw [h0, uninit_split _ 0 112 160 (by omega) (by omega), uninit_split _ 112 8 160 (by omega) (by omega),
        uninit_split _ 120 1 160 (by omega) (by omega), uninit_split _ 121 1 160 (by omega) (by omega), BitVec.add_zero]
  rw [hu160]; have hsp_r := hs.1; have hx29_r := hs.2.1
  have hr_eq : r = { r with
      x29 := (rb.sp - 240#64) + 176#64, sp := rb.sp - 240#64 } := by
    cases r; dsimp at hsp_r hx29_r; subst hsp_r hx29_r; rfl
  rw [hr_eq]; dsimp only [SsSavedArea]; sym_steps
  refine reaches_materialize_any (rb.sp - 240#64 + 122#64) 38 (by sep_frame; exact Entails.rfl) fun tail38 htail38 => ?_
  let kw := 9223372036854775814#64
  let b2 := BitVec.truncate 8 (BitVec.zeroExtend 64 (BitVec.truncate 32 2#64))
  let tail40 := [r.x2.truncate 8, b2] ++ tail38
  have hcomb := ptsTo_join_wt_tail38 (rb.sp - 240#64 + 112#64) kw (r.x2.truncate 8) b2 tail38 htail38
  simp only [show (rb.sp - 240#64 + 112#64) + 8#64 = rb.sp - 240#64 + 120#64 by bv_omega,
    show (rb.sp - 240#64 + 112#64) + 9#64 = rb.sp - 240#64 + 121#64 by bv_omega,
    show (rb.sp - 240#64 + 112#64) + 10#64 = rb.sp - 240#64 + 122#64 by bv_omega] at hcomb
  sep_rw [Entails.of_eq hcomb]
  rw [show (rb.sp - 240#64 + 176#64) - 64#64 = rb.sp - 240#64 + 112#64 by bv_omega]
  have h112_bd : (rb.sp - 240#64 + 112#64).toNat + 48 ≤ 2 ^ 64 := by simp only [BitVec.toNat_add, BitVec.toNat_ofNat]; omega
  have hlen48 : 8 + tail40.length = 48 := by simp [tail40, htail38]
  unfold varintErrPhys at hpa_in hpa; unfold varintErrSlots at hsa_in hsa
  sym_call (hext.prost_err_from_ok (rb.sp - 240#64 + 112#64) .full (leBytes64 kw ++ tail40) paCur saCur)
  have hcall_cs : CalleeSavedPreserved _ _ := ‹_›
  have hno := prostKindNonOwning_of_word tail40 (by simp [tail40, htail38]) (k := 6) (by decide) rfl
  sep_rw [prostDecodeErrLe_of_inner0 m.Block 2 rb_ret.x0 (leBytes64 kw ++ tail40) hno]; sym_bind_regs rRet
  refine reaches_forget_any (rb.sp - 240#64 + 112#64) (leBytes64 kw ++ tail40) 48 hno.1 (by sep_frame; exact Entails.rfl) ?_
  have hm160 : ptsToUninit (rb.sp - 240#64) 160 = (ptsToUninit (rb.sp - 240#64) 112 ∗ ptsToUninit (rb.sp - 240#64 + 112#64) 48) := by
    have h0 : ptsToUninit (rb.sp - 240#64) 160 = ptsToUninit ((rb.sp - 240#64) + 0#64) (160 - 0) := by rw [BitVec.add_zero]
    rw [h0, uninit_split _ 0 112 160 (by omega) (by omega), BitVec.add_zero]
  exact Reaches.mono_pre (by dsimp only [SsSavedArea]; rw [hm160]; sep_frame)
    (recv_err_push_at_414 (r := rRet) m depth selfPtr bufPtrPtr slicePtr dataPtr rb_ret.x0
      dq sdCur bs res (paCur - mallocPhysCost 72) (saCur - mallocSlotsCost 72) physOut slotsOut rb
      hsp hsp512 hd2 hres (by omega) (by omega) (by omega) (by omega)
      hpl hcode hext (ssSavedRegs_post_call rRet hs hcall_cs) rfl)

/-! ## 2. Stack `Chain` Drop on `Err` (`+0x2c8..+0x318`) -/

private theorem uninit_of_vecHdr24 (p w0 w1 w2 : BitVec 64) :
    (ptsToU64 p .full w0 ∗ ptsToU64 (p + 8#64) .full w1 ∗ ptsToU64 (p + 16#64) .full w2) ⊢ |==> ptsToUninit p 24 := by
  have h16 : (ptsToU64 (p + 8#64) .full w1 ∗ ptsToU64 (p + 16#64) .full w2) = ptsTo (p + 8#64) .full (leBytes64 w1 ++ leBytes64 w2) := by
    have h := ptsTo_append (addr := p + 8#64) (dq := .full) (bs1 := leBytes64 w1) (bs2 := leBytes64 w2) (by simp)
    rw [show (leBytes64 w1).length = 8 by simp, show (p + 8#64) + 8#64 = p + 16#64 by bv_omega] at h; exact h.symm
  have h24 : (ptsToU64 p .full w0 ∗ ptsTo (p + 8#64) .full (leBytes64 w1 ++ leBytes64 w2)) =
      ptsTo p .full (leBytes64 w0 ++ (leBytes64 w1 ++ leBytes64 w2)) := by
    have h := ptsTo_append (addr := p) (dq := .full) (bs1 := leBytes64 w0) (bs2 := leBytes64 w1 ++ leBytes64 w2) (by simp)
    rw [show (leBytes64 w0).length = 8 by simp] at h; exact h.symm
  rw [h16, h24]; exact (show (leBytes64 w0 ++ (leBytes64 w1 ++ leBytes64 w2)).length = 24 by simp) ▸ ptsTo_uninit_of_full p _

private theorem reaches_forget_vecHdr24 {onExit : ProcessOutcome → Prop} {pc : BitVec 64}
    {P R : SepProp} (p w0 w1 w2 : BitVec 64) {post : BitVec 64 → SepProp}
    (hperm : P ⊢ (ptsToU64 p .full w0 ∗ ptsToU64 (p + 8#64) .full w1 ∗ ptsToU64 (p + 16#64) .full w2) ∗ R)
    (hk : Reaches onExit pc (ptsToUninit p 24 ∗ R) post) : Reaches onExit pc P post :=
  Reaches.bupd_left (Entails.trans hperm (Entails.trans (sepConj_mono_left R (uninit_of_vecHdr24 p w0 w1 w2)) (bupd_frame_r _ R))) hk

private theorem reaches_forget_vec_data {onExit : ProcessOutcome → Prop} {pc : BitVec 64}
    {P R : SepProp} (bufPtr : BitVec 64) (cap : Nat) (bs : List (BitVec 8))
    (hle : bs.length ≤ cap) (hbnd : cap ≤ 2 ^ 64) {post : BitVec 64 → SepProp}
    (hperm : P ⊢ (ptsTo bufPtr .full bs ∗ ptsToUninit (bufPtr + BitVec.ofNat 64 bs.length) (cap - bs.length)) ∗ R)
    (hk : Reaches onExit pc (ptsToUninit bufPtr cap ∗ R) post) : Reaches onExit pc P post := by
  refine Reaches.mono_pre hperm (reaches_forget_any bufPtr bs bs.length rfl (by sep_frame; exact Entails.rfl) ?_)
  have hm := (ptsToUninit_add (addr := bufPtr) (m := bs.length) (n := cap - bs.length) (by omega)).symm
  rw [show bs.length + (cap - bs.length) = cap by omega] at hm
  exact Reaches.mono_pre (by sep_rw [Entails.of_eq hm]; sep_frame) hk

private theorem slt_one_eq_true_iff {cap : Nat} (h63 : cap < 2 ^ 63) :
    BitVec.slt (BitVec.ofNat 64 cap) 1#64 = true ↔ cap = 0 := by
  have htn : (BitVec.ofNat 64 cap).toNat = cap := by rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
  simp only [BitVec.slt, BitVec.toInt, htn, show (1#64 : BitVec 64).toNat = 1 from rfl, decide_eq_true_eq]; omega

private theorem drop_ss_vec_cbz {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx] {r : MachineRegs}
    (m : MallocngIface onExit pl) (depth startOff nextOff vecOff : Nat)
    (bs : List (BitVec 8)) (pa sa : Nat) (rb : MachineRegs) (hs : SsSavedRegs rb r)
    (hstep_cbz : ∀ (cap : Nat) (bufPtr : BitVec 64),
      (rb.sp - 240#64 + BitVec.ofNat 64 vecOff).toNat + 24 ≤ 2 ^ 64 →
      bs.length ≤ cap → cap < 2 ^ 63 → bufPtr ≠ 0#64 → bufPtr.toNat + cap ≤ 2 ^ 64 →
      Reaches onExit (pl.atomAddr sessionStructureMergeFieldAtom.id + BitVec.ofNat 64 startOff)
        (ctx ∗ regsOwn { r with x29 := (rb.sp - 240#64) + 176#64, sp := rb.sp - 240#64 } ∗
          StackBelow (rb.sp - 240#64) (ssSubStack depth m) ∗
          ptsToU64 (rb.sp - 240#64 + BitVec.ofNat 64 vecOff) .full (BitVec.ofNat 64 cap) ∗
          ptsToU64 ((rb.sp - 240#64 + BitVec.ofNat 64 vecOff) + 8#64) .full bufPtr ∗
          ptsToU64 ((rb.sp - 240#64 + BitVec.ofNat 64 vecOff) + 16#64) .full (BitVec.ofNat 64 bs.length) ∗
          (if cap = 0 then Carbon.emp else ptsTo bufPtr .full bs ∗
            ptsToUninit (bufPtr + BitVec.ofNat 64 bs.length) (cap - bs.length) ∗ m.Block bufPtr cap) ∗ m.Heap pa sa)
        (fun pc' => ⌜pc' = pl.atomAddr sessionStructureMergeFieldAtom.id + BitVec.ofNat 64 nextOff⌝ ∗
          ∃ₛ rOut : MachineRegs,
            ⌜SsSavedRegs rb rOut ∧ rOut.x19 = r.x19 ∧ rOut.x20 = (if startOff = 0x2c8 then r.x0 else r.x20)⌝ ∗
            regsOwn rOut ∗ StackBelow (rb.sp - 240#64) (ssSubStack depth m) ∗
            ptsToUninit (rb.sp - 240#64 + BitVec.ofNat 64 vecOff) 24 ∗ m.Heap pa sa)) :
    ReachesAt onExit
      (pl.atomAddr sessionStructureMergeFieldAtom.id + BitVec.ofNat 64 startOff)
      (pl.atomAddr sessionStructureMergeFieldAtom.id + BitVec.ofNat 64 nextOff)
      (ctx ∗ regsOwn r ∗ StackBelow (rb.sp - 240#64) (ssSubStack depth m) ∗
        RustVecU8Own m.Block (rb.sp - 240#64 + BitVec.ofNat 64 vecOff) .full bs ∗ m.Heap pa sa)
      (∃ₛ rOut : MachineRegs,
        ⌜SsSavedRegs rb rOut ∧ rOut.x19 = r.x19 ∧ rOut.x20 = (if startOff = 0x2c8 then r.x0 else r.x20)⌝ ∗
        regsOwn rOut ∗ StackBelow (rb.sp - 240#64) (ssSubStack depth m) ∗
        ptsToUninit (rb.sp - 240#64 + BitVec.ofNat 64 vecOff) 24 ∗ m.Heap pa sa) := by
  unfold ReachesAt; have hsp_r := hs.1; have hx29_r := hs.2.1
  have hr_eq : r = { r with
      x29 := (rb.sp - 240#64) + 176#64, sp := rb.sp - 240#64 } := by
    cases r; dsimp at hsp_r hx29_r; subst hsp_r hx29_r; rfl
  rw [hr_eq]; sym_open_inv [RustVecU8Own] as ⟨cap, bufPtr, hhdr, hle, hc63, hp_ne, hbnd⟩
  simp only [↓reduceIte]; exact hstep_cbz cap bufPtr hhdr hle hc63 hp_ne hbnd

set_option maxHeartbeats 400000 in
theorem drop_stack_chain_to_414 {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx] {r : MachineRegs}
    (m : MallocngIface onExit pl) (depth : Nat)
    (selfPtr bufPtrPtr slicePtr dataPtr errPtr : BitVec 64)
    (dq : Dfrac) (chErr : ProtoChainData) (sdCur : ProtoSessionData) (bs : List (BitVec 8))
    (res : Option (ProtoSessionData × List (BitVec 8))) (paCur saCur physOut slotsOut : Nat) (rb : MachineRegs)
    (hsp : rb.sp.toNat % 16 = 0) (hsp512 : 512 + chainMergeSubStack depth m ≤ rb.sp.toNat)
    (hd2 : 2 ≤ depth) (hres : res = none)
    (hpa128 : mallocPhysCost 128 ≤ paCur) (hsa128 : mallocSlotsCost 128 ≤ saCur)
    (hpa : physOut ≤ paCur - mallocPhysCost 128) (hsa : slotsOut ≤ saCur - mallocSlotsCost 128)
    (hpl : ProtocolPlacementCore pl) (hcode : ctx ⊢ CodeAtomLoaded sessionStructureMergeFieldAtom pl)
    (halloc : ctx ⊢ ProtocolAllocDropCtx pl) (hrt : ctx ⊢ RuntimeLoadedCtx pl) (hm : ctx ⊢ m.Ctx)
    (hext : ProtocolMergeExtDeps onExit pl ctx m)
    (hs : SsSavedRegs rb r) (hx0 : r.x0 = errPtr) (hx19 : r.x19 = rb.sp - 240#64 + 8#64) :
    Reaches onExit (pl.atomAddr sessionStructureMergeFieldAtom.id + 0x2c8#64)
      (ctx ∗ regsOwn r ∗ SsSavedArea rb (ssSubStack depth m) ∗ ptsToUninit (rb.sp - 240#64) 8 ∗
        ProtoChainOwn m.Block (rb.sp - 240#64 + 8#64) .full chErr ∗ ptsToUninit (rb.sp - 240#64 + 112#64) 48 ∗
        SessionStructureOwn m.Block selfPtr .full sdCur ∗ ptsToU64 bufPtrPtr .full slicePtr ∗
        ptsToUninit slicePtr 16 ∗ ptsTo dataPtr dq bs ∗ ProstDecodeErrLeOwn m.Block 2 errPtr ∗ m.Heap paCur saCur)
      (SsMergePost m depth selfPtr bufPtrPtr slicePtr dataPtr dq bs res physOut slotsOut rb) := by
  have hsp240 : 240 + ssSubStack depth m ≤ rb.sp.toNat := by rw [Nat.add_comm, ss_stackNeed_eq]; exact hsp512
  have hsp0_bd := ss_sub240_bound hsp240; have hsp_al := ss_sp0_aligned hsp hsp240
  have hst_bnds := ssSubStack_bounds depth m hd2
  have hst_free := hst_bnds.2.2.2.2.2.2.2.2.2.2.1; have hst_dmk := hst_bnds.2.2.2.2.2.2.2.2.2.2.2.1
  have hv2dc := hpl.no_veneers sessionStructureMergeFieldAtom.id 0x2dc
  have hv2f0 := hpl.no_veneers sessionStructureMergeFieldAtom.id 0x2f0
  have hv308 := hpl.no_veneers sessionStructureMergeFieldAtom.id 0x308
  have hv310 := hpl.no_veneers sessionStructureMergeFieldAtom.id 0x310
  sym_open_inv [ProtoChainOwn] as ⟨_h104⟩
  simp only [show (rb.sp - 240#64 + 8#64) + 24#64 = rb.sp - 240#64 + 32#64 by bv_omega,
             show (rb.sp - 240#64 + 8#64) + 48#64 = rb.sp - 240#64 + 56#64 by bv_omega,
             show (rb.sp - 240#64 + 8#64) + 72#64 = rb.sp - 240#64 + 80#64 by bv_omega]
  dsimp only [SsSavedArea]
  -- 1. Drop senderRatchetKey (+0x2c8..+0x2e0)
  have hd1 := drop_ss_vec_cbz (ctx := ctx) (r := r) m depth 0x2c8 0x2e0 8 chErr.senderRatchetKey paCur saCur rb hs
    (fun cap bufPtr _ hle hc63 hp_ne _ => by
      have h64 : cap < 2 ^ 64 := Nat.lt_trans hc63 (by decide)
      simp only [show (rb.sp - 240#64 + 8#64) + 8#64 = rb.sp - 240#64 + 16#64 by bv_omega,
                 show (rb.sp - 240#64 + 8#64) + 16#64 = rb.sp - 240#64 + 24#64 by bv_omega]
      sym_steps; sym_branch hcbz
      · have hc0 : cap = 0 := (ofNat64_eq_zero_iff h64).mp hcbz; subst hc0; simp only [↓reduceIte]
        refine reaches_forget_vecHdr24 (rb.sp - 240#64 + 8#64) _ _ _
          (by simp only [show (rb.sp - 240#64 + 8#64) + 8#64 = rb.sp - 240#64 + 16#64 by bv_omega,
                         show (rb.sp - 240#64 + 8#64) + 16#64 = rb.sp - 240#64 + 24#64 by bv_omega]; sep_frame; exact Entails.rfl) ?_
        sym_bind_regs rOut; sym_pack_post [rOut]; exact ssSavedRegs_upd rOut hs
      · have hc_ne : cap ≠ 0 := fun h0 => by subst h0; simp at hcbz
        simp only [hc_ne, ↓reduceIte]
        refine reaches_forget_vec_data bufPtr cap _ hle (Nat.le_of_lt h64) (by sep_frame; exact Entails.rfl) ?_
        sym_steps; sym_call (dealloc_no_refund_ok m bufPtr cap paCur saCur hpl hrt hm)
        have hcs : CalleeSavedPreserved _ _ := ‹_›
        refine reaches_forget_vecHdr24 (rb.sp - 240#64 + 8#64) _ _ _
          (by simp only [show (rb.sp - 240#64 + 8#64) + 8#64 = rb.sp - 240#64 + 16#64 by bv_omega,
                         show (rb.sp - 240#64 + 8#64) + 16#64 = rb.sp - 240#64 + 24#64 by bv_omega]; sep_frame; exact Entails.rfl) ?_
        sym_bind_regs rOut; sym_pack_post [rOut]; exact ssSavedRegs_post_call rOut hs hcs)
  refine reaches_bind_framed (by sep_frame; exact Entails.rfl) hd1 ?_
  sym_open_inv as ⟨r1, hs1, hx19_1, hx20_1⟩; simp only [↓reduceIte, hx19, hx0] at hx19_1 hx20_1
  -- 2. Drop senderRatchetKeyPrivate (+0x2e0..+0x2f4)
  have hd2_v := drop_ss_vec_cbz (ctx := ctx) (r := r1) m depth 0x2e0 0x2f4 32 chErr.senderRatchetKeyPrivate paCur saCur rb hs1
    (fun cap bufPtr _ hle hc63 hp_ne _ => by
      have h64 : cap < 2 ^ 64 := Nat.lt_trans hc63 (by decide)
      simp only [show (rb.sp - 240#64 + 32#64) + 8#64 = rb.sp - 240#64 + 40#64 by bv_omega,
                 show (rb.sp - 240#64 + 32#64) + 16#64 = rb.sp - 240#64 + 48#64 by bv_omega]
      sym_steps; sym_branch hcbz
      · have hc0 : cap = 0 := (ofNat64_eq_zero_iff h64).mp hcbz; subst hc0; simp only [↓reduceIte]
        refine reaches_forget_vecHdr24 (rb.sp - 240#64 + 32#64) _ _ _
          (by simp only [show (rb.sp - 240#64 + 32#64) + 8#64 = rb.sp - 240#64 + 40#64 by bv_omega,
                         show (rb.sp - 240#64 + 32#64) + 16#64 = rb.sp - 240#64 + 48#64 by bv_omega]; sep_frame; exact Entails.rfl) ?_
        sym_bind_regs rOut; sym_pack_post [rOut]; exact ssSavedRegs_upd rOut hs1
      · have hc_ne : cap ≠ 0 := fun h0 => by subst h0; simp at hcbz
        simp only [hc_ne, ↓reduceIte]
        refine reaches_forget_vec_data bufPtr cap _ hle (Nat.le_of_lt h64) (by sep_frame; exact Entails.rfl) ?_
        sym_steps; sym_call (dealloc_no_refund_ok m bufPtr cap paCur saCur hpl hrt hm)
        have hcs : CalleeSavedPreserved _ _ := ‹_›
        refine reaches_forget_vecHdr24 (rb.sp - 240#64 + 32#64) _ _ _
          (by simp only [show (rb.sp - 240#64 + 32#64) + 8#64 = rb.sp - 240#64 + 40#64 by bv_omega,
                         show (rb.sp - 240#64 + 32#64) + 16#64 = rb.sp - 240#64 + 48#64 by bv_omega]; sep_frame; exact Entails.rfl) ?_
        sym_bind_regs rOut; sym_pack_post [rOut]; exact ssSavedRegs_post_call rOut hs1 hcs)
  refine reaches_bind_framed (by sep_frame; exact Entails.rfl) hd2_v ?_
  sym_open_inv as ⟨r2, hs2, hx19_2, hx20_2⟩
  simp only [show (0x2e0 = 0x2c8) = False by decide, ↓reduceIte, hx19_1, hx20_1] at hx19_2 hx20_2
  -- 3. Drop chainKey (+0x2f4..+0x30c)
  have hd3_ck : ReachesAt onExit
      (pl.atomAddr sessionStructureMergeFieldAtom.id + 0x2f4#64)
      (pl.atomAddr sessionStructureMergeFieldAtom.id + 0x30c#64)
      (ctx ∗ regsOwn r2 ∗ StackBelow (rb.sp - 240#64) (ssSubStack depth m) ∗
        OptProtoChainKeyOwn m.Block (rb.sp - 240#64 + 80#64) .full chErr.chainKey ∗ m.Heap paCur saCur)
      (∃ₛ r3 : MachineRegs,
        ⌜SsSavedRegs rb r3 ∧ r3.x19 = rb.sp - 240#64 + 8#64 ∧ r3.x20 = errPtr⌝ ∗
        regsOwn r3 ∗ StackBelow (rb.sp - 240#64) (ssSubStack depth m) ∗
        ptsToUninit (rb.sp - 240#64 + 80#64) 32 ∗ m.Heap paCur saCur) := by
    unfold ReachesAt; have hsp2 := hs2.1; have hx29_2 := hs2.2.1
    have hr2_eq : r2 = { r2 with
        x19 := rb.sp - 240#64 + 8#64, x20 := errPtr, x29 := (rb.sp - 240#64) + 176#64, sp := rb.sp - 240#64 } := by
      cases r2; dsimp at hsp2 hx29_2 hx19_2 hx20_2; subst hsp2 hx29_2 hx19_2 hx20_2; rfl
    rw [hr2_eq]
    cases chErr.chainKey with
    | none =>
      dsimp only [OptProtoChainKeyOwn]; sym_open_inv as ⟨tail, _, htail⟩
      simp only [show (rb.sp - 240#64 + 80#64) + 8#64 = rb.sp - 240#64 + 88#64 by bv_omega]
      sym_steps to 0x30c; sym_bind_regs r3
      have hc32 : (ptsToU64 (rb.sp - 240#64 + 80#64) .full vecNoneNicheWord ∗ ptsTo (rb.sp - 240#64 + 88#64) .full tail) =
          ptsTo (rb.sp - 240#64 + 80#64) .full (leBytes64 vecNoneNicheWord ++ tail) := by
        have h := (ptsTo_append (addr := rb.sp - 240#64 + 80#64) (dq := .full)
          (bs1 := leBytes64 vecNoneNicheWord) (bs2 := tail) (by simp [leBytes64, htail])).symm
        rwa [show (leBytes64 vecNoneNicheWord).length = 8 by simp,
             show (rb.sp - 240#64 + 80#64) + 8#64 = rb.sp - 240#64 + 88#64 by bv_omega] at h
      sep_rw [Entails.of_eq hc32]
      refine reaches_forget_any (rb.sp - 240#64 + 80#64) (leBytes64 vecNoneNicheWord ++ tail) 32
        (by simp [leBytes64, htail]) (by sep_frame; exact Entails.rfl) ?_
      sym_pack_post [r3]; exact ssSavedRegs_upd r3 hs2
    | some ck =>
      dsimp only [OptProtoChainKeyOwn]; sym_open_inv as ⟨pad, _, hpad⟩
      sym_open_inv [RustVecU8Own] as ⟨cap, bufPtr, _, hle, hc63, hp_ne, _⟩
      have h64 : cap < 2 ^ 64 := Nat.lt_trans hc63 (by decide)
      simp only [show (rb.sp - 240#64 + 80#64) + 8#64 = rb.sp - 240#64 + 88#64 by bv_omega,
                 show (rb.sp - 240#64 + 80#64) + 16#64 = rb.sp - 240#64 + 96#64 by bv_omega,
                 show (rb.sp - 240#64 + 80#64) + 24#64 = rb.sp - 240#64 + 104#64 by bv_omega,
                 show (rb.sp - 240#64 + 80#64) + 28#64 = rb.sp - 240#64 + 108#64 by bv_omega]
      have hc8 : (ptsToU32 (rb.sp - 240#64 + 104#64) .full ck.index ∗ ptsTo (rb.sp - 240#64 + 108#64) .full pad) =
          ptsTo (rb.sp - 240#64 + 104#64) .full (leBytes32 ck.index ++ pad) := by
        have h := (ptsTo_append (addr := rb.sp - 240#64 + 104#64) (dq := .full) (bs1 := leBytes32 ck.index) (bs2 := pad) (by simp [hpad])).symm
        rwa [show (leBytes32 ck.index).length = 4 by simp, show (rb.sp - 240#64 + 104#64) + 4#64 = rb.sp - 240#64 + 108#64 by bv_omega] at h
      sep_rw [Entails.of_eq hc8]
      refine reaches_forget_any (rb.sp - 240#64 + 104#64) (leBytes32 ck.index ++ pad) 8 (by simp [hpad]) (by sep_frame; exact Entails.rfl) ?_
      have hm32 : (ptsToUninit (rb.sp - 240#64 + 80#64) 24 ∗ ptsToUninit (rb.sp - 240#64 + 104#64) 8) = ptsToUninit (rb.sp - 240#64 + 80#64) 32 := by
        have h := (ptsToUninit_add (addr := rb.sp - 240#64 + 80#64) (m := 24) (n := 8) (by decide)).symm
        rwa [show (rb.sp - 240#64 + 80#64) + 24#64 = rb.sp - 240#64 + 104#64 by bv_omega] at h
      sym_steps; sym_branch hlt
      · have hc0 : cap = 0 := (slt_one_eq_true_iff hc63).mp (by simpa using hlt); subst hc0; simp only [↓reduceIte]
        refine reaches_forget_vecHdr24 (rb.sp - 240#64 + 80#64) _ _ _
          (by simp only [show (rb.sp - 240#64 + 80#64) + 8#64 = rb.sp - 240#64 + 88#64 by bv_omega,
                         show (rb.sp - 240#64 + 80#64) + 16#64 = rb.sp - 240#64 + 96#64 by bv_omega]; sep_frame; exact Entails.rfl) ?_
        sep_rw [Entails.of_eq hm32]; sym_bind_regs r3; sym_pack_post [r3]; exact ssSavedRegs_upd r3 hs2
      · have hc_ne : cap ≠ 0 := fun h0 => by subst h0; simp [BitVec.slt] at hlt
        simp only [hc_ne, ↓reduceIte]
        refine reaches_forget_vec_data bufPtr cap _ hle (Nat.le_of_lt h64) (by sep_frame; exact Entails.rfl) ?_
        sym_steps; sym_call (dealloc_no_refund_ok m bufPtr cap paCur saCur hpl hrt hm)
        have hcs : CalleeSavedPreserved _ _ := ‹_›
        refine reaches_forget_vecHdr24 (rb.sp - 240#64 + 80#64) _ _ _
          (by simp only [show (rb.sp - 240#64 + 80#64) + 8#64 = rb.sp - 240#64 + 88#64 by bv_omega,
                         show (rb.sp - 240#64 + 80#64) + 16#64 = rb.sp - 240#64 + 96#64 by bv_omega]; sep_frame; exact Entails.rfl) ?_
        sep_rw [Entails.of_eq hm32]; sym_bind_regs r3; sym_pack_post [r3]; exact ssSavedRegs_post_call r3 hs2 hcs
  refine reaches_bind_framed (by sep_frame; exact Entails.rfl) hd3_ck ?_
  sym_open_inv as ⟨r3, hs3, hx19_3, hx20_3⟩
  -- 4. Drop messageKeys (+0x30c..+0x318 -> +0x414)
  have hsp3 := hs3.1; have hx29_3 := hs3.2.1
  have hr3_eq : r3 = { r3 with
      x19 := rb.sp - 240#64 + 8#64, x20 := errPtr, x29 := (rb.sp - 240#64) + 176#64, sp := rb.sp - 240#64 } := by
    cases r3; dsimp at hsp3 hx29_3 hx19_3 hx20_3; subst hsp3 hx29_3 hx19_3 hx20_3; rfl
  rw [hr3_eq]; sym_steps
  sym_call (drop_glue_vec_message_key_atom_ok m (rb.sp - 240#64 + 56#64) chErr.messageKeys paCur saCur hpl halloc hrt hm)
  have hcs_mk : CalleeSavedPreserved _ _ := ‹_›; sym_steps to 0x414; sym_bind_regs r4
  have hm160 : ptsToUninit (rb.sp - 240#64) 160 =
      (ptsToUninit (rb.sp - 240#64) 8 ∗ ptsToUninit (rb.sp - 240#64 + 8#64) 24 ∗
       ptsToUninit (rb.sp - 240#64 + 32#64) 24 ∗ ptsToUninit (rb.sp - 240#64 + 56#64) 24 ∗
       ptsToUninit (rb.sp - 240#64 + 80#64) 32 ∗ ptsToUninit (rb.sp - 240#64 + 112#64) 48) := by
    have h0 : ptsToUninit (rb.sp - 240#64) 160 = ptsToUninit ((rb.sp - 240#64) + 0#64) (160 - 0) := by rw [BitVec.add_zero]
    rw [h0, uninit_split _ 0 8 160 (by omega) (by omega), uninit_split _ 8 24 160 (by omega) (by omega),
        uninit_split _ 32 24 160 (by omega) (by omega), uninit_split _ 56 24 160 (by omega) (by omega),
        uninit_split _ 80 32 160 (by omega) (by omega), BitVec.add_zero]
  exact Reaches.mono_pre (by dsimp only [SsSavedArea]; rw [hm160]; sep_frame)
    (recv_err_push_at_414 (r := r4) m depth selfPtr bufPtrPtr slicePtr dataPtr errPtr dq sdCur bs res
      paCur saCur physOut slotsOut rb hsp hsp512 hd2 hres hpa128 hsa128 hpa hsa hpl hcode hext
      (ssSavedRegs_post_call r4 hs3 hcs_mk) rfl)

end LibsignalBinary.Proofs.Protocol.SessionMerge4k
