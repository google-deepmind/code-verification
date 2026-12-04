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
public import LibsignalBinary.Proofs.Runtime.Spec
public import LibsignalBinary.Proofs.Protocol.Placement -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Protocol.DefsLayout -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Protocol.TripleRatchet1 -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Protocol.TripleRatchet10a -- proof-setup: allow-public-import
public import GeneratedLean.ProtocolAtoms -- proof-setup: allow-public-import
import LibsignalBinary.Proofs.Protocol.DropGlue
import LibsignalBinary.Proofs.Protocol.SessionClone0
import LibsignalBinary.Proofs.Protocol.SessionBuild1
import LibsignalBinary.Proofs.Protocol.SessionMutators1
import LibsignalBinary.Proofs.Protocol.TripleRatchet4

/-!
# `TripleRatchet::from_session_state` Error & Cleanup Exit Tails (`Protocol.TripleRatchet10`, `P117`)

Proves the shared epilogue and error/cleanup exit tails (`+0x0e4`, `+0x0cc`, `+0x5bc`, `+0x5a8`,
`+0x5fc`, `+0x578`) for `P117` (`TripleRatchet::from_session_state`, `0x268954`, `hpl.sym_38`),
and re-exports the pure models and canonical `AbiSpec` from `TripleRatchet10a` for
[LibsignalBinary](../../../README.md).
-/

set_option autoImplicit false

public section

namespace LibsignalBinary.Proofs.Protocol.TripleRatchet10

open Arm64
open Arm64.Process (ProcessOutcome)
open Carbon (Dfrac MachineRegs CalleeSavedPreserved StackBelow SepProp
  SepPersistent Entails Reaches regsOwn emp ptsTo ptsToU64 ptsToUninit
  ptsToUninit_add ptsTo_append sepConj_assoc)
open Carbon.ObjLink (LinkPlacement CodeAtomLoaded)
open CryptoGames.LibsignalSession (TripleRatchet InvalidSessionReason SignalProtocolError)
open VerifiedLibraries.Mallocng (MallocngIface)
open LibsignalBinary.Proofs.Runtime.Spec (RuntimeLoadedCtx)
open LibsignalBinary.Proofs.Protocol.Placement (ProtocolPlacementCore ProtocolAllocDropCtx)
open LibsignalBinary.Proofs.Protocol.DefsLayout (speTagBaseWord isSpeCopyTag
  ProtoChainData VecProtoChainOwn ProtoSessionData SessionStructureOwn TripleRatchetResultOwn)
open LibsignalBinary.Proofs.Protocol.DropGlue (freeBlockNoRefundSpec_frameX16
  freeBlockNoRefundSpec_frameX30 dropGlueVecChainSpec_frameX16 dropGlueVecChainSpec_frameX30
  drop_glue_vec_chain_atom_ok)
open LibsignalBinary.Proofs.Protocol.SessionClone0 (reaches_mat_uninit
  reaches_forget_ptsTo reaches_merge_uninit ptsToU64_pair_eq ofNat64_eq_zero_iff
  SimdCsEq simdCsEq_v8_15 simdCsEq_step)
open LibsignalBinary.Proofs.Protocol.SessionBuild1 (dropGlueSpeCopySpec_frameX16
  dropGlueSpeCopySpec_frameX30 drop_glue_spe_copy_le27_atom_ok)
open LibsignalBinary.Proofs.Protocol.SessionMutators1 (reaches_forget_vec_data
  dealloc_no_refund_in_runtime_ctx)
open LibsignalBinary.Proofs.Protocol.TripleRatchet1 (trFromSessionStateAtom)
open LibsignalBinary.Proofs.Protocol.TripleRatchet4 (cst16_off120_le128 reaches_forget_ptsTo_merge)
open LibsignalBinary.Proofs.Protocol.TripleRatchet10a (pack_tr_err20 TrFromSavedStack)
open LibsignalBinary.Generated.Protocol (cst16_off120Atom cst16_off3a0AtomId)

export LibsignalBinary.Proofs.Protocol.TripleRatchet10a
  (protoMessageKeyDecode? protoMessageKeyDecode_ofGenerator protoReceiverChainDecode?
   protoReceiverChainDecode_ofReceiverChain filterMap_protoReceiverChainDecode_ofReceiverChain)
export LibsignalBinary.Proofs.Protocol.TripleRatchet10a
  (ProtoReceiverChainsWf map_ofReceiverChain_filterMap protoReceiverChainsWf_ofSession
   protoOptSenderChainDecode protoOptSenderChainDecode_ofSenderChain)
export LibsignalBinary.Proofs.Protocol.TripleRatchet10a
  (trMaxForwardJumps trExtract trSessionAfter tr_session_after_eq trExtract_ofSession)
export LibsignalBinary.Proofs.Protocol.TripleRatchet10a
  (trSessionAfter_ofSession trFromPhysNeed trFromSlotsNeed trFromStackNeed trFromSessionStateSpec)
export LibsignalBinary.Proofs.Protocol.TripleRatchet10a
  (trFromSessionStateSpec_frameX16 trFromSessionStateSpec_frameX30
   cst16_off3a0_ptsTo pack_tr_err20 TrFromSavedStack)

attribute [local simp]
  freeBlockNoRefundSpec_frameX16 freeBlockNoRefundSpec_frameX30
  dropGlueVecChainSpec_frameX16 dropGlueVecChainSpec_frameX30
  dropGlueSpeCopySpec_frameX16 dropGlueSpeCopySpec_frameX30

local macro "forget_ptsTo_merge" p:term:max p2:term:max m:term:max n:term:max : tactic =>
  `(tactic|
    refine reaches_forget_ptsTo_merge $p $p2 $m $n (by bv_omega) (by decide) ?_
      (by sep_frame; exact Entails.rfl) ?_ <;> [simp; skip])

local macro "merge_uninit_at" p:term:max p2:term:max m:term:max n:term:max : tactic =>
  `(tactic|
    refine reaches_merge_uninit $p $m $n (by decide)
      (by rw [show $p + BitVec.ofNat 64 $m = $p2 by bv_omega]; sep_frame; exact Entails.rfl) ?_)

set_option maxHeartbeats 240000 in
/-- Shared epilogue `+0x0e4 .. +0x100` (`ldp` x20..x30, `add sp, sp, #0x1f0`, `ret`). -/
theorem tr_epilogue_0e4 {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx]
    (m : MallocngIface onExit pl) (sdAfter : ProtoSessionData)
    (res : Except SignalProtocolError (TripleRatchet (List (BitVec 8))))
    (reqStack physAvail slotsAvail physNeed slotsNeed : Nat)
    (rb0 rb : MachineRegs)
    (hcode : ctx ⊢ CodeAtomLoaded trFromSessionStateAtom pl)
    (hsp_al : rb0.sp.toNat % 16 = 0) (hsp_bound : 496 ≤ rb0.sp.toNat) (hstack_req : 496 ≤ reqStack)
    (e_sp : rb.sp = rb0.sp - 496#64) (hsimd : SimdCsEq rb0 rb) :
    Reaches onExit (pl.atomAddr trFromSessionStateAtom.id + 0xe4#64)
      (ctx ∗ regsOwn rb ∗ StackBelow (rb0.sp - 496#64) (reqStack - 496) ∗
        ptsToUninit (rb0.sp - 496#64) 400 ∗
        TrFromSavedStack (rb0.sp - 496#64) rb0 ∗
        TripleRatchetResultOwn m.Block rb0.x8 .full res ∗
        SessionStructureOwn m.Block rb0.x0 .full sdAfter ∗
        m.Heap physAvail slotsAvail)
      (fun pc' => ⌜pc' = rb0.x30⌝ ∗ ∃ₛ rb', ⌜CalleeSavedPreserved rb0 rb'⌝ ∗
        regsOwn rb' ∗ StackBelow rb0.sp reqStack ∗
        (∃ₛ pa sa : Nat,
          ⌜physAvail - physNeed ≤ pa ∧ slotsAvail - slotsNeed ≤ sa⌝ ∗
          TripleRatchetResultOwn m.Block rb0.x8 .full res ∗
          SessionStructureOwn m.Block rb0.x0 .full sdAfter ∗
          m.Heap pa sa)) := by
  have hr : rb = { rb with sp := rb0.sp - 496#64 } := by
    cases rb; dsimp only at e_sp ⊢; rw [e_sp]
  rw [hr]
  dsimp only [TrFromSavedStack]
  sym_steps
  sym_stack_free
  obtain ⟨hd8, hd9, hd10, hd11, hd12, hd13, hd14, hd15⟩ := simdCsEq_v8_15 hsimd
  sym_ret
  sym_pack_post [physAvail, slotsAvail]

set_option maxHeartbeats 240000 in
/-- Pre-`pq_ratchet_state` error exit `+0x0cc .. +0x100` (`drop_glue<Vec<Chain>>` at `sp + 0x150`). -/
theorem tr_err_pre_pq_0cc {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx]
    (m : MallocngIface onExit pl) (sdAfter : ProtoSessionData) (chs : List ProtoChainData)
    (r : InvalidSessionReason)
    (reqStack physAvail slotsAvail physNeed slotsNeed : Nat)
    (rb0 rb : MachineRegs)
    (hpl : ProtocolPlacementCore pl)
    (hcode : ctx ⊢ CodeAtomLoaded trFromSessionStateAtom pl)
    (hdrop : ctx ⊢ ProtocolAllocDropCtx pl)
    (hcst3a0 : ctx ⊢ ptsTo (pl.atomAddr cst16_off3a0AtomId) .discarded cst16_off120Atom.bytes)
    (hrt : ctx ⊢ RuntimeLoadedCtx pl) (hm : ctx ⊢ m.Ctx)
    (hsret_al : rb0.x8.toNat % 8 = 0) (hsret264 : rb0.x8.toNat + 264 ≤ 2 ^ 64)
    (hsp_al : rb0.sp.toNat % 16 = 0) (hsp_bound : 496 ≤ rb0.sp.toNat)
    (hstack_req : 496 + (96 + m.freeStackNeed) ≤ reqStack)
    (e_sp : rb.sp = rb0.sp - 496#64) (e_29 : rb.x29 = rb0.sp - 496#64 + 0x190#64)
    (e_19 : rb.x19 = rb0.x8) (hsimd : SimdCsEq rb0 rb) :
    Reaches onExit (pl.atomAddr trFromSessionStateAtom.id + 0xcc#64)
      (ctx ∗ regsOwn rb ∗ StackBelow (rb0.sp - 496#64) (reqStack - 496) ∗
        ptsToUninit (rb0.sp - 496#64) 336 ∗
        VecProtoChainOwn m.Block (rb0.sp - 496#64 + 0x150#64) .full chs ∗
        ptsToUninit (rb0.sp - 496#64 + 0x168#64) 40 ∗
        TrFromSavedStack (rb0.sp - 496#64) rb0 ∗
        ptsToUninit rb0.x8 264 ∗
        SessionStructureOwn m.Block rb0.x0 .full sdAfter ∗
        m.Heap physAvail slotsAvail)
      (fun pc' => ⌜pc' = rb0.x30⌝ ∗ ∃ₛ rb', ⌜CalleeSavedPreserved rb0 rb'⌝ ∗
        regsOwn rb' ∗ StackBelow rb0.sp reqStack ∗
        (∃ₛ pa sa : Nat,
          ⌜physAvail - physNeed ≤ pa ∧ slotsAvail - slotsNeed ≤ sa⌝ ∗
          TripleRatchetResultOwn m.Block rb0.x8 .full (.error (.invalidSessionStructure r)) ∗
          SessionStructureOwn m.Block rb0.x0 .full sdAfter ∗
          m.Heap pa sa)) := by
  have _ := hsret_al
  have hv0d0 := hpl.no_veneers trFromSessionStateAtom.id 0xd0
  have hr : rb =
      { rb with sp := rb0.sp - 496#64, x29 := rb0.sp - 496#64 + 0x190#64, x19 := rb0.x8 } := by
    cases rb; dsimp only at e_sp e_29 e_19 ⊢; rw [e_sp, e_29, e_19]
  rw [hr]
  sym_step
  rw [show rb0.sp - 496#64 + 0x190#64 - 0x40#64 = rb0.sp - 496#64 + 0x150#64 by bv_omega]
  sym_bind_regs rPreDr
  have hsPreDr : SimdCsEq rb0 rPreDr := simdCsEq_v8_15 hsimd
  sym_call (drop_glue_vec_chain_atom_ok m (rb0.sp - 496#64 + 0x150#64) chs
    physAvail slotsAvail hpl hdrop hrt hm)
  have hsimd_dr := simdCsEq_step hsPreDr ‹CalleeSavedPreserved _ _›
  merge_uninit_at (rb0.sp - 496#64 + 0x150#64) (rb0.sp - 496#64 + 0x168#64) 24 40
  refine reaches_merge_uninit (rb0.sp - 496#64) 336 64 (by decide)
    (by sep_frame; exact Entails.rfl) ?_
  have hsplit264 : ptsToUninit rb0.x8 264 =
      (ptsToUninit rb0.x8 16 ∗ ptsToUninit (rb0.x8 + 0x10#64) 40 ∗
        ptsToUninit (rb0.x8 + 0x38#64) 208) := by
    rw [ptsToUninit_add (addr := rb0.x8) (m := 16) (n := 248) (by decide),
        ptsToUninit_add (addr := rb0.x8 + 16#64) (m := 40) (n := 208) (by decide)]
    simp only [BitVec.add_assoc, BitVec.reduceAdd]
  rw [hsplit264]
  sym_steps to 0xdc
  apply Carbon.Reaches.with_ctx_ptsTo_discarded hcst3a0
  sym_step
  apply Carbon.Reaches.drop_discarded_after_regs
  sym_steps to 0xe4
  forget_ptsTo_merge (rb0.x8 + 0x10#64) (rb0.x8 + 0x20#64) 16 24
  refine reaches_mat_uninit (rb0.x8 + 0x10#64) 40 (by sep_frame; exact Entails.rfl) fun payload40 hpl40 => ?_
  refine reaches_mat_uninit (rb0.x8 + 0x38#64) 208 (by sep_frame; exact Entails.rfl) fun tail208 htail208 => ?_
  rw [cst16_off120_le128]
  sep_rw [pack_tr_err20 (block := m.Block) r hsret264 hpl40 htail208]
  sym_bind_regs r0e4
  exact Reaches.mono_pre (by sep_frame)
    (tr_epilogue_0e4 m sdAfter (.error (.invalidSessionStructure r))
      reqStack physAvail slotsAvail physNeed slotsNeed rb0 r0e4
      hcode hsp_al hsp_bound (by omega) rfl (simdCsEq_v8_15 hsimd_dr))

set_option maxHeartbeats 240000 in
/-- Shared post-`pq` cleanup `+0x5bc .. +0x5c4 -> +0x0e4` (`drop_glue<Vec<Chain>>` at `sp + 0x28`). -/
theorem tr_drop_chains_5bc {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx]
    (m : MallocngIface onExit pl) (sdAfter : ProtoSessionData) (chs : List ProtoChainData)
    (r : InvalidSessionReason)
    (reqStack physAvail slotsAvail physNeed slotsNeed : Nat)
    (rb0 rb : MachineRegs)
    (hpl : ProtocolPlacementCore pl)
    (hcode : ctx ⊢ CodeAtomLoaded trFromSessionStateAtom pl)
    (hdrop : ctx ⊢ ProtocolAllocDropCtx pl)
    (hrt : ctx ⊢ RuntimeLoadedCtx pl) (hm : ctx ⊢ m.Ctx)
    (hsp_al : rb0.sp.toNat % 16 = 0) (hsp_bound : 496 ≤ rb0.sp.toNat)
    (hstack_req : 496 + (96 + m.freeStackNeed) ≤ reqStack)
    (e_sp : rb.sp = rb0.sp - 496#64) (hsimd : SimdCsEq rb0 rb) :
    Reaches onExit (pl.atomAddr trFromSessionStateAtom.id + 0x5bc#64)
      (ctx ∗ regsOwn rb ∗ StackBelow (rb0.sp - 496#64) (reqStack - 496) ∗
        ptsToUninit (rb0.sp - 496#64) 40 ∗
        VecProtoChainOwn m.Block (rb0.sp - 496#64 + 0x28#64) .full chs ∗
        ptsToUninit (rb0.sp - 496#64 + 0x40#64) 336 ∗
        TrFromSavedStack (rb0.sp - 496#64) rb0 ∗
        TripleRatchetResultOwn m.Block rb0.x8 .full (.error (.invalidSessionStructure r)) ∗
        SessionStructureOwn m.Block rb0.x0 .full sdAfter ∗
        m.Heap physAvail slotsAvail)
      (fun pc' => ⌜pc' = rb0.x30⌝ ∗ ∃ₛ rb', ⌜CalleeSavedPreserved rb0 rb'⌝ ∗
        regsOwn rb' ∗ StackBelow rb0.sp reqStack ∗
        (∃ₛ pa sa : Nat,
          ⌜physAvail - physNeed ≤ pa ∧ slotsAvail - slotsNeed ≤ sa⌝ ∗
          TripleRatchetResultOwn m.Block rb0.x8 .full (.error (.invalidSessionStructure r)) ∗
          SessionStructureOwn m.Block rb0.x0 .full sdAfter ∗
          m.Heap pa sa)) := by
  have hv5c0 := hpl.no_veneers trFromSessionStateAtom.id 0x5c0
  have hr : rb = { rb with sp := rb0.sp - 496#64 } := by
    cases rb; dsimp only at e_sp ⊢; rw [e_sp]
  rw [hr]
  sym_step
  sym_bind_regs rPreDr
  have hsPreDr : SimdCsEq rb0 rPreDr := simdCsEq_v8_15 hsimd
  sym_call (drop_glue_vec_chain_atom_ok m (rb0.sp - 496#64 + 0x28#64) chs
    physAvail slotsAvail hpl hdrop hrt hm)
  have hsimd_dr := simdCsEq_step hsPreDr ‹CalleeSavedPreserved _ _›
  merge_uninit_at (rb0.sp - 496#64 + 0x28#64) (rb0.sp - 496#64 + 0x40#64) 24 336
  refine reaches_merge_uninit (rb0.sp - 496#64) 40 360 (by decide)
    (by sep_frame; exact Entails.rfl) ?_
  sym_step
  sym_bind_regs r0e4
  exact Reaches.mono_pre (by sep_frame)
    (tr_epilogue_0e4 m sdAfter (.error (.invalidSessionStructure r))
      reqStack physAvail slotsAvail physNeed slotsNeed rb0 r0e4
      hcode hsp_al hsp_bound (by omega) rfl (simdCsEq_v8_15 hsimd_dr))

set_option maxHeartbeats 240000 in
/-- Optional `pqBuf` dealloc + `drop_glue<Vec<Chain>>` (`+0x5a8 .. +0x5c4 -> +0x0e4`). -/
theorem tr_err_dealloc_5a8 {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx]
    (m : MallocngIface onExit pl) (sdAfter : ProtoSessionData) (chs : List ProtoChainData)
    (r : InvalidSessionReason)
    (pqCap : Nat) (pqBuf : BitVec 64) (pqBs : List (BitVec 8))
    (reqStack physAvail slotsAvail physNeed slotsNeed : Nat)
    (rb0 rb : MachineRegs)
    (hpl : ProtocolPlacementCore pl)
    (hcode : ctx ⊢ CodeAtomLoaded trFromSessionStateAtom pl)
    (hdrop : ctx ⊢ ProtocolAllocDropCtx pl)
    (hrt : ctx ⊢ RuntimeLoadedCtx pl) (hm : ctx ⊢ m.Ctx)
    (hpqLe : pqBs.length ≤ pqCap) (hpq63 : pqCap < 2 ^ 63) (hpqNe : pqBuf ≠ 0#64)
    (hsp_al : rb0.sp.toNat % 16 = 0) (hsp_bound : 496 ≤ rb0.sp.toNat)
    (hstack_req : 496 + (96 + m.freeStackNeed) ≤ reqStack)
    (e_sp : rb.sp = rb0.sp - 496#64)
    (e_20 : rb.x20 = BitVec.ofNat 64 pqCap) (e_21 : rb.x21 = pqBuf)
    (hsimd : SimdCsEq rb0 rb) :
    Reaches onExit (pl.atomAddr trFromSessionStateAtom.id + 0x5a8#64)
      (ctx ∗ regsOwn rb ∗ StackBelow (rb0.sp - 496#64) (reqStack - 496) ∗
        ptsToUninit (rb0.sp - 496#64) 40 ∗
        VecProtoChainOwn m.Block (rb0.sp - 496#64 + 0x28#64) .full chs ∗
        ptsToUninit (rb0.sp - 496#64 + 0x40#64) 336 ∗
        TrFromSavedStack (rb0.sp - 496#64) rb0 ∗
        TripleRatchetResultOwn m.Block rb0.x8 .full (.error (.invalidSessionStructure r)) ∗
        (if pqCap = 0 then emp
         else ptsTo pqBuf .full pqBs ∗
           ptsToUninit (pqBuf + BitVec.ofNat 64 pqBs.length) (pqCap - pqBs.length) ∗
           m.Block pqBuf pqCap) ∗
        SessionStructureOwn m.Block rb0.x0 .full sdAfter ∗
        m.Heap physAvail slotsAvail)
      (fun pc' => ⌜pc' = rb0.x30⌝ ∗ ∃ₛ rb', ⌜CalleeSavedPreserved rb0 rb'⌝ ∗
        regsOwn rb' ∗ StackBelow rb0.sp reqStack ∗
        (∃ₛ pa sa : Nat,
          ⌜physAvail - physNeed ≤ pa ∧ slotsAvail - slotsNeed ≤ sa⌝ ∗
          TripleRatchetResultOwn m.Block rb0.x8 .full (.error (.invalidSessionStructure r)) ∗
          SessionStructureOwn m.Block rb0.x0 .full sdAfter ∗
          m.Heap pa sa)) := by
  have _ := hpqNe
  have hv5b8 := hpl.no_veneers trFromSessionStateAtom.id 0x5b8
  have hr : rb = { rb with sp := rb0.sp - 496#64, x20 := BitVec.ofNat 64 pqCap, x21 := pqBuf } := by
    cases rb; dsimp only at e_sp e_20 e_21 ⊢; rw [e_sp, e_20, e_21]
  rw [hr]
  by_cases hpq0 : pqCap = 0
  · subst hpq0; simp only [↓reduceIte]
    sym_branch hcbz
    sym_bind_regs r5bc
    exact Reaches.mono_pre (by sep_frame)
      (tr_drop_chains_5bc m sdAfter chs r reqStack physAvail slotsAvail physNeed slotsNeed
        rb0 r5bc hpl hcode hdrop hrt hm hsp_al hsp_bound hstack_req rfl (simdCsEq_v8_15 hsimd))
  · simp only [hpq0, ↓reduceIte]
    sym_branch hcbz
    · exfalso; exact hpq0 ((ofNat64_eq_zero_iff (by omega)).mp hcbz)
    · refine reaches_forget_vec_data pqBuf pqCap pqBs hpqLe (by omega)
        (by sep_frame; exact Entails.rfl) ?_
      sym_steps to 0x5b8
      sym_bind_regs rPre
      have hsPre : SimdCsEq rb0 rPre := simdCsEq_v8_15 hsimd
      sym_call (dealloc_no_refund_in_runtime_ctx m pqBuf pqCap physAvail slotsAvail hpl hrt hm)
      sym_bind_regs r5bc
      exact Reaches.mono_pre (by sep_frame)
        (tr_drop_chains_5bc m sdAfter chs r reqStack physAvail slotsAvail physNeed slotsNeed
          rb0 r5bc hpl hcode hdrop hrt hm hsp_al hsp_bound hstack_req rfl (simdCsEq_v8_15 (simdCsEq_step hsPre ‹CalleeSavedPreserved _ _›)))

set_option maxHeartbeats 240000 in
/-- Post-`remote_identity_key` error/none exit `+0x5fc .. +0x608 -> +0x5ac / +0x5bc`. -/
theorem tr_cleanup_5fc {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx]
    (m : MallocngIface onExit pl) (sdAfter : ProtoSessionData) (chs : List ProtoChainData)
    (r : InvalidSessionReason)
    (pqCap : Nat) (pqBuf : BitVec 64) (pqBs : List (BitVec 8))
    (reqStack physAvail slotsAvail physNeed slotsNeed : Nat)
    (rb0 rb : MachineRegs)
    (hpl : ProtocolPlacementCore pl)
    (hcode : ctx ⊢ CodeAtomLoaded trFromSessionStateAtom pl)
    (hdrop : ctx ⊢ ProtocolAllocDropCtx pl)
    (hrt : ctx ⊢ RuntimeLoadedCtx pl) (hm : ctx ⊢ m.Ctx)
    (hsret264 : rb0.x8.toNat + 264 ≤ 2 ^ 64)
    (hpqLe : pqBs.length ≤ pqCap) (hpq63 : pqCap < 2 ^ 63) (hpqNe : pqBuf ≠ 0#64)
    (hsp_al : rb0.sp.toNat % 16 = 0) (hsp_bound : 496 ≤ rb0.sp.toNat)
    (hstack_req : 496 + (96 + m.freeStackNeed) ≤ reqStack)
    (e_sp : rb.sp = rb0.sp - 496#64) (e_19 : rb.x19 = rb0.x8)
    (e_20 : rb.x20 = BitVec.ofNat 64 pqCap)
    (e_v0 : rb.simd.v0 = word128OfBytesLE cst16_off120Atom.bytes 0)
    (hsimd : SimdCsEq rb0 rb) :
    Reaches onExit (pl.atomAddr trFromSessionStateAtom.id + 0x5fc#64)
      (ctx ∗ regsOwn rb ∗ StackBelow (rb0.sp - 496#64) (reqStack - 496) ∗
        ptsToUninit (rb0.sp - 496#64) 32 ∗
        ptsToU64 (rb0.sp - 496#64 + 0x20#64) .full pqBuf ∗
        VecProtoChainOwn m.Block (rb0.sp - 496#64 + 0x28#64) .full chs ∗
        ptsToUninit (rb0.sp - 496#64 + 0x40#64) 336 ∗
        TrFromSavedStack (rb0.sp - 496#64) rb0 ∗
        ptsToUninit rb0.x8 16 ∗
        ptsToUninit (rb0.x8 + 0x10#64) 40 ∗
        ptsToUninit (rb0.x8 + 0x38#64) 208 ∗
        (if pqCap = 0 then emp
         else ptsTo pqBuf .full pqBs ∗
           ptsToUninit (pqBuf + BitVec.ofNat 64 pqBs.length) (pqCap - pqBs.length) ∗
           m.Block pqBuf pqCap) ∗
        SessionStructureOwn m.Block rb0.x0 .full sdAfter ∗
        m.Heap physAvail slotsAvail)
      (fun pc' => ⌜pc' = rb0.x30⌝ ∗ ∃ₛ rb', ⌜CalleeSavedPreserved rb0 rb'⌝ ∗
        regsOwn rb' ∗ StackBelow rb0.sp reqStack ∗
        (∃ₛ pa sa : Nat,
          ⌜physAvail - physNeed ≤ pa ∧ slotsAvail - slotsNeed ≤ sa⌝ ∗
          TripleRatchetResultOwn m.Block rb0.x8 .full (.error (.invalidSessionStructure r)) ∗
          SessionStructureOwn m.Block rb0.x0 .full sdAfter ∗
          m.Heap pa sa)) := by
  have _ := hpqNe
  have hv5b8 := hpl.no_veneers trFromSessionStateAtom.id 0x5b8
  let simd' := { rb.simd with v0 := word128OfBytesLE cst16_off120Atom.bytes 0 }
  have hr : rb =
      { rb with sp := rb0.sp - 496#64, x19 := rb0.x8, x20 := BitVec.ofNat 64 pqCap, simd := simd' } := by
    dsimp only [simd']
    cases rb; rename_i simd; cases simd
    dsimp only at e_sp e_19 e_20 e_v0 ⊢
    rw [e_sp, e_19, e_20, e_v0]
  rw [hr]
  dsimp only [ptsToU64]
  refine reaches_mat_uninit (rb0.x8 + 0x10#64) 40 (by sep_frame; exact Entails.rfl) fun payload40 hpl40 => ?_
  refine reaches_mat_uninit (rb0.x8 + 0x38#64) 208 (by sep_frame; exact Entails.rfl) fun tail208 htail208 => ?_
  sym_steps to 0x604
  rw [cst16_off120_le128]
  sep_rw [pack_tr_err20 (block := m.Block) r hsret264 hpl40 htail208]
  refine reaches_forget_ptsTo (rb0.sp - 496#64 + 0x20#64) 8
    (by sep_frame; exact Entails.rfl) rfl ?_
  refine reaches_merge_uninit (rb0.sp - 496#64) 32 8 (by decide)
    (by sep_frame; exact Entails.rfl) ?_
  by_cases hpq0 : pqCap = 0
  · subst hpq0; simp only [↓reduceIte]
    sym_branch _hcbnz
    sym_step
    sym_bind_regs r5bc
    exact Reaches.mono_pre (by sep_frame)
      (tr_drop_chains_5bc m sdAfter chs r reqStack physAvail slotsAvail physNeed slotsNeed
        rb0 r5bc hpl hcode hdrop hrt hm hsp_al hsp_bound hstack_req rfl (simdCsEq_v8_15 hsimd))
  · simp only [hpq0, ↓reduceIte]
    sym_branch hcbnz
    · refine reaches_forget_vec_data pqBuf pqCap pqBs hpqLe (by omega)
        (by sep_frame; exact Entails.rfl) ?_
      sym_steps to 0x5b8
      sym_bind_regs rPre
      have hsPre : SimdCsEq rb0 rPre := simdCsEq_v8_15 hsimd
      sym_call (dealloc_no_refund_in_runtime_ctx m pqBuf pqCap physAvail slotsAvail hpl hrt hm)
      sym_bind_regs r5bc
      exact Reaches.mono_pre (by sep_frame)
        (tr_drop_chains_5bc m sdAfter chs r reqStack physAvail slotsAvail physNeed slotsNeed
          rb0 r5bc hpl hcode hdrop hrt hm hsp_al hsp_bound hstack_req rfl (simdCsEq_v8_15 (simdCsEq_step hsPre ‹CalleeSavedPreserved _ _›)))
    · exfalso
      have hz : BitVec.ofNat 64 pqCap = 0#64 := by
        simpa [beq_iff_eq] using hcbnz
      bv_omega

set_option maxHeartbeats 240000 in
/-- Post-take `PublicKey::try_from` error exit `+0x578 .. +0x5a8 -> tr_err_dealloc_5a8`. -/
theorem tr_try_local_err_578 {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx]
    (m : MallocngIface onExit pl) (sdAfter : ProtoSessionData) (chs : List ProtoChainData)
    (tag pqCap : Nat) (pqBuf : BitVec 64) (pqBs mid24 : List (BitVec 8))
    (reqStack physAvail slotsAvail physNeed slotsNeed : Nat)
    (rb0 rb : MachineRegs)
    (hpl : ProtocolPlacementCore pl)
    (hcode : ctx ⊢ CodeAtomLoaded trFromSessionStateAtom pl)
    (hdrop : ctx ⊢ ProtocolAllocDropCtx pl)
    (hcst3a0 : ctx ⊢ ptsTo (pl.atomAddr cst16_off3a0AtomId) .discarded cst16_off120Atom.bytes)
    (hrt : ctx ⊢ RuntimeLoadedCtx pl) (hm : ctx ⊢ m.Ctx)
    (hsret_al : rb0.x8.toNat % 8 = 0) (hsret264 : rb0.x8.toNat + 264 ≤ 2 ^ 64)
    (hpqLe : pqBs.length ≤ pqCap) (hpq63 : pqCap < 2 ^ 63) (hpqNe : pqBuf ≠ 0#64)
    (htag : tag ≤ 27 ∧ isSpeCopyTag tag = true) (hmid24 : mid24.length = 24)
    (hsp_al : rb0.sp.toNat % 16 = 0) (hsp_bound : 496 ≤ rb0.sp.toNat)
    (hstack_req : 496 + (96 + m.freeStackNeed) ≤ reqStack)
    (e_sp : rb.sp = rb0.sp - 496#64) (e_29 : rb.x29 = rb0.sp - 496#64 + 0x190#64)
    (e_19 : rb.x19 = rb0.x8) (e_20 : rb.x20 = BitVec.ofNat 64 pqCap) (e_21 : rb.x21 = pqBuf)
    (e_9 : rb.x9 = speTagBaseWord + BitVec.ofNat 64 tag)
    (hsimd : SimdCsEq rb0 rb) :
    Reaches onExit (pl.atomAddr trFromSessionStateAtom.id + 0x578#64)
      (ctx ∗ regsOwn rb ∗ StackBelow (rb0.sp - 496#64) (reqStack - 496) ∗
        ptsToUninit (rb0.sp - 496#64) 40 ∗
        VecProtoChainOwn m.Block (rb0.sp - 496#64 + 0x28#64) .full chs ∗
        ptsToUninit (rb0.sp - 496#64 + 0x40#64) 272 ∗
        ptsToUninit (rb0.sp - 496#64 + 0x150#64) 16 ∗
        ptsTo (rb0.sp - 496#64 + 0x160#64) .full mid24 ∗
        ptsToUninit (rb0.sp - 496#64 + 0x178#64) 24 ∗
        TrFromSavedStack (rb0.sp - 496#64) rb0 ∗
        ptsToUninit rb0.x8 264 ∗
        (if pqCap = 0 then emp
         else ptsTo pqBuf .full pqBs ∗
           ptsToUninit (pqBuf + BitVec.ofNat 64 pqBs.length) (pqCap - pqBs.length) ∗
           m.Block pqBuf pqCap) ∗
        SessionStructureOwn m.Block rb0.x0 .full sdAfter ∗
        m.Heap physAvail slotsAvail)
      (fun pc' => ⌜pc' = rb0.x30⌝ ∗ ∃ₛ rb', ⌜CalleeSavedPreserved rb0 rb'⌝ ∗
        regsOwn rb' ∗ StackBelow rb0.sp reqStack ∗
        (∃ₛ pa sa : Nat,
          ⌜physAvail - physNeed ≤ pa ∧ slotsAvail - slotsNeed ≤ sa⌝ ∗
          TripleRatchetResultOwn m.Block rb0.x8 .full
            (.error (.invalidSessionStructure .missingSenderChain)) ∗
          SessionStructureOwn m.Block rb0.x0 .full sdAfter ∗
          m.Heap pa sa)) := by
  have _ := hsret_al
  obtain ⟨htag_le, htag_copy⟩ := htag
  have hv588 := hpl.no_veneers trFromSessionStateAtom.id 0x588
  have hr : rb =
      { rb with
        sp := rb0.sp - 496#64, x29 := rb0.sp - 496#64 + 0x190#64, x19 := rb0.x8
        x20 := BitVec.ofNat 64 pqCap, x21 := pqBuf
        x9 := speTagBaseWord + BitVec.ofNat 64 tag } := by
    cases rb; dsimp only at e_sp e_29 e_19 e_20 e_21 e_9 ⊢
    rw [e_sp, e_29, e_19, e_20, e_21, e_9]
  rw [hr]
  rw [ptsToUninit_add (addr := rb0.sp - 496#64 + 0x178#64) (m := 8) (n := 16) (by decide),
      ptsToUninit_add (addr := rb0.x8) (m := 16) (n := 248) (by decide),
      ptsToUninit_add (addr := rb0.x8 + 16#64) (m := 40) (n := 208) (by decide)]
  simp only [BitVec.add_assoc, BitVec.reduceAdd]
  refine reaches_mat_uninit (rb0.sp - 496#64 + 0x178#64) 8 (by sep_frame; exact Entails.rfl)
    fun tail8 htail8 => ?_
  sym_steps to 0x588
  rw [show rb0.sp - 496#64 + 0x190#64 - 0x40#64 = rb0.sp - 496#64 + 0x150#64 by bv_omega]
  let w8 := rb.x8 ||| (rb.x26 &&& 255#64)
  have hjoin40 :
      (ptsTo (rb0.sp - 496#64 + 0x150#64) .full
          (leBytes64 (speTagBaseWord + BitVec.ofNat 64 tag) ++ leBytes64 w8) ∗
        ptsTo (rb0.sp - 496#64 + 0x160#64) .full mid24 ∗
        ptsTo (rb0.sp - 496#64 + 0x178#64) .full tail8) =
      (ptsToU64 (rb0.sp - 496#64 + 0x150#64) .full (speTagBaseWord + BitVec.ofNat 64 tag) ∗
        ptsTo (rb0.sp - 496#64 + 0x158#64) .full (leBytes64 w8 ++ (mid24 ++ tail8))) := by
    have hpair := (ptsToU64_pair_eq (rb0.sp - 496#64 + 0x150#64)
      (speTagBaseWord + BitVec.ofNat 64 tag) w8).symm
    rw [show (rb0.sp - 496#64 + 0x150#64) + 8#64 = rb0.sp - 496#64 + 0x158#64 by bv_omega] at hpair
    have h2 := (ptsTo_append (addr := rb0.sp - 496#64 + 0x160#64) (dq := .full)
      (bs1 := mid24) (bs2 := tail8) (by simp [hmid24, htail8])).symm
    rw [show mid24.length = 24 from hmid24,
      show (rb0.sp - 496#64 + 0x160#64) + 24#64 = rb0.sp - 496#64 + 0x178#64 by bv_omega] at h2
    have h1 := (ptsTo_append (addr := rb0.sp - 496#64 + 0x158#64) (dq := .full)
      (bs1 := leBytes64 w8) (bs2 := mid24 ++ tail8) (by simp [hmid24, htail8])).symm
    rw [show (leBytes64 w8).length = 8 from rfl,
      show (rb0.sp - 496#64 + 0x158#64) + 8#64 = rb0.sp - 496#64 + 0x160#64 by bv_omega] at h1
    dsimp only [ptsToU64] at hpair ⊢
    rw [hpair, sepConj_assoc, h2, h1]
  sep_rw [Entails.of_eq hjoin40]
  have hbnd48 : (rb0.sp - 496#64 + 0x150#64).toNat + 48 ≤ 2 ^ 64 := by bv_omega
  have hpl40 : (leBytes64 w8 ++ (mid24 ++ tail8)).length = 40 := by simp [hmid24, htail8]
  sym_bind_regs rPre
  have hsPre : SimdCsEq rb0 rPre := simdCsEq_v8_15 hsimd
  sym_call (drop_glue_spe_copy_le27_atom_ok (rb0.sp - 496#64 + 0x150#64) tag
    (leBytes64 w8 ++ (mid24 ++ tail8)) hdrop)
  sym_steps to 0x598
  apply Carbon.Reaches.with_ctx_ptsTo_discarded hcst3a0
  sym_step
  apply Carbon.Reaches.drop_discarded_after_regs
  sym_steps to 0x5a8
  forget_ptsTo_merge (rb0.x8 + 0x10#64) (rb0.x8 + 0x20#64) 16 24
  refine reaches_mat_uninit (rb0.x8 + 0x10#64) 40 (by sep_frame; exact Entails.rfl) fun pl40_out hpl40_out => ?_
  refine reaches_mat_uninit (rb0.x8 + 0x38#64) 208 (by sep_frame; exact Entails.rfl) fun tail208 htail208 => ?_
  rw [cst16_off120_le128]
  sep_rw [pack_tr_err20 (block := m.Block) .missingSenderChain hsret264 hpl40_out htail208]
  merge_uninit_at (rb0.sp - 496#64 + 0x150#64) (rb0.sp - 496#64 + 0x180#64) 48 16
  merge_uninit_at (rb0.sp - 496#64 + 0x40#64) (rb0.sp - 496#64 + 0x150#64) 272 64
  sym_bind_regs r5a8
  exact Reaches.mono_pre (by sep_frame)
    (tr_err_dealloc_5a8 m sdAfter chs .missingSenderChain pqCap pqBuf pqBs
      reqStack physAvail slotsAvail physNeed slotsNeed rb0 r5a8
      hpl hcode hdrop hrt hm hpqLe hpq63 hpqNe hsp_al hsp_bound hstack_req
      rfl rfl rfl (simdCsEq_v8_15 (simdCsEq_step hsPre ‹CalleeSavedPreserved _ _›)))

end LibsignalBinary.Proofs.Protocol.TripleRatchet10
