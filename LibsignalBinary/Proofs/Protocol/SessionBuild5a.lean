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
public import GeneratedLean.ProtocolAtoms -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Runtime.Spec
public import LibsignalBinary.Proofs.Protocol.Placement -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Protocol.DefsLayout -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Protocol.DefsSpecsHkdf -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Protocol.DropGlue -- proof-setup: allow-public-import
import VerifiedLibraries.MuslRust
import LibsignalBinary.Proofs.Runtime.AllocShims
import LibsignalBinary.Proofs.Protocol.SessionClone0

/-!
# `SessionState::with_sender_chain` Helpers (`Protocol.SessionBuild5a`, `P064`)

Shared reclamation helpers, in-place `senderChain` drop (`+0x148 .. +0x198`), and tail-`memcpy`
relocation lemma (`+0x1f0`) for `P064` `SessionState::with_sender_chain` in
[LibsignalBinary](../../../README.md).
-/

set_option autoImplicit false

public section

namespace LibsignalBinary.Proofs.Protocol.SessionBuild5a

open Arm64
open Arm64.Process (ProcessOutcome)
open AtomSep (
  SepProp SepPersistent Dfrac Entails MachineRegs AbiSpec AbiCallOk Reaches ReachesAt
  CalleeSavedPreserved StackBelow CodeAtomLoaded
  regsOwn emp ptsTo ptsToU32 ptsToU64 ptsToUninit
  ptsTo_append ptsTo_uninit_of_full ptsToUninit_zero
  sepExists sepExists_intro sepExists_elim sepExists_mono sepExists_sepConj_left
  emp_sepConj
  sepConj_mono_left sepConj_mono_right
  sepImp_mp_symm
  pure_sepConj_elim_left
  bupd_mono bupd_frame_l bupd_frame_r
)
open AtomSep.ObjLink (LinkPlacement)
open VerifiedLibraries.MuslRust (memcpyUninitSpec)
open VerifiedLibraries.RustStd (rustDeallocSym)
open VerifiedLibraries.Mallocng (MallocngIface freeBlockBudgetSpec)
open VerifiedLibraries.Mallocng.Pure (mallocPhysCost mallocSlotsCost)
open LibsignalBinary.Proofs.Runtime.Spec (RuntimeLoadedCtx)
open LibsignalBinary.Proofs.Runtime.AllocShims (rust_dealloc_block_in_runtime_ctx)
open LibsignalBinary.Proofs.Protocol.Placement (
  ProtocolPlacementCore ProtocolAllocDropCtx
)
open LibsignalBinary.Proofs.Protocol.DefsLayout (
  vecNoneNicheWord
  RustVecU8Own ProtoChainData ProtoSessionData
  OptProtoChainKeyOwn ProtoChainOwn OptProtoChainOwn
  VecProtoChainOwn OptPendingPreKeyOwn OptPendingKyberOwn SessionStructureOwn
)
open LibsignalBinary.Proofs.Protocol.DefsSpecsHkdf (sessionWithSenderChainAtom)
open LibsignalBinary.Proofs.Protocol.DropGlue (
  freeBlockNoRefundSpec drop_glue_vec_message_key_atom_ok
)
open LibsignalBinary.Proofs.Protocol.SessionClone0 (
  pure_eq_emp reaches_forget_ptsTo reaches_merge_uninit
  ofNat64_eq_zero_iff ofNat64_add_one_ne_zero
  reloc_sessionStructure memcpy_in_rt
)

/-! ## 1. Mangled Symbol & Exact Resource Constants -/

@[expose] def sessionStateWithSenderChainSym : String :=
  "_RNvMs1_NtNtCsaH01afIOROt_18libsignal_protocol5state7sessionNtB5_12SessionState17with_sender_chain"

@[expose] def sessionStateWithSenderChainPhysNeed : Nat :=
  3 * mallocPhysCost 32 + 2 * mallocPhysCost 33

@[expose] def sessionStateWithSenderChainSlotsNeed : Nat :=
  3 * mallocSlotsCost 32 + 2 * mallocSlotsCost 33

@[expose] def sessionStateWithSenderChainStackNeed {onExit : ProcessOutcome → Prop}
    {pl : LinkPlacement} (m : MallocngIface onExit pl) : Nat :=
  176 + Nat.max m.mallocStackNeed m.freeStackNeed

/-! ## 2. Frame & Reclamation Helpers -/

@[expose] def SessionSenderFrame (block : BitVec 64 → Nat → SepProp)
    (ptr : BitVec 64) (sd : ProtoSessionData) : SepProp :=
  RustVecU8Own block ptr .full sd.localIdentityPublic ∗
  RustVecU8Own block (ptr + 0x18#64) .full sd.remoteIdentityPublic ∗
  RustVecU8Own block (ptr + 0x30#64) .full sd.rootKey ∗
  VecProtoChainOwn block (ptr + 0x48#64) .full sd.receiverChains ∗
  RustVecU8Own block (ptr + 0x60#64) .full sd.aliceBaseKey ∗
  RustVecU8Own block (ptr + 0x78#64) .full sd.pqRatchetState ∗
  OptPendingPreKeyOwn block (ptr + 0xf8#64) .full sd.pendingPreKey ∗
  OptPendingKyberOwn block (ptr + 0x128#64) .full sd.pendingKyberPreKey ∗
  ptsToU32 (ptr + 0x148#64) .full sd.sessionVersion ∗
  ptsToU32 (ptr + 0x14c#64) .full sd.previousCounter ∗
  ptsToU32 (ptr + 0x150#64) .full sd.remoteRegistrationId ∗
  ptsToU32 (ptr + 0x154#64) .full sd.localRegistrationId

theorem dealloc_no_refund_in_rt {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx] (m : MallocngIface onExit pl)
    (ptr : BitVec 64) (req pa sa : Nat)
    (hpl : ProtocolPlacementCore pl) (hrt : ctx ⊢ RuntimeLoadedCtx pl) (hm : ctx ⊢ m.Ctx) :
    AbiCallOk onExit (pl.symAddr rustDeallocSym) ctx
      (freeBlockNoRefundSpec m.Heap m.Block ptr req pa sa m.freeStackNeed) := by
  refine AbiCallOk.conseq
    (spec := freeBlockBudgetSpec m.Heap m.Block ptr req pa sa m.freeStackNeed)
    (Nat.le_refl _) (fun _ => Entails.rfl) (fun _ _ => ?_)
    (rust_dealloc_block_in_runtime_ctx m ptr req pa sa hpl.runtime hrt hm)
  dsimp only [freeBlockBudgetSpec, freeBlockNoRefundSpec]
  exact m.Heap_mono (Nat.le_add_right _ _) (Nat.le_refl _)

theorem reaches_bind_framed {onExit : ProcessOutcome → Prop} {pc nextPc : BitVec 64}
    {P A Q Frame : SepProp} {post : BitVec 64 → SepProp}
    (hperm : P ⊢ A ∗ Frame) (hstep : ReachesAt onExit pc nextPc A Q)
    (hcont : Reaches onExit nextPc (Q ∗ Frame) post) :
    Reaches onExit pc P post :=
  Reaches.mono_pre hperm (ReachesAt.to_reaches (ReachesAt.frame Frame hstep) hcont)

theorem reaches_push_past_ctx_regs {onExit : ProcessOutcome → Prop} {pc : BitVec 64}
    {A ctx R rest : SepProp} {post : BitVec 64 → SepProp}
    (hk : Reaches onExit pc (ctx ∗ R ∗ A ∗ rest) post) :
    Reaches onExit pc (A ∗ ctx ∗ R ∗ rest) post :=
  Reaches.mono_pre (by sep_perm) hk

private theorem uninit_of_vecHdr24 (p w0 w1 w2 : BitVec 64) :
    (ptsToU64 p .full w0 ∗ ptsToU64 (p + 8#64) .full w1 ∗ ptsToU64 (p + 16#64) .full w2) ⊢
    |==> ptsToUninit p 24 := by
  have h16 : (ptsToU64 (p + 8#64) .full w1 ∗ ptsToU64 (p + 16#64) .full w2) =
      ptsTo (p + 8#64) .full (leBytes64 w1 ++ leBytes64 w2) := by
    have h := ptsTo_append (addr := p + 8#64) (dq := .full)
      (bs1 := leBytes64 w1) (bs2 := leBytes64 w2) (by simp)
    rw [show (leBytes64 w1).length = 8 by simp, show (p + 8#64) + 8#64 = p + 16#64 by bv_omega] at h
    exact h.symm
  have h24 : (ptsToU64 p .full w0 ∗ ptsTo (p + 8#64) .full (leBytes64 w1 ++ leBytes64 w2)) =
      ptsTo p .full (leBytes64 w0 ++ (leBytes64 w1 ++ leBytes64 w2)) := by
    have h := ptsTo_append (addr := p) (dq := .full)
      (bs1 := leBytes64 w0) (bs2 := leBytes64 w1 ++ leBytes64 w2) (by simp)
    rw [show (leBytes64 w0).length = 8 by simp] at h
    exact h.symm
  rw [h16, h24]
  exact (show (leBytes64 w0 ++ (leBytes64 w1 ++ leBytes64 w2)).length = 24 by simp) ▸
    ptsTo_uninit_of_full p _

theorem reaches_forget_vecHdr24 {onExit : ProcessOutcome → Prop} {pc : BitVec 64}
    {P R : SepProp} (p w0 w1 w2 : BitVec 64) {post : BitVec 64 → SepProp}
    (hperm : P ⊢ (ptsToU64 p .full w0 ∗ ptsToU64 (p + 8#64) .full w1 ∗
      ptsToU64 (p + 16#64) .full w2) ∗ R)
    (hk : Reaches onExit pc (ptsToUninit p 24 ∗ R) post) :
    Reaches onExit pc P post :=
  Reaches.bupd_left
    (Entails.trans hperm (Entails.trans (sepConj_mono_left R (uninit_of_vecHdr24 p w0 w1 w2))
      (bupd_frame_r _ R))) hk

theorem reaches_forget_vec_data {onExit : ProcessOutcome → Prop} {pc : BitVec 64}
    {P R : SepProp} (bufPtr : BitVec 64) (cap : Nat) (bs : List (BitVec 8))
    (hle : bs.length ≤ cap) (hbnd : cap ≤ 2 ^ 64) {post : BitVec 64 → SepProp}
    (hperm : P ⊢ (ptsTo bufPtr .full bs ∗
      ptsToUninit (bufPtr + BitVec.ofNat 64 bs.length) (cap - bs.length)) ∗ R)
    (hk : Reaches onExit pc (ptsToUninit bufPtr cap ∗ R) post) :
    Reaches onExit pc P post := by
  refine Reaches.mono_pre hperm
    (reaches_forget_ptsTo bufPtr bs.length (by sep_frame; exact Entails.rfl) rfl ?_)
  refine reaches_merge_uninit bufPtr bs.length (cap - bs.length) (by omega)
    (by sep_frame; exact Entails.rfl) ?_
  rwa [show bs.length + (cap - bs.length) = cap by omega]

theorem reaches_forget_niche_tail {onExit : ProcessOutcome → Prop} {pc : BitVec 64}
    {P R : SepProp} {tail : List (BitVec 8)} (p w0 : BitVec 64) (n : Nat)
    (hperm : P ⊢ (ptsToU64 p .full w0 ∗ ptsTo (p + 8#64) .full tail) ∗ R)
    (htail : tail.length + 8 = n) {post : BitVec 64 → SepProp}
    (hk : Reaches onExit pc (ptsToUninit p n ∗ R) post) (hn : n ≤ 2 ^ 64 := by decide) :
    Reaches onExit pc P post := by
  have heq : (ptsToU64 p .full w0 ∗ ptsTo (p + 8#64) .full tail) =
      ptsTo p .full (leBytes64 w0 ++ tail) := by
    have h := ptsTo_append (addr := p) (dq := .full)
      (bs1 := leBytes64 w0) (bs2 := tail) (by simp; omega)
    rw [show (leBytes64 w0).length = 8 by simp] at h
    exact h.symm
  exact Reaches.mono_pre (Entails.trans hperm (by rw [heq]; exact Entails.rfl))
    (reaches_forget_ptsTo p n Entails.rfl (by simp; omega) hk)

theorem reaches_forget_u32_pad4 {onExit : ProcessOutcome → Prop} {pc : BitVec 64}
    {P R : SepProp} (p : BitVec 64) (idx : BitVec 32) {pad : List (BitVec 8)}
    (hpad : pad.length = 4) {post : BitVec 64 → SepProp}
    (hperm : P ⊢ (ptsToU32 p .full idx ∗ ptsTo (p + 4#64) .full pad) ∗ R)
    (hk : Reaches onExit pc (ptsToUninit p 8 ∗ R) post) :
    Reaches onExit pc P post := by
  have heq : (ptsToU32 p .full idx ∗ ptsTo (p + 4#64) .full pad) =
      ptsTo p .full (leBytes32 idx ++ pad) := by
    have h := ptsTo_append (addr := p) (dq := .full)
      (bs1 := leBytes32 idx) (bs2 := pad) (by simp [hpad])
    rw [show (leBytes32 idx).length = 4 by simp] at h
    exact h.symm
  exact Reaches.mono_pre (Entails.trans hperm (by rw [heq]; exact Entails.rfl))
    (reaches_forget_ptsTo p 8 Entails.rfl (by simp [hpad]) hk)

theorem slt_one_eq_true_iff {cap : Nat} (h63 : cap < 2 ^ 63) :
    BitVec.slt (BitVec.ofNat 64 cap) 1#64 = true ↔ cap = 0 := by
  have htn : (BitVec.ofNat 64 cap).toNat = cap := by
    rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
  simp only [BitVec.slt, BitVec.toInt, htn, show (1#64 : BitVec 64).toNat = 1 from rfl,
    decide_eq_true_eq]
  omega

theorem exact_vecU8_own {block : BitVec 64 → Nat → SepProp}
    {hdrPtr bufPtr : BitVec 64} {bs : List (BitVec 8)} {n : Nat}
    (hhdr : hdrPtr.toNat + 24 ≤ 2 ^ 64) (hlen : bs.length = n)
    (hpos : 0 < n) (h63 : n < 2 ^ 63) (hne : bufPtr ≠ 0#64) (hbnd : bufPtr.toNat + n ≤ 2 ^ 64) :
    (ptsToU64 hdrPtr .full (BitVec.ofNat 64 n) ∗
     ptsToU64 (hdrPtr + 8#64) .full bufPtr ∗
     ptsToU64 (hdrPtr + 16#64) .full (BitVec.ofNat 64 n) ∗
     ptsTo bufPtr .full bs ∗
     block bufPtr n) ⊢
    RustVecU8Own block hdrPtr .full bs := by
  dsimp only [RustVecU8Own]
  refine Entails.trans ?_ (sepExists_intro _ n)
  refine Entails.trans ?_ (sepExists_intro _ bufPtr)
  have hnz : ¬(n = 0) := by omega
  simp only [hlen, hnz, ↓reduceIte, Nat.sub_self, ptsToUninit_zero]
  rw [pure_eq_emp ⟨hhdr, Nat.le_refl n, h63, hne, hbnd⟩, emp_sepConj]
  sep_perm

/-! ## 3. In-Place Drop of Old `sd.senderChain` (`+0x148 .. +0x198`) & Tail `memcpy` (`+0x1f0`) -/

theorem with_sender_drop_old_sc {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx] (m : MallocngIface onExit pl) (pa sa : Nat)
    (hpl : ProtocolPlacementCore pl)
    (hcode : ctx ⊢ CodeAtomLoaded sessionWithSenderChainAtom pl)
    (hdrop : ctx ⊢ ProtocolAllocDropCtx pl)
    (hrt : ctx ⊢ RuntimeLoadedCtx pl) (hm : ctx ⊢ m.Ctx)
    (spFrame selfPtr : BitVec 64) (rb0 : MachineRegs) (_hsp_al : spFrame.toNat % 16 = 0)
    (opt : Option ProtoChainData) (hsp0 : rb0.sp = spFrame) (hx19_0 : rb0.x19 = selfPtr) :
    ReachesAt onExit (pl.atomAddr sessionWithSenderChainAtom.id + 0x148#64)
      (pl.atomAddr sessionWithSenderChainAtom.id + 0x198#64)
      (ctx ∗ regsOwn rb0 ∗ StackBelow spFrame (48 + m.freeStackNeed) ∗
        OptProtoChainOwn m.Block (selfPtr + 0x90#64) .full opt ∗ m.Heap pa sa)
      (∃ₛ rb' : MachineRegs, ⌜CalleeSavedPreserved rb0 rb'⌝ ∗
        regsOwn rb' ∗ StackBelow spFrame (48 + m.freeStackNeed) ∗
        ptsToUninit (selfPtr + 0x90#64) 104 ∗ m.Heap pa sa) := by
  have hv160 := hpl.no_veneers sessionWithSenderChainAtom.id 0x160
  have hv174 := hpl.no_veneers sessionWithSenderChainAtom.id 0x174
  have hv18c := hpl.no_veneers sessionWithSenderChainAtom.id 0x18c
  have hv194 := hpl.no_veneers sessionWithSenderChainAtom.id 0x194
  unfold ReachesAt
  have hr0 : rb0 = { rb0 with sp := spFrame, x19 := selfPtr } := by
    cases rb0; subst hsp0 hx19_0; rfl
  cases opt with
  | none =>
    rw [hr0]
    dsimp only [OptProtoChainOwn]
    sym_open_inv as ⟨tail, _, htail⟩
    sym_steps to 0x198
    refine reaches_forget_niche_tail (selfPtr + 0x90#64) vecNoneNicheWord 104
      (by sep_frame; exact Entails.rfl) (by omega) ?_
    sym_pack_post
  | some ch =>
    dsimp only [OptProtoChainOwn]
    sym_open_inv [ProtoChainOwn]
    -- 1. Drop `ch.senderRatchetKey` at `+0x90` (`+0x148 .. +0x164`)
    have hs1 : ReachesAt onExit (pl.atomAddr sessionWithSenderChainAtom.id + 0x148#64)
        (pl.atomAddr sessionWithSenderChainAtom.id + 0x164#64)
        (ctx ∗ regsOwn rb0 ∗ StackBelow spFrame (48 + m.freeStackNeed) ∗
          RustVecU8Own m.Block (selfPtr + 0x90#64) .full ch.senderRatchetKey ∗ m.Heap pa sa)
        (∃ₛ rb1, ⌜CalleeSavedPreserved rb0 rb1⌝ ∗ regsOwn rb1 ∗
          StackBelow spFrame (48 + m.freeStackNeed) ∗
          ptsToUninit (selfPtr + 0x90#64) 24 ∗ m.Heap pa sa) := by
      unfold ReachesAt
      rw [hr0]
      dsimp only [RustVecU8Own]
      sym_open_inv as ⟨cap, bufPtr, _, hle, hc63, _hne, _⟩
      simp only [↓reduceIte]
      sym_steps to 0x150
      sym_branch hcmn
      · exfalso; rw [ofNat64_add_one_ne_zero hc63] at hcmn; cases hcmn
      · sym_branch hcbz
        · have hc0 : cap = 0 := (ofNat64_eq_zero_iff (by omega)).mp hcbz
          subst hc0; simp only [↓reduceIte]
          refine reaches_forget_vecHdr24 (selfPtr + 0x90#64) _ _ _ (by sep_frame; exact Entails.rfl) ?_
          sym_pack_post
        · have hc_ne : cap ≠ 0 := fun h0 => by subst h0; simp at hcbz
          simp only [hc_ne, ↓reduceIte]
          refine reaches_forget_vec_data bufPtr cap _ hle (by omega) (by sep_frame; exact Entails.rfl) ?_
          refine reaches_push_past_ctx_regs ?_
          sym_steps to 0x160
          sym_call (dealloc_no_refund_in_rt m bufPtr cap pa sa hpl hrt hm)
          refine reaches_forget_vecHdr24 (selfPtr + 0x90#64) _ _ _ (by sep_frame; exact Entails.rfl) ?_
          sym_pack_post
    refine reaches_bind_framed (by sep_frame; exact Entails.rfl) hs1 ?_
    sym_open_inv as ⟨rb1, hcs1⟩
    -- 2. Drop `ch.senderRatchetKeyPrivate` at `+0xa8` (`+0x164 .. +0x178`)
    have hs2 : ReachesAt onExit (pl.atomAddr sessionWithSenderChainAtom.id + 0x164#64)
        (pl.atomAddr sessionWithSenderChainAtom.id + 0x178#64)
        (ctx ∗ regsOwn rb1 ∗ StackBelow spFrame (48 + m.freeStackNeed) ∗
          RustVecU8Own m.Block ((selfPtr + 0x90#64) + 24#64) .full ch.senderRatchetKeyPrivate ∗
          m.Heap pa sa)
        (∃ₛ rb2, ⌜CalleeSavedPreserved rb0 rb2⌝ ∗ regsOwn rb2 ∗
          StackBelow spFrame (48 + m.freeStackNeed) ∗
          ptsToUninit ((selfPtr + 0x90#64) + 24#64) 24 ∗ m.Heap pa sa) := by
      unfold ReachesAt
      have hsp1 : rb1.sp = spFrame := hcs1.sp_eq.trans hsp0
      have hx19_1 : rb1.x19 = selfPtr := hcs1.x19_eq.trans hx19_0
      have hr1 : rb1 = { rb1 with sp := spFrame, x19 := selfPtr } := by
        cases rb1; subst hsp1 hx19_1; rfl
      rw [hr1]
      dsimp only [RustVecU8Own]
      sym_open_inv as ⟨cap, bufPtr, _, hle, _hc63, _hne, _⟩
      simp only [↓reduceIte, BitVec.add_assoc, BitVec.reduceAdd]
      sym_steps to 0x168
      sym_branch hcbz
      · have hc0 : cap = 0 := (ofNat64_eq_zero_iff (by omega)).mp hcbz
        subst hc0; simp only [↓reduceIte]
        rw [show selfPtr + 0xa8#64 = (selfPtr + 0x90#64) + 24#64 by bv_omega]
        refine reaches_forget_vecHdr24 ((selfPtr + 0x90#64) + 24#64) _ _ _
          (by simp only [BitVec.add_assoc, BitVec.reduceAdd]; sep_frame; exact Entails.rfl) ?_
        sym_pack_post
      · have hc_ne : cap ≠ 0 := fun h0 => by subst h0; simp at hcbz
        simp only [hc_ne, ↓reduceIte]
        refine reaches_forget_vec_data bufPtr cap _ hle (by omega) (by sep_frame; exact Entails.rfl) ?_
        refine reaches_push_past_ctx_regs ?_
        sym_steps to 0x174
        sym_call (dealloc_no_refund_in_rt m bufPtr cap pa sa hpl hrt hm)
        rw [show selfPtr + 0xa8#64 = (selfPtr + 0x90#64) + 24#64 by bv_omega]
        refine reaches_forget_vecHdr24 ((selfPtr + 0x90#64) + 24#64) _ _ _
          (by simp only [BitVec.add_assoc, BitVec.reduceAdd]; sep_frame; exact Entails.rfl) ?_
        sym_pack_post
    refine reaches_bind_framed (by sep_frame; exact Entails.rfl) hs2 ?_
    sym_open_inv as ⟨rb2, hcs2⟩
    -- 3. Drop `ch.chainKey` at `+0xd8` (`+0x178 .. +0x190`)
    have hs3 : ReachesAt onExit (pl.atomAddr sessionWithSenderChainAtom.id + 0x178#64)
        (pl.atomAddr sessionWithSenderChainAtom.id + 0x190#64)
        (ctx ∗ regsOwn rb2 ∗ StackBelow spFrame (48 + m.freeStackNeed) ∗
          OptProtoChainKeyOwn m.Block ((selfPtr + 0x90#64) + 72#64) .full ch.chainKey ∗
          m.Heap pa sa)
        (∃ₛ rb3, ⌜CalleeSavedPreserved rb0 rb3⌝ ∗ regsOwn rb3 ∗
          StackBelow spFrame (48 + m.freeStackNeed) ∗
          ptsToUninit ((selfPtr + 0x90#64) + 72#64) 32 ∗ m.Heap pa sa) := by
      unfold ReachesAt
      have hsp2 : rb2.sp = spFrame := hcs2.sp_eq.trans hsp0
      have hx19_2 : rb2.x19 = selfPtr := hcs2.x19_eq.trans hx19_0
      have hr2 : rb2 = { rb2 with sp := spFrame, x19 := selfPtr } := by
        cases rb2; subst hsp2 hx19_2; rfl
      rw [hr2]
      cases ch.chainKey with
      | none =>
        dsimp only [OptProtoChainKeyOwn]
        sym_open_inv as ⟨tail, _, htail⟩
        simp only [BitVec.add_assoc, BitVec.reduceAdd]
        sym_steps to 0x190
        rw [show selfPtr + 0xd8#64 = (selfPtr + 0x90#64) + 72#64 by bv_omega]
        refine reaches_forget_niche_tail ((selfPtr + 0x90#64) + 72#64) vecNoneNicheWord 32
          (by simp only [BitVec.add_assoc, BitVec.reduceAdd]; sep_frame; exact Entails.rfl)
          (by omega) ?_
        sym_pack_post
      | some ck0 =>
        dsimp only [OptProtoChainKeyOwn, RustVecU8Own]
        sym_open_inv as ⟨pad, cap, bufPtr, _, hpad, _, hle, hc63, _hne, _⟩
        simp only [↓reduceIte, BitVec.add_assoc, BitVec.reduceAdd]
        sym_steps to 0x180
        sym_branch hlt
        · have hc0 : cap = 0 := (slt_one_eq_true_iff hc63).mp hlt
          subst hc0; simp only [↓reduceIte]
          rw [show selfPtr + 0xd8#64 = (selfPtr + 0x90#64) + 72#64 by bv_omega]
          refine reaches_forget_vecHdr24 ((selfPtr + 0x90#64) + 72#64) _ _ _
            (by simp only [BitVec.add_assoc, BitVec.reduceAdd]; sep_frame; exact Entails.rfl) ?_
          refine reaches_forget_u32_pad4 (selfPtr + 0xf0#64) ck0.index hpad
            (by simp only [BitVec.add_assoc, BitVec.reduceAdd]; sep_frame; exact Entails.rfl) ?_
          refine reaches_merge_uninit ((selfPtr + 0x90#64) + 72#64) 24 8 (by decide)
            (by simp only [BitVec.add_assoc, BitVec.reduceAdd]; sep_frame; exact Entails.rfl) ?_
          sym_pack_post
        · have hc_ne : cap ≠ 0 := fun h0 => by subst h0; simp [BitVec.slt] at hlt
          simp only [hc_ne, ↓reduceIte]
          refine reaches_forget_vec_data bufPtr cap _ hle (by omega)
            (by sep_frame; exact Entails.rfl) ?_
          refine reaches_push_past_ctx_regs ?_
          sym_steps to 0x18c
          sym_call (dealloc_no_refund_in_rt m bufPtr cap pa sa hpl hrt hm)
          rw [show selfPtr + 0xd8#64 = (selfPtr + 0x90#64) + 72#64 by bv_omega]
          refine reaches_forget_vecHdr24 ((selfPtr + 0x90#64) + 72#64) _ _ _
            (by simp only [BitVec.add_assoc, BitVec.reduceAdd]; sep_frame; exact Entails.rfl) ?_
          refine reaches_forget_u32_pad4 (selfPtr + 0xf0#64) ck0.index hpad
            (by simp only [BitVec.add_assoc, BitVec.reduceAdd]; sep_frame; exact Entails.rfl) ?_
          refine reaches_merge_uninit ((selfPtr + 0x90#64) + 72#64) 24 8 (by decide)
            (by simp only [BitVec.add_assoc, BitVec.reduceAdd]; sep_frame; exact Entails.rfl) ?_
          sym_pack_post
    refine reaches_bind_framed (by sep_frame; exact Entails.rfl) hs3 ?_
    sym_open_inv as ⟨rb3, hcs3⟩
    -- 4. Drop `ch.messageKeys` at `+0xc0` (`+0x190 .. +0x198`)
    have hsp3 : rb3.sp = spFrame := hcs3.sp_eq.trans hsp0
    have hx19_3 : rb3.x19 = selfPtr := hcs3.x19_eq.trans hx19_0
    have hr3 : rb3 = { rb3 with sp := spFrame, x19 := selfPtr } := by
      cases rb3; subst hsp3 hx19_3; rfl
    rw [hr3]
    sym_steps to 0x194
    rw [show (selfPtr + 0x90#64) + 48#64 = selfPtr + 0xc0#64 by bv_omega]
    sym_call (drop_glue_vec_message_key_atom_ok m (selfPtr + 0xc0#64) ch.messageKeys pa sa
      hpl hdrop hrt hm)
    rw [show selfPtr + 0xc0#64 = (selfPtr + 0x90#64) + 48#64 by bv_omega]
    refine reaches_merge_uninit (selfPtr + 0x90#64) 24 24 (by decide)
      (by sep_frame; exact Entails.rfl) ?_
    refine reaches_merge_uninit (selfPtr + 0x90#64) 48 24 (by decide)
      (by sep_frame; exact Entails.rfl) ?_
    refine reaches_merge_uninit (selfPtr + 0x90#64) 72 32 (by decide)
      (by sep_frame; exact Entails.rfl) ?_
    sym_pack_post

theorem reaches_tail_memcpy_sessionStructure {onExit : ProcessOutcome → Prop}
    {pl : LinkPlacement} {ctx Frame PostExtra : SepProp} [SepPersistent ctx]
    (block : BitVec 64 → Nat → SepProp) (rb0 rbTail : MachineRegs)
    (sretPtr selfPtr : BitVec 64) (newSd : ProtoSessionData) (reqStack : Nat)
    (hpl : ProtocolPlacementCore pl) (hrt : ctx ⊢ RuntimeLoadedCtx pl)
    (hsp0 : rb0.sp.toNat % 16 = 0)
    (hsret344 : sretPtr.toNat + 344 ≤ 2 ^ 64) (hself344 : selfPtr.toNat + 344 ≤ 2 ^ 64)
    (hx0 : rbTail.x0 = sretPtr) (hx1 : rbTail.x1 = selfPtr)
    (hx2 : rbTail.x2 = 344#64) (hx30 : rbTail.x30 = rb0.x30)
    (hcs : CalleeSavedPreserved rb0 rbTail)
    (hpost : (SessionStructureOwn block sretPtr .full newSd ∗
      ptsToUninit selfPtr 344 ∗ Frame) ⊢ PostExtra) :
    Reaches onExit (pl.symAddr "memcpy")
      (ctx ∗ regsOwn rbTail ∗ StackBelow rb0.sp reqStack ∗
        ptsToUninit sretPtr 344 ∗ SessionStructureOwn block selfPtr .full newSd ∗ Frame)
      (fun pc' => ⌜pc' = rb0.x30⌝ ∗ ∃ₛ rb',
        ⌜CalleeSavedPreserved rb0 rb'⌝ ∗ regsOwn rb' ∗
        StackBelow rb0.sp reqStack ∗ PostExtra) := by
  have hspT : rbTail.sp = rb0.sp := hcs.sp_eq
  have hreloc := reloc_sessionStructure block .full newSd selfPtr sretPtr hsret344
  dsimp only at hreloc
  sep_rw [hreloc]
  rw [sepExists_sepConj_left]
  refine Reaches.exists_left fun raw => ?_
  have hp_raw :
      ((⌜raw.length = 344⌝ ∗ ptsTo selfPtr .full raw ∗
         (ptsTo sretPtr .full raw -∗ SessionStructureOwn block sretPtr .full newSd)) ∗
       ctx ∗ regsOwn rbTail ∗ StackBelow rb0.sp reqStack ∗
       ptsToUninit sretPtr 344 ∗ Frame) =
      (⌜raw.length = 344⌝ ∗
       (ctx ∗ regsOwn rbTail ∗ StackBelow rb0.sp reqStack ∗
        ptsToUninit sretPtr 344 ∗ ptsTo selfPtr .full raw ∗
        ((ptsTo sretPtr .full raw -∗ SessionStructureOwn block sretPtr .full newSd) ∗ Frame))) := by
    sep_perm
  rw [hp_raw]
  refine Reaches.pure_left fun hraw344 => ?_
  have hmc := memcpy_in_rt (onExit := onExit) .full raw hpl hrt
  let WFrame := (ptsTo sretPtr .full raw -∗ SessionStructureOwn block sretPtr .full newSd) ∗ Frame
  have hcall := (hmc.frame WFrame) rbTail reqStack (hspT ▸ hsp0) (Nat.zero_le _)
  dsimp only [AbiSpec.frame, memcpyUninitSpec] at hcall
  have hpure_mc : raw.length = rbTail.x2.toNat ∧
      rbTail.x0.toNat + rbTail.x2.toNat ≤ 2 ^ 64 ∧
      rbTail.x1.toNat + rbTail.x2.toNat ≤ 2 ^ 64 := by
    rw [hx0, hx1, hx2, show (344#64 : BitVec 64).toNat = 344 from rfl]
    exact ⟨hraw344, hsret344, hself344⟩
  rw [hspT, hx30, pure_eq_emp hpure_mc, emp_sepConj] at hcall
  rw [hx0, hx1, hx2, show (344#64 : BitVec 64).toNat = 344 from rfl] at hcall
  refine Reaches.bupd_post
    (Reaches.mono_pre (by dsimp only [WFrame]; sep_frame) (Reaches.mono_post ?_ hcall))
  intro pc'
  have hbupd_ex : ∀ (Φ : MachineRegs → SepProp), (∃ₛ r, |==> Φ r) ⊢ |==> (∃ₛ r, Φ r) :=
    fun Φ => sepExists_elim fun r => bupd_mono (sepExists_intro Φ r)
  refine Entails.trans
    (sepConj_mono_right _ (Entails.trans (sepExists_mono fun rb2 => ?_) (hbupd_ex _)))
    (bupd_frame_l _ _)
  refine pure_sepConj_elim_left fun hcs2 => ?_
  have hcs02 : CalleeSavedPreserved rb0 rb2 := CalleeSavedPreserved.trans hcs hcs2
  rw [pure_eq_emp hcs02, emp_sepConj]
  dsimp only [WFrame]
  refine Entails.trans
    (by sep_frame : _ ⊢ ⌜rb2.x0 = sretPtr⌝ ∗
      (ptsTo selfPtr .full raw ∗
       (regsOwn rb2 ∗ StackBelow rb0.sp reqStack ∗
        (ptsTo sretPtr .full raw ∗
         (ptsTo sretPtr .full raw -∗ SessionStructureOwn block sretPtr .full newSd)) ∗ Frame)))
    (pure_sepConj_elim_left fun _ => ?_)
  have hwand : (ptsTo sretPtr .full raw ∗
      (ptsTo sretPtr .full raw -∗ SessionStructureOwn block sretPtr .full newSd)) ⊢
      SessionStructureOwn block sretPtr .full newSd := sepImp_mp_symm _ _
  have huninit : ptsTo selfPtr .full raw ⊢ |==> ptsToUninit selfPtr 344 :=
    hraw344 ▸ ptsTo_uninit_of_full selfPtr raw
  sep_rw [hwand]
  refine Entails.trans
    (by sep_perm : _ ⊢ ptsTo selfPtr .full raw ∗
      (regsOwn rb2 ∗ StackBelow rb0.sp reqStack ∗
       SessionStructureOwn block sretPtr .full newSd ∗ Frame)) ?_
  refine Entails.trans (Entails.trans (sepConj_mono_left _ huninit) (bupd_frame_r _ _))
    (bupd_mono ?_)
  refine Entails.trans (by sep_perm : _ ⊢ regsOwn rb2 ∗ StackBelow rb0.sp reqStack ∗
    (SessionStructureOwn block sretPtr .full newSd ∗ ptsToUninit selfPtr 344 ∗ Frame)) ?_
  exact sepConj_mono_right _ (sepConj_mono_right _ hpost)

end LibsignalBinary.Proofs.Protocol.SessionBuild5a
