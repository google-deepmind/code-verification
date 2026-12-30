/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import VerifiedLibraries.Mallocng.Proofs.Pure.RefundHeapBase
public import VerifiedLibraries.Mallocng.Proofs.Pure.RefundHeapHeadroom
public import VerifiedLibraries.Mallocng.Proofs.RefundHeapAlloc
public import VerifiedLibraries.Mallocng.Proofs.RefundHeapFree
public import VerifiedLibraries.Mallocng.Proofs.Iface
public import VerifiedLibraries.Mallocng.Proofs.Calloc
public import VerifiedLibraries.Mallocng.Proofs.CallocMmap

import VerifiedLibraries.Mallocng.Proofs.Malloc
import VerifiedLibraries.Mallocng.Proofs.Free
import VerifiedLibraries.Mallocng.Proofs.FreeBase
import VerifiedLibraries.Mallocng.Proofs.Realloc
import VerifiedLibraries.Mallocng.Proofs.ReallocBase
import VerifiedLibraries.Mallocng.Proofs.MallocImplSlotted
import VerifiedLibraries.Mallocng.Proofs.SlabPoolBase
import ProofLib.Arm64.ABI.FrameAuto

/-!
# Config-Parameterized `.gib2` Full-Refund `mallocng` Interface (`RefundHeap`)

Provides a reusable `.gib2`-granularity `RefundMallocngIface` over
`MallocngHeapPAt .gib2 (RefundPred cfg)` parameterized by `Pure.RefundHeapConfig`:
- Full `MallocngIface onExit pl` (`malloc`, `realloc`, `free`, `HasBlockVaLimit`,
  `refund_calloc_ok`, `refund_calloc_full_ok`, and `refund_heapCore_init`).
- Universal zero-drain `free` refund (`free_refund_ok` and `free_general_refund_ok`):
  for every block size — both slotted (`1 ≤ req < Pure.MMAP_THRESHOLD`) and `mmap63`
  (`Pure.MMAP_THRESHOLD ≤ req`) — `free(ptr)` refunds the full `(Pure.mallocPhysCost req,
  Pure.mallocSlotsCost req)` back to `(physAvail, slotsAvail)`.
- Universal zero-drain `realloc` grow refund (`realloc_grow_refund_ok`): refunds the full
  `(Pure.mallocPhysCost oldReq, Pure.mallocSlotsCost oldReq)` on `realloc(ptr, newReq)` for
  every `(oldReq, newReq)` pair.
- Tight root-group accounting (`Pure.slottedRootPhysUsed st ≤ 33_554_432 + Pure.slottedLivePhysCost st`),
  decoupling physical headroom from `slotsCap` so large `slotsCap` configs such as
  `Pure.largeBatchRefundConfig` enjoy generous physical and `.gib2` VMA-slot headroom.
-/

set_option autoImplicit false

public section

namespace VerifiedLibraries.Mallocng

open Arm64 Arm64.Process AtomSep AtomSep.ObjLink VerifiedLibraries.MuslRust

/-! ## 1. Refund `AbiSpec`s & `RefundMallocngIface` -/

/-- Non-null slotted `free(ptr)` contract refunding full
    `(Pure.mallocPhysCost req, Pure.mallocSlotsCost req)` back to `(physAvail, slotsAvail)`. -/
@[expose] def freeBlockRefundSpec (heap : Nat → Nat → SepProp)
    (block : BitVec 64 → Nat → SepProp)
    (ptr : BitVec 64) (req physAvail slotsAvail : Nat) (stackNeed : Nat := 0) : AbiSpec where
  stackNeed := stackNeed
  pre := fun rb =>
    ⌜rb.x0 = ptr ∧ ptr ≠ 0#64 ∧ 1 ≤ req ∧ req < Pure.MMAP_THRESHOLD⌝ ∗
    ptsToUninit ptr req ∗
    block ptr req ∗
    heap physAvail slotsAvail
  post := fun _ _ =>
    heap (physAvail + Pure.mallocPhysCost req) (slotsAvail + Pure.mallocSlotsCost req)

#derive_abi_frames freeBlockRefundSpec

/-- General non-null `free(ptr)` contract for any block size `req`, refunding
    `(Pure.refundFreePhys req, Pure.refundFreeSlots req)` back to `(physAvail, slotsAvail)`. -/
@[expose] def freeBlockGeneralRefundSpec (heap : Nat → Nat → SepProp)
    (block : BitVec 64 → Nat → SepProp)
    (ptr : BitVec 64) (req physAvail slotsAvail : Nat) (stackNeed : Nat := 0) : AbiSpec where
  stackNeed := stackNeed
  pre := fun rb =>
    ⌜rb.x0 = ptr ∧ ptr ≠ 0#64⌝ ∗
    ptsToUninit ptr req ∗
    block ptr req ∗
    heap physAvail slotsAvail
  post := fun _ _ =>
    heap (physAvail + Pure.refundFreePhys req) (slotsAvail + Pure.refundFreeSlots req)

/-- Non-null `realloc(ptr, newReq)` growth contract refunding
    `(Pure.refundFreePhys oldReq, Pure.refundFreeSlots oldReq)` on completion. -/
@[expose] def reallocGrowRefundSpec (heap : Nat → Nat → SepProp)
    (block : BitVec 64 → Nat → SepProp)
    (ptr : BitVec 64) (bs : List (BitVec 8)) (oldReq : Nat)
    (physAvail slotsAvail : Nat) (stackNeed : Nat := 0) : AbiSpec where
  stackNeed := stackNeed
  pre := fun rb =>
    let newReq := rb.x1.toNat
    ⌜rb.x0 = ptr ∧
      ptr ≠ 0#64 ∧
      bs.length ≤ oldReq ∧
      oldReq ≤ newReq ∧
      1 ≤ newReq ∧
      newReq ≤ Pure.MAX_MALLOC_REQ ∧
      Pure.reallocPhysCost newReq ≤ physAvail ∧
      Pure.reallocSlotsCost newReq ≤ slotsAvail⌝ ∗
    ptsTo ptr .full bs ∗
    ptsToUninit (ptr + BitVec.ofNat 64 bs.length) (oldReq - bs.length) ∗
    block ptr oldReq ∗
    heap physAvail slotsAvail
  post := fun rb rb' =>
    let newReq := rb.x1.toNat
    let newPtr := rb'.x0
    ⌜newPtr ≠ 0#64 ∧
      newPtr.toNat % 16 = 0 ∧
      newPtr.toNat + newReq ≤ USER_VA_LIMIT ∧
      newPtr.toNat + newReq ≤ 2 ^ 64⌝ ∗
    ptsTo newPtr .full bs ∗
    ptsToUninit (newPtr + BitVec.ofNat 64 bs.length) (newReq - bs.length) ∗
    block newPtr newReq ∗
    heap (physAvail - Pure.reallocPhysCost newReq + Pure.refundFreePhys oldReq)
      (slotsAvail - Pure.refundReallocSlotsCost oldReq newReq + Pure.refundFreeSlots oldReq)

/-- `MallocngIface` extended with full-refund `free` (`free_refund_ok`,
    `free_general_refund_ok`) and refund-preserving `realloc` (`realloc_grow_refund_ok`). -/
structure RefundMallocngIface (onExit : ProcessOutcome → Prop) (pl : LinkPlacement)
    extends MallocngIface onExit pl where
  free_general_refund_ok : ∀ (ptr : BitVec 64) (req physAvail slotsAvail : Nat),
    AbiCallOk onExit (pl.symAddr "free") Ctx
      (freeBlockGeneralRefundSpec Heap Block ptr req physAvail slotsAvail freeStackNeed)
  realloc_grow_refund_ok : ∀ (ptr : BitVec 64) (bs : List (BitVec 8))
      (oldReq physAvail slotsAvail : Nat),
    AbiCallOk onExit (pl.symAddr "realloc") Ctx
      (reallocGrowRefundSpec Heap Block ptr bs oldReq physAvail slotsAvail reallocStackNeed)

namespace RefundMallocngIface

/-- Exact slotted `free(ptr)` refund derived directly from `free_general_refund_ok`. -/
theorem free_refund_ok {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    (m : RefundMallocngIface onExit pl)
    (ptr : BitVec 64) (req physAvail slotsAvail : Nat) :
    AbiCallOk onExit (pl.symAddr "free") m.Ctx
      (freeBlockRefundSpec m.Heap m.Block ptr req physAvail slotsAvail m.freeStackNeed) := by
  intro rb cap hsp hcap
  dsimp only [freeBlockRefundSpec]
  refine Reaches.assert_pure
    (φ := rb.x0 = ptr ∧ ptr ≠ 0#64 ∧ 1 ≤ req ∧ req < Pure.MMAP_THRESHOLD)
    (by sep_frame) fun ⟨hx0, hnz, _, hlt⟩ => ?_
  have hcall := m.free_general_refund_ok ptr req physAvail slotsAvail rb cap hsp hcap
  refine Reaches.mono_pre ?_ (Reaches.mono_post ?_ hcall)
  · dsimp only [freeBlockGeneralRefundSpec]
    have hp : rb.x0 = ptr ∧ ptr ≠ 0#64 := ⟨hx0, hnz⟩
    sep_frame
  · intro pc'
    refine sepConj_mono_right _ (sepExists_mono fun rb' => sepConj_mono_right _
      (sepConj_mono_right _ (sepConj_mono_right _ ?_)))
    dsimp only [freeBlockGeneralRefundSpec]
    rw [Pure.refundFreePhys_of_lt hlt, Pure.refundFreeSlots_of_lt hlt]
    exact Entails.refl _

theorem free_refund_ok_in_ctx {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    (m : RefundMallocngIface onExit pl) {ctx : SepProp} (hctx : ctx ⊢ m.Ctx)
    (ptr : BitVec 64) (req physAvail slotsAvail : Nat) :
    AbiCallOk onExit (pl.symAddr "free") ctx
      (freeBlockRefundSpec m.Heap m.Block ptr req physAvail slotsAvail m.freeStackNeed) :=
  AbiCallOk.mono_ctx hctx (m.free_refund_ok ptr req physAvail slotsAvail)

theorem free_general_refund_ok_in_ctx {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    (m : RefundMallocngIface onExit pl) {ctx : SepProp} (hctx : ctx ⊢ m.Ctx)
    (ptr : BitVec 64) (req physAvail slotsAvail : Nat) :
    AbiCallOk onExit (pl.symAddr "free") ctx
      (freeBlockGeneralRefundSpec m.Heap m.Block ptr req physAvail slotsAvail m.freeStackNeed) :=
  AbiCallOk.mono_ctx hctx (m.free_general_refund_ok ptr req physAvail slotsAvail)

theorem realloc_grow_refund_ok_in_ctx {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    (m : RefundMallocngIface onExit pl) {ctx : SepProp} (hctx : ctx ⊢ m.Ctx)
    (ptr : BitVec 64) (bs : List (BitVec 8)) (oldReq physAvail slotsAvail : Nat) :
    AbiCallOk onExit (pl.symAddr "realloc") ctx
      (reallocGrowRefundSpec m.Heap m.Block ptr bs oldReq physAvail slotsAvail m.reallocStackNeed) :=
  AbiCallOk.mono_ctx hctx (m.realloc_grow_refund_ok ptr bs oldReq physAvail slotsAvail)

end RefundMallocngIface

/-! ## 2. Concrete `.gib2` `mkRefundMallocngIface`, `HasBlockVaLimit`, `calloc`, & `.bss` Init -/

private theorem libc_ctx_need_locks_zero {pl : LinkPlacement} {depsCtx : SepProp}
    {auxvPtr : BitVec 64} {pairs : List (BitVec 64 × BitVec 64)}
    {randPtr : BitVec 64} {rand16 : List (BitVec 8)} {secureByte : BitVec 8} :
    MallocngCodeRodataCtx pl depsCtx auxvPtr pairs randPtr rand16 secureByte ⊢
      ptsTo (pl.symAddr "__libc" + 3#64) .discarded [0#8] := by
  unfold MallocngCodeRodataCtx MallocngLibcAuxvCtx LibcPostInitCtx
  have h23 : ptsTo (pl.symAddr "__libc" + 2#64) .discarded [secureByte, 0#8] ⊢
      ptsTo (pl.symAddr "__libc" + 3#64) .discarded [0#8] := by
    have hsp : ptsTo (pl.symAddr "__libc" + 2#64) .discarded [secureByte, 0#8] =
        (ptsTo (pl.symAddr "__libc" + 2#64) .discarded [secureByte] ∗
         ptsTo ((pl.symAddr "__libc" + 2#64) + 1#64) .discarded [0#8]) := by
      simpa using ptsTo_append (addr := pl.symAddr "__libc" + 2#64) (dq := .discarded)
        (bs1 := [secureByte]) (bs2 := [0#8]) (by simp)
    have hadd : (pl.symAddr "__libc" + 2#64) + 1#64 = pl.symAddr "__libc" + 3#64 := by bv_omega
    rw [hsp, hadd]
    sep_frame
  exact Entails.trans (by sep_frame) h23

private theorem refund_libc_malloc_ok (cfg : Pure.RefundHeapConfig)
    {onExit : ProcessOutcome → Prop}
    {ctx : SepProp} [SepPersistent ctx] {γ : GName} {pl : LinkPlacement}
    (hpl : MallocngPlacement pl) (deps : MallocngDepsIfaceAt .gib2 onExit pl)
    {auxvPtr : BitVec 64} {pairs : List (BitVec 64 × BitVec 64)}
    {randPtr : BitVec 64} {rand16 : List (BitVec 8)} {secureByte : BitVec 8}
    (hctx : ctx ⊢ MallocngCodeRodataCtx pl deps.Ctx auxvPtr pairs randPtr rand16 secureByte)
    (physAvail slotsAvail : Nat) :
    AbiCallOk onExit (pl.symAddr "__libc_malloc_impl") ctx
      (mallocNonOomSpec (MallocngHeapPAt .gib2 (RefundPred cfg) γ pl) (MallocngBlock γ)
        physAvail slotsAvail 4880) :=
  libc_malloc_impl_pq_fullrange_sym_ok_at (vg := .gib2) (γ := γ)
    (P := RefundPred cfg) (Q := RefundPred cfg) hpl deps hctx physAvail slotsAvail
    (fun _ _ _ _ _ _ _ h1 hlt hpa hsa hinv _ hP hstep =>
      RefundPred_slotted_step cfg h1 hlt hpa hsa hinv hP hstep)
    (fun _ _ _ _ _ _ _ _ hge _ hpa hsa hinv _ hP hstep =>
      RefundPred_mmap63_step cfg hge hpa hsa hinv hP hstep)
    (fun _ _ _ _ hinv _ hP => (RefundPred_headroom cfg hinv hP).2.2.2.1)

private theorem refund_free_general_refund_ok (cfg : Pure.RefundHeapConfig)
    {onExit : ProcessOutcome → Prop}
    {ctx : SepProp} [SepPersistent ctx] {γ : GName} {pl : LinkPlacement}
    (hpl : MallocngPlacement pl) (deps : MallocngDepsIfaceAt .gib2 onExit pl)
    {auxvPtr : BitVec 64} {pairs : List (BitVec 64 × BitVec 64)}
    {randPtr : BitVec 64} {rand16 : List (BitVec 8)} {secureByte : BitVec 8}
    (hctx : ctx ⊢ MallocngCodeRodataCtx pl deps.Ctx auxvPtr pairs randPtr rand16 secureByte)
    (ptr : BitVec 64) (req physAvail slotsAvail : Nat) :
    AbiCallOk onExit (pl.symAddr "free") ctx
      (freeBlockGeneralRefundSpec (MallocngHeapPAt .gib2 (RefundPred cfg) γ pl) (MallocngBlock γ)
        ptr req physAvail slotsAvail 1680) := by
  have hcode_w : ctx ⊢ CodeAtomLoaded freeAtom pl :=
    Entails.trans hctx (by unfold MallocngCodeRodataCtx; sep_frame)
  have hcode_lf : ctx ⊢ CodeAtomLoaded libc_freeAtom pl :=
    Entails.trans hctx (by unfold MallocngCodeRodataCtx; sep_frame)
  have hcode_nf : ctx ⊢ CodeAtomLoaded nontrivial_freeAtom pl :=
    Entails.trans hctx (by unfold MallocngCodeRodataCtx; sep_frame)
  have hsc_ro : ctx ⊢ RODataAtomLoaded malloc_size_classesAtom pl :=
    Entails.trans hctx (by unfold MallocngCodeRodataCtx; sep_frame)
  have hnl0 : ctx ⊢ ptsTo (pl.symAddr "__libc" + 3#64) .discarded [0#8] :=
    Entails.trans hctx libc_ctx_need_locks_zero
  have hdeps : ctx ⊢ deps.Ctx :=
    Entails.trans hctx (by unfold MallocngCodeRodataCtx; sep_frame)
  apply AbiCallOk.of_exact_stack
  intro rb0 hsp0
  dsimp only [freeBlockGeneralRefundSpec]
  refine Reaches.assert_pure (φ := rb0.x0 = ptr ∧ ptr ≠ 0#64) (by sep_frame) fun ⟨hx0, hnz⟩ => ?_
  conv => lhs; unfold MallocngHeapPAt; simp only [sepExists_sepConj_right]
  refine Reaches.exists_left fun st => Reaches.exists_left fun pe =>
    Reaches.exists_left fun se => Reaches.exists_left fun retiredIds => ?_
  refine Reaches.assert_pure
    (φ := Pure.MallocngStateInv st ∧
      4096 * st.metaAreas.length + (st.groups.map Pure.GroupDesc.physBytes).sum +
        physAvail + pe ≤ maxHeapPhysInit .gib2 ∧
      RefundPred cfg st physAvail pe slotsAvail se)
    (by sep_frame) fun ⟨hinv, hcap, hP⟩ => ?_
  have hopen := free_block_open_ok_at (vg := .gib2) (γ := γ) hpl deps hcode_w hcode_lf hcode_nf
    hsc_ro hnl0 hdeps ptr req st retiredIds (physAvail + pe) (slotsAvail + se)
    1680 (Nat.le_refl _) rb0 1680 hsp0 (Nat.le_refl _)
  refine Reaches.mono_pre ?_ (Reaches.mono_post ?_ hopen)
  · dsimp only [freeBlockOpenSpecAt]
    unfold allocMetaStateSepAt
    have hp_in : rb0.x0 = ptr ∧ ptr ≠ 0#64 ∧ Pure.MallocngStateInv st := ⟨hx0, hnz, hinv⟩
    sep_frame
  · intro pc'
    refine sepConj_mono_right _ (sepExists_mono fun rb' => sepConj_mono_right _
      (sepConj_mono_right _ (sepConj_mono_right _ ?_)))
    dsimp only [freeBlockOpenSpecAt]
    refine sepExists_elim fun allocId => ?_
    unfold freeBlockOpenPostSepAt
    refine sepExists_elim fun gPos => sepExists_elim fun idx => sepExists_elim fun off =>
      sepExists_elim fun hgPos => sepExists_elim fun hidx =>
      sepExists_elim fun st2 => sepExists_elim fun unmapPages => ?_
    refine pure_sepConj_elim_left fun ⟨hsl, _, hpost⟩ => ?_
    have ⟨hpe_ge, hse_ge, hP2⟩ :=
      RefundPred_free_general_refund_step cfg hgPos hidx hinv hP hsl hpost
    let pe' := pe + unmapPages * 4096 - Pure.refundFreePhys req
    let se' := se + (if 0 < unmapPages then 2 else 0) - Pure.refundFreeSlots req
    have hp_sum : (physAvail + Pure.refundFreePhys req) + pe' =
        physAvail + pe + unmapPages * 4096 := by omega
    have hs_sum : (slotsAvail + Pure.refundFreeSlots req) + se' =
        slotsAvail + se + (if 0 < unmapPages then 2 else 0) := by omega
    have hcap2 : 4096 * st2.metaAreas.length + (st2.groups.map Pure.GroupDesc.physBytes).sum +
        (physAvail + Pure.refundFreePhys req) + pe' ≤ maxHeapPhysInit .gib2 := by
      have hma2 := hpost.meta_next.1
      have hph2 := hpost.phys_sum
      omega
    unfold MallocngHeapPAt allocMetaStateSepAt
    refine Entails.trans ?_ (sepExists_intro _ st2)
    refine Entails.trans ?_ (sepExists_intro _ pe')
    refine Entails.trans ?_ (sepExists_intro _ se')
    refine Entails.trans ?_ (sepExists_intro _ (allocId :: retiredIds))
    rw [hp_sum, hs_sum]
    have hp_out : Pure.MallocngStateInv st2 ∧
        4096 * st2.metaAreas.length + (st2.groups.map Pure.GroupDesc.physBytes).sum +
          (physAvail + Pure.refundFreePhys req) + pe' ≤ maxHeapPhysInit .gib2 ∧
        RefundPred cfg st2 (physAvail + Pure.refundFreePhys req) pe'
          (slotsAvail + Pure.refundFreeSlots req) se' :=
      ⟨hpost.inv, hcap2, hP2⟩
    sep_frame

private def reallocTargetRefundPred (cfg : Pure.RefundHeapConfig)
    (paOut saOut : Nat) : HeapStatePred :=
  fun st pa pe sa se =>
    paOut ≤ pa + pe ∧
    saOut ≤ sa + se ∧
    RefundPred cfg st paOut (pa + pe - paOut) saOut (sa + se - saOut)

private theorem reallocTargetRefundPred_shiftMono (cfg : Pure.RefundHeapConfig)
    (paOut saOut : Nat) :
    HeapStatePred.ShiftMono (reallocTargetRefundPred cfg paOut saOut) := by
  apply HeapStatePred.ShiftMono.mk
  intro st p1 p2 pe s1 s2 se hp hs ⟨hpo, hso, hP⟩
  unfold reallocTargetRefundPred
  have hp_eq : p2 + (p1 - p2 + pe) = p1 + pe := by omega
  have hs_eq : s2 + (s1 - s2 + se) = s1 + se := by omega
  rw [hp_eq, hs_eq]
  exact ⟨hpo, hso, hP⟩

private theorem refund_libc_realloc_grow_refund_ok (cfg : Pure.RefundHeapConfig)
    {onExit : ProcessOutcome → Prop}
    {ctx : SepProp} [SepPersistent ctx] {γ : GName} {pl : LinkPlacement}
    (hpl : MallocngPlacement pl) (deps : MallocngDepsIfaceAt .gib2 onExit pl)
    {auxvPtr : BitVec 64} {pairs : List (BitVec 64 × BitVec 64)}
    {randPtr : BitVec 64} {rand16 : List (BitVec 8)} {secureByte : BitVec 8}
    (hctx : ctx ⊢ MallocngCodeRodataCtx pl deps.Ctx auxvPtr pairs randPtr rand16 secureByte)
    (ptr : BitVec 64) (bs : List (BitVec 8)) (oldReq physAvail slotsAvail : Nat) :
    AbiCallOk onExit (pl.symAddr "__libc_realloc") ctx
      (reallocGrowRefundSpec (MallocngHeapPAt .gib2 (RefundPred cfg) γ pl) (MallocngBlock γ)
        ptr bs oldReq physAvail slotsAvail 4960) := by
  have hcode_lr : ctx ⊢ CodeAtomLoaded libc_reallocAtom pl :=
    Entails.trans hctx (by unfold MallocngCodeRodataCtx; sep_frame)
  have hcode_lf : ctx ⊢ CodeAtomLoaded libc_freeAtom pl :=
    Entails.trans hctx (by unfold MallocngCodeRodataCtx; sep_frame)
  have hcode_nf : ctx ⊢ CodeAtomLoaded nontrivial_freeAtom pl :=
    Entails.trans hctx (by unfold MallocngCodeRodataCtx; sep_frame)
  have hsc_ro : ctx ⊢ RODataAtomLoaded malloc_size_classesAtom pl :=
    Entails.trans hctx (by unfold MallocngCodeRodataCtx; sep_frame)
  have hdeb_ro : ctx ⊢ RODataAtomLoaded debruijn32_5048Atom pl :=
    Entails.trans hctx (by unfold MallocngCodeRodataCtx; sep_frame)
  have hnl0 : ctx ⊢ ptsTo (pl.symAddr "__libc" + 3#64) .discarded [0#8] :=
    Entails.trans hctx libc_ctx_need_locks_zero
  have hdeps : ctx ⊢ deps.Ctx :=
    Entails.trans hctx (by unfold MallocngCodeRodataCtx; sep_frame)
  let dP := Pure.mallocPhysCost oldReq
  let dS := Pure.mallocSlotsCost oldReq
  intro rb cap hsp hcap
  let newReq := rb.x1.toNat
  let paOut := physAvail - Pure.mallocPhysCost newReq + dP
  let saOut := slotsAvail - Pure.mallocSlotsCost newReq + dS
  let R := reallocTargetRefundPred cfg paOut saOut
  have h_malloc : AbiCallOk onExit (pl.symAddr "__libc_malloc_impl") ctx
      (mallocReqStepSpec (MallocngHeapPAt .gib2 (RefundPred cfg) γ pl)
        (MallocngHeapPAt .gib2 (RefundPred cfg) γ pl) (MallocngBlock γ)
        newReq physAvail slotsAvail 4880) := by
    have hm := refund_libc_malloc_ok cfg (γ := γ) hpl deps hctx physAvail slotsAvail
    intro rb1 cap1 hsp1 hcap1
    dsimp only [mallocReqStepSpec]
    refine Reaches.assert_pure
      (φ := rb1.x0.toNat = newReq ∧ 1 ≤ newReq ∧ newReq ≤ Pure.MAX_MALLOC_REQ ∧
        Pure.mallocPhysCost newReq ≤ physAvail ∧ Pure.mallocSlotsCost newReq ≤ slotsAvail)
      (by sep_frame) fun ⟨hx0, h1, hmax, hpa, hsa⟩ => ?_
    have hcall1 := hm rb1 cap1 hsp1 hcap1
    refine Reaches.mono_pre ?_ (Reaches.mono_post ?_ hcall1)
    · dsimp only [mallocNonOomSpec]
      have hp : 1 ≤ rb1.x0.toNat ∧ rb1.x0.toNat ≤ Pure.MAX_MALLOC_REQ ∧
          Pure.mallocPhysCost rb1.x0.toNat ≤ physAvail ∧
          Pure.mallocSlotsCost rb1.x0.toNat ≤ slotsAvail := by
        rw [hx0]; exact ⟨h1, hmax, hpa, hsa⟩
      sep_frame
    · intro pc'
      refine sepConj_mono_right _ (sepExists_mono fun rb' => sepConj_mono_right _
        (sepConj_mono_right _ (sepConj_mono_right _ ?_)))
      dsimp only [mallocNonOomSpec]
      rw [hx0]
      exact Entails.refl _
  have h_free : AbiCallOk onExit (pl.symAddr "__libc_free") ctx
      (freeBlockStepSpec (MallocngHeapPAt .gib2 (RefundPred cfg) γ pl)
        (MallocngHeapPAt .gib2 R γ pl) (MallocngBlock γ)
        ptr oldReq (physAvail - Pure.mallocPhysCost newReq)
        (slotsAvail - Pure.mallocSlotsCost newReq) 1680) :=
    libc_free_block_pq_sym_ok_at (vg := .gib2) (γ := γ)
      (P := RefundPred cfg) (Q := R)
      hpl deps hcode_lf hcode_nf hsc_ro hnl0 hdeps ptr oldReq
      (physAvail - Pure.mallocPhysCost newReq) (slotsAvail - Pure.mallocSlotsCost newReq)
      (fun _ st2 pe se _ _ _ _ unmapPages hgPos hidx hinv _ hP hsl _ hpost => by
        have ⟨hpe_ge, hse_ge, hP2⟩ :=
          RefundPred_free_general_refund_step cfg hgPos hidx hinv hP hsl hpost
        simp only [Pure.refundFreePhys_eq, Pure.refundFreeSlots_eq] at hpe_ge hse_ge hP2
        have href_le : Pure.freePhysRefund oldReq ≤ unmapPages * 4096 := hpost.mmap_and_refund.2
        dsimp only [R, reallocTargetRefundPred]
        have hpa_le : paOut ≤ physAvail - Pure.mallocPhysCost newReq + Pure.freePhysRefund oldReq +
            (pe + (unmapPages * 4096 - Pure.freePhysRefund oldReq)) := by
          dsimp only [paOut, dP]; omega
        have hsa_le : saOut ≤ slotsAvail - Pure.mallocSlotsCost newReq +
            (se + if 0 < unmapPages then 2 else 0) := by
          dsimp only [saOut, dS]; omega
        have hpa_eq : physAvail - Pure.mallocPhysCost newReq + Pure.freePhysRefund oldReq +
            (pe + (unmapPages * 4096 - Pure.freePhysRefund oldReq)) - paOut =
            pe + unmapPages * 4096 - Pure.mallocPhysCost oldReq := by
          dsimp only [paOut, dP]; omega
        have hsa_eq : slotsAvail - Pure.mallocSlotsCost newReq +
            (se + if 0 < unmapPages then 2 else 0) - saOut =
            (se + if 0 < unmapPages then 2 else 0) - Pure.mallocSlotsCost oldReq := by
          dsimp only [saOut, dS]; omega
        refine ⟨hpa_le, hsa_le, ?_⟩
        rw [hpa_eq, hsa_eq]
        exact hP2)
  have hPR_inplace : ReallocInplaceReqStepAt .gib2 (RefundPred cfg) R
      ptr oldReq newReq physAvail slotsAvail := by
    intro st pe se allocId info gPos idx off hgPos hidx _hinv _ hP _ _ _ _ hsl hsc48
      hold_le _ hnew_le hpa_r hsa_r
    have hcore := Pure.RefundStateInv_realloc_inplace_core cfg hgPos hidx hP hsl hsc48 hold_le hnew_le
    rcases hP with ⟨_, _, _, _, hlive, hslots, hphysMin, hslotsMin⟩
    rcases hcore with ⟨hpool', hma', hphys48', hmmap_ge', hlive', hmmLive', hmmSlots', hU', hM', hhp', hhs'⟩
    have hnew_lt : newReq < Pure.MMAP_THRESHOLD := by unfold Pure.MMAP_THRESHOLD; omega
    have hold_lt : oldReq < Pure.MMAP_THRESHOLD := by omega
    have href0 : Pure.freePhysRefund oldReq = 0 := by simp [Pure.freePhysRefund, hold_lt]
    have hmono_p : Pure.mallocPhysCost oldReq ≤ Pure.mallocPhysCost newReq :=
      Pure.mallocPhysCost_mono_slotted hold_le hnew_lt
    have hrc_p : Pure.reallocPhysCost newReq = Pure.mallocPhysCost newReq := rfl
    have hrc_s : Pure.reallocSlotsCost newReq = 36 := by
      simp [Pure.reallocSlotsCost, Pure.mallocSlotsCost, hnew_lt]
    have hms_eq : Pure.mallocSlotsCost newReq = 32 := by
      simp [Pure.mallocSlotsCost, hnew_lt]
    have hdS_eq : dS = 32 := by simp [dS, Pure.mallocSlotsCost, hold_lt]
    rw [href0]
    dsimp only [R, reallocTargetRefundPred, paOut, saOut, dP, dS, vmaTokenSlotCost] at *
    refine ⟨by omega, by omega, hpool', hma', hphys48', hmmap_ge', ?_, ?_, ?_, ?_⟩ <;> omega
  have hPR_mremap : ReallocMremapReqStepAt .gib2 (RefundPred cfg) R
      ptr oldReq newReq physAvail slotsAvail := by
    intro st pe se allocId info gPos off hgPos hidx0 newBase newPages
      hinv _ hP _ _ _ _ hsl0 hsc63 hmp_le hnew_pb _ hnew_ge _ _ hpa_r hsa_r _ _ _
    have hhead := RefundPred_headroom cfg hinv hP
    have hcore := Pure.RefundStateInv_realloc_mremap_core cfg (newBase := newBase) hgPos hidx0 hinv hP hsl0
      hsc63 hmp_le hnew_pb hnew_ge
    rcases hP with ⟨_, _, _, _, hlive, hslots, hphysMin, hslotsMin⟩
    rcases hcore with ⟨hpool', hma', hphys48', hmmap_ge', hlive', hmmLive', hmmSlots', hU', hM', hhp', hhs',
      hnew_le_rc, hold_ref_le, _⟩
    have hnew_not_lt : ¬ (newReq < Pure.MMAP_THRESHOLD) := by omega
    have hrc_p : Pure.reallocPhysCost newReq = Pure.mallocPhysCost newReq := rfl
    have hsc_new : Pure.mallocSlotsCost newReq = 12 := by simp [Pure.mallocSlotsCost, hnew_not_lt]
    have hrc_s : Pure.reallocSlotsCost newReq = 16 := by
      simp [Pure.reallocSlotsCost, Pure.mallocSlotsCost, hnew_not_lt]
    have hsc_old_le : Pure.mallocSlotsCost oldReq ≤ 32 := by
      unfold Pure.mallocSlotsCost; split <;> omega
    have hpe_1m : 1081344 ≤ pe := by
      have hpe := hhead.1
      simp only [Nat.max_def] at hpe
      split at hpe <;> omega
    have hse_32 : 32 ≤ se := hhead.2.1
    have hpa_out_le : paOut ≤ physAvail - (newPages * 4096 - (st.groups[gPos]'hgPos).mapPages * 4096) + pe := by
      dsimp only [paOut, dP]
      by_cases hold_lt : oldReq < Pure.MMAP_THRESHOLD
      · have hpc_old_le : Pure.mallocPhysCost oldReq ≤ 1081344 := by
          unfold Pure.mallocPhysCost
          simp only [hold_lt, ↓reduceIte]
          exact Nat.min_le_left _ _
        omega
      · have hpc_old : Pure.mallocPhysCost oldReq = Pure.freePhysRefund oldReq + 16384 := by
          simp [Pure.mallocPhysCost, Pure.freePhysRefund, hold_lt]
        omega
    dsimp only [R, reallocTargetRefundPred, paOut, saOut, dP, dS, vmaTokenSlotCost] at hpa_out_le ⊢
    refine ⟨hpa_out_le, by omega, hpool', hma', hphys48', hmmap_ge', ?_, ?_, ?_, ?_⟩
    · omega
    · omega
    · omega
    · rw [hhs']; omega
  have hreq := libc_realloc_grow_req_pqr_sym_ok_at (vg := .gib2) (γ := γ)
    (P := RefundPred cfg) (Q := RefundPred cfg) (R := R)
    hpl deps (reallocTargetRefundPred_shiftMono cfg paOut saOut) hcode_lr hsc_ro hdeb_ro hdeps
    ptr bs oldReq newReq physAvail slotsAvail
    h_malloc h_free hPR_inplace hPR_mremap
  have hcall := hreq rb cap hsp hcap
  refine Reaches.mono_pre ?_ (Reaches.mono_post ?_ hcall)
  · dsimp only [reallocGrowRefundSpec, reallocGrowReqStepSpecAt]
    have hsb := mallocngHeapPAt_with_slot_bound .gib2 (RefundPred cfg) γ pl physAvail slotsAvail
      (fun _ _ _ hinv _ hP => (RefundPred_headroom cfg hinv hP).2.2.2.1)
    refine Entails.trans (by sep_perm : _ ⊢
      MallocngHeapPAt .gib2 (RefundPred cfg) γ pl physAvail slotsAvail ∗
      (⌜rb.x0 = ptr ∧ ptr ≠ 0#64 ∧ bs.length ≤ oldReq ∧ oldReq ≤ newReq ∧
        1 ≤ newReq ∧ newReq ≤ Pure.MAX_MALLOC_REQ ∧
        Pure.reallocPhysCost newReq ≤ physAvail ∧
        Pure.reallocSlotsCost newReq ≤ slotsAvail⌝ ∗ _)) ?_
    refine Entails.trans (sepConj_mono_left _ hsb) ?_
    refine Entails.trans (by sep_perm : _ ⊢
      ⌜rb.x0 = ptr ∧ ptr ≠ 0#64 ∧ bs.length ≤ oldReq ∧ oldReq ≤ newReq ∧
        1 ≤ newReq ∧ newReq ≤ Pure.MAX_MALLOC_REQ ∧
        Pure.reallocPhysCost newReq ≤ physAvail ∧
        Pure.reallocSlotsCost newReq ≤ slotsAvail⌝ ∗
      ⌜physAvail ≤ VaGranularity.gib2.slotBytes⌝ ∗ _) ?_
    refine pure_sepConj_elim_left fun ⟨hx0, hnz, hbl, hold, h1, hmax, hrc_p, hrc_s⟩ => ?_
    refine pure_sepConj_elim_left fun hpa_slot => ?_
    have hslot_le : Pure.mmapAllocPageBytes newReq 4080 ≤ VaGranularity.gib2.maxLargeVmaBytes :=
      Nat.le_trans (mmapAllocPageBytes_le_gib2_of_reallocPhysCost hrc_p hpa_slot)
        (VaGranularity.slotBytes_le_maxLargeVmaBytes .gib2)
    have hp_in : rb.x0 = ptr ∧ rb.x1.toNat = newReq ∧ ptr ≠ 0#64 ∧ bs.length ≤ oldReq ∧
        oldReq ≤ newReq ∧ 1 ≤ newReq ∧ newReq ≤ Pure.MAX_MALLOC_REQ ∧
        Pure.mmapAllocPageBytes newReq 4080 ≤ VaGranularity.gib2.maxLargeVmaBytes ∧
        Pure.reallocPhysCost newReq ≤ physAvail ∧ Pure.reallocSlotsCost newReq ≤ slotsAvail :=
      ⟨hx0, rfl, hnz, hbl, hold, h1, hmax, hslot_le, hrc_p, hrc_s⟩
    sep_frame
  · intro pc'
    refine sepConj_mono_right _ (sepExists_mono fun rb' => sepConj_mono_right _
      (sepConj_mono_right _ (sepConj_mono_right _ ?_)))
    dsimp only [reallocGrowRefundSpec, reallocGrowReqStepSpecAt, reallocGrowSpec]
    simp only [Pure.refundFreePhys_eq, Pure.refundFreeSlots_eq, Pure.refundReallocSlotsCost_eq]
    have hreb : MallocngHeapPAt .gib2 R γ pl
        (physAvail - Pure.reallocPhysCost rb.x1.toNat + Pure.freePhysRefund oldReq)
        (slotsAvail - Pure.reallocSlotsCost rb.x1.toNat) ⊢
        MallocngHeapPAt .gib2 (RefundPred cfg) γ pl
          (physAvail - Pure.reallocPhysCost rb.x1.toNat + dP)
          (slotsAvail - Pure.mallocSlotsCost rb.x1.toNat + dS) :=
      MallocngHeapPAt_rebudget (fun st pe1 se1 _ ⟨hpo, hso, hP1⟩ =>
        ⟨physAvail - Pure.reallocPhysCost rb.x1.toNat + Pure.freePhysRefund oldReq + pe1 - paOut,
         slotsAvail - Pure.reallocSlotsCost rb.x1.toNat + se1 - saOut,
         by dsimp only [paOut, newReq, dP, Pure.reallocPhysCost] at hpo ⊢; omega,
         by dsimp only [saOut, newReq, dS] at hso ⊢; omega,
         hP1⟩)
    refine Entails.trans (by sep_perm : _ ⊢
      MallocngHeapPAt .gib2 R γ pl
        (physAvail - Pure.reallocPhysCost rb.x1.toNat + Pure.freePhysRefund oldReq)
        (slotsAvail - Pure.reallocSlotsCost rb.x1.toNat) ∗ _) ?_
    refine Entails.trans (sepConj_mono_left _ hreb) ?_
    sep_frame

private theorem refund_libc_realloc_grow_ok (cfg : Pure.RefundHeapConfig)
    {onExit : ProcessOutcome → Prop}
    {ctx : SepProp} [SepPersistent ctx] {γ : GName} {pl : LinkPlacement}
    (hpl : MallocngPlacement pl) (deps : MallocngDepsIfaceAt .gib2 onExit pl)
    {auxvPtr : BitVec 64} {pairs : List (BitVec 64 × BitVec 64)}
    {randPtr : BitVec 64} {rand16 : List (BitVec 8)} {secureByte : BitVec 8}
    (hctx : ctx ⊢ MallocngCodeRodataCtx pl deps.Ctx auxvPtr pairs randPtr rand16 secureByte)
    (ptr : BitVec 64) (bs : List (BitVec 8)) (oldReq physAvail slotsAvail : Nat) :
    AbiCallOk onExit (pl.symAddr "__libc_realloc") ctx
      (reallocGrowSpec (MallocngHeapPAt .gib2 (RefundPred cfg) γ pl) (MallocngBlock γ)
        ptr bs oldReq physAvail slotsAvail 4960) := by
  have href := refund_libc_realloc_grow_refund_ok cfg (γ := γ) hpl deps hctx ptr bs oldReq physAvail slotsAvail
  intro rb cap hsp hcap
  have hcall := href rb cap hsp hcap
  refine Reaches.mono_pre ?_ (Reaches.mono_post ?_ hcall)
  · dsimp only [reallocGrowSpec, reallocGrowRefundSpec]; exact Entails.refl _
  · intro pc'
    refine sepConj_mono_right _ (sepExists_mono fun rb' => sepConj_mono_right _
      (sepConj_mono_right _ (sepConj_mono_right _ ?_)))
    dsimp only [reallocGrowSpec, reallocGrowRefundSpec]
    simp only [Pure.refundFreePhys_eq, Pure.refundFreeSlots_eq, Pure.refundReallocSlotsCost_eq]
    have hfp : Pure.freePhysRefund oldReq ≤ Pure.mallocPhysCost oldReq :=
      Pure.freePhysRefund_le_mallocPhysCost_self oldReq
    have hrc_s : Pure.reallocSlotsCost rb.x1.toNat = Pure.mallocSlotsCost rb.x1.toNat + 4 := rfl
    have hweak : MallocngHeapPAt .gib2 (RefundPred cfg) γ pl
        (physAvail - Pure.reallocPhysCost rb.x1.toNat + Pure.mallocPhysCost oldReq)
        (slotsAvail - Pure.mallocSlotsCost rb.x1.toNat + Pure.mallocSlotsCost oldReq) ⊢
        MallocngHeapPAt .gib2 (RefundPred cfg) γ pl
          (physAvail - Pure.reallocPhysCost rb.x1.toNat + Pure.freePhysRefund oldReq)
          (slotsAvail - Pure.reallocSlotsCost rb.x1.toNat) :=
      MallocngHeapPAt_rebudget (fun st pe1 se1 _ hP1 =>
        let p1 := physAvail - Pure.reallocPhysCost rb.x1.toNat + Pure.mallocPhysCost oldReq
        let p2 := physAvail - Pure.reallocPhysCost rb.x1.toNat + Pure.freePhysRefund oldReq
        let s1 := slotsAvail - Pure.mallocSlotsCost rb.x1.toNat + Pure.mallocSlotsCost oldReq
        let s2 := slotsAvail - Pure.reallocSlotsCost rb.x1.toNat
        ⟨p1 - p2 + pe1, s1 - s2 + se1, by omega, by omega, by
          rcases hP1 with ⟨hpool, hma, hphys48, hmmap_ge, hlive, hslots, hphysMin, hslotsMin⟩
          exact ⟨hpool, hma, hphys48, hmmap_ge, by omega, by omega, by omega, by omega⟩⟩)
    refine Entails.trans (by sep_perm : _ ⊢
      MallocngHeapPAt .gib2 (RefundPred cfg) γ pl
        (physAvail - Pure.reallocPhysCost rb.x1.toNat + Pure.mallocPhysCost oldReq)
        (slotsAvail - Pure.mallocSlotsCost rb.x1.toNat + Pure.mallocSlotsCost oldReq) ∗ _) ?_
    refine Entails.trans (sepConj_mono_left _ hweak) ?_
    sep_frame

private theorem refund_realloc_wrap_null_ok (cfg : Pure.RefundHeapConfig)
    {onExit : ProcessOutcome → Prop} {ctx : SepProp} [SepPersistent ctx]
    {γ : GName} {pl : LinkPlacement}
    (hpl : MallocngPlacement pl) (hcode_w_r : ctx ⊢ CodeAtomLoaded reallocAtom pl)
    (pa sa : Nat)
    (hok : AbiCallOk onExit (pl.symAddr "__libc_realloc") ctx
      (reallocNullNonOomSpec (MallocngHeapPAt .gib2 (RefundPred cfg) γ pl) (MallocngBlock γ)
        pa sa 4960)) :
    AbiCallOk onExit (pl.symAddr "realloc") ctx
      (reallocNullNonOomSpec (MallocngHeapPAt .gib2 (RefundPred cfg) γ pl) (MallocngBlock γ)
        pa sa 4960) :=
  realloc_wrap_v4_ok hpl hcode_w_r
    (fun rb => by
      dsimp only [reallocNullNonOomSpec]
      have hdup := mallocngHeapPAt_dup_tpidr .gib2 (RefundPred cfg) γ pl pa sa
      refine Entails.trans (sepConj_mono_right _ hdup) ?_
      rw [sepExists_sepConj_right]
      exact sepExists_mono fun tp => by sep_perm)
    (fun rb1 rb2 h0 h1 => by dsimp only [reallocNullNonOomSpec]; rw [h0, h1]; exact Entails.refl _)
    (fun rb1 rb2 rb1' rb2' h0 h1 h0' => by
      dsimp only [reallocNullNonOomSpec]; rw [h1, h0']; exact Entails.refl _)
    hok

private theorem refund_realloc_wrap_grow_ok (cfg : Pure.RefundHeapConfig)
    {onExit : ProcessOutcome → Prop} {ctx : SepProp} [SepPersistent ctx]
    {γ : GName} {pl : LinkPlacement}
    (hpl : MallocngPlacement pl) (hcode_w_r : ctx ⊢ CodeAtomLoaded reallocAtom pl)
    (ptr : BitVec 64) (bs : List (BitVec 8)) (oldReq pa sa : Nat)
    (hok : AbiCallOk onExit (pl.symAddr "__libc_realloc") ctx
      (reallocGrowSpec (MallocngHeapPAt .gib2 (RefundPred cfg) γ pl) (MallocngBlock γ)
        ptr bs oldReq pa sa 4960)) :
    AbiCallOk onExit (pl.symAddr "realloc") ctx
      (reallocGrowSpec (MallocngHeapPAt .gib2 (RefundPred cfg) γ pl) (MallocngBlock γ)
        ptr bs oldReq pa sa 4960) :=
  realloc_wrap_v4_ok hpl hcode_w_r
    (fun rb => by
      dsimp only [reallocGrowSpec]
      have hdup := mallocngHeapPAt_dup_tpidr .gib2 (RefundPred cfg) γ pl pa sa
      refine Entails.trans (by sep_perm : _ ⊢
        MallocngHeapPAt .gib2 (RefundPred cfg) γ pl pa sa ∗ _) ?_
      refine Entails.trans (sepConj_mono_left _ hdup) ?_
      rw [sepExists_sepConj_left]
      exact sepExists_mono fun tp => by sep_perm)
    (fun rb1 rb2 h0 h1 => by dsimp only [reallocGrowSpec]; rw [h0, h1]; exact Entails.refl _)
    (fun rb1 rb2 rb1' rb2' _ h1 h0' => by
      dsimp only [reallocGrowSpec]; rw [h1, h0']; exact Entails.refl _)
    hok

private theorem refund_realloc_wrap_grow_refund_ok (cfg : Pure.RefundHeapConfig)
    {onExit : ProcessOutcome → Prop} {ctx : SepProp} [SepPersistent ctx]
    {γ : GName} {pl : LinkPlacement}
    (hpl : MallocngPlacement pl) (hcode_w_r : ctx ⊢ CodeAtomLoaded reallocAtom pl)
    (ptr : BitVec 64) (bs : List (BitVec 8)) (oldReq pa sa : Nat)
    (hok : AbiCallOk onExit (pl.symAddr "__libc_realloc") ctx
      (reallocGrowRefundSpec (MallocngHeapPAt .gib2 (RefundPred cfg) γ pl) (MallocngBlock γ)
        ptr bs oldReq pa sa 4960)) :
    AbiCallOk onExit (pl.symAddr "realloc") ctx
      (reallocGrowRefundSpec (MallocngHeapPAt .gib2 (RefundPred cfg) γ pl) (MallocngBlock γ)
        ptr bs oldReq pa sa 4960) :=
  realloc_wrap_v4_ok hpl hcode_w_r
    (fun rb => by
      dsimp only [reallocGrowRefundSpec]
      have hdup := mallocngHeapPAt_dup_tpidr .gib2 (RefundPred cfg) γ pl pa sa
      refine Entails.trans (by sep_perm : _ ⊢
        MallocngHeapPAt .gib2 (RefundPred cfg) γ pl pa sa ∗ _) ?_
      refine Entails.trans (sepConj_mono_left _ hdup) ?_
      rw [sepExists_sepConj_left]
      exact sepExists_mono fun tp => by sep_perm)
    (fun rb1 rb2 h0 h1 => by dsimp only [reallocGrowRefundSpec]; rw [h0, h1]; exact Entails.refl _)
    (fun rb1 rb2 rb1' rb2' _ h1 h0' => by
      dsimp only [reallocGrowRefundSpec]; rw [h1, h0']; exact Entails.refl _)
    hok

/-- Concrete `.gib2` `RefundMallocngIface` backed by `MallocngHeapPAt .gib2 (RefundPred cfg)`. -/
def mkRefundMallocngIface (cfg : Pure.RefundHeapConfig)
    {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    (hpl : MallocngPlacement pl)
    (muslDeps : MuslAllocVmaDepsIfaceAt .gib2 onExit pl)
    (auxvPtr : BitVec 64) (pairs : List (BitVec 64 × BitVec 64))
    (randPtr : BitVec 64) (rand16 : List (BitVec 8)) (secureByte : BitVec 8)
    (γ : GName) : RefundMallocngIface onExit pl :=
  let deps := MallocngDepsIfaceAt.ofMuslAllocDeps muslDeps
  let ctx := MallocngCodeRodataCtx pl deps.Ctx auxvPtr pairs randPtr rand16 secureByte
  have hcode_w_m : ctx ⊢ CodeAtomLoaded mallocAtom pl := by
    unfold ctx MallocngCodeRodataCtx; sep_frame
  have hcode_w_r : ctx ⊢ CodeAtomLoaded reallocAtom pl := by
    unfold ctx MallocngCodeRodataCtx; sep_frame
  have hcode_lr : ctx ⊢ CodeAtomLoaded libc_reallocAtom pl := by
    unfold ctx MallocngCodeRodataCtx; sep_frame
  have hcode_w_f : ctx ⊢ CodeAtomLoaded freeAtom pl := by
    unfold ctx MallocngCodeRodataCtx; sep_frame
  have hcode_lf : ctx ⊢ CodeAtomLoaded libc_freeAtom pl := by
    unfold ctx MallocngCodeRodataCtx; sep_frame
  have hcode_nf : ctx ⊢ CodeAtomLoaded nontrivial_freeAtom pl := by
    unfold ctx MallocngCodeRodataCtx; sep_frame
  have hsc_ro : ctx ⊢ RODataAtomLoaded malloc_size_classesAtom pl := by
    unfold ctx MallocngCodeRodataCtx; sep_frame
  have hnl0 : ctx ⊢ ptsTo (pl.symAddr "__libc" + 3#64) .discarded [0#8] :=
    libc_ctx_need_locks_zero
  have hdeps : ctx ⊢ deps.Ctx := by
    unfold ctx MallocngCodeRodataCtx; sep_frame
  { Ctx := ctx
    isPers := inferInstance
    Heap := MallocngHeapPAt .gib2 (RefundPred cfg) γ pl
    HeapCore := MallocngHeapCorePAt .gib2 (RefundPred cfg) γ pl
    Block := MallocngBlock γ
    heap_eq_errno_sep := fun pa sa =>
      MallocngHeapPAt_eq_errno_sep .gib2 (RefundPred cfg) γ pl pa sa
    Heap_mono := fun hp hs => MallocngHeapPAt_mono (RefundPred_shiftMono cfg) hp hs
    HeapCore_mono := fun hp hs => MallocngHeapCorePAt_mono (RefundPred_shiftMono cfg) hp hs
    mallocStackNeed := 4880
    reallocStackNeed := 4960
    freeStackNeed := 1680
    mallocStackNeed_le := by decide
    reallocStackNeed_le := by decide
    freeStackNeed_le := by decide
    malloc_ok := fun pa sa =>
      malloc_wrap_sym_ok hpl hcode_w_m
        (refund_libc_malloc_ok cfg hpl deps (Entails.refl _) pa sa)
    libc_malloc_impl_ok := fun pa sa =>
      refund_libc_malloc_ok cfg hpl deps (Entails.refl _) pa sa
    realloc_null_ok := fun pa sa =>
      refund_realloc_wrap_null_ok cfg hpl hcode_w_r pa sa (by
        rw [hpl.sym_libc_realloc]
        exact libc_realloc_null_atom_ok (MallocngHeapPAt .gib2 (RefundPred cfg) γ pl)
          (MallocngBlock γ) pa sa hpl hcode_lr
          (mallocngHeapPAt_dup_tpidr .gib2 (RefundPred cfg) γ pl pa sa)
          (refund_libc_malloc_ok cfg hpl deps (Entails.refl _) pa sa))
    libc_realloc_null_ok := fun pa sa => by
      rw [hpl.sym_libc_realloc]
      exact libc_realloc_null_atom_ok (MallocngHeapPAt .gib2 (RefundPred cfg) γ pl)
        (MallocngBlock γ) pa sa hpl hcode_lr
        (mallocngHeapPAt_dup_tpidr .gib2 (RefundPred cfg) γ pl pa sa)
        (refund_libc_malloc_ok cfg hpl deps (Entails.refl _) pa sa)
    realloc_ok := fun ptr bs oldReq pa sa =>
      refund_realloc_wrap_grow_ok cfg hpl hcode_w_r ptr bs oldReq pa sa
        (refund_libc_realloc_grow_ok cfg hpl deps (Entails.refl _) ptr bs oldReq pa sa)
    libc_realloc_ok := fun ptr bs oldReq pa sa =>
      refund_libc_realloc_grow_ok cfg hpl deps (Entails.refl _) ptr bs oldReq pa sa
    free_ok := fun refund pa sa =>
      free_p_sym_ok_at (vg := .gib2) (γ := γ) (P := RefundPred cfg) hpl deps
        hcode_w_f hcode_lf hcode_nf hsc_ro hnl0 hdeps refund pa sa
        (fun _ _ _ _ _ _ _ _ _ _ _ hgPos hidx _ hinv _ hP hsl _ hpost =>
          RefundPred_free_step cfg hgPos hidx hinv hP hsl hpost)
    libc_free_ok := fun refund pa sa =>
      libc_free_p_sym_ok_at (vg := .gib2) (γ := γ) (P := RefundPred cfg) hpl deps
        hcode_lf hcode_nf hsc_ro hnl0 hdeps refund pa sa
        (fun _ _ _ _ _ _ _ _ _ _ _ hgPos hidx _ hinv _ hP hsl _ hpost =>
          RefundPred_free_step cfg hgPos hidx hinv hP hsl hpost)
    free_general_refund_ok := fun ptr req pa sa =>
      refund_free_general_refund_ok cfg hpl deps (Entails.refl _) ptr req pa sa
    realloc_grow_refund_ok := fun ptr bs oldReq pa sa =>
      refund_realloc_wrap_grow_refund_ok cfg hpl hcode_w_r ptr bs oldReq pa sa
        (refund_libc_realloc_grow_refund_ok cfg hpl deps (Entails.refl _) ptr bs oldReq pa sa) }

@[simp] theorem mkRefundMallocngIface_Ctx (cfg : Pure.RefundHeapConfig)
    {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    (hpl : MallocngPlacement pl) (muslDeps : MuslAllocVmaDepsIfaceAt .gib2 onExit pl)
    (auxvPtr : BitVec 64) (pairs : List (BitVec 64 × BitVec 64))
    (randPtr : BitVec 64) (rand16 : List (BitVec 8)) (secureByte : BitVec 8) (γ : GName) :
    (mkRefundMallocngIface cfg hpl muslDeps auxvPtr pairs randPtr rand16 secureByte γ).Ctx =
      MallocngCodeRodataCtx pl (MallocngDepsIfaceAt.ofMuslAllocDeps muslDeps).Ctx
        auxvPtr pairs randPtr rand16 secureByte := by
  rfl

@[simp] theorem mkRefundMallocngIface_Heap (cfg : Pure.RefundHeapConfig)
    {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    (hpl : MallocngPlacement pl) (muslDeps : MuslAllocVmaDepsIfaceAt .gib2 onExit pl)
    (auxvPtr : BitVec 64) (pairs : List (BitVec 64 × BitVec 64))
    (randPtr : BitVec 64) (rand16 : List (BitVec 8)) (secureByte : BitVec 8) (γ : GName) :
    (mkRefundMallocngIface cfg hpl muslDeps auxvPtr pairs randPtr rand16 secureByte γ).Heap =
      MallocngHeapPAt .gib2 (RefundPred cfg) γ pl := by
  rfl

@[simp] theorem mkRefundMallocngIface_HeapCore (cfg : Pure.RefundHeapConfig)
    {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    (hpl : MallocngPlacement pl) (muslDeps : MuslAllocVmaDepsIfaceAt .gib2 onExit pl)
    (auxvPtr : BitVec 64) (pairs : List (BitVec 64 × BitVec 64))
    (randPtr : BitVec 64) (rand16 : List (BitVec 8)) (secureByte : BitVec 8) (γ : GName) :
    (mkRefundMallocngIface cfg hpl muslDeps auxvPtr pairs randPtr rand16 secureByte γ).HeapCore =
      MallocngHeapCorePAt .gib2 (RefundPred cfg) γ pl := by
  rfl

@[simp] theorem mkRefundMallocngIface_Block (cfg : Pure.RefundHeapConfig)
    {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    (hpl : MallocngPlacement pl) (muslDeps : MuslAllocVmaDepsIfaceAt .gib2 onExit pl)
    (auxvPtr : BitVec 64) (pairs : List (BitVec 64 × BitVec 64))
    (randPtr : BitVec 64) (rand16 : List (BitVec 8)) (secureByte : BitVec 8) (γ : GName) :
    (mkRefundMallocngIface cfg hpl muslDeps auxvPtr pairs randPtr rand16 secureByte γ).Block =
      MallocngBlock γ := by
  rfl

@[simp] theorem mkRefundMallocngIface_stackNeeds (cfg : Pure.RefundHeapConfig)
    {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    (hpl : MallocngPlacement pl) (muslDeps : MuslAllocVmaDepsIfaceAt .gib2 onExit pl)
    (auxvPtr : BitVec 64) (pairs : List (BitVec 64 × BitVec 64))
    (randPtr : BitVec 64) (rand16 : List (BitVec 8)) (secureByte : BitVec 8) (γ : GName) :
    let m := mkRefundMallocngIface cfg hpl muslDeps auxvPtr pairs randPtr rand16 secureByte γ
    m.mallocStackNeed = 4880 ∧ m.reallocStackNeed = 4960 ∧ m.freeStackNeed = 1680 := by
  exact ⟨rfl, rfl, rfl⟩

theorem mkRefundMallocngIface_hasBlockVaLimit (cfg : Pure.RefundHeapConfig)
    {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    (hpl : MallocngPlacement pl)
    (muslDeps : MuslAllocVmaDepsIfaceAt .gib2 onExit pl)
    (auxvPtr : BitVec 64) (pairs : List (BitVec 64 × BitVec 64))
    (randPtr : BitVec 64) (rand16 : List (BitVec 8)) (secureByte : BitVec 8)
    (γ : GName) :
    HasBlockVaLimit
      (mkRefundMallocngIface cfg hpl muslDeps auxvPtr pairs randPtr rand16 secureByte γ).toMallocngIface := by
  intro ptr req pa sa _hnz
  rw [mkRefundMallocngIface_Block, mkRefundMallocngIface_Heap,
    MallocngHeapPAt_eq_errno_sep]
  refine Entails.trans
    (show _ ⊢ MallocngBlock γ ptr req ∗
      MallocngHeapCorePAt .gib2 (RefundPred cfg) γ pl pa sa by sep_frame) ?_
  exact Entails.trans mallocngBlock_heapCorePAt_lookup
    (pure_elim fun ⟨hva, _⟩ => pure_intro hva)

/-- `calloc` over `MallocngHeapPAt .gib2 (RefundPred cfg)`
    (`1 ≤ nmemb * sz ≤ CALLOC_ALLZEROP_ZERO_MAX`). -/
theorem refund_calloc_ok (cfg : Pure.RefundHeapConfig)
    {onExit : ProcessOutcome → Prop}
    {ctx : SepProp} [SepPersistent ctx] {γ : GName} {pl : LinkPlacement}
    (hpl : MallocngPlacement pl) (hplExt : MallocngExtPlacement pl)
    (muslDeps : MuslAllocVmaDepsIfaceAt .gib2 onExit pl)
    {auxvPtr : BitVec 64} {pairs : List (BitVec 64 × BitVec 64)}
    {randPtr : BitVec 64} {rand16 : List (BitVec 8)} {secureByte : BitVec 8}
    (hctx : ctx ⊢ MallocngCodeRodataCtx pl (MallocngDepsIfaceAt.ofMuslAllocDeps muslDeps).Ctx
      auxvPtr pairs randPtr rand16 secureByte)
    (hcode_calloc : ctx ⊢ CodeAtomLoaded callocAtom pl)
    (hcode_allzerop : ctx ⊢ CodeAtomLoaded malloc_allzeropAtom pl)
    (hmemset : AbiCallOk onExit (pl.symAddr "memset") ctx memsetUninitSpec)
    (physAvail slotsAvail : Nat) :
    AbiCallOk onExit (pl.symAddr "calloc") ctx
      (callocNonOomSpec (MallocngHeapPAt .gib2 (RefundPred cfg) γ pl) (MallocngBlock γ)
        CALLOC_ALLZEROP_ZERO_MAX physAvail slotsAvail 4928) := by
  have h := calloc_pq_sym_ok_at (vg := .gib2) (γ := γ)
    (P := RefundPred cfg) (Q := RefundPred cfg)
    hpl hplExt (MallocngDepsIfaceAt.ofMuslAllocDeps muslDeps) hctx
    hcode_calloc hcode_allzerop hmemset physAvail slotsAvail
    (fun _ _ _ _ _ _ _ h1 hle hpa hsa hinv _ hP hstep =>
      RefundPred_slotted_step cfg h1
        (by unfold CALLOC_ALLZEROP_ZERO_MAX Pure.MMAP_THRESHOLD at *; omega)
        hpa hsa hinv hP hstep)
  simpa only [callocStepSpec_self] using h

/-- Full-range `calloc` over `MallocngHeapPAt .gib2 (RefundPred cfg)`
    (`1 ≤ nmemb * sz ≤ Pure.MAX_MALLOC_REQ`, covering both slotted and `mmap63` paths). -/
theorem refund_calloc_full_ok (cfg : Pure.RefundHeapConfig)
    {onExit : ProcessOutcome → Prop}
    {ctx : SepProp} [SepPersistent ctx] {γ : GName} {pl : LinkPlacement}
    (hpl : MallocngPlacement pl) (hplExt : MallocngExtPlacement pl)
    (muslDeps : MuslAllocVmaDepsIfaceAt .gib2 onExit pl)
    {auxvPtr : BitVec 64} {pairs : List (BitVec 64 × BitVec 64)}
    {randPtr : BitVec 64} {rand16 : List (BitVec 8)} {secureByte : BitVec 8}
    (hctx : ctx ⊢ MallocngCodeRodataCtx pl (MallocngDepsIfaceAt.ofMuslAllocDeps muslDeps).Ctx
      auxvPtr pairs randPtr rand16 secureByte)
    (hcode_calloc : ctx ⊢ CodeAtomLoaded callocAtom pl)
    (hcode_allzerop : ctx ⊢ CodeAtomLoaded malloc_allzeropAtom pl)
    (hmemset : AbiCallOk onExit (pl.symAddr "memset") ctx memsetUninitSpec)
    (physAvail slotsAvail : Nat) :
    AbiCallOk onExit (pl.symAddr "calloc") ctx
      (callocNonOomSpec (MallocngHeapPAt .gib2 (RefundPred cfg) γ pl) (MallocngBlock γ)
        Pure.MAX_MALLOC_REQ physAvail slotsAvail 4928) := by
  have h := calloc_pq_fullrange_sym_ok_at (vg := .gib2) (γ := γ)
    (P := RefundPred cfg) (Q := RefundPred cfg)
    hpl hplExt (MallocngDepsIfaceAt.ofMuslAllocDeps muslDeps) hctx
    hcode_calloc hcode_allzerop hmemset physAvail slotsAvail
    (fun _ _ _ _ _ _ _ h1 hlt hpa hsa hinv _ hP hstep =>
      RefundPred_slotted_step cfg h1 hlt hpa hsa hinv hP hstep)
    (fun _ _ _ _ _ _ _ _ hge _ hpa hsa hinv _ hP hstep =>
      RefundPred_mmap63_step cfg hge hpa hsa hinv hP hstep)
    (fun _ _ _ _ hinv _ hP => (RefundPred_headroom cfg hinv hP).2.2.2.1)
  simpa only [callocStepSpec_self] using h

/-- Initialize `MallocngHeapCorePAt .gib2 (RefundPred cfg) γ pl pa0 sa0` from startup `.bss`
    globals, `brkOwn`, `physMem physTotal`, and `vaSlotsAt .gib2 slotsTotal`. -/
theorem refund_heapCore_init (cfg : Pure.RefundHeapConfig) (pl : LinkPlacement) (brk0 : BitVec 64)
    (physTotal slotsTotal pa0 sa0 : Nat)
    (hmin : MMAP_MIN_ADDR ≤ brk0.toNat)
    (hbrk : brk0.toNat + 2 ^ 40 ≤ USER_VA_LIMIT)
    (hphys_lo : cfg.physInitMin ≤ physTotal)
    (hphys_hi : physTotal ≤ maxHeapPhysInit .gib2)
    (hslots_lo : cfg.slotsInitMin ≤ slotsTotal)
    (hpa_cap : pa0 ≤ cfg.physCap) (hpa_le : pa0 ≤ physTotal)
    (hsa_cap : sa0 ≤ cfg.slotsCap) (hsa_le : sa0 ≤ slotsTotal) :
    (ptsTo (pl.atomAddr malloc_contextAtom.id) .full (List.replicate 928 0#8) ∗
      ptsToU32 (pl.atomAddr malloc_lockAtom.id) .full 0#32 ∗
      ptsToU32 (pl.atomAddr malloc_replacedAtom.id) .full 0#32 ∗
      brkOwn brk0 brk0 ∗
      physMem physTotal ∗
      vaSlotsAt .gib2 slotsTotal) ⊢
      |==> ∃ₛ γ : GName, MallocngHeapCorePAt .gib2 (RefundPred cfg) γ pl pa0 sa0 := by
  let P0 : HeapStatePred := fun st pa pe sa se =>
    st = Pure.MallocngState.empty brk0 ∧
    cfg.physInitMin ≤ pa + pe ∧
    cfg.slotsInitMin ≤ sa + se
  have hP0 : P0 (Pure.MallocngState.empty brk0) physTotal 0 slotsTotal 0 :=
    ⟨rfl, by omega, by omega⟩
  refine Entails.trans (MallocngHeapCorePAt_init .gib2 (P := P0) pl brk0 physTotal slotsTotal
      hmin hbrk hphys_hi hP0) ?_
  refine bupd_mono (sepExists_mono fun γ => ?_)
  refine MallocngHeapCorePAt_rebudget (fun st pe1 se1 _ ⟨hst, hpMin, hsMin⟩ => ?_)
  subst hst
  refine ⟨physTotal - pa0 + pe1, slotsTotal - sa0 + se1, by omega, by omega, ?_⟩
  exact Pure.RefundStateInv_empty cfg brk0 hpa_cap hsa_cap (by omega) (by omega)

end VerifiedLibraries.Mallocng

end
