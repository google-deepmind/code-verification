/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import VerifiedLibraries.Mallocng.Proofs.Iface
public import VerifiedLibraries.Mallocng.Proofs.V4.UnitOomIface
public import VerifiedLibraries.Mallocng.Proofs.AlignedAllocBase
import VerifiedLibraries.Mallocng.Proofs.AlignedAlloc
import ProofLib.Arm64.Sep.Tactics

/-!
# Existential Over-Aligned `mallocng` Interfaces (`AlignedIface`)

Wraps `MallocngIface` and `MallocngUnitOomIface` with slotted arbitrary power-of-two
`aligned_alloc` / `posix_memalign` contracts (`IsPow2Align align`, `align ≤ 65536`,
`req + max align 16 - 16 < Pure.MMAP_THRESHOLD`), returning standard `Block ptr req` tokens
directly consumable by `free`.
-/

set_option autoImplicit false

open Arm64 Arm64.Process AtomSep AtomSep.ABI.V2 AtomSep.ObjLink VerifiedLibraries.MuslRust

namespace VerifiedLibraries.Mallocng

public section

/-! ## 1. Budget-Free `Unit`-Mode Over-Aligned `AbiSpec`s -/

/-- Budget-free OOM-mode AAPCS64 `aligned_alloc(align, req)` contract (`IsPow2Align align`). -/
@[expose] def alignedAllocPow2UnitSpec (heap : SepProp) (block : BitVec 64 → Nat → SepProp)
    (stackNeed : Nat := 0) (maxReq : Nat := Pure.MMAP_THRESHOLD - 1) : AbiSpec where
  stackNeed := stackNeed
  pre := fun rb => ⌜IsPow2Align rb.x0.toNat ∧ 1 ≤ rb.x1.toNat ∧ alignedAllocEffReq rb.x0.toNat rb.x1.toNat ≤ maxReq⌝ ∗ heap
  post := fun rb rb' =>
    ⌜rb'.x0 ≠ 0#64 ∧ rb'.x0.toNat % 16 = 0 ∧ rb'.x0.toNat % rb.x0.toNat = 0 ∧
      rb'.x0.toNat + rb.x1.toNat ≤ USER_VA_LIMIT ∧ rb'.x0.toNat + rb.x1.toNat ≤ 2 ^ 64⌝ ∗
    ptsToUninit rb'.x0 rb.x1.toNat ∗ block rb'.x0 rb.x1.toNat ∗ heap
#derive_abi_frames alignedAllocPow2UnitSpec

/-- Budget-free OOM-mode `posix_memalign(memptr, align, req)` over `ptsToUninit memptr 8`. -/
@[expose] def posixMemalignUninitPow2UnitSpec (heap : SepProp) (block : BitVec 64 → Nat → SepProp)
    (stackNeed : Nat := 0) (maxReq : Nat := Pure.MMAP_THRESHOLD - 1) : AbiSpec where
  stackNeed := stackNeed
  pre := fun rb =>
    ⌜IsPow2Align rb.x1.toNat ∧ 8 ≤ rb.x1.toNat ∧ rb.x0 ≠ 0#64 ∧ rb.x0.toNat + 8 ≤ USER_VA_LIMIT ∧
      1 ≤ rb.x2.toNat ∧ alignedAllocEffReq rb.x1.toNat rb.x2.toNat ≤ maxReq⌝ ∗ ptsToUninit rb.x0 8 ∗ heap
  post := fun rb rb' =>
    ⌜rb'.x0 = 0#64⌝ ∗ ∃ₛ (ptr : BitVec 64),
      ⌜ptr ≠ 0#64 ∧ ptr.toNat % 16 = 0 ∧ ptr.toNat % rb.x1.toNat = 0 ∧
        ptr.toNat + rb.x2.toNat ≤ USER_VA_LIMIT ∧ ptr.toNat + rb.x2.toNat ≤ 2 ^ 64⌝ ∗
      ptsToU64 rb.x0 .full ptr ∗ ptsToUninit ptr rb.x2.toNat ∗ block ptr rb.x2.toNat ∗ heap
#derive_abi_frames posixMemalignUninitPow2UnitSpec

/-- Budget-free OOM-mode `posix_memalign(memptr, align, req)` over `ptsToU64 memptr .full oldVal`. -/
@[expose] def posixMemalignPow2UnitSpec (heap : SepProp) (block : BitVec 64 → Nat → SepProp)
    (oldVal : BitVec 64) (stackNeed : Nat := 0) (maxReq : Nat := Pure.MMAP_THRESHOLD - 1) : AbiSpec where
  stackNeed := stackNeed
  pre := fun rb =>
    ⌜IsPow2Align rb.x1.toNat ∧ 8 ≤ rb.x1.toNat ∧ rb.x0 ≠ 0#64 ∧ rb.x0.toNat + 8 ≤ USER_VA_LIMIT ∧
      1 ≤ rb.x2.toNat ∧ alignedAllocEffReq rb.x1.toNat rb.x2.toNat ≤ maxReq⌝ ∗ ptsToU64 rb.x0 .full oldVal ∗ heap
  post := (posixMemalignUninitPow2UnitSpec heap block stackNeed maxReq).post
#derive_abi_frames posixMemalignPow2UnitSpec

@[simp] theorem min_maxMallocReq_mmapThreshold : Nat.min Pure.MAX_MALLOC_REQ (Pure.MMAP_THRESHOLD - 1) = Pure.MMAP_THRESHOLD - 1 := by decide
@[simp] theorem min_2p62_mmapThreshold : Nat.min (2 ^ 62) (Pure.MMAP_THRESHOLD - 1) = Pure.MMAP_THRESHOLD - 1 := by decide

/-! ## 2. Existential Over-Aligned Allocator Interfaces -/

/-- Existential `mallocng` interface wrapping `base : MallocngIface` with slotted arbitrary
    power-of-two `aligned_alloc` and `posix_memalign` contracts. -/
structure MallocngAlignedIface (onExit : ProcessOutcome → Prop) (pl : LinkPlacement)
    (maxSingleReq : Nat := Pure.MAX_MALLOC_REQ) where
  base : MallocngIface onExit pl maxSingleReq
  Ctx : SepProp
  [isPers : SepPersistent Ctx]
  ctx_to_base : Ctx ⊢ base.Ctx
  alignedAllocStackNeed : Nat := 4912
  posixMemalignStackNeed : Nat := 4944
  alignedAllocStackNeed_le : alignedAllocStackNeed ≤ 8192
  posixMemalignStackNeed_le : posixMemalignStackNeed ≤ 8192
  aligned_alloc_ok : ∀ pa sa : Nat, AbiCallOk onExit (pl.symAddr "aligned_alloc") Ctx
    (alignedAllocPow2NonOomSpec base.Heap base.Block pa sa (Nat.min maxSingleReq (Pure.MMAP_THRESHOLD - 1)) alignedAllocStackNeed)
  posix_memalign_uninit_ok : ∀ pa sa : Nat, AbiCallOk onExit (pl.symAddr "posix_memalign") Ctx
    (posixMemalignUninitPow2NonOomSpec base.Heap base.Block pa sa (Nat.min maxSingleReq (Pure.MMAP_THRESHOLD - 1)) posixMemalignStackNeed)
  posix_memalign_ok : ∀ (oldVal : BitVec 64) (pa sa : Nat), AbiCallOk onExit (pl.symAddr "posix_memalign") Ctx
    (posixMemalignPow2NonOomSpec base.Heap base.Block oldVal pa sa (Nat.min maxSingleReq (Pure.MMAP_THRESHOLD - 1)) posixMemalignStackNeed)

attribute [instance] MallocngAlignedIface.isPers

namespace MallocngAlignedIface
variable {onExit : ProcessOutcome → Prop} {pl : LinkPlacement} {maxSingleReq : Nat}

theorem aligned_alloc_ok_in_ctx (a : MallocngAlignedIface onExit pl maxSingleReq) {ctx : SepProp} (hctx : ctx ⊢ a.Ctx) (pa sa : Nat) :
    AbiCallOk onExit (pl.symAddr "aligned_alloc") ctx
      (alignedAllocPow2NonOomSpec a.base.Heap a.base.Block pa sa (Nat.min maxSingleReq (Pure.MMAP_THRESHOLD - 1)) a.alignedAllocStackNeed) :=
  AbiCallOk.mono_ctx hctx (a.aligned_alloc_ok pa sa)

theorem posix_memalign_uninit_ok_in_ctx (a : MallocngAlignedIface onExit pl maxSingleReq) {ctx : SepProp} (hctx : ctx ⊢ a.Ctx) (pa sa : Nat) :
    AbiCallOk onExit (pl.symAddr "posix_memalign") ctx
      (posixMemalignUninitPow2NonOomSpec a.base.Heap a.base.Block pa sa (Nat.min maxSingleReq (Pure.MMAP_THRESHOLD - 1)) a.posixMemalignStackNeed) :=
  AbiCallOk.mono_ctx hctx (a.posix_memalign_uninit_ok pa sa)

theorem posix_memalign_ok_in_ctx (a : MallocngAlignedIface onExit pl maxSingleReq) {ctx : SepProp} (hctx : ctx ⊢ a.Ctx) (oldVal : BitVec 64) (pa sa : Nat) :
    AbiCallOk onExit (pl.symAddr "posix_memalign") ctx
      (posixMemalignPow2NonOomSpec a.base.Heap a.base.Block oldVal pa sa (Nat.min maxSingleReq (Pure.MMAP_THRESHOLD - 1)) a.posixMemalignStackNeed) :=
  AbiCallOk.mono_ctx hctx (a.posix_memalign_ok oldVal pa sa)

end MallocngAlignedIface

/-- Existential genuine `B = Unit` OOM-tolerant `mallocng` interface wrapping
    `base : MallocngUnitOomIface` with slotted arbitrary power-of-two `aligned_alloc` and
    `posix_memalign` contracts over `base.Heap ()` and `base.Block`. -/
structure MallocngUnitOomAlignedIface (onExit : ProcessOutcome → Prop) (pl : LinkPlacement)
    (maxSingleReq : Nat := Pure.MAX_MALLOC_REQ) where
  base : MallocngUnitOomIface onExit pl maxSingleReq
  Ctx : SepProp
  [isPers : SepPersistent Ctx]
  ctx_to_base : Ctx ⊢ base.Ctx
  alignedAllocStackNeed : Nat := 4912
  posixMemalignStackNeed : Nat := 4944
  alignedAllocStackNeed_le : alignedAllocStackNeed ≤ 8192
  posixMemalignStackNeed_le : posixMemalignStackNeed ≤ 8192
  aligned_alloc_ok : AbiCallOk onExit (pl.symAddr "aligned_alloc") Ctx
    (alignedAllocPow2UnitSpec (base.Heap ()) base.Block alignedAllocStackNeed (Nat.min maxSingleReq (Pure.MMAP_THRESHOLD - 1)))
  posix_memalign_uninit_ok : AbiCallOk onExit (pl.symAddr "posix_memalign") Ctx
    (posixMemalignUninitPow2UnitSpec (base.Heap ()) base.Block posixMemalignStackNeed (Nat.min maxSingleReq (Pure.MMAP_THRESHOLD - 1)))
  posix_memalign_ok : ∀ (oldVal : BitVec 64), AbiCallOk onExit (pl.symAddr "posix_memalign") Ctx
    (posixMemalignPow2UnitSpec (base.Heap ()) base.Block oldVal posixMemalignStackNeed (Nat.min maxSingleReq (Pure.MMAP_THRESHOLD - 1)))

attribute [instance] MallocngUnitOomAlignedIface.isPers

namespace MallocngUnitOomAlignedIface
variable {onExit : ProcessOutcome → Prop} {pl : LinkPlacement} {maxSingleReq : Nat}

theorem aligned_alloc_ok_in_ctx (a : MallocngUnitOomAlignedIface onExit pl maxSingleReq) {ctx : SepProp} (hctx : ctx ⊢ a.Ctx) :
    AbiCallOk onExit (pl.symAddr "aligned_alloc") ctx
      (alignedAllocPow2UnitSpec (a.base.Heap ()) a.base.Block a.alignedAllocStackNeed (Nat.min maxSingleReq (Pure.MMAP_THRESHOLD - 1))) :=
  AbiCallOk.mono_ctx hctx a.aligned_alloc_ok

theorem posix_memalign_uninit_ok_in_ctx (a : MallocngUnitOomAlignedIface onExit pl maxSingleReq) {ctx : SepProp} (hctx : ctx ⊢ a.Ctx) :
    AbiCallOk onExit (pl.symAddr "posix_memalign") ctx
      (posixMemalignUninitPow2UnitSpec (a.base.Heap ()) a.base.Block a.posixMemalignStackNeed (Nat.min maxSingleReq (Pure.MMAP_THRESHOLD - 1))) :=
  AbiCallOk.mono_ctx hctx a.posix_memalign_uninit_ok

theorem posix_memalign_ok_in_ctx (a : MallocngUnitOomAlignedIface onExit pl maxSingleReq) {ctx : SepProp} (hctx : ctx ⊢ a.Ctx) (oldVal : BitVec 64) :
    AbiCallOk onExit (pl.symAddr "posix_memalign") ctx
      (posixMemalignPow2UnitSpec (a.base.Heap ()) a.base.Block oldVal a.posixMemalignStackNeed (Nat.min maxSingleReq (Pure.MMAP_THRESHOLD - 1))) :=
  AbiCallOk.mono_ctx hctx (a.posix_memalign_ok oldVal)

end MallocngUnitOomAlignedIface

/-! ## 3. Constructors & Generic OOM-Mode Lifters -/

section Helpers
variable {onExit : ProcessOutcome → Prop} {entry : BitVec 64} {ctx uHeap : SepProp}
variable {heap : Nat → Nat → SepProp} {block uBlock : BitVec 64 → Nat → SepProp}

private theorem abiCallOk_weaken_pre {s1 s2 : AbiSpec} (h : AbiCallOk onExit entry ctx s1)
    (hsn : s2.stackNeed = s1.stackNeed) (hpost : s2.post = s1.post)
    (hpre : ∀ rb, s2.pre rb ⊢ s1.pre rb) : AbiCallOk onExit entry ctx s2 := by
  apply AbiCallOk.of_exact_stack; intro rb0 hsp0; rw [hsn, hpost]
  exact Reaches.mono_pre (sepConj_mono_right _ (sepConj_mono_right _ (sepConj_mono_right _ (hpre rb0))))
    (h rb0 s1.stackNeed hsp0 (Nat.le_refl _))

private theorem alignedAllocPow2_weaken_maxReq {pa sa max1 max2 sn : Nat} (hle : max2 ≤ max1)
    (h : AbiCallOk onExit entry ctx (alignedAllocPow2NonOomSpec heap block pa sa max1 sn)) :
    AbiCallOk onExit entry ctx (alignedAllocPow2NonOomSpec heap block pa sa max2 sn) :=
  abiCallOk_weaken_pre h rfl rfl fun _ => by
    dsimp only [alignedAllocPow2NonOomSpec]
    exact pure_sepConj_elim_left fun ⟨h1, h2, h3, h4, h5⟩ => pure_sepConj_intro_left ⟨h1, h2, Nat.le_trans h3 hle, h4, h5⟩ (Entails.refl _)

private theorem posixMemalignUninitPow2_weaken_maxReq {pa sa max1 max2 sn : Nat} (hle : max2 ≤ max1)
    (h : AbiCallOk onExit entry ctx (posixMemalignUninitPow2NonOomSpec heap block pa sa max1 sn)) :
    AbiCallOk onExit entry ctx (posixMemalignUninitPow2NonOomSpec heap block pa sa max2 sn) :=
  abiCallOk_weaken_pre h rfl rfl fun _ => by
    dsimp only [posixMemalignUninitPow2NonOomSpec]
    exact pure_sepConj_elim_left fun ⟨h1, h2, h3, h4, h5, h6, h7, h8⟩ =>
      pure_sepConj_intro_left ⟨h1, h2, h3, h4, h5, Nat.le_trans h6 hle, h7, h8⟩ (Entails.refl _)

private theorem posixMemalignPow2_weaken_maxReq {oldVal : BitVec 64} {pa sa max1 max2 sn : Nat} (hle : max2 ≤ max1)
    (h : AbiCallOk onExit entry ctx (posixMemalignPow2NonOomSpec heap block oldVal pa sa max1 sn)) :
    AbiCallOk onExit entry ctx (posixMemalignPow2NonOomSpec heap block oldVal pa sa max2 sn) :=
  abiCallOk_weaken_pre h rfl rfl fun _ => by
    dsimp only [posixMemalignPow2NonOomSpec]
    exact pure_sepConj_elim_left fun ⟨h1, h2, h3, h4, h5, h6, h7, h8⟩ =>
      pure_sepConj_intro_left ⟨h1, h2, h3, h4, h5, Nat.le_trans h6 hle, h7, h8⟩ (Entails.refl _)

private theorem oom_post_lift {rb0 : MachineRegs} {sn : Nat} {P1 P2 : MachineRegs → SepProp}
    (hpost : ∀ rb', (oomAllowed ∗ P1 rb') ⊢ P2 rb') (pc : BitVec 64) :
    ((⌜pc = rb0.x30⌝ ∗ ∃ₛ rb', ⌜CalleeSavedPreserved rb0 rb'⌝ ∗
      regsOwn rb' ∗ StackBelow rb0.sp sn ∗ P1 rb') ∗ oomAllowed) ⊢
    (⌜pc = rb0.x30⌝ ∗ ∃ₛ rb', ⌜CalleeSavedPreserved rb0 rb'⌝ ∗
      regsOwn rb' ∗ StackBelow rb0.sp sn ∗ P2 rb') := by
  refine Entails.trans (Entails.of_eq (sepConj_assoc _ _ _)) (sepConj_mono_right _ ?_)
  rw [sepExists_sepConj_left]; refine sepExists_mono fun rb' => ?_
  refine Entails.trans (Entails.of_eq (by sep_perm :
      ((⌜CalleeSavedPreserved rb0 rb'⌝ ∗ regsOwn rb' ∗ StackBelow rb0.sp sn ∗ P1 rb') ∗ oomAllowed) =
      (⌜CalleeSavedPreserved rb0 rb'⌝ ∗ regsOwn rb' ∗ StackBelow rb0.sp sn ∗ (oomAllowed ∗ P1 rb')))) ?_
  exact sepConj_mono_right _ (sepConj_mono_right _ (sepConj_mono_right _ (hpost rb')))

private theorem aligned_alloc_pow2_unit_of_budgeted {maxSingleReq sn : Nat}
    (hOpen : ∀ pa' sa' : Nat, pa' ≤ 2 ^ 95 → uHeap ⊢ |==> (oomAllowed ∗ heap pa' sa'))
    (hEnter : ∀ pa sa : Nat, 1 ≤ sa → (oomAllowed ∗ heap pa sa) ⊢ uHeap)
    (hBlock : ∀ (ptr : BitVec 64) (req : Nat), ptr ≠ 0#64 → ptr.toNat % 16 = 0 →
      1 ≤ req → req ≤ maxSingleReq → ptr.toNat + req ≤ USER_VA_LIMIT → ptr.toNat + req ≤ 2 ^ 64 →
      block ptr req ⊢ uBlock ptr req)
    (hB : ∀ pa sa : Nat, AbiCallOk onExit entry ctx
      (alignedAllocPow2NonOomSpec heap block pa sa (Nat.min maxSingleReq (Pure.MMAP_THRESHOLD - 1)) sn)) :
    AbiCallOk onExit entry ctx
      (alignedAllocPow2UnitSpec uHeap uBlock sn (Nat.min maxSingleReq (Pure.MMAP_THRESHOLD - 1))) := by
  apply AbiCallOk.of_exact_stack; intro rb0 hsp0; dsimp only [alignedAllocPow2UnitSpec]
  let maxA := Nat.min maxSingleReq (Pure.MMAP_THRESHOLD - 1)
  let align := rb0.x0.toNat; let req := rb0.x1.toNat; let req' := alignedAllocEffReq align req
  refine Reaches.assert_pure (φ := IsPow2Align align ∧ 1 ≤ req ∧ req' ≤ maxA)
    (by sep_frame) fun ⟨ha, hreq1, hreq'_le⟩ => ?_
  have hreq'_lt : req' ≤ 2 ^ 62 := by
    have hmaxA : maxA ≤ Pure.MMAP_THRESHOLD - 1 := Nat.min_le_right _ _
    have : Pure.MMAP_THRESHOLD = 131052 := rfl; omega
  have hreq_le := Nat.le_trans alignedAllocEffReq_ge (Nat.le_trans hreq'_le (Nat.min_le_left _ _))
  let pa' := Pure.mallocPhysCost req'; let sa' := Pure.mallocSlotsCost req' + 1
  refine Reaches.bupd_left ?_ (Reaches.mono_post (oom_post_lift fun rb' => ?_)
    (Reaches.frame oomAllowed (hB pa' sa' rb0 sn hsp0 (Nat.le_refl _))))
  · refine Entails.trans (show _ ⊢ uHeap ∗ (ctx ∗ regsOwn rb0 ∗ StackBelow rb0.sp sn) by sep_frame)
      (Entails.trans (sepConj_mono_left _ (hOpen pa' sa' (mallocPhysCost_le_pow95_of_le_2p62 hreq'_lt)))
        (Entails.trans (bupd_frame_r _ _) (bupd_mono ?_)))
    dsimp only [alignedAllocPow2NonOomSpec]
    have : IsPow2Align align ∧ 1 ≤ req ∧ req' ≤ maxA ∧ Pure.mallocPhysCost req' ≤ pa' ∧
        Pure.mallocSlotsCost req' ≤ sa' := ⟨ha, hreq1, hreq'_le, Nat.le_refl _, by dsimp only [sa']; omega⟩
    sep_frame
  · dsimp only [alignedAllocPow2NonOomSpec]
    refine Entails.trans (Entails.of_eq (sepConj_left_comm _ _ _)) (pure_sepConj_elim_left fun ⟨hnz, h16, hal, hva, h64⟩ =>
      pure_sepConj_intro_left ⟨hnz, h16, hal, hva, h64⟩
        (Entails.trans (Entails.of_eq (by sep_perm : (oomAllowed ∗ ptsToUninit rb'.x0 req ∗ block rb'.x0 req ∗ _) =
            (ptsToUninit rb'.x0 req ∗ block rb'.x0 req ∗ (oomAllowed ∗ _))))
          (sepConj_mono_right _ (sepConj_mono (hBlock rb'.x0 req hnz h16 hreq1 hreq_le hva h64)
            (hEnter (pa' - Pure.mallocPhysCost req') (sa' - Pure.mallocSlotsCost req') (by dsimp only [sa']; omega))))))

private theorem posix_memalign_uninit_pow2_unit_of_budgeted {maxSingleReq sn : Nat}
    (hOpen : ∀ pa' sa' : Nat, pa' ≤ 2 ^ 95 → uHeap ⊢ |==> (oomAllowed ∗ heap pa' sa'))
    (hEnter : ∀ pa sa : Nat, 1 ≤ sa → (oomAllowed ∗ heap pa sa) ⊢ uHeap)
    (hBlock : ∀ (ptr : BitVec 64) (req : Nat), ptr ≠ 0#64 → ptr.toNat % 16 = 0 →
      1 ≤ req → req ≤ maxSingleReq → ptr.toNat + req ≤ USER_VA_LIMIT → ptr.toNat + req ≤ 2 ^ 64 →
      block ptr req ⊢ uBlock ptr req)
    (hB : ∀ pa sa : Nat, AbiCallOk onExit entry ctx
      (posixMemalignUninitPow2NonOomSpec heap block pa sa (Nat.min maxSingleReq (Pure.MMAP_THRESHOLD - 1)) sn)) :
    AbiCallOk onExit entry ctx
      (posixMemalignUninitPow2UnitSpec uHeap uBlock sn (Nat.min maxSingleReq (Pure.MMAP_THRESHOLD - 1))) := by
  apply AbiCallOk.of_exact_stack; intro rb0 hsp0; dsimp only [posixMemalignUninitPow2UnitSpec]
  let maxA := Nat.min maxSingleReq (Pure.MMAP_THRESHOLD - 1)
  let memptr := rb0.x0; let align := rb0.x1.toNat; let req := rb0.x2.toNat; let req' := alignedAllocEffReq align req
  refine Reaches.assert_pure
    (φ := IsPow2Align align ∧ 8 ≤ align ∧ memptr ≠ 0#64 ∧ memptr.toNat + 8 ≤ USER_VA_LIMIT ∧ 1 ≤ req ∧ req' ≤ maxA)
    (by sep_frame) fun ⟨ha, ha8, hmnz, hmva, hreq1, hreq'_le⟩ => ?_
  have hreq'_lt : req' ≤ 2 ^ 62 := by
    have hmaxA : maxA ≤ Pure.MMAP_THRESHOLD - 1 := Nat.min_le_right _ _
    have : Pure.MMAP_THRESHOLD = 131052 := rfl; omega
  have hreq_le := Nat.le_trans alignedAllocEffReq_ge (Nat.le_trans hreq'_le (Nat.min_le_left _ _))
  let pa' := Pure.mallocPhysCost req'; let sa' := Pure.mallocSlotsCost req' + 1
  refine Reaches.bupd_left ?_ (Reaches.mono_post (oom_post_lift fun rb' => ?_)
    (Reaches.frame oomAllowed (hB pa' sa' rb0 sn hsp0 (Nat.le_refl _))))
  · refine Entails.trans (show _ ⊢ uHeap ∗ (ctx ∗ regsOwn rb0 ∗ StackBelow rb0.sp sn ∗ ptsToUninit memptr 8) by sep_frame)
      (Entails.trans (sepConj_mono_left _ (hOpen pa' sa' (mallocPhysCost_le_pow95_of_le_2p62 hreq'_lt)))
        (Entails.trans (bupd_frame_r _ _) (bupd_mono ?_)))
    dsimp only [posixMemalignUninitPow2NonOomSpec]
    have : IsPow2Align align ∧ 8 ≤ align ∧ memptr ≠ 0#64 ∧ memptr.toNat + 8 ≤ USER_VA_LIMIT ∧
        1 ≤ req ∧ req' ≤ maxA ∧ Pure.mallocPhysCost req' ≤ pa' ∧ Pure.mallocSlotsCost req' ≤ sa' :=
      ⟨ha, ha8, hmnz, hmva, hreq1, hreq'_le, Nat.le_refl _, by dsimp only [sa']; omega⟩
    sep_frame
  · dsimp only [posixMemalignUninitPow2NonOomSpec]
    refine Entails.trans (Entails.of_eq (sepConj_left_comm _ _ _)) (pure_sepConj_elim_left fun hret =>
      pure_sepConj_intro_left hret ?_)
    rw [sepExists_sepConj_right]; refine sepExists_mono fun ptr => ?_
    exact Entails.trans (Entails.of_eq (sepConj_left_comm _ _ _)) (pure_sepConj_elim_left fun ⟨hnz, h16, hal, hva, h64⟩ =>
      pure_sepConj_intro_left ⟨hnz, h16, hal, hva, h64⟩
        (Entails.trans (Entails.of_eq (by sep_perm :
            (oomAllowed ∗ ptsToU64 memptr .full ptr ∗ ptsToUninit ptr req ∗ block ptr req ∗ _) =
            (ptsToU64 memptr .full ptr ∗ ptsToUninit ptr req ∗ block ptr req ∗ (oomAllowed ∗ _))))
          (sepConj_mono_right _ (sepConj_mono_right _ (sepConj_mono (hBlock ptr req hnz h16 hreq1 hreq_le hva h64)
            (hEnter (pa' - Pure.mallocPhysCost req') (sa' - Pure.mallocSlotsCost req') (by dsimp only [sa']; omega)))))))

private theorem posix_memalign_pow2_unit_of_uninit {maxReq sn : Nat} (oldVal : BitVec 64)
    (h : AbiCallOk onExit entry ctx (posixMemalignUninitPow2UnitSpec uHeap uBlock sn maxReq)) :
    AbiCallOk onExit entry ctx (posixMemalignPow2UnitSpec uHeap uBlock oldVal sn maxReq) := by
  apply AbiCallOk.of_exact_stack; intro rb0 hsp0
  refine Reaches.bupd_left ?_ (h rb0 sn hsp0 (Nat.le_refl _))
  dsimp only [posixMemalignPow2UnitSpec, posixMemalignUninitPow2UnitSpec]
  let R : SepProp := ctx ∗ regsOwn rb0 ∗ StackBelow rb0.sp sn ∗
    ⌜IsPow2Align rb0.x1.toNat ∧ 8 ≤ rb0.x1.toNat ∧ rb0.x0 ≠ 0#64 ∧ rb0.x0.toNat + 8 ≤ USER_VA_LIMIT ∧
      1 ≤ rb0.x2.toNat ∧ alignedAllocEffReq rb0.x1.toNat rb0.x2.toNat ≤ maxReq⌝ ∗ uHeap
  exact Entails.trans (by dsimp only [R]; sep_frame)
    (Entails.trans (sepConj_mono_left R (ptsTo_uninit_of_full rb0.x0 (leBytes64 oldVal)))
      (Entails.trans (bupd_frame_r _ R) (bupd_mono (by dsimp only [R]; sep_frame))))

end Helpers

/-- Build a `MallocngAlignedIface` wrapping a concrete `MallocngHeap γ pl` / `MallocngBlock γ`
    `MallocngIface` with `aligned_allocAtom` and `posix_memalignAtom`. -/
def mkMallocngAlignedIface {onExit : ProcessOutcome → Prop} {pl : LinkPlacement} {maxSingleReq : Nat}
    (m : MallocngIface onExit pl maxSingleReq) (hpl : MallocngPlacement pl) (deps : MallocngDepsIface onExit pl)
    {auxvPtr : BitVec 64} {pairs : List (BitVec 64 × BitVec 64)} {randPtr : BitVec 64}
    {rand16 : List (BitVec 8)} {secureByte : BitVec 8} (γ : GName)
    (hctx_m : m.Ctx ⊢ MallocngCodeRodataCtx pl deps.Ctx auxvPtr pairs randPtr rand16 secureByte)
    (hheap_m : m.Heap = MallocngHeap γ pl) (hblock_m : m.Block = MallocngBlock γ)
    (hsym_aa : pl.symAddr "aligned_alloc" = pl.atomAddr aligned_allocAtom.id)
    (hven_aa_malloc : pl.veneerAt aligned_allocAtom.id 0x60 = none)
    (hsym_pm : pl.symAddr "posix_memalign" = pl.atomAddr posix_memalignAtom.id)
    (hven_pm : pl.veneerAt posix_memalignAtom.id 0x24 = none) :
    MallocngAlignedIface onExit pl maxSingleReq where
  base := m; Ctx := m.Ctx ∗ CodeAtomLoaded aligned_allocAtom pl ∗ CodeAtomLoaded posix_memalignAtom pl
  ctx_to_base := by sep_frame
  alignedAllocStackNeed := 4912; posixMemalignStackNeed := 4944
  alignedAllocStackNeed_le := (by decide); posixMemalignStackNeed_le := (by decide)
  aligned_alloc_ok := fun pa sa => by
    rw [hheap_m, hblock_m]
    exact alignedAllocPow2_weaken_maxReq (Nat.min_le_right _ _)
      (aligned_alloc_pow2_sym_ok hpl deps (Entails.trans (by sep_frame) hctx_m) hsym_aa (by sep_frame) hven_aa_malloc pa sa)
  posix_memalign_uninit_ok := fun pa sa => by
    rw [hheap_m, hblock_m]
    exact posixMemalignUninitPow2_weaken_maxReq (Nat.min_le_right _ _)
      (posix_memalign_uninit_pow2_sym_ok hpl deps (Entails.trans (by sep_frame) hctx_m)
        hsym_aa (by sep_frame) hven_aa_malloc hsym_pm (by sep_frame) hven_pm pa sa)
  posix_memalign_ok := fun oldVal pa sa => by
    rw [hheap_m, hblock_m]
    exact posixMemalignPow2_weaken_maxReq (Nat.min_le_right _ _)
      (posix_memalign_pow2_sym_ok hpl deps (Entails.trans (by sep_frame) hctx_m)
        hsym_aa (by sep_frame) hven_aa_malloc hsym_pm (by sep_frame) hven_pm oldVal pa sa)

private def mkUnitOomAlignedIfaceCore {onExit : ProcessOutcome → Prop} {pl : LinkPlacement} {maxSingleReq : Nat}
    (u : MallocngUnitOomIface onExit pl maxSingleReq) (Ctx : SepProp) [SepPersistent Ctx]
    (ctx_to_base : Ctx ⊢ u.Ctx) (aaSn pmSn : Nat) (haaSn : aaSn ≤ 8192) (hpmSn : pmSn ≤ 8192)
    {heap : Nat → Nat → SepProp} {block : BitVec 64 → Nat → SepProp}
    (hOpen : ∀ pa' sa' : Nat, pa' ≤ 2 ^ 95 → u.Heap () ⊢ |==> (oomAllowed ∗ heap pa' sa'))
    (hEnter : ∀ pa sa : Nat, 1 ≤ sa → (oomAllowed ∗ heap pa sa) ⊢ u.Heap ())
    (hBlock : ∀ (ptr : BitVec 64) (req : Nat), ptr ≠ 0#64 → ptr.toNat % 16 = 0 →
      1 ≤ req → req ≤ maxSingleReq → ptr.toNat + req ≤ USER_VA_LIMIT → ptr.toNat + req ≤ 2 ^ 64 →
      block ptr req ⊢ u.Block ptr req)
    (haa : ∀ pa sa : Nat, AbiCallOk onExit (pl.symAddr "aligned_alloc") Ctx
      (alignedAllocPow2NonOomSpec heap block pa sa (Nat.min maxSingleReq (Pure.MMAP_THRESHOLD - 1)) aaSn))
    (hpm : ∀ pa sa : Nat, AbiCallOk onExit (pl.symAddr "posix_memalign") Ctx
      (posixMemalignUninitPow2NonOomSpec heap block pa sa (Nat.min maxSingleReq (Pure.MMAP_THRESHOLD - 1)) pmSn)) :
    MallocngUnitOomAlignedIface onExit pl maxSingleReq where
  base := u; Ctx := Ctx; ctx_to_base := ctx_to_base
  alignedAllocStackNeed := aaSn; posixMemalignStackNeed := pmSn
  alignedAllocStackNeed_le := haaSn; posixMemalignStackNeed_le := hpmSn
  aligned_alloc_ok := aligned_alloc_pow2_unit_of_budgeted hOpen hEnter hBlock haa
  posix_memalign_uninit_ok := posix_memalign_uninit_pow2_unit_of_budgeted hOpen hEnter hBlock hpm
  posix_memalign_ok := fun oldVal =>
    posix_memalign_pow2_unit_of_uninit oldVal (posix_memalign_uninit_pow2_unit_of_budgeted hOpen hEnter hBlock hpm)

/-- Lift a `MallocngAlignedIface` with OOM replenishment into a `MallocngUnitOomAlignedIface`. -/
def mkMallocngUnitOomAlignedIfaceOf {onExit : ProcessOutcome → Prop} {pl : LinkPlacement} {maxSingleReq : Nat}
    (ma : MallocngAlignedIface onExit pl maxSingleReq) (hMaxReq : maxSingleReq ≤ 2 ^ 62)
    (hReplenish : ∀ (pa sa pa' sa' : Nat), 1 ≤ sa → pa' ≤ 2 ^ 95 →
      (oomAllowed ∗ ma.base.HeapCore pa sa) ⊢ |==> (oomAllowed ∗ ma.base.HeapCore pa' sa')) :
    MallocngUnitOomAlignedIface onExit pl maxSingleReq :=
  mkUnitOomAlignedIfaceCore (mkMallocngUnitOomIfaceOfMax ma.base hMaxReq hReplenish) ma.Ctx
    (by rw [mkMallocngUnitOomIfaceOfMax_ctx]; exact ma.ctx_to_base)
    ma.alignedAllocStackNeed ma.posixMemalignStackNeed ma.alignedAllocStackNeed_le ma.posixMemalignStackNeed_le
    (fun pa' sa' hpa' => by rw [mkMallocngUnitOomIfaceOfMax_heap]; exact unboundedOomHeap_replenish ma.base hReplenish pa' sa' hpa')
    (fun pa sa hsa => by rw [mkMallocngUnitOomIfaceOfMax_heap]; exact unboundedOomHeap_pack ma.base pa sa hsa)
    (fun _ _ hnz h16 h1 hmax hva h64 => by rw [mkMallocngUnitOomIfaceOfMax_block]; exact unboundedOomBlock_intro hnz h16 h1 hmax hva h64)
    ma.aligned_alloc_ok ma.posix_memalign_uninit_ok

/-- Build a `MallocngUnitOomAlignedIface` wrapping an existing `u : MallocngUnitOomIface` backed by
    `MallocngHeap γ pl` / `MallocngBlock γ` and `aligned_allocAtom` / `posix_memalignAtom`. -/
def mkMallocngUnitOomAlignedIface {onExit : ProcessOutcome → Prop} {pl : LinkPlacement} {maxSingleReq : Nat}
    (u : MallocngUnitOomIface onExit pl maxSingleReq) (hpl : MallocngPlacement pl) (deps : MallocngDepsIface onExit pl)
    {auxvPtr : BitVec 64} {pairs : List (BitVec 64 × BitVec 64)} {randPtr : BitVec 64}
    {rand16 : List (BitVec 8)} {secureByte : BitVec 8} (γ : GName)
    (hctx_u : u.Ctx ⊢ MallocngCodeRodataCtx pl deps.Ctx auxvPtr pairs randPtr rand16 secureByte)
    (hheap_open : ∀ pa' sa' : Nat, pa' ≤ 2 ^ 95 → u.Heap () ⊢ |==> (oomAllowed ∗ MallocngHeap γ pl pa' sa'))
    (hheap_enter : ∀ pa sa : Nat, 1 ≤ sa → (oomAllowed ∗ MallocngHeap γ pl pa sa) ⊢ u.Heap ())
    (hblock_intro : ∀ (ptr : BitVec 64) (req : Nat), ptr ≠ 0#64 → ptr.toNat % 16 = 0 →
      1 ≤ req → req ≤ maxSingleReq → ptr.toNat + req ≤ USER_VA_LIMIT → ptr.toNat + req ≤ 2 ^ 64 →
      MallocngBlock γ ptr req ⊢ u.Block ptr req)
    (hsym_aa : pl.symAddr "aligned_alloc" = pl.atomAddr aligned_allocAtom.id)
    (hven_aa_malloc : pl.veneerAt aligned_allocAtom.id 0x60 = none)
    (hsym_pm : pl.symAddr "posix_memalign" = pl.atomAddr posix_memalignAtom.id)
    (hven_pm : pl.veneerAt posix_memalignAtom.id 0x24 = none) :
    MallocngUnitOomAlignedIface onExit pl maxSingleReq :=
  mkUnitOomAlignedIfaceCore u
    (u.Ctx ∗ CodeAtomLoaded aligned_allocAtom pl ∗ CodeAtomLoaded posix_memalignAtom pl)
    (by sep_frame) 4912 4944 (by decide) (by decide) hheap_open hheap_enter hblock_intro
    (fun pa sa => alignedAllocPow2_weaken_maxReq (Nat.min_le_right _ _)
      (aligned_alloc_pow2_sym_ok hpl deps (Entails.trans (by sep_frame) hctx_u) hsym_aa (by sep_frame) hven_aa_malloc pa sa))
    (fun pa sa => posixMemalignUninitPow2_weaken_maxReq (Nat.min_le_right _ _)
      (posix_memalign_uninit_pow2_sym_ok hpl deps (Entails.trans (by sep_frame) hctx_u)
        hsym_aa (by sep_frame) hven_aa_malloc hsym_pm (by sep_frame) hven_pm pa sa))

@[simp] theorem mkMallocngAlignedIface_alignedAllocStackNeed {onExit : ProcessOutcome → Prop}
    {pl : LinkPlacement} {maxSingleReq : Nat} (m : MallocngIface onExit pl maxSingleReq)
    (hpl : MallocngPlacement pl) (deps : MallocngDepsIface onExit pl)
    {auxvPtr : BitVec 64} {pairs : List (BitVec 64 × BitVec 64)} {randPtr : BitVec 64}
    {rand16 : List (BitVec 8)} {secureByte : BitVec 8} (γ : GName)
    (hctx_m : m.Ctx ⊢ MallocngCodeRodataCtx pl deps.Ctx auxvPtr pairs randPtr rand16 secureByte)
    (hheap_m : m.Heap = MallocngHeap γ pl) (hblock_m : m.Block = MallocngBlock γ)
    (hsym_aa : pl.symAddr "aligned_alloc" = pl.atomAddr aligned_allocAtom.id)
    (hven_aa_malloc : pl.veneerAt aligned_allocAtom.id 0x60 = none)
    (hsym_pm : pl.symAddr "posix_memalign" = pl.atomAddr posix_memalignAtom.id)
    (hven_pm : pl.veneerAt posix_memalignAtom.id 0x24 = none) :
    (mkMallocngAlignedIface m hpl deps γ hctx_m hheap_m hblock_m hsym_aa hven_aa_malloc hsym_pm hven_pm).alignedAllocStackNeed =
      4912 := by unfold mkMallocngAlignedIface; rfl

@[simp] theorem mkMallocngAlignedIface_posixMemalignStackNeed {onExit : ProcessOutcome → Prop}
    {pl : LinkPlacement} {maxSingleReq : Nat} (m : MallocngIface onExit pl maxSingleReq)
    (hpl : MallocngPlacement pl) (deps : MallocngDepsIface onExit pl)
    {auxvPtr : BitVec 64} {pairs : List (BitVec 64 × BitVec 64)} {randPtr : BitVec 64}
    {rand16 : List (BitVec 8)} {secureByte : BitVec 8} (γ : GName)
    (hctx_m : m.Ctx ⊢ MallocngCodeRodataCtx pl deps.Ctx auxvPtr pairs randPtr rand16 secureByte)
    (hheap_m : m.Heap = MallocngHeap γ pl) (hblock_m : m.Block = MallocngBlock γ)
    (hsym_aa : pl.symAddr "aligned_alloc" = pl.atomAddr aligned_allocAtom.id)
    (hven_aa_malloc : pl.veneerAt aligned_allocAtom.id 0x60 = none)
    (hsym_pm : pl.symAddr "posix_memalign" = pl.atomAddr posix_memalignAtom.id)
    (hven_pm : pl.veneerAt posix_memalignAtom.id 0x24 = none) :
    (mkMallocngAlignedIface m hpl deps γ hctx_m hheap_m hblock_m hsym_aa hven_aa_malloc hsym_pm hven_pm).posixMemalignStackNeed =
      4944 := by unfold mkMallocngAlignedIface; rfl

@[simp] theorem mkMallocngUnitOomAlignedIface_base {onExit : ProcessOutcome → Prop}
    {pl : LinkPlacement} {maxSingleReq : Nat} (u : MallocngUnitOomIface onExit pl maxSingleReq)
    (hpl : MallocngPlacement pl) (deps : MallocngDepsIface onExit pl)
    {auxvPtr : BitVec 64} {pairs : List (BitVec 64 × BitVec 64)} {randPtr : BitVec 64}
    {rand16 : List (BitVec 8)} {secureByte : BitVec 8} (γ : GName)
    (hctx_u : u.Ctx ⊢ MallocngCodeRodataCtx pl deps.Ctx auxvPtr pairs randPtr rand16 secureByte)
    (hheap_open : ∀ pa' sa' : Nat, pa' ≤ 2 ^ 95 → u.Heap () ⊢ |==> (oomAllowed ∗ MallocngHeap γ pl pa' sa'))
    (hheap_enter : ∀ pa sa : Nat, 1 ≤ sa → (oomAllowed ∗ MallocngHeap γ pl pa sa) ⊢ u.Heap ())
    (hblock_intro : ∀ (ptr : BitVec 64) (req : Nat), ptr ≠ 0#64 → ptr.toNat % 16 = 0 →
      1 ≤ req → req ≤ maxSingleReq → ptr.toNat + req ≤ USER_VA_LIMIT → ptr.toNat + req ≤ 2 ^ 64 →
      MallocngBlock γ ptr req ⊢ u.Block ptr req)
    (hsym_aa : pl.symAddr "aligned_alloc" = pl.atomAddr aligned_allocAtom.id)
    (hven_aa_malloc : pl.veneerAt aligned_allocAtom.id 0x60 = none)
    (hsym_pm : pl.symAddr "posix_memalign" = pl.atomAddr posix_memalignAtom.id)
    (hven_pm : pl.veneerAt posix_memalignAtom.id 0x24 = none) :
    (mkMallocngUnitOomAlignedIface u hpl deps γ hctx_u hheap_open hheap_enter hblock_intro
      hsym_aa hven_aa_malloc hsym_pm hven_pm).base = u := by
  unfold mkMallocngUnitOomAlignedIface mkUnitOomAlignedIfaceCore; rfl

@[simp] theorem mkMallocngUnitOomAlignedIface_ctx {onExit : ProcessOutcome → Prop}
    {pl : LinkPlacement} {maxSingleReq : Nat} (u : MallocngUnitOomIface onExit pl maxSingleReq)
    (hpl : MallocngPlacement pl) (deps : MallocngDepsIface onExit pl)
    {auxvPtr : BitVec 64} {pairs : List (BitVec 64 × BitVec 64)} {randPtr : BitVec 64}
    {rand16 : List (BitVec 8)} {secureByte : BitVec 8} (γ : GName)
    (hctx_u : u.Ctx ⊢ MallocngCodeRodataCtx pl deps.Ctx auxvPtr pairs randPtr rand16 secureByte)
    (hheap_open : ∀ pa' sa' : Nat, pa' ≤ 2 ^ 95 → u.Heap () ⊢ |==> (oomAllowed ∗ MallocngHeap γ pl pa' sa'))
    (hheap_enter : ∀ pa sa : Nat, 1 ≤ sa → (oomAllowed ∗ MallocngHeap γ pl pa sa) ⊢ u.Heap ())
    (hblock_intro : ∀ (ptr : BitVec 64) (req : Nat), ptr ≠ 0#64 → ptr.toNat % 16 = 0 →
      1 ≤ req → req ≤ maxSingleReq → ptr.toNat + req ≤ USER_VA_LIMIT → ptr.toNat + req ≤ 2 ^ 64 →
      MallocngBlock γ ptr req ⊢ u.Block ptr req)
    (hsym_aa : pl.symAddr "aligned_alloc" = pl.atomAddr aligned_allocAtom.id)
    (hven_aa_malloc : pl.veneerAt aligned_allocAtom.id 0x60 = none)
    (hsym_pm : pl.symAddr "posix_memalign" = pl.atomAddr posix_memalignAtom.id)
    (hven_pm : pl.veneerAt posix_memalignAtom.id 0x24 = none) :
    (mkMallocngUnitOomAlignedIface u hpl deps γ hctx_u hheap_open hheap_enter hblock_intro
      hsym_aa hven_aa_malloc hsym_pm hven_pm).Ctx =
      (u.Ctx ∗ CodeAtomLoaded aligned_allocAtom pl ∗ CodeAtomLoaded posix_memalignAtom pl) := by
  unfold mkMallocngUnitOomAlignedIface mkUnitOomAlignedIfaceCore; rfl

@[simp] theorem mkMallocngUnitOomAlignedIface_alignedAllocStackNeed {onExit : ProcessOutcome → Prop}
    {pl : LinkPlacement} {maxSingleReq : Nat} (u : MallocngUnitOomIface onExit pl maxSingleReq)
    (hpl : MallocngPlacement pl) (deps : MallocngDepsIface onExit pl)
    {auxvPtr : BitVec 64} {pairs : List (BitVec 64 × BitVec 64)} {randPtr : BitVec 64}
    {rand16 : List (BitVec 8)} {secureByte : BitVec 8} (γ : GName)
    (hctx_u : u.Ctx ⊢ MallocngCodeRodataCtx pl deps.Ctx auxvPtr pairs randPtr rand16 secureByte)
    (hheap_open : ∀ pa' sa' : Nat, pa' ≤ 2 ^ 95 → u.Heap () ⊢ |==> (oomAllowed ∗ MallocngHeap γ pl pa' sa'))
    (hheap_enter : ∀ pa sa : Nat, 1 ≤ sa → (oomAllowed ∗ MallocngHeap γ pl pa sa) ⊢ u.Heap ())
    (hblock_intro : ∀ (ptr : BitVec 64) (req : Nat), ptr ≠ 0#64 → ptr.toNat % 16 = 0 →
      1 ≤ req → req ≤ maxSingleReq → ptr.toNat + req ≤ USER_VA_LIMIT → ptr.toNat + req ≤ 2 ^ 64 →
      MallocngBlock γ ptr req ⊢ u.Block ptr req)
    (hsym_aa : pl.symAddr "aligned_alloc" = pl.atomAddr aligned_allocAtom.id)
    (hven_aa_malloc : pl.veneerAt aligned_allocAtom.id 0x60 = none)
    (hsym_pm : pl.symAddr "posix_memalign" = pl.atomAddr posix_memalignAtom.id)
    (hven_pm : pl.veneerAt posix_memalignAtom.id 0x24 = none) :
    (mkMallocngUnitOomAlignedIface u hpl deps γ hctx_u hheap_open hheap_enter hblock_intro
      hsym_aa hven_aa_malloc hsym_pm hven_pm).alignedAllocStackNeed = 4912 := by
  unfold mkMallocngUnitOomAlignedIface mkUnitOomAlignedIfaceCore; rfl

@[simp] theorem mkMallocngUnitOomAlignedIface_posixMemalignStackNeed {onExit : ProcessOutcome → Prop}
    {pl : LinkPlacement} {maxSingleReq : Nat} (u : MallocngUnitOomIface onExit pl maxSingleReq)
    (hpl : MallocngPlacement pl) (deps : MallocngDepsIface onExit pl)
    {auxvPtr : BitVec 64} {pairs : List (BitVec 64 × BitVec 64)} {randPtr : BitVec 64}
    {rand16 : List (BitVec 8)} {secureByte : BitVec 8} (γ : GName)
    (hctx_u : u.Ctx ⊢ MallocngCodeRodataCtx pl deps.Ctx auxvPtr pairs randPtr rand16 secureByte)
    (hheap_open : ∀ pa' sa' : Nat, pa' ≤ 2 ^ 95 → u.Heap () ⊢ |==> (oomAllowed ∗ MallocngHeap γ pl pa' sa'))
    (hheap_enter : ∀ pa sa : Nat, 1 ≤ sa → (oomAllowed ∗ MallocngHeap γ pl pa sa) ⊢ u.Heap ())
    (hblock_intro : ∀ (ptr : BitVec 64) (req : Nat), ptr ≠ 0#64 → ptr.toNat % 16 = 0 →
      1 ≤ req → req ≤ maxSingleReq → ptr.toNat + req ≤ USER_VA_LIMIT → ptr.toNat + req ≤ 2 ^ 64 →
      MallocngBlock γ ptr req ⊢ u.Block ptr req)
    (hsym_aa : pl.symAddr "aligned_alloc" = pl.atomAddr aligned_allocAtom.id)
    (hven_aa_malloc : pl.veneerAt aligned_allocAtom.id 0x60 = none)
    (hsym_pm : pl.symAddr "posix_memalign" = pl.atomAddr posix_memalignAtom.id)
    (hven_pm : pl.veneerAt posix_memalignAtom.id 0x24 = none) :
    (mkMallocngUnitOomAlignedIface u hpl deps γ hctx_u hheap_open hheap_enter hblock_intro
      hsym_aa hven_aa_malloc hsym_pm hven_pm).posixMemalignStackNeed = 4944 := by
  unfold mkMallocngUnitOomAlignedIface mkUnitOomAlignedIfaceCore; rfl

end

end VerifiedLibraries.Mallocng
