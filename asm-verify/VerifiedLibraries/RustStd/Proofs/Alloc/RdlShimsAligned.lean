/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import ProofLib.Arm64
public import VerifiedLibraries.MuslRust.Proofs.Contracts
public import VerifiedLibraries.Mallocng.Proofs.AlignedIface
public import VerifiedLibraries.RustStd.Proofs.Alloc.RdlShims
public import VerifiedLibraries.RustStd.Proofs.Alloc.RdlAllocZeroed
public import VerifiedLibraries.RustStd.Proofs.Alloc.AlignedPoolOps
public import VerifiedLibraries.RustStd.Generated.RustStdAtoms
import ProofLib.Arm64.V5
import ProofLib.Arm64.Sep.Tactics
import VerifiedLibraries.Mallocng.Proofs.ReallocBase
import VerifiedLibraries.RustStd.Proofs.CcTable
import VerifiedLibraries.RustStd.Proofs.Alloc.RdlShimsAlignedV4
import VerifiedLibraries.RustStd.Generated.Alloc.RdlShimsAlignedV4

/-!
# Generalized Power-of-Two Aligned Default Allocator Shims (`RdlShimsAligned`)

Extends `RdlShims` to arbitrary power-of-two alignments (`IsPow2Align align`, covering both the
`align ≤ 16 ∧ align ≤ req` fast path and the `posix_memalign` slow path) over
`MallocngAlignedIface` and `MallocngUnitOomAlignedIface`:
1. `rdlAllocAlignedSpec`, `rdlReallocAlignedSpec`, `alignedPhysUpper`, `toMallocngAlignedIface`;
2. `rdl_alloc_aligned_{atom,sym}_ok` and `rdl_realloc_aligned_{atom,sym}_ok`;
3. `AlignedRawVecPoolOps.ofMallocngAligned` (`B = Nat × Nat`) and
   `AlignedRawVecPoolOps.ofMallocngUnitOomAligned` (`B = Unit`, `.oomAllowed`).
-/

set_option autoImplicit false

namespace VerifiedLibraries.RustStd

open Arm64 Arm64.Process AtomSep AtomSep.ObjLink
open VerifiedLibraries.Mallocng VerifiedLibraries.MuslRust

/-! ## 1. Budget Upper Bound, `Unit`-OOM Projection, & Aligned Shim Contracts -/

public section

/-- Alignment-independent physical-memory upper bound per allocation/reallocation (`1,081,344` B on
    the slotted range `< MMAP_THRESHOLD`, matching `Pure.mallocPhysCost` above `MMAP_THRESHOLD`). -/
@[expose] def alignedPhysUpper (req : Nat) : Nat :=
  if req < Mallocng.Pure.MMAP_THRESHOLD then 1081344 else Mallocng.Pure.mallocPhysCost req

/-- Project `MallocngUnitOomAlignedIface` to a budget-invariant `MallocngAlignedIface` whose
    `base.Heap pa sa = ua.base.Heap ()` ignores `(pa, sa)`. -/
@[expose] def toMallocngAlignedIface {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {maxSingleReq : Nat} (ua : MallocngUnitOomAlignedIface onExit pl maxSingleReq) :
    MallocngAlignedIface onExit pl maxSingleReq where
  base := ua.base.toMallocngIface; Ctx := ua.Ctx; isPers := ua.isPers
  ctx_to_base := by rw [MallocngUnitOomIface.toMallocngIface_ctx]; exact ua.ctx_to_base
  alignedAllocStackNeed := ua.alignedAllocStackNeed; posixMemalignStackNeed := ua.posixMemalignStackNeed
  alignedAllocStackNeed_le := ua.alignedAllocStackNeed_le; posixMemalignStackNeed_le := ua.posixMemalignStackNeed_le
  aligned_alloc_ok := fun _ _ =>
    AbiCallOk.conseq (spec := alignedAllocPow2UnitSpec (ua.base.Heap ()) ua.base.Block ua.alignedAllocStackNeed (Nat.min maxSingleReq (Mallocng.Pure.MMAP_THRESHOLD - 1))) (Nat.le_refl _)
      (fun _ => by dsimp only [alignedAllocPow2NonOomSpec, alignedAllocPow2UnitSpec]; rw [MallocngUnitOomIface.toMallocngIface_heap]; exact pure_sepConj_elim_left fun ⟨h1, h2, h3, _, _⟩ => pure_sepConj_intro_left ⟨h1, h2, h3⟩ Entails.rfl)
      (fun _ _ => by dsimp only [alignedAllocPow2NonOomSpec, alignedAllocPow2UnitSpec]; rw [MallocngUnitOomIface.toMallocngIface_heap, MallocngUnitOomIface.toMallocngIface_block]; exact Entails.rfl) ua.aligned_alloc_ok
  posix_memalign_uninit_ok := fun _ _ =>
    AbiCallOk.conseq (spec := posixMemalignUninitPow2UnitSpec (ua.base.Heap ()) ua.base.Block ua.posixMemalignStackNeed (Nat.min maxSingleReq (Mallocng.Pure.MMAP_THRESHOLD - 1))) (Nat.le_refl _)
      (fun _ => by dsimp only [posixMemalignUninitPow2NonOomSpec, posixMemalignUninitPow2UnitSpec]; rw [MallocngUnitOomIface.toMallocngIface_heap]; exact pure_sepConj_elim_left fun ⟨h1, h2, h3, h4, h5, h6, _, _⟩ => pure_sepConj_intro_left ⟨h1, h2, h3, h4, h5, h6⟩ Entails.rfl)
      (fun _ _ => by dsimp only [posixMemalignUninitPow2NonOomSpec, posixMemalignUninitPow2UnitSpec]; rw [MallocngUnitOomIface.toMallocngIface_heap, MallocngUnitOomIface.toMallocngIface_block]; exact Entails.rfl) ua.posix_memalign_uninit_ok
  posix_memalign_ok := fun oldVal _ _ =>
    AbiCallOk.conseq (spec := posixMemalignPow2UnitSpec (ua.base.Heap ()) ua.base.Block oldVal ua.posixMemalignStackNeed (Nat.min maxSingleReq (Mallocng.Pure.MMAP_THRESHOLD - 1))) (Nat.le_refl _)
      (fun _ => by dsimp only [posixMemalignPow2NonOomSpec, posixMemalignPow2UnitSpec]; rw [MallocngUnitOomIface.toMallocngIface_heap]; exact pure_sepConj_elim_left fun ⟨h1, h2, h3, h4, h5, h6, _, _⟩ => pure_sepConj_intro_left ⟨h1, h2, h3, h4, h5, h6⟩ Entails.rfl)
      (fun _ _ => by dsimp only [posixMemalignPow2NonOomSpec, posixMemalignPow2UnitSpec, posixMemalignUninitPow2NonOomSpec, posixMemalignUninitPow2UnitSpec]; rw [MallocngUnitOomIface.toMallocngIface_heap, MallocngUnitOomIface.toMallocngIface_block]; exact Entails.rfl) (ua.posix_memalign_ok oldVal)

/-- Non-OOM contract for `__rdl_alloc(size, align)` supporting arbitrary `IsPow2Align align`. -/
@[expose] def rdlAllocAlignedSpec (heap : Nat → Nat → SepProp) (block : BitVec 64 → Nat → SepProp)
    (physAvail slotsAvail : Nat) (stackNeed : Nat := 0) (maxReq : Nat := Mallocng.Pure.MAX_MALLOC_REQ) : AbiSpec where
  stackNeed := stackNeed
  pre := fun rb =>
    let req := rb.x0.toNat; let align := rb.x1.toNat; let effReq := alignedAllocEffReq align req
    ⌜1 ≤ req ∧ IsPow2Align align ∧ (align ≤ 16 → req ≤ maxReq) ∧
      (16 < align → effReq ≤ Nat.min maxReq (Mallocng.Pure.MMAP_THRESHOLD - 1)) ∧
      Mallocng.Pure.mallocPhysCost effReq ≤ physAvail ∧ Mallocng.Pure.mallocSlotsCost effReq ≤ slotsAvail⌝ ∗
    heap physAvail slotsAvail
  post := fun rb rb' =>
    let req := rb.x0.toNat; let align := rb.x1.toNat; let effReq := alignedAllocEffReq align req; let ptr := rb'.x0
    ⌜ptr ≠ 0#64 ∧ ptr.toNat % 16 = 0 ∧ ptr.toNat % align = 0 ∧ ptr.toNat + req ≤ USER_VA_LIMIT ∧ ptr.toNat + req ≤ 2 ^ 64⌝ ∗
    ptsToUninit ptr req ∗ block ptr req ∗
    heap (physAvail - Mallocng.Pure.mallocPhysCost effReq) (slotsAvail - Mallocng.Pure.mallocSlotsCost effReq)
#derive_abi_frames rdlAllocAlignedSpec

/-- Non-OOM growth contract for `__rdl_realloc(ptr, old_size, align, new_size)` supporting arbitrary `IsPow2Align align`. -/
@[expose] def rdlReallocAlignedSpec (heap : Nat → Nat → SepProp) (block : BitVec 64 → Nat → SepProp)
    (ptr : BitVec 64) (bs : List (BitVec 8)) (oldReq physAvail slotsAvail : Nat) (stackNeed : Nat := 0)
    (maxReq : Nat := Mallocng.Pure.MAX_MALLOC_REQ) : AbiSpec where
  stackNeed := stackNeed
  pre := fun rb =>
    let align := rb.x2.toNat; let newReq := rb.x3.toNat; let effReq := alignedAllocEffReq align newReq
    ⌜rb.x0 = ptr ∧ rb.x1.toNat = oldReq ∧ ptr ≠ 0#64 ∧ IsPow2Align align ∧ bs.length ≤ oldReq ∧ 1 ≤ oldReq ∧
      oldReq ≤ newReq ∧ (align ≤ 16 → newReq ≤ maxReq) ∧
      (16 < align → effReq ≤ Nat.min maxReq (Mallocng.Pure.MMAP_THRESHOLD - 1)) ∧
      Mallocng.Pure.reallocPhysCost effReq ≤ physAvail ∧ Mallocng.Pure.reallocSlotsCost effReq ≤ slotsAvail⌝ ∗
    ptsTo ptr .full bs ∗ ptsToUninit (ptr + BitVec.ofNat 64 bs.length) (oldReq - bs.length) ∗
    block ptr oldReq ∗ heap physAvail slotsAvail
  post := fun rb rb' =>
    let align := rb.x2.toNat; let newReq := rb.x3.toNat; let effReq := alignedAllocEffReq align newReq; let newPtr := rb'.x0
    ⌜newPtr ≠ 0#64 ∧ newPtr.toNat % 16 = 0 ∧ newPtr.toNat % align = 0 ∧
      newPtr.toNat + newReq ≤ USER_VA_LIMIT ∧ newPtr.toNat + newReq ≤ 2 ^ 64⌝ ∗
    ptsTo newPtr .full bs ∗ ptsToUninit (newPtr + BitVec.ofNat 64 bs.length) (newReq - bs.length) ∗
    block newPtr newReq ∗
    heap (physAvail - Mallocng.Pure.reallocPhysCost effReq + Mallocng.Pure.freePhysRefund oldReq)
      (slotsAvail - Mallocng.Pure.reallocSlotsCost effReq)
#derive_abi_frames rdlReallocAlignedSpec

end

/-! ## 2. Budget Helpers, ABI Combinators, & Slow-Path V5 Proofs -/

private theorem pers_pair {ctx A B : SepProp} [SepPersistent ctx] (hA : ctx ⊢ A) (hB : ctx ⊢ B) : ctx ⊢ A ∗ B := by
  conv => lhs; rw [pers_dup ctx]
  exact sepConj_mono hA hB

private theorem abi_assert_pure {onExit : ProcessOutcome → Prop} {pc : BitVec 64} {ctx D : SepProp}
    {rb : MachineRegs} {sn : Nat} {P Q : Prop} {post : BitVec 64 → SepProp} (hp : P → Q)
    (h : Q → Reaches onExit pc (ctx ∗ regsOwn rb ∗ StackBelow rb.sp sn ∗ ⌜P⌝ ∗ D) post) :
    Reaches onExit pc (ctx ∗ regsOwn rb ∗ StackBelow rb.sp sn ∗ ⌜P⌝ ∗ D) post :=
  Reaches.assert_pure (Entails.trans (sepConj_elim_right _ _) (Entails.trans (sepConj_elim_right _ _)
    (Entails.trans (sepConj_elim_right _ _) (pure_sepConj_elim_left fun hP => Entails.trans (affine_elim _) (pure_intro (hp hP)))))) h

private theorem reaches_abi_conseq {onExit : ProcessOutcome → Prop} {pc : BitVec 64} {ctx pre1 pre2 : SepProp}
    {rb : MachineRegs} {sn : Nat} {post1 post2 : MachineRegs → SepProp}
    (hpre : pre2 ⊢ pre1) (hpost : ∀ rb', post1 rb' ⊢ post2 rb')
    (h : Reaches onExit pc (ctx ∗ regsOwn rb ∗ StackBelow rb.sp sn ∗ pre1)
      (fun pc' => ⌜pc' = rb.x30⌝ ∗ ∃ₛ rb', ⌜CalleeSavedPreservedFor .sysv rb rb'⌝ ∗ regsOwn rb' ∗ StackBelow rb.sp sn ∗ post1 rb')) :
    Reaches onExit pc (ctx ∗ regsOwn rb ∗ StackBelow rb.sp sn ∗ pre2)
      (fun pc' => ⌜pc' = rb.x30⌝ ∗ ∃ₛ rb', ⌜CalleeSavedPreservedFor .sysv rb rb'⌝ ∗ regsOwn rb' ∗ StackBelow rb.sp sn ∗ post2 rb') :=
  Reaches.conseq (sepConj_mono_right _ (sepConj_mono_right _ (sepConj_mono_right _ hpre)))
    (fun _ => sepConj_mono_right _ (sepExists_mono fun rb' => sepConj_mono_right _ (sepConj_mono_right _ (sepConj_mono_right _ (hpost rb'))))) h

private theorem mallocPhysCost_effReq_le_upper {align req maxReq : Nat}
    (hgt16 : 16 < align → alignedAllocEffReq align req ≤ Nat.min maxReq (Mallocng.Pure.MMAP_THRESHOLD - 1)) :
    Mallocng.Pure.mallocPhysCost (alignedAllocEffReq align req) ≤ alignedPhysUpper req := by
  by_cases h16 : align ≤ 16
  · rw [alignedAllocEffReq_of_le16 h16]; unfold alignedPhysUpper Mallocng.Pure.mallocPhysCost
    split; · exact Nat.min_le_left _ _
    · exact Nat.le_refl _
  · obtain ⟨h1, h2⟩ := AllocV4.effReq_lt_mmap_of_gt16 hgt16 h16
    unfold alignedPhysUpper Mallocng.Pure.mallocPhysCost; simp only [h1, h2, ↓reduceIte]; exact Nat.min_le_left _ _

private theorem mallocSlotsCost_effReq_eq {align req maxReq : Nat}
    (hgt16 : 16 < align → alignedAllocEffReq align req ≤ Nat.min maxReq (Mallocng.Pure.MMAP_THRESHOLD - 1)) :
    Mallocng.Pure.mallocSlotsCost (alignedAllocEffReq align req) = Mallocng.Pure.mallocSlotsCost req := by
  by_cases h16 : align ≤ 16
  · rw [alignedAllocEffReq_of_le16 h16]
  · obtain ⟨h1, h2⟩ := AllocV4.effReq_lt_mmap_of_gt16 hgt16 h16; simp [Mallocng.Pure.mallocSlotsCost, h1, h2]

private def mkPmExtCallee {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx] {maxSingleReq : Nat}
    (ma : MallocngAlignedIface onExit pl maxSingleReq) (physAvail slotsAvail : Nat) (hctx_ma : ctx ⊢ ma.Ctx) :
    ProofLib.Arm64.V5.Arm64ExtCallee onExit ctx rustStdCallConvTable .sysv :=
  ProofLib.Arm64.V5.Arm64ExtCallee.ofAbiCallOk 0 16 3 1 (pl.symAddr "posix_memalign")
    (fun args => match args with
      | [memptr, alignBv, reqBv] =>
          let eff := alignedAllocEffReq alignBv.toNat reqBv.toNat
          ⌜IsPow2Align alignBv.toNat ∧ 8 ≤ alignBv.toNat ∧ memptr ≠ 0#64 ∧ memptr.toNat + 8 ≤ USER_VA_LIMIT ∧
            1 ≤ reqBv.toNat ∧ eff ≤ Nat.min maxSingleReq (Mallocng.Pure.MMAP_THRESHOLD - 1) ∧
            Mallocng.Pure.mallocPhysCost eff ≤ physAvail ∧ Mallocng.Pure.mallocSlotsCost eff ≤ slotsAvail⌝ ∗
          ptsToU64 memptr .full 0#64 ∗ ma.base.Heap physAvail slotsAvail
      | _ => ⌜False⌝)
    (fun args rets => match args, rets with
      | [memptr, alignBv, reqBv], [rv] =>
          let eff := alignedAllocEffReq alignBv.toNat reqBv.toNat
          ⌜rv = 0#64⌝ ∗ ∃ₛ (ptr : BitVec 64),
            ⌜ptr ≠ 0#64 ∧ ptr.toNat % 16 = 0 ∧ ptr.toNat % alignBv.toNat = 0 ∧
              ptr.toNat + reqBv.toNat ≤ USER_VA_LIMIT ∧ ptr.toNat + reqBv.toNat ≤ 2 ^ 64⌝ ∗
            ptsToU64 memptr .full ptr ∗ ptsToUninit ptr reqBv.toNat ∗ ma.base.Block ptr reqBv.toNat ∗
            ma.base.Heap (physAvail - Mallocng.Pure.mallocPhysCost eff) (slotsAvail - Mallocng.Pure.mallocSlotsCost eff)
      | _, _ => ⌜False⌝)
    (fun _ => Entails.rfl) (fun _ _ => Entails.rfl) (ma.posix_memalign_ok_in_ctx hctx_ma 0#64 physAvail slotsAvail)

private def rdlAllocSlowSpec (heap : Nat → Nat → SepProp) (block : BitVec 64 → Nat → SepProp)
    (physAvail slotsAvail stackNeed maxReq : Nat) : AbiSpec where
  stackNeed := stackNeed
  pre := fun rb => ⌜¬ (rb.x1.toNat ≤ 16 ∧ rb.x1.toNat ≤ rb.x0.toNat)⌝ ∗
    (rdlAllocAlignedSpec heap block physAvail slotsAvail stackNeed maxReq).pre rb
  post := (rdlAllocAlignedSpec heap block physAvail slotsAvail stackNeed maxReq).post

private theorem rdl_alloc_slow_atom_ok {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx] {maxSingleReq : Nat}
    (ma : MallocngAlignedIface onExit pl maxSingleReq) (physAvail slotsAvail : Nat)
    (hctx_ma : ctx ⊢ ma.Ctx) (hcode : ctx ⊢ CodeAtomLoaded rNvCs1njKG4L9aB3_7_rustc11_rdl_allocAtom pl)
    (hven3c : pl.veneerAt rNvCs1njKG4L9aB3_7_rustc11_rdl_allocAtom.id 0x3c = none) :
    AbiCallOk onExit (pl.atomAddr rNvCs1njKG4L9aB3_7_rustc11_rdl_allocAtom.id) ctx
      (rdlAllocSlowSpec ma.base.Heap ma.base.Block physAvail slotsAvail (32 + ma.posixMemalignStackNeed) maxSingleReq) := by
  open ProofLib.V4 ProofLib.Arm64.V4 ProofLib.Arm64.V5 VerifiedLibraries.RustStd.AllocV4 in
  let maxPm := Nat.min maxSingleReq (Mallocng.Pure.MMAP_THRESHOLD - 1)
  refine abiCallOk_of_midFn_ext 10 11 2 1 rdlAllocSlow_l2
    [mkPmExtCallee ma physAvail slotsAvail hctx_ma] (32 + ma.posixMemalignStackNeed)
    (fun args => match args with
      | [reqBv, alignBv] => let eff := alignedAllocEffReq alignBv.toNat reqBv.toNat
          ⌜¬ (alignBv.toNat ≤ 16 ∧ alignBv.toNat ≤ reqBv.toNat) ∧ 1 ≤ reqBv.toNat ∧ IsPow2Align alignBv.toNat ∧
            (alignBv.toNat ≤ 16 → reqBv.toNat ≤ maxSingleReq) ∧ (16 < alignBv.toNat → eff ≤ maxPm) ∧
            Mallocng.Pure.mallocPhysCost eff ≤ physAvail ∧ Mallocng.Pure.mallocSlotsCost eff ≤ slotsAvail⌝ ∗ ma.base.Heap physAvail slotsAvail
      | _ => ⌜False⌝)
    (fun args rets => match args, rets with
      | [reqBv, alignBv], [ptr] => let eff := alignedAllocEffReq alignBv.toNat reqBv.toNat
          ⌜ptr ≠ 0#64 ∧ ptr.toNat % 16 = 0 ∧ ptr.toNat % alignBv.toNat = 0 ∧ ptr.toNat + reqBv.toNat ≤ USER_VA_LIMIT ∧ ptr.toNat + reqBv.toNat ≤ 2 ^ 64⌝ ∗
          ptsToUninit ptr reqBv.toNat ∗ ma.base.Block ptr reqBv.toNat ∗
          ma.base.Heap (physAvail - Mallocng.Pure.mallocPhysCost eff) (slotsAvail - Mallocng.Pure.mallocSlotsCost eff)
      | _, _ => ⌜False⌝)
    (fun _ => by dsimp only [rdlAllocSlowSpec, rdlAllocAlignedSpec, aapcs64GprVals, maxPm]; exact pure_sepConj_elim_left fun h0 => pure_sepConj_elim_left fun ⟨h1, h2, h3, h4, h5, h6⟩ => pure_sepConj_intro_left ⟨h0, h1, h2, h3, h4, h5, h6⟩ Entails.rfl)
    (fun _ _ => Entails.rfl)
    (fun _ _ _ _ hEnv => rdlAllocSlow_lower_l2 ma.posixMemalignStackNeed hcode hven3c fun sp hc => by
      simpa [mkPmExtCallee, Arm64ExtCallee.ofAbiCallOk, Arm64ExtCallee.symAddrOf, Arm64ExtCallee.stackOf, posixMemalignPow2NonOomSpec] using hEnv 0 16 cc3_1 _ sp (by decide) (callConvToCallSig?_cc3_1 _ .sysv) hc)
    (fun xs hLen => by
      match xs with
      | [reqBv, alignBv] =>
          prog_inline; intro ab hLay; obtain ⟨sp0, hsp0, rfl⟩ := hLay
          have hab0_nz : frameChunksAb sp0 32 rdlAllocSlow_chunks 0 ≠ 0#64 := by
            have h24 : (BitVec.ofInt 64 (-24)).toNat = 2 ^ 64 - 24 := by decide
            intro h0; have hm := congrArg BitVec.toNat h0; change (sp0 + BitVec.ofInt 64 (-24)).toNat = 0 at hm; rw [BitVec.toNat_add, h24] at hm; omega
          refine Entails.trans (sepConj_mono_left _ (sepConj_elim_right _ _)) ?_
          rw [show ProofLib.Core.V5.midAllocaRes AtomSep.IPM.instIpmLogicAtomSep rdlAllocSlow_l2.allocas (frameChunksAb sp0 32 rdlAllocSlow_chunks) =
            (⌜(frameChunksAb sp0 32 rdlAllocSlow_chunks 0).toNat + 8 ≤ 2 ^ 64⌝ ∗ ptsToUninit (frameChunksAb sp0 32 rdlAllocSlow_chunks 0) 8 ∗ emp) from rfl]
          dsimp only []; rw [sepConj_assoc]
          refine pure_sepConj_elim_left fun ⟨hslow, hreq1, hpow, hle16, hgt16, hphys, hslots⟩ => ?_
          refine Entails.trans (by sep_perm : _ ⊢ ⌜(frameChunksAb sp0 32 rdlAllocSlow_chunks 0).toNat + 8 ≤ 2 ^ 64⌝ ∗
            ptsToUninit (frameChunksAb sp0 32 rdlAllocSlow_chunks 0) 8 ∗ ma.base.Heap physAvail slotsAvail) ?_
          refine pure_sepConj_elim_left fun _ => Entails.trans (sepConj_mono_left _ (assert_pure_left (ptsToUninit_va_bound (by decide : 0 < 8)))) ?_
          rw [sepConj_assoc]; refine pure_sepConj_elim_left fun hab0_va => ?_
          let align' := if (8#64 : BitVec 64).ult alignBv then alignBv else 8#64
          have halign'_eq := max8_eq_ite_ult alignBv; have hpow' : IsPow2Align align'.toNat := halign'_eq ▸ isPow2Align_max8 hpow
          have h8' : 8 ≤ align'.toNat := halign'_eq ▸ Nat.le_max_right _ _
          have heff' : alignedAllocEffReq align'.toNat reqBv.toNat = alignedAllocEffReq alignBv.toNat reqBv.toNat := halign'_eq ▸ alignedAllocEffReq_max8 _ _
          have heff_le := heff' ▸ effReq_le_min_of_slow hle16 hgt16 hslow
          prog_steps_block; prog_branch; rotate_left 1; rename_i h16f; prog_steps_block; prog_branch; rotate_left 1
          · rename_i hreqf; exfalso; simp only [BitVec.ult, BitVec.toNat_ofNat, Nat.reducePow, Nat.reduceMod, decide_eq_true_eq] at h16f hreqf; omega
          all_goals
            prog_steps_block; change (ptsToU64 _ .full 0#64 ∗ _) ⊢ _
            refine wpProgOps_call_ext_gpr1 (xs := [frameChunksAb sp0 32 rdlAllocSlow_chunks 0, align', reqBv]) (F := emp)
              (by decide) (Or.inl ⟨rfl, rfl, rfl⟩) rfl rfl ?_ fun rv => ?_
            · exact Entails.trans (by sep_perm) (sepConj_mono_left _ (pure_sepConj_intro_left ⟨hpow', h8', hab0_nz, hab0_va, hreq1, heff_le, heff' ▸ hphys, heff' ▸ hslots⟩ Entails.rfl))
            refine Entails.trans (sepConj_elim_left _ _) (pure_sepConj_elim_left fun hrv0 =>
              sepExists_elim fun ptr => pure_sepConj_elim_left fun ⟨hnz, h16, hal', hva, h64⟩ => ?_)
            have hal := mod_eq_zero_of_pow2_le hpow hpow' (halign'_eq ▸ Nat.le_max_left _ _) hal'
            rw [hrv0, heff']; prog_steps_block; prog_reclaim
            exact pure_sepConj_intro_left ⟨hnz, h16, hal, hva, h64⟩ (by sep_perm))
    (hNodup := by dsimp only [List.map, mkPmExtCallee, Arm64ExtCallee.ofAbiCallOk]; decide)
    (hSelfNotIn := by dsimp only [List.map, mkPmExtCallee, Arm64ExtCallee.ofAbiCallOk]; decide)

private def rdlReallocSlowAtSpec (heap : Nat → Nat → SepProp) (block : BitVec 64 → Nat → SepProp)
    (ptr : BitVec 64) (bs : List (BitVec 8)) (oldReq effFixed physAvail slotsAvail stackNeed maxReq : Nat) : AbiSpec where
  stackNeed := stackNeed
  pre := fun rb => ⌜¬ (rb.x2.toNat ≤ 16 ∧ rb.x2.toNat ≤ rb.x3.toNat) ∧ alignedAllocEffReq rb.x2.toNat rb.x3.toNat = effFixed⌝ ∗
    (rdlReallocAlignedSpec heap block ptr bs oldReq physAvail slotsAvail stackNeed maxReq).pre rb
  post := (rdlReallocAlignedSpec heap block ptr bs oldReq physAvail slotsAvail stackNeed maxReq).post

private theorem rdl_realloc_slow_at_atom_ok {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx] {maxSingleReq : Nat}
    (ma : MallocngAlignedIface onExit pl maxSingleReq) (oldPtr : BitVec 64) (bs : List (BitVec 8))
    (oldReq effFixed physAvail slotsAvail : Nat) (hctx_ma : ctx ⊢ ma.Ctx)
    (hcode : ctx ⊢ CodeAtomLoaded rNvCs1njKG4L9aB3_7_rustc13_rdl_reallocAtom pl)
    (hven60 : pl.veneerAt rNvCs1njKG4L9aB3_7_rustc13_rdl_reallocAtom.id 0x60 = none)
    (hven88 : pl.veneerAt rNvCs1njKG4L9aB3_7_rustc13_rdl_reallocAtom.id 0x88 = none) (hven90 : pl.veneerAt rNvCs1njKG4L9aB3_7_rustc13_rdl_reallocAtom.id 0x90 = none)
    (hmemcpy : ∀ srcBs : List (BitVec 8), AbiCallOk onExit (pl.symAddr "memcpy") ctx (memcpyUninitSpec .full srcBs)) :
    AbiCallOk onExit (pl.atomAddr rNvCs1njKG4L9aB3_7_rustc13_rdl_reallocAtom.id) ctx
      (rdlReallocSlowAtSpec ma.base.Heap ma.base.Block oldPtr bs oldReq effFixed physAvail slotsAvail
        (64 + Nat.max ma.posixMemalignStackNeed ma.base.freeStackNeed) maxSingleReq) := by
  open ProofLib.V4 ProofLib.Arm64.V4 ProofLib.Arm64.V5 VerifiedLibraries.RustStd.AllocV4 in
  let maxPm := Nat.min maxSingleReq (Mallocng.Pure.MMAP_THRESHOLD - 1)
  let memcpyCallee : Arm64ExtCallee onExit ctx rustStdCallConvTable .sysv :=
    Arm64ExtCallee.ofAbiCallOk 1 16 3 1 (pl.symAddr "memcpy")
      (fun args => match args with
        | [dst, src, n] => ⌜bs.length ≤ oldReq ∧ n.toNat = oldReq ∧ dst.toNat + oldReq ≤ 2 ^ 64 ∧ src.toNat + oldReq ≤ 2 ^ 64⌝ ∗
            ptsToUninit dst oldReq ∗ ptsTo src .full bs ∗ ptsToUninit (src + BitVec.ofNat 64 bs.length) (oldReq - bs.length)
        | _ => ⌜False⌝)
      (fun args rets => match args, rets with
        | [dst, src, _], [rv] => ⌜rv = dst⌝ ∗ ptsTo dst .full bs ∗ ptsToUninit (dst + BitVec.ofNat 64 bs.length) (oldReq - bs.length) ∗
            ptsTo src .full bs ∗ ptsToUninit (src + BitVec.ofNat 64 bs.length) (oldReq - bs.length)
        | _, _ => ⌜False⌝)
      (fun _ => Entails.rfl) (fun _ _ => Entails.rfl) (memcpyVecPrefix_of_uninit_ok hmemcpy bs oldReq)
  let freeCallee : Arm64ExtCallee onExit ctx rustStdCallConvTable .sysv :=
    Arm64ExtCallee.ofAbiCallOk 2 5 1 0 (pl.symAddr "free")
      (fun args => match args with
        | [p] => ⌜p = oldPtr ∧ oldPtr ≠ 0#64⌝ ∗ ptsToUninit oldPtr oldReq ∗ ma.base.Block oldPtr oldReq ∗
            ma.base.Heap (physAvail - Mallocng.Pure.mallocPhysCost effFixed) (slotsAvail - Mallocng.Pure.mallocSlotsCost effFixed)
        | _ => ⌜False⌝)
      (fun _ rets => match rets with
        | [] => ma.base.Heap (physAvail - Mallocng.Pure.mallocPhysCost effFixed + Mallocng.Pure.freePhysRefund oldReq) (slotsAvail - Mallocng.Pure.mallocSlotsCost effFixed)
        | _ => ⌜False⌝)
      (fun _ => Entails.rfl) (fun _ _ => Entails.rfl)
      (ma.base.free_block_ok_in_ctx (Entails.trans hctx_ma ma.ctx_to_base) oldPtr oldReq
        (physAvail - Mallocng.Pure.mallocPhysCost effFixed) (slotsAvail - Mallocng.Pure.mallocSlotsCost effFixed))
  have hStackEq : 64 + Nat.max ma.posixMemalignStackNeed (Nat.max 0 ma.base.freeStackNeed) = 64 + Nat.max ma.posixMemalignStackNeed ma.base.freeStackNeed := by simp
  refine abiCallOk_of_midFn_ext 10 21 4 1 rdlReallocSlow_l2 [mkPmExtCallee ma physAvail slotsAvail hctx_ma, memcpyCallee, freeCallee]
    (64 + Nat.max ma.posixMemalignStackNeed ma.base.freeStackNeed)
    (fun args => match args with
      | [ptrBv, oldReqBv, alignBv, newReqBv] => let eff := alignedAllocEffReq alignBv.toNat newReqBv.toNat
          ⌜¬ (alignBv.toNat ≤ 16 ∧ alignBv.toNat ≤ newReqBv.toNat) ∧ eff = effFixed ∧ ptrBv = oldPtr ∧ oldReqBv.toNat = oldReq ∧ oldPtr ≠ 0#64 ∧
            IsPow2Align alignBv.toNat ∧ bs.length ≤ oldReq ∧ 1 ≤ oldReq ∧ oldReq ≤ newReqBv.toNat ∧ (alignBv.toNat ≤ 16 → newReqBv.toNat ≤ maxSingleReq) ∧
            (16 < alignBv.toNat → eff ≤ maxPm) ∧ Mallocng.Pure.reallocPhysCost eff ≤ physAvail ∧ Mallocng.Pure.reallocSlotsCost eff ≤ slotsAvail⌝ ∗
          ptsTo oldPtr .full bs ∗ ptsToUninit (oldPtr + BitVec.ofNat 64 bs.length) (oldReq - bs.length) ∗ ma.base.Block oldPtr oldReq ∗ ma.base.Heap physAvail slotsAvail
      | _ => ⌜False⌝)
    (fun args rets => match args, rets with
      | [_, _, alignBv, newReqBv], [newPtr] => let eff := alignedAllocEffReq alignBv.toNat newReqBv.toNat
          ⌜newPtr ≠ 0#64 ∧ newPtr.toNat % 16 = 0 ∧ newPtr.toNat % alignBv.toNat = 0 ∧ newPtr.toNat + newReqBv.toNat ≤ USER_VA_LIMIT ∧ newPtr.toNat + newReqBv.toNat ≤ 2 ^ 64⌝ ∗
          ptsTo newPtr .full bs ∗ ptsToUninit (newPtr + BitVec.ofNat 64 bs.length) (newReqBv.toNat - bs.length) ∗ ma.base.Block newPtr newReqBv.toNat ∗
          ma.base.Heap (physAvail - Mallocng.Pure.reallocPhysCost eff + Mallocng.Pure.freePhysRefund oldReq) (slotsAvail - Mallocng.Pure.reallocSlotsCost eff)
      | _, _ => ⌜False⌝)
    (fun _ => by dsimp only [rdlReallocSlowAtSpec, rdlReallocAlignedSpec, aapcs64GprVals, maxPm]; exact pure_sepConj_elim_left fun ⟨h0, h1⟩ => pure_sepConj_elim_left fun ⟨h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12⟩ => pure_sepConj_intro_left ⟨h0, h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12⟩ Entails.rfl)
    (fun _ _ => Entails.rfl)
    (fun _ _ _ _ hEnv => by
      rw [← hStackEq]
      exact rdlReallocSlow_lower_l2 ma.posixMemalignStackNeed 0 ma.base.freeStackNeed hcode hven60 hven88 hven90
        (fun sp hc => by simpa [mkPmExtCallee, memcpyCallee, freeCallee, Arm64ExtCallee.ofAbiCallOk, Arm64ExtCallee.symAddrOf, Arm64ExtCallee.stackOf, posixMemalignPow2NonOomSpec] using hEnv 0 16 cc3_1 _ sp (by decide) (callConvToCallSig?_cc3_1 _ .sysv) hc)
        (fun sp hc => by simpa [mkPmExtCallee, memcpyCallee, freeCallee, Arm64ExtCallee.ofAbiCallOk, Arm64ExtCallee.symAddrOf, Arm64ExtCallee.stackOf, memcpyVecPrefixSpec] using hEnv 1 16 cc3_1 _ sp (by decide) (callConvToCallSig?_cc3_1 _ .sysv) hc)
        (fun sp hc => by simpa [mkPmExtCallee, memcpyCallee, freeCallee, Arm64ExtCallee.ofAbiCallOk, Arm64ExtCallee.symAddrOf, Arm64ExtCallee.stackOf, freeBlockBudgetSpec] using hEnv 2 5 cc1_0 _ sp (by decide) (callConvToCallSig?_cc1_0 _ .sysv) hc))
    (fun xs hLen => by
      match xs with
      | [ptrBv, oldReqBv, alignBv, newReqBv] =>
          prog_inline; intro ab hLay; obtain ⟨sp0, hsp0, rfl⟩ := hLay
          have hab0_nz : frameChunksAb sp0 64 rdlReallocSlow_chunks 0 ≠ 0#64 := by
            have h56 : (BitVec.ofInt 64 (-56)).toNat = 2 ^ 64 - 56 := by decide
            intro h0; have hm := congrArg BitVec.toNat h0; change (sp0 + BitVec.ofInt 64 (-56)).toNat = 0 at hm; rw [BitVec.toNat_add, h56] at hm; omega
          refine Entails.trans (sepConj_mono_left _ (sepConj_elim_right _ _)) ?_
          rw [show ProofLib.Core.V5.midAllocaRes AtomSep.IPM.instIpmLogicAtomSep rdlReallocSlow_l2.allocas (frameChunksAb sp0 64 rdlReallocSlow_chunks) =
            (⌜(frameChunksAb sp0 64 rdlReallocSlow_chunks 0).toNat + 8 ≤ 2 ^ 64⌝ ∗ ptsToUninit (frameChunksAb sp0 64 rdlReallocSlow_chunks 0) 8 ∗ emp) from rfl]
          dsimp only []; rw [sepConj_assoc]
          refine pure_sepConj_elim_left fun ⟨hslow, heffEq, hptrEq, holdEq, holdNz, hpow, hbs, h1, holdLe, hle16, hgt16, hphys, hslots⟩ => ?_
          subst ptrBv
          refine Entails.trans (by sep_perm : _ ⊢ ⌜(frameChunksAb sp0 64 rdlReallocSlow_chunks 0).toNat + 8 ≤ 2 ^ 64⌝ ∗
            ptsToUninit (frameChunksAb sp0 64 rdlReallocSlow_chunks 0) 8 ∗ (ptsTo oldPtr .full bs ∗ ptsToUninit (oldPtr + BitVec.ofNat 64 bs.length) (oldReq - bs.length)) ∗
            ma.base.Block oldPtr oldReq ∗ ma.base.Heap physAvail slotsAvail) ?_
          refine pure_sepConj_elim_left fun _ => Entails.trans (sepConj_mono_left _ (assert_pure_left (ptsToUninit_va_bound (by decide : 0 < 8)))) ?_
          rw [sepConj_assoc]; refine pure_sepConj_elim_left fun hab0_va =>
            Entails.trans (sepConj_mono_right _ (sepConj_mono_left _ (assert_pure_left (vecBuf_va_bound h1 hbs)))) ?_
          refine Entails.trans (by sep_perm : _ ⊢ ⌜oldPtr.toNat + oldReq ≤ USER_VA_LIMIT⌝ ∗
            ptsToUninit (frameChunksAb sp0 64 rdlReallocSlow_chunks 0) 8 ∗ ptsTo oldPtr .full bs ∗
            ptsToUninit (oldPtr + BitVec.ofNat 64 bs.length) (oldReq - bs.length) ∗ ma.base.Block oldPtr oldReq ∗ ma.base.Heap physAvail slotsAvail) ?_
          refine pure_sepConj_elim_left fun hold_va => ?_
          have hold_64 : oldPtr.toNat + oldReq ≤ 2 ^ 64 := by have : USER_VA_LIMIT = 2 ^ 48 := rfl; omega
          let align' := if (8#64 : BitVec 64).ult alignBv then alignBv else 8#64
          have halign'_eq := max8_eq_ite_ult alignBv; have hpow' : IsPow2Align align'.toNat := halign'_eq ▸ isPow2Align_max8 hpow
          have h8' : 8 ≤ align'.toNat := halign'_eq ▸ Nat.le_max_right _ _
          have heff' : alignedAllocEffReq align'.toNat newReqBv.toNat = alignedAllocEffReq alignBv.toNat newReqBv.toNat := halign'_eq ▸ alignedAllocEffReq_max8 _ _
          have heff_le := heff' ▸ effReq_le_min_of_slow hle16 hgt16 hslow
          have hphysM : Mallocng.Pure.mallocPhysCost (alignedAllocEffReq align'.toNat newReqBv.toNat) ≤ physAvail := by rw [heff']; simpa [Mallocng.Pure.reallocPhysCost] using hphys
          have hslotsM : Mallocng.Pure.mallocSlotsCost (alignedAllocEffReq align'.toNat newReqBv.toNat) ≤ slotsAvail := by rw [heff']; unfold Mallocng.Pure.reallocSlotsCost at hslots; omega
          prog_steps_block; prog_branch; rotate_left 1; rename_i h16f; prog_steps_block; prog_branch; rotate_left 1
          · rename_i hreqf; exfalso; simp only [BitVec.ult, BitVec.toNat_ofNat, Nat.reducePow, Nat.reduceMod, decide_eq_true_eq] at h16f hreqf; omega
          all_goals
            prog_steps_block; change (ptsToU64 _ .full 0#64 ∗ _) ⊢ _
            refine wpProgOps_call_ext_gpr1 (xs := [frameChunksAb sp0 64 rdlReallocSlow_chunks 0, align', newReqBv])
              (F := ptsTo oldPtr .full bs ∗ ptsToUninit (oldPtr + BitVec.ofNat 64 bs.length) (oldReq - bs.length) ∗ ma.base.Block oldPtr oldReq)
              (by decide) (Or.inl ⟨rfl, rfl, rfl⟩) rfl rfl ?_ fun rv => ?_
            · exact Entails.trans (by sep_perm) (sepConj_mono_left _ (pure_sepConj_intro_left ⟨hpow', h8', hab0_nz, hab0_va, by omega, heff_le, hphysM, hslotsM⟩ Entails.rfl))
            dsimp only []; rw [sepConj_assoc]; refine pure_sepConj_elim_left fun hrv0 => ?_
            rw [sepExists_sepConj_left]; refine sepExists_elim fun newPtr => ?_
            rw [sepConj_assoc]; refine pure_sepConj_elim_left fun ⟨hnp_nz, hnp_16, hnp_al', hnp_va, hnp_64⟩ => ?_
            have hnp_al := mod_eq_zero_of_pow2_le hpow hpow' (halign'_eq ▸ Nat.le_max_left _ _) hnp_al'
            rw [hrv0, heff', heffEq]; prog_steps_block; prog_steps_block
            have hltFalse : newReqBv.ult oldReqBv = false := by rw [BitVec.ult]; simp only [decide_eq_false_iff_not]; omega
            prog_branch; prog_steps_block
            have hsplit : ptsToUninit newPtr newReqBv.toNat = (ptsToUninit newPtr oldReq ∗ ptsToUninit (newPtr + BitVec.ofNat 64 oldReq) (newReqBv.toNat - oldReq)) := by
              have h := ptsToUninit_split newPtr oldReq (newReqBv.toNat - oldReq) (by omega); rwa [Nat.add_sub_of_le holdLe] at h
            rw [hsplit]
            refine wpProgOps_call_ext_gpr1 (xs := [newPtr, oldPtr, if newReqBv.ult oldReqBv then newReqBv else oldReqBv])
              (F := ptsToU64 (frameChunksAb sp0 64 rdlReallocSlow_chunks 0) .full newPtr ∗ ptsToUninit (newPtr + BitVec.ofNat 64 oldReq) (newReqBv.toNat - oldReq) ∗
                ma.base.Block newPtr newReqBv.toNat ∗ ma.base.Heap (physAvail - Mallocng.Pure.mallocPhysCost effFixed) (slotsAvail - Mallocng.Pure.mallocSlotsCost effFixed) ∗ ma.base.Block oldPtr oldReq)
              (by decide) (Or.inr (Or.inl ⟨rfl, rfl, rfl⟩)) rfl rfl ?_ fun _ => ?_
            · exact Entails.trans (by sep_perm) (sepConj_mono_left _ (pure_sepConj_intro_left ⟨hbs, by simp only [hltFalse, Bool.false_eq_true, ↓reduceIte, holdEq], by omega, hold_64⟩ Entails.rfl))
            dsimp only []; rw [sepConj_assoc]; refine pure_sepConj_elim_left fun _ => ?_; prog_steps_block
            refine wpProgOps_call_ext_gpr0_bupd (xs := [oldPtr])
              (F := ptsToUninit (newPtr + BitVec.ofNat 64 bs.length) (newReqBv.toNat - bs.length) ∗ ptsTo newPtr .full bs ∗ ma.base.Block newPtr newReqBv.toNat ∗ ptsToU64 (frameChunksAb sp0 64 rdlReallocSlow_chunks 0) .full newPtr)
              (by decide) (Or.inr (Or.inr (Or.inl ⟨rfl, rfl, rfl⟩))) rfl rfl ?_ ?_
            · refine Entails.trans (by sep_perm : _ ⊢
                (ptsTo oldPtr .full bs ∗ ptsToUninit (oldPtr + BitVec.ofNat 64 bs.length) (oldReq - bs.length)) ∗
                (ptsToUninit (newPtr + BitVec.ofNat 64 bs.length) (oldReq - bs.length) ∗ ptsToUninit (newPtr + BitVec.ofNat 64 oldReq) (newReqBv.toNat - oldReq)) ∗
                ma.base.Block oldPtr oldReq ∗ ma.base.Heap (physAvail - Mallocng.Pure.mallocPhysCost effFixed) (slotsAvail - Mallocng.Pure.mallocSlotsCost effFixed) ∗
                ptsTo newPtr .full bs ∗ ma.base.Block newPtr newReqBv.toNat ∗ ptsToU64 (frameChunksAb sp0 64 rdlReallocSlow_chunks 0) .full newPtr) ?_
              exact Entails.trans (sepConj_mono (vecBuf_to_uninit hbs) (sepConj_mono_left _ (vecBuf_merge_tail hbs holdLe)))
                (Entails.trans (bupd_frame_r _ _) (bupd_mono (Entails.trans (by sep_perm) (sepConj_mono_left _ (pure_sepConj_intro_left ⟨rfl, holdNz⟩ Entails.rfl)))))
            dsimp only []; prog_steps_block; prog_steps_block; prog_reclaim
            have hHM : ma.base.Heap (physAvail - Mallocng.Pure.mallocPhysCost effFixed + Mallocng.Pure.freePhysRefund oldReq) (slotsAvail - Mallocng.Pure.mallocSlotsCost effFixed) ⊢
                ma.base.Heap (physAvail - Mallocng.Pure.reallocPhysCost (alignedAllocEffReq alignBv.toNat newReqBv.toNat) + Mallocng.Pure.freePhysRefund oldReq) (slotsAvail - Mallocng.Pure.reallocSlotsCost (alignedAllocEffReq alignBv.toNat newReqBv.toNat)) := by
              rw [heffEq]; exact ma.base.Heap_mono (by unfold Mallocng.Pure.reallocPhysCost; omega) (by unfold Mallocng.Pure.reallocSlotsCost; omega)
            refine pure_sepConj_intro_left ⟨hnp_nz, hnp_16, hnp_al, hnp_va, hnp_64⟩ (Entails.trans (by sep_perm) (sepConj_mono_right _ (sepConj_mono_right _ (sepConj_mono_right _ hHM)))))
    (hNodup := by dsimp only [List.map, mkPmExtCallee, memcpyCallee, freeCallee, Arm64ExtCallee.ofAbiCallOk]; decide)
    (hSelfNotIn := by dsimp only [List.map, mkPmExtCallee, memcpyCallee, freeCallee, Arm64ExtCallee.ofAbiCallOk]; decide)

/-! ## 3. Unified Public `__rdl_alloc` & `__rdl_realloc` Aligned Theorems -/

public section

/-- Generalized power-of-two `__rdl_alloc(size, align)` atom verification (`malloc` fast path + `posix_memalign` slow path). -/
theorem rdl_alloc_aligned_atom_ok {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx] {maxSingleReq : Nat}
    (ma : MallocngAlignedIface onExit pl maxSingleReq) (physAvail slotsAvail : Nat) (hctx_ma : ctx ⊢ ma.Ctx)
    (hcode : ctx ⊢ CodeAtomLoaded rNvCs1njKG4L9aB3_7_rustc11_rdl_allocAtom pl)
    (hven18 : pl.veneerAt rNvCs1njKG4L9aB3_7_rustc11_rdl_allocAtom.id 0x18 = none) (hven3c : pl.veneerAt rNvCs1njKG4L9aB3_7_rustc11_rdl_allocAtom.id 0x3c = none) :
    AbiCallOk onExit (pl.atomAddr rNvCs1njKG4L9aB3_7_rustc11_rdl_allocAtom.id) ctx
      (rdlAllocAlignedSpec ma.base.Heap ma.base.Block physAvail slotsAvail (Nat.max ma.base.mallocStackNeed (32 + ma.posixMemalignStackNeed)) maxSingleReq) := by
  let sn := Nat.max ma.base.mallocStackNeed (32 + ma.posixMemalignStackNeed)
  apply AbiCallOk.of_exact_stack; intro rb hsp; dsimp only [rdlAllocAlignedSpec]
  by_cases hfast : rb.x1.toNat ≤ 16 ∧ rb.x1.toNat ≤ rb.x0.toNat
  · have heff := alignedAllocEffReq_of_le16 (req := rb.x0.toNat) hfast.1
    refine abi_assert_pure (fun h => h.2.1) fun hpow => reaches_abi_conseq ?_ (fun _ => ?_)
      (AbiCallOk.mono_ctx (pers_pair hcode (Entails.trans hctx_ma ma.ctx_to_base)) (rdl_alloc_atom_ok ma.base physAvail slotsAvail hven18) rb sn hsp (Nat.le_max_left _ _))
    · dsimp only [rdlAllocSpec]; exact pure_sepConj_elim_left fun ⟨h1, _, hle16, _, hp, hs⟩ => pure_sepConj_intro_left ⟨h1, hle16 hfast.1, hfast.1, hfast.2, heff ▸ hp, heff ▸ hs⟩ Entails.rfl
    · dsimp only [rdlAllocSpec]; rw [heff]
      exact pure_sepConj_elim_left fun ⟨hnz, h16, hva, h64⟩ =>
        pure_sepConj_intro_left ⟨hnz, h16, AllocV4.mod_eq_zero_of_pow2_le hpow (IsPow2Align.of_pow2 (k := 4) (by decide)) hfast.1 h16, hva, h64⟩ Entails.rfl
  · refine Reaches.mono_pre (sepConj_mono_right _ (sepConj_mono_right _ (sepConj_mono_right _ ?_)))
      (rdl_alloc_slow_atom_ok ma physAvail slotsAvail hctx_ma hcode hven3c rb sn hsp (Nat.le_max_right _ _))
    dsimp only [rdlAllocSlowSpec, rdlAllocAlignedSpec]; exact pure_sepConj_intro_left hfast Entails.rfl

/-- Symbol-addressed companion to `rdl_alloc_aligned_atom_ok`. -/
theorem rdl_alloc_aligned_sym_ok {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx] {maxSingleReq : Nat}
    (ma : MallocngAlignedIface onExit pl maxSingleReq) (physAvail slotsAvail : Nat) (hctx_ma : ctx ⊢ ma.Ctx)
    (hsym : pl.symAddr rdlAllocSym = pl.atomAddr rNvCs1njKG4L9aB3_7_rustc11_rdl_allocAtom.id)
    (hcode : ctx ⊢ CodeAtomLoaded rNvCs1njKG4L9aB3_7_rustc11_rdl_allocAtom pl)
    (hven18 : pl.veneerAt rNvCs1njKG4L9aB3_7_rustc11_rdl_allocAtom.id 0x18 = none) (hven3c : pl.veneerAt rNvCs1njKG4L9aB3_7_rustc11_rdl_allocAtom.id 0x3c = none) :
    AbiCallOk onExit (pl.symAddr rdlAllocSym) ctx
      (rdlAllocAlignedSpec ma.base.Heap ma.base.Block physAvail slotsAvail (Nat.max ma.base.mallocStackNeed (32 + ma.posixMemalignStackNeed)) maxSingleReq) :=
  hsym ▸ rdl_alloc_aligned_atom_ok ma physAvail slotsAvail hctx_ma hcode hven18 hven3c

/-- Generalized power-of-two `__rdl_realloc(ptr, old_size, align, new_size)` atom verification. -/
theorem rdl_realloc_aligned_atom_ok {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx] {maxSingleReq : Nat}
    (ma : MallocngAlignedIface onExit pl maxSingleReq) (ptr : BitVec 64) (bs : List (BitVec 8))
    (oldReq physAvail slotsAvail : Nat) (hctx_ma : ctx ⊢ ma.Ctx)
    (hcode : ctx ⊢ CodeAtomLoaded rNvCs1njKG4L9aB3_7_rustc13_rdl_reallocAtom pl)
    (hven40 : pl.veneerAt rNvCs1njKG4L9aB3_7_rustc13_rdl_reallocAtom.id 0x40 = none) (hven60 : pl.veneerAt rNvCs1njKG4L9aB3_7_rustc13_rdl_reallocAtom.id 0x60 = none)
    (hven88 : pl.veneerAt rNvCs1njKG4L9aB3_7_rustc13_rdl_reallocAtom.id 0x88 = none) (hven90 : pl.veneerAt rNvCs1njKG4L9aB3_7_rustc13_rdl_reallocAtom.id 0x90 = none)
    (hmemcpy : ∀ srcBs : List (BitVec 8), AbiCallOk onExit (pl.symAddr "memcpy") ctx (memcpyUninitSpec .full srcBs)) :
    AbiCallOk onExit (pl.atomAddr rNvCs1njKG4L9aB3_7_rustc13_rdl_reallocAtom.id) ctx
      (rdlReallocAlignedSpec ma.base.Heap ma.base.Block ptr bs oldReq physAvail slotsAvail
        (Nat.max ma.base.reallocStackNeed (64 + Nat.max ma.posixMemalignStackNeed ma.base.freeStackNeed)) maxSingleReq) := by
  let sn := Nat.max ma.base.reallocStackNeed (64 + Nat.max ma.posixMemalignStackNeed ma.base.freeStackNeed)
  apply AbiCallOk.of_exact_stack; intro rb hsp; dsimp only [rdlReallocAlignedSpec]
  by_cases hfast : rb.x2.toNat ≤ 16 ∧ rb.x2.toNat ≤ rb.x3.toNat
  · have heff := alignedAllocEffReq_of_le16 (req := rb.x3.toNat) hfast.1
    have hsnFast : Nat.max 64 ma.base.reallocStackNeed ≤ sn :=
      Nat.max_le.mpr ⟨Nat.le_trans (Nat.le_add_right 64 _) (Nat.le_max_right _ _), Nat.le_max_left _ _⟩
    refine abi_assert_pure (fun h => h.2.2.2.1) fun hpow => reaches_abi_conseq ?_ (fun _ => ?_)
      (AbiCallOk.mono_ctx (pers_pair hcode (Entails.trans hctx_ma ma.ctx_to_base)) (rdl_realloc_atom_ok ma.base ptr bs oldReq physAvail slotsAvail hven40) rb sn hsp hsnFast)
    · dsimp only [rdlReallocGrowSpec]; exact pure_sepConj_elim_left fun ⟨hx0, _, hne, _, hbs, h1, holdLe, hle16, _, hp, hs⟩ =>
        pure_sepConj_intro_left ⟨hx0, hne, hfast.1, hfast.2, hbs, holdLe, by omega, hle16 hfast.1, heff ▸ hp, heff ▸ hs⟩ Entails.rfl
    · dsimp only [rdlReallocGrowSpec]; rw [heff]
      exact pure_sepConj_elim_left fun ⟨hnz, h16, hva, h64⟩ =>
        pure_sepConj_intro_left ⟨hnz, h16, AllocV4.mod_eq_zero_of_pow2_le hpow (IsPow2Align.of_pow2 (k := 4) (by decide)) hfast.1 h16, hva, h64⟩ Entails.rfl
  · refine Reaches.mono_pre (sepConj_mono_right _ (sepConj_mono_right _ (sepConj_mono_right _ ?_)))
      (rdl_realloc_slow_at_atom_ok ma ptr bs oldReq (alignedAllocEffReq rb.x2.toNat rb.x3.toNat) physAvail slotsAvail
        hctx_ma hcode hven60 hven88 hven90 hmemcpy rb sn hsp (Nat.le_max_right _ _))
    dsimp only [rdlReallocSlowAtSpec, rdlReallocAlignedSpec]; exact pure_sepConj_intro_left ⟨hfast, rfl⟩ Entails.rfl

/-- Symbol-addressed companion to `rdl_realloc_aligned_atom_ok`. -/
theorem rdl_realloc_aligned_sym_ok {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx] {maxSingleReq : Nat}
    (ma : MallocngAlignedIface onExit pl maxSingleReq) (ptr : BitVec 64) (bs : List (BitVec 8))
    (oldReq physAvail slotsAvail : Nat) (hctx_ma : ctx ⊢ ma.Ctx)
    (hsym : pl.symAddr rdlReallocSym = pl.atomAddr rNvCs1njKG4L9aB3_7_rustc13_rdl_reallocAtom.id)
    (hcode : ctx ⊢ CodeAtomLoaded rNvCs1njKG4L9aB3_7_rustc13_rdl_reallocAtom pl)
    (hven40 : pl.veneerAt rNvCs1njKG4L9aB3_7_rustc13_rdl_reallocAtom.id 0x40 = none) (hven60 : pl.veneerAt rNvCs1njKG4L9aB3_7_rustc13_rdl_reallocAtom.id 0x60 = none)
    (hven88 : pl.veneerAt rNvCs1njKG4L9aB3_7_rustc13_rdl_reallocAtom.id 0x88 = none) (hven90 : pl.veneerAt rNvCs1njKG4L9aB3_7_rustc13_rdl_reallocAtom.id 0x90 = none)
    (hmemcpy : ∀ srcBs : List (BitVec 8), AbiCallOk onExit (pl.symAddr "memcpy") ctx (memcpyUninitSpec .full srcBs)) :
    AbiCallOk onExit (pl.symAddr rdlReallocSym) ctx
      (rdlReallocAlignedSpec ma.base.Heap ma.base.Block ptr bs oldReq physAvail slotsAvail
        (Nat.max ma.base.reallocStackNeed (64 + Nat.max ma.posixMemalignStackNeed ma.base.freeStackNeed)) maxSingleReq) :=
  hsym ▸ rdl_realloc_aligned_atom_ok ma ptr bs oldReq physAvail slotsAvail hctx_ma hcode hven40 hven60 hven88 hven90 hmemcpy

/-! ## 4. `AlignedRawVecPoolOps` Builders (`ofMallocngAligned` & `ofMallocngUnitOomAligned`) -/

/-- Turnkey `B = Nat × Nat` instantiation of `AlignedRawVecPoolOps` from `MallocngAlignedIface`,
    `memcpy`, and crate-local `___rust_{no_alloc_shim,alloc,realloc,dealloc}` shims. -/
@[expose] def AlignedRawVecPoolOps.ofMallocngAligned {onExit : ProcessOutcome → Prop}
    {pl : LinkPlacement} {ctx : SepProp} [SepPersistent ctx] {maxSingleReq : Nat}
    (ma : MallocngAlignedIface onExit pl maxSingleReq) (hctx_ma : ctx ⊢ ma.Ctx)
    (hsym_rdl_alloc : pl.symAddr rdlAllocSym = pl.atomAddr rNvCs1njKG4L9aB3_7_rustc11_rdl_allocAtom.id) (hsym_rdl_realloc : pl.symAddr rdlReallocSym = pl.atomAddr rNvCs1njKG4L9aB3_7_rustc13_rdl_reallocAtom.id)
    (hsym_rdl_dealloc : pl.symAddr rdlDeallocSym = pl.atomAddr rNvCs1njKG4L9aB3_7_rustc13_rdl_deallocAtom.id) (hcode_alloc : ctx ⊢ CodeAtomLoaded rNvCs1njKG4L9aB3_7_rustc11_rdl_allocAtom pl)
    (hcode_realloc : ctx ⊢ CodeAtomLoaded rNvCs1njKG4L9aB3_7_rustc13_rdl_reallocAtom pl) (hcode_dealloc : ctx ⊢ CodeAtomLoaded rNvCs1njKG4L9aB3_7_rustc13_rdl_deallocAtom pl)
    (hven_alloc_18 : pl.veneerAt rNvCs1njKG4L9aB3_7_rustc11_rdl_allocAtom.id 0x18 = none) (hven_alloc_3c : pl.veneerAt rNvCs1njKG4L9aB3_7_rustc11_rdl_allocAtom.id 0x3c = none)
    (hven_realloc_40 : pl.veneerAt rNvCs1njKG4L9aB3_7_rustc13_rdl_reallocAtom.id 0x40 = none) (hven_realloc_60 : pl.veneerAt rNvCs1njKG4L9aB3_7_rustc13_rdl_reallocAtom.id 0x60 = none)
    (hven_realloc_88 : pl.veneerAt rNvCs1njKG4L9aB3_7_rustc13_rdl_reallocAtom.id 0x88 = none) (hven_realloc_90 : pl.veneerAt rNvCs1njKG4L9aB3_7_rustc13_rdl_reallocAtom.id 0x90 = none)
    (hven_dealloc_0 : pl.veneerAt rNvCs1njKG4L9aB3_7_rustc13_rdl_deallocAtom.id 0x0 = none)
    (hmemcpy : ∀ srcBs : List (BitVec 8), AbiCallOk onExit (pl.symAddr "memcpy") ctx (memcpyUninitSpec .full srcBs))
    (hno_alloc_shim : AbiCallOk onExit (pl.symAddr rustNoAllocShimSym) ctx rustNoAllocShimSpec)
    (halloc_shim : ∀ spec, AbiCallOk onExit (pl.symAddr rdlAllocSym) ctx spec → AbiCallOk onExit (pl.symAddr rustAllocSym) ctx spec)
    (hrealloc_shim : ∀ spec, AbiCallOk onExit (pl.symAddr rdlReallocSym) ctx spec → AbiCallOk onExit (pl.symAddr rustReallocSym) ctx spec)
    (hdealloc_shim : ∀ spec, AbiCallOk onExit (pl.symAddr rdlDeallocSym) ctx spec → AbiCallOk onExit (pl.symAddr rustDeallocSym) ctx spec) :
    AlignedRawVecPoolOps (Nat × Nat) onExit pl where
  Ctx := ctx; Heap := fun b => ma.base.Heap b.1 b.2; Block := ma.base.Block
  allocStackNeed := Nat.max ma.base.mallocStackNeed (32 + ma.posixMemalignStackNeed)
  reallocStackNeed := Nat.max ma.base.reallocStackNeed (64 + Nat.max ma.posixMemalignStackNeed ma.base.freeStackNeed)
  deallocStackNeed := ma.base.freeStackNeed
  CanAlloc := fun b req align => (align ≤ 16 → req ≤ maxSingleReq) ∧
    (16 < align → alignedAllocEffReq align req ≤ Nat.min maxSingleReq (Mallocng.Pure.MMAP_THRESHOLD - 1)) ∧
    alignedPhysUpper req ≤ b.1 ∧ Mallocng.Pure.mallocSlotsCost req ≤ b.2
  afterAlloc := fun b req => (b.1 - alignedPhysUpper req, b.2 - Mallocng.Pure.mallocSlotsCost req)
  CanRealloc := fun b _oldReq newReq align => (align ≤ 16 → newReq ≤ maxSingleReq) ∧
    (16 < align → alignedAllocEffReq align newReq ≤ Nat.min maxSingleReq (Mallocng.Pure.MMAP_THRESHOLD - 1)) ∧
    alignedPhysUpper newReq ≤ b.1 ∧ Mallocng.Pure.reallocSlotsCost newReq ≤ b.2
  afterRealloc := fun b oldReq newReq => (b.1 - alignedPhysUpper newReq + Mallocng.Pure.freePhysRefund oldReq, b.2 - Mallocng.Pure.reallocSlotsCost newReq)
  afterDealloc := fun b _ => b
  no_alloc_shim_ok := hno_alloc_shim
  rust_alloc_ok := fun b => by
    apply AbiCallOk.of_exact_stack; intro rb hsp; dsimp only [rustAllocAlignedPoolSpec]
    let sn := Nat.max ma.base.mallocStackNeed (32 + ma.posixMemalignStackNeed)
    refine abi_assert_pure (fun h => h.2.2.2.2.2.1) fun hgt16 => ?_
    have hphys_le := mallocPhysCost_effReq_le_upper hgt16; have hslots_eq := mallocSlotsCost_effReq_eq hgt16
    refine reaches_abi_conseq ?_ (fun _ => ?_)
      (halloc_shim _ (rdl_alloc_aligned_sym_ok ma b.1 b.2 hctx_ma hsym_rdl_alloc hcode_alloc hven_alloc_18 hven_alloc_3c) rb sn hsp (Nat.le_refl _))
    · dsimp only [rdlAllocAlignedSpec]
      exact pure_sepConj_elim_left fun ⟨h1, _, hpow, _, hle16, _, hp, hs⟩ =>
        pure_sepConj_intro_left ⟨h1, hpow, hle16, hgt16, Nat.le_trans hphys_le hp, hslots_eq ▸ hs⟩ Entails.rfl
    · dsimp only [rdlAllocAlignedSpec]
      exact sepConj_mono_right _ (sepConj_mono_right _ (sepConj_mono_right _ (ma.base.Heap_mono (Nat.sub_le_sub_left hphys_le b.1) (by rw [hslots_eq]; exact Nat.le_refl _))))
  rust_realloc_ok := fun oldPtr bs oldReq b => by
    apply AbiCallOk.of_exact_stack; intro rb hsp; dsimp only [rustReallocAlignedPoolSpec]
    let sn := Nat.max ma.base.reallocStackNeed (64 + Nat.max ma.posixMemalignStackNeed ma.base.freeStackNeed)
    refine abi_assert_pure (fun h => h.2.2.2.2.2.2.2.2.2.2.1) fun hgt16 => ?_
    have hphys_le : Mallocng.Pure.reallocPhysCost (alignedAllocEffReq rb.x2.toNat rb.x3.toNat) ≤ alignedPhysUpper rb.x3.toNat := mallocPhysCost_effReq_le_upper hgt16
    have hslots_eq : Mallocng.Pure.reallocSlotsCost (alignedAllocEffReq rb.x2.toNat rb.x3.toNat) = Mallocng.Pure.reallocSlotsCost rb.x3.toNat := by
      unfold Mallocng.Pure.reallocSlotsCost; rw [mallocSlotsCost_effReq_eq hgt16]
    refine reaches_abi_conseq ?_ (fun _ => ?_)
      (hrealloc_shim _ (rdl_realloc_aligned_sym_ok ma oldPtr bs oldReq b.1 b.2 hctx_ma hsym_rdl_realloc
        hcode_realloc hven_realloc_40 hven_realloc_60 hven_realloc_88 hven_realloc_90 hmemcpy) rb sn hsp (Nat.le_refl _))
    · dsimp only [rdlReallocAlignedSpec]
      exact pure_sepConj_elim_left fun ⟨hx0, hx1, hne, hpow, _, hbs, h1, holdLe, _, hle16, _, hp, hs⟩ =>
        pure_sepConj_intro_left ⟨hx0, hx1, hne, hpow, hbs, h1, holdLe, hle16, hgt16, Nat.le_trans hphys_le hp, hslots_eq ▸ hs⟩ Entails.rfl
    · dsimp only [rdlReallocAlignedSpec]
      exact sepConj_mono_right _ (sepConj_mono_right _ (sepConj_mono_right _ (sepConj_mono_right _
        (ma.base.Heap_mono (Nat.add_le_add_right (Nat.sub_le_sub_left hphys_le b.1) _) (by rw [hslots_eq]; exact Nat.le_refl _)))))
  rust_dealloc_ok := fun b ptr size _ _ _ _ => by
    have hctx_rdl : ctx ⊢ rdlDeallocCtx pl ma.base := pers_pair hcode_dealloc (Entails.trans hctx_ma ma.ctx_to_base)
    by_cases hptr : ptr = 0#64
    · refine AbiCallOk.conseq (spec := freeBudgetSpec ma.base.Heap ma.base.Block 0 b.1 b.2 ma.base.freeStackNeed) (Nat.le_refl _)
        (fun rb => by
          dsimp only [rustDeallocAlignedPoolSpec, freeBudgetSpec]
          refine pure_sepConj_elim_left fun ⟨hx0, _⟩ => Entails.trans (by sep_perm : _ ⊢ ma.base.Heap b.1 b.2 ∗ (ptsToUninit ptr size ∗ ma.base.Block ptr size)) ?_
          exact sepConj_mono_right _ (Entails.trans (affine_elim _) (Entails.trans (pure_intro ⟨hx0.trans hptr, rfl⟩) (sepOr_intro_left _ _))))
        (fun _ _ => by dsimp only [rustDeallocAlignedPoolSpec, freeBudgetSpec]; exact ma.base.Heap_mono (by omega) (Nat.le_refl _))
        (hdealloc_shim _ (AbiCallOk.mono_ctx hctx_rdl (rdl_dealloc_sym_ok ma.base 0 b.1 b.2 hsym_rdl_dealloc hven_dealloc_0)))
    · refine AbiCallOk.conseq (spec := freeBlockBudgetSpec ma.base.Heap ma.base.Block ptr size b.1 b.2 ma.base.freeStackNeed) (Nat.le_refl _)
        (fun _ => by dsimp only [rustDeallocAlignedPoolSpec, freeBlockBudgetSpec]; exact pure_sepConj_elim_left fun ⟨hx0, _⟩ => pure_sepConj_intro_left ⟨hx0, hptr⟩ Entails.rfl)
        (fun _ _ => by dsimp only [rustDeallocAlignedPoolSpec, freeBlockBudgetSpec]; exact ma.base.Heap_mono (Nat.le_add_right _ _) (Nat.le_refl _))
        (hdealloc_shim _ (AbiCallOk.mono_ctx hctx_rdl (rdl_dealloc_block_sym_ok ma.base ptr size b.1 b.2 hsym_rdl_dealloc hven_dealloc_0)))

/-- Turnkey `B = Unit` instantiation of `AlignedRawVecPoolOps` from `MallocngUnitOomAlignedIface`,
    `memcpy`, and crate-local `___rust_{no_alloc_shim,alloc,realloc,dealloc}` shims (`.oomAllowed`). -/
@[expose] def AlignedRawVecPoolOps.ofMallocngUnitOomAligned {onExit : ProcessOutcome → Prop}
    {pl : LinkPlacement} {ctx : SepProp} [SepPersistent ctx] {maxSingleReq : Nat}
    (ua : MallocngUnitOomAlignedIface onExit pl maxSingleReq) (hctx_ua : ctx ⊢ ua.Ctx)
    (hsym_rdl_alloc : pl.symAddr rdlAllocSym = pl.atomAddr rNvCs1njKG4L9aB3_7_rustc11_rdl_allocAtom.id) (hsym_rdl_realloc : pl.symAddr rdlReallocSym = pl.atomAddr rNvCs1njKG4L9aB3_7_rustc13_rdl_reallocAtom.id)
    (hsym_rdl_dealloc : pl.symAddr rdlDeallocSym = pl.atomAddr rNvCs1njKG4L9aB3_7_rustc13_rdl_deallocAtom.id) (hcode_alloc : ctx ⊢ CodeAtomLoaded rNvCs1njKG4L9aB3_7_rustc11_rdl_allocAtom pl)
    (hcode_realloc : ctx ⊢ CodeAtomLoaded rNvCs1njKG4L9aB3_7_rustc13_rdl_reallocAtom pl) (hcode_dealloc : ctx ⊢ CodeAtomLoaded rNvCs1njKG4L9aB3_7_rustc13_rdl_deallocAtom pl)
    (hven_alloc_18 : pl.veneerAt rNvCs1njKG4L9aB3_7_rustc11_rdl_allocAtom.id 0x18 = none) (hven_alloc_3c : pl.veneerAt rNvCs1njKG4L9aB3_7_rustc11_rdl_allocAtom.id 0x3c = none)
    (hven_realloc_40 : pl.veneerAt rNvCs1njKG4L9aB3_7_rustc13_rdl_reallocAtom.id 0x40 = none) (hven_realloc_60 : pl.veneerAt rNvCs1njKG4L9aB3_7_rustc13_rdl_reallocAtom.id 0x60 = none)
    (hven_realloc_88 : pl.veneerAt rNvCs1njKG4L9aB3_7_rustc13_rdl_reallocAtom.id 0x88 = none) (hven_realloc_90 : pl.veneerAt rNvCs1njKG4L9aB3_7_rustc13_rdl_reallocAtom.id 0x90 = none)
    (hven_dealloc_0 : pl.veneerAt rNvCs1njKG4L9aB3_7_rustc13_rdl_deallocAtom.id 0x0 = none)
    (hmemcpy : ∀ srcBs : List (BitVec 8), AbiCallOk onExit (pl.symAddr "memcpy") ctx (memcpyUninitSpec .full srcBs))
    (hno_alloc_shim : AbiCallOk onExit (pl.symAddr rustNoAllocShimSym) ctx rustNoAllocShimSpec)
    (halloc_shim : ∀ spec, AbiCallOk onExit (pl.symAddr rdlAllocSym) ctx spec → AbiCallOk onExit (pl.symAddr rustAllocSym) ctx spec)
    (hrealloc_shim : ∀ spec, AbiCallOk onExit (pl.symAddr rdlReallocSym) ctx spec → AbiCallOk onExit (pl.symAddr rustReallocSym) ctx spec)
    (hdealloc_shim : ∀ spec, AbiCallOk onExit (pl.symAddr rdlDeallocSym) ctx spec → AbiCallOk onExit (pl.symAddr rustDeallocSym) ctx spec) :
    AlignedRawVecPoolOps Unit onExit pl :=
  let ops := AlignedRawVecPoolOps.ofMallocngAligned (toMallocngAlignedIface ua) hctx_ua
    hsym_rdl_alloc hsym_rdl_realloc hsym_rdl_dealloc hcode_alloc hcode_realloc hcode_dealloc
    hven_alloc_18 hven_alloc_3c hven_realloc_40 hven_realloc_60 hven_realloc_88 hven_realloc_90
    hven_dealloc_0 hmemcpy hno_alloc_shim halloc_shim hrealloc_shim hdealloc_shim
  { Ctx := ctx, Heap := fun _ => ua.base.Heap (), Block := ua.base.Block
    allocStackNeed := ops.allocStackNeed, reallocStackNeed := ops.reallocStackNeed, deallocStackNeed := ops.deallocStackNeed
    CanAlloc := fun _ req align => (align ≤ 16 → req ≤ maxSingleReq) ∧ (16 < align → alignedAllocEffReq align req ≤ Nat.min maxSingleReq (Mallocng.Pure.MMAP_THRESHOLD - 1))
    afterAlloc := fun _ _ => (), afterRealloc := fun _ _ _ => (), afterDealloc := fun _ _ => ()
    CanRealloc := fun _ _oldReq newReq align => (align ≤ 16 → newReq ≤ maxSingleReq) ∧ (16 < align → alignedAllocEffReq align newReq ≤ Nat.min maxSingleReq (Mallocng.Pure.MMAP_THRESHOLD - 1))
    no_alloc_shim_ok := hno_alloc_shim
    rust_alloc_ok := fun _ => by
      apply AbiCallOk.of_exact_stack; intro rb hsp; dsimp only [rustAllocAlignedPoolSpec]
      refine reaches_abi_conseq ?_ (fun _ => ?_) (ops.rust_alloc_ok (alignedPhysUpper rb.x0.toNat, Mallocng.Pure.mallocSlotsCost rb.x0.toNat) rb ops.allocStackNeed hsp (Nat.le_refl _))
      · dsimp only [rustAllocAlignedPoolSpec, ops, ofMallocngAligned, toMallocngAlignedIface]; rw [MallocngUnitOomIface.toMallocngIface_heap]
        exact pure_sepConj_elim_left fun ⟨h1, h2, h3, h4, h5, h6⟩ => pure_sepConj_intro_left ⟨h1, h2, h3, h4, h5, h6, Nat.le_refl _, Nat.le_refl _⟩ Entails.rfl
      · dsimp only [rustAllocAlignedPoolSpec, ops, ofMallocngAligned, toMallocngAlignedIface]; rw [MallocngUnitOomIface.toMallocngIface_heap, MallocngUnitOomIface.toMallocngIface_block]; exact Entails.rfl
    rust_realloc_ok := fun oldPtr bs oldReq _ => by
      apply AbiCallOk.of_exact_stack; intro rb hsp; dsimp only [rustReallocAlignedPoolSpec]
      refine reaches_abi_conseq ?_ (fun _ => ?_) (ops.rust_realloc_ok oldPtr bs oldReq (alignedPhysUpper rb.x3.toNat, Mallocng.Pure.reallocSlotsCost rb.x3.toNat) rb ops.reallocStackNeed hsp (Nat.le_refl _))
      · dsimp only [rustReallocAlignedPoolSpec, ops, ofMallocngAligned, toMallocngAlignedIface]; rw [MallocngUnitOomIface.toMallocngIface_heap, MallocngUnitOomIface.toMallocngIface_block]
        exact pure_sepConj_elim_left fun ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11⟩ => pure_sepConj_intro_left ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, Nat.le_refl _, Nat.le_refl _⟩ Entails.rfl
      · dsimp only [rustReallocAlignedPoolSpec, ops, ofMallocngAligned, toMallocngAlignedIface]; rw [MallocngUnitOomIface.toMallocngIface_heap, MallocngUnitOomIface.toMallocngIface_block]; exact Entails.rfl
    rust_dealloc_ok := fun _ ptr size align h1 h2 h3 => by
      have hd : AbiCallOk onExit (pl.symAddr rustDeallocSym) ctx (rustDeallocAlignedPoolSpec ops.Heap ops.Block ops.deallocStackNeed ops.afterDealloc (0, 0) ptr size align) :=
        ops.rust_dealloc_ok (0, 0) ptr size align h1 h2 h3
      refine AbiCallOk.conseq (spec := rustDeallocAlignedPoolSpec ops.Heap ops.Block ops.deallocStackNeed ops.afterDealloc (0, 0) ptr size align) (Nat.le_refl _)
        (fun _ => by dsimp only [rustDeallocAlignedPoolSpec, ops, ofMallocngAligned, toMallocngAlignedIface]; rw [MallocngUnitOomIface.toMallocngIface_heap, MallocngUnitOomIface.toMallocngIface_block]; exact Entails.rfl)
        (fun _ _ => by dsimp only [rustDeallocAlignedPoolSpec, ops, ofMallocngAligned, toMallocngAlignedIface]; rw [MallocngUnitOomIface.toMallocngIface_heap]; exact Entails.rfl) hd }

end

end VerifiedLibraries.RustStd
