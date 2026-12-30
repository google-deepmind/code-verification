/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import LibsignalBinary.Proofs.Runtime.Spec
import ProofLib.Arm64.V5
import ProofLib.Arm64.Sep.Tactics
import VerifiedLibraries.RustStd.Proofs.Alloc.AllocShimTemplates
import VerifiedLibraries.RustStd.Proofs.Alloc.DoReserveAlloc
import VerifiedLibraries.RustStd.Proofs.Alloc.FinishGrow
import GeneratedLean.VDec.RuntimeV5RawVecU8GrowOneDecomp
import GeneratedLean.VDec.RuntimeV5RawVecVecGrowOneDecomp
import GeneratedLean.VDec.RuntimeV5StringCloneDecomp

/-!
# Allocator Shims, `RawVec::grow_one`, & `String::clone` (`LibsignalBinary.Proofs.Runtime.AllocShims`)

Verifies the 16 `*_in_runtime_ctx` contracts for the allocator shims, `RawVecInner<u8>::finish_grow`,
`RawVec::{u8,Vec<u8>,String}::grow_one`, and `<String as Clone>::clone`:
- The 5 allocator shims (`___rust_no_alloc_shim_is_unstable_v2`, `___rust_alloc`, `___rust_dealloc`,
  `___rust_realloc`, `___rust_alloc_zeroed`) delegate directly to
  `VerifiedLibraries.RustStd.Proofs.Alloc.AllocShimTemplates`.
- `RawVecInner<u8>::finish_grow` delegates directly to
  `VerifiedLibraries.RustStd.Proofs.Alloc.DoReserveAlloc` (`alloc_finish_grow_{fresh,realloc}_pool_atom_ok`)
  via `CodeAtomLoaded.retag0`.
- `RawVec<{u8,Vec<u8>,String}>::grow_one` keep minimal local V5 proofs because `Runtime.Defs`
  specs allow unconstrained `oldPtr` on the fresh path and only `oldPtr ≠ 0` on the realloc path,
  whereas `VerifiedLibraries.RustStd.Proofs.Alloc.{RawVecGrowOne,RawVecTemplates}` require
  `RustRawVecAt` / `RustVecBufOwn` pointer bounds (`oldPtr ≠ 0`, `oldPtr < 2^63`, 16-byte alignment,
  and `USER_VA_LIMIT`).
- `<String as Clone>::clone` keeps a minimal local V5 proof because `Runtime.Defs` specs are
  polymorphic over `dqHdr dqBuf : Dfrac`, omit the unused `cap` header slot, and give `stackNeed = 48`
  without an allocator on the empty path, whereas `VerifiedLibraries.RustStd.Proofs.Str.StringClone`
  requires `.full` `Dfrac` on the full 24-byte `RustVecU8AtPtr` header and buffer.
-/

set_option autoImplicit false

namespace LibsignalBinary.Proofs.Runtime.AllocShims

open Arm64
open Arm64.Process (ProcessOutcome)
open AtomSep (SepProp SepPersistent Entails Dfrac MachineRegs AbiSpec AbiCallOk CodeAtomLoaded
  ptsTo ptsToU64 ptsToUninit emp sepExists_elim sepExists_intro
  pure_sepConj_elim_left pure_sepConj_intro_left)
open AtomSep.ObjLink (AtomId CodeAtom LinkPlacement pullPlacement0)
open ProofLib.V4 (Val)
open ProofLib.Arm64.V4 (AtomLiveVeneersLoaded atomLiveVeneersLoaded_of_relocs)
open ProofLib.Arm64.V5 (Arm64ExtCallee aapcs64GprVals abiCallOk_of_midFn_ext
  abiCallOk_of_midFn_ext_sret_first)
open VerifiedLibraries.MuslRust (memcpyUninitSpec memcpy_uninit_sym_ok)
open VerifiedLibraries.Mallocng (MallocngIface freeBudgetSpec freeBlockBudgetSpec)
open VerifiedLibraries.Mallocng.Pure (MAX_MALLOC_REQ mallocPhysCost mallocSlotsCost
  reallocPhysCost reallocSlotsCost freePhysRefund)
open VerifiedLibraries.RustStd (
  rustNoAllocShimSym rustAllocSym rustDeallocSym rustReallocSym rustAllocZeroedSym
  rustNoAllocShimSpec rdlAllocSpec rdlReallocGrowSpec rdlAllocZeroedSpec callocNonOomSpec
  RawVecPoolOps
  allocFinishGrowFreshPoolSpec allocFinishGrowReallocPoolSpec
  alloc_finish_grow_fresh_pool_atom_ok alloc_finish_grow_realloc_pool_atom_ok
  finishGrowFreshSpec finishGrowReallocSpec
  finish_grow_fresh_atom_ok finish_grow_realloc_atom_ok
  rust_no_alloc_shim_template_sym_ok rust_alloc_template_sym_ok
  rust_dealloc_template_sym_ok rust_dealloc_block_template_sym_ok
  rust_realloc_template_sym_ok rust_alloc_zeroed_template_sym_ok)
open LibsignalBinary.Generated.Runtime (
  rNvMs5_NtCshlmZ2E5RoO1_5alloc7raw_vecNtB5_11RawVecInner11finish_growB7Atom
  rNvMs4_NtCshlmZ2E5RoO1_5alloc7raw_vecINtB5_6RawVechE8grow_oneB7Atom
  rNvMs4_NtCshlmZ2E5RoO1_5alloc7raw_vecINtB5_6RawVecINtNtB7_3vec3VechEE8grow_oneCsiKaSbYLw9fL_3stdAtom
  rNvXs4_NtCshlmZ2E5RoO1_5alloc6stringNtB5_6StringNtNtCs2kXltWtc1W_4core5clone5Clone5cloneAtom)
open LibsignalBinary.Proofs.Runtime.Defs (
  growOneU8Sym growOneVecU8Sym growOneStringSym stringCloneSym
  rawVecGrowOneU8Cap rawVecGrowOne24Cap
  finishGrowU8FreshSpec finishGrowU8ReallocSpec
  rawVecGrowOneU8FreshSpec rawVecGrowOneU8ReallocSpec
  rawVecGrowOne24FreshSpec rawVecGrowOne24ReallocSpec
  stringCloneEmptySpec stringCloneNonemptySpec)
open LibsignalBinary.Proofs.Runtime.Spec (RuntimePlacement RuntimeLoadedCtx)
open GeneratedLean.VDec.RuntimeV5RawVecU8GrowOneDecomp (
  rtRawVecU8GrowOne_ccTable rtRawVecU8GrowOne_hints rtRawVecU8GrowOne_l2
  rtRawVecU8GrowOne_lowerSoundWith_liveVeneers)
open GeneratedLean.VDec.RuntimeV5RawVecVecGrowOneDecomp (
  rtRawVecVecGrowOne_ccTable rtRawVecVecGrowOne_hints rtRawVecVecGrowOne_l2
  rtRawVecVecGrowOne_lowerSoundWith_liveVeneers)
open GeneratedLean.VDec.RuntimeV5StringCloneDecomp (
  rtStringClone_ccTable rtStringClone_cc rtStringClone_hints rtStringClone_l2
  rtStringClone_lowerSoundWith_liveVeneers)

public section

private abbrev ctxAtom {pl : LinkPlacement} {ctx P : SepProp}
    (hctx : ctx ⊢ RuntimeLoadedCtx pl) (h : RuntimeLoadedCtx pl ⊢ P) : ctx ⊢ P :=
  Entails.trans hctx h

private theorem ctx_entails_emp {ctx : SepProp} [SepPersistent ctx] : ctx ⊢ emp := by
  sep_cancel

private abbrev regsOfGprList : List (BitVec 64) → MachineRegs
  | [a0] => { (default : MachineRegs) with x0 := a0 }
  | [a0, a1] => { (default : MachineRegs) with x0 := a0, x1 := a1 }
  | [a0, a1, a2] => { (default : MachineRegs) with x0 := a0, x1 := a1, x2 := a2 }
  | [a0, a1, a2, a3] => { (default : MachineRegs) with x0 := a0, x1 := a1, x2 := a2, x3 := a3 }
  | [a0, a1, a2, a3, a4, a5] =>
    { (default : MachineRegs) with x0 := a0, x1 := a1, x2 := a2, x3 := a3, x4 := a4, x5 := a5 }
  | _ => default

private theorem ctx_pure_elim {ctx R Q : SepProp} {P : Prop} (h : P → (ctx ∗ R ⊢ Q)) :
    ctx ∗ (⌜P⌝ ∗ R) ⊢ Q :=
  Entails.trans (by sep_perm : ctx ∗ (⌜P⌝ ∗ R) ⊢ ⌜P⌝ ∗ (ctx ∗ R)) (pure_sepConj_elim_left h)

private theorem keep_pure_mid {A B Q : SepProp} {P : Prop}
    (h : P → (A ∗ ⌜P⌝ ∗ B ⊢ Q)) : A ∗ ⌜P⌝ ∗ B ⊢ Q :=
  Entails.trans (by sep_perm : A ∗ ⌜P⌝ ∗ B ⊢ ⌜P⌝ ∗ (A ∗ B))
    (pure_sepConj_elim_left fun hp =>
      Entails.trans (pure_sepConj_intro_left hp Entails.rfl)
        (Entails.trans (by sep_perm : ⌜P⌝ ∗ (A ∗ B) ⊢ A ∗ ⌜P⌝ ∗ B) (h hp)))

private theorem keep_pure_left {A B Q : SepProp} {P : Prop}
    (h : P → ((⌜P⌝ ∗ A) ∗ B ⊢ Q)) : (⌜P⌝ ∗ A) ∗ B ⊢ Q :=
  Entails.trans (by sep_perm : (⌜P⌝ ∗ A) ∗ B ⊢ ⌜P⌝ ∗ (A ∗ B))
    (pure_sepConj_elim_left fun hp =>
      Entails.trans (pure_sepConj_intro_left hp Entails.rfl)
        (Entails.trans (by sep_perm : ⌜P⌝ ∗ (A ∗ B) ⊢ (⌜P⌝ ∗ A) ∗ B) (h hp)))

private theorem sepExists_left_elim {α : Type} {f : α → SepProp} {F Q : SepProp}
    (h : ∀ x, f x ∗ F ⊢ Q) : (∃ₛ x, f x) ∗ F ⊢ Q := by
  rw [AtomSep.sepExists_sepConj_left]
  exact sepExists_elim h

/-! ## 1. Allocator Shims (`VerifiedLibraries.RustStd.Proofs.Alloc.AllocShimTemplates`) -/

theorem rust_no_alloc_shim_in_runtime_ctx {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx]
    (hpl : RuntimePlacement pl) (hctx : ctx ⊢ RuntimeLoadedCtx pl) :
    AbiCallOk onExit (pl.symAddr rustNoAllocShimSym) ctx rustNoAllocShimSpec :=
  rust_no_alloc_shim_template_sym_ok (by exact {}) hpl.sym_rust_no_alloc_shim
    (ctxAtom hctx (by unfold RuntimeLoadedCtx; sep_cancel))

theorem rust_alloc_in_runtime_ctx {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx]
    (m : MallocngIface onExit pl) (physAvail slotsAvail : Nat)
    (hpl : RuntimePlacement pl) (hctx : ctx ⊢ RuntimeLoadedCtx pl) (hm : ctx ⊢ m.Ctx) :
    AbiCallOk onExit (pl.symAddr rustAllocSym) ctx
      (rdlAllocSpec m.Heap m.Block physAvail slotsAvail m.mallocStackNeed) :=
  rust_alloc_template_sym_ok m physAvail slotsAvail (by exact {})
    hpl.sym_rust_alloc hpl.sym_rdl_alloc
    (ctxAtom hctx (by unfold RuntimeLoadedCtx; sep_cancel))
    (ctxAtom hctx (by unfold RuntimeLoadedCtx; sep_cancel))
    hm hpl.ven_rust_alloc hpl.ven_rdl_alloc

theorem rust_dealloc_in_runtime_ctx {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx]
    (m : MallocngIface onExit pl) (refund physAvail slotsAvail : Nat)
    (hpl : RuntimePlacement pl) (hctx : ctx ⊢ RuntimeLoadedCtx pl) (hm : ctx ⊢ m.Ctx) :
    AbiCallOk onExit (pl.symAddr rustDeallocSym) ctx
      (freeBudgetSpec m.Heap m.Block refund physAvail slotsAvail m.freeStackNeed) :=
  rust_dealloc_template_sym_ok m refund physAvail slotsAvail (by exact {})
    hpl.sym_rust_dealloc hpl.sym_rdl_dealloc
    (ctxAtom hctx (by unfold RuntimeLoadedCtx; sep_cancel))
    (ctxAtom hctx (by unfold RuntimeLoadedCtx; sep_cancel))
    hm hpl.ven_rust_dealloc hpl.ven_rdl_dealloc

theorem rust_dealloc_block_in_runtime_ctx {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx]
    (m : MallocngIface onExit pl) (ptr : BitVec 64) (req physAvail slotsAvail : Nat)
    (hpl : RuntimePlacement pl) (hctx : ctx ⊢ RuntimeLoadedCtx pl) (hm : ctx ⊢ m.Ctx) :
    AbiCallOk onExit (pl.symAddr rustDeallocSym) ctx
      (freeBlockBudgetSpec m.Heap m.Block ptr req physAvail slotsAvail m.freeStackNeed) :=
  rust_dealloc_block_template_sym_ok m ptr req physAvail slotsAvail (by exact {})
    hpl.sym_rust_dealloc hpl.sym_rdl_dealloc
    (ctxAtom hctx (by unfold RuntimeLoadedCtx; sep_cancel))
    (ctxAtom hctx (by unfold RuntimeLoadedCtx; sep_cancel))
    hm hpl.ven_rust_dealloc hpl.ven_rdl_dealloc

theorem rust_realloc_in_runtime_ctx {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx]
    (m : MallocngIface onExit pl) (ptr : BitVec 64) (bs : List (BitVec 8))
    (oldReq physAvail slotsAvail : Nat)
    (hpl : RuntimePlacement pl) (hctx : ctx ⊢ RuntimeLoadedCtx pl) (hm : ctx ⊢ m.Ctx) :
    AbiCallOk onExit (pl.symAddr rustReallocSym) ctx
      (rdlReallocGrowSpec m.Heap m.Block ptr bs oldReq physAvail slotsAvail
        (Nat.max 64 m.reallocStackNeed)) :=
  rust_realloc_template_sym_ok m ptr bs oldReq physAvail slotsAvail (by exact {})
    hpl.sym_rust_realloc hpl.sym_rdl_realloc
    (ctxAtom hctx (by unfold RuntimeLoadedCtx; sep_cancel))
    (ctxAtom hctx (by unfold RuntimeLoadedCtx; sep_cancel))
    hm hpl.ven_rust_realloc hpl.ven_rdl_realloc

theorem rust_alloc_zeroed_in_runtime_ctx {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx]
    (heap : Nat → Nat → SepProp) (block : BitVec 64 → Nat → SepProp)
    (maxReq physAvail slotsAvail callocStack : Nat)
    (hpl : RuntimePlacement pl) (hctx : ctx ⊢ RuntimeLoadedCtx pl)
    (hcalloc : AbiCallOk onExit (pl.symAddr "calloc") ctx
      (callocNonOomSpec heap block maxReq physAvail slotsAvail callocStack)) :
    AbiCallOk onExit (pl.symAddr rustAllocZeroedSym) ctx
      (rdlAllocZeroedSpec heap block maxReq physAvail slotsAvail (Nat.max 48 callocStack)) :=
  rust_alloc_zeroed_template_sym_ok heap block maxReq physAvail slotsAvail callocStack
    (by exact {}) hpl.sym_rust_alloc_zeroed hpl.sym_rdl_alloc_zeroed
    (ctxAtom hctx (by unfold RuntimeLoadedCtx; sep_cancel))
    (ctxAtom hctx (by unfold RuntimeLoadedCtx; sep_cancel))
    hpl.ven_rust_alloc_zeroed hpl.ven_rdl_alloc_zeroed hcalloc

/-! ## 2. `RawVecInner<u8>::finish_grow` (`VerifiedLibraries.RustStd.Proofs.Alloc.DoReserveAlloc`) -/

private abbrev rtFgB7Atom : CodeAtom :=
  rNvMs5_NtCshlmZ2E5RoO1_5alloc7raw_vecNtB5_11RawVecInner11finish_growB7Atom

private abbrev stdFgB7Atom : CodeAtom :=
  VerifiedLibraries.RustStd.rNvMs5_NtCshlmZ2E5RoO1_5alloc7raw_vecNtB5_11RawVecInner11finish_growB7Atom

private def fgB7IdMap (id : AtomId) : AtomId :=
  if id == stdFgB7Atom.id then rtFgB7Atom.id else id

set_option maxRecDepth 2048 in
private theorem fgB7_retag (pl : LinkPlacement) :
    CodeAtomLoaded rtFgB7Atom pl ⊢ CodeAtomLoaded stdFgB7Atom (pullPlacement0 pl fgB7IdMap id) :=
  CodeAtomLoaded.retag0 (hbytes := rfl)

private def runtimePoolOps {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx]
    (m : MallocngIface onExit pl)
    (hpl : RuntimePlacement pl) (hctx : ctx ⊢ RuntimeLoadedCtx pl) (hm : ctx ⊢ m.Ctx) :
    RawVecPoolOps (Nat × Nat) onExit pl :=
  RawVecPoolOps.ofMallocng m m.mallocStackNeed (Nat.max 64 m.reallocStackNeed)
    (rust_no_alloc_shim_in_runtime_ctx hpl hctx)
    (fun pa sa => rust_alloc_in_runtime_ctx m pa sa hpl hctx hm)
    (fun oldPtr bs oldReq pa sa => rust_realloc_in_runtime_ctx m oldPtr bs oldReq pa sa hpl hctx hm)

private theorem finish_grow_u8_fresh_pool_in_runtime_ctx {onExit : ProcessOutcome → Prop}
    {pl : LinkPlacement} {ctx : SepProp} [SepPersistent ctx]
    (m : MallocngIface onExit pl) (outPtr : BitVec 64) (physAvail slotsAvail : Nat)
    (hpl : RuntimePlacement pl) (hctx : ctx ⊢ RuntimeLoadedCtx pl) (hm : ctx ⊢ m.Ctx) :
    AbiCallOk onExit (pl.atomAddr rtFgB7Atom.id) ctx
      (allocFinishGrowFreshPoolSpec (m.Heap physAvail slotsAvail)
        (fun req => m.Heap (physAvail - mallocPhysCost req) (slotsAvail - mallocSlotsCost req))
        m.Block
        (fun req _ => req ≤ MAX_MALLOC_REQ ∧ mallocPhysCost req ≤ physAvail ∧
          mallocSlotsCost req ≤ slotsAvail)
        outPtr m.mallocStackNeed) := by
  let pl' := pullPlacement0 pl fgB7IdMap id
  have hcore := alloc_finish_grow_fresh_pool_atom_ok (pl := pl')
    (m.Heap physAvail slotsAvail)
    (fun req => m.Heap (physAvail - mallocPhysCost req) (slotsAvail - mallocSlotsCost req))
    m.Block
    (fun req _ => req ≤ MAX_MALLOC_REQ ∧ mallocPhysCost req ≤ physAvail ∧
      mallocSlotsCost req ≤ slotsAvail)
    outPtr m.mallocStackNeed
    (Entails.trans (ctxAtom hctx (by unfold RuntimeLoadedCtx; sep_cancel)) (fgB7_retag pl))
    (by simpa [pl', pullPlacement0, fgB7IdMap] using hpl.ven_finish_grow_b7_shim)
    (by simpa [pl', pullPlacement0, fgB7IdMap] using hpl.ven_finish_grow_b7_alloc)
    (rust_no_alloc_shim_in_runtime_ctx (pl := pl) hpl hctx)
    ((runtimePoolOps m hpl hctx hm).rust_alloc_ok (physAvail, slotsAvail))
  simpa [pl', pullPlacement0, fgB7IdMap] using hcore

private theorem finish_grow_u8_realloc_pool_in_runtime_ctx {onExit : ProcessOutcome → Prop}
    {pl : LinkPlacement} {ctx : SepProp} [SepPersistent ctx]
    (m : MallocngIface onExit pl) (outPtr oldPtr : BitVec 64) (bs : List (BitVec 8))
    (physAvail slotsAvail : Nat)
    (hpl : RuntimePlacement pl) (hctx : ctx ⊢ RuntimeLoadedCtx pl) (hm : ctx ⊢ m.Ctx) :
    AbiCallOk onExit (pl.atomAddr rtFgB7Atom.id) ctx
      (allocFinishGrowReallocPoolSpec (m.Heap physAvail slotsAvail)
        (fun oldReq newReq => m.Heap (physAvail - reallocPhysCost newReq + freePhysRefund oldReq)
          (slotsAvail - reallocSlotsCost newReq))
        m.Block
        (fun _ newReq _ => newReq ≤ MAX_MALLOC_REQ ∧ reallocPhysCost newReq ≤ physAvail ∧
          reallocSlotsCost newReq ≤ slotsAvail)
        outPtr oldPtr bs (Nat.max 64 m.reallocStackNeed)) := by
  let pl' := pullPlacement0 pl fgB7IdMap id
  have hcore := alloc_finish_grow_realloc_pool_atom_ok (pl := pl')
    (m.Heap physAvail slotsAvail)
    (fun oldReq newReq => m.Heap (physAvail - reallocPhysCost newReq + freePhysRefund oldReq)
      (slotsAvail - reallocSlotsCost newReq))
    m.Block
    (fun _ newReq _ => newReq ≤ MAX_MALLOC_REQ ∧ reallocPhysCost newReq ≤ physAvail ∧
      reallocSlotsCost newReq ≤ slotsAvail)
    outPtr oldPtr bs (Nat.max 64 m.reallocStackNeed)
    (Entails.trans (ctxAtom hctx (by unfold RuntimeLoadedCtx; sep_cancel)) (fgB7_retag pl))
    (by simpa [pl', pullPlacement0, fgB7IdMap] using hpl.ven_finish_grow_b7_realloc)
    (fun oldReq => (runtimePoolOps m hpl hctx hm).rust_realloc_ok oldPtr bs oldReq (physAvail, slotsAvail))
  simpa [pl', pullPlacement0, fgB7IdMap] using hcore

theorem finish_grow_u8_fresh_in_runtime_ctx {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx]
    (m : MallocngIface onExit pl) (outPtr : BitVec 64) (physAvail slotsAvail : Nat)
    (hpl : RuntimePlacement pl) (hctx : ctx ⊢ RuntimeLoadedCtx pl) (hm : ctx ⊢ m.Ctx) :
    AbiCallOk onExit
      (pl.atomAddr rNvMs5_NtCshlmZ2E5RoO1_5alloc7raw_vecNtB5_11RawVecInner11finish_growB7Atom.id)
      ctx (finishGrowU8FreshSpec m.Heap m.Block outPtr physAvail slotsAvail m.mallocStackNeed) := by
  refine AbiCallOk.conseq (spec := allocFinishGrowFreshPoolSpec (m.Heap physAvail slotsAvail)
    (fun req => m.Heap (physAvail - mallocPhysCost req) (slotsAvail - mallocSlotsCost req))
    m.Block
    (fun req _ => req ≤ MAX_MALLOC_REQ ∧ mallocPhysCost req ≤ physAvail ∧
      mallocSlotsCost req ≤ slotsAvail)
    outPtr m.mallocStackNeed)
    (Nat.le_refl _) (fun rb => ?_) (fun rb rb' => ?_)
    (finish_grow_u8_fresh_pool_in_runtime_ctx m outPtr physAvail slotsAvail hpl hctx hm)
  · dsimp only [finishGrowU8FreshSpec, allocFinishGrowFreshPoolSpec]
    refine pure_sepConj_elim_left fun ⟨hx0, _, _, hout, hx1, h1, hmax, hp, hs⟩ => ?_
    exact pure_sepConj_intro_left ⟨hx0, hout, hx1, h1, Nat.le_trans hmax (by decide), hmax, hp, hs⟩
      Entails.rfl
  · dsimp only [finishGrowU8FreshSpec, allocFinishGrowFreshPoolSpec]
    refine Entails.trans ?_ (sepExists_intro _ rb'.x0); exact Entails.rfl

theorem finish_grow_u8_realloc_in_runtime_ctx {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx]
    (m : MallocngIface onExit pl) (outPtr oldPtr : BitVec 64) (bs : List (BitVec 8))
    (physAvail slotsAvail : Nat)
    (hpl : RuntimePlacement pl) (hctx : ctx ⊢ RuntimeLoadedCtx pl) (hm : ctx ⊢ m.Ctx) :
    AbiCallOk onExit
      (pl.atomAddr rNvMs5_NtCshlmZ2E5RoO1_5alloc7raw_vecNtB5_11RawVecInner11finish_growB7Atom.id)
      ctx (finishGrowU8ReallocSpec m.Heap m.Block outPtr oldPtr bs physAvail slotsAvail
        (Nat.max 64 m.reallocStackNeed)) := by
  refine AbiCallOk.conseq (spec := allocFinishGrowReallocPoolSpec (m.Heap physAvail slotsAvail)
    (fun oldReq newReq => m.Heap (physAvail - reallocPhysCost newReq + freePhysRefund oldReq)
      (slotsAvail - reallocSlotsCost newReq))
    m.Block
    (fun _ newReq _ => newReq ≤ MAX_MALLOC_REQ ∧ reallocPhysCost newReq ≤ physAvail ∧
      reallocSlotsCost newReq ≤ slotsAvail)
    outPtr oldPtr bs (Nat.max 64 m.reallocStackNeed))
    (Nat.le_refl _) (fun rb => ?_) (fun rb rb' => ?_)
    (finish_grow_u8_realloc_pool_in_runtime_ctx m outPtr oldPtr bs physAvail slotsAvail hpl hctx hm)
  · dsimp only [finishGrowU8ReallocSpec, allocFinishGrowReallocPoolSpec]
    refine pure_sepConj_elim_left fun ⟨hx0, _, _, hout, hx1, hx2, hold, hbs, hle, h1, hmax, hp, hs⟩ => ?_
    have hold1 : 1 ≤ rb.x1.toNat := by
      rcases Nat.eq_zero_or_pos rb.x1.toNat with h0 | hpos
      · exact False.elim (hx1 (BitVec.eq_of_toNat_eq (by simpa using h0)))
      · exact hpos
    exact pure_sepConj_intro_left
      ⟨hx0, hout, hx1, hx2, hold, hbs, hold1, hle, Nat.le_trans hmax (by decide), hmax, hp, hs⟩
      Entails.rfl
  · dsimp only [finishGrowU8ReallocSpec, allocFinishGrowReallocPoolSpec]
    refine Entails.trans ?_ (sepExists_intro _ rb'.x0); exact Entails.rfl

/-! ## 3. Shared V5 Helpers & `RawVec<u8>::grow_one` -/

private theorem abiCallOk_pack_x0 {onExit : ProcessOutcome → Prop} {addr : BitVec 64}
    {ctx : SepProp} {sn : Nat} (specOf : BitVec 64 → AbiSpec)
    (hSn : ∀ p, (specOf p).stackNeed = sn := by intro _; rfl)
    (h : ∀ p : BitVec 64, AbiCallOk onExit addr ctx (specOf p)) :
    AbiCallOk onExit addr ctx ⟨sn, fun rb => (specOf rb.x0).pre rb, fun rb rb' => (specOf rb.x0).post rb rb'⟩ := by
  apply AbiCallOk.of_exact_stack; intro rb hsp
  exact h rb.x0 rb sn hsp (Nat.le_of_eq (hSn rb.x0))

private theorem abiCallOk_false_pre {onExit : ProcessOutcome → Prop} {addr : BitVec 64}
    {ctx : SepProp} (sn : Nat) :
    AbiCallOk onExit addr ctx ⟨sn, fun _ => ⌜False⌝, fun _ _ => emp⟩ := by
  apply AbiCallOk.of_exact_stack; intro rb _
  refine AtomSep.Reaches.mono_pre (by sep_perm :
      ctx ∗ AtomSep.regsOwn rb ∗ AtomSep.StackBelow rb.sp sn ∗ ⌜False⌝ ⊢
      ⌜False⌝ ∗ (ctx ∗ AtomSep.regsOwn rb ∗ AtomSep.StackBelow rb.sp sn))
    (AtomSep.Reaches.pure_left False.elim)

private theorem grow_one_select_cap {oldCap minCap : Nat}
    (hMax : Nat.max (2 * oldCap) minCap < 2 ^ 63) :
    (if (BitVec.ofNat 64 minCap).ult (BitVec.ofNat 64 oldCap <<< 1) = true
     then BitVec.ofNat 64 oldCap <<< 1
     else BitVec.ofNat 64 minCap) = BitVec.ofNat 64 (Nat.max (2 * oldCap) minCap) := by
  have h1 : 2 * oldCap < 2 ^ 63 := Nat.lt_of_le_of_lt (Nat.le_max_left _ _) hMax
  have h2 : minCap < 2 ^ 63 := Nat.lt_of_le_of_lt (Nat.le_max_right _ _) hMax
  have hshl : BitVec.ofNat 64 oldCap <<< 1 = BitVec.ofNat 64 (2 * oldCap) := by bv_omega
  rw [hshl]
  have hm : (BitVec.ofNat 64 minCap).toNat = minCap := by
    rw [BitVec.toNat_ofNat]; exact Nat.mod_eq_of_lt (by omega)
  have hd : (BitVec.ofNat 64 (2 * oldCap)).toNat = 2 * oldCap := by
    rw [BitVec.toNat_ofNat]; exact Nat.mod_eq_of_lt (by omega)
  by_cases hlt : minCap < 2 * oldCap
  · have hult : (BitVec.ofNat 64 minCap).ult (BitVec.ofNat 64 (2 * oldCap)) = true := by
      rw [BitVec.ult, hm, hd]; exact decide_eq_true hlt
    simp [hult, Nat.max_eq_left (Nat.le_of_lt hlt)]
  · have hult : (BitVec.ofNat 64 minCap).ult (BitVec.ofNat 64 (2 * oldCap)) = false := by
      rw [BitVec.ult, hm, hd]; exact decide_eq_false hlt
    simp [hult, Nat.max_eq_right (Nat.le_of_not_lt hlt)]

private theorem ptsToUninit_split24_eq (p : BitVec 64) :
    ptsToUninit p 24 = (ptsToUninit p 8 ∗ ptsToUninit (p + 8#64) 8 ∗ ptsToUninit (p + 16#64) 8) := by
  have h1 := AtomSep.ptsToUninit_add (addr := p) (m := 8) (n := 16) (by decide)
  have h2 := AtomSep.ptsToUninit_add (addr := p + 8#64) (m := 8) (n := 8) (by decide)
  have hadd : p + 8#64 + 8#64 = p + 16#64 := by bv_omega
  rw [hadd] at h2; rw [h1, h2]

private theorem grow_one_u8_live_veneers (pl : LinkPlacement) (hpl : RuntimePlacement pl) :
    emp ⊢ AtomLiveVeneersLoaded
      rNvMs4_NtCshlmZ2E5RoO1_5alloc7raw_vecINtB5_6RawVechE8grow_oneB7Atom
      rtRawVecU8GrowOne_hints pl := by
  refine atomLiveVeneersLoaded_of_relocs fun r hr _ ⟨b, hb, hd, hlo, hhi⟩ => ?_
  have hoff : r.offset = 0x30 := by
    have hdec : ∀ r ∈ rNvMs4_NtCshlmZ2E5RoO1_5alloc7raw_vecINtB5_6RawVechE8grow_oneB7Atom.relocs,
        ∀ b ∈ rtRawVecU8GrowOne_hints.blocks,
          b.dead = false → b.off ≤ r.offset → r.offset < b.off + b.insnsLen * 4 →
            r.offset = 0x30 := by decide
    exact hdec r hr b hb hd hlo hhi
  rw [hoff]; exact hpl.ven_grow_one_u8_fg

private theorem grow_one_24_live_veneers (pl : LinkPlacement) (hpl : RuntimePlacement pl) :
    emp ⊢ AtomLiveVeneersLoaded
      rNvMs4_NtCshlmZ2E5RoO1_5alloc7raw_vecINtB5_6RawVecINtNtB7_3vec3VechEE8grow_oneCsiKaSbYLw9fL_3stdAtom
      rtRawVecVecGrowOne_hints pl := by
  refine atomLiveVeneersLoaded_of_relocs fun r hr _ ⟨b, hb, hd, hlo, hhi⟩ => ?_
  have hoff : r.offset = 0x38 := by
    have hdec : ∀ r ∈
        rNvMs4_NtCshlmZ2E5RoO1_5alloc7raw_vecINtB5_6RawVecINtNtB7_3vec3VechEE8grow_oneCsiKaSbYLw9fL_3stdAtom.relocs,
        ∀ b ∈ rtRawVecVecGrowOne_hints.blocks,
          b.dead = false → b.off ≤ r.offset → r.offset < b.off + b.insnsLen * 4 →
            r.offset = 0x38 := by decide
    exact hdec r hr b hb hd hlo hhi
  rw [hoff]; exact hpl.ven_grow_one_std_fg

private theorem string_clone_live_veneers (pl : LinkPlacement) (hpl : RuntimePlacement pl) :
    emp ⊢ AtomLiveVeneersLoaded
      rNvXs4_NtCshlmZ2E5RoO1_5alloc6stringNtB5_6StringNtNtCs2kXltWtc1W_4core5clone5Clone5cloneAtom
      rtStringClone_hints pl := by
  refine atomLiveVeneersLoaded_of_relocs fun r hr _ ⟨b, hb, hd, hlo, hhi⟩ => ?_
  have hoff : r.offset = 0x20 ∨ r.offset = 0x2c ∨ r.offset = 0x40 := by
    have hdec : ∀ r ∈
        rNvXs4_NtCshlmZ2E5RoO1_5alloc6stringNtB5_6StringNtNtCs2kXltWtc1W_4core5clone5Clone5cloneAtom.relocs,
        ∀ b ∈ rtStringClone_hints.blocks,
          b.dead = false → b.off ≤ r.offset → r.offset < b.off + b.insnsLen * 4 →
            r.offset = 0x20 ∨ r.offset = 0x2c ∨ r.offset = 0x40 := by decide
    exact hdec r hr b hb hd hlo hhi
  rcases hoff with h | h | h <;> rw [h]
  · exact hpl.ven_string_clone_shim
  · exact hpl.ven_string_clone_alloc
  · exact hpl.ven_string_clone_memcpy

theorem grow_one_u8_fresh_in_runtime_ctx {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx]
    (m : MallocngIface onExit pl) (selfPtr oldPtr : BitVec 64) (physAvail slotsAvail : Nat)
    (hpl : RuntimePlacement pl) (hctx : ctx ⊢ RuntimeLoadedCtx pl) (hm : ctx ⊢ m.Ctx) :
    AbiCallOk onExit (pl.symAddr growOneU8Sym) ctx
      (rawVecGrowOneU8FreshSpec m.Heap m.Block selfPtr oldPtr physAvail slotsAvail
        m.mallocStackNeed) := by
  rw [hpl.sym_grow_one_u8]
  let fgSpec := fun outPtr => allocFinishGrowFreshPoolSpec (m.Heap physAvail slotsAvail)
    (fun req => m.Heap (physAvail - mallocPhysCost req) (slotsAvail - mallocSlotsCost req))
    m.Block (fun req _ => req ≤ MAX_MALLOC_REQ ∧ mallocPhysCost req ≤ physAvail ∧
      mallocSlotsCost req ≤ slotsAvail) outPtr m.mallocStackNeed
  let fgOk := abiCallOk_pack_x0 fgSpec (fun _ => rfl)
    (fun outPtr => finish_grow_u8_fresh_pool_in_runtime_ctx m outPtr physAvail slotsAvail hpl hctx hm)
  let callerSpec := rawVecGrowOneU8FreshSpec m.Heap m.Block selfPtr oldPtr physAvail slotsAvail
    m.mallocStackNeed
  refine abiCallOk_of_midFn_ext (ccTable := rtRawVecU8GrowOne_ccTable) 1 0 1 1 rtRawVecU8GrowOne_l2
    [ Arm64ExtCallee.ofAbiCallOk 0 1 4 1 (pl.atomAddr rtFgB7Atom.id)
        (fun args => match args with
          | [outPtr, x1, x2, x3] => (fgSpec outPtr).pre (regsOfGprList [outPtr, x1, x2, x3])
          | _ => ⌜False⌝)
        (fun args rets => match args, rets with
          | [outPtr, x1, x2, x3], [newPtr] =>
            (fgSpec outPtr).post (regsOfGprList [outPtr, x1, x2, x3]) (regsOfGprList [newPtr])
          | _, _ => ⌜False⌝)
        (fun _ => Entails.rfl) (fun _ _ => Entails.rfl) fgOk ]
    (64 + (32 + m.mallocStackNeed))
    (fun args => match args with | [x0] => callerSpec.pre (regsOfGprList [x0]) | _ => ⌜False⌝)
    (fun _ _ => callerSpec.post default default)
    (fun _ => Entails.rfl) (fun _ _ => Entails.rfl)
    (fun envCtx _ _ _ hEnvCalls =>
      rtRawVecU8GrowOne_lowerSoundWith_liveVeneers onExit pl ctx envCtx (32 + m.mallocStackNeed) _
        (ctxAtom hctx (by unfold RuntimeLoadedCtx; sep_cancel))
        (Entails.trans ctx_entails_emp (grow_one_u8_live_veneers pl hpl))
        (by intro d hd; simp [rtRawVecU8GrowOne_hints] at hd; subst hd; exact Nat.le_refl _)
        (Arm64ExtCallee.lowerCallsBridge hEnvCalls (by
          intro d hd; simp [rtRawVecU8GrowOne_hints] at hd; subst hd
          refine ⟨rfl, rfl, ?_⟩
          simp only [Arm64ExtCallee.symAddrOf, Arm64ExtCallee.ofAbiCallOk,
            AtomSep.ObjLink.LinkPlacement.resolveTarget_atom_zero, rtFgB7Atom]; rfl)))
    (fun xs _ => by
      match xs with
      | [x0] =>
        dsimp only [callerSpec, rawVecGrowOneU8FreshSpec, regsOfGprList]
        refine ctx_pure_elim fun ⟨rfl, _, _, _, hp, hs⟩ => ?_
        prog_inline; intro ab _
        prog_alloca_split (ab 0) into [8, 24]
        refine keep_pure_mid fun hab32 => ?_
        prog_steps
        prog_ext_call! => newPtr
        · dsimp only [fgSpec, allocFinishGrowFreshPoolSpec, regsOfGprList]
          have h8 : (if (8#64).ult (0#64 <<< 1) = true then 0#64 <<< 1 else 8#64) = 8#64 := by decide
          rw [h8]
          exact ⟨rfl, by dsimp only at hab32; bv_omega, rfl, by decide, by decide, by decide, hp, hs⟩
        dsimp only [fgSpec, allocFinishGrowFreshPoolSpec, regsOfGprList]
        prog_steps; prog_reclaim
        have h8 : (if (8#64).ult (0#64 <<< 1) = true then 0#64 <<< 1 else 8#64) = 8#64 := by decide
        rw [h8]
        dsimp only [ProofLib.Arm64.V4.Bridges.matchGprList, Val.encodeLE, ptsToU64]
        refine Entails.trans ?_ (sepExists_intro _ newPtr); sep_cancel)
    (hStack := by dsimp only [callerSpec, rawVecGrowOneU8FreshSpec]; omega)

theorem grow_one_u8_realloc_in_runtime_ctx {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx]
    (m : MallocngIface onExit pl) (selfPtr oldPtr : BitVec 64) (oldCap : Nat) (bs : List (BitVec 8))
    (physAvail slotsAvail : Nat)
    (hpl : RuntimePlacement pl) (hctx : ctx ⊢ RuntimeLoadedCtx pl) (hm : ctx ⊢ m.Ctx) :
    AbiCallOk onExit (pl.symAddr growOneU8Sym) ctx
      (rawVecGrowOneU8ReallocSpec m.Heap m.Block selfPtr oldPtr oldCap bs physAvail slotsAvail
        (Nat.max 64 m.reallocStackNeed)) := by
  rw [hpl.sym_grow_one_u8]
  let fgSpec := fun outPtr => allocFinishGrowReallocPoolSpec (m.Heap physAvail slotsAvail)
    (fun oldReq newReq => m.Heap (physAvail - reallocPhysCost newReq + freePhysRefund oldReq)
      (slotsAvail - reallocSlotsCost newReq))
    m.Block (fun _ newReq _ => newReq ≤ MAX_MALLOC_REQ ∧ reallocPhysCost newReq ≤ physAvail ∧
      reallocSlotsCost newReq ≤ slotsAvail) outPtr oldPtr bs (Nat.max 64 m.reallocStackNeed)
  let fgOk := abiCallOk_pack_x0 fgSpec (fun _ => rfl)
    (fun outPtr => finish_grow_u8_realloc_pool_in_runtime_ctx m outPtr oldPtr bs physAvail slotsAvail
      hpl hctx hm)
  let callerSpec := rawVecGrowOneU8ReallocSpec m.Heap m.Block selfPtr oldPtr oldCap bs physAvail
    slotsAvail (Nat.max 64 m.reallocStackNeed)
  refine abiCallOk_of_midFn_ext (ccTable := rtRawVecU8GrowOne_ccTable) 1 0 1 1 rtRawVecU8GrowOne_l2
    [ Arm64ExtCallee.ofAbiCallOk 0 1 4 1 (pl.atomAddr rtFgB7Atom.id)
        (fun args => match args with
          | [outPtr, x1, x2, x3] => (fgSpec outPtr).pre (regsOfGprList [outPtr, x1, x2, x3])
          | _ => ⌜False⌝)
        (fun args rets => match args, rets with
          | [outPtr, x1, x2, x3], [newPtr] =>
            (fgSpec outPtr).post (regsOfGprList [outPtr, x1, x2, x3]) (regsOfGprList [newPtr])
          | _, _ => ⌜False⌝)
        (fun _ => Entails.rfl)
        (fun _ _ => Entails.rfl) fgOk ]
    (64 + (32 + Nat.max 64 m.reallocStackNeed))
    (fun args => match args with | [x0] => callerSpec.pre (regsOfGprList [x0]) | _ => ⌜False⌝)
    (fun _ _ => callerSpec.post default default)
    (fun _ => Entails.rfl) (fun _ _ => Entails.rfl)
    (fun envCtx _ _ _ hEnvCalls =>
      rtRawVecU8GrowOne_lowerSoundWith_liveVeneers onExit pl ctx envCtx
        (32 + Nat.max 64 m.reallocStackNeed) _
        (ctxAtom hctx (by unfold RuntimeLoadedCtx; sep_cancel))
        (Entails.trans ctx_entails_emp (grow_one_u8_live_veneers pl hpl))
        (by intro d hd; simp [rtRawVecU8GrowOne_hints] at hd; subst hd; exact Nat.le_refl _)
        (Arm64ExtCallee.lowerCallsBridge hEnvCalls (by
          intro d hd; simp [rtRawVecU8GrowOne_hints] at hd; subst hd
          refine ⟨rfl, rfl, ?_⟩
          simp only [Arm64ExtCallee.symAddrOf, Arm64ExtCallee.ofAbiCallOk,
            AtomSep.ObjLink.LinkPlacement.resolveTarget_atom_zero, rtFgB7Atom]; rfl)))
    (fun xs _ => by
      match xs with
      | [x0] =>
        dsimp only [callerSpec, rawVecGrowOneU8ReallocSpec, regsOfGprList]
        refine ctx_pure_elim fun ⟨rfl, _, _, _, hpos, hold, hbs, hmax, hp, hs⟩ => ?_
        have hMax63 : Nat.max (2 * oldCap) 8 < 2 ^ 63 := Nat.lt_of_le_of_lt hmax (by decide)
        have hOldLt : oldCap < 2 ^ 63 := by
          have hle : 2 * oldCap ≤ Nat.max (2 * oldCap) 8 := Nat.le_max_left _ _
          exact Nat.lt_of_le_of_lt (by omega) hMax63
        have hOldToNat : (BitVec.ofNat 64 oldCap).toNat = oldCap := by
          rw [BitVec.toNat_ofNat]; exact Nat.mod_eq_of_lt (Nat.lt_trans hOldLt (by decide))
        have hNewToNat : (BitVec.ofNat 64 (Nat.max (2 * oldCap) 8)).toNat =
            Nat.max (2 * oldCap) 8 := by
          rw [BitVec.toNat_ofNat]; exact Nat.mod_eq_of_lt (Nat.lt_trans hMax63 (by decide))
        have hSel := grow_one_select_cap (oldCap := oldCap) (minCap := 8) hMax63
        prog_inline; intro ab _
        prog_alloca_split (ab 0) into [8, 24]
        refine keep_pure_mid fun hab32 => ?_
        prog_steps
        rw [show oldCap.sub bs.length = (BitVec.ofNat 64 oldCap).toNat - bs.length from by rw [hOldToNat]; rfl,
          show m.Block oldPtr oldCap = m.Block oldPtr (BitVec.ofNat 64 oldCap).toNat from by rw [hOldToNat]]
        prog_ext_call! => newPtr
        · dsimp only [fgSpec, allocFinishGrowReallocPoolSpec, regsOfGprList]
          rw [hSel, hOldToNat, hNewToNat]
          refine ⟨rfl, by dsimp only at hab32; bv_omega, ?_, rfl, hold, hbs, by omega,
            by have : 2 * oldCap ≤ Nat.max (2 * oldCap) 8 := Nat.le_max_left _ _; omega,
            Nat.le_trans hmax (by decide), hmax, hp, hs⟩
          intro h0; have := congrArg BitVec.toNat h0; rw [hOldToNat] at this
          have hz : (0#64 : BitVec 64).toNat = 0 := rfl; omega
        dsimp only [fgSpec, allocFinishGrowReallocPoolSpec, regsOfGprList]
        prog_steps; prog_reclaim
        rw [hSel, hOldToNat, hNewToNat]
        dsimp only [ProofLib.Arm64.V4.Bridges.matchGprList, Val.encodeLE, ptsToU64]
        refine Entails.trans ?_ (sepExists_intro _ newPtr); sep_cancel)
    (hStack := by dsimp only [callerSpec, rawVecGrowOneU8ReallocSpec]; omega)

/-! ## 4. `RawVec<Vec<u8>>::grow_one` & `RawVec<String>::grow_one` -/

private theorem grow_one_24_fresh_atom_ok {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx]
    (m : MallocngIface onExit pl) (selfPtr oldPtr : BitVec 64) (physAvail slotsAvail : Nat)
    (hpl : RuntimePlacement pl) (hctx : ctx ⊢ RuntimeLoadedCtx pl) (hm : ctx ⊢ m.Ctx) :
    AbiCallOk onExit
      (pl.atomAddr rNvMs4_NtCshlmZ2E5RoO1_5alloc7raw_vecINtB5_6RawVecINtNtB7_3vec3VechEE8grow_oneCsiKaSbYLw9fL_3stdAtom.id)
      ctx (rawVecGrowOne24FreshSpec m.Heap m.Block selfPtr oldPtr physAvail slotsAvail
        m.mallocStackNeed) := by
  let fgSpec := fun outPtr => finishGrowFreshSpec m.Heap m.Block outPtr physAvail slotsAvail
    m.mallocStackNeed
  let fgStdOk := abiCallOk_pack_x0 fgSpec (fun _ => rfl) (fun outPtr => by
    have h := finish_grow_fresh_atom_ok m outPtr physAvail slotsAvail m.mallocStackNeed
      (ctxAtom hctx (by unfold RuntimeLoadedCtx; sep_cancel))
      hpl.ven_finish_grow_std_shim hpl.ven_finish_grow_std_alloc
      (rust_no_alloc_shim_in_runtime_ctx hpl hctx)
      (rust_alloc_in_runtime_ctx m physAvail slotsAvail hpl hctx hm)
    rw [← hpl.alias_finish_grow_std] at h; exact h)
  let callerSpec := rawVecGrowOne24FreshSpec m.Heap m.Block selfPtr oldPtr physAvail slotsAvail
    m.mallocStackNeed
  refine abiCallOk_of_midFn_ext (ccTable := rtRawVecVecGrowOne_ccTable) 1 0 1 0 rtRawVecVecGrowOne_l2
    [ Arm64ExtCallee.ofAbiCallOk 0 1 6 0
        (pl.atomAddr LibsignalBinary.Generated.Runtime.rNvMs5_NtCshlmZ2E5RoO1_5alloc7raw_vecNtB5_11RawVecInner11finish_growCsiKaSbYLw9fL_3stdAtom.id)
        (fun args => match args with
          | [outPtr, x1, x2, x3, x4, x5] => (fgSpec outPtr).pre (regsOfGprList [outPtr, x1, x2, x3, x4, x5])
          | _ => ⌜False⌝)
        (fun args _ => match args with
          | [outPtr, x1, x2, x3, x4, x5] =>
            ∃ₛ newPtr : BitVec 64,
              (fgSpec outPtr).post (regsOfGprList [outPtr, x1, x2, x3, x4, x5]) (regsOfGprList [newPtr])
          | _ => ⌜False⌝)
        (fun _ => Entails.rfl)
        (fun rb rb' => by
          dsimp only [aapcs64GprVals, regsOfGprList, fgSpec, finishGrowFreshSpec]
          refine Entails.trans ?_ (sepExists_intro _ rb'.x0); exact Entails.rfl)
        fgStdOk ]
    (64 + (48 + m.mallocStackNeed))
    (fun args => match args with | [x0] => callerSpec.pre (regsOfGprList [x0]) | _ => ⌜False⌝)
    (fun _ _ => callerSpec.post default default)
    (fun _ => Entails.rfl) (fun _ _ => Entails.rfl)
    (fun envCtx _ _ _ hEnvCalls =>
      rtRawVecVecGrowOne_lowerSoundWith_liveVeneers onExit pl ctx envCtx
        (48 + m.mallocStackNeed) _
        (ctxAtom hctx (by unfold RuntimeLoadedCtx; sep_cancel))
        (Entails.trans ctx_entails_emp (grow_one_24_live_veneers pl hpl))
        (by intro d hd; simp [rtRawVecVecGrowOne_hints] at hd; subst hd; exact Nat.le_refl _)
        (Arm64ExtCallee.lowerCallsBridge hEnvCalls (by
          intro d hd; simp [rtRawVecVecGrowOne_hints] at hd; subst hd
          refine ⟨rfl, rfl, ?_⟩
          simp only [Arm64ExtCallee.symAddrOf, Arm64ExtCallee.ofAbiCallOk,
            AtomSep.ObjLink.LinkPlacement.resolveTarget_atom_zero]; rfl)))
    (fun xs _ => by
      match xs with
      | [x0] =>
        dsimp only [callerSpec, rawVecGrowOne24FreshSpec, regsOfGprList]
        refine ctx_pure_elim fun ⟨rfl, _, _, _, hp, hs⟩ => ?_
        prog_inline; intro ab _
        prog_alloca_split (ab 0) into [8, 24]
        refine keep_pure_mid fun hab32 => ?_
        prog_steps
        prog_ext_call! => _
        · dsimp only [fgSpec, finishGrowFreshSpec, regsOfGprList]
          have h4 : (if (4#64).ult (0#64 <<< 1) = true then 0#64 <<< 1 else 4#64) = 4#64 := by decide
          rw [h4]
          exact ⟨rfl, by dsimp only at hab32; bv_omega, rfl, by decide, by decide, by decide, by decide, hp, hs⟩
        refine sepExists_left_elim fun newPtr => ?_
        dsimp only [fgSpec, finishGrowFreshSpec, regsOfGprList]
        prog_steps; prog_reclaim
        have h4 : (if (4#64).ult (0#64 <<< 1) = true then 0#64 <<< 1 else 4#64) = 4#64 := by decide
        rw [h4]
        dsimp only [ProofLib.Arm64.V4.Bridges.matchGprList, Val.encodeLE, ptsToU64]
        refine Entails.trans ?_ (sepExists_intro _ newPtr); sep_cancel)
    (hStack := by dsimp only [callerSpec, rawVecGrowOne24FreshSpec]; omega)

private theorem grow_one_24_realloc_atom_ok {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx]
    (m : MallocngIface onExit pl) (selfPtr oldPtr : BitVec 64) (oldCap : Nat) (bs : List (BitVec 8))
    (physAvail slotsAvail : Nat)
    (hpl : RuntimePlacement pl) (hctx : ctx ⊢ RuntimeLoadedCtx pl) (hm : ctx ⊢ m.Ctx) :
    AbiCallOk onExit
      (pl.atomAddr rNvMs4_NtCshlmZ2E5RoO1_5alloc7raw_vecINtB5_6RawVecINtNtB7_3vec3VechEE8grow_oneCsiKaSbYLw9fL_3stdAtom.id)
      ctx (rawVecGrowOne24ReallocSpec m.Heap m.Block selfPtr oldPtr oldCap bs physAvail slotsAvail
        (Nat.max 64 m.reallocStackNeed)) := by
  let fgSpec := fun outPtr => finishGrowReallocSpec m.Heap m.Block outPtr oldPtr bs physAvail
    slotsAvail (Nat.max 64 m.reallocStackNeed)
  let fgStdOk := abiCallOk_pack_x0 fgSpec (fun _ => rfl) (fun outPtr => by
    have h := finish_grow_realloc_atom_ok m outPtr oldPtr bs physAvail slotsAvail
      (Nat.max 64 m.reallocStackNeed)
      (ctxAtom hctx (by unfold RuntimeLoadedCtx; sep_cancel))
      hpl.ven_finish_grow_std_realloc
      (fun oldReq => rust_realloc_in_runtime_ctx m oldPtr bs oldReq physAvail slotsAvail hpl hctx hm)
    rw [← hpl.alias_finish_grow_std] at h; exact h)
  let callerSpec := rawVecGrowOne24ReallocSpec m.Heap m.Block selfPtr oldPtr oldCap bs physAvail
    slotsAvail (Nat.max 64 m.reallocStackNeed)
  refine abiCallOk_of_midFn_ext (ccTable := rtRawVecVecGrowOne_ccTable) 1 0 1 0 rtRawVecVecGrowOne_l2
    [ Arm64ExtCallee.ofAbiCallOk 0 1 6 0
        (pl.atomAddr LibsignalBinary.Generated.Runtime.rNvMs5_NtCshlmZ2E5RoO1_5alloc7raw_vecNtB5_11RawVecInner11finish_growCsiKaSbYLw9fL_3stdAtom.id)
        (fun args => match args with
          | [outPtr, x1, x2, x3, x4, x5] => (fgSpec outPtr).pre (regsOfGprList [outPtr, x1, x2, x3, x4, x5])
          | _ => ⌜False⌝)
        (fun args _ => match args with
          | [outPtr, x1, x2, x3, x4, x5] =>
            ∃ₛ newPtr : BitVec 64,
              (fgSpec outPtr).post (regsOfGprList [outPtr, x1, x2, x3, x4, x5]) (regsOfGprList [newPtr])
          | _ => ⌜False⌝)
        (fun _ => Entails.rfl)
        (fun rb rb' => by
          dsimp only [aapcs64GprVals, regsOfGprList, fgSpec, finishGrowReallocSpec]
          refine Entails.trans ?_ (sepExists_intro _ rb'.x0); exact Entails.rfl)
        fgStdOk ]
    (64 + (48 + Nat.max 64 m.reallocStackNeed))
    (fun args => match args with | [x0] => callerSpec.pre (regsOfGprList [x0]) | _ => ⌜False⌝)
    (fun _ _ => callerSpec.post default default)
    (fun _ => Entails.rfl) (fun _ _ => Entails.rfl)
    (fun envCtx _ _ _ hEnvCalls =>
      rtRawVecVecGrowOne_lowerSoundWith_liveVeneers onExit pl ctx envCtx
        (48 + Nat.max 64 m.reallocStackNeed) _
        (ctxAtom hctx (by unfold RuntimeLoadedCtx; sep_cancel))
        (Entails.trans ctx_entails_emp (grow_one_24_live_veneers pl hpl))
        (by intro d hd; simp [rtRawVecVecGrowOne_hints] at hd; subst hd; exact Nat.le_refl _)
        (Arm64ExtCallee.lowerCallsBridge hEnvCalls (by
          intro d hd; simp [rtRawVecVecGrowOne_hints] at hd; subst hd
          refine ⟨rfl, rfl, ?_⟩
          simp only [Arm64ExtCallee.symAddrOf, Arm64ExtCallee.ofAbiCallOk,
            AtomSep.ObjLink.LinkPlacement.resolveTarget_atom_zero]; rfl)))
    (fun xs _ => by
      match xs with
      | [x0] =>
        dsimp only [callerSpec, rawVecGrowOne24ReallocSpec, regsOfGprList]
        refine ctx_pure_elim fun ⟨rfl, _, _, _, hpos, hold, hbs, hmax, hp, hs⟩ => ?_
        have hMax63 : Nat.max (2 * oldCap) 4 < 2 ^ 63 := by
          have : 24 * Nat.max (2 * oldCap) 4 ≤ MAX_MALLOC_REQ := hmax
          have hM : MAX_MALLOC_REQ < 2 ^ 63 := by decide
          omega
        have hOldLt : oldCap < 2 ^ 63 := by
          have hle : 2 * oldCap ≤ Nat.max (2 * oldCap) 4 := Nat.le_max_left _ _
          exact Nat.lt_of_le_of_lt (by omega) hMax63
        have hOldToNat : (BitVec.ofNat 64 oldCap).toNat = oldCap := by
          rw [BitVec.toNat_ofNat]; exact Nat.mod_eq_of_lt (Nat.lt_trans hOldLt (by decide))
        have hNewToNat : (BitVec.ofNat 64 (Nat.max (2 * oldCap) 4)).toNat =
            Nat.max (2 * oldCap) 4 := by
          rw [BitVec.toNat_ofNat]; exact Nat.mod_eq_of_lt (Nat.lt_trans hMax63 (by decide))
        have hSel := grow_one_select_cap (oldCap := oldCap) (minCap := 4) hMax63
        have h24 : (24#64 : BitVec 64).toNat = 24 := rfl
        have hOldReqEq : (24#64 : BitVec 64).toNat * (BitVec.ofNat 64 oldCap).toNat = 24 * oldCap := by
          rw [h24, hOldToNat]
        prog_inline; intro ab _
        prog_alloca_split (ab 0) into [8, 24]
        refine keep_pure_mid fun hab32 => ?_
        prog_steps
        rw [show (24 * oldCap).sub bs.length = 24 * oldCap - bs.length from rfl, ← hOldReqEq]
        prog_ext_call! => _
        · dsimp only [fgSpec, finishGrowReallocSpec, regsOfGprList]
          rw [hSel, h24, hOldToNat, hNewToNat]
          refine ⟨rfl, by dsimp only at hab32; bv_omega, ?_, rfl, hold, hbs,
            by have : 2 * oldCap ≤ Nat.max (2 * oldCap) 4 := Nat.le_max_left _ _; omega,
            by have : 4 ≤ Nat.max (2 * oldCap) 4 := Nat.le_max_right _ _; omega,
            hmax, by decide,
            by have h8 : (8#64 : BitVec 64).toNat = 8 := rfl
               have : 4 ≤ Nat.max (2 * oldCap) 4 := Nat.le_max_right _ _; omega,
            hp, hs⟩
          intro h0; have := congrArg BitVec.toNat h0; rw [hOldToNat] at this
          have hz : (0#64 : BitVec 64).toNat = 0 := rfl; omega
        refine sepExists_left_elim fun newPtr => ?_
        dsimp only [fgSpec, finishGrowReallocSpec, regsOfGprList]
        prog_steps; prog_reclaim
        rw [hSel, hOldToNat, hNewToNat, h24]
        dsimp only [ProofLib.Arm64.V4.Bridges.matchGprList, Val.encodeLE, ptsToU64]
        refine Entails.trans ?_ (sepExists_intro _ newPtr); sep_cancel)
    (hStack := by dsimp only [callerSpec, rawVecGrowOne24ReallocSpec]; omega)

theorem grow_one_vec_u8_fresh_in_runtime_ctx {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx]
    (m : MallocngIface onExit pl) (selfPtr oldPtr : BitVec 64) (physAvail slotsAvail : Nat)
    (hpl : RuntimePlacement pl) (hctx : ctx ⊢ RuntimeLoadedCtx pl) (hm : ctx ⊢ m.Ctx) :
    AbiCallOk onExit (pl.symAddr growOneVecU8Sym) ctx
      (rawVecGrowOne24FreshSpec m.Heap m.Block selfPtr oldPtr physAvail slotsAvail
        m.mallocStackNeed) := by
  rw [hpl.sym_grow_one_vec_u8]
  exact grow_one_24_fresh_atom_ok m selfPtr oldPtr physAvail slotsAvail hpl hctx hm

theorem grow_one_vec_u8_realloc_in_runtime_ctx {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx]
    (m : MallocngIface onExit pl) (selfPtr oldPtr : BitVec 64) (oldCap : Nat) (bs : List (BitVec 8))
    (physAvail slotsAvail : Nat)
    (hpl : RuntimePlacement pl) (hctx : ctx ⊢ RuntimeLoadedCtx pl) (hm : ctx ⊢ m.Ctx) :
    AbiCallOk onExit (pl.symAddr growOneVecU8Sym) ctx
      (rawVecGrowOne24ReallocSpec m.Heap m.Block selfPtr oldPtr oldCap bs physAvail slotsAvail
        (Nat.max 64 m.reallocStackNeed)) := by
  rw [hpl.sym_grow_one_vec_u8]
  exact grow_one_24_realloc_atom_ok m selfPtr oldPtr oldCap bs physAvail slotsAvail hpl hctx hm

theorem grow_one_string_fresh_in_runtime_ctx {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx]
    (m : MallocngIface onExit pl) (selfPtr oldPtr : BitVec 64) (physAvail slotsAvail : Nat)
    (hpl : RuntimePlacement pl) (hctx : ctx ⊢ RuntimeLoadedCtx pl) (hm : ctx ⊢ m.Ctx) :
    AbiCallOk onExit (pl.symAddr growOneStringSym) ctx
      (rawVecGrowOne24FreshSpec m.Heap m.Block selfPtr oldPtr physAvail slotsAvail
        m.mallocStackNeed) := by
  rw [hpl.sym_grow_one_string]
  exact grow_one_24_fresh_atom_ok m selfPtr oldPtr physAvail slotsAvail hpl hctx hm

theorem grow_one_string_realloc_in_runtime_ctx {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx]
    (m : MallocngIface onExit pl) (selfPtr oldPtr : BitVec 64) (oldCap : Nat) (bs : List (BitVec 8))
    (physAvail slotsAvail : Nat)
    (hpl : RuntimePlacement pl) (hctx : ctx ⊢ RuntimeLoadedCtx pl) (hm : ctx ⊢ m.Ctx) :
    AbiCallOk onExit (pl.symAddr growOneStringSym) ctx
      (rawVecGrowOne24ReallocSpec m.Heap m.Block selfPtr oldPtr oldCap bs physAvail slotsAvail
        (Nat.max 64 m.reallocStackNeed)) := by
  rw [hpl.sym_grow_one_string]
  exact grow_one_24_realloc_atom_ok m selfPtr oldPtr oldCap bs physAvail slotsAvail hpl hctx hm

/-! ## 5. `<String as Clone>::clone` -/

theorem string_clone_empty_in_runtime_ctx {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx]
    (srcPtr sretPtr : BitVec 64) (dqHdr : Dfrac)
    (hpl : RuntimePlacement pl) (hctx : ctx ⊢ RuntimeLoadedCtx pl) :
    AbiCallOk onExit (pl.symAddr stringCloneSym) ctx (stringCloneEmptySpec srcPtr sretPtr dqHdr) := by
  rw [hpl.sym_string_clone]
  let callerSpec := stringCloneEmptySpec srcPtr sretPtr dqHdr
  refine abiCallOk_of_midFn_ext_sret_first (ccTable := rtStringClone_ccTable) 3 0 1
    (cc := rtStringClone_cc) rtStringClone_l2
    [ Arm64ExtCallee.ofAbiCallOk 0 1 0 0 (pl.symAddr rustNoAllocShimSym)
        (fun _ => ⌜False⌝) (fun _ _ => emp) (fun _ => Entails.rfl) (fun _ _ => Entails.rfl)
        (abiCallOk_false_pre 0),
      Arm64ExtCallee.ofAbiCallOk 1 2 2 1 (pl.symAddr rustAllocSym)
        (fun _ => ⌜False⌝) (fun _ _ => emp) (fun _ => Entails.rfl) (fun _ _ => Entails.rfl)
        (abiCallOk_false_pre 0),
      Arm64ExtCallee.ofAbiCallOk 2 3 3 1 (pl.symAddr "memcpy")
        (fun _ => ⌜False⌝) (fun _ _ => emp) (fun _ => Entails.rfl) (fun _ _ => Entails.rfl)
        (abiCallOk_false_pre 0) ]
    48
    (fun sret args => match args with
      | [src] => callerSpec.pre { (default : MachineRegs) with x8 := sret, x0 := src }
      | _ => ⌜False⌝)
    (fun _ _ => callerSpec.post default default)
    (fun _ => Entails.rfl) (fun _ _ => Entails.rfl)
    (fun envCtx _ _ _ hEnvCalls =>
      rtStringClone_lowerSoundWith_liveVeneers onExit pl ctx envCtx 0 _
        (ctxAtom hctx (by unfold RuntimeLoadedCtx; sep_cancel))
        (Entails.trans ctx_entails_emp (string_clone_live_veneers pl hpl))
        (by intro d hd; simp [rtStringClone_hints] at hd; rcases hd with rfl | rfl | rfl <;> exact Nat.le_refl 0)
        (Arm64ExtCallee.lowerCallsBridge hEnvCalls (by
          intro d hd; simp [rtStringClone_hints] at hd
          rcases hd with rfl | rfl | rfl <;> refine ⟨rfl, rfl, ?_⟩ <;>
            simp [Arm64ExtCallee.symAddrOf, Arm64ExtCallee.ofAbiCallOk,
              AtomSep.ObjLink.LinkPlacement.resolveTarget,
              AtomSep.ObjLink.LinkPlacement.targetBase, rustNoAllocShimSym, rustAllocSym])))
    (fun sret xs _ => by
      match xs with
      | [src] =>
        dsimp only [callerSpec, stringCloneEmptySpec]
        refine ctx_pure_elim fun ⟨rfl, rfl, _, _, _, _, _, _⟩ => ?_
        rw [ptsToUninit_split24_eq]
        prog_inline; intro ab _
        prog_steps; change _ ⊢ _
        dsimp only [ProofLib.Arm64.V4.Bridges.matchGprList, Val.encodeLE, ptsToU64]
        sep_cancel)
    (hStack := by dsimp only [callerSpec, stringCloneEmptySpec]; omega)

theorem string_clone_nonempty_in_runtime_ctx {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx]
    (m : MallocngIface onExit pl) (srcPtr srcBufPtr sretPtr : BitVec 64)
    (dqHdr dqBuf : Dfrac) (bs : List (BitVec 8)) (physAvail slotsAvail : Nat)
    (hpl : RuntimePlacement pl) (hctx : ctx ⊢ RuntimeLoadedCtx pl) (hm : ctx ⊢ m.Ctx) :
    AbiCallOk onExit (pl.symAddr stringCloneSym) ctx
      (stringCloneNonemptySpec m.Heap m.Block srcPtr srcBufPtr sretPtr dqHdr dqBuf bs
        physAvail slotsAvail m.mallocStackNeed) := by
  rw [hpl.sym_string_clone]
  let allocSpec := rdlAllocSpec m.Heap m.Block physAvail slotsAvail m.mallocStackNeed
  let mcSpec := memcpyUninitSpec dqBuf bs
  let callerSpec := stringCloneNonemptySpec m.Heap m.Block srcPtr srcBufPtr sretPtr dqHdr dqBuf bs
    physAvail slotsAvail m.mallocStackNeed
  have hmemcpy : AbiCallOk onExit (pl.symAddr "memcpy") ctx mcSpec :=
    AbiCallOk.mono_ctx (ctxAtom hctx (by unfold RuntimeLoadedCtx; sep_cancel))
      (memcpy_uninit_sym_ok dqBuf bs hpl.sym_memcpy)
  refine abiCallOk_of_midFn_ext_sret_first (ccTable := rtStringClone_ccTable) 3 0 1
    (cc := rtStringClone_cc) rtStringClone_l2
    [ Arm64ExtCallee.ofAbiCallOk 0 1 0 0 (pl.symAddr rustNoAllocShimSym)
        (fun _ => emp) (fun _ _ => emp) (fun _ => Entails.rfl) (fun _ _ => Entails.rfl)
        (rust_no_alloc_shim_in_runtime_ctx hpl hctx),
      Arm64ExtCallee.ofAbiCallOk 1 2 2 1 (pl.symAddr rustAllocSym)
        (fun args => match args with
          | [sz, al] => allocSpec.pre (regsOfGprList [sz, al]) | _ => ⌜False⌝)
        (fun args rets => match args, rets with
          | [sz, al], [ptr] => allocSpec.post (regsOfGprList [sz, al]) (regsOfGprList [ptr])
          | _, _ => ⌜False⌝)
        (fun _ => Entails.rfl) (fun _ _ => Entails.rfl)
        (rust_alloc_in_runtime_ctx m physAvail slotsAvail hpl hctx hm),
      Arm64ExtCallee.ofAbiCallOk 2 3 3 1 (pl.symAddr "memcpy")
        (fun args => match args with
          | [dst, src, len] => mcSpec.pre (regsOfGprList [dst, src, len]) | _ => ⌜False⌝)
        (fun args rets => match args, rets with
          | [dst, src, len], [ret] => mcSpec.post (regsOfGprList [dst, src, len]) (regsOfGprList [ret])
          | _, _ => ⌜False⌝)
        (fun _ => Entails.rfl) (fun _ _ => Entails.rfl) hmemcpy ]
    (48 + m.mallocStackNeed)
    (fun sret args => match args with
      | [src] => callerSpec.pre { (default : MachineRegs) with x8 := sret, x0 := src }
      | _ => ⌜False⌝)
    (fun _ _ => callerSpec.post default default)
    (fun _ => Entails.rfl) (fun _ _ => Entails.rfl)
    (fun envCtx _ _ _ hEnvCalls =>
      rtStringClone_lowerSoundWith_liveVeneers onExit pl ctx envCtx m.mallocStackNeed _
        (ctxAtom hctx (by unfold RuntimeLoadedCtx; sep_cancel))
        (Entails.trans ctx_entails_emp (string_clone_live_veneers pl hpl))
        (by intro d hd; simp [rtStringClone_hints] at hd
            rcases hd with rfl | rfl | rfl <;>
              simp [Arm64ExtCallee.stackOf, Arm64ExtCallee.ofAbiCallOk,
                rustNoAllocShimSpec, allocSpec, rdlAllocSpec, mcSpec, memcpyUninitSpec])
        (Arm64ExtCallee.lowerCallsBridge hEnvCalls (by
          intro d hd; simp [rtStringClone_hints] at hd
          rcases hd with rfl | rfl | rfl <;> refine ⟨rfl, rfl, ?_⟩ <;>
            simp [Arm64ExtCallee.symAddrOf, Arm64ExtCallee.ofAbiCallOk,
              AtomSep.ObjLink.LinkPlacement.resolveTarget,
              AtomSep.ObjLink.LinkPlacement.targetBase, rustNoAllocShimSym, rustAllocSym])))
    (fun sret xs _ => by
      match xs with
      | [src] =>
        dsimp only [callerSpec, stringCloneNonemptySpec]
        refine ctx_pure_elim fun ⟨rfl, rfl, _, _, _, _, _, _, _, hbb, hn1, hnmax, hp, hs⟩ => ?_
        have hnLt : bs.length < 2 ^ 64 := Nat.lt_of_le_of_lt hnmax (by decide)
        have hnToNat : (BitVec.ofNat 64 bs.length).toNat = bs.length := by
          rw [BitVec.toNat_ofNat]; exact Nat.mod_eq_of_lt hnLt
        have hnNe0 : BitVec.ofNat 64 bs.length ≠ 0#64 := by
          intro h0; have := congrArg BitVec.toNat h0; rw [hnToNat] at this
          have hz : (0#64 : BitVec 64).toNat = 0 := rfl; omega
        rw [ptsToUninit_split24_eq]
        prog_inline; intro ab _
        prog_steps
        simp only [beq_eq_false_iff_ne.mpr hnNe0, Bool.false_eq_true, ↓reduceIte]
        prog_steps
        prog_ext_call! => _
        prog_steps
        prog_ext_call! => newPtr
        · dsimp only [allocSpec, rdlAllocSpec, regsOfGprList]; rw [hnToNat]
          exact ⟨hn1, hnmax, by decide, by change 1 ≤ bs.length; exact hn1, hp, hs⟩
        dsimp only [allocSpec, rdlAllocSpec, regsOfGprList]
        refine keep_pure_left fun ⟨hnpNe0, _, _, hnpBnd⟩ => ?_
        prog_steps
        simp only [beq_eq_false_iff_ne.mpr hnpNe0, Bool.false_eq_true, ↓reduceIte]
        prog_steps
        prog_ext_call! => _mcRet
        · dsimp only [mcSpec, memcpyUninitSpec, regsOfGprList]
          exact ⟨hnToNat.symm, hnpBnd, by rw [hnToNat]; exact hbb⟩
        dsimp only [mcSpec, memcpyUninitSpec, regsOfGprList]
        prog_steps; change _ ⊢ _
        rw [hnToNat]
        dsimp only [ProofLib.Arm64.V4.Bridges.matchGprList, Val.encodeLE, ptsToU64]
        refine Entails.trans ?_ (sepExists_intro _ newPtr); sep_cancel)
    (hStack := by dsimp only [callerSpec, stringCloneNonemptySpec]; omega)

end -- public section

end LibsignalBinary.Proofs.Runtime.AllocShims
