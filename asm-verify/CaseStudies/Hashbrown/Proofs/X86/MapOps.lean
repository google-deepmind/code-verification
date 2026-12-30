/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import CaseStudies.Hashbrown.Proofs.X86.RustMainDefs
public import CaseStudies.Hashbrown.Proofs.X86.RehashPure16

import CaseStudies.Hashbrown.Proofs.X86.ReserveRehash
import CaseStudies.Hashbrown.Proofs.X86.New
import CaseStudies.Hashbrown.Proofs.X86.Len
import CaseStudies.Hashbrown.Proofs.X86.IsEmpty
import CaseStudies.Hashbrown.Proofs.X86.Clear
import CaseStudies.Hashbrown.Proofs.X86.Drop
import CaseStudies.Hashbrown.Proofs.X86.WithCapacity
import CaseStudies.Hashbrown.Proofs.X86.ContainsKey
import CaseStudies.Hashbrown.Proofs.X86.Get
import CaseStudies.Hashbrown.Proofs.X86.Remove
import CaseStudies.Hashbrown.Proofs.X86.Insert

/-!
# Bundled x86-64 `U64Map` Operations Constructor (`CaseStudies.Hashbrown.Proofs.X86.MapOps`)

Constructs `HashbrownX86MapOps` from all 10 verified x86-64 `U64Map` leaf proofs and
`ReserveRehash.reserveRehash_fnSpecAt`, keeping `RustMainDefs` and `RustMain` off the
`ReserveRehash` critical path.
-/

set_option autoImplicit false

namespace CaseStudies.Hashbrown.X86

open _root_.X86.ObjLink (LinkPlacement CodeAtomLoaded GotSlotFrozen)
open ProofLib.X86.ABI
open CaseStudies.Hashbrown.Pure
open scoped X86.SepNotation

public section

/-- Construct `HashbrownX86MapOps` directly from all 10 verified x86-64 `U64Map` leaf proofs
    (composing `ReserveRehash.reserveRehash_fnSpecAt` into `Insert.hbInsert_fnSpecAt`). -/
def mkHashbrownX86MapOps {runCfg : X86.RunCfg} {tls : Option (BitVec 64)}
    {pl : LinkPlacement} {ctx : X86.SepProp} [X86.SepPersistent ctx]
    (M : HbAllocModel)
    (allocStackNeed memsetStackNeed memmoveStackNeed deallocStackNeed : Nat)
    (hNoExt : ∀ pc, runCfg.prog.externAt? pc = none)
    -- Symbol-to-atom bindings
    (hSymNew : pl.symAddr "hashbrown_new" = pl.atomAddr hbNewAtom.id)
    (hSymLen : pl.symAddr "hashbrown_len" = pl.atomAddr hbLenAtom.id)
    (hSymIsEmpty : pl.symAddr "hashbrown_is_empty" = pl.atomAddr hbIsEmptyAtom.id)
    (hSymClear : pl.symAddr "hashbrown_clear" = pl.atomAddr hbClearAtom.id)
    (hSymDrop : pl.symAddr "hashbrown_drop" = pl.atomAddr hbDropAtom.id)
    (hSymWithCap : pl.symAddr "hashbrown_with_capacity" = pl.atomAddr hbWithCapacityAtom.id)
    (hSymContains : pl.symAddr "hashbrown_contains_key" = pl.atomAddr hbContainsKeyAtom.id)
    (hSymGet : pl.symAddr "hashbrown_get" = pl.atomAddr hbGetAtom.id)
    (hSymRemove : pl.symAddr "hashbrown_remove" = pl.atomAddr hbRemoveAtom.id)
    (hSymInsert : pl.symAddr "hashbrown_insert" = pl.atomAddr hbInsertAtom.id)
    (hSymRR : pl.symAddr reserveRehashSym = pl.atomAddr reserveRehashAtom.id)
    -- Code atoms loaded
    (hCodeNew : ctx ⊢ CodeAtomLoaded hbNewAtom pl)
    (hCodeLen : ctx ⊢ CodeAtomLoaded hbLenAtom pl)
    (hCodeIsEmpty : ctx ⊢ CodeAtomLoaded hbIsEmptyAtom pl)
    (hCodeClear : ctx ⊢ CodeAtomLoaded hbClearAtom pl)
    (hCodeDrop : ctx ⊢ CodeAtomLoaded hbDropAtom pl)
    (hCodeWithCap : ctx ⊢ CodeAtomLoaded hbWithCapacityAtom pl)
    (hCodeContains : ctx ⊢ CodeAtomLoaded hbContainsKeyAtom pl)
    (hCodeGet : ctx ⊢ CodeAtomLoaded hbGetAtom pl)
    (hCodeRemove : ctx ⊢ CodeAtomLoaded hbRemoveAtom pl)
    (hCodeInsert : ctx ⊢ CodeAtomLoaded hbInsertAtom pl)
    (hCodeRR : ctx ⊢ CodeAtomLoaded reserveRehashAtom pl)
    -- Read-only data atoms & alignment
    (hTmplDef : pl.isUndefWeakTarget (.atom hbNewTemplateDataAtom.id 0) = false)
    (hTmplHi : ctx ⊢ X86.ptsTo (pl.atomAddr hbNewTemplateDataAtom.id + 16#64) .discarded
      (AsmCore.leBytes64 0#64 ++ AsmCore.leBytes64 0#64))
    (hTmplLo : ctx ⊢ X86.ptsTo (pl.atomAddr hbNewTemplateDataAtom.id) .discarded
      (AsmCore.leBytes64 (pl.atomAddr hbEmptyCtrlDataAtom.id) ++ AsmCore.leBytes64 0#64))
    (hEmptyCtrlDef : pl.isUndefWeakTarget (.atom hbEmptyCtrlDataAtom.id 0) = false)
    (hEmptyCtrl : ctx ⊢ X86.ptsTo (pl.atomAddr hbEmptyCtrlDataAtom.id) .discarded
      (List.replicate 16 Pure.TAG_EMPTY))
    (hCtrlNe : pl.atomAddr hbEmptyCtrlDataAtom.id ≠ 0#64)
    (hCtrlAl : (pl.atomAddr hbEmptyCtrlDataAtom.id).toNat % 16 = 0)
    (hCtrlBd : (pl.atomAddr hbEmptyCtrlDataAtom.id).toNat + 16 ≤ 2 ^ 64)
    (hCstDef : pl.isUndefWeakTarget (.atom cst16_off0AtomId 0) = false)
    (hCstRo : ctx ⊢ X86.ptsTo (pl.atomAddr cst16_off0AtomId) .discarded cst16_off0Atom.bytes)
    (hCstAlign : (pl.atomAddr cst16_off0AtomId).toNat % 16 = 0)
    -- Relocation target definitions & GOT slots
    (hRRDef : pl.isUndefWeakTarget (.sym reserveRehashSym false) = false)
    (hCapOvfDef : pl.isUndefWeakTarget (.sym hbCapOverflowSym false) = false)
    (hAllocErrDef : pl.isUndefWeakTarget (.sym hbAllocErrSym false) = false)
    (hNoShimDef : pl.isUndefWeakTarget (.sym rustNoAllocShimSym false) = false)
    (hAllocDef : pl.isUndefWeakTarget (.sym rustAllocSym false) = false)
    (hDeallocDef : pl.isUndefWeakTarget (.sym rustDeallocSym false) = false)
    (hMemsetDef : pl.isUndefWeakTarget (.sym "memset" false) = false)
    (hMemmoveDef : pl.isUndefWeakTarget (.sym "memmove" false) = false)
    (hMemsetGot : ctx ⊢ GotSlotFrozen pl (.sym "memset" false))
    (hMemmoveGot : ctx ⊢ GotSlotFrozen pl (.sym "memmove" false))
    -- Allocator & libc callees + stack bounds
    (hAllocStack : allocStackNeed + 64 ≤ 2112)
    (hMemsetStack : memsetStackNeed + 32 ≤ 2048)
    (hMemmoveStack : memmoveStackNeed + 80 ≤ 2560)
    (hDeallocStack : deallocStackNeed ≤ 2048)
    (hNoShim : FnSpecAt runCfg (pl.symAddr rustNoAllocShimSym) ctx (rustNoAllocShimFnSpec tls))
    (hAlloc : ∀ size align netBudget liveUsed liveTables sc,
      FnSpecAt runCfg (pl.symAddr rustAllocSym) ctx
        (rustAllocFnSpec M size align netBudget liveUsed liveTables sc allocStackNeed tls))
    (hDealloc : ∀ ptr size align netBudget liveUsed liveTables sc,
      FnSpecAt runCfg (pl.symAddr rustDeallocSym) ctx
        (rustDeallocFnSpec M ptr size align netBudget liveUsed liveTables sc deallocStackNeed tls))
    (hMemsetUninit : ∀ dst b n,
      FnSpecAt runCfg (pl.symAddr "memset") ctx
        (memsetUninitFnSpec dst b n memsetStackNeed tls))
    (hMemsetFull : ∀ dst oldBs,
      FnSpecAt runCfg (pl.symAddr "memset") ctx
        (memsetFullFnSpec dst Pure.TAG_EMPTY oldBs memsetStackNeed tls))
    (hMemmove : ∀ dst src dstOld srcBs,
      FnSpecAt runCfg (pl.symAddr "memmove") ctx
        (memmoveDisjointFnSpec dst src dstOld srcBs memmoveStackNeed tls)) :
    HashbrownX86MapOps runCfg pl ctx M tls where
  clearMemsetStackNeed := 2016
  dropStackNeed := 2048
  withCapAllocStackNeed := 2048
  withCapMemsetStackNeed := 2048
  insertStackNeed := 2640
  hNew := fun mapPtr => by
    rw [hSymNew]
    exact hbNew_fnSpecAt M.Block mapPtr hCodeNew hNoExt hTmplDef hTmplHi hTmplLo
      hEmptyCtrl hCtrlNe hCtrlAl hCtrlBd
  hLen := fun mapPtr entries m => by
    rw [hSymLen]
    exact hbLen_fnSpecAt M.Block mapPtr entries m hCodeLen hNoExt
  hIsEmpty := fun mapPtr entries m => by
    rw [hSymIsEmpty]
    exact hbIsEmpty_fnSpecAt M.Block mapPtr entries m hCodeIsEmpty hNoExt
  hClear := fun mapPtr entries m => by
    rw [hSymClear]
    exact hbClear_fnSpecAt M.Block mapPtr entries m memsetStackNeed (by omega)
      hCodeClear hNoExt hMemsetDef hMemsetGot hMemsetFull
  hDrop := fun mapPtr entries m netBudget liveUsed sc => by
    rw [hSymDrop]
    exact hbDrop_fnSpecAt M mapPtr entries m netBudget liveUsed sc deallocStackNeed hDeallocStack
      hCodeDrop hNoExt hDeallocDef (fun ptr size => hDealloc ptr size 16#64 netBudget liveUsed 1 sc)
  hWithCapacity := fun mapPtr cap netBudget liveUsed sc => by
    rw [hSymWithCap]
    have hNoShim2048 : FnSpecAt runCfg (pl.symAddr rustNoAllocShimSym) ctx
        { cc := sysv6Cc, stackNeed := 2048, tls := tls, spec := rustNoAllocShimV4Spec } :=
      fun rb retAddr cap' hAl hDf _ => hNoShim rb retAddr cap' hAl hDf (Nat.zero_le _)
    exact hbWithCapacity_fnSpecAt M mapPtr cap netBudget liveUsed sc allocStackNeed memsetStackNeed
      hAllocStack (by omega) hCodeWithCap hNoExt hEmptyCtrlDef hEmptyCtrl hCtrlNe hCtrlAl hCtrlBd
      hCapOvfDef hNoShimDef hAllocDef hMemsetDef hAllocErrDef hMemsetGot
      hNoShim2048 (fun sz => hAlloc sz 16#64 netBudget liveUsed 0 sc)
      (fun dst n => hMemsetUninit dst Pure.TAG_EMPTY n)
  hContainsKey := fun mapPtr k entries m => by
    rw [hSymContains]
    exact hbContainsKey_fnSpecAt M.Block mapPtr k entries m hCodeContains hNoExt
  hGet := fun mapPtr k entries m => by
    rw [hSymGet]
    exact hbGet_fnSpecAt M.Block mapPtr k entries m hCodeGet hNoExt
  hRemove := fun mapPtr k entries m => by
    rw [hSymRemove]
    exact hbRemove_fnSpecAt M.Block mapPtr k entries m hCodeRemove hNoExt
  hInsert := fun mapPtr k v entries m netBudget liveUsed sc => by
    rw [hSymInsert]
    have hRR : FnSpecAt runCfg (pl.symAddr reserveRehashSym) ctx
        (reserveRehashOneFnSpec M mapPtr entries m netBudget liveUsed sc 2560 tls) := by
      rw [hSymRR]
      exact reserveRehash_fnSpecAt runCfg pl ctx M mapPtr entries m netBudget liveUsed sc
        allocStackNeed memsetStackNeed memmoveStackNeed deallocStackNeed tls
        hCodeRR hNoExt hCstDef hCstRo hCstAlign hCapOvfDef hAllocErrDef hNoShimDef
        hAllocDef hMemsetDef hMemmoveDef hDeallocDef
        hMemsetGot hMemmoveGot hNoShim hAlloc hMemsetUninit hMemmove hDealloc
        (by omega) (by omega) hMemmoveStack (by omega)
    exact hbInsert_fnSpecAt M mapPtr k v entries m netBudget liveUsed sc
      hCodeInsert hNoExt hRRDef hRR

/-- Concrete stack-need projections of `mkHashbrownX86MapOps` (exported so downstream link modules
    can discharge `hbRustMain_fnSpecAt`'s stack bounds without exposing `mkHashbrownX86MapOps`). -/
theorem mkHashbrownX86MapOps_stackNeeds {runCfg : X86.RunCfg} {tls : Option (BitVec 64)}
    {pl : LinkPlacement} {ctx : X86.SepProp} [X86.SepPersistent ctx]
    (M : HbAllocModel) (allocStackNeed memsetStackNeed memmoveStackNeed deallocStackNeed : Nat)
    (hNoExt hSymNew hSymLen hSymIsEmpty hSymClear hSymDrop hSymWithCap hSymContains hSymGet hSymRemove
     hSymInsert hSymRR hCodeNew hCodeLen hCodeIsEmpty hCodeClear hCodeDrop hCodeWithCap hCodeContains
     hCodeGet hCodeRemove hCodeInsert hCodeRR hTmplDef hTmplHi hTmplLo hEmptyCtrlDef hEmptyCtrl
     hCtrlNe hCtrlAl hCtrlBd hCstDef hCstRo hCstAlign hRRDef hCapOvfDef hAllocErrDef hNoShimDef
     hAllocDef hDeallocDef hMemsetDef hMemmoveDef hMemsetGot hMemmoveGot hAllocStack hMemsetStack
     hMemmoveStack hDeallocStack hNoShim hAlloc hDealloc hMemsetUninit hMemsetFull hMemmove) :
    let ops := mkHashbrownX86MapOps (runCfg := runCfg) (tls := tls) (pl := pl) (ctx := ctx)
      M allocStackNeed memsetStackNeed memmoveStackNeed deallocStackNeed hNoExt
      hSymNew hSymLen hSymIsEmpty hSymClear hSymDrop hSymWithCap hSymContains hSymGet hSymRemove
      hSymInsert hSymRR hCodeNew hCodeLen hCodeIsEmpty hCodeClear hCodeDrop hCodeWithCap hCodeContains
      hCodeGet hCodeRemove hCodeInsert hCodeRR hTmplDef hTmplHi hTmplLo hEmptyCtrlDef hEmptyCtrl
      hCtrlNe hCtrlAl hCtrlBd hCstDef hCstRo hCstAlign hRRDef hCapOvfDef hAllocErrDef hNoShimDef
      hAllocDef hDeallocDef hMemsetDef hMemmoveDef hMemsetGot hMemmoveGot hAllocStack hMemsetStack
      hMemmoveStack hDeallocStack hNoShim hAlloc hDealloc hMemsetUninit hMemsetFull hMemmove
    ops.clearMemsetStackNeed = 2016 ∧ ops.dropStackNeed = 2048 ∧
    ops.withCapAllocStackNeed = 2048 ∧ ops.withCapMemsetStackNeed = 2048 ∧
    ops.insertStackNeed = 2640 :=
  ⟨rfl, rfl, rfl, rfl, rfl⟩

end

end CaseStudies.Hashbrown.X86
