/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import CaseStudies.Hashbrown.Proofs.X86.Base
public import CaseStudies.Hashbrown.Proofs.X86.MapSpecs
public import CaseStudies.Hashbrown.Proofs.X86.CliParseCmd
public import CaseStudies.Hashbrown.Proofs.X86.CliPrintBool
public import CaseStudies.Hashbrown.Proofs.X86.CliPrintU64
public import CaseStudies.Hashbrown.Proofs.X86.StderrWriteAll
public import CaseStudies.Hashbrown.Proofs.X86.Main
public import CaseStudies.Hashbrown.Proofs.X86.ReserveRehash
public import CaseStudies.Hashbrown.Spec.Core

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
import ProofLib.Core.V4.Core.Eval
import ProofLib.X86.Sep.Tactics

/-!
# Shared Definitions, `HashbrownX86MapOps`, & Pure/Memory Lemmas for `hashbrown_cli::main`

Defines:
- `HashbrownX86MapOps` and `mkHashbrownX86MapOps` bundling all 10 verified System V AMD64
  `U64Map` operations (`new`, `len`, `is_empty`, `clear`, `drop`, `with_capacity`,
  `contains_key`, `get`, `remove`, `insert`) over a single `M.Pool` heap model.
- `RustMainIO`, `IsSwissTableCostLe`, `HashbrownPoolBudgetOk`, `rustMainEnvCtx`,
  `rustMainCalleeStack`, and reusable stack-frame, `weightInv`-based budget, and `Spec.Core`
  bridge lemmas consumed by `RustMain`.
-/

set_option autoImplicit false

namespace CaseStudies.Hashbrown.X86

open AtomSep (Dfrac)
open _root_.X86.ObjLink (LinkPlacement CodeAtom ObjDataAtom CodeAtomLoaded RODataAtomLoaded
  GotSlotFrozen)
open ProofLib.V4 ProofLib.Core.V5 ProofLib.X86.V4 ProofLib.X86.ABI ProofLib.X86.Program
open ProofLib.X86.Lowering
open CaseStudies.Hashbrown.Pure
open scoped X86.SepNotation

public section

/-! ## 1. Canonical Atoms, Symbols, & Bundled `HashbrownX86MapOps` -/

/-- Mangled symbol name for `std::io::stdio::stdin`. -/
abbrev stdinSym : String := "_RNvNtNtCsiaXzZB6mOEP_3std2io5stdio5stdin"

/-- Mangled symbol name for `<std::io::Stdin as std::io::Read>::read_to_end`. -/
abbrev stdinReadToEndSym : String :=
  "_RNvXs3_NtNtCsiaXzZB6mOEP_3std2io5stdioNtB5_5StdinNtB7_4Read11read_to_end"

/-- Mangled symbol name for `core::io::error::CustomOwner::drop` (error-only cold path). -/
abbrev ioErrCustomDropSym : String :=
  "_RNvXsd_NtNtCs9L9tuJX2du2_4core2io5errorNtB5_11CustomOwnerNtNtNtB9_3ops4drop4Drop4drop"

/-- Mangled symbol name for `std::io::stdio::stderr::INSTANCE`. -/
abbrev stderrInstanceSym : String :=
  "_RNvNvNtNtCsiaXzZB6mOEP_3std2io5stdio6stderr8INSTANCE"

/-- Read-only `"error: invalid command\n"` literal atom (23 bytes). -/
abbrev cliInvalidCmdStrAtom : ObjDataAtom := lanon_2b850f8b04e323ac4d9639f60c9ef159_11Atom

/-- Read-only `"none\n"` literal atom (5 bytes). -/
abbrev cliNoneStrAtom : ObjDataAtom := lanon_2b850f8b04e323ac4d9639f60c9ef159_12Atom

/-- Read-only `"error: line too long\n"` literal atom (21 bytes). -/
abbrev cliLineTooLongStrAtom : ObjDataAtom := lanon_2b850f8b04e323ac4d9639f60c9ef159_13Atom

/-- Read-only 9-entry jump table `.rodata` atom for `hashbrown_cli::main`. -/
abbrev rustMainSwitchTableAtom : ObjDataAtom :=
  hashbrown_cli_bin_rNvCsbrTBXTtLVdp_13hashbrown_cli4mainAtom

/-- Bundled System V AMD64 `FnSpecAt` contracts for all 10 verified `U64Map` operations
    (`new`, `len`, `is_empty`, `clear`, `drop`, `with_capacity`, `contains_key`, `get`,
    `remove`, `insert`). -/
structure HashbrownX86MapOps (runCfg : X86.RunCfg) (pl : LinkPlacement)
    (ctx : X86.SepProp) (M : HbAllocModel) (tls : Option (BitVec 64)) where
  clearMemsetStackNeed : Nat := 2016
  dropStackNeed : Nat := 2048
  withCapAllocStackNeed : Nat := 2048
  withCapMemsetStackNeed : Nat := 2048
  insertStackNeed : Nat := 2640
  hNew : ∀ (mapPtr : BitVec 64),
    FnSpecAt runCfg (pl.symAddr "hashbrown_new") ctx (hbNewFnSpec M.Block mapPtr tls)
  hLen : ∀ (mapPtr : BitVec 64) (entries : List Pure.BucketEntry) (m : CliMap),
    FnSpecAt runCfg (pl.symAddr "hashbrown_len") ctx (hbLenFnSpec M.Block mapPtr entries m tls)
  hIsEmpty : ∀ (mapPtr : BitVec 64) (entries : List Pure.BucketEntry) (m : CliMap),
    FnSpecAt runCfg (pl.symAddr "hashbrown_is_empty") ctx
      (hbIsEmptyFnSpec M.Block mapPtr entries m tls)
  hClear : ∀ (mapPtr : BitVec 64) (entries : List Pure.BucketEntry) (m : CliMap),
    FnSpecAt runCfg (pl.symAddr "hashbrown_clear") ctx
      (hbClearFnSpec M.Block mapPtr entries m clearMemsetStackNeed tls)
  hDrop : ∀ (mapPtr : BitVec 64) (entries : List Pure.BucketEntry) (m : CliMap)
      (netBudget liveUsed : Nat) (sc : Bool),
    FnSpecAt runCfg (pl.symAddr "hashbrown_drop") ctx
      (hbDropFnSpec M mapPtr entries m netBudget liveUsed sc dropStackNeed tls)
  hWithCapacity : ∀ (mapPtr cap : BitVec 64) (netBudget liveUsed : Nat) (sc : Bool),
    FnSpecAt runCfg (pl.symAddr "hashbrown_with_capacity") ctx
      (hbWithCapacityFnSpec M mapPtr cap netBudget liveUsed sc
        withCapAllocStackNeed withCapMemsetStackNeed tls)
  hContainsKey : ∀ (mapPtr k : BitVec 64) (entries : List Pure.BucketEntry) (m : CliMap),
    FnSpecAt runCfg (pl.symAddr "hashbrown_contains_key") ctx
      (hbContainsKeyFnSpec M.Block mapPtr k entries m tls)
  hGet : ∀ (mapPtr k : BitVec 64) (entries : List Pure.BucketEntry) (m : CliMap),
    FnSpecAt runCfg (pl.symAddr "hashbrown_get") ctx
      (hbGetFnSpec M.Block mapPtr k entries m tls)
  hRemove : ∀ (mapPtr k : BitVec 64) (entries : List Pure.BucketEntry) (m : CliMap),
    FnSpecAt runCfg (pl.symAddr "hashbrown_remove") ctx
      (hbRemoveFnSpec M.Block mapPtr k entries m tls)
  hInsert : ∀ (mapPtr k v : BitVec 64) (entries : List Pure.BucketEntry) (m : CliMap)
      (netBudget liveUsed : Nat) (sc : Bool),
    FnSpecAt runCfg (pl.symAddr "hashbrown_insert") ctx
      (hbInsertFnSpec M mapPtr k v entries m netBudget liveUsed sc insertStackNeed tls)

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
    (hCapOvfDef : pl.isUndefWeakTarget (.sym rrCapOverflowSym false) = false)
    (hAllocErrDef : pl.isUndefWeakTarget (.sym rrAllocErrSym false) = false)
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

/-! ## 2. Abstract I/O, Vec Teardown, & Budget Contracts for `hashbrown_cli::main` -/

/-- V4 contract for `std::io::stdio::stdin() -> Stdin` returning `stdinHandle`. -/
@[expose] def rustMainStdinV4Spec (stdinHandle : BitVec 64) (P Q : X86.SepProp) :
    V4CallSpec X86.SepProp where
  cc := ccSysv6
  pre := fun _ => P
  post := fun _ rets => ⌜rets = [.int .w64 stdinHandle]⌝ ∗ Q

/-- Two-return V4 contract for `<Stdin as Read>::read_to_end(&mut Stdin, &mut Vec<u8>)` on the `Ok`
    path, matching `VerifiedLibraries.RustStdX86.stdinReadToEndRet2OkFnSpec` (returning `(0, len)`). -/
@[expose] def rustMainReadToEndV4Spec (handlePtr vecPtr stdinHandle : BitVec 64)
    (initCap : Nat) (initPtr : BitVec 64) (bsInit readBytes : List (BitVec 8))
    (P : X86.SepProp) (Q : Nat → BitVec 64 → X86.SepProp) : V4CallSpec X86.SepProp where
  cc := ccSysv6Ret2
  pre := fun args =>
    match args with
    | .int .w64 aH :: .int .w64 aV :: _ =>
      ⌜aH = handlePtr ∧ aV = vecPtr⌝ ∗
      X86.ptsToU64 handlePtr .full stdinHandle ∗
      X86.ptsToU64 vecPtr .full (BitVec.ofNat 64 initCap) ∗
      X86.ptsToU64 (vecPtr + 8#64) .full initPtr ∗
      X86.ptsToU64 (vecPtr + 16#64) .full (BitVec.ofNat 64 bsInit.length) ∗
      X86.ptsTo initPtr .full bsInit ∗
      X86.ptsToUninit (initPtr + BitVec.ofNat 64 bsInit.length) (initCap - bsInit.length) ∗ P
    | _ => ⌜False⌝
  post := fun _ rets =>
    ∃ₛ vecCap : Nat, ∃ₛ bufPtr : BitVec 64,
      ⌜rets = [.int .w64 0#64, .int .w64 (BitVec.ofNat 64 readBytes.length)] ∧
        bsInit.length + readBytes.length ≤ vecCap ∧ vecCap < 2 ^ 64⌝ ∗
      X86.ptsToU64 handlePtr .full stdinHandle ∗
      X86.ptsToU64 vecPtr .full (BitVec.ofNat 64 vecCap) ∗
      X86.ptsToU64 (vecPtr + 8#64) .full bufPtr ∗
      X86.ptsToU64 (vecPtr + 16#64) .full (BitVec.ofNat 64 (bsInit.length + readBytes.length)) ∗
      X86.ptsTo bufPtr .full (bsInit ++ readBytes) ∗
      X86.ptsToUninit (bufPtr + BitVec.ofNat 64 (bsInit.length + readBytes.length))
        (vecCap - (bsInit.length + readBytes.length)) ∗
      Q vecCap bufPtr

/-- ABI `FnSpec` for `<Stdin as Read>::read_to_end` on the `Ok` path (matches
    `VerifiedLibraries.RustStdX86.stdinReadToEndRet2OkFnSpec` in `FnSpecAt`). -/
@[expose] def rustMainReadToEndFnSpec (handlePtr vecPtr stdinHandle : BitVec 64)
    (initCap : Nat) (initPtr : BitVec 64) (bsInit readBytes : List (BitVec 8))
    (P : X86.SepProp) (Q : Nat → BitVec 64 → X86.SepProp)
    (stackNeed : Nat) (tls : Option (BitVec 64) := none) : FnSpec where
  cc := sysv6Ret2Cc
  stackNeed := stackNeed
  tls := tls
  spec := rustMainReadToEndV4Spec handlePtr vecPtr stdinHandle initCap initPtr bsInit readBytes P Q

/-- V4 contract for `__rust_dealloc(bufPtr, vecCap, 1)` freeing the `input : Vec<u8>` buffer. -/
@[expose] def rustVecDeallocV4Spec (bufPtr : BitVec 64) (vecCap : Nat)
    (Qbuf : Nat → BitVec 64 → X86.SepProp) (Qend : X86.SepProp) :
    V4CallSpec X86.SepProp where
  cc := ccSysv6
  pre := fun args => match args with
    | [.int .w64 p, .int .w64 sz, .int .w64 al, _, _, _] =>
      ⌜p = bufPtr ∧ sz = BitVec.ofNat 64 vecCap ∧ al = 1#64 ∧ 0 < vecCap⌝ ∗
      X86.ptsToUninit bufPtr vecCap ∗ Qbuf vecCap bufPtr
    | _ => ⌜False⌝
  post := fun _ _ => Qend

/-- Allocator cost bound guaranteeing `M.cost` on every 16-byte-group `SwissTable` backing
    allocation (`2^k`, `2 ≤ k ≤ 30`) does not exceed `Pure.tableAllocCost (Pure.tableAllocBytes (2^k))`.
    Holds with equality for `.bounded` `MallocngX86` (`tableAllocCost16_eq_tableAllocCost`) and
    trivially for `.oomAllowed` (`M.cost := fun _ => 0`). -/
@[expose] def IsSwissTableCostLe (M : HbAllocModel) : Prop :=
  ∀ k : Nat, 2 ≤ k → k ≤ 30 →
    M.cost (tableAllocBytes16 (2 ^ k)) ≤ Pure.tableAllocCost (Pure.tableAllocBytes (2 ^ k))

/-- Allocator-agnostic pool budget precondition for `hashbrown_cli::main` on input `stdin`:
    `stdin.length ≤ 10 GiB`, `Pure.hashbrownNetBudget stdin.length ≤ netBudget`, and
    `IsSwissTableCostLe M`. Discharges all `with_capacity`, initial-table, and `resize`
    budget/overflow checks via `Pure.CliModel.weightInv`. -/
@[expose] def HashbrownPoolBudgetOk (M : HbAllocModel) (netBudget stdinLen : Nat) : Prop :=
  stdinLen ≤ Pure.PureMaxStdin ∧
  Pure.hashbrownNetBudget stdinLen ≤ netBudget ∧
  IsSwissTableCostLe M

/-- Abstract single-heap I/O, parser, printer, and Vec-buffer teardown contracts consumed by
    `hbRustMain_fnSpecAt`. Threads a single `M.Pool netBudget liveUsed liveTables sc` across the
    entire CLI command loop, including cold-start stdout borrowing (`sc : Bool`) and ghost mode
    transitions (`QBuf ⊢ |==> QBufPool ∗ M.Pool`, `QBuf ⊢ |==> QBufExit`,
    `QBufPool ∗ M.Pool ⊢ |==> QBufExit`, `QBufExit 0 _ ⊢ |==> QEnd`). -/
structure RustMainIO (runCfg : X86.RunCfg) (pl : LinkPlacement) (ctx : X86.SepProp)
    (M : HbAllocModel) (netBudget : Nat) (stdin : List (BitVec 8))
    (tls : Option (BitVec 64)) where
  StdoutRes : Bool → List (BitVec 8) → X86.SepProp
  StderrRes : List (BitVec 8) → X86.SepProp
  PStdin : X86.SepProp
  PRead : X86.SepProp
  QBuf : Nat → BitVec 64 → X86.SepProp
  QBufPool : Nat → BitVec 64 → X86.SepProp
  QBufExit : Nat → BitVec 64 → X86.SepProp
  QEnd : X86.SepProp
  stdinHandle : BitVec 64
  stdinStackNeed : Nat
  readToEndStackNeed : Nat
  vecDeallocStackNeed : Nat
  printU64StackNeed : Nat
  printNoneStackNeed : Nat
  hStdinStack : stdinStackNeed ≤ 16000
  hReadStack : readToEndStackNeed ≤ 16000
  hDeallocStack : vecDeallocStackNeed ≤ 16000
  hPrintU64Stack : 32 + printU64StackNeed ≤ 16000
  hPrintNoneStack : printNoneStackNeed ≤ 16000
  /-- `QBuf` guarantees the returned `Vec<u8>` pointer is valid and non-wrapping when non-empty. -/
  hQBufAddr : ∀ vecCap bufPtr,
    stdin.length ≤ vecCap →
    QBuf vecCap bufPtr ⊢
      ⌜(0 < stdin.length → bufPtr ≠ 0#64 ∧ bufPtr.toNat + stdin.length < 2 ^ 64)⌝ ∗
      QBuf vecCap bufPtr
  /-- Ghost transition entering the command loop: splits `QBuf` into `QBufPool` and a fresh
      `M.Pool netBudget 0 0 true` (cold stdout). -/
  hQBufToPool : ∀ vecCap bufPtr,
    QBuf vecCap bufPtr ⊢ |==> (QBufPool vecCap bufPtr ∗ M.Pool netBudget 0 0 true)
  /-- Ghost transition on early exits (empty stdin / line too long) without entering the pool. -/
  hQBufToExit : ∀ vecCap bufPtr,
    QBuf vecCap bufPtr ⊢ |==> QBufExit vecCap bufPtr
  /-- Ghost transition after `hashbrown_drop` (Block 45): returns the empty table pool back to
      exit heap mode for `Vec<u8>` teardown. -/
  hPoolToExit : ∀ vecCap bufPtr sc,
    (QBufPool vecCap bufPtr ∗ M.Pool netBudget 0 0 sc) ⊢ |==> QBufExit vecCap bufPtr
  /-- When `vecCap = 0`, no deallocation is needed to reach `QEnd`. -/
  hQBufExitZero : ∀ bufPtr, QBufExit 0 bufPtr ⊢ |==> QEnd
  hStdin : FnSpecAt runCfg (pl.symAddr stdinSym) ctx
    { cc := sysv6Cc, stackNeed := stdinStackNeed, tls := tls
      spec := rustMainStdinV4Spec stdinHandle PStdin PRead }
  hReadToEnd : ∀ handlePtr vecPtr,
    FnSpecAt runCfg (pl.symAddr stdinReadToEndSym) ctx
      (rustMainReadToEndFnSpec
        handlePtr vecPtr stdinHandle 0 1#64 [] stdin PRead QBuf readToEndStackNeed tls)
  hVecDealloc : ∀ bufPtr vecCap,
    FnSpecAt runCfg (pl.symAddr rustDeallocSym) ctx
      { cc := sysv6Cc, stackNeed := vecDeallocStackNeed, tls := tls
        spec := rustVecDeallocV4Spec bufPtr vecCap QBufExit QEnd }
  hParseCmd : ∀ outPtr linePtr line,
    FnSpecAt runCfg (pl.atomAddr parseCommandAtom.id) ctx
      (cliParseCommandFnSpec outPtr linePtr .full line tls)
  hStderrWrite : ∀ selfPtr bufPtr bufLen bs err,
    (bufPtr = pl.atomAddr cliInvalidCmdStrAtom.id ∧ bufLen = 23#64 ∧
      bs = AsmCore.Process.bytesOfString "error: invalid command\n") ∨
    (bufPtr = pl.atomAddr cliLineTooLongStrAtom.id ∧ bufLen = 21#64 ∧
      bs = AsmCore.Process.bytesOfString "error: line too long\n") →
    FnSpecAt runCfg (pl.symAddr stderrWriteAllSym) ctx
      (stderrWriteAllFnSpec selfPtr bufPtr bufLen
        (X86.ptsToU64 selfPtr .full (pl.symAddr stderrInstanceSym) ∗ StderrRes err)
        (fun ret => ⌜ret = 0#64⌝ ∗
          X86.ptsToU64 selfPtr .full (pl.symAddr stderrInstanceSym) ∗ StderrRes (err ++ bs))
        tls)
  hPrintU64 : ∀ v out (sc : Bool) (liveUsed liveTables : Nat),
    FnSpecAt runCfg (pl.atomAddr printU64Atom.id) ctx
      (printU64FnSpec v
        (StdoutRes sc out ∗ M.Pool netBudget liveUsed liveTables sc)
        (StdoutRes false (out ++ AsmCore.formatDecimalNat v.toNat ++ [0x0a#8]) ∗
          M.Pool netBudget liveUsed liveTables false)
        printU64StackNeed tls)
  hPrintBool : ∀ b out (sc : Bool) (liveUsed liveTables : Nat),
    FnSpecAt runCfg (pl.atomAddr printBoolAtom.id) ctx
      (cliPrintBoolFnSpec b
        (StdoutRes sc out ∗ M.Pool netBudget liveUsed liveTables sc)
        (StdoutRes false (out ++ formatBoolOut b) ∗
          M.Pool netBudget liveUsed liveTables false)
        tls)
  hPrintNone : ∀ out (sc : Bool) (liveUsed liveTables : Nat),
    FnSpecAt runCfg (pl.symAddr printSym) ctx
      { cc := sysv6Cc, stackNeed := printNoneStackNeed, tls := tls
        spec := rustPrintLitV4Spec (pl.atomAddr cliNoneStrAtom.id)
          (AsmCore.Process.bytesOfString "none\n")
          (StdoutRes sc out ∗ M.Pool netBudget liveUsed liveTables sc)
          (StdoutRes false (out ++ AsmCore.Process.bytesOfString "none\n") ∗
            M.Pool netBudget liveUsed liveTables false) }

/-! ## 3. Pure Bridges Between `Spec.Core` and `Pure.CliModel` + Line-Splitting Lemmas -/

@[expose] def pureCmdToCore : PureCliCmd → CaseStudies.Hashbrown.CliCmd
  | .insert k v => .insert k v
  | .get k => .get k
  | .remove k => .remove k
  | .contains k => .contains k
  | .withCapacity cap => .withCapacity cap
  | .len => .len
  | .isEmpty => .isEmpty
  | .clear => .clear

/-- Pure one-step evaluator matching `CaseStudies.Hashbrown.evalLines`. -/
@[expose] def evalCoreStep (st : CaseStudies.Hashbrown.CliMap × List (BitVec 8) × List (BitVec 8))
    (line : List (BitVec 8)) :
    CaseStudies.Hashbrown.CliMap × List (BitVec 8) × List (BitVec 8) :=
  let (m, o, e) := st
  match CaseStudies.Hashbrown.parseCommand line with
  | none => (m, o, e ++ AsmCore.Process.bytesOfString "error: invalid command\n")
  | some (.insert k v) => (CaseStudies.Hashbrown.cliMapInsert k v m, o, e)
  | some (.remove k) => (CaseStudies.Hashbrown.cliMapErase k m, o, e)
  | some (.get k) => (m, o ++ CaseStudies.Hashbrown.formatGetResult (CaseStudies.Hashbrown.cliMapLookup k m), e)
  | some (.contains k) => (m, o ++ CaseStudies.Hashbrown.formatBoolResult (CaseStudies.Hashbrown.cliMapLookup k m).isSome, e)
  | some (.withCapacity _) => ([], o, e)
  | some .len => (m, o ++ AsmCore.formatDecimalNat m.length ++ AsmCore.Process.bytesOfString "\n", e)
  | some .isEmpty => (m, o ++ CaseStudies.Hashbrown.formatBoolResult m.isEmpty, e)
  | some .clear => ([], o, e)

theorem stripBytePrefix_core_eq (pfx bs : List (BitVec 8)) :
    Pure.stripBytePrefix pfx bs = CaseStudies.Hashbrown.stripBytePrefix pfx bs := by
  induction pfx generalizing bs with
  | nil => rfl
  | cons p ps ih =>
    cases bs with
    | nil => rfl
    | cons b bs' =>
      simp only [Pure.stripBytePrefix, CaseStudies.Hashbrown.stripBytePrefix]
      split <;> simp [ih]

theorem splitFirstByte_core_eq (sep : BitVec 8) (bs : List (BitVec 8)) :
    Pure.splitFirstByte sep bs = CaseStudies.Hashbrown.splitFirstByte sep bs := by
  induction bs with
  | nil => rfl
  | cons b rest ih =>
    simp only [Pure.splitFirstByte, CaseStudies.Hashbrown.splitFirstByte, ih]

theorem parseCliCommand_eq_core (line : List (BitVec 8)) :
    (Pure.parseCliCommand line).map pureCmdToCore = CaseStudies.Hashbrown.parseCommand line := by
  unfold Pure.parseCliCommand CaseStudies.Hashbrown.parseCommand
  simp only [stripBytePrefix_core_eq, splitFirstByte_core_eq, bind, Option.bind, pure, guard]
  cases h1 : CaseStudies.Hashbrown.stripBytePrefix (AsmCore.Process.bytesOfString "insert ") line with
  | some rest =>
    cases hSp : CaseStudies.Hashbrown.splitFirstByte 0x20#8 rest with
    | none => simp [hSp]
    | some p =>
      rcases p with ⟨ks, vs⟩
      cases hk : AsmCore.parseDecimalU64 ks <;> cases hv : AsmCore.parseDecimalU64 vs <;>
        simp [hSp, hk, hv, pureCmdToCore]
  | none =>
    cases h2 : CaseStudies.Hashbrown.stripBytePrefix (AsmCore.Process.bytesOfString "remove ") line with
    | some rest =>
      cases hk : AsmCore.parseDecimalU64 rest <;> simp [hk, pureCmdToCore]
    | none =>
      cases h3 : CaseStudies.Hashbrown.stripBytePrefix (AsmCore.Process.bytesOfString "get ") line with
      | some rest =>
        cases hk : AsmCore.parseDecimalU64 rest <;> simp [hk, pureCmdToCore]
      | none =>
        cases h4 : CaseStudies.Hashbrown.stripBytePrefix (AsmCore.Process.bytesOfString "contains ") line with
        | some rest =>
          cases hk : AsmCore.parseDecimalU64 rest <;> simp [hk, pureCmdToCore]
        | none =>
          cases h5 : CaseStudies.Hashbrown.stripBytePrefix (AsmCore.Process.bytesOfString "with_capacity ") line with
          | some rest =>
            cases hc : AsmCore.parseDecimalU64 rest with
            | none => simp [hc]
            | some cap =>
              by_cases hle : cap.toNat ≤ CaseStudies.Hashbrown.MaxWithCapacity
              · simp [hc, PureMaxWithCapacity, CaseStudies.Hashbrown.MaxWithCapacity,
                  show cap.toNat ≤ 4096 from hle, pureCmdToCore]
              · simp [hc, PureMaxWithCapacity, CaseStudies.Hashbrown.MaxWithCapacity,
                  show ¬ cap.toNat ≤ 4096 from hle, failure]
          | none =>
            by_cases hl : (line == AsmCore.Process.bytesOfString "len") = true
            · simp [hl, pureCmdToCore]
            · by_cases he : (line == AsmCore.Process.bytesOfString "is_empty") = true
              · simp [hl, he, pureCmdToCore]
              · by_cases hc : (line == AsmCore.Process.bytesOfString "clear") = true
                · simp [hl, he, hc, pureCmdToCore]
                · simp [hl, he, hc]

theorem parseCommand_withCapacity_le {line : List (BitVec 8)} {cap : BitVec 64}
    (hCoreCmd : CaseStudies.Hashbrown.parseCommand line = some (.withCapacity cap)) :
    cap.toNat ≤ CaseStudies.Hashbrown.MaxWithCapacity := by
  unfold CaseStudies.Hashbrown.parseCommand at hCoreCmd
  cases h1 : CaseStudies.Hashbrown.stripBytePrefix (AsmCore.Process.bytesOfString "insert ") line with
  | some rest =>
    simp only [h1] at hCoreCmd
    cases hSp : CaseStudies.Hashbrown.splitFirstByte 0x20#8 rest with
    | none => simp [hSp] at hCoreCmd
    | some p =>
      rcases p with ⟨ks, vs⟩
      cases hk : AsmCore.parseDecimalU64 ks <;> cases hv : AsmCore.parseDecimalU64 vs <;>
        simp [hSp, hk, hv] at hCoreCmd
  | none =>
    cases h2 : CaseStudies.Hashbrown.stripBytePrefix (AsmCore.Process.bytesOfString "remove ") line with
    | some rest =>
      simp only [h1, h2] at hCoreCmd
      cases hk : AsmCore.parseDecimalU64 rest <;> simp [hk] at hCoreCmd
    | none =>
      cases h3 : CaseStudies.Hashbrown.stripBytePrefix (AsmCore.Process.bytesOfString "get ") line with
      | some rest =>
        simp only [h1, h2, h3] at hCoreCmd
        cases hk : AsmCore.parseDecimalU64 rest <;> simp [hk] at hCoreCmd
      | none =>
        cases h4 : CaseStudies.Hashbrown.stripBytePrefix (AsmCore.Process.bytesOfString "contains ") line with
        | some rest =>
          simp only [h1, h2, h3, h4] at hCoreCmd
          cases hk : AsmCore.parseDecimalU64 rest <;> simp [hk] at hCoreCmd
        | none =>
          cases h5 : CaseStudies.Hashbrown.stripBytePrefix (AsmCore.Process.bytesOfString "with_capacity ") line with
          | some rest =>
            simp only [h1, h2, h3, h4, h5] at hCoreCmd
            cases hc : AsmCore.parseDecimalU64 rest with
            | none => simp [hc] at hCoreCmd
            | some cap' =>
              simp only [hc] at hCoreCmd
              by_cases hle : cap'.toNat ≤ CaseStudies.Hashbrown.MaxWithCapacity
              · simp only [bind, Option.bind, hle, guard, pure, ↓reduceIte, Option.some.injEq] at hCoreCmd
                cases hCoreCmd; exact hle
              · simp [bind, Option.bind, hle, guard, failure] at hCoreCmd
          | none =>
            simp only [h1, h2, h3, h4, h5] at hCoreCmd
            split at hCoreCmd
            · cases hCoreCmd
            · split at hCoreCmd
              · cases hCoreCmd
              · split at hCoreCmd <;> cases hCoreCmd

theorem assocLookup_eq_core (k : BitVec 64) (m : CaseStudies.Hashbrown.CliMap) :
    Pure.assocLookup k m = CaseStudies.Hashbrown.cliMapLookup k m := by
  induction m with
  | nil => rfl
  | cons kv rest ih =>
    rcases kv with ⟨k', v'⟩
    simp only [Pure.assocLookup, CaseStudies.Hashbrown.cliMapLookup, ih]

theorem cliMapErase_eq_core (k : BitVec 64) (m : CaseStudies.Hashbrown.CliMap) :
    Pure.assocErase k m = CaseStudies.Hashbrown.cliMapErase k m := by
  induction m with
  | nil => rfl
  | cons kv rest ih =>
    rcases kv with ⟨k', v'⟩
    simp only [Pure.assocErase, CaseStudies.Hashbrown.cliMapErase, ih]

theorem cliMapInsert_eq_core (k v : BitVec 64) (m : CaseStudies.Hashbrown.CliMap) :
    Pure.assocInsert k v m = CaseStudies.Hashbrown.cliMapInsert k v m := by
  simp only [Pure.assocInsert, CaseStudies.Hashbrown.cliMapInsert, cliMapErase_eq_core]

theorem evalLines_eq_foldl (lines : List (List (BitVec 8))) :
    CaseStudies.Hashbrown.evalLines lines =
      let (_, o, e) := lines.foldl evalCoreStep ([], [], [])
      (o, e) := rfl

theorem splitOnByte_prefix_no_nl (bs : List (BitVec 8)) (j : Nat)
    (hj : j ≤ bs.length) (hNo : ∀ (i : Nat) (hi : i < j), bs[i]'(Nat.lt_of_lt_of_le hi hj) ≠ 0x0a#8) :
    (∀ hlt : j < bs.length, bs[j]'hlt = 0x0a#8 →
      CaseStudies.Hashbrown.splitOnByte 0x0a#8 bs =
        bs.take j :: CaseStudies.Hashbrown.splitOnByte 0x0a#8 (bs.drop (j + 1))) ∧
    (j = bs.length → CaseStudies.Hashbrown.splitOnByte 0x0a#8 bs = [bs]) := by
  induction bs generalizing j with
  | nil =>
    constructor
    · intro hlt; cases hlt
    · intro _; rfl
  | cons b rest ih =>
    cases j with
    | zero =>
      constructor
      · intro _ hEq
        simp only [List.getElem_cons_zero] at hEq
        simp [CaseStudies.Hashbrown.splitOnByte, hEq]
      · intro h0; simp at h0
    | succ j' =>
      have hbNe : b ≠ 0x0a#8 := by
        have h0 := hNo 0 (by omega)
        simpa using h0
      have hbBeq : (b == 0x0a#8) = false := beq_eq_false_iff_ne.mpr hbNe
      have hRest := ih j' (by simp at hj; omega) (fun i hi => by
        have h := hNo (i + 1) (by omega)
        simpa using h)
      constructor
      · intro hlt hEq
        have hlt' : j' < rest.length := by simp at hlt; omega
        have hEq' : rest[j']'hlt' = 0x0a#8 := by simpa using hEq
        have hSp := hRest.1 hlt' hEq'
        simp only [CaseStudies.Hashbrown.splitOnByte, hbBeq, Bool.false_eq_true, ↓reduceIte, hSp,
          List.take_succ_cons, List.drop_succ_cons]
      · intro hLen
        have hLen' : j' = rest.length := by simp at hLen; omega
        have hSp := hRest.2 hLen'
        simp only [CaseStudies.Hashbrown.splitOnByte, hbBeq, Bool.false_eq_true, ↓reduceIte, hSp]

theorem dropLast_eq_take_pred (bs : List (BitVec 8)) (hPos : 0 < bs.length) :
    bs.dropLast = bs.take (bs.length - 1) := by
  cases bs with
  | nil => simp at hPos
  | cons b rest =>
    induction rest generalizing b with
    | nil => simp
    | cons b2 rest2 ih =>
      simp only [List.dropLast_cons_of_ne_nil (List.cons_ne_nil _ _), List.length_cons,
        Nat.add_sub_cancel, List.take_succ_cons]
      have hRec := ih b2 (by simp)
      simp only [List.length_cons, Nat.add_sub_cancel] at hRec
      rw [hRec]

theorem getLast?_eq_getElem_pred {bs : List (BitVec 8)} (hPos : 0 < bs.length) :
    bs.getLast? = some (bs[bs.length - 1]'(by omega)) := by
  have hNe : bs ≠ [] := List.ne_nil_of_length_pos hPos
  rw [List.getLast?_eq_some_getLast hNe, List.getLast_eq_getElem]

/-! ## 4. `bupdPreV4Spec`, `rustMainEnvCtx`, & Stack-Frame / Budget Helpers -/

/-- Wrap a `V4CallSpec` precondition in `|==>` (free at call boundaries by `X86.Reaches.bupd_left`). -/
@[expose] def bupdPreV4Spec (spec : V4CallSpec X86.SepProp) : V4CallSpec X86.SepProp where
  cc := spec.cc
  pre := fun args => |==> spec.pre args
  post := spec.post

theorem fnSpecAt_bupdPre {runCfg : X86.RunCfg} {addr : BitVec 64} {ctx : X86.SepProp}
    {fs : FnSpec} (h : FnSpecAt runCfg addr ctx fs) :
    FnSpecAt runCfg addr ctx { fs with spec := bupdPreV4Spec fs.spec } := by
  intro rb retAddr cap hRsp hDf hStack
  refine X86.Reaches.bupd_left ?_ (h rb retAddr cap hRsp hDf hStack)
  dsimp only [bupdPreV4Spec]
  refine X86.Entails.trans (by sep_perm : _ ⊢ (|==> fs.spec.pre (readCallConvArgs fs.cc rb)) ∗ _) ?_
  exact X86.Entails.trans (X86.bupd_frame_r _ _) (X86.bupd_mono (by sep_perm))

/-- Frame an arbitrary resource `R` across a `V4CallSpec` while absorbing `|==>` on the combined
    precondition (used at `hashbrown_new` to fire `QBuf ⊢ |==> QBufPool ∗ M.Pool` at Block 20). -/
@[expose] def frameBupdV4Spec (spec : V4CallSpec X86.SepProp) (R : X86.SepProp) :
    V4CallSpec X86.SepProp where
  cc := spec.cc
  pre := fun args => |==> (spec.pre args ∗ R)
  post := fun args rets => spec.post args rets ∗ R

theorem fnSpecAt_frameBupd {runCfg : X86.RunCfg} {addr : BitVec 64} {ctx : X86.SepProp}
    {fs : FnSpec} (R : X86.SepProp) (h : FnSpecAt runCfg addr ctx fs) :
    FnSpecAt runCfg addr ctx { fs with spec := frameBupdV4Spec fs.spec R } := by
  intro rb retAddr cap hRsp hDf hStack
  refine X86.Reaches.bupd_left ?_ (X86.Reaches.mono_post (fun pc' => ?_)
    (X86.Reaches.frame R (h rb retAddr cap hRsp hDf hStack)))
  · dsimp only [frameBupdV4Spec]
    refine X86.Entails.trans (by sep_perm : _ ⊢
      (|==> (fs.spec.pre (readCallConvArgs fs.cc rb) ∗ R)) ∗ _) ?_
    exact X86.Entails.trans (X86.bupd_frame_r _ _) (X86.bupd_mono (by sep_perm))
  · dsimp only [frameBupdV4Spec]
    refine X86.Entails.trans (X86.Entails.of_eq (X86.sepConj_assoc _ _ _)) ?_
    refine X86.sepConj_mono X86.Entails.rfl ?_
    rw [X86.sepExists_sepConj_left]
    exact X86.sepExists_mono fun _ => by sep_perm

/-- Record the single `rax` return value in `post` for `sysv6Cc` void callees so `rets.reverse ++ env`
    reduces cleanly after `wpOps_call_erased_rule`. -/
@[expose] def ret1V4Spec (spec : V4CallSpec X86.SepProp) : V4CallSpec X86.SepProp where
  cc := spec.cc
  pre := spec.pre
  post := fun args rets => ⌜∃ v : BitVec 64, rets = [.int .w64 v]⌝ ∗ spec.post args rets

theorem fnSpecAt_ret1 {runCfg : X86.RunCfg} {addr : BitVec 64} {ctx : X86.SepProp}
    {fs : FnSpec} (hCc : fs.cc = sysv6Cc) (h : FnSpecAt runCfg addr ctx fs) :
    FnSpecAt runCfg addr ctx { fs with spec := ret1V4Spec fs.spec } := by
  intro rb retAddr cap hRsp hDf hStack
  refine X86.Reaches.mono_post (fun pc' => ?_) (h rb retAddr cap hRsp hDf hStack)
  refine X86.sepConj_mono X86.Entails.rfl (X86.sepExists_mono fun rb' => ?_)
  dsimp only [ret1V4Spec]
  refine X86.sepConj_mono X86.Entails.rfl (X86.sepConj_mono X86.Entails.rfl
    (X86.sepConj_mono X86.Entails.rfl (X86.sepConj_mono X86.Entails.rfl ?_)))
  refine X86.pure_sepConj_intro_left ⟨rb'.readReg64 .rax, ?_⟩ X86.Entails.rfl
  rw [hCc]; rfl

@[expose] def rustMainEnvCtx {runCfg : X86.RunCfg} {tls : Option (BitVec 64)}
    {pl : LinkPlacement} {ctx : X86.SepProp} {M : HbAllocModel} {netBudget : Nat}
    {stdin : List (BitVec 8)}
    (io : RustMainIO runCfg pl ctx M netBudget stdin tls) : ProofLib.X86.V4.X86EnvCtx where
  symAddr := fun sid =>
    match sid with
    | 1 => pl.symAddr stdinSym
    | 2 => pl.symAddr stdinReadToEndSym
    | 3 => pl.symAddr ioErrCustomDropSym
    | 4 => pl.symAddr rustDeallocSym
    | 5 => pl.symAddr "hashbrown_new"
    | 6 => pl.symAddr "hashbrown_remove"
    | 7 => pl.atomAddr parseCommandAtom.id
    | 8 => pl.symAddr stderrInstanceSym
    | 9 => pl.atomAddr cliInvalidCmdStrAtom.id
    | 10 => pl.symAddr stderrWriteAllSym
    | 11 => pl.symAddr "hashbrown_contains_key"
    | 12 => pl.symAddr "hashbrown_get"
    | 13 => pl.atomAddr printU64Atom.id
    | 14 => pl.symAddr "hashbrown_is_empty"
    | 15 => pl.atomAddr printBoolAtom.id
    | 16 => pl.symAddr "hashbrown_insert"
    | 17 => pl.symAddr "hashbrown_drop"
    | 18 => pl.symAddr "hashbrown_with_capacity"
    | 19 => pl.symAddr "hashbrown_len"
    | 20 => pl.symAddr "hashbrown_clear"
    | 21 => pl.atomAddr cliNoneStrAtom.id
    | 22 => pl.symAddr printSym
    | 23 => pl.atomAddr cliLineTooLongStrAtom.id
    | _ => 0#64
  calls := fun sid ccId spec =>
    (sid = 1 ∧ ccId = ccSysv6 ∧ spec = rustMainStdinV4Spec io.stdinHandle io.PStdin io.PRead) ∨
    (sid = 2 ∧ ccId = ccSysv6Ret2 ∧ ∃ hPtr vPtr,
      spec = rustMainReadToEndV4Spec hPtr vPtr io.stdinHandle 0 1#64 [] stdin io.PRead io.QBuf) ∨
    (sid = 4 ∧ ccId = ccSysv6 ∧ ∃ bufPtr vecCap,
      spec = bupdPreV4Spec (ret1V4Spec (rustVecDeallocV4Spec bufPtr vecCap io.QBufExit io.QEnd))) ∨
    (sid = 5 ∧ ccId = ccSysv6 ∧ ∃ mapPtr R,
      spec = frameBupdV4Spec (hbNewV4Spec M.Block mapPtr) R) ∨
    (sid = 6 ∧ ccId = ccSysv6Ret2 ∧ ∃ mapPtr k entries m,
      spec = hbRemoveV4Spec M.Block mapPtr k entries m) ∨
    (sid = 7 ∧ ccId = ccSysv6 ∧ ∃ outPtr linePtr line,
      spec = bupdPreV4Spec (cliParseCommandV4Spec outPtr linePtr .full line)) ∨
    (sid = 10 ∧ ccId = ccSysv6 ∧ ∃ selfPtr bufPtr bufLen bs err,
      ((bufPtr = pl.atomAddr cliInvalidCmdStrAtom.id ∧ bufLen = 23#64 ∧
          bs = AsmCore.Process.bytesOfString "error: invalid command\n") ∨
       (bufPtr = pl.atomAddr cliLineTooLongStrAtom.id ∧ bufLen = 21#64 ∧
          bs = AsmCore.Process.bytesOfString "error: line too long\n")) ∧
      spec = stderrWriteAllV4Spec selfPtr bufPtr bufLen
        (X86.ptsToU64 selfPtr .full (pl.symAddr stderrInstanceSym) ∗ io.StderrRes err)
        (fun ret => ⌜ret = 0#64⌝ ∗
          X86.ptsToU64 selfPtr .full (pl.symAddr stderrInstanceSym) ∗ io.StderrRes (err ++ bs))) ∨
    (sid = 11 ∧ ccId = ccSysv6 ∧ ∃ mapPtr k entries m,
      spec = hbContainsKeyV4Spec M.Block mapPtr k entries m) ∨
    (sid = 12 ∧ ccId = ccSysv6Ret2 ∧ ∃ mapPtr k entries m,
      spec = hbGetV4Spec M.Block mapPtr k entries m) ∨
    (sid = 13 ∧ ccId = ccSysv6 ∧ ∃ v out sc liveUsed liveTables,
      spec = ret1V4Spec (printU64FnSpec v
        (io.StdoutRes sc out ∗ M.Pool netBudget liveUsed liveTables sc)
        (io.StdoutRes false (out ++ AsmCore.formatDecimalNat v.toNat ++ [0x0a#8]) ∗
          M.Pool netBudget liveUsed liveTables false)
        io.printU64StackNeed tls).spec) ∨
    (sid = 14 ∧ ccId = ccSysv6 ∧ ∃ mapPtr entries m,
      spec = hbIsEmptyV4Spec M.Block mapPtr entries m) ∨
    (sid = 15 ∧ ccId = ccSysv6 ∧ ∃ b out sc liveUsed liveTables,
      spec = cliPrintBoolV4Spec b
        (io.StdoutRes sc out ∗ M.Pool netBudget liveUsed liveTables sc)
        (io.StdoutRes false (out ++ formatBoolOut b) ∗
          M.Pool netBudget liveUsed liveTables false)) ∨
    (sid = 16 ∧ ccId = ccSysv6Ret2 ∧ ∃ mapPtr k v entries m liveUsed sc,
      spec = hbInsertV4Spec M mapPtr k v entries m netBudget liveUsed sc) ∨
    (sid = 17 ∧ ccId = ccSysv6 ∧ ∃ mapPtr entries m liveUsed sc,
      spec = ret1V4Spec (hbDropV4Spec M mapPtr entries m netBudget liveUsed sc)) ∨
    (sid = 18 ∧ ccId = ccSysv6 ∧ ∃ mapPtr cap liveUsed sc,
      spec = hbWithCapacityV4Spec M mapPtr cap netBudget liveUsed sc) ∨
    (sid = 19 ∧ ccId = ccSysv6 ∧ ∃ mapPtr entries m,
      spec = hbLenV4Spec M.Block mapPtr entries m) ∨
    (sid = 20 ∧ ccId = ccSysv6 ∧ ∃ mapPtr entries m,
      spec = ret1V4Spec (hbClearV4Spec M.Block mapPtr entries m)) ∨
    (sid = 22 ∧ ccId = ccSysv6 ∧ ∃ out sc liveUsed liveTables,
      spec = rustPrintLitV4Spec (pl.atomAddr cliNoneStrAtom.id)
        (AsmCore.Process.bytesOfString "none\n")
        (io.StdoutRes sc out ∗ M.Pool netBudget liveUsed liveTables sc)
        (io.StdoutRes false (out ++ AsmCore.Process.bytesOfString "none\n") ∗
          M.Pool netBudget liveUsed liveTables false))
  callsInd := fun _ _ _ => False

@[expose] def rustMainCalleeStack {runCfg : X86.RunCfg} {tls : Option (BitVec 64)}
    {pl : LinkPlacement} {ctx : X86.SepProp} {M : HbAllocModel} {netBudget : Nat}
    {stdin : List (BitVec 8)}
    (ops : HashbrownX86MapOps runCfg pl ctx M tls)
    (io : RustMainIO runCfg pl ctx M netBudget stdin tls) : SymId → Nat := fun sid =>
  match sid with
  | 1 => io.stdinStackNeed
  | 2 => io.readToEndStackNeed
  | 3 => 0
  | 4 => io.vecDeallocStackNeed
  | 5 => 0
  | 6 => 16
  | 7 => 3072
  | 10 => 2048
  | 11 => 0
  | 12 => 0
  | 13 => 32 + io.printU64StackNeed
  | 14 => 0
  | 15 => 2048
  | 16 => ops.insertStackNeed
  | 17 => ops.dropStackNeed
  | 18 => max 64 (64 + max ops.withCapAllocStackNeed ops.withCapMemsetStackNeed)
  | 19 => 0
  | 20 => max 32 (24 + 8 + ops.clearMemsetStackNeed)
  | 22 => io.printNoneStackNeed
  | _ => 0

theorem align16_add_mul16_eq_zero {base : BitVec 64} (hAl : base.toNat % 16 = 0)
    (off : BitVec 64) (hOff : off.toNat % 16 = 0) :
    ((base + off) &&& 15#64 == 0#64) = true := by
  have hMod : (base + off).toNat % 16 = 0 := by
    rw [BitVec.toNat_add]
    have h1 : base.toNat < 2 ^ 64 := base.isLt
    have h2 : off.toNat < 2 ^ 64 := off.isLt
    by_cases hOv : base.toNat + off.toNat < 2 ^ 64
    · rw [Nat.mod_eq_of_lt hOv]; omega
    · have hSub : (base.toNat + off.toNat) % 2 ^ 64 = base.toNat + off.toNat - 2 ^ 64 := by
        rw [Nat.mod_eq_sub_mod (by omega), Nat.mod_eq_of_lt (by omega)]
      rw [hSub]; omega
  have hAnd : (base + off) &&& 15#64 = 0#64 := by
    apply BitVec.eq_of_toNat_eq
    rw [BitVec.toNat_and, show (15#64 : BitVec 64).toNat = 2 ^ 4 - 1 by decide,
      Nat.and_two_pow_sub_one_eq_mod]
    simpa using hMod
  rw [hAnd]; rfl

theorem ptsToUninit_136_split (a : BitVec 64) :
    X86.ptsToUninit a 136 =
      (X86.ptsToUninit a 32 ∗
       X86.ptsToUninit (a + 0x20#64) 8 ∗
       X86.ptsToUninit (a + 0x28#64) 8 ∗
       X86.ptsToUninit (a + 0x30#64) 8 ∗
       X86.ptsToUninit (a + 0x38#64) 8 ∗
       X86.ptsToUninit (a + 0x40#64) 32 ∗
       X86.ptsToUninit (a + 0x60#64) 24 ∗
       X86.ptsToUninit (a + 0x78#64) 8 ∗
       X86.ptsToUninit (a + 0x80#64) 8) := by
  have h1 := X86.ptsToUninit_add (addr := a) (n := 32) (m := 104) (by omega)
  have h2 := X86.ptsToUninit_add (addr := a + 0x20#64) (n := 8) (m := 96) (by omega)
  have h3 := X86.ptsToUninit_add (addr := a + 0x28#64) (n := 8) (m := 88) (by omega)
  have h4 := X86.ptsToUninit_add (addr := a + 0x30#64) (n := 8) (m := 80) (by omega)
  have h5 := X86.ptsToUninit_add (addr := a + 0x38#64) (n := 8) (m := 72) (by omega)
  have h6 := X86.ptsToUninit_add (addr := a + 0x40#64) (n := 32) (m := 40) (by omega)
  have h7 := X86.ptsToUninit_add (addr := a + 0x60#64) (n := 24) (m := 16) (by omega)
  have h8 := X86.ptsToUninit_add (addr := a + 0x78#64) (n := 8) (m := 8) (by omega)
  have e20 : a + BitVec.ofNat 64 32 = a + 0x20#64 := rfl
  have e28 : a + 0x20#64 + BitVec.ofNat 64 8 = a + 0x28#64 := by bv_omega
  have e30 : a + 0x28#64 + BitVec.ofNat 64 8 = a + 0x30#64 := by bv_omega
  have e38 : a + 0x30#64 + BitVec.ofNat 64 8 = a + 0x38#64 := by bv_omega
  have e40 : a + 0x38#64 + BitVec.ofNat 64 8 = a + 0x40#64 := by bv_omega
  have e60 : a + 0x40#64 + BitVec.ofNat 64 32 = a + 0x60#64 := by bv_omega
  have e78 : a + 0x60#64 + BitVec.ofNat 64 24 = a + 0x78#64 := by bv_omega
  have e80 : a + 0x78#64 + BitVec.ofNat 64 8 = a + 0x80#64 := by bv_omega
  rw [e20] at h1; rw [e28] at h2; rw [e30] at h3; rw [e38] at h4
  rw [e40] at h5; rw [e60] at h6; rw [e78] at h7; rw [e80] at h8
  rw [show (136 : Nat) = 32 + 104 from rfl, h1,
      show (104 : Nat) = 8 + 96 from rfl, h2,
      show (96 : Nat) = 8 + 88 from rfl, h3,
      show (88 : Nat) = 8 + 80 from rfl, h4,
      show (80 : Nat) = 8 + 72 from rfl, h5,
      show (72 : Nat) = 32 + 40 from rfl, h6,
      show (40 : Nat) = 24 + 16 from rfl, h7,
      show (16 : Nat) = 8 + 8 from rfl, h8]

theorem ptsToUninit_32_split8_24 (a : BitVec 64) :
    X86.ptsToUninit a 32 = (X86.ptsToUninit a 8 ∗ X86.ptsToUninit (a + 8#64) 24) :=
  X86.ptsToUninit_add (addr := a) (n := 8) (m := 24) (by omega)

theorem ptsToUninit_32_split16 (a : BitVec 64) :
    X86.ptsToUninit a 32 = (X86.ptsToUninit a 16 ∗ X86.ptsToUninit (a + 0x10#64) 16) :=
  X86.ptsToUninit_add (addr := a) (n := 16) (m := 16) (by omega)

theorem ptsToU64_to_uninit8 (a v : BitVec 64) :
    X86.ptsToU64 a .full v ⊢ |==> X86.ptsToUninit a 8 := by
  simpa [X86.ptsToU64, AsmCore.leBytes64] using X86.ptsTo_to_uninit a (AsmCore.leBytes64 v)

theorem bupd_pair {P Q P' Q' : X86.SepProp}
    (hP : P ⊢ |==> P') (hQ : Q ⊢ |==> Q') : (P ∗ Q) ⊢ |==> (P' ∗ Q') :=
  X86.Entails.trans (X86.sepConj_mono hP hQ) (X86.bupd_sepConj _ _)

theorem bupd_reclaim_cliCmdSret (outPtr : BitVec 64) (cmd : Option PureCliCmd) :
    cliCmdSretOwn outPtr cmd ⊢ |==> X86.ptsToUninit outPtr 24 := by
  have h8_16 : X86.ptsToUninit outPtr 24 =
      (X86.ptsToUninit outPtr 8 ∗ X86.ptsToUninit (outPtr + 8#64) 16) :=
    X86.ptsToUninit_add (addr := outPtr) (n := 8) (m := 16) (by omega)
  have h8_8_8 : X86.ptsToUninit outPtr 24 =
      (X86.ptsToUninit outPtr 8 ∗ X86.ptsToUninit (outPtr + 8#64) 8 ∗
        X86.ptsToUninit (outPtr + 16#64) 8) := by
    have h2 := X86.ptsToUninit_add (addr := outPtr + 8#64) (n := 8) (m := 8) (by omega)
    have ha16 : outPtr + 8#64 + 8#64 = outPtr + 16#64 := by bv_omega
    rw [ha16] at h2
    rw [h8_16, show (16 : Nat) = 8 + 8 from rfl, h2]
  cases cmd with
  | none =>
    dsimp only [cliCmdSretOwn]; rw [h8_16]
    exact X86.Entails.trans (X86.sepConj_mono (ptsToU64_to_uninit8 outPtr _) X86.Entails.rfl)
      (X86.bupd_frame_r _ _)
  | some c =>
    cases c with
    | insert k v =>
      dsimp only [cliCmdSretOwn]; rw [h8_8_8]
      exact bupd_pair (ptsToU64_to_uninit8 outPtr _)
        (bupd_pair (ptsToU64_to_uninit8 (outPtr + 8#64) k) (ptsToU64_to_uninit8 (outPtr + 16#64) v))
    | get k | remove k | contains k | withCapacity k =>
      dsimp only [cliCmdSretOwn]; rw [h8_8_8]
      exact X86.Entails.trans (X86.sepConj_mono (ptsToU64_to_uninit8 outPtr _)
        (X86.Entails.trans (X86.sepConj_mono (ptsToU64_to_uninit8 (outPtr + 8#64) k) X86.Entails.rfl)
          (X86.bupd_frame_r _ _)))
        (X86.bupd_sepConj _ _)
    | len | isEmpty | clear =>
      dsimp only [cliCmdSretOwn]; rw [h8_16]
      exact X86.Entails.trans (X86.sepConj_mono (ptsToU64_to_uninit8 outPtr _) X86.Entails.rfl)
        (X86.bupd_frame_r _ _)

theorem rawMapHdrOwn_eq_two16 (p : BitVec 64) (h : RawMapHdr) :
    rawMapHdrOwn p .full h =
      (X86.ptsTo p .full (AsmCore.leBytes64 h.ctrl ++ AsmCore.leBytes64 h.bucketMask) ∗
       X86.ptsTo (p + 0x10#64) .full (AsmCore.leBytes64 h.growthLeft ++ AsmCore.leBytes64 h.items)) := by
  dsimp only [rawMapHdrOwn, X86.ptsToU64]
  have h1 := X86.ptsTo_append (addr := p) (q := .full)
    (bs1 := AsmCore.leBytes64 h.ctrl) (bs2 := AsmCore.leBytes64 h.bucketMask)
    (by simp [AsmCore.leBytes64])
  have h2 := X86.ptsTo_append (addr := p + 0x10#64) (q := .full)
    (bs1 := AsmCore.leBytes64 h.growthLeft) (bs2 := AsmCore.leBytes64 h.items)
    (by simp [AsmCore.leBytes64])
  have e8 : p + BitVec.ofNat 64 (AsmCore.leBytes64 h.ctrl).length = p + 8#64 := rfl
  have e24 : p + 0x10#64 + BitVec.ofNat 64 (AsmCore.leBytes64 h.growthLeft).length = p + 24#64 := by
    change p + 0x10#64 + 8#64 = p + 24#64; bv_omega
  rw [e8] at h1; rw [e24] at h2
  rw [h1, h2]
  exact (X86.sepConj_assoc _ _ _).symm

theorem leBytes128_eq_leBytes64_append (a b : BitVec 64) :
    AsmCore.leBytes128 (AsmCore.word128OfBytesLE (AsmCore.leBytes64 a ++ AsmCore.leBytes64 b) 0) =
      AsmCore.leBytes64 a ++ AsmCore.leBytes64 b := by
  have h := Val.encodeLE_decodeLE (w := .w128) (bs := AsmCore.leBytes64 a ++ AsmCore.leBytes64 b) rfl
  simp only [Val.encodeLE, Val.decodeLE, Val.as128] at h
  exact h

theorem bupd_reclaim_rawMapHdrOwn16 (p : BitVec 64) (h : RawMapHdr) :
    (X86.ptsTo p .full (AsmCore.leBytes64 h.ctrl ++ AsmCore.leBytes64 h.bucketMask) ∗
     X86.ptsTo (p + 0x10#64) .full (AsmCore.leBytes64 h.growthLeft ++ AsmCore.leBytes64 h.items)) ⊢
      |==> X86.ptsToUninit p 32 := by
  rw [← rawMapHdrOwn_eq_two16]
  exact rawMapHdrOwn_to_uninit p h

theorem bupd_reclaim_vecBuf (bufPtr : BitVec 64) (bs : List (BitVec 8)) (vecCap : Nat)
    (hLe : bs.length ≤ vecCap) (hCap64 : vecCap < 2 ^ 64) :
    (X86.ptsTo bufPtr .full bs ∗
     X86.ptsToUninit (bufPtr + BitVec.ofNat 64 bs.length) (vecCap - bs.length)) ⊢
      |==> X86.ptsToUninit bufPtr vecCap := by
  have hAdd : X86.ptsToUninit bufPtr vecCap =
      (X86.ptsToUninit bufPtr bs.length ∗
       X86.ptsToUninit (bufPtr + BitVec.ofNat 64 bs.length) (vecCap - bs.length)) := by
    have h := X86.ptsToUninit_add (addr := bufPtr) (n := bs.length) (m := vecCap - bs.length)
      (by omega)
    simpa [Nat.add_sub_of_le hLe] using h
  rw [hAdd]
  exact X86.Entails.trans (X86.sepConj_mono (X86.ptsTo_to_uninit bufPtr bs) X86.Entails.rfl)
    (X86.bupd_frame_r _ _)

theorem ab0_sub_bounds {ab0 : BitVec 64} (hAl : ab0.toNat % 16 = 0)
    (hNe : ab0 ≠ 0#64) (hBd : ab0.toNat + 136 ≤ 2 ^ 64) :
    (ab0 + 0x40#64 ≠ 0#64 ∧ (ab0 + 0x40#64).toNat % 8 = 0 ∧ (ab0 + 0x40#64).toNat + 32 ≤ 2 ^ 64) ∧
    (ab0 ≠ 0#64 ∧ ab0.toNat % 8 = 0 ∧ ab0.toNat + 32 ≤ 2 ^ 64) ∧
    ((ab0 + 0x60#64).toNat + 24 ≤ 2 ^ 64) := by
  have h40 : (ab0 + 0x40#64).toNat = ab0.toNat + 64 := by
    rw [BitVec.toNat_add, show (0x40#64 : BitVec 64).toNat = 64 by decide,
      Nat.mod_eq_of_lt (by omega)]
  have h60 : (ab0 + 0x60#64).toNat = ab0.toNat + 96 := by
    rw [BitVec.toNat_add, show (0x60#64 : BitVec 64).toNat = 96 by decide,
      Nat.mod_eq_of_lt (by omega)]
  refine ⟨⟨?_, by omega, by omega⟩, ⟨hNe, by omega, by omega⟩, by omega⟩
  intro h0
  have := congrArg BitVec.toNat h0
  simp only [BitVec.toNat_zero] at this
  omega

theorem fullCapacity_pow2_eq_rm {k : Nat} (hk : 2 ≤ k) :
    Pure.fullCapacity (2 ^ k) = if k = 2 then 3 else 7 * 2 ^ (k - 3) := by
  unfold Pure.fullCapacity
  by_cases h2 : k = 2
  · subst h2; decide
  · have hPos : 2 ^ k ≠ 0 := by have := Nat.pow_pos (a := 2) (n := k) (by omega); omega
    by_cases h3 : k = 3
    · subst h3; decide
    · have hGe4 : 4 ≤ k := by omega
      have hGt8 : ¬ (2 ^ k ≤ 8) := by
        have : 2 ^ 4 ≤ 2 ^ k := Nat.pow_le_pow_right (by omega) hGe4
        omega
      have hSplit : 2 ^ k = 8 * 2 ^ (k - 3) := by
        rw [show (8 : Nat) = 2 ^ 3 by decide, ← Nat.pow_add, Nat.add_sub_of_le (by omega)]
      simp only [h2, hPos, hGt8, ↓reduceIte]
      omega

/-- `with_capacity cap` (`cap ≤ MaxWithCapacity = 4096`) fits within `netBudget` for any
    `HashbrownPoolBudgetOk M netBudget L`. -/
theorem withCapacity_cost16_le_netBudget {M : HbAllocModel} {netBudget L cap : Nat}
    (hBudOk : HashbrownPoolBudgetOk M netBudget L)
    (hCap : cap ≤ CaseStudies.Hashbrown.MaxWithCapacity) :
    M.liveCost (List.replicate (capacityToBuckets cap) Pure.BucketEntry.empty) ≤ netBudget := by
  rcases hBudOk with ⟨_, hNetLe, hCostLe⟩
  have hPure := Pure.withCapacity_cost_le_netBudget (cap := cap)
    (show cap ≤ Pure.PureMaxWithCapacity from hCap) L
  by_cases h0 : cap = 0
  · subst h0; simp [capacityToBuckets, HbAllocModel.liveCost]
  · have hPow : ∃ k : Nat, 2 ≤ k ∧ k ≤ 30 ∧ capacityToBuckets cap = 2 ^ k := by
      by_cases h14 : cap ≤ 14
      · have hCases : cap = 1 ∨ cap = 2 ∨ cap = 3 ∨ cap = 4 ∨ cap = 5 ∨ cap = 6 ∨ cap = 7 ∨
            cap = 8 ∨ cap = 9 ∨ cap = 10 ∨ cap = 11 ∨ cap = 12 ∨ cap = 13 ∨ cap = 14 := by omega
        rcases hCases with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
        · exact ⟨2, by omega, by omega, by decide⟩
        · exact ⟨2, by omega, by omega, by decide⟩
        · exact ⟨2, by omega, by omega, by decide⟩
        · exact ⟨3, by omega, by omega, by decide⟩
        · exact ⟨3, by omega, by omega, by decide⟩
        · exact ⟨3, by omega, by omega, by decide⟩
        · exact ⟨3, by omega, by omega, by decide⟩
        · exact ⟨4, by omega, by omega, by decide⟩
        · exact ⟨4, by omega, by omega, by decide⟩
        · exact ⟨4, by omega, by omega, by decide⟩
        · exact ⟨4, by omega, by omega, by decide⟩
        · exact ⟨4, by omega, by omega, by decide⟩
        · exact ⟨4, by omega, by omega, by decide⟩
        · exact ⟨4, by omega, by omega, by decide⟩
      · have h15 : 15 ≤ cap := by omega
        have hCap27 : cap ≤ 7 * 2 ^ 27 := by
          dsimp only [CaseStudies.Hashbrown.MaxWithCapacity] at hCap; omega
        obtain ⟨k, hk5, hk30, hEq, _, _, _⟩ := capacityToBuckets_large_pow2 h15 hCap27
        exact ⟨k, by omega, hk30, hEq⟩
    rcases hPow with ⟨k, hk2, hk30, hEq⟩
    have hLiveEq : M.liveCost (List.replicate (capacityToBuckets cap) Pure.BucketEntry.empty) =
        M.cost (tableAllocBytes16 (2 ^ k)) := by
      simp [HbAllocModel.liveCost, hEq]
    have hPureEq : Pure.pureLiveTableCost (List.replicate (capacityToBuckets cap) Pure.BucketEntry.empty) =
        Pure.tableAllocCost (Pure.tableAllocBytes (2 ^ k)) := by
      simp [Pure.pureLiveTableCost, hEq]
    rw [hLiveEq]
    rw [hPureEq] at hPure
    have hC := hCostLe k hk2 hk30
    omega

private theorem resize_lin_aux (B L : Nat) (h : 105 * B ≤ 8 * L + 320008) :
    17 * B + 4096 + (34 * B + 4096) ≤ 331648 + 5 * L := by
  omega

/-- Weight-invariant resize bound for 16-byte-group `SwissTableInv16`: whenever a non-empty table
    has `growthLeft = 0` and satisfies `assocMapWeight m + 20 * countP isDeleted ≤ L + 1` with
    `L ≤ PureMaxStdin` (`10 GiB`), doubling never overflows `2 ^ 30` (`entries.length ≤ 2 ^ 29`)
    and `tableAllocCost (2^k) + tableAllocCost (2 * 2^k) ≤ hashbrownNetBudget L`. -/
theorem resize_budget16_of_weightInv {entries : List Pure.BucketEntry} {m : CaseStudies.Hashbrown.CliMap}
    {items L : Nat}
    (hInv : SwissTableInv16 entries 0 items)
    (hRef : Pure.RefinesAssocMap entries m)
    (hNe : entries ≠ [])
    (hWeight : Pure.assocMapWeight m + 20 * entries.countP Pure.BucketEntry.isDeleted ≤ L + 1)
    (hMax : L ≤ Pure.PureMaxStdin) :
    entries.length ≤ 2 ^ 29 ∧
      Pure.tableAllocCost (Pure.tableAllocBytes entries.length) +
        Pure.tableAllocCost (Pure.tableAllocBytes (2 * entries.length)) ≤
        Pure.hashbrownNetBudget L := by
  rcases hInv with ⟨rfl, _, _⟩ | ⟨k, hk2, hk30, hLen, hIt, hCap, _, _⟩
  · exact absurd rfl hNe
  have hCntFull : entries.countP Pure.BucketEntry.isFull = m.length := hRef.2.1
  have hWt15 : 15 * m.length ≤ Pure.assocMapWeight m + 40000 :=
    Pure.assocMapWeight_add_40000_ge_fifteen_mul hRef.1
  have hCapBound : 15 * Pure.fullCapacity (2 ^ k) ≤ L + 40001 := by omega
  have hK29 : k ≤ 29 := Classical.byContradiction fun hGt => by
    have hK30 : k = 30 := by omega
    subst hK30
    have hFc30 : Pure.fullCapacity (2 ^ 30) = 7 * 2 ^ 27 := by decide
    have hMaxEq : Pure.PureMaxStdin = 10 * 2 ^ 30 := rfl
    rw [hFc30] at hCapBound
    omega
  refine ⟨by rw [hLen]; exact Nat.pow_le_pow_right (by omega) hK29, ?_⟩
  rw [hLen]
  by_cases hSmall : k ≤ 14
  · have hNet945 := Pure.hashbrownNetBudget_ge_945936 L
    have hSmallCost :
        Pure.tableAllocCost (Pure.tableAllocBytes (2 ^ k)) +
          Pure.tableAllocCost (Pure.tableAllocBytes (2 * 2 ^ k)) ≤ 945936 := by
      have hCases : k = 2 ∨ k = 3 ∨ k = 4 ∨ k = 5 ∨ k = 6 ∨ k = 7 ∨ k = 8 ∨
          k = 9 ∨ k = 10 ∨ k = 11 ∨ k = 12 ∨ k = 13 ∨ k = 14 := by omega
      rcases hCases with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
        decide
    omega
  · have hGe15 : 15 ≤ k := by omega
    have hFcEq : Pure.fullCapacity (2 ^ k) = 7 * 2 ^ (k - 3) := by
      rw [fullCapacity_pow2_eq_rm hk2, ite_eq_right (by omega)]
    have hPow8 : 2 ^ k = 8 * 2 ^ (k - 3) := by
      rw [show (8 : Nat) = 2 ^ 3 by decide, ← Nat.pow_add, Nat.add_sub_of_le (by omega)]
    have hPow4096 : 2 ^ k = 4096 * 2 ^ (k - 12) := by
      rw [show (4096 : Nat) = 2 ^ 12 by decide, ← Nat.pow_add, Nat.add_sub_of_le (by omega)]
    have hGe2_15 : 32768 ≤ 2 ^ k := by
      simpa using Nat.pow_le_pow_right (n := 2) (by omega) hGe15
    have h105 : 105 * 2 ^ k ≤ 8 * L + 320008 := by
      rw [hFcEq] at hCapBound; omega
    have hLGe : 131052 ≤ L := by omega
    have hCost1 : Pure.tableAllocCost (Pure.tableAllocBytes (2 ^ k)) = 17 * 2 ^ k + 4096 := by
      have hGeMmap : VerifiedLibraries.Mallocng.Pure.MMAP_THRESHOLD ≤ Pure.tableAllocBytes (2 ^ k) := by
        unfold VerifiedLibraries.Mallocng.Pure.MMAP_THRESHOLD Pure.tableAllocBytes; omega
      rw [VerifiedLibraries.RustStd.Pure.tableAllocCost_of_ge_mmap hGeMmap]
      unfold Arm64.Process.pageAlignUp Arm64.Obj.pageSize Pure.tableAllocBytes
      rw [hPow4096]; omega
    have hCost2 : Pure.tableAllocCost (Pure.tableAllocBytes (2 * 2 ^ k)) = 34 * 2 ^ k + 4096 := by
      have hGeMmap : VerifiedLibraries.Mallocng.Pure.MMAP_THRESHOLD ≤ Pure.tableAllocBytes (2 * 2 ^ k) := by
        unfold VerifiedLibraries.Mallocng.Pure.MMAP_THRESHOLD Pure.tableAllocBytes; omega
      rw [VerifiedLibraries.RustStd.Pure.tableAllocCost_of_ge_mmap hGeMmap]
      unfold Arm64.Process.pageAlignUp Arm64.Obj.pageSize Pure.tableAllocBytes
      rw [hPow4096]; omega
    have hNetEq : Pure.hashbrownNetBudget L = 331648 + 5 * L := by
      simp only [VerifiedLibraries.RustStd.Pure.hashbrownNetBudget,
        VerifiedLibraries.RustStd.Pure.hashbrownStdinPhysBound,
        show ¬(L ≤ 4095) by omega, show ¬(L ≤ 16383) by omega,
        show ¬(L ≤ 32767) by omega, show ¬(L ≤ 65535) by omega,
        show ¬(L < 131052) by omega, ↓reduceIte]
      omega
    rw [hCost1, hCost2, hNetEq]
    exact resize_lin_aux (2 ^ k) L h105

/-- Pure `InsertBudgetOk` step lemma for `SwissTableInv16` from `HashbrownPoolBudgetOk` and
    `weightInv` (`assocMapWeight m + 20 * countP isDeleted ≤ L + 1`). -/
theorem insertBudgetOk16_of_weightInv {M : HbAllocModel} {netBudget L growthLeft items : Nat}
    {entries : List Pure.BucketEntry} {m : CaseStudies.Hashbrown.CliMap}
    (hBudOk : HashbrownPoolBudgetOk M netBudget L)
    (hInv : SwissTableInv16 entries growthLeft items)
    (hRef : Pure.RefinesAssocMap entries m)
    (hLiveLe : M.liveCost entries ≤ netBudget)
    (hWeight : Pure.assocMapWeight m + 20 * entries.countP Pure.BucketEntry.isDeleted ≤ L + 1) :
    InsertBudgetOk M entries netBudget (M.liveCost entries) := by
  rcases hBudOk with ⟨hMax, hNetLe, hCostLe⟩
  refine ⟨Nat.le_refl _, hLiveLe, ?_, ?_⟩
  · intro hNil
    subst hNil
    have hC4 : M.cost (tableAllocBytes16 4) ≤ Pure.tableAllocCost (Pure.tableAllocBytes 4) :=
      hCostLe 2 (by omega) (by omega)
    have hZero : Pure.tableAllocCost (Pure.tableAllocBytes 4) = 0 := by decide
    simp only [HbAllocModel.liveCost, List.isEmpty_nil, ↓reduceIte, Nat.zero_add]
    omega
  · intro _ hNe hFullCap
    rcases hInv with ⟨rfl, _, _⟩ | ⟨k, hk2, hk30, hLen, hIt, hCap, hProbe, hKeys⟩
    · exact absurd rfl hNe
    have hGr0 : growthLeft = 0 := by rw [hLen] at hFullCap; omega
    subst hGr0
    have hInv0 : SwissTableInv16 entries 0 items :=
      Or.inr ⟨k, hk2, hk30, hLen, hIt, hCap, hProbe, hKeys⟩
    obtain ⟨hLen29, hSumLe⟩ := resize_budget16_of_weightInv hInv0 hRef hNe hWeight hMax
    have hK29 : k ≤ 29 := Classical.byContradiction fun hGt => by
      have hK30 : k = 30 := by omega
      subst hK30
      have : 2 ^ 29 < 2 ^ 30 := by decide
      omega
    have hNotEmp : entries.isEmpty = false := by
      cases entries with | nil => exact absurd rfl hNe | cons _ _ => rfl
    have hLiveEq : M.liveCost entries = M.cost (tableAllocBytes16 (2 ^ k)) := by
      simp [HbAllocModel.liveCost, hNotEmp, hLen]
    have hPowSucc : 2 * 2 ^ k = 2 ^ (k + 1) := by rw [Nat.pow_succ, Nat.mul_comm]
    have hC1 : M.cost (tableAllocBytes16 (2 ^ k)) ≤ Pure.tableAllocCost (Pure.tableAllocBytes (2 ^ k)) :=
      hCostLe k hk2 hk30
    have hC2 : M.cost (tableAllocBytes16 (2 * 2 ^ k)) ≤
        Pure.tableAllocCost (Pure.tableAllocBytes (2 * 2 ^ k)) := by
      rw [hPowSucc]; exact hCostLe (k + 1) (by omega) (by omega)
    rw [hLen] at hSumLe hLen29 ⊢
    rw [hLiveEq]
    exact ⟨hLen29, by omega⟩

/-! ## 5. Reusable `rust_main` Stack-Frame Resource Bundles -/

@[expose] def rmVecHdrRes (ab : AllocaId → BitVec 64) (vecCap : Nat) (bufPtr : BitVec 64)
    (stdinLen : Nat) : X86.SepProp :=
  X86.ptsToU64 (ab 0 + 0x28#64) .full (BitVec.ofNat 64 vecCap) ∗
  X86.ptsToU64 (ab 0 + 0x30#64) .full bufPtr ∗
  X86.ptsToU64 (ab 0 + 0x38#64) .full (BitVec.ofNat 64 stdinLen)

@[expose] def rmVecBufRes (QBuf : Nat → BitVec 64 → X86.SepProp) (vecCap : Nat) (bufPtr : BitVec 64)
    (stdin : List (BitVec 8)) : X86.SepProp :=
  X86.ptsTo bufPtr .full stdin ∗
  X86.ptsToUninit (bufPtr + BitVec.ofNat 64 stdin.length) (vecCap - stdin.length) ∗
  QBuf vecCap bufPtr

@[expose] def rmScratchFree (ab : AllocaId → BitVec 64) : X86.SepProp :=
  (|==> X86.ptsToUninit (ab 0) 16) ∗ (|==> X86.ptsToUninit (ab 0 + 0x10#64) 16) ∗
  X86.ptsToUninit (ab 0 + 0x20#64) 8 ∗
  (|==> X86.ptsToUninit (ab 0 + 0x40#64) 32) ∗ (|==> X86.ptsToUninit (ab 0 + 0x60#64) 24) ∗
  (|==> X86.ptsToUninit (ab 0 + 0x78#64) 8) ∗ (|==> X86.ptsToUninit (ab 0 + 0x80#64) 8)

@[expose] def rmScratchFreePre (ab : AllocaId → BitVec 64) : X86.SepProp :=
  (|==> X86.ptsToUninit (ab 0) 16) ∗ (|==> X86.ptsToUninit (ab 0 + 0x10#64) 16) ∗
  X86.ptsToUninit (ab 0 + 0x20#64) 8 ∗
  (|==> X86.ptsToUninit (ab 0 + 0x40#64) 8) ∗ X86.ptsToUninit (ab 0 + 0x40#64 + 8#64) 24 ∗
  (|==> X86.ptsToUninit (ab 0 + 0x60#64) 24) ∗
  (|==> X86.ptsToUninit (ab 0 + 0x78#64) 8) ∗ (|==> X86.ptsToUninit (ab 0 + 0x80#64) 8)

@[expose] def rmLoopFrame (ab : AllocaId → BitVec 64) (QBuf : Nat → BitVec 64 → X86.SepProp)
    (vecCap : Nat) (bufPtr : BitVec 64) (stdin : List (BitVec 8)) : X86.SepProp :=
  rmVecHdrRes ab vecCap bufPtr stdin.length ∗ rmVecBufRes QBuf vecCap bufPtr stdin ∗
  (|==> X86.ptsToUninit (ab 0) 16) ∗ (|==> X86.ptsToUninit (ab 0 + 0x10#64) 16) ∗
  X86.ptsToUninit (ab 0 + 0x20#64) 8 ∗
  (|==> X86.ptsToUninit (ab 0 + 0x60#64) 24) ∗
  (|==> X86.ptsToUninit (ab 0 + 0x78#64) 8) ∗ (|==> X86.ptsToUninit (ab 0 + 0x80#64) 8)

theorem rmPreToFree (ab : AllocaId → BitVec 64) :
    rmScratchFreePre ab ⊢ rmScratchFree ab := by
  dsimp only [rmScratchFreePre, rmScratchFree]
  have h40 : ((|==> X86.ptsToUninit (ab 0 + 0x40#64) 8) ∗ X86.ptsToUninit (ab 0 + 0x40#64 + 8#64) 24) ⊢
      |==> X86.ptsToUninit (ab 0 + 0x40#64) 32 := by
    rw [ptsToUninit_32_split8_24 (ab 0 + 0x40#64)]
    exact X86.bupd_frame_r _ _
  refine X86.Entails.trans (by sep_perm : _ ⊢
    ((|==> X86.ptsToUninit (ab 0 + 0x40#64) 8) ∗ X86.ptsToUninit (ab 0 + 0x40#64 + 8#64) 24) ∗ _) ?_
  exact X86.Entails.trans (X86.sepConj_mono h40 X86.Entails.rfl) (by sep_perm)

theorem rmReclaimAll (ab : AllocaId → BitVec 64) (vecCap : Nat) (bufPtr : BitVec 64)
    (stdinLen : Nat) :
    (rmVecHdrRes ab vecCap bufPtr stdinLen ∗ rmScratchFree ab) ⊢ |==> X86.ptsToUninit (ab 0) 136 := by
  dsimp only [rmVecHdrRes, rmScratchFree]
  rw [ptsToUninit_136_split (ab 0), ptsToUninit_32_split16 (ab 0)]
  have hB :
      ((|==> X86.ptsToUninit (ab 0) 16) ∗ (|==> X86.ptsToUninit (ab 0 + 0x10#64) 16) ∗
       X86.ptsToUninit (ab 0 + 0x20#64) 8 ∗
       X86.ptsToU64 (ab 0 + 0x28#64) .full (BitVec.ofNat 64 vecCap) ∗
       X86.ptsToU64 (ab 0 + 0x30#64) .full bufPtr ∗
       X86.ptsToU64 (ab 0 + 0x38#64) .full (BitVec.ofNat 64 stdinLen) ∗
       (|==> X86.ptsToUninit (ab 0 + 0x40#64) 32) ∗ (|==> X86.ptsToUninit (ab 0 + 0x60#64) 24) ∗
       (|==> X86.ptsToUninit (ab 0 + 0x78#64) 8) ∗ (|==> X86.ptsToUninit (ab 0 + 0x80#64) 8)) ⊢
      |==> ((X86.ptsToUninit (ab 0) 16 ∗ X86.ptsToUninit (ab 0 + 0x10#64) 16) ∗
        X86.ptsToUninit (ab 0 + 0x20#64) 8 ∗
        X86.ptsToUninit (ab 0 + 0x28#64) 8 ∗
        X86.ptsToUninit (ab 0 + 0x30#64) 8 ∗
        X86.ptsToUninit (ab 0 + 0x38#64) 8 ∗
        X86.ptsToUninit (ab 0 + 0x40#64) 32 ∗
        X86.ptsToUninit (ab 0 + 0x60#64) 24 ∗
        X86.ptsToUninit (ab 0 + 0x78#64) 8 ∗
        X86.ptsToUninit (ab 0 + 0x80#64) 8) := by
    refine X86.Entails.trans (bupd_pair X86.Entails.rfl
      (bupd_pair X86.Entails.rfl
        (bupd_pair (X86.bupd_intro _)
          (bupd_pair (ptsToU64_to_uninit8 _ _)
            (bupd_pair (ptsToU64_to_uninit8 _ _)
              (bupd_pair (ptsToU64_to_uninit8 _ _)
                (bupd_pair X86.Entails.rfl
                  (bupd_pair X86.Entails.rfl
                    (bupd_pair X86.Entails.rfl X86.Entails.rfl))))))))) ?_
    exact X86.bupd_mono (by sep_perm)
  exact X86.Entails.trans (by sep_perm) hB

theorem bvInsertBits_0_8_truncate (x : BitVec 64) (b : BitVec 64) :
    (ProofLib.V4.bvInsertBits 0 8 x b).truncate 8 = b.truncate 8 := by
  unfold ProofLib.V4.bvInsertBits
  apply BitVec.eq_of_getLsbD_eq
  intro i hi
  simp only [BitVec.truncate, BitVec.getLsbD_setWidth, hi, decide_true, Bool.true_and,
    BitVec.shiftLeft_zero, BitVec.getLsbD_or, BitVec.getLsbD_and, BitVec.getLsbD_not,
    show ((BitVec.ofNat 64 (2 ^ 8 - 1)).getLsbD i) = true by
      have : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 ∨ i = 4 ∨ i = 5 ∨ i = 6 ∨ i = 7 := by omega
      rcases this with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide,
    show i < 64 by omega, Bool.not_true, Bool.and_false, Bool.and_true, Bool.false_or]

end -- public section

end CaseStudies.Hashbrown.X86
