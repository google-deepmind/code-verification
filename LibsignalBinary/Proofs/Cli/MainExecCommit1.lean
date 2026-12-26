/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import ProofLib.Arm64
public import VerifiedLibraries.Mallocng
public import LibsignalBinary.Proofs.Runtime.Spec -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Cli.AutoCliEngine -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Cli.IoBase -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Cli.IoDefs
public import LibsignalBinary.Proofs.Cli.MainExecDefs
public import LibsignalBinary.Proofs.Cli.MainExecParse3 -- proof-setup: allow-public-import
public import GeneratedLean.CliAtoms -- proof-setup: allow-public-import
import VerifiedLibraries.RustStd
import LibsignalBinary.Proofs.Runtime.AllocShims
import LibsignalBinary.Proofs.Protocol.DefsLayout
import LibsignalBinary.Proofs.Cli.Io
import LibsignalBinary.Proofs.Cli.ParseAlloc
import LibsignalBinary.Proofs.Cli.MainExecParse5

/-!
# `libsignal-cli` `Stores::commit` Allocator Environment & Entry Borrowing (`Cli.MainExecCommit1`)

Defines `CommitEnv` over `CliAllocIface` (unifying worst-case `MallocngIface` and pooled `.gib2`
`DeserHeap0` commit runs against `v0.92.0` `FsTree`), and proves pure/spatial `DirEntryRest` slice
borrowing and bit-level helpers for [LibsignalBinary](../../../README.md).
-/

set_option autoImplicit false

public section

namespace LibsignalBinary.Proofs.Cli.MainExecCommit1

open Arm64 ProofLib
open Arm64.Process (ProcessOutcome)
open AtomSep (
  SepProp SepPersistent Dfrac Entails AbiCallOk CodeAtomLoaded
  emp ptsTo ptsToU64 ptsToUninit
  sepExists_intro sepExists_elim pure_sepConj_elim_left pure_sepConj_intro_left
  sepConj_mono sepConj_mono_left sepConj_mono_right
)
open AtomSep.ObjLink (LinkPlacement)
open VerifiedLibraries.Mallocng (MallocngIface)
open VerifiedLibraries.RustStd (rawVecGrowCapGen)
open LibsignalBinary.Proofs.Runtime.Spec (RuntimeLoadedCtx)
open LibsignalBinary.Proofs.Runtime.AllocShims (
  rust_alloc_in_runtime_ctx rust_realloc_in_runtime_ctx rust_dealloc_block_in_runtime_ctx
)
open LibsignalBinary.Proofs.Protocol.DefsLayout (RustVecU8Own)
open LibsignalBinary.Proofs.Cli.AutoCliEngine (CliAllocIface)
open LibsignalBinary.Proofs.Cli.ExtDepsTypes (DirEntrySliceOwn)
open LibsignalBinary.Proofs.Cli.ExtDepsPlacement (CliMainCoreLoadedCtx)
open LibsignalBinary.Proofs.Cli.HrmSpecs (
  CliAllPlacement CliAllLoadedCtx DirChanges cliAllLoadedCtx_to_mainCore
)
open LibsignalBinary.Proofs.Cli.IoBase (writeFileSym)
open LibsignalBinary.Proofs.Cli.IoDefs (
  FILE_CAP mallocPhysCost_le_io_step mallocSlotsCost_le_io_step
  reallocPhysCost_le_io_step reallocSlotsCost_le_io_step writeFileOkSpec
)
open LibsignalBinary.Proofs.Cli.Io (write_file_ok_sym_ok)
open LibsignalBinary.Proofs.Cli.ParseAlloc (ptsToU64_pair_eq)
open LibsignalBinary.Proofs.Cli.MainExecDefs (
  COMMIT_ENTRY_PHYS COMMIT_ENTRY_SLOTS DirHeapOwn MainCalleeDeps
)
open LibsignalBinary.Proofs.Cli.MainExecParse3 (mainStackRem)
open LibsignalBinary.Proofs.Cli.MainExecParse5 (
  VecHeapOwn rustVecU8Own_to_vecHeapOwn rustVecU8Own_of_vecHeapOwn
)
open LibsignalBinary.Generated.Cli (mainAtom)

/-! ## 0. Unified `CommitEnv` over `CliAllocIface` -/

/-- Allocator-parametric environment for `Stores::commit` across `v0.92.0` `FsTree`, covering both
stateless worst-case `MallocngIface` (`MainExecMain4`) and amortized `.gib2` `DeserHeap0`
(`MainExecCommitPool` / `MainExecParseKeygen`). -/
structure CommitEnv (onExit : ProcessOutcome → Prop) (pl : LinkPlacement) (ctx : SepProp) where
  alloc : CliAllocIface onExit pl ctx
  hpl : CliAllPlacement pl
  hctx : ctx ⊢ CliAllLoadedCtx pl
  hmain : ctx ⊢ CodeAtomLoaded mainAtom pl
  hrt : ctx ⊢ RuntimeLoadedCtx pl
  entryPhys : Nat
  entrySlots : Nat
  remCap : Nat
  KeyOk : Nat → List (BitVec 8) → Prop
  hrem_alloc : alloc.allocStackNeed ≤ remCap
  hrem_realloc : 112 + alloc.reallocStackNeed ≤ remCap
  hrem_free : alloc.freeStackNeed ≤ remCap
  hrem_wf : 4304 ≤ remCap
  hmax_req : 8192 ≤ alloc.maxReq
  hwrite : ∀ pathPtr bytesPtr dqPath dqBytes tree pathBytes bytes outBs errBs,
    AbiCallOk onExit (pl.symAddr writeFileSym) ctx
      (writeFileOkSpec pathPtr bytesPtr dqPath dqBytes tree pathBytes bytes outBs errBs)
  hempty_budget : ∀ k : List (BitVec 8), 1 ≤ k.length → k.length ≤ 4096 → KeyOk 0 k →
    alloc.allocPhys k.length ≤ entryPhys ∧ alloc.allocSlots k.length ≤ entrySlots
  hnonempty_budget : ∀ (d : Nat) (k : List (BitVec 8)), 1 ≤ d → d ≤ 32 → d + 1 + k.length < 4096 → KeyOk d k →
    let cap1 := rawVecGrowCapGen 1 d (d + 1)
    let cap2 := rawVecGrowCapGen 1 cap1 ((d + 1) + k.length)
    alloc.allocPhys d + alloc.reallocPhys cap1 +
      (if d + 1 + k.length ≤ cap1 then 0 else alloc.reallocPhys cap2) ≤ entryPhys ∧
    alloc.allocSlots d + alloc.reallocSlots cap1 +
      (if d + 1 + k.length ≤ cap1 then 0 else alloc.reallocSlots cap2) ≤ entrySlots

@[expose] def CommitDirKeyOk (KeyOk : Nat → List (BitVec 8) → Prop) (dirLen : Nat) (ch : DirChanges) : Prop :=
  ∀ kv ∈ ch, KeyOk dirLen kv.1

theorem rawVecGrowCapGen_le_bound {oldCap reqCap bound : Nat}
    (h8 : 8 ≤ bound) (hreq : reqCap ≤ bound) (hdbl : 2 * oldCap ≤ bound) :
    rawVecGrowCapGen 1 oldCap reqCap ≤ bound := by
  unfold rawVecGrowCapGen VerifiedLibraries.RustStd.rawVecMinNonZeroCap
  simp only [↓reduceIte, Nat.max_le]; exact ⟨⟨hreq, hdbl⟩, h8⟩

def CommitEnv.ofMainCalleeDeps {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx] {m : MallocngIface onExit pl}
    {rd re rp rs rstk abortEnv} (deps : MainCalleeDeps onExit pl ctx m rd re rp rs rstk abortEnv) :
    CommitEnv onExit pl ctx where
  alloc := CliAllocIface.ofMallocng m m.mallocStackNeed (Nat.max 64 m.reallocStackNeed) m.freeStackNeed
    (fun pa sa => rust_alloc_in_runtime_ctx m pa sa deps.placement.hrm.runtime deps.runtimeCtx deps.mallocCtx)
    (fun ptr bs oldReq pa sa => rust_realloc_in_runtime_ctx m ptr bs oldReq pa sa deps.placement.hrm.runtime deps.runtimeCtx deps.mallocCtx)
    (fun ptr req pa sa => rust_dealloc_block_in_runtime_ctx m ptr req pa sa deps.placement.hrm.runtime deps.runtimeCtx deps.mallocCtx)
  hpl := deps.placement
  hctx := deps.loadedCtx
  hmain := deps.mainCode
  hrt := deps.runtimeCtx
  entryPhys := COMMIT_ENTRY_PHYS
  entrySlots := COMMIT_ENTRY_SLOTS
  remCap := mainStackRem m rstk
  KeyOk := fun _ _ => True
  hrem_alloc := by dsimp only [CliAllocIface.ofMallocng, mainStackRem]; omega
  hrem_realloc := by
    dsimp only [CliAllocIface.ofMallocng, mainStackRem]
    change 112 + max 64 m.reallocStackNeed ≤ _; omega
  hrem_free := by dsimp only [CliAllocIface.ofMallocng, mainStackRem]; omega
  hrem_wf := by dsimp only [mainStackRem]; omega
  hmax_req := by dsimp only [CliAllocIface.ofMallocng]; decide
  hwrite pathPtr bytesPtr dqPath dqBytes tree pathBytes bytes outBs errBs :=
    AbiCallOk.mono_ctx
      (Entails.trans (cliAllLoadedCtx_to_mainCore deps.loadedCtx) (by unfold CliMainCoreLoadedCtx; sep_cancel))
      (write_file_ok_sym_ok pathPtr bytesPtr dqPath dqBytes tree pathBytes bytes outBs errBs deps.placement.io Entails.rfl)
  hempty_budget k _ hk4096 _ := by
    dsimp only [CliAllocIface.ofMallocng, COMMIT_ENTRY_PHYS, COMMIT_ENTRY_SLOTS]
    have hfc : k.length ≤ FILE_CAP := by dsimp [FILE_CAP]; omega
    have hp := mallocPhysCost_le_io_step hfc
    have hs := mallocSlotsCost_le_io_step k.length
    omega
  hnonempty_budget d k _ hd32 htot _ := by
    dsimp only [CliAllocIface.ofMallocng, COMMIT_ENTRY_PHYS, COMMIT_ENTRY_SLOTS]
    have hfc_d : d ≤ FILE_CAP := by dsimp [FILE_CAP]; omega
    have hcap1_le : rawVecGrowCapGen 1 d (d + 1) ≤ 64 := rawVecGrowCapGen_le_bound (by omega) (by omega) (by omega)
    have hfc_c1 : rawVecGrowCapGen 1 d (d + 1) ≤ FILE_CAP := by dsimp [FILE_CAP]; omega
    have hcap2_le : rawVecGrowCapGen 1 (rawVecGrowCapGen 1 d (d + 1)) (d + 1 + k.length) ≤ 8192 :=
      rawVecGrowCapGen_le_bound (by omega) (by omega) (by omega)
    have hfc_c2 : rawVecGrowCapGen 1 (rawVecGrowCapGen 1 d (d + 1)) (d + 1 + k.length) ≤ FILE_CAP := by
      dsimp [FILE_CAP]; omega
    have hp_d := mallocPhysCost_le_io_step hfc_d
    have hp_c1 := reallocPhysCost_le_io_step hfc_c1
    have hp_c2 := reallocPhysCost_le_io_step hfc_c2
    have hs_d := mallocSlotsCost_le_io_step d
    have hs_c1 := reallocSlotsCost_le_io_step (rawVecGrowCapGen 1 d (d + 1))
    have hs_c2 := reallocSlotsCost_le_io_step (rawVecGrowCapGen 1 (rawVecGrowCapGen 1 d (d + 1)) (d + 1 + k.length))
    constructor <;> split_ifs <;> omega

theorem CommitEnv.ofMainCalleeDeps_Heap {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx] {m : MallocngIface onExit pl}
    {rd re rp rs rstk abortEnv} (deps : MainCalleeDeps onExit pl ctx m rd re rp rs rstk abortEnv) :
    (CommitEnv.ofMainCalleeDeps deps).alloc.Heap = m.Heap := by
  unfold CommitEnv.ofMainCalleeDeps; rfl

theorem CommitEnv.ofMainCalleeDeps_Block {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx] {m : MallocngIface onExit pl}
    {rd re rp rs rstk abortEnv} (deps : MainCalleeDeps onExit pl ctx m rd re rp rs rstk abortEnv) :
    (CommitEnv.ofMainCalleeDeps deps).alloc.Block = m.Block := by
  unfold CommitEnv.ofMainCalleeDeps; rfl

theorem CommitEnv.ofMainCalleeDeps_remCap {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx] {m : MallocngIface onExit pl}
    {rd re rp rs rstk abortEnv} (deps : MainCalleeDeps onExit pl ctx m rd re rp rs rstk abortEnv) :
    (CommitEnv.ofMainCalleeDeps deps).remCap = mainStackRem m rstk := by
  unfold CommitEnv.ofMainCalleeDeps; rfl

theorem CommitEnv.ofMainCalleeDeps_entryPhys {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx] {m : MallocngIface onExit pl}
    {rd re rp rs rstk abortEnv} (deps : MainCalleeDeps onExit pl ctx m rd re rp rs rstk abortEnv) :
    (CommitEnv.ofMainCalleeDeps deps).entryPhys = COMMIT_ENTRY_PHYS := by
  unfold CommitEnv.ofMainCalleeDeps; rfl

theorem CommitEnv.ofMainCalleeDeps_entrySlots {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx] {m : MallocngIface onExit pl}
    {rd re rp rs rstk abortEnv} (deps : MainCalleeDeps onExit pl ctx m rd re rp rs rstk abortEnv) :
    (CommitEnv.ofMainCalleeDeps deps).entrySlots = COMMIT_ENTRY_SLOTS := by
  unfold CommitEnv.ofMainCalleeDeps; rfl

theorem CommitEnv.ofMainCalleeDeps_KeyOk {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx] {m : MallocngIface onExit pl}
    {rd re rp rs rstk abortEnv} (deps : MainCalleeDeps onExit pl ctx m rd re rp rs rstk abortEnv) :
    (CommitEnv.ofMainCalleeDeps deps).KeyOk = fun _ _ => True := by
  unfold CommitEnv.ofMainCalleeDeps; rfl

/-! ## 1. `DirEntryRest` Borrowing & Bit Helpers -/

private def VecHeapRest (block : BitVec 64 → Nat → SepProp)
    (cap : Nat) (bufPtr : BitVec 64) (bs : List (BitVec 8)) : SepProp :=
  ⌜bs.length ≤ cap ∧ cap < 2 ^ 63 ∧ bufPtr ≠ 0#64 ∧ bufPtr.toNat + cap ≤ 2 ^ 64⌝ ∗
  (if cap = 0 then emp
   else ptsToUninit (bufPtr + BitVec.ofNat 64 bs.length) (cap - bs.length) ∗ block bufPtr cap)

private theorem vecHeapOwn_split (block : BitVec 64 → Nat → SepProp)
    (cap : Nat) (bufPtr : BitVec 64) (bs : List (BitVec 8)) :
    VecHeapOwn block cap bufPtr bs ⊢
      ⌜bufPtr.toNat + bs.length ≤ 2 ^ 64⌝ ∗ ptsTo bufPtr .full bs ∗ VecHeapRest block cap bufPtr bs := by
  unfold VecHeapOwn VecHeapRest; apply pure_sepConj_elim_left; intro ⟨hle, hc63, hnz, hbnd⟩
  refine pure_sepConj_intro_left (by omega) ?_
  by_cases hc : cap = 0
  · have hbs : bs = [] := List.eq_nil_of_length_eq_zero (by omega)
    subst hc; subst hbs; simp only [↓reduceIte, AtomSep.ptsTo_nil, AtomSep.emp_sepConj]
    exact pure_sepConj_intro_left ⟨hle, hc63, hnz, hbnd⟩ Entails.rfl
  · simp only [hc, ↓reduceIte]
    exact Entails.trans (by sep_perm)
      (sepConj_mono_right _ (pure_sepConj_intro_left ⟨hle, hc63, hnz, hbnd⟩ Entails.rfl))

private theorem vecHeapOwn_unsplit (block : BitVec 64 → Nat → SepProp)
    (cap : Nat) (bufPtr : BitVec 64) (bs : List (BitVec 8)) :
    (ptsTo bufPtr .full bs ∗ VecHeapRest block cap bufPtr bs) ⊢ VecHeapOwn block cap bufPtr bs := by
  unfold VecHeapRest VecHeapOwn
  refine Entails.trans (by sep_perm : _ ⊢
    ⌜bs.length ≤ cap ∧ cap < 2 ^ 63 ∧ bufPtr ≠ 0#64 ∧ bufPtr.toNat + cap ≤ 2 ^ 64⌝ ∗ ptsTo bufPtr .full bs ∗
      if cap = 0 then emp else ptsToUninit (bufPtr + BitVec.ofNat 64 bs.length) (cap - bs.length) ∗ block bufPtr cap) ?_
  apply pure_sepConj_elim_left; intro ⟨hle, hc63, hnz, hbnd⟩
  refine pure_sepConj_intro_left ⟨hle, hc63, hnz, hbnd⟩ ?_
  by_cases hc : cap = 0
  · have hbs : bs = [] := List.eq_nil_of_length_eq_zero (by omega)
    subst hc; subst hbs; simp only [↓reduceIte, AtomSep.ptsTo_nil, AtomSep.emp_sepConj]; exact Entails.rfl
  · simp only [hc, ↓reduceIte]; sep_perm

/-- Unmodified capacity headers and heap-block remainders of a 48-byte `(k, v)` `Dir` entry. -/
def DirEntryRest (block : BitVec 64 → Nat → SepProp)
    (elemPtr kPtr vPtr : BitVec 64) (k v : List (BitVec 8)) : SepProp :=
  ∃ₛ (kCap vCap : Nat),
    ⌜elemPtr.toNat + 24 ≤ 2 ^ 64 ∧ (elemPtr + 24#64).toNat + 24 ≤ 2 ^ 64⌝ ∗
    ptsToU64 elemPtr .full (BitVec.ofNat 64 kCap) ∗ ptsToU64 (elemPtr + 24#64) .full (BitVec.ofNat 64 vCap) ∗
    VecHeapRest block kCap kPtr k ∗ VecHeapRest block vCap vPtr v

theorem dirEntry_borrow (block : BitVec 64 → Nat → SepProp)
    (elemPtr : BitVec 64) (k v : List (BitVec 8)) :
    (RustVecU8Own block elemPtr .full k ∗ RustVecU8Own block (elemPtr + 24#64) .full v) ⊢
      ∃ₛ (kPtr vPtr : BitVec 64),
        ⌜kPtr.toNat + k.length ≤ 2 ^ 64 ∧ vPtr.toNat + v.length ≤ 2 ^ 64⌝ ∗
        ptsTo (elemPtr + 8#64) .full (leBytes64 kPtr) ∗
        ptsTo (elemPtr + 16#64) .full (leBytes64 (BitVec.ofNat 64 k.length)) ∗
        ptsTo (elemPtr + 32#64) .full (leBytes64 vPtr ++ leBytes64 (BitVec.ofNat 64 v.length)) ∗
        ptsTo kPtr .full k ∗ ptsTo vPtr .full v ∗ DirEntryRest block elemPtr kPtr vPtr k v := by
  refine Entails.trans (sepConj_mono (rustVecU8Own_to_vecHeapOwn block elemPtr k)
    (rustVecU8Own_to_vecHeapOwn block (elemPtr + 24#64) v)) ?_
  rw [AtomSep.sepExists_sepConj_left]; apply sepExists_elim; intro kCap
  rw [AtomSep.sepExists_sepConj_left]; apply sepExists_elim; intro kPtr
  rw [AtomSep.sepExists_sepConj_right]; apply sepExists_elim; intro vCap
  rw [AtomSep.sepExists_sepConj_right]; apply sepExists_elim; intro vPtr
  simp only [AtomSep.sepConj_assoc]
  refine Entails.trans (by sep_perm : _ ⊢
    ⌜elemPtr.toNat + 24 ≤ 2 ^ 64 ∧ kCap < 2 ^ 63⌝ ∗ ⌜(elemPtr + 24#64).toNat + 24 ≤ 2 ^ 64 ∧ vCap < 2 ^ 63⌝ ∗
    VecHeapOwn block kCap kPtr k ∗ VecHeapOwn block vCap vPtr v ∗
    ptsToU64 elemPtr .full (BitVec.ofNat 64 kCap) ∗ ptsToU64 (elemPtr + 8#64) .full kPtr ∗
    ptsToU64 (elemPtr + 16#64) .full (BitVec.ofNat 64 k.length) ∗
    ptsToU64 (elemPtr + 24#64) .full (BitVec.ofNat 64 vCap) ∗
    (ptsToU64 ((elemPtr + 24#64) + 8#64) .full vPtr ∗
      ptsToU64 ((elemPtr + 24#64) + 16#64) .full (BitVec.ofNat 64 v.length))) ?_
  apply pure_sepConj_elim_left; intro ⟨hk24, _⟩; apply pure_sepConj_elim_left; intro ⟨hv24, _⟩
  refine Entails.trans (sepConj_mono (vecHeapOwn_split block kCap kPtr k)
    (sepConj_mono_left _ (vecHeapOwn_split block vCap vPtr v))) ?_
  simp only [AtomSep.sepConj_assoc]; apply pure_sepConj_elim_left; intro hkb
  refine Entails.trans (by sep_perm : _ ⊢
    ⌜vPtr.toNat + v.length ≤ 2 ^ 64⌝ ∗ ptsTo kPtr .full k ∗ VecHeapRest block kCap kPtr k ∗
    ptsTo vPtr .full v ∗ VecHeapRest block vCap vPtr v ∗
    ptsToU64 elemPtr .full (BitVec.ofNat 64 kCap) ∗ ptsToU64 (elemPtr + 8#64) .full kPtr ∗
    ptsToU64 (elemPtr + 16#64) .full (BitVec.ofNat 64 k.length) ∗
    ptsToU64 (elemPtr + 24#64) .full (BitVec.ofNat 64 vCap) ∗
    (ptsToU64 ((elemPtr + 24#64) + 8#64) .full vPtr ∗
      ptsToU64 ((elemPtr + 24#64) + 16#64) .full (BitVec.ofNat 64 v.length))) ?_
  apply pure_sepConj_elim_left; intro hvb
  have hvpair : (ptsToU64 ((elemPtr + 24#64) + 8#64) .full vPtr ∗
      ptsToU64 ((elemPtr + 24#64) + 16#64) .full (BitVec.ofNat 64 v.length)) =
      ptsTo (elemPtr + 32#64) .full (leBytes64 vPtr ++ leBytes64 (BitVec.ofNat 64 v.length)) := by
    have a1 : (elemPtr + 24#64) + 8#64 = elemPtr + 32#64 := by bv_omega
    have a2 : (elemPtr + 24#64) + 16#64 = (elemPtr + 32#64) + 8#64 := by bv_omega
    rw [a1, a2, ← ptsToU64_pair_eq]
  rw [hvpair]
  refine Entails.trans ?_ (sepExists_intro _ kPtr); refine Entails.trans ?_ (sepExists_intro _ vPtr)
  refine pure_sepConj_intro_left ⟨hkb, hvb⟩ ?_; unfold DirEntryRest ptsToU64
  refine Entails.trans (by sep_perm : _ ⊢
    ptsTo (elemPtr + 8#64) .full (leBytes64 kPtr) ∗ ptsTo (elemPtr + 16#64) .full (leBytes64 (BitVec.ofNat 64 k.length)) ∗
    ptsTo (elemPtr + 32#64) .full (leBytes64 vPtr ++ leBytes64 (BitVec.ofNat 64 v.length)) ∗
    ptsTo kPtr .full k ∗ ptsTo vPtr .full v ∗
    (ptsTo elemPtr .full (leBytes64 (BitVec.ofNat 64 kCap)) ∗ ptsTo (elemPtr + 24#64) .full (leBytes64 (BitVec.ofNat 64 vCap)) ∗
      VecHeapRest block kCap kPtr k ∗ VecHeapRest block vCap vPtr v)) ?_
  refine sepConj_mono Entails.rfl (sepConj_mono Entails.rfl (sepConj_mono Entails.rfl
    (sepConj_mono Entails.rfl (sepConj_mono Entails.rfl ?_))))
  refine Entails.trans ?_ (sepExists_intro _ kCap); refine Entails.trans ?_ (sepExists_intro _ vCap)
  exact pure_sepConj_intro_left ⟨hk24, hv24⟩ Entails.rfl

theorem dirEntry_restore (block : BitVec 64 → Nat → SepProp)
    (elemPtr kPtr vPtr : BitVec 64) (k v : List (BitVec 8)) :
    (ptsTo (elemPtr + 8#64) .full (leBytes64 kPtr) ∗
      ptsTo (elemPtr + 16#64) .full (leBytes64 (BitVec.ofNat 64 k.length)) ∗
      ptsTo (elemPtr + 32#64) .full (leBytes64 vPtr ++ leBytes64 (BitVec.ofNat 64 v.length)) ∗
      ptsTo kPtr .full k ∗ ptsTo vPtr .full v ∗ DirEntryRest block elemPtr kPtr vPtr k v) ⊢
      (RustVecU8Own block elemPtr .full k ∗ RustVecU8Own block (elemPtr + 24#64) .full v) := by
  unfold DirEntryRest; simp only [AtomSep.sepExists_sepConj_right]
  apply sepExists_elim; intro kCap; apply sepExists_elim; intro vCap
  refine Entails.trans (by sep_perm : _ ⊢
    ⌜elemPtr.toNat + 24 ≤ 2 ^ 64 ∧ (elemPtr + 24#64).toNat + 24 ≤ 2 ^ 64⌝ ∗
    ptsTo (elemPtr + 8#64) .full (leBytes64 kPtr) ∗ ptsTo (elemPtr + 16#64) .full (leBytes64 (BitVec.ofNat 64 k.length)) ∗
    ptsTo (elemPtr + 32#64) .full (leBytes64 vPtr ++ leBytes64 (BitVec.ofNat 64 v.length)) ∗
    ptsTo kPtr .full k ∗ ptsTo vPtr .full v ∗
    ptsToU64 elemPtr .full (BitVec.ofNat 64 kCap) ∗ ptsToU64 (elemPtr + 24#64) .full (BitVec.ofNat 64 vCap) ∗
    VecHeapRest block kCap kPtr k ∗ VecHeapRest block vCap vPtr v) ?_
  apply pure_sepConj_elim_left; intro ⟨hk24, hv24⟩
  have hvpair : ptsTo (elemPtr + 32#64) .full (leBytes64 vPtr ++ leBytes64 (BitVec.ofNat 64 v.length)) =
      (ptsToU64 ((elemPtr + 24#64) + 8#64) .full vPtr ∗
        ptsToU64 ((elemPtr + 24#64) + 16#64) .full (BitVec.ofNat 64 v.length)) := by
    have a1 : (elemPtr + 24#64) + 8#64 = elemPtr + 32#64 := by bv_omega
    have a2 : (elemPtr + 24#64) + 16#64 = (elemPtr + 32#64) + 8#64 := by bv_omega
    rw [a1, a2, ptsToU64_pair_eq]
  rw [hvpair]; unfold ptsToU64
  refine Entails.trans (by sep_perm : _ ⊢
    (ptsTo elemPtr .full (leBytes64 (BitVec.ofNat 64 kCap)) ∗ ptsTo (elemPtr + 8#64) .full (leBytes64 kPtr) ∗
      ptsTo (elemPtr + 16#64) .full (leBytes64 (BitVec.ofNat 64 k.length)) ∗
      (ptsTo kPtr .full k ∗ VecHeapRest block kCap kPtr k)) ∗
    (ptsTo (elemPtr + 24#64) .full (leBytes64 (BitVec.ofNat 64 vCap)) ∗
      ptsTo ((elemPtr + 24#64) + 8#64) .full (leBytes64 vPtr) ∗
      ptsTo ((elemPtr + 24#64) + 16#64) .full (leBytes64 (BitVec.ofNat 64 v.length)) ∗
      (ptsTo vPtr .full v ∗ VecHeapRest block vCap vPtr v))) ?_
  exact sepConj_mono
    (Entails.trans (sepConj_mono Entails.rfl (sepConj_mono Entails.rfl
      (sepConj_mono Entails.rfl (vecHeapOwn_unsplit block kCap kPtr k)))) (rustVecU8Own_of_vecHeapOwn block hk24))
    (Entails.trans (sepConj_mono Entails.rfl (sepConj_mono Entails.rfl
      (sepConj_mono Entails.rfl (vecHeapOwn_unsplit block vCap vPtr v)))) (rustVecU8Own_of_vecHeapOwn block hv24))

theorem getLsbD_63_false_of_lt {n : Nat} (hn : n < 2 ^ 63) :
    (BitVec.ofNat 64 n).getLsbD 63 = false := by
  rw [BitVec.getLsbD_ofNat]; exact Nat.testBit_lt_two_pow hn

theorem dirHeapOwn_nil (block : BitVec 64 → Nat → SepProp) (dirCap : Nat) (bufPtr : BitVec 64) :
    DirHeapOwn block dirCap bufPtr [] ⊢
      if dirCap = 0 then emp else ptsToUninit bufPtr (48 * dirCap) ∗ block bufPtr (48 * dirCap) := by
  unfold DirHeapOwn DirEntrySliceOwn
  apply pure_sepConj_elim_left; intro _
  by_cases hc : dirCap = 0 <;> simp only [hc, ↓reduceIte, List.length_nil, Nat.mul_zero,
    Nat.sub_zero, BitVec.add_zero, AtomSep.emp_sepConj]
  · exact Entails.rfl
  · exact Entails.rfl

end LibsignalBinary.Proofs.Cli.MainExecCommit1
