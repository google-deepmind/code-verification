/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import ProofLib.X86.ABI.Contract
public import ProofLib.X86.Object.ObjUnit
public import VerifiedLibraries.CxxAbiX86.Generated.CxxAbiX86Atoms
public import VerifiedLibraries.CxxAbiX86.Proofs.NewDelete
public import VerifiedLibraries.CxxAbiX86.Proofs.GuardsAndAbort
import ProofLib.X86.Sep.Tactics

/-!
# Layout-Parametric Placement & Existential Interface (`VerifiedLibraries.CxxAbiX86.Proofs.Iface`)

Reusable, allocator-agnostic interface for `VerifiedLibraries.CxxAbiX86`:
1. Decidable placement predicates `CxxAbiX86CorePlacement` (10 core symbols) and
   `CxxAbiX86Placement` (all 26 symbols);
2. Persistent loaded code-atom bundles `CxxAbiX86CoreLoadedAtoms` and `CxxAbiX86LoadedAtoms`;
3. Existential `CxxAbiX86Iface` and turnkey constructor `mkCxxAbiX86Iface` over abstract `malloc`
   and `free` `FnSpecAt` contracts;
4. Optional lifters `CxxAbiX86AlignedNewOk` / `mkCxxAbiX86AlignedNew_ok` and
   `CxxAbiX86AbortOk` / `mkCxxAbiX86Abort_ok`.
-/

set_option autoImplicit false

public section

namespace VerifiedLibraries.CxxAbiX86

open AsmCore.Process
open AtomSep (Dfrac)
open X86 X86.ObjLink ProofLib.V4 ProofLib.X86.V4 ProofLib.X86.ABI
open VerifiedLibraries.CxxAbiX86.Helpers
open scoped X86.SepNotation

/-! ## 1. Placement Predicates (`CxxAbiX86CorePlacement`, `CxxAbiX86Placement`) -/

/-- Decidable placement predicate for the 10 core C++ ABI runtime symbols. -/
@[expose] def CxxAbiX86CorePlacement (pl : LinkPlacement) : Prop :=
  pl.symAddr "_Znwm" = pl.atomAddr operator_newAtom.id ∧
  pl.symAddr "_Znam" = pl.atomAddr operator_new_arrayAtom.id ∧
  pl.symAddr "_ZnwmRKSt9nothrow_t" = pl.atomAddr cxx_abi_x86_operator_newAtom.id ∧
  pl.symAddr "_ZnamRKSt9nothrow_t" = pl.atomAddr cxx_abi_x86_operator_new_arrayAtom.id ∧
  pl.symAddr "_ZdlPv" = pl.atomAddr operator_deleteAtom.id ∧
  pl.symAddr "_ZdlPvm" = pl.atomAddr cxx_abi_x86_operator_deleteAtom.id ∧
  pl.symAddr "_ZdaPv" = pl.atomAddr operator_delete_arrayAtom.id ∧
  pl.symAddr "_ZdaPvm" = pl.atomAddr cxx_abi_x86_operator_delete_arrayAtom.id ∧
  pl.symAddr "__cxa_pure_virtual" = pl.atomAddr cxa_pure_virtualAtom.id ∧
  pl.symAddr "_ZNSt3__122__libcpp_verbose_abortEPKcz" =
    pl.atomAddr std_1_libcpp_verbose_abortAtom.id

/-- Full decidable placement predicate covering all 26 exported C++ ABI runtime symbols. -/
@[expose] def CxxAbiX86Placement (pl : LinkPlacement) : Prop :=
  CxxAbiX86CorePlacement pl ∧
  pl.symAddr "_ZnwmSt11align_val_t" = pl.atomAddr cxx_abi_x86_operator_new_s5Atom.id ∧
  pl.symAddr "_ZnamSt11align_val_t" = pl.atomAddr cxx_abi_x86_operator_new_array_s6Atom.id ∧
  pl.symAddr "_ZnwmSt11align_val_tRKSt9nothrow_t" = pl.atomAddr cxx_abi_x86_operator_new_s7Atom.id ∧
  pl.symAddr "_ZnamSt11align_val_tRKSt9nothrow_t" = pl.atomAddr cxx_abi_x86_operator_new_array_s8Atom.id ∧
  pl.symAddr "_ZdlPvRKSt9nothrow_t" = pl.atomAddr cxx_abi_x86_operator_delete_s13Atom.id ∧
  pl.symAddr "_ZdaPvRKSt9nothrow_t" = pl.atomAddr cxx_abi_x86_operator_delete_array_s14Atom.id ∧
  pl.symAddr "_ZdlPvSt11align_val_t" = pl.atomAddr cxx_abi_x86_operator_delete_s15Atom.id ∧
  pl.symAddr "_ZdaPvSt11align_val_t" = pl.atomAddr cxx_abi_x86_operator_delete_array_s16Atom.id ∧
  pl.symAddr "_ZdlPvmSt11align_val_t" = pl.atomAddr cxx_abi_x86_operator_delete_s17Atom.id ∧
  pl.symAddr "_ZdaPvmSt11align_val_t" = pl.atomAddr cxx_abi_x86_operator_delete_array_s18Atom.id ∧
  pl.symAddr "_ZdlPvSt11align_val_tRKSt9nothrow_t" = pl.atomAddr cxx_abi_x86_operator_delete_s19Atom.id ∧
  pl.symAddr "_ZdaPvSt11align_val_tRKSt9nothrow_t" = pl.atomAddr cxx_abi_x86_operator_delete_array_s20Atom.id ∧
  pl.symAddr "__cxa_guard_acquire" = pl.atomAddr cxa_guard_acquireAtom.id ∧
  pl.symAddr "__cxa_guard_release" = pl.atomAddr cxa_guard_releaseAtom.id ∧
  pl.symAddr "__cxa_guard_abort" = pl.atomAddr cxa_guard_abortAtom.id ∧
  pl.symAddr "__cxa_atexit" = pl.atomAddr cxa_atexitAtom.id

theorem CxxAbiX86Placement.toCore {pl : LinkPlacement} (hpl : CxxAbiX86Placement pl) :
    CxxAbiX86CorePlacement pl := hpl.1

/-! ## 2. Persistent Loaded Code-Atom Bundles -/

/-- Persistent loaded code atoms for the 10 core C++ ABI runtime symbols. -/
@[expose] def CxxAbiX86CoreLoadedAtoms (pl : LinkPlacement) : X86.SepProp :=
  CodeAtomLoaded operator_newAtom pl ∗
  CodeAtomLoaded operator_new_arrayAtom pl ∗
  CodeAtomLoaded cxx_abi_x86_operator_newAtom pl ∗
  CodeAtomLoaded cxx_abi_x86_operator_new_arrayAtom pl ∗
  CodeAtomLoaded operator_deleteAtom pl ∗
  CodeAtomLoaded cxx_abi_x86_operator_deleteAtom pl ∗
  CodeAtomLoaded operator_delete_arrayAtom pl ∗
  CodeAtomLoaded cxx_abi_x86_operator_delete_arrayAtom pl ∗
  CodeAtomLoaded cxa_pure_virtualAtom pl ∗
  CodeAtomLoaded std_1_libcpp_verbose_abortAtom pl

/-- Persistent loaded code atoms for all 26 C++ ABI runtime symbols. -/
@[expose] def CxxAbiX86LoadedAtoms (pl : LinkPlacement) : X86.SepProp :=
  CxxAbiX86CoreLoadedAtoms pl ∗
  CodeAtomLoaded cxx_abi_x86_operator_new_s5Atom pl ∗
  CodeAtomLoaded cxx_abi_x86_operator_new_array_s6Atom pl ∗
  CodeAtomLoaded cxx_abi_x86_operator_new_s7Atom pl ∗
  CodeAtomLoaded cxx_abi_x86_operator_new_array_s8Atom pl ∗
  CodeAtomLoaded cxx_abi_x86_operator_delete_s13Atom pl ∗
  CodeAtomLoaded cxx_abi_x86_operator_delete_array_s14Atom pl ∗
  CodeAtomLoaded cxx_abi_x86_operator_delete_s15Atom pl ∗
  CodeAtomLoaded cxx_abi_x86_operator_delete_array_s16Atom pl ∗
  CodeAtomLoaded cxx_abi_x86_operator_delete_s17Atom pl ∗
  CodeAtomLoaded cxx_abi_x86_operator_delete_array_s18Atom pl ∗
  CodeAtomLoaded cxx_abi_x86_operator_delete_s19Atom pl ∗
  CodeAtomLoaded cxx_abi_x86_operator_delete_array_s20Atom pl ∗
  CodeAtomLoaded cxa_guard_acquireAtom pl ∗
  CodeAtomLoaded cxa_guard_releaseAtom pl ∗
  CodeAtomLoaded cxa_guard_abortAtom pl ∗
  CodeAtomLoaded cxa_atexitAtom pl

instance sepPersistent_cxxAbiX86CoreLoadedAtoms (pl : LinkPlacement) :
    X86.SepPersistent (CxxAbiX86CoreLoadedAtoms pl) := by
  unfold CxxAbiX86CoreLoadedAtoms; infer_instance

instance sepPersistent_cxxAbiX86LoadedAtoms (pl : LinkPlacement) :
    X86.SepPersistent (CxxAbiX86LoadedAtoms pl) := by
  unfold CxxAbiX86LoadedAtoms; infer_instance

theorem cxxAbiX86LoadedAtoms_toCore (pl : LinkPlacement) :
    CxxAbiX86LoadedAtoms pl ⊢ CxxAbiX86CoreLoadedAtoms pl :=
  X86.sepConj_elim_left _ _

/-! ## 3. Existential `CxxAbiX86Iface` Bundle & Turnkey Constructor -/

/-- Existential runtime interface bundling unaligned `operator new`, all 12 `operator delete`
    overloads, static-local guards, and `__cxa_atexit` over an abstract allocator. -/
structure CxxAbiX86Iface (cfg : RunCfg) (pl : LinkPlacement)
    (mallocPre : BitVec 64 → X86.SepProp) (mallocPost : BitVec 64 → BitVec 64 → X86.SepProp)
    (freeSpec : FnSpec) (newStack : Nat) where
  Ctx : X86.SepProp
  ctx_persist : X86.SepPersistent Ctx
  new_ok : FnSpecAt cfg (pl.symAddr "_Znwm") Ctx (cxxNewSpec mallocPre mallocPost newStack)
  new_array_ok : FnSpecAt cfg (pl.symAddr "_Znam") Ctx (cxxNewSpec mallocPre mallocPost newStack)
  new_nothrow_ok : FnSpecAt cfg (pl.symAddr "_ZnwmRKSt9nothrow_t") Ctx (cxxNewSpec mallocPre mallocPost newStack)
  new_array_nothrow_ok : FnSpecAt cfg (pl.symAddr "_ZnamRKSt9nothrow_t") Ctx (cxxNewSpec mallocPre mallocPost newStack)
  delete_ok : FnSpecAt cfg (pl.symAddr "_ZdlPv") Ctx freeSpec
  delete_sized_ok : FnSpecAt cfg (pl.symAddr "_ZdlPvm") Ctx freeSpec
  delete_array_ok : FnSpecAt cfg (pl.symAddr "_ZdaPv") Ctx freeSpec
  delete_array_sized_ok : FnSpecAt cfg (pl.symAddr "_ZdaPvm") Ctx freeSpec
  delete_nothrow_ok : FnSpecAt cfg (pl.symAddr "_ZdlPvRKSt9nothrow_t") Ctx freeSpec
  delete_array_nothrow_ok : FnSpecAt cfg (pl.symAddr "_ZdaPvRKSt9nothrow_t") Ctx freeSpec
  delete_aligned_ok : FnSpecAt cfg (pl.symAddr "_ZdlPvSt11align_val_t") Ctx freeSpec
  delete_array_aligned_ok : FnSpecAt cfg (pl.symAddr "_ZdaPvSt11align_val_t") Ctx freeSpec
  delete_sized_aligned_ok : FnSpecAt cfg (pl.symAddr "_ZdlPvmSt11align_val_t") Ctx freeSpec
  delete_array_sized_aligned_ok : FnSpecAt cfg (pl.symAddr "_ZdaPvmSt11align_val_t") Ctx freeSpec
  delete_aligned_nothrow_ok : FnSpecAt cfg (pl.symAddr "_ZdlPvSt11align_val_tRKSt9nothrow_t") Ctx freeSpec
  delete_array_aligned_nothrow_ok : FnSpecAt cfg (pl.symAddr "_ZdaPvSt11align_val_tRKSt9nothrow_t") Ctx freeSpec
  guard_acquire_ok : ∀ guardPtr dq flag,
    FnSpecAt cfg (pl.symAddr "__cxa_guard_acquire") Ctx (cxaGuardAcquireSpec guardPtr dq flag)
  guard_release_ok : ∀ guardPtr oldFlag,
    FnSpecAt cfg (pl.symAddr "__cxa_guard_release") Ctx (cxaGuardReleaseSpec guardPtr oldFlag)
  guard_abort_ok : FnSpecAt cfg (pl.symAddr "__cxa_guard_abort") Ctx cxaGuardAbortSpec
  atexit_ok : FnSpecAt cfg (pl.symAddr "__cxa_atexit") Ctx cxaAtexitSpec

private theorem raise_cxxNewSpec {cfg : RunCfg} {addr : BitVec 64} {ctx : X86.SepProp}
    {pre : BitVec 64 → X86.SepProp} {post : BitVec 64 → BitVec 64 → X86.SepProp} {sn₁ sn₂ : Nat}
    (hle : sn₁ ≤ sn₂) (h : FnSpecAt cfg addr ctx (cxxNewSpec pre post sn₁)) :
    FnSpecAt cfg addr ctx (cxxNewSpec pre post sn₂) :=
  FnSpec.weaken (s := cxxNewSpec pre post sn₁) hle (fun _ => X86.Entails.rfl) (fun _ _ => X86.Entails.rfl) h

/-- Turnkey constructor for `CxxAbiX86Iface` over any abstract `malloc` / `free` contracts. -/
noncomputable def mkCxxAbiX86Iface {cfg : RunCfg} {pl : LinkPlacement} {allocCtx : X86.SepProp}
    [X86.SepPersistent allocCtx]
    {mallocPre : BitVec 64 → X86.SepProp} {mallocPost : BitVec 64 → BitVec 64 → X86.SepProp}
    {mallocStack : Nat} {freeSpec : FnSpec} (hprog : cfg.prog = X86.Program.pureMem)
    (hpl : CxxAbiX86Placement pl)
    (hmalloc : FnSpecAt cfg (pl.symAddr "malloc") allocCtx (abstractMallocSpec mallocPre mallocPost mallocStack))
    (hnonnull : ∀ req ptr, mallocPost req ptr ⊢ ⌜ptr ≠ 0#64⌝)
    (hfree : FnSpecAt cfg (pl.symAddr "free") allocCtx freeSpec) :
    CxxAbiX86Iface cfg pl mallocPre mallocPost freeSpec (mallocStack + 16) := by
  let C : X86.SepProp := CxxAbiX86LoadedAtoms pl ∗ allocCtx
  have hAlloc : C ⊢ allocCtx := X86.sepConj_elim_right _ _
  have hCxx : C ⊢ CxxAbiX86LoadedAtoms pl := X86.sepConj_elim_left _ _
  have hCore : C ⊢ CxxAbiX86CoreLoadedAtoms pl := X86.Entails.trans hCxx (cxxAbiX86LoadedAtoms_toCore pl)
  have hmallocC := FnSpecAt.mono_ctx hAlloc hmalloc
  have hfreeC := FnSpecAt.mono_ctx hAlloc hfree
  let coreOf (a : CodeAtom) (h : CxxAbiX86CoreLoadedAtoms pl ⊢ CodeAtomLoaded a pl) : C ⊢ CodeAtomLoaded a pl :=
    X86.Entails.trans hCore h
  let fullOf (a : CodeAtom) (h : CxxAbiX86LoadedAtoms pl ⊢ CodeAtomLoaded a pl) : C ⊢ CodeAtomLoaded a pl :=
    X86.Entails.trans hCxx h
  rcases hpl with ⟨⟨hNew, hNewArr, hNewNt, hNewArrNt, hDel, hDelSz, hDelArr, hDelArrSz, _, _⟩,
    _, _, _, _, hDelNt, hDelArrNt, hDelAl, hDelArrAl, hDelSzAl, hDelArrSzAl, hDelAlNt, hDelArrAlNt,
    hGAcq, hGRel, hGAbo, hAt⟩
  have hNewOk : FnSpecAt cfg (pl.symAddr "_Znwm") C (cxxNewSpec mallocPre mallocPost (mallocStack + 16)) := by
    rw [hNew]; exact operator_new_fnSpecAt hprog (coreOf _ (by dsimp only [CxxAbiX86CoreLoadedAtoms]; exact X86.Entails.trans (by sep_perm) (X86.sepConj_elim_left _ _))) hmallocC hnonnull
  exact
    { Ctx := C, ctx_persist := inferInstance, new_ok := hNewOk
      new_array_ok := by rw [hNewArr]; exact operator_new_array_fnSpecAt hprog (coreOf _ (by dsimp only [CxxAbiX86CoreLoadedAtoms]; exact X86.Entails.trans (by sep_perm) (X86.sepConj_elim_left _ _))) hNewOk
      new_nothrow_ok := by rw [hNewNt]; exact raise_cxxNewSpec (Nat.le_add_right _ _) (operator_new_nothrow_fnSpecAt hprog (coreOf _ (by dsimp only [CxxAbiX86CoreLoadedAtoms]; exact X86.Entails.trans (by sep_perm) (X86.sepConj_elim_left _ _))) hmallocC)
      new_array_nothrow_ok := by rw [hNewArrNt]; exact raise_cxxNewSpec (Nat.le_add_right _ _) (operator_new_array_nothrow_fnSpecAt hprog (coreOf _ (by dsimp only [CxxAbiX86CoreLoadedAtoms]; exact X86.Entails.trans (by sep_perm) (X86.sepConj_elim_left _ _))) hmallocC)
      delete_ok := by rw [hDel]; exact operator_delete_fnSpecAt hprog (coreOf _ (by dsimp only [CxxAbiX86CoreLoadedAtoms]; exact X86.Entails.trans (by sep_perm) (X86.sepConj_elim_left _ _))) hfreeC
      delete_sized_ok := by rw [hDelSz]; exact operator_delete_sized_fnSpecAt hprog (coreOf _ (by dsimp only [CxxAbiX86CoreLoadedAtoms]; exact X86.Entails.trans (by sep_perm) (X86.sepConj_elim_left _ _))) hfreeC
      delete_array_ok := by rw [hDelArr]; exact operator_delete_array_fnSpecAt hprog (coreOf _ (by dsimp only [CxxAbiX86CoreLoadedAtoms]; exact X86.Entails.trans (by sep_perm) (X86.sepConj_elim_left _ _))) hfreeC
      delete_array_sized_ok := by rw [hDelArrSz]; exact operator_delete_array_sized_fnSpecAt hprog (coreOf _ (by dsimp only [CxxAbiX86CoreLoadedAtoms]; exact X86.Entails.trans (by sep_perm) (X86.sepConj_elim_left _ _))) hfreeC
      delete_nothrow_ok := by rw [hDelNt]; exact operator_delete_nothrow_fnSpecAt hprog (fullOf _ (by dsimp only [CxxAbiX86LoadedAtoms]; exact X86.Entails.trans (by sep_perm) (X86.sepConj_elim_left _ _))) hfreeC
      delete_array_nothrow_ok := by rw [hDelArrNt]; exact operator_delete_array_nothrow_fnSpecAt hprog (fullOf _ (by dsimp only [CxxAbiX86LoadedAtoms]; exact X86.Entails.trans (by sep_perm) (X86.sepConj_elim_left _ _))) hfreeC
      delete_aligned_ok := by rw [hDelAl]; exact operator_delete_aligned_fnSpecAt hprog (fullOf _ (by dsimp only [CxxAbiX86LoadedAtoms]; exact X86.Entails.trans (by sep_perm) (X86.sepConj_elim_left _ _))) hfreeC
      delete_array_aligned_ok := by rw [hDelArrAl]; exact operator_delete_array_aligned_fnSpecAt hprog (fullOf _ (by dsimp only [CxxAbiX86LoadedAtoms]; exact X86.Entails.trans (by sep_perm) (X86.sepConj_elim_left _ _))) hfreeC
      delete_sized_aligned_ok := by rw [hDelSzAl]; exact operator_delete_sized_aligned_fnSpecAt hprog (fullOf _ (by dsimp only [CxxAbiX86LoadedAtoms]; exact X86.Entails.trans (by sep_perm) (X86.sepConj_elim_left _ _))) hfreeC
      delete_array_sized_aligned_ok := by rw [hDelArrSzAl]; exact operator_delete_array_sized_aligned_fnSpecAt hprog (fullOf _ (by dsimp only [CxxAbiX86LoadedAtoms]; exact X86.Entails.trans (by sep_perm) (X86.sepConj_elim_left _ _))) hfreeC
      delete_aligned_nothrow_ok := by rw [hDelAlNt]; exact operator_delete_aligned_nothrow_fnSpecAt hprog (fullOf _ (by dsimp only [CxxAbiX86LoadedAtoms]; exact X86.Entails.trans (by sep_perm) (X86.sepConj_elim_left _ _))) hfreeC
      delete_array_aligned_nothrow_ok := by rw [hDelArrAlNt]; exact operator_delete_array_aligned_nothrow_fnSpecAt hprog (fullOf _ (by dsimp only [CxxAbiX86LoadedAtoms]; exact X86.Entails.trans (by sep_perm) (X86.sepConj_elim_left _ _))) hfreeC
      guard_acquire_ok := fun g dq f => by rw [hGAcq]; exact FnSpecAt.mono_ctx (fullOf _ (by dsimp only [CxxAbiX86LoadedAtoms]; exact X86.Entails.trans (by sep_perm) (X86.sepConj_elim_left _ _))) (cxa_guard_acquire_fnSpecAt hprog g dq f)
      guard_release_ok := fun g old => by rw [hGRel]; exact FnSpecAt.mono_ctx (fullOf _ (by dsimp only [CxxAbiX86LoadedAtoms]; exact X86.Entails.trans (by sep_perm) (X86.sepConj_elim_left _ _))) (cxa_guard_release_fnSpecAt hprog g old)
      guard_abort_ok := by rw [hGAbo]; exact FnSpecAt.mono_ctx (fullOf _ (by dsimp only [CxxAbiX86LoadedAtoms]; exact X86.Entails.trans (by sep_perm) (X86.sepConj_elim_left _ _))) (cxa_guard_abort_fnSpecAt hprog)
      atexit_ok := by rw [hAt]; exact FnSpecAt.mono_ctx (fullOf _ (by dsimp only [CxxAbiX86LoadedAtoms]; exact X86.Entails.trans (by sep_perm) (X86.sepConj_elim_left _ _))) (cxa_atexit_fnSpecAt hprog) }

/-! ## 4. Optional Aligned `operator new` & Abort Lifters -/

/-- Bundle of all 4 C++17 over-aligned `operator new` / `operator new[]` contracts. -/
structure CxxAbiX86AlignedNewOk (cfg : RunCfg) (pl : LinkPlacement) (ctx : X86.SepProp)
    (pre : BitVec 64 → BitVec 64 → X86.SepProp)
    (post : BitVec 64 → BitVec 64 → BitVec 64 → X86.SepProp) (stackNeed : Nat) : Prop where
  new_aligned_ok : FnSpecAt cfg (pl.symAddr "_ZnwmSt11align_val_t") ctx (cxxNewAlignedSpec pre post stackNeed)
  new_array_aligned_ok : FnSpecAt cfg (pl.symAddr "_ZnamSt11align_val_t") ctx (cxxNewAlignedSpec pre post stackNeed)
  new_aligned_nothrow_ok : FnSpecAt cfg (pl.symAddr "_ZnwmSt11align_val_tRKSt9nothrow_t") ctx (cxxNewAlignedSpec pre post stackNeed)
  new_array_aligned_nothrow_ok : FnSpecAt cfg (pl.symAddr "_ZnamSt11align_val_tRKSt9nothrow_t") ctx (cxxNewAlignedSpec pre post stackNeed)

theorem mkCxxAbiX86AlignedNew_ok {cfg : RunCfg} {pl : LinkPlacement} {ctx : X86.SepProp}
    [X86.SepPersistent ctx]
    {pre : BitVec 64 → BitVec 64 → X86.SepProp}
    {post : BitVec 64 → BitVec 64 → BitVec 64 → X86.SepProp} {alignedStack : Nat}
    (hprog : cfg.prog = X86.Program.pureMem) (hpl : CxxAbiX86Placement pl)
    (hcode : ctx ⊢ CxxAbiX86LoadedAtoms pl)
    (haligned : FnSpecAt cfg (pl.symAddr "aligned_alloc") ctx (abstractAlignedAllocSpec pre post alignedStack))
    (hnonnull : ∀ align req ptr, post align req ptr ⊢ ⌜ptr ≠ 0#64⌝) :
    CxxAbiX86AlignedNewOk cfg pl ctx pre post (alignedStack + 16) := by
  rcases hpl with ⟨_, hS5, hS6, hS7, hS8, _⟩
  let fullOf (a : CodeAtom) (h : CxxAbiX86LoadedAtoms pl ⊢ CodeAtomLoaded a pl) : ctx ⊢ CodeAtomLoaded a pl :=
    X86.Entails.trans hcode h
  have h5 : FnSpecAt cfg (pl.symAddr "_ZnwmSt11align_val_t") ctx (cxxNewAlignedSpec pre post (alignedStack + 16)) := by
    rw [hS5]; exact operator_new_aligned_fnSpecAt hprog (fullOf _ (by dsimp only [CxxAbiX86LoadedAtoms]; exact X86.Entails.trans (by sep_perm) (X86.sepConj_elim_left _ _))) haligned hnonnull
  have hRaise : ∀ {addr}, FnSpecAt cfg addr ctx (cxxNewAlignedSpec pre post alignedStack) →
      FnSpecAt cfg addr ctx (cxxNewAlignedSpec pre post (alignedStack + 16)) :=
    fun h => FnSpec.weaken (s := cxxNewAlignedSpec pre post alignedStack) (Nat.le_add_right _ _)
      (fun _ => X86.Entails.rfl) (fun _ _ => X86.Entails.rfl) h
  exact
    { new_aligned_ok := h5
      new_array_aligned_ok := by rw [hS6]; exact operator_new_array_aligned_fnSpecAt hprog (fullOf _ (by dsimp only [CxxAbiX86LoadedAtoms]; exact X86.Entails.trans (by sep_perm) (X86.sepConj_elim_left _ _))) h5
      new_aligned_nothrow_ok := by rw [hS7]; exact hRaise (operator_new_aligned_nothrow_fnSpecAt hprog (fullOf _ (by dsimp only [CxxAbiX86LoadedAtoms]; exact X86.Entails.trans (by sep_perm) (X86.sepConj_elim_left _ _))) haligned)
      new_array_aligned_nothrow_ok := by rw [hS8]; exact hRaise (operator_new_array_aligned_nothrow_fnSpecAt hprog (fullOf _ (by dsimp only [CxxAbiX86LoadedAtoms]; exact X86.Entails.trans (by sep_perm) (X86.sepConj_elim_left _ _))) haligned) }

/-- Bundle of non-returning `__cxa_pure_virtual` and `std::__1::__libcpp_verbose_abort` contracts. -/
structure CxxAbiX86AbortOk (cfg : RunCfg) (pl : LinkPlacement) (ctx : X86.SepProp)
    (abortPre : X86.SepProp) (stackNeed : Nat) : Prop where
  pure_virtual_ok : FnSpecAt cfg (pl.symAddr "__cxa_pure_virtual") ctx (cxxAbortCallSpec abortPre stackNeed)
  verbose_abort_ok : FnSpecAt cfg (pl.symAddr "_ZNSt3__122__libcpp_verbose_abortEPKcz") ctx (cxxAbortCallSpec abortPre stackNeed)

theorem mkCxxAbiX86Abort_ok {cfg : RunCfg} {pl : LinkPlacement} {ctx : X86.SepProp}
    [X86.SepPersistent ctx] {abortSpec : FnSpec} {abortPre : X86.SepProp}
    (hprog : cfg.prog = X86.Program.pureMem) (hpl : CxxAbiX86CorePlacement pl)
    (hcode : ctx ⊢ CxxAbiX86CoreLoadedAtoms pl)
    (hcc : abortSpec.cc = sysv6Cc) (hlm : abortSpec.lm = .erased) (htls : abortSpec.tls = none)
    (habort : FnSpecAt cfg (pl.symAddr "abort") ctx abortSpec)
    (hpre : ∀ args, abortPre ⊢ abortSpec.spec.pre args)
    (hpost : ∀ args rets, abortSpec.spec.post args rets ⊢ ⌜False⌝) :
    CxxAbiX86AbortOk cfg pl ctx abortPre (abortSpec.stackNeed + 16) := by
  rcases hpl with ⟨_, _, _, _, _, _, _, _, hPV, hVA⟩
  exact
    { pure_virtual_ok := by rw [hPV]; exact cxa_pure_virtual_fnSpecAt hprog (X86.Entails.trans hcode (by dsimp only [CxxAbiX86CoreLoadedAtoms]; exact X86.Entails.trans (by sep_perm) (X86.sepConj_elim_left _ _))) hcc hlm htls habort hpre hpost
      verbose_abort_ok := by rw [hVA]; exact libcpp_verbose_abort_fnSpecAt hprog (X86.Entails.trans hcode (by dsimp only [CxxAbiX86CoreLoadedAtoms]; exact X86.Entails.trans (by sep_perm) (X86.sepConj_elim_left _ _))) hcc hlm htls habort hpre hpost }

end VerifiedLibraries.CxxAbiX86

end
