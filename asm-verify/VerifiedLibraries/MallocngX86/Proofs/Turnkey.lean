/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import ProofLib.X86.ABI.Contract
public import VerifiedLibraries.MallocngX86.Proofs.Spec
public import VerifiedLibraries.MallocngX86.Proofs.HeapInv
public import VerifiedLibraries.MallocngX86.Proofs.Deps
public import VerifiedLibraries.MallocngX86.Proofs.MallocImplEnframe
public import VerifiedLibraries.MallocngX86.Proofs.FreeImpl
public import VerifiedLibraries.MallocngX86.Proofs.AllocMetaSlow
public import VerifiedLibraries.MallocngX86.Proofs.Iface

import ProofLib.X86.Sep.Tactics
import VerifiedLibraries.Mallocng.Proofs.Pure.FreePure
import VerifiedLibraries.MallocngX86.Proofs.HeapOps
import VerifiedLibraries.MallocngX86.Proofs.Leaves
import VerifiedLibraries.MallocngX86.Proofs.AllocMeta
import VerifiedLibraries.MallocngX86.Proofs.AllocSlot
import VerifiedLibraries.MallocngX86.Proofs.MallocImpl
import VerifiedLibraries.MallocngX86.Proofs.NontrivialFree
import VerifiedLibraries.MallocngX86.Proofs.ReallocBase
import VerifiedLibraries.MallocngX86.Proofs.ReallocImpl
import VerifiedLibraries.MallocngX86.Proofs.AlignedAlloc
import VerifiedLibraries.MallocngX86.Proofs.UsableSize

/-!
# Turnkey Compositional Wiring for x86-64 `mallocng` (`VerifiedLibraries.MallocngX86.Proofs.Turnkey`)

Wires the verified stock musl 1.2.5 x86-64 `mallocng` atoms into closed existential
`MallocngX86Iface` and `MallocngX86OomIface` constructors:
1. **`libc_free_closed_fnSpecAt`**: 100% concrete composition of `FreeImpl.libc_free_open_fnSpecAt`
   and `NontrivialFree.nontrivial_free_open_fnSpecAt` (zero open `nontrivial_free` obligation);
2. **`X86GhostNatMapOps`, `MallocngX86Heap`, `MallocngX86Block`, `mallocngX86Heap_init`**:
   existential heap and per-allocation block predicates over any authoritative `Nat → Option (List (BitVec 8))`
   ghost-map implementation (matching `ProofLib/Logic/Core.lean` 1-to-1) with downward budget
   monotonicity and `.bss` initialization;
3. **Closed `FnSpecAt` lifts** for `__libc_malloc_impl` (`req ≥ 1` and `req = 0`), `__libc_free`,
   `__libc_realloc` (`NULL` and grow), `malloc_usable_size`, and `aligned_alloc` (`align ≤ 16`);
4. **`mkMallocngX86Iface`** (via `Iface.ofCoreImpl`) and **`mkMallocngX86OomIface`** (direct
   functional-correctness-first `.oomAllowed` bundle).
-/

set_option autoImplicit false

namespace VerifiedLibraries.MallocngX86

open _root_.X86 (X86_USER_VA_LIMIT)
open _root_.X86.ObjLink (LinkPlacement CodeAtomLoaded RODataAtomLoaded)
open AtomSep (Dfrac VaGranularity)
open ProofLib.V4 ProofLib.X86.V4 ProofLib.X86.ABI
open VerifiedLibraries.Mallocng
open scoped X86.SepNotation

/-! ## 1. Structural `FnSpecAt` Helpers -/

private theorem fnSpecAt_bupd_post {runCfg : X86.RunCfg} {entryAddr : BitVec 64}
    {ctx : X86.SepProp} {s : FnSpec}
    {post' : List Val → List Val → X86.SepProp}
    (hPost : ∀ args rets, s.spec.post args rets ⊢ |==> post' args rets)
    (hOk : FnSpecAt runCfg entryAddr ctx s) :
    FnSpecAt runCfg entryAddr ctx (s.withPrePost s.spec.pre post' s.stackNeed) := by
  intro rb retAddr cap hsp hdf hcap
  refine X86.Reaches.bupd_post (X86.Reaches.mono_post (fun pc' => ?_) (hOk rb retAddr cap hsp hdf hcap))
  refine X86.Entails.trans ?_ (X86.bupd_frame_l _ _)
  refine X86.sepConj_mono_right _ (X86.sepExists_elim fun rb' => ?_)
  refine X86.Entails.trans ?_ (X86.bupd_mono (X86.sepExists_intro _ rb'))
  refine X86.Entails.trans ?_ (X86.bupd_frame_l _ _)
  refine X86.sepConj_mono_right _ ?_
  refine X86.Entails.trans ?_ (X86.bupd_frame_l _ _)
  refine X86.sepConj_mono_right _ ?_
  refine X86.Entails.trans ?_ (X86.bupd_frame_l _ _)
  refine X86.sepConj_mono_right _ ?_
  refine X86.Entails.trans ?_ (X86.bupd_frame_l _ _)
  exact X86.sepConj_mono_right _ (hPost _ _)

private theorem fnSpecAt_drop_tls {runCfg : X86.RunCfg} {entryAddr : BitVec 64}
    {ctx : X86.SepProp} [X86.SepPersistent ctx] {tp : BitVec 64} {s : FnSpec}
    (hTls : ctx ⊢ tlsRes (some tp))
    (hOk : FnSpecAt runCfg entryAddr ctx { s with tls := some tp }) :
    FnSpecAt runCfg entryAddr ctx { s with tls := none } := by
  intro rb retAddr cap hsp hdf hcap
  refine X86.Reaches.mono_pre ?_ (hOk rb retAddr cap hsp hdf hcap)
  dsimp only
  rw [tlsRes_none, X86.emp_sepConj]
  have hDup : ctx ⊢ (ctx ∗ tlsRes (some tp)) :=
    X86.Entails.trans (X86.Entails.of_eq (X86.pers_dup ctx)) (X86.sepConj_mono_right _ hTls)
  exact X86.Entails.trans (X86.sepConj_mono_left _ hDup) (by sep_perm)

private theorem fnSpecAt_add_tls {runCfg : X86.RunCfg} {entryAddr : BitVec 64}
    {ctx : X86.SepProp} {tp : BitVec 64} {s : FnSpec}
    (hOk : FnSpecAt runCfg entryAddr ctx { s with tls := none }) :
    FnSpecAt runCfg entryAddr ctx { s with tls := some tp } := by
  intro rb retAddr cap hsp hdf hcap
  refine X86.Reaches.mono_pre ?_ (hOk rb retAddr cap hsp hdf hcap)
  dsimp only
  rw [tlsRes_none, X86.emp_sepConj]
  exact X86.sepConj_mono_right _ (X86.sepConj_elim_right _ _)

private theorem fnSpecAt_withStackNeed {runCfg : X86.RunCfg} {entryAddr : BitVec 64}
    {ctx : X86.SepProp} {s : FnSpec} {sn' : Nat} (hle : s.stackNeed ≤ sn')
    (hOk : FnSpecAt runCfg entryAddr ctx s) :
    FnSpecAt runCfg entryAddr ctx { s with stackNeed := sn' } :=
  fun rb retAddr cap hsp hdf hcap => hOk rb retAddr cap hsp hdf (Nat.le_trans hle hcap)

private theorem fnSpecAt_ctx_dup {ctx P Q : X86.SepProp} [X86.SepPersistent ctx]
    (hP : ctx ⊢ P) (hQ : ctx ⊢ Q) : ctx ⊢ (P ∗ Q) :=
  X86.Entails.trans (X86.Entails.of_eq (X86.pers_dup ctx)) (X86.sepConj_mono hP hQ)

private theorem reaches_fnSpec_false {cfg : X86.RunCfg} {pc : BitVec 64}
    {A B C D E F : X86.SepProp} {post : BitVec 64 → X86.SepProp} :
    X86.Reaches cfg pc (A ∗ B ∗ C ∗ D ∗ E ∗ F ∗ ⌜False⌝) post :=
  X86.Reaches.mono_pre
    (X86.Entails.trans (X86.sepConj_elim_right _ _)
      (X86.Entails.trans (X86.sepConj_elim_right _ _)
        (X86.Entails.trans (X86.sepConj_elim_right _ _)
          (X86.Entails.trans (X86.sepConj_elim_right _ _)
            (X86.Entails.trans (X86.sepConj_elim_right _ _)
              (X86.Entails.trans (X86.sepConj_elim_right _ _)
                (X86.Entails.of_eq (X86.sepConj_emp _).symm)))))))
    (X86.Reaches.pure_left False.elim)

private theorem entails_post_false {A B C D R Q : X86.SepProp} :
    ((A ∗ B ∗ C ∗ D ∗ ⌜False⌝) ∗ R) ⊢ Q :=
  X86.Entails.trans (X86.sepConj_elim_left _ _)
    (X86.Entails.trans (X86.sepConj_elim_right _ _)
      (X86.Entails.trans (X86.sepConj_elim_right _ _)
        (X86.Entails.trans (X86.sepConj_elim_right _ _)
          (X86.Entails.trans (X86.sepConj_elim_right _ _)
            (X86.pure_elim False.elim)))))

private theorem entails_post_pure_false {A B C D R Q : X86.SepProp} {φ : Prop}
    (hFalse : ¬ φ) :
    ((A ∗ B ∗ C ∗ D ∗ ⌜φ⌝ ∗ R)) ⊢ Q :=
  X86.Entails.trans (X86.sepConj_elim_right _ _)
    (X86.Entails.trans (X86.sepConj_elim_right _ _)
      (X86.Entails.trans (X86.sepConj_elim_right _ _)
        (X86.Entails.trans (X86.sepConj_elim_right _ _)
          (X86.pure_sepConj_elim_left fun h => False.elim (hFalse h)))))

private theorem bupd_strip4 {A B C D P Q : X86.SepProp}
    (h : P ⊢ |==> Q) :
    (A ∗ B ∗ C ∗ D ∗ P) ⊢ |==> (A ∗ B ∗ C ∗ D ∗ Q) :=
  X86.Entails.trans (X86.sepConj_mono_right _ (X86.sepConj_mono_right _
    (X86.sepConj_mono_right _ (X86.sepConj_mono_right _ h))))
    (X86.Entails.trans (X86.sepConj_mono_right _ (X86.sepConj_mono_right _
      (X86.sepConj_mono_right _ (X86.bupd_frame_l _ _))))
      (X86.Entails.trans (X86.sepConj_mono_right _ (X86.sepConj_mono_right _
        (X86.bupd_frame_l _ _)))
        (X86.Entails.trans (X86.sepConj_mono_right _ (X86.bupd_frame_l _ _))
          (X86.bupd_frame_l _ _))))

private theorem bupd_strip4_frame {A B C D P F Q : X86.SepProp}
    (h : (P ∗ F) ⊢ |==> Q) :
    ((A ∗ B ∗ C ∗ D ∗ P) ∗ F) ⊢ |==> (A ∗ B ∗ C ∗ D ∗ Q) :=
  X86.Entails.trans (by sep_perm : ((A ∗ B ∗ C ∗ D ∗ P) ∗ F) ⊢ (A ∗ B ∗ C ∗ D ∗ (P ∗ F)))
    (bupd_strip4 h)

/-! ## 2. Concrete Closed `__libc_free` Composition (`FreeImpl` + `NontrivialFree`) -/

private theorem vacateSlotState_groups_length (st : Pure.MallocngState) (gPos idx : Nat)
    (hdr3 : BitVec 8 × BitVec 16) :
    (Pure.vacateSlotState st gPos idx hdr3).groups.length = st.groups.length := by
  unfold Pure.vacateSlotState
  cases h : st.groups[gPos]? with
  | none => rfl
  | some g => simp [List.length_set]

private theorem vacateSlotState_group_metaAddr (st : Pure.MallocngState) (gPos idx : Nat)
    (hdr3 : BitVec 8 × BitVec 16) (hgPos : gPos < st.groups.length) :
    ((Pure.vacateSlotState st gPos idx hdr3).groups[gPos]'(by
      rw [vacateSlotState_groups_length]; exact hgPos)).metaAddr =
    (st.groups[gPos]'hgPos).metaAddr := by
  simp [Pure.vacateSlotState, hgPos]

/-- Fully closed open-state ProofLib V5 theorem for `__libc_free(p)` composing
    `FreeImpl.libc_free_open_fnSpecAt` with `NontrivialFree.nontrivial_free_open_fnSpecAt`
    (zero remaining `nontrivial_free` assumption; requires `784 ≤ calleeStack`). -/
public theorem libc_free_closed_fnSpecAt {runCfg : X86.RunCfg}
    {vg : VaGranularity} {pl : LinkPlacement}
    {ctx : X86.SepProp} [X86.SepPersistent ctx]
    {tp : BitVec 64} {physAvail slotsAvail calleeStack : Nat}
    {st : Pure.MallocngState}
    {gPos idx aid req offUnits : Nat} (hgPos : gPos < st.groups.length)
    (hSn : 784 ≤ calleeStack)
    (hNoExt : ∀ pc, runCfg.prog.externAt? pc = none)
    (hPl : MallocngX86Placement pl)
    (hCodeFree : ctx ⊢ CodeAtomLoaded libc_freeAtom pl)
    (hCodeNtf : ctx ⊢ CodeAtomLoaded nontrivial_freeAtom pl)
    (hRodata : ctx ⊢ RODataAtomLoaded malloc_size_classesAtom pl)
    (hMt : ctx ⊢ X86.ptsTo (pl.symAddr "__libc" + 3#64) .discarded [0#8])
    (hCtxDef : pl.isUndefWeakTarget (.sym "__malloc_context" false) = false)
    (hScDef : pl.isUndefWeakTarget (.sym "__malloc_size_classes" false) = false)
    (hLibcDef : pl.isUndefWeakTarget (.sym "__libc" false) = false)
    (hLockDataDef : pl.isUndefWeakTarget (.sym "__malloc_lock" false) = false)
    (hNtfDef : pl.isUndefWeakTarget (.atom nontrivial_freeAtomId 0) = false)
    (hUnlockDef : pl.isUndefWeakTarget (.sym "__unlock" false) = false)
    (hErrnoDef : pl.isUndefWeakTarget (.sym "___errno_location" false) = false)
    (hMunmapDef : pl.isUndefWeakTarget (.sym "munmap" false) = false)
    (hLockFnDef : pl.isUndefWeakTarget (.sym "__lock" false) = false)
    (hUnlock :
      FnSpecAt runCfg (pl.symAddr "__unlock") ctx
        { unlockNoopFnSpec (pl.atomAddr malloc_lockAtomId) calleeStack with tls := some tp })
    (hErrno :
      FnSpecAt runCfg (pl.symAddr "___errno_location") ctx
        { errnoLocationFnSpec tp with stackNeed := calleeStack, tls := some tp })
    (hMunmap : ∀ (addr : BitVec 64) (len : Nat) (Preg : X86.SepProp),
      X86.MunmapRegion Preg addr (AsmCore.pageAlignUp len) len →
      FnSpecAt runCfg (pl.symAddr "munmap") ctx
        { munmapVmaExactFnSpecAt vg addr len Preg len with stackNeed := calleeStack, tls := some tp }) :
    FnSpecAt runCfg (pl.atomAddr libc_freeAtomId) ctx
      (libcFreeOpenFnSpec vg pl tp physAvail slotsAvail st gPos idx aid req offUnits hgPos
        (calleeStack + 48)) := by
  let st1 := Pure.vacateSlotState st gPos idx (vacatedHdr3 offUnits)
  have hgPos1 : gPos < st1.groups.length := by
    rw [vacateSlotState_groups_length]; exact hgPos
  have hMetaEq : (st1.groups[gPos]'hgPos1).metaAddr = (st.groups[gPos]'hgPos).metaAddr :=
    vacateSlotState_group_metaAddr st gPos idx (vacatedHdr3 offUnits) hgPos
  have hNtfId : nontrivial_freeAtomId = { unit := "mallocng_free", idx := 3 } := rfl
  have hNtfRaw :=
    NontrivialFree.nontrivial_free_open_fnSpecAt (runCfg := runCfg) (vg := vg) (pl := pl)
      (ctx := ctx) (tls := some tp) (physAvail := physAvail) (slotsAvail := slotsAvail)
      (stackNeed := calleeStack) (st1 := st1) (gPos := gPos) (idx := idx)
      hgPos1 hSn hNoExt hPl hCodeNtf hRodata hCtxDef hScDef hNtfDef
  rw [hMetaEq, hNtfId] at hNtfRaw
  exact libc_free_open_fnSpecAt hgPos hNoExt hPl hCodeFree hRodata hMt
    hCtxDef hScDef hLibcDef hLockDataDef (by rw [← hNtfId]; exact hNtfDef)
    hUnlockDef hErrnoDef hMunmapDef hLockFnDef
    hNtfRaw hUnlock hErrno hMunmap

/-! ## 3. Ghost-Map Interface & Existential Heap / Block Predicates -/

/-- Canonical authoritative `Nat → Option (List (BitVec 8))` ghost-map operations over `X86.SepProp`
    (re-exported from `ProofLib.X86.Logic.Core`, instantiated canonically by `X86.ghostNatMapOps`). -/
public abbrev X86GhostNatMapOps := X86.GhostNatMapOps

/-- Per-allocation metadata token backed by `ghost.frag γ aid .full (Pure.encodeBlockInfo info)`,
    strictly separated from the caller's byte payload `X86.ptsToUninit ptr req`. -/
@[expose] public def MallocngX86Block (ghost : X86GhostNatMapOps := X86.ghostNatMapOps)
    (γ : ghost.GName) (ptr : BitVec 64) (req : Nat) : X86.SepProp :=
  ∃ₛ (aid : Nat) (info : Pure.BlockInfo),
    ⌜ptr ≠ 0#64 ∧ ptr.toNat % 16 = 0 ∧
      ptr.toNat + req ≤ X86_USER_VA_LIMIT.toNat ∧ ptr.toNat + req ≤ 2 ^ 64 ∧
      info.ptr = ptr ∧ info.reqSize = req⌝ ∗
    ghost.frag γ aid .full (Pure.encodeBlockInfo info)

/-- Existential x86-64 `mallocng` heap ownership parameterized by guaranteed `(physAvail, slotsAvail)`
    headroom, hiding internal `Pure.MallocngState`, slack `(physExtra, slotsExtra)`, retired
    tombstone fragments, `AllocatorExtraInv`, and `ErrnoOwn tp`. -/
@[expose] public def MallocngX86Heap (ghost : X86GhostNatMapOps := X86.ghostNatMapOps)
    (vg : VaGranularity) (pl : LinkPlacement) (tp : BitVec 64) (γ : ghost.GName)
    (physAvail slotsAvail : Nat) : X86.SepProp :=
  ∃ₛ (st : Pure.MallocngState) (physExtra slotsExtra : Nat) (retired : List Nat),
    ghost.auth γ st.allocTable ∗
    sepList (fun aid => ghost.frag γ aid .full []) retired ∗
    MallocngHeapInv x86VmResources vg pl (physAvail + physExtra) (slotsAvail + slotsExtra) st ∗
    AllocatorExtraInv (physAvail + physExtra) st ∗
    ErrnoOwn tp

public theorem mallocngX86Block_align (ghost : X86GhostNatMapOps) (γ : ghost.GName)
    (ptr : BitVec 64) (req : Nat) :
    MallocngX86Block ghost γ ptr req ⊢
      ⌜ptr ≠ 0#64 ∧ ptr.toNat % 16 = 0 ∧ ptr.toNat + req ≤ X86_USER_VA_LIMIT.toNat⌝ := by
  unfold MallocngX86Block
  refine X86.sepExists_elim fun _ => X86.sepExists_elim fun _ => ?_
  refine X86.pure_sepConj_elim_left fun ⟨hNe0, hMod, hVa, _, _, _⟩ => ?_
  exact X86.pure_intro ⟨hNe0, hMod, hVa⟩

public theorem mallocngX86Heap_mono (ghost : X86GhostNatMapOps) (vg : VaGranularity)
    (pl : LinkPlacement) (tp : BitVec 64) (γ : ghost.GName)
    {p₁ p₂ s₁ s₂ : Nat} (hp : p₁ ≤ p₂) (hs : s₁ ≤ s₂) :
    MallocngX86Heap ghost vg pl tp γ p₂ s₂ ⊢ MallocngX86Heap ghost vg pl tp γ p₁ s₁ := by
  unfold MallocngX86Heap
  refine X86.sepExists_elim fun st => X86.sepExists_elim fun pe =>
    X86.sepExists_elim fun se => X86.sepExists_elim fun ret => ?_
  refine X86.Entails.trans ?_ (X86.sepExists_intro _ st)
  refine X86.Entails.trans ?_ (X86.sepExists_intro _ (pe + (p₂ - p₁)))
  refine X86.Entails.trans ?_ (X86.sepExists_intro _ (se + (s₂ - s₁)))
  refine X86.Entails.trans ?_ (X86.sepExists_intro _ ret)
  have hP : p₁ + (pe + (p₂ - p₁)) = p₂ + pe := by omega
  have hS : s₁ + (se + (s₂ - s₁)) = s₂ + se := by omega
  rw [hP, hS]
  exact X86.Entails.rfl

private theorem allocTable_empty (brk0 : BitVec 64) :
    (Pure.MallocngState.empty brk0).allocTable = (fun _ => none) := by
  funext k
  simp [Pure.MallocngState.allocTable, Pure.MallocngState.empty]

/-- Initialize `MallocngX86Heap` from zeroed ELF `.bss` globals (`__malloc_context`, `__malloc_lock`),
    initial `brkOwn brk0 brk0`, physical-memory and VA-slot budgets, and `ErrnoOwn tp`. -/
public theorem mallocngX86Heap_init (ghost : X86GhostNatMapOps := X86.ghostNatMapOps)
    {vg : VaGranularity}
    {pl : LinkPlacement} {tp brk0 : BitVec 64} {physInit slotsInit : Nat}
    (hmin : Pure.PURE_MMAP_MIN_ADDR ≤ brk0.toNat)
    (hlim : brk0.toNat + 2 ^ 40 ≤ X86_USER_VA_LIMIT.toNat)
    (hcap : physInit ≤ X86_MAX_HEAP_PHYS_INIT) :
    (X86.ptsTo (pl.atomAddr malloc_contextAtomId) .full (List.replicate Pure.MALLOC_CONTEXT_BYTES 0#8) ∗
     X86.ptsTo (pl.atomAddr malloc_lockAtomId) .full (List.replicate 4 0#8) ∗
     X86.brkOwn brk0 brk0 ∗
     X86.physMemOwn physInit ∗
     X86.vaSlotsAt vg slotsInit ∗
     ErrnoOwn tp) ⊢
    |==> ∃ₛ γ : ghost.GName, MallocngX86Heap ghost vg pl tp γ physInit slotsInit := by
  have hBrkLim : brk0.toNat + 16384 + X86_MAX_HEAP_PHYS_INIT ≤ X86_USER_VA_LIMIT.toNat := by
    have hM : 16384 + X86_MAX_HEAP_PHYS_INIT ≤ 2 ^ 40 := by decide
    omega
  have hHeapInit := mallocngHeapInv_init_from_bss (vg := vg) (pl := pl)
    (brk0 := brk0) (physAvail := physInit) (slotsAvail := slotsInit) hmin hlim
  have hExtra := allocatorExtraInv_empty_intro (brk0 := brk0) (physAvail := physInit) hcap hBrkLim
  refine X86.Entails.trans (by sep_perm :
    _ ⊢ ((X86.ptsTo (pl.atomAddr malloc_contextAtomId) .full (List.replicate Pure.MALLOC_CONTEXT_BYTES 0#8) ∗
          X86.ptsTo (pl.atomAddr malloc_lockAtomId) .full (List.replicate 4 0#8) ∗
          X86.brkOwn brk0 brk0 ∗ X86.physMemOwn physInit ∗ X86.vaSlotsAt vg slotsInit) ∗
         X86.emp ∗ X86.emp ∗ ErrnoOwn tp)) ?_
  refine X86.Entails.trans (X86.sepConj_mono hHeapInit
    (X86.sepConj_mono ghost.alloc_empty (X86.sepConj_mono_left _ hExtra))) ?_
  refine X86.Entails.trans (X86.sepConj_mono_right _ (X86.bupd_frame_r _ _)) ?_
  refine X86.Entails.trans (X86.bupd_sepConj _ _) (X86.bupd_mono ?_)
  refine X86.Entails.trans (by sep_perm :
    _ ⊢ ((∃ₛ γ, ghost.auth γ (fun _ => none)) ∗
         (MallocngHeapInv x86VmResources vg pl physInit slotsInit (Pure.MallocngState.empty brk0) ∗
          AllocatorExtraInv physInit (Pure.MallocngState.empty brk0) ∗ ErrnoOwn tp))) ?_
  rw [X86.sepExists_sepConj_left]
  refine X86.sepExists_mono fun γ => ?_
  unfold MallocngX86Heap
  refine X86.Entails.trans ?_ (X86.sepExists_intro _ (Pure.MallocngState.empty brk0))
  refine X86.Entails.trans ?_ (X86.sepExists_intro _ 0)
  refine X86.Entails.trans ?_ (X86.sepExists_intro _ 0)
  refine X86.Entails.trans ?_ (X86.sepExists_intro _ [])
  rw [allocTable_empty, Nat.add_zero, Nat.add_zero]
  dsimp only [sepList]
  sep_perm

/-! ## 4. Turnkey Link, Context, & Dependency Bundles -/

/-- Minimal non-weak relocation target obligations for linking the core x86-64 `mallocng` cluster
    (`malloc`, `__libc_malloc_impl`, `__malloc_alloc_meta`, `alloc_slot`, `free`, `__libc_free`,
    `nontrivial_free`, `realloc`, `__libc_realloc` — zero `calloc`/`aligned_alloc`/
    `malloc_usable_size`/`__malloc_allzerop`/`__malloc_replaced`/`memset` obligations). -/
public structure MallocngX86CoreLinkHyps (pl : LinkPlacement) : Prop where
  ndef_ctx : pl.isUndefWeakTarget (.sym "__malloc_context" false) = false
  ndef_sc : pl.isUndefWeakTarget (.sym "__malloc_size_classes" false) = false
  ndef_libc : pl.isUndefWeakTarget (.sym "__libc" false) = false
  ndef_lockData : pl.isUndefWeakTarget (.sym "__malloc_lock" false) = false
  ndef_lockFn : pl.isUndefWeakTarget (.sym "__lock" false) = false
  ndef_unlock : pl.isUndefWeakTarget (.sym "__unlock" false) = false
  ndef_errno : pl.isUndefWeakTarget (.sym "___errno_location" false) = false
  ndef_mmap : pl.isUndefWeakTarget (.sym "__mmap" false) = false
  ndef_mprotect : pl.isUndefWeakTarget (.sym "mprotect" false) = false
  ndef_munmap : pl.isUndefWeakTarget (.sym "munmap" false) = false
  ndef_mremap : pl.isUndefWeakTarget (.sym "__mremap" false) = false
  ndef_memcpy : pl.isUndefWeakTarget (.sym "memcpy" false) = false
  ndef_implWeak : pl.isUndefWeakTarget (.sym "__libc_malloc_impl" true) = false
  ndef_ntf : pl.isUndefWeakTarget (.atom nontrivial_freeAtomId 0) = false
  ndef_allocSlot : pl.isUndefWeakTarget (.atom alloc_slotAtomId 0) = false
  ndef_db3108 : pl.isUndefWeakTarget (.atom debruijn32_3108AtomId 0) = false
  ndef_db3475 : pl.isUndefWeakTarget (.atom debruijn32_3475AtomId 0) = false
  ndef_smallTab : pl.isUndefWeakTarget (.atom small_cnt_tabAtomId 0) = false
  ndef_medTab : pl.isUndefWeakTarget (.atom med_cnt_tabAtomId 0) = false

private theorem MallocngX86CoreLinkHyps.toAllocMeta {pl : LinkPlacement}
    (h : MallocngX86CoreLinkHyps pl) : AllocMetaSlow.AllocMetaLinkHyps pl where
  ndef_ctx := h.ndef_ctx
  ndef_libc := h.ndef_libc
  ndef_memcpy := h.ndef_memcpy
  ndef_mmap := h.ndef_mmap
  ndef_mprotect := h.ndef_mprotect

/-- Non-weak relocation target obligations for linking the full extended x86-64 `mallocng` suite
    (extending `MallocngX86CoreLinkHyps` with `calloc`/`aligned_alloc`/`__malloc_allzerop`/
    `__malloc_replaced`/`memset` obligations). -/
public structure MallocngX86LinkHyps (pl : LinkPlacement) : Prop extends
    MallocngX86CoreLinkHyps pl where
  ndef_memset : pl.isUndefWeakTarget (.sym "memset" false) = false
  ndef_malloc : pl.isUndefWeakTarget (.sym "malloc" false) = false
  ndef_allzeropWeak : pl.isUndefWeakTarget (.sym "__malloc_allzerop" true) = false
  ndef_replaced : pl.isUndefWeakTarget (.sym "__malloc_replaced" false) = false
  ndef_alignedReplaced : pl.isUndefWeakTarget (.sym "__aligned_alloc_replaced" false) = false
  sym_weakAllzerop :
    pl.symAddr "__malloc_allzerop" = pl.atomAddr mallocng_calloc_malloc_allzeropAtomId

private theorem MallocngX86LinkHyps.toAllocMeta {pl : LinkPlacement}
    (h : MallocngX86LinkHyps pl) : AllocMetaSlow.AllocMetaLinkHyps pl :=
  h.toMallocngX86CoreLinkHyps.toAllocMeta

/-- Persistent core code, `.rodata`, `__libc`/`auxv`, TLS `fs_base`, and external runtime
    dependency context for core-only turnkey `MallocngX86` (zero `libc_mallocAtom`,
    `callocAtom`, `aligned_allocAtom`, `malloc_usable_sizeAtom`, `__malloc_allzerop`, or
    `__malloc_replaced`). -/
@[expose] public def MallocngX86CoreTurnkeyCtx (pl : LinkPlacement)
    (tp auxvPtr randPtr : BitVec 64) (auxvPairs : List (BitVec 64 × BitVec 64))
    (rand16 : List (BitVec 8)) (secureByte : BitVec 8)
    (depsCtx : X86.SepProp) : X86.SepProp :=
  MallocngX86CoreLoadedAtoms pl ∗
  MallocngX86RodataLoadedAtoms pl ∗
  MallocngX86LibcAuxvCtx (pl.symAddr "__libc") auxvPtr auxvPairs randPtr rand16 secureByte ∗
  tlsRes (some tp) ∗
  depsCtx

public instance sepPersistent_mallocngX86CoreTurnkeyCtx (pl : LinkPlacement)
    (tp auxvPtr randPtr : BitVec 64) (auxvPairs : List (BitVec 64 × BitVec 64))
    (rand16 : List (BitVec 8)) (secureByte : BitVec 8)
    (depsCtx : X86.SepProp) [X86.SepPersistent depsCtx] :
    X86.SepPersistent
      (MallocngX86CoreTurnkeyCtx pl tp auxvPtr randPtr auxvPairs rand16 secureByte depsCtx) := by
  unfold MallocngX86CoreTurnkeyCtx tlsRes
  infer_instance

/-- Persistent code, `.rodata`, `__libc`/`auxv`, TLS `fs_base`, `__malloc_replaced = 0`, and
    external runtime dependency context for full extended turnkey `MallocngX86`. -/
@[expose] public def MallocngX86TurnkeyCtx (pl : LinkPlacement)
    (tp auxvPtr randPtr : BitVec 64) (auxvPairs : List (BitVec 64 × BitVec 64))
    (rand16 : List (BitVec 8)) (secureByte : BitVec 8)
    (depsCtx : X86.SepProp) : X86.SepProp :=
  MallocngX86LoadedAtoms pl ∗
  CodeAtomLoaded mallocng_calloc_malloc_allzeropAtom pl ∗
  X86.ptsToU32 (pl.symAddr "__malloc_replaced") .discarded 0#32 ∗
  MallocngX86LibcAuxvCtx (pl.symAddr "__libc") auxvPtr auxvPairs randPtr rand16 secureByte ∗
  tlsRes (some tp) ∗
  depsCtx

public instance sepPersistent_mallocngX86TurnkeyCtx (pl : LinkPlacement)
    (tp auxvPtr randPtr : BitVec 64) (auxvPairs : List (BitVec 64 × BitVec 64))
    (rand16 : List (BitVec 8)) (secureByte : BitVec 8)
    (depsCtx : X86.SepProp) [X86.SepPersistent depsCtx] :
    X86.SepPersistent
      (MallocngX86TurnkeyCtx pl tp auxvPtr randPtr auxvPairs rand16 secureByte depsCtx) := by
  unfold MallocngX86TurnkeyCtx tlsRes
  infer_instance

/-- Minimal external runtime dependencies needed to close the core `malloc` / `free` / `realloc`
    cluster (7 runtime symbols: `mmap`, `mprotect`, `munmap`, `mremap`, `memcpy`,
    `__errno_location`, and single-threaded `__unlock` — zero `memset`, `madvise`, or
    `getauxval` obligations). -/
public structure MallocngX86CoreTurnkeyDeps (vg : VaGranularity) (cfg : X86.RunCfg)
    (pl : LinkPlacement) (tp : BitVec 64) where
  Ctx : X86.SepProp
  ctx_pers : X86.SepPersistent Ctx
  mmap_anon_rw_zero_vma : ∀ len,
    FnSpecAt cfg (pl.symAddr "mmap") Ctx (mmapAnonRwZeroVmaFnSpecAt vg len)
  mmap_anon_protNone : ∀ len,
    FnSpecAt cfg (pl.symAddr "mmap") Ctx (mmapAnonProtNoneFnSpecAt vg len)
  mmap_fixed_protNone : ∀ addr len Preg refund,
    X86.MunmapRegion Preg addr (AsmCore.pageAlignUp len) refund →
    FnSpecAt cfg (pl.symAddr "mmap") Ctx (mmapFixedProtNoneFnSpec addr len Preg refund)
  mprotect_protNone_to_uninit : ∀ addr len,
    FnSpecAt cfg (pl.symAddr "mprotect") Ctx (mprotectProtNoneToUninitFnSpec addr len)
  munmap_vma_exact : ∀ addr len Preg refund,
    X86.MunmapRegion Preg addr (AsmCore.pageAlignUp len) refund →
    FnSpecAt cfg (pl.symAddr "munmap") Ctx (munmapVmaExactFnSpecAt vg addr len Preg refund)
  mremap_maymove_vma : ∀ oldAddr oldSize newSize bs,
    FnSpecAt cfg (pl.symAddr "mremap") Ctx (mremapMaymoveVmaFnSpecAt vg tp oldAddr oldSize newSize bs)
  memcpy_ok : ∀ dst src qSrc srcBs dstOld,
    FnSpecAt cfg (pl.symAddr "memcpy") Ctx (memcpyFnSpec dst src qSrc srcBs dstOld)
  memcpy_uninit_ok : ∀ dst src qSrc srcBs,
    FnSpecAt cfg (pl.symAddr "memcpy") Ctx (memcpyUninitFnSpec dst src qSrc srcBs)
  errno_location_ok :
    FnSpecAt cfg (pl.symAddr "__errno_location") Ctx (errnoLocationFnSpec tp)
  unlockStack : Nat
  unlock_sysv6 :
    FnSpecAt cfg (pl.symAddr "__unlock") Ctx
      (unlockNoopSysv6FnSpec (pl.atomAddr malloc_lockAtomId) unlockStack)
  unlock_ret2 :
    FnSpecAt cfg (pl.symAddr "__unlock") Ctx
      { unlockNoopFnSpec (pl.atomAddr malloc_lockAtomId) unlockStack with tls := some tp }

attribute [instance] MallocngX86CoreTurnkeyDeps.ctx_pers

private theorem MallocngX86CoreTurnkeyDeps.mmap_internal_rw_zero_vma
    {vg : VaGranularity} {cfg : X86.RunCfg} {pl : LinkPlacement} {tp : BitVec 64}
    (td : MallocngX86CoreTurnkeyDeps vg cfg pl tp) (hpl : MallocngX86Placement pl) (len : Nat) :
    FnSpecAt cfg (pl.symAddr "__mmap") td.Ctx (mmapAnonRwZeroVmaFnSpecAt vg len) := by
  rw [hpl.sym_mmap_alias]; exact td.mmap_anon_rw_zero_vma len

private theorem MallocngX86CoreTurnkeyDeps.mremap_internal_maymove_vma
    {vg : VaGranularity} {cfg : X86.RunCfg} {pl : LinkPlacement} {tp : BitVec 64}
    (td : MallocngX86CoreTurnkeyDeps vg cfg pl tp) (hpl : MallocngX86Placement pl)
    (oldAddr : BitVec 64) (oldSize newSize : Nat) (bs : List (BitVec 8)) :
    FnSpecAt cfg (pl.symAddr "__mremap") td.Ctx
      (mremapMaymoveVmaFnSpecAt vg tp oldAddr oldSize newSize bs) := by
  rw [hpl.sym_mremap_alias]; exact td.mremap_maymove_vma oldAddr oldSize newSize bs

private theorem MallocngX86CoreTurnkeyDeps.errno_internal_location_ok
    {vg : VaGranularity} {cfg : X86.RunCfg} {pl : LinkPlacement} {tp : BitVec 64}
    (td : MallocngX86CoreTurnkeyDeps vg cfg pl tp) (hpl : MallocngX86Placement pl) :
    FnSpecAt cfg (pl.symAddr "___errno_location") td.Ctx (errnoLocationFnSpec tp) := by
  rw [hpl.sym_errno_alias]; exact td.errno_location_ok

/-- Runtime dependencies needed to close all internal `mallocng` atoms (wrapping `MallocngX86Deps`
    plus single-threaded `__unlock` no-op contracts and raw `munmap`). -/
public structure MallocngX86TurnkeyDeps (vg : VaGranularity) (cfg : X86.RunCfg)
    (pl : LinkPlacement) (tp : BitVec 64) where
  deps : MallocngX86Deps vg cfg pl
  unlockStack : Nat
  unlock_sysv6 :
    FnSpecAt cfg (pl.symAddr "__unlock") deps.Ctx
      (unlockNoopSysv6FnSpec (pl.atomAddr malloc_lockAtomId) unlockStack)
  unlock_ret2 :
    FnSpecAt cfg (pl.symAddr "__unlock") deps.Ctx
      { unlockNoopFnSpec (pl.atomAddr malloc_lockAtomId) unlockStack with tls := some tp }
  munmap_raw : ∀ (addr : BitVec 64) (len : Nat) (Preg : X86.SepProp),
    X86.MunmapRegion Preg addr (AsmCore.pageAlignUp len) len →
    FnSpecAt cfg (pl.symAddr "munmap") deps.Ctx
      (munmapVmaExactFnSpecAt vg addr len Preg len)

/-- Project full `MallocngX86TurnkeyDeps` into minimal `MallocngX86CoreTurnkeyDeps`. -/
public def MallocngX86TurnkeyDeps.toCore {vg : VaGranularity} {cfg : X86.RunCfg}
    {pl : LinkPlacement} {tp : BitVec 64}
    (td : MallocngX86TurnkeyDeps vg cfg pl tp) :
    MallocngX86CoreTurnkeyDeps vg cfg pl tp where
  Ctx := td.deps.Ctx
  ctx_pers := td.deps.ctx_pers
  mmap_anon_rw_zero_vma := td.deps.mmap_anon_rw_zero_vma
  mmap_anon_protNone := td.deps.mmap_anon_protNone
  mmap_fixed_protNone := td.deps.mmap_fixed_protNone
  mprotect_protNone_to_uninit := td.deps.mprotect_protNone_to_uninit
  munmap_vma_exact := td.deps.munmap_vma_exact
  mremap_maymove_vma := td.deps.mremap_maymove_vma tp
  memcpy_ok := td.deps.memcpy_ok
  memcpy_uninit_ok := td.deps.memcpy_uninit_ok
  errno_location_ok := td.deps.errno_location_ok tp
  unlockStack := td.unlockStack
  unlock_sysv6 := td.unlock_sysv6
  unlock_ret2 := td.unlock_ret2

private theorem MallocngX86CoreTurnkeyDeps.toAllocMetaCalleeSpecs
    {vg : VaGranularity} {cfg : X86.RunCfg} {pl : LinkPlacement} {tp : BitVec 64}
    (td : MallocngX86CoreTurnkeyDeps vg cfg pl tp) :
    AllocMetaSlow.AllocMetaCalleeSpecs cfg vg pl td.Ctx where
  hMemcpy := fun dst src qSrc srcBs dstOld _ => td.memcpy_ok dst src qSrc srcBs dstOld
  hMmapProtNone := fun len => td.mmap_anon_protNone len
  hMmapFixed := fun addr => by
    have hRaw := td.mmap_fixed_protNone addr 4096 (X86.ptsToUninit addr 4096) 4096
      (X86.MunmapRegion.uninit addr 4096 (by decide))
    refine FnSpec.weaken (Nat.le_refl 64) (fun args => ?_) (fun _ _ => X86.Entails.rfl) hRaw
    dsimp only [mmapFixedProtNoneFnSpec]
    cases args with
    | nil => exact X86.Entails.rfl
    | cons a0 r0 =>
      cases a0 with
      | int w0 _ =>
        cases w0 with
        | w64 =>
          cases r0 with
          | nil => exact X86.Entails.rfl
          | cons a1 r1 =>
            cases a1 with
            | int w1 _ =>
              cases w1 with
              | w64 =>
                cases r1 with
                | nil => exact X86.Entails.rfl
                | cons a2 r2 =>
                  cases a2 with
                  | int w2 _ =>
                    cases w2 with
                    | w64 =>
                      cases r2 with
                      | nil => exact X86.Entails.rfl
                      | cons a3 r3 =>
                        cases a3 with
                        | int w3 _ =>
                          cases w3 with
                          | w64 =>
                            cases r3 with
                            | nil => exact X86.Entails.rfl
                            | cons _ r4 =>
                              cases r4 with
                              | nil => exact X86.Entails.rfl
                              | cons a5 _ =>
                                cases a5 with
                                | int w5 _ =>
                                  cases w5 with
                                  | w64 => exact X86.sepConj_mono_right _ (X86.sepConj_elim_left _ _)
                                  | w8 | w16 | w32 => exact X86.Entails.rfl
                                | _ => exact X86.Entails.rfl
                          | w8 | w16 | w32 => exact X86.Entails.rfl
                        | _ => exact X86.Entails.rfl
                    | w8 | w16 | w32 => exact X86.Entails.rfl
                  | _ => exact X86.Entails.rfl
              | w8 | w16 | w32 => exact X86.Entails.rfl
            | _ => exact X86.Entails.rfl
        | w8 | w16 | w32 => exact X86.Entails.rfl
      | _ => exact X86.Entails.rfl
  hMprotect := fun addr => td.mprotect_protNone_to_uninit addr 4096

private theorem MallocngX86TurnkeyDeps.toAllocMetaCalleeSpecs
    {vg : VaGranularity} {cfg : X86.RunCfg} {pl : LinkPlacement} {tp : BitVec 64}
    (td : MallocngX86TurnkeyDeps vg cfg pl tp) :
    AllocMetaSlow.AllocMetaCalleeSpecs cfg vg pl td.deps.Ctx :=
  td.toCore.toAllocMetaCalleeSpecs

-- Helper projections out of `MallocngX86CoreTurnkeyCtx`
private theorem coreCtx_core {pl : LinkPlacement} {tp auxvPtr randPtr : BitVec 64}
    {auxvPairs : List (BitVec 64 × BitVec 64)} {rand16 : List (BitVec 8)}
    {secureByte : BitVec 8} {depsCtx : X86.SepProp} :
    MallocngX86CoreTurnkeyCtx pl tp auxvPtr randPtr auxvPairs rand16 secureByte depsCtx ⊢
      MallocngX86CoreLoadedAtoms pl :=
  X86.sepConj_elim_left _ _

private theorem coreCtx_rodata {pl : LinkPlacement} {tp auxvPtr randPtr : BitVec 64}
    {auxvPairs : List (BitVec 64 × BitVec 64)} {rand16 : List (BitVec 8)}
    {secureByte : BitVec 8} {depsCtx : X86.SepProp} :
    MallocngX86CoreTurnkeyCtx pl tp auxvPtr randPtr auxvPairs rand16 secureByte depsCtx ⊢
      MallocngX86RodataLoadedAtoms pl :=
  X86.Entails.trans (X86.sepConj_elim_right _ _) (X86.sepConj_elim_left _ _)

private theorem coreCtx_libcAuxv {pl : LinkPlacement} {tp auxvPtr randPtr : BitVec 64}
    {auxvPairs : List (BitVec 64 × BitVec 64)} {rand16 : List (BitVec 8)}
    {secureByte : BitVec 8} {depsCtx : X86.SepProp} :
    MallocngX86CoreTurnkeyCtx pl tp auxvPtr randPtr auxvPairs rand16 secureByte depsCtx ⊢
      MallocngX86LibcAuxvCtx (pl.symAddr "__libc") auxvPtr auxvPairs randPtr rand16 secureByte :=
  X86.Entails.trans (X86.sepConj_elim_right _ _)
    (X86.Entails.trans (X86.sepConj_elim_right _ _) (X86.sepConj_elim_left _ _))

private theorem coreCtx_mt0 {pl : LinkPlacement} {tp auxvPtr randPtr : BitVec 64}
    {auxvPairs : List (BitVec 64 × BitVec 64)} {rand16 : List (BitVec 8)}
    {secureByte : BitVec 8} {depsCtx : X86.SepProp} :
    MallocngX86CoreTurnkeyCtx pl tp auxvPtr randPtr auxvPairs rand16 secureByte depsCtx ⊢
      X86.ptsTo (pl.symAddr "__libc" + 3#64) .discarded [0#8] :=
  X86.Entails.trans coreCtx_libcAuxv
    (X86.Entails.trans (X86.sepConj_elim_left _ _)
      (X86.Entails.trans (X86.sepConj_elim_right _ _) (X86.sepConj_elim_left _ _)))

private theorem coreCtx_tls {pl : LinkPlacement} {tp auxvPtr randPtr : BitVec 64}
    {auxvPairs : List (BitVec 64 × BitVec 64)} {rand16 : List (BitVec 8)}
    {secureByte : BitVec 8} {depsCtx : X86.SepProp} :
    MallocngX86CoreTurnkeyCtx pl tp auxvPtr randPtr auxvPairs rand16 secureByte depsCtx ⊢
      tlsRes (some tp) :=
  X86.Entails.trans (X86.sepConj_elim_right _ _)
    (X86.Entails.trans (X86.sepConj_elim_right _ _)
      (X86.Entails.trans (X86.sepConj_elim_right _ _) (X86.sepConj_elim_left _ _)))

private theorem coreCtx_deps {pl : LinkPlacement} {tp auxvPtr randPtr : BitVec 64}
    {auxvPairs : List (BitVec 64 × BitVec 64)} {rand16 : List (BitVec 8)}
    {secureByte : BitVec 8} {depsCtx : X86.SepProp} :
    MallocngX86CoreTurnkeyCtx pl tp auxvPtr randPtr auxvPairs rand16 secureByte depsCtx ⊢
      depsCtx :=
  X86.Entails.trans (X86.sepConj_elim_right _ _)
    (X86.Entails.trans (X86.sepConj_elim_right _ _)
      (X86.Entails.trans (X86.sepConj_elim_right _ _) (X86.sepConj_elim_right _ _)))

private theorem core_code_mallocImpl {pl : LinkPlacement} :
    MallocngX86CoreLoadedAtoms pl ⊢ CodeAtomLoaded mallocng_malloc_libc_malloc_implAtom pl :=
  X86.Entails.trans (X86.sepConj_elim_right _ _) (X86.sepConj_elim_left _ _)

private theorem core_code_allocMeta {pl : LinkPlacement} :
    MallocngX86CoreLoadedAtoms pl ⊢ CodeAtomLoaded malloc_alloc_metaAtom pl :=
  X86.Entails.trans (X86.sepConj_elim_right _ _)
    (X86.Entails.trans (X86.sepConj_elim_right _ _) (X86.sepConj_elim_left _ _))

private theorem core_code_allocSlot {pl : LinkPlacement} :
    MallocngX86CoreLoadedAtoms pl ⊢ CodeAtomLoaded alloc_slotAtom pl :=
  X86.Entails.trans (X86.sepConj_elim_right _ _)
    (X86.Entails.trans (X86.sepConj_elim_right _ _)
      (X86.Entails.trans (X86.sepConj_elim_right _ _) (X86.sepConj_elim_left _ _)))

private theorem core_code_libcFree {pl : LinkPlacement} :
    MallocngX86CoreLoadedAtoms pl ⊢ CodeAtomLoaded libc_freeAtom pl :=
  X86.Entails.trans (X86.sepConj_elim_right _ _)
    (X86.Entails.trans (X86.sepConj_elim_right _ _)
      (X86.Entails.trans (X86.sepConj_elim_right _ _)
        (X86.Entails.trans (X86.sepConj_elim_right _ _)
          (X86.Entails.trans (X86.sepConj_elim_right _ _) (X86.sepConj_elim_left _ _)))))

private theorem core_code_ntf {pl : LinkPlacement} :
    MallocngX86CoreLoadedAtoms pl ⊢ CodeAtomLoaded nontrivial_freeAtom pl :=
  X86.Entails.trans (X86.sepConj_elim_right _ _)
    (X86.Entails.trans (X86.sepConj_elim_right _ _)
      (X86.Entails.trans (X86.sepConj_elim_right _ _)
        (X86.Entails.trans (X86.sepConj_elim_right _ _)
          (X86.Entails.trans (X86.sepConj_elim_right _ _)
            (X86.Entails.trans (X86.sepConj_elim_right _ _) (X86.sepConj_elim_left _ _))))))

private theorem core_code_libcRealloc {pl : LinkPlacement} :
    MallocngX86CoreLoadedAtoms pl ⊢ CodeAtomLoaded libc_reallocAtom pl :=
  X86.Entails.trans (X86.sepConj_elim_right _ _)
    (X86.Entails.trans (X86.sepConj_elim_right _ _)
      (X86.Entails.trans (X86.sepConj_elim_right _ _)
        (X86.Entails.trans (X86.sepConj_elim_right _ _)
          (X86.Entails.trans (X86.sepConj_elim_right _ _)
            (X86.Entails.trans (X86.sepConj_elim_right _ _)
              (X86.Entails.trans (X86.sepConj_elim_right _ _) (X86.sepConj_elim_right _ _)))))))

private theorem rodata_sc {pl : LinkPlacement} :
    MallocngX86RodataLoadedAtoms pl ⊢ RODataAtomLoaded malloc_size_classesAtom pl :=
  X86.sepConj_elim_left _ _

private theorem rodata_db3108 {pl : LinkPlacement} :
    MallocngX86RodataLoadedAtoms pl ⊢ RODataAtomLoaded debruijn32_3108Atom pl :=
  X86.Entails.trans (X86.sepConj_elim_right _ _) (X86.sepConj_elim_left _ _)

private theorem rodata_db3475 {pl : LinkPlacement} :
    MallocngX86RodataLoadedAtoms pl ⊢ RODataAtomLoaded debruijn32_3475Atom pl :=
  X86.Entails.trans (X86.sepConj_elim_right _ _)
    (X86.Entails.trans (X86.sepConj_elim_right _ _) (X86.sepConj_elim_left _ _))

private theorem rodata_medTab {pl : LinkPlacement} :
    MallocngX86RodataLoadedAtoms pl ⊢ RODataAtomLoaded med_cnt_tabAtom pl :=
  X86.Entails.trans (X86.sepConj_elim_right _ _)
    (X86.Entails.trans (X86.sepConj_elim_right _ _)
      (X86.Entails.trans (X86.sepConj_elim_right _ _) (X86.sepConj_elim_left _ _)))

private theorem rodata_smallTab {pl : LinkPlacement} :
    MallocngX86RodataLoadedAtoms pl ⊢ RODataAtomLoaded small_cnt_tabAtom pl :=
  X86.Entails.trans (X86.sepConj_elim_right _ _)
    (X86.Entails.trans (X86.sepConj_elim_right _ _)
      (X86.Entails.trans (X86.sepConj_elim_right _ _) (X86.sepConj_elim_right _ _)))

-- Helper projections out of `MallocngX86TurnkeyCtx`
private theorem ctx_loaded {pl : LinkPlacement} {tp auxvPtr randPtr : BitVec 64}
    {auxvPairs : List (BitVec 64 × BitVec 64)} {rand16 : List (BitVec 8)}
    {secureByte : BitVec 8} {depsCtx : X86.SepProp} :
    MallocngX86TurnkeyCtx pl tp auxvPtr randPtr auxvPairs rand16 secureByte depsCtx ⊢
      MallocngX86LoadedAtoms pl :=
  X86.sepConj_elim_left _ _

private theorem ctx_weakAllzerop {pl : LinkPlacement} {tp auxvPtr randPtr : BitVec 64}
    {auxvPairs : List (BitVec 64 × BitVec 64)} {rand16 : List (BitVec 8)}
    {secureByte : BitVec 8} {depsCtx : X86.SepProp} :
    MallocngX86TurnkeyCtx pl tp auxvPtr randPtr auxvPairs rand16 secureByte depsCtx ⊢
      CodeAtomLoaded mallocng_calloc_malloc_allzeropAtom pl :=
  X86.Entails.trans (X86.sepConj_elim_right _ _) (X86.sepConj_elim_left _ _)

private theorem ctx_replaced {pl : LinkPlacement} {tp auxvPtr randPtr : BitVec 64}
    {auxvPairs : List (BitVec 64 × BitVec 64)} {rand16 : List (BitVec 8)}
    {secureByte : BitVec 8} {depsCtx : X86.SepProp} :
    MallocngX86TurnkeyCtx pl tp auxvPtr randPtr auxvPairs rand16 secureByte depsCtx ⊢
      X86.ptsToU32 (pl.symAddr "__malloc_replaced") .discarded 0#32 :=
  X86.Entails.trans (X86.sepConj_elim_right _ _)
    (X86.Entails.trans (X86.sepConj_elim_right _ _) (X86.sepConj_elim_left _ _))

private theorem ctx_libcAuxv {pl : LinkPlacement} {tp auxvPtr randPtr : BitVec 64}
    {auxvPairs : List (BitVec 64 × BitVec 64)} {rand16 : List (BitVec 8)}
    {secureByte : BitVec 8} {depsCtx : X86.SepProp} :
    MallocngX86TurnkeyCtx pl tp auxvPtr randPtr auxvPairs rand16 secureByte depsCtx ⊢
      MallocngX86LibcAuxvCtx (pl.symAddr "__libc") auxvPtr auxvPairs randPtr rand16 secureByte :=
  X86.Entails.trans (X86.sepConj_elim_right _ _)
    (X86.Entails.trans (X86.sepConj_elim_right _ _)
      (X86.Entails.trans (X86.sepConj_elim_right _ _) (X86.sepConj_elim_left _ _)))

private theorem ctx_mt0 {pl : LinkPlacement} {tp auxvPtr randPtr : BitVec 64}
    {auxvPairs : List (BitVec 64 × BitVec 64)} {rand16 : List (BitVec 8)}
    {secureByte : BitVec 8} {depsCtx : X86.SepProp} :
    MallocngX86TurnkeyCtx pl tp auxvPtr randPtr auxvPairs rand16 secureByte depsCtx ⊢
      X86.ptsTo (pl.symAddr "__libc" + 3#64) .discarded [0#8] :=
  X86.Entails.trans ctx_libcAuxv
    (X86.Entails.trans (X86.sepConj_elim_left _ _)
      (X86.Entails.trans (X86.sepConj_elim_right _ _) (X86.sepConj_elim_left _ _)))

private theorem ctx_tls {pl : LinkPlacement} {tp auxvPtr randPtr : BitVec 64}
    {auxvPairs : List (BitVec 64 × BitVec 64)} {rand16 : List (BitVec 8)}
    {secureByte : BitVec 8} {depsCtx : X86.SepProp} :
    MallocngX86TurnkeyCtx pl tp auxvPtr randPtr auxvPairs rand16 secureByte depsCtx ⊢
      tlsRes (some tp) :=
  X86.Entails.trans (X86.sepConj_elim_right _ _)
    (X86.Entails.trans (X86.sepConj_elim_right _ _)
      (X86.Entails.trans (X86.sepConj_elim_right _ _)
        (X86.Entails.trans (X86.sepConj_elim_right _ _) (X86.sepConj_elim_left _ _))))

private theorem ctx_deps {pl : LinkPlacement} {tp auxvPtr randPtr : BitVec 64}
    {auxvPairs : List (BitVec 64 × BitVec 64)} {rand16 : List (BitVec 8)}
    {secureByte : BitVec 8} {depsCtx : X86.SepProp} :
    MallocngX86TurnkeyCtx pl tp auxvPtr randPtr auxvPairs rand16 secureByte depsCtx ⊢
      depsCtx :=
  X86.Entails.trans (X86.sepConj_elim_right _ _)
    (X86.Entails.trans (X86.sepConj_elim_right _ _)
      (X86.Entails.trans (X86.sepConj_elim_right _ _)
        (X86.Entails.trans (X86.sepConj_elim_right _ _) (X86.sepConj_elim_right _ _))))

private theorem loaded_core {pl : LinkPlacement} :
    MallocngX86LoadedAtoms pl ⊢ MallocngX86CoreLoadedAtoms pl :=
  X86.sepConj_elim_left _ _

private theorem loaded_rodata {pl : LinkPlacement} :
    MallocngX86LoadedAtoms pl ⊢ MallocngX86RodataLoadedAtoms pl :=
  X86.Entails.trans (X86.sepConj_elim_right _ _)
    (X86.Entails.trans (X86.sepConj_elim_right _ _)
      (X86.Entails.trans (X86.sepConj_elim_right _ _)
        (X86.Entails.trans (X86.sepConj_elim_right _ _)
          (X86.Entails.trans (X86.sepConj_elim_right _ _)
            (X86.Entails.trans (X86.sepConj_elim_right _ _)
              (X86.Entails.trans (X86.sepConj_elim_right _ _) (X86.sepConj_elim_right _ _)))))))

private theorem loaded_code_mallocImpl {pl : LinkPlacement} :
    MallocngX86LoadedAtoms pl ⊢ CodeAtomLoaded mallocng_malloc_libc_malloc_implAtom pl :=
  X86.Entails.trans loaded_core
    (X86.Entails.trans (X86.sepConj_elim_right _ _) (X86.sepConj_elim_left _ _))

private theorem loaded_code_allocMeta {pl : LinkPlacement} :
    MallocngX86LoadedAtoms pl ⊢ CodeAtomLoaded malloc_alloc_metaAtom pl :=
  X86.Entails.trans loaded_core
    (X86.Entails.trans (X86.sepConj_elim_right _ _)
      (X86.Entails.trans (X86.sepConj_elim_right _ _) (X86.sepConj_elim_left _ _)))

private theorem loaded_code_allocSlot {pl : LinkPlacement} :
    MallocngX86LoadedAtoms pl ⊢ CodeAtomLoaded alloc_slotAtom pl :=
  X86.Entails.trans loaded_core
    (X86.Entails.trans (X86.sepConj_elim_right _ _)
      (X86.Entails.trans (X86.sepConj_elim_right _ _)
        (X86.Entails.trans (X86.sepConj_elim_right _ _) (X86.sepConj_elim_left _ _))))

private theorem loaded_code_libcFree {pl : LinkPlacement} :
    MallocngX86LoadedAtoms pl ⊢ CodeAtomLoaded libc_freeAtom pl :=
  X86.Entails.trans loaded_core
    (X86.Entails.trans (X86.sepConj_elim_right _ _)
      (X86.Entails.trans (X86.sepConj_elim_right _ _)
        (X86.Entails.trans (X86.sepConj_elim_right _ _)
          (X86.Entails.trans (X86.sepConj_elim_right _ _)
            (X86.Entails.trans (X86.sepConj_elim_right _ _) (X86.sepConj_elim_left _ _))))))

private theorem loaded_code_ntf {pl : LinkPlacement} :
    MallocngX86LoadedAtoms pl ⊢ CodeAtomLoaded nontrivial_freeAtom pl :=
  X86.Entails.trans loaded_core
    (X86.Entails.trans (X86.sepConj_elim_right _ _)
      (X86.Entails.trans (X86.sepConj_elim_right _ _)
        (X86.Entails.trans (X86.sepConj_elim_right _ _)
          (X86.Entails.trans (X86.sepConj_elim_right _ _)
            (X86.Entails.trans (X86.sepConj_elim_right _ _)
              (X86.Entails.trans (X86.sepConj_elim_right _ _) (X86.sepConj_elim_left _ _)))))))

private theorem loaded_code_libcRealloc {pl : LinkPlacement} :
    MallocngX86LoadedAtoms pl ⊢ CodeAtomLoaded libc_reallocAtom pl :=
  X86.Entails.trans loaded_core
    (X86.Entails.trans (X86.sepConj_elim_right _ _)
      (X86.Entails.trans (X86.sepConj_elim_right _ _)
        (X86.Entails.trans (X86.sepConj_elim_right _ _)
          (X86.Entails.trans (X86.sepConj_elim_right _ _)
            (X86.Entails.trans (X86.sepConj_elim_right _ _)
              (X86.Entails.trans (X86.sepConj_elim_right _ _)
                (X86.Entails.trans (X86.sepConj_elim_right _ _) (X86.sepConj_elim_right _ _))))))))

private theorem loaded_code_alignedAlloc {pl : LinkPlacement} :
    MallocngX86LoadedAtoms pl ⊢ CodeAtomLoaded aligned_allocAtom pl :=
  X86.Entails.trans (X86.sepConj_elim_right _ _)
    (X86.Entails.trans (X86.sepConj_elim_right _ _)
      (X86.Entails.trans (X86.sepConj_elim_right _ _)
        (X86.Entails.trans (X86.sepConj_elim_right _ _) (X86.sepConj_elim_left _ _))))

private theorem loaded_code_usableSize {pl : LinkPlacement} :
    MallocngX86LoadedAtoms pl ⊢ CodeAtomLoaded malloc_usable_sizeAtom pl :=
  X86.Entails.trans (X86.sepConj_elim_right _ _)
    (X86.Entails.trans (X86.sepConj_elim_right _ _)
      (X86.Entails.trans (X86.sepConj_elim_right _ _)
        (X86.Entails.trans (X86.sepConj_elim_right _ _)
          (X86.Entails.trans (X86.sepConj_elim_right _ _)
            (X86.Entails.trans (X86.sepConj_elim_right _ _) (X86.sepConj_elim_left _ _))))))

private theorem loaded_rodata_sc {pl : LinkPlacement} :
    MallocngX86LoadedAtoms pl ⊢ RODataAtomLoaded malloc_size_classesAtom pl :=
  X86.Entails.trans loaded_rodata (X86.sepConj_elim_left _ _)

private theorem loaded_rodata_db3108 {pl : LinkPlacement} :
    MallocngX86LoadedAtoms pl ⊢ RODataAtomLoaded debruijn32_3108Atom pl :=
  X86.Entails.trans loaded_rodata
    (X86.Entails.trans (X86.sepConj_elim_right _ _) (X86.sepConj_elim_left _ _))

private theorem loaded_rodata_db3475 {pl : LinkPlacement} :
    MallocngX86LoadedAtoms pl ⊢ RODataAtomLoaded debruijn32_3475Atom pl :=
  X86.Entails.trans loaded_rodata
    (X86.Entails.trans (X86.sepConj_elim_right _ _)
      (X86.Entails.trans (X86.sepConj_elim_right _ _) (X86.sepConj_elim_left _ _)))

private theorem loaded_rodata_medTab {pl : LinkPlacement} :
    MallocngX86LoadedAtoms pl ⊢ RODataAtomLoaded med_cnt_tabAtom pl :=
  X86.Entails.trans loaded_rodata
    (X86.Entails.trans (X86.sepConj_elim_right _ _)
      (X86.Entails.trans (X86.sepConj_elim_right _ _)
        (X86.Entails.trans (X86.sepConj_elim_right _ _) (X86.sepConj_elim_left _ _))))

private theorem loaded_rodata_smallTab {pl : LinkPlacement} :
    MallocngX86LoadedAtoms pl ⊢ RODataAtomLoaded small_cnt_tabAtom pl :=
  X86.Entails.trans loaded_rodata
    (X86.Entails.trans (X86.sepConj_elim_right _ _)
      (X86.Entails.trans (X86.sepConj_elim_right _ _)
        (X86.Entails.trans (X86.sepConj_elim_right _ _) (X86.sepConj_elim_right _ _))))

/-! ## 5. Closed Core `FnSpecAt` Theorems Over `(MallocngX86Heap, MallocngX86Block)` -/

/-- Closed `malloc_usable_size(ptr)` (`ptr ≠ 0`) over `(MallocngX86Heap, MallocngX86Block)`:
    requires zero `alloc_slot` obligation. -/
public theorem malloc_usable_size_closed_fnSpecAt {runCfg : X86.RunCfg}
    {vg : VaGranularity} {pl : LinkPlacement} {tp : BitVec 64}
    {ghost : X86GhostNatMapOps} {γ : ghost.GName}
    {ctx : X86.SepProp} [X86.SepPersistent ctx]
    {ptr : BitVec 64} {req physAvail slotsAvail stackNeed : Nat}
    (hNoExt : ∀ pc, runCfg.prog.externAt? pc = none)
    (hPl : MallocngX86Placement pl)
    (hCode : ctx ⊢ CodeAtomLoaded malloc_usable_sizeAtom pl)
    (hRodata : ctx ⊢ RODataAtomLoaded malloc_size_classesAtom pl)
    (hCtxDef : pl.isUndefWeakTarget (.sym "__malloc_context" false) = false)
    (hScDef : pl.isUndefWeakTarget (.sym "__malloc_size_classes" false) = false) :
    FnSpecAt runCfg (pl.atomAddr malloc_usable_sizeAtomId) ctx
      (mallocUsableSizeFnSpec (MallocngX86Heap ghost vg pl tp γ)
        (MallocngX86Block ghost γ) ptr req physAvail slotsAvail stackNeed) := by
  intro rb retAddr cap hsp hdf hcap
  dsimp only [mallocUsableSizeFnSpec]
  cases hArgs : readCallConvArgs sysv6Cc rb with
  | nil =>
    exact reaches_fnSpec_false
  | cons a0 rest =>
    cases a0 with
    | int w0 p =>
      cases w0 with
      | w64 =>
        dsimp only [MallocngX86Block, MallocngX86Heap]
        refine X86.Reaches.mono_pre (by sep_perm :
          _ ⊢ (⌜p = ptr ∧ ptr ≠ 0#64⌝ ∗
               (∃ₛ aid info,
                 ⌜ptr ≠ 0#64 ∧ ptr.toNat % 16 = 0 ∧
                   ptr.toNat + req ≤ X86_USER_VA_LIMIT.toNat ∧ ptr.toNat + req ≤ 2 ^ 64 ∧
                   info.ptr = ptr ∧ info.reqSize = req⌝ ∗
                 ghost.frag γ aid .full (Pure.encodeBlockInfo info)) ∗
               (∃ₛ st pe se ret,
                 ghost.auth γ st.allocTable ∗
                 sepList (fun k => ghost.frag γ k .full []) ret ∗
                 MallocngHeapInv x86VmResources vg pl (physAvail + pe) (slotsAvail + se) st ∗
                 AllocatorExtraInv (physAvail + pe) st ∗ ErrnoOwn tp) ∗
               (ctx ∗ tlsRes none ∗ x86V4Arch.ditInv .erased ∗
                X86.regsOwn rb ∗ X86.retSlot (rb.readReg64 .rsp) retAddr ∗
                X86.stackBytes (rb.readReg64 .rsp) cap))) ?_
        refine X86.Reaches.pure_left fun ⟨hpEq, hPtrNe0⟩ => ?_
        rw [X86.sepExists_sepConj_left]
        refine X86.Reaches.exists_left fun aid => ?_
        rw [X86.sepExists_sepConj_left]
        refine X86.Reaches.exists_left fun info => ?_
        rw [X86.sepConj_assoc]
        refine X86.Reaches.pure_left fun ⟨_, hMod16, hVa, h64, hInfoPtr, hInfoReq⟩ => ?_
        refine X86.Reaches.mono_pre (by sep_perm :
          _ ⊢ ((∃ₛ st pe se ret,
                 ghost.auth γ st.allocTable ∗
                 sepList (fun k => ghost.frag γ k .full []) ret ∗
                 MallocngHeapInv x86VmResources vg pl (physAvail + pe) (slotsAvail + se) st ∗
                 AllocatorExtraInv (physAvail + pe) st ∗ ErrnoOwn tp) ∗
               (ghost.frag γ aid .full (Pure.encodeBlockInfo info) ∗
                ctx ∗ tlsRes none ∗ x86V4Arch.ditInv .erased ∗
                X86.regsOwn rb ∗ X86.retSlot (rb.readReg64 .rsp) retAddr ∗
                X86.stackBytes (rb.readReg64 .rsp) cap))) ?_
        rw [X86.sepExists_sepConj_left]
        refine X86.Reaches.exists_left fun st => ?_
        rw [X86.sepExists_sepConj_left]
        refine X86.Reaches.exists_left fun pe => ?_
        rw [X86.sepExists_sepConj_left]
        refine X86.Reaches.exists_left fun se => ?_
        rw [X86.sepExists_sepConj_left]
        refine X86.Reaches.exists_left fun ret => ?_
        -- Extract `Pure.MallocngStateInv st` and `st.allocTable aid = some (encodeBlockInfo info)`
        have hInvOpen : MallocngHeapInv x86VmResources vg pl (physAvail + pe) (slotsAvail + se) st ⊢
            (⌜Pure.MallocngStateInv st ∧ X86VaBounds st⌝ ∗
             MallocngHeapInv x86VmResources vg pl (physAvail + pe) (slotsAvail + se) st) := by
          unfold MallocngHeapInv
          refine X86.pure_sepConj_elim_left fun h =>
            X86.pure_sepConj_intro_left h (X86.pure_sepConj_intro_left h X86.Entails.rfl)
        have hLk : (ghost.auth γ st.allocTable ∗ ghost.frag γ aid .full (Pure.encodeBlockInfo info)) ⊢
            (⌜st.allocTable aid = some (Pure.encodeBlockInfo info)⌝ ∗
             ghost.auth γ st.allocTable ∗ ghost.frag γ aid .full (Pure.encodeBlockInfo info)) := by
          have h := X86.extract_pers (ghost.lookup (γ := γ) (m := st.allocTable) (k := aid)
            (dq := .full) (bs := Pure.encodeBlockInfo info))
          exact X86.Entails.trans h (by sep_perm)
        refine X86.Reaches.mono_pre (P' :=
          ⌜Pure.MallocngStateInv st ∧ X86VaBounds st⌝ ∗
          ⌜st.allocTable aid = some (Pure.encodeBlockInfo info)⌝ ∗
          (ctx ∗ tlsRes none ∗ x86V4Arch.ditInv .erased ∗
           X86.regsOwn rb ∗ X86.retSlot (rb.readReg64 .rsp) retAddr ∗
           X86.stackBytes (rb.readReg64 .rsp) cap ∗
           MallocngHeapInv x86VmResources vg pl (physAvail + pe) (slotsAvail + se) st) ∗
          (ghost.auth γ st.allocTable ∗
           ghost.frag γ aid .full (Pure.encodeBlockInfo info) ∗
           sepList (fun k => ghost.frag γ k .full []) ret ∗
           AllocatorExtraInv (physAvail + pe) st ∗ ErrnoOwn tp)) ?_ ?_
        · refine X86.Entails.trans (by sep_perm :
            _ ⊢ (MallocngHeapInv x86VmResources vg pl (physAvail + pe) (slotsAvail + se) st ∗
                 (ghost.auth γ st.allocTable ∗ ghost.frag γ aid .full (Pure.encodeBlockInfo info)) ∗
                 (sepList (fun k => ghost.frag γ k .full []) ret ∗
                  AllocatorExtraInv (physAvail + pe) st ∗ ErrnoOwn tp ∗
                  ctx ∗ tlsRes none ∗ x86V4Arch.ditInv .erased ∗
                  X86.regsOwn rb ∗ X86.retSlot (rb.readReg64 .rsp) retAddr ∗
                  X86.stackBytes (rb.readReg64 .rsp) cap))) ?_
          refine X86.Entails.trans (X86.sepConj_mono hInvOpen (X86.sepConj_mono_left _ hLk)) ?_
          sep_perm
        refine X86.Reaches.pure_left fun ⟨hInv, _⟩ => X86.Reaches.pure_left fun hTbl => ?_
        have hPtrPos : 0 < ptr.toNat := Classical.byContradiction fun h0 =>
          hPtrNe0 (BitVec.eq_of_toNat_eq (by change ptr.toNat = (0#64).toNat; simp; omega))
        have hReqLt64 : info.reqSize < 2 ^ 64 := by omega
        obtain ⟨gPos, idx, hgPos, hidx, offUnits, _, hSl, hInfoPtrEq, _⟩ :=
          Pure.lookupUserAlloc hInv hReqLt64 hTbl
        rw [hInfoReq] at hSl
        have hPEq : p = (st.groups[gPos]'hgPos).slotAddr idx + BitVec.ofNat 64 (Pure.UNIT * offUnits) := by
          rw [hpEq, ← hInfoPtr, hInfoPtrEq]; rfl
        have hOpen := malloc_usable_size_open_fnSpecAt (runCfg := runCfg) (vm := x86VmResources)
          (vg := vg) (pl := pl) (ctx := ctx) (physAvail := physAvail + pe)
          (slotsAvail := slotsAvail + se) (st := st) (gPos := gPos) (idx := idx)
          (aid := aid) (req := req) (offUnits := offUnits)
          hgPos hNoExt hPl hCode hRodata hCtxDef hScDef
        have hCall := X86.Reaches.frame
          (ghost.auth γ st.allocTable ∗
           ghost.frag γ aid .full (Pure.encodeBlockInfo info) ∗
           sepList (fun k => ghost.frag γ k .full []) ret ∗
           AllocatorExtraInv (physAvail + pe) st ∗ ErrnoOwn tp)
          (hOpen rb retAddr cap hsp hdf (Nat.zero_le cap))
        refine X86.Reaches.conseq ?_ (fun pc' => ?_) hCall
        · dsimp only [usableSizeOpenFnSpec]
          rw [hArgs]
          refine X86.sepConj_mono_left _ ?_
          refine X86.sepConj_mono_right _ (X86.sepConj_mono_right _ (X86.sepConj_mono_right _
            (X86.sepConj_mono_right _ (X86.sepConj_mono_right _ (X86.sepConj_mono_right _ ?_)))))
          exact X86.pure_sepConj_intro_left ⟨hPEq, hidx, hSl⟩ X86.Entails.rfl
        · dsimp only [usableSizeOpenFnSpec]
          rw [X86.sepConj_comm _ (ghost.auth _ _ ∗ _), ← X86.sepConj_assoc,
              X86.sepConj_comm _ (⌜pc' = retAddr⌝), X86.sepConj_assoc]
          refine X86.sepConj_mono_right _ ?_
          rw [X86.sepConj_comm _ (∃ₛ rb', _), X86.sepExists_sepConj_left]
          refine X86.sepExists_mono fun rb' => ?_
          cases hRets : readCallConvRets sysv6Cc rb' with
          | nil =>
            exact X86.Entails.trans (X86.sepConj_elim_left _ _)
              (entails_post_pure_false (by simp))
          | cons r0 rs =>
            cases rs with
            | cons _ _ =>
              exact X86.Entails.trans (X86.sepConj_elim_left _ _)
                (entails_post_pure_false (by simp))
            | nil =>
              cases r0 with
              | int wr u =>
                cases wr with
                | w64 =>
                  refine X86.Entails.trans (by sep_perm :
                    _ ⊢ (⌜[Val.int .w64 u] = [Val.int .w64 (BitVec.ofNat 64 req)]⌝ ∗
                         (⌜SysvPreserved sysv6Cc rb rb'⌝ ∗
                          X86.regsOwn rb' ∗ X86.retSlot (rb.readReg64 .rsp) retAddr ∗
                          X86.stackBytes (rb.readReg64 .rsp) cap ∗
                          (ghost.frag γ aid .full (Pure.encodeBlockInfo info) ∗
                           ghost.auth γ st.allocTable ∗
                           sepList (fun k => ghost.frag γ k .full []) ret ∗
                           MallocngHeapInv x86VmResources vg pl (physAvail + pe) (slotsAvail + se) st ∗
                           AllocatorExtraInv (physAvail + pe) st ∗ ErrnoOwn tp)))) ?_
                  refine X86.pure_sepConj_elim_left fun huList => ?_
                  have hu : u = BitVec.ofNat 64 req := by simpa using huList
                  have hReqLt : req < 2 ^ 64 := by rw [← hInfoReq]; exact hReqLt64
                  have huNat : u.toNat = req := by
                    rw [hu, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hReqLt]
                  refine X86.sepConj_mono_right _ (X86.sepConj_mono_right _
                    (X86.sepConj_mono_right _ (X86.sepConj_mono_right _ ?_)))
                  refine X86.pure_sepConj_intro_left ⟨by omega, huNat⟩ ?_
                  refine X86.sepConj_mono ?_ ?_
                  · refine X86.Entails.trans ?_ (X86.sepExists_intro _ aid)
                    refine X86.Entails.trans ?_ (X86.sepExists_intro _ info)
                    exact X86.pure_sepConj_intro_left
                      ⟨hPtrNe0, hMod16, hVa, h64, hInfoPtr, hInfoReq⟩ X86.Entails.rfl
                  · refine X86.Entails.trans ?_ (X86.sepExists_intro _ st)
                    refine X86.Entails.trans ?_ (X86.sepExists_intro _ pe)
                    refine X86.Entails.trans ?_ (X86.sepExists_intro _ se)
                    refine X86.Entails.trans ?_ (X86.sepExists_intro _ ret)
                    exact X86.Entails.rfl
                | w8 | w16 | w32 =>
                  exact X86.Entails.trans (X86.sepConj_elim_left _ _)
                    (entails_post_pure_false (by simp))
              | _ =>
                exact X86.Entails.trans (X86.sepConj_elim_left _ _)
                  (entails_post_pure_false (by simp))
      | w8 | w16 | w32 =>
        exact reaches_fnSpec_false
    | _ =>
      exact reaches_fnSpec_false

/-- Closed `__libc_free(ptr)` (`ptr ≠ 0`) over `(MallocngX86Heap, MallocngX86Block)`:
    100% concrete over `FreeImpl` + `NontrivialFree` (requires zero `alloc_slot` obligation). -/
public theorem libc_free_closed_heap_fnSpecAt {runCfg : X86.RunCfg}
    {vg : VaGranularity} {pl : LinkPlacement} {tp : BitVec 64}
    {ghost : X86GhostNatMapOps} {γ : ghost.GName}
    {ctx : X86.SepProp} [X86.SepPersistent ctx]
    {ptr : BitVec 64} {req physAvail slotsAvail calleeStack : Nat}
    (hSn : 784 ≤ calleeStack)
    (hNoExt : ∀ pc, runCfg.prog.externAt? pc = none)
    (hPl : MallocngX86Placement pl)
    (hTls : ctx ⊢ tlsRes (some tp))
    (hCodeFree : ctx ⊢ CodeAtomLoaded libc_freeAtom pl)
    (hCodeNtf : ctx ⊢ CodeAtomLoaded nontrivial_freeAtom pl)
    (hRodata : ctx ⊢ RODataAtomLoaded malloc_size_classesAtom pl)
    (hMt : ctx ⊢ X86.ptsTo (pl.symAddr "__libc" + 3#64) .discarded [0#8])
    (hCtxDef : pl.isUndefWeakTarget (.sym "__malloc_context" false) = false)
    (hScDef : pl.isUndefWeakTarget (.sym "__malloc_size_classes" false) = false)
    (hLibcDef : pl.isUndefWeakTarget (.sym "__libc" false) = false)
    (hLockDataDef : pl.isUndefWeakTarget (.sym "__malloc_lock" false) = false)
    (hNtfDef : pl.isUndefWeakTarget (.atom nontrivial_freeAtomId 0) = false)
    (hUnlockDef : pl.isUndefWeakTarget (.sym "__unlock" false) = false)
    (hErrnoDef : pl.isUndefWeakTarget (.sym "___errno_location" false) = false)
    (hMunmapDef : pl.isUndefWeakTarget (.sym "munmap" false) = false)
    (hLockFnDef : pl.isUndefWeakTarget (.sym "__lock" false) = false)
    (hUnlock :
      FnSpecAt runCfg (pl.symAddr "__unlock") ctx
        { unlockNoopFnSpec (pl.atomAddr malloc_lockAtomId) calleeStack with tls := some tp })
    (hErrno :
      FnSpecAt runCfg (pl.symAddr "___errno_location") ctx
        { errnoLocationFnSpec tp with stackNeed := calleeStack, tls := some tp })
    (hMunmap : ∀ (addr : BitVec 64) (len : Nat) (Preg : X86.SepProp),
      X86.MunmapRegion Preg addr (AsmCore.pageAlignUp len) len →
      FnSpecAt runCfg (pl.symAddr "munmap") ctx
        { munmapVmaExactFnSpecAt vg addr len Preg len with stackNeed := calleeStack, tls := some tp }) :
    FnSpecAt runCfg (pl.atomAddr libc_freeAtomId) ctx
      (freeFnSpec (MallocngX86Heap ghost vg pl tp γ) (MallocngX86Block ghost γ)
        ptr req physAvail slotsAvail (calleeStack + 48)) := by
  refine fnSpecAt_drop_tls (tp := tp)
    (s := freeFnSpec (MallocngX86Heap ghost vg pl tp γ) (MallocngX86Block ghost γ)
      ptr req physAvail slotsAvail (calleeStack + 48)) hTls ?_
  intro rb retAddr cap hsp hdf hcap
  dsimp only [freeFnSpec]
  cases hArgs : readCallConvArgs sysv6Cc rb with
  | nil =>
    exact reaches_fnSpec_false
  | cons a0 rest =>
    cases a0 with
    | int w0 p =>
      cases w0 with
      | w64 =>
        dsimp only [MallocngX86Block, MallocngX86Heap]
        refine X86.Reaches.mono_pre (by sep_perm :
          _ ⊢ (⌜p = ptr ∧ ptr ≠ 0#64⌝ ∗
               (∃ₛ aid info,
                 ⌜ptr ≠ 0#64 ∧ ptr.toNat % 16 = 0 ∧
                   ptr.toNat + req ≤ X86_USER_VA_LIMIT.toNat ∧ ptr.toNat + req ≤ 2 ^ 64 ∧
                   info.ptr = ptr ∧ info.reqSize = req⌝ ∗
                 ghost.frag γ aid .full (Pure.encodeBlockInfo info)) ∗
               (∃ₛ st pe se ret,
                 ghost.auth γ st.allocTable ∗
                 sepList (fun k => ghost.frag γ k .full []) ret ∗
                 MallocngHeapInv x86VmResources vg pl (physAvail + pe) (slotsAvail + se) st ∗
                 AllocatorExtraInv (physAvail + pe) st ∗ ErrnoOwn tp) ∗
               (X86.ptsToUninit ptr req ∗
                ctx ∗ tlsRes (some tp) ∗ x86V4Arch.ditInv .erased ∗
                X86.regsOwn rb ∗ X86.retSlot (rb.readReg64 .rsp) retAddr ∗
                X86.stackBytes (rb.readReg64 .rsp) cap))) ?_
        refine X86.Reaches.pure_left fun ⟨hpEq, hPtrNe0⟩ => ?_
        rw [X86.sepExists_sepConj_left]
        refine X86.Reaches.exists_left fun aid => ?_
        rw [X86.sepExists_sepConj_left]
        refine X86.Reaches.exists_left fun info => ?_
        rw [X86.sepConj_assoc]
        refine X86.Reaches.pure_left fun ⟨_, _, _, h64, hInfoPtr, hInfoReq⟩ => ?_
        refine X86.Reaches.mono_pre (by sep_perm :
          _ ⊢ ((∃ₛ st pe se ret,
                 ghost.auth γ st.allocTable ∗
                 sepList (fun k => ghost.frag γ k .full []) ret ∗
                 MallocngHeapInv x86VmResources vg pl (physAvail + pe) (slotsAvail + se) st ∗
                 AllocatorExtraInv (physAvail + pe) st ∗ ErrnoOwn tp) ∗
               (ghost.frag γ aid .full (Pure.encodeBlockInfo info) ∗
                X86.ptsToUninit ptr req ∗
                ctx ∗ tlsRes (some tp) ∗ x86V4Arch.ditInv .erased ∗
                X86.regsOwn rb ∗ X86.retSlot (rb.readReg64 .rsp) retAddr ∗
                X86.stackBytes (rb.readReg64 .rsp) cap))) ?_
        rw [X86.sepExists_sepConj_left]
        refine X86.Reaches.exists_left fun st => ?_
        rw [X86.sepExists_sepConj_left]
        refine X86.Reaches.exists_left fun pe => ?_
        rw [X86.sepExists_sepConj_left]
        refine X86.Reaches.exists_left fun se => ?_
        rw [X86.sepExists_sepConj_left]
        refine X86.Reaches.exists_left fun ret => ?_
        have hInvOpen : MallocngHeapInv x86VmResources vg pl (physAvail + pe) (slotsAvail + se) st ⊢
            (⌜Pure.MallocngStateInv st ∧ X86VaBounds st⌝ ∗
             MallocngHeapInv x86VmResources vg pl (physAvail + pe) (slotsAvail + se) st) := by
          unfold MallocngHeapInv
          refine X86.pure_sepConj_elim_left fun h =>
            X86.pure_sepConj_intro_left h (X86.pure_sepConj_intro_left h X86.Entails.rfl)
        have hLk : (ghost.auth γ st.allocTable ∗ ghost.frag γ aid .full (Pure.encodeBlockInfo info)) ⊢
            (⌜st.allocTable aid = some (Pure.encodeBlockInfo info)⌝ ∗
             ghost.auth γ st.allocTable ∗ ghost.frag γ aid .full (Pure.encodeBlockInfo info)) := by
          have h := X86.extract_pers (ghost.lookup (γ := γ) (m := st.allocTable) (k := aid)
            (dq := .full) (bs := Pure.encodeBlockInfo info))
          exact X86.Entails.trans h (by sep_perm)
        refine X86.Reaches.mono_pre (P' :=
          ⌜Pure.MallocngStateInv st ∧ X86VaBounds st⌝ ∗
          ⌜st.allocTable aid = some (Pure.encodeBlockInfo info)⌝ ∗
          (ctx ∗ tlsRes (some tp) ∗ x86V4Arch.ditInv .erased ∗
           X86.regsOwn rb ∗ X86.retSlot (rb.readReg64 .rsp) retAddr ∗
           X86.stackBytes (rb.readReg64 .rsp) cap ∗
           X86.ptsToUninit p req ∗
           MallocngHeapInv x86VmResources vg pl (physAvail + pe) (slotsAvail + se) st ∗
           ErrnoOwn tp) ∗
          (ghost.auth γ st.allocTable ∗
           ghost.frag γ aid .full (Pure.encodeBlockInfo info) ∗
           sepList (fun k => ghost.frag γ k .full []) ret ∗
           AllocatorExtraInv (physAvail + pe) st)) ?_ ?_
        · rw [hpEq]
          refine X86.Entails.trans (by sep_perm :
            _ ⊢ (MallocngHeapInv x86VmResources vg pl (physAvail + pe) (slotsAvail + se) st ∗
                 (ghost.auth γ st.allocTable ∗ ghost.frag γ aid .full (Pure.encodeBlockInfo info)) ∗
                 (sepList (fun k => ghost.frag γ k .full []) ret ∗
                  AllocatorExtraInv (physAvail + pe) st ∗ ErrnoOwn tp ∗
                  X86.ptsToUninit ptr req ∗
                  ctx ∗ tlsRes (some tp) ∗ x86V4Arch.ditInv .erased ∗
                  X86.regsOwn rb ∗ X86.retSlot (rb.readReg64 .rsp) retAddr ∗
                  X86.stackBytes (rb.readReg64 .rsp) cap))) ?_
          refine X86.Entails.trans (X86.sepConj_mono hInvOpen (X86.sepConj_mono_left _ hLk)) ?_
          sep_perm
        refine X86.Reaches.pure_left fun ⟨hInv, _⟩ => X86.Reaches.pure_left fun hTbl => ?_
        have hPtrPos : 0 < ptr.toNat := Classical.byContradiction fun h0 =>
          hPtrNe0 (BitVec.eq_of_toNat_eq (by change ptr.toNat = (0#64).toNat; simp; omega))
        have hReqLt64 : info.reqSize < 2 ^ 64 := by omega
        obtain ⟨gPos, idx, hgPos, hidx, offUnits, _, hSl, hInfoPtrEq, _⟩ :=
          Pure.lookupUserAlloc hInv hReqLt64 hTbl
        rw [hInfoReq] at hSl
        have hPEq : p = (st.groups[gPos]'hgPos).slotAddr idx + BitVec.ofNat 64 (Pure.UNIT * offUnits) := by
          rw [hpEq, ← hInfoPtr, hInfoPtrEq]; rfl
        have hFree := libc_free_closed_fnSpecAt (runCfg := runCfg) (vg := vg) (pl := pl)
          (ctx := ctx) (tp := tp) (physAvail := physAvail + pe) (slotsAvail := slotsAvail + se)
          (calleeStack := calleeStack) (st := st) (gPos := gPos) (idx := idx)
          (aid := aid) (req := req) (offUnits := offUnits) hgPos hSn hNoExt hPl
          hCodeFree hCodeNtf hRodata hMt hCtxDef hScDef hLibcDef hLockDataDef hNtfDef
          hUnlockDef hErrnoDef hMunmapDef hLockFnDef hUnlock hErrno hMunmap
        have hCall := X86.Reaches.frame
          (ghost.auth γ st.allocTable ∗
           ghost.frag γ aid .full (Pure.encodeBlockInfo info) ∗
           sepList (fun k => ghost.frag γ k .full []) ret ∗
           AllocatorExtraInv (physAvail + pe) st)
          (hFree rb retAddr cap hsp hdf hcap)
        refine X86.Reaches.bupd_post (X86.Reaches.conseq ?_ (fun pc' => ?_) hCall)
        · dsimp only [libcFreeOpenFnSpec]
          rw [hArgs]
          refine X86.sepConj_mono_left _ ?_
          refine X86.sepConj_mono_right _ (X86.sepConj_mono_right _ (X86.sepConj_mono_right _
            (X86.sepConj_mono_right _ (X86.sepConj_mono_right _ (X86.sepConj_mono_right _ ?_)))))
          exact X86.pure_sepConj_intro_left ⟨hPEq, hidx, hSl⟩ X86.Entails.rfl
        · dsimp only [libcFreeOpenFnSpec]
          rw [X86.sepConj_comm _ (ghost.auth _ _ ∗ _), ← X86.sepConj_assoc,
              X86.sepConj_comm _ (⌜pc' = retAddr⌝), X86.sepConj_assoc]
          refine X86.Entails.trans ?_ (X86.bupd_frame_l _ _)
          refine X86.sepConj_mono_right _ ?_
          rw [X86.sepConj_comm _ (∃ₛ rb', _), X86.sepExists_sepConj_left]
          refine X86.sepExists_elim fun rb' => ?_
          refine X86.Entails.trans ?_ (X86.bupd_mono (X86.sepExists_intro _ rb'))
          refine bupd_strip4_frame ?_
          rw [X86.sepExists_sepConj_left]
          refine X86.sepExists_elim fun st' => ?_
          rw [X86.sepConj_assoc]
          refine X86.pure_sepConj_elim_left fun ⟨hTbl', hMa', hAv', hAvBrk', hBrk', hSum'⟩ => ?_
          have hExtra' : AllocatorExtraInv (physAvail + pe) st ⊢
              AllocatorExtraInv (physAvail + Pure.freePhysRefund req + pe) st' := by
            unfold AllocatorExtraInv
            rw [hAv', hAvBrk', hMa', hBrk']
            refine X86.sepConj_mono_right _ (X86.pure_elim fun ⟨h1, h2, h3⟩ =>
              X86.pure_intro ⟨by omega, h2, h3⟩)
          have hPhysEq : physAvail + pe + Pure.freePhysRefund req =
              physAvail + Pure.freePhysRefund req + pe := by omega
          rw [hPhysEq]
          have hUpd := ghost.update (γ := γ) (m := st.allocTable) (k := aid)
            (Pure.encodeBlockInfo info) []
          rw [← hTbl'] at hUpd
          refine X86.Entails.trans (by sep_perm :
            _ ⊢ ((ghost.auth γ st.allocTable ∗
                  ghost.frag γ aid .full (Pure.encodeBlockInfo info)) ∗
                 (AllocatorExtraInv (physAvail + pe) st ∗
                  sepList (fun k => ghost.frag γ k .full []) ret ∗
                  MallocngHeapInv x86VmResources vg pl
                    (physAvail + Pure.freePhysRefund req + pe) (slotsAvail + se) st' ∗
                  ErrnoOwn tp))) ?_
          refine X86.Entails.trans
            (X86.sepConj_mono hUpd (X86.sepConj_mono_left _ hExtra')) ?_
          refine X86.Entails.trans (X86.bupd_frame_r _ _) (X86.bupd_mono ?_)
          refine X86.Entails.trans ?_ (X86.sepExists_intro _ st')
          refine X86.Entails.trans ?_ (X86.sepExists_intro _ pe)
          refine X86.Entails.trans ?_ (X86.sepExists_intro _ se)
          refine X86.Entails.trans ?_ (X86.sepExists_intro _ (aid :: ret))
          dsimp only [sepList]
          sep_perm
      | w8 | w16 | w32 =>
        exact reaches_fnSpec_false
    | _ =>
      exact reaches_fnSpec_false

/-- Helper lifting any `mallocOpenResFnSpec` (`MallocImpl` / `AlignedAlloc`) with
    `mallocImplAllocExtraPost` to a closed `mallocFnSpec` over `(MallocngX86Heap, MallocngX86Block)`. -/
private theorem malloc_closed_of_open {runCfg : X86.RunCfg} {addr : BitVec 64}
    {vg : VaGranularity} {pl : LinkPlacement} {tp : BitVec 64}
    {ghost : X86GhostNatMapOps} {γ : ghost.GName}
    {ctx : X86.SepProp} {physAvail slotsAvail stackNeed maxReq : Nat}
    (hOpen : ∀ (st : Pure.MallocngState) (pe se : Nat),
      FnSpecAt runCfg addr ctx
        (mallocOpenResFnSpec x86VmResources vg pl (physAvail + pe) (slotsAvail + se) st
          (AllocatorExtraInv (physAvail + pe) st) (mallocImplAllocExtraPost st) stackNeed maxReq)) :
    FnSpecAt runCfg addr ctx
      (mallocFnSpec (MallocngX86Heap ghost vg pl tp γ) (MallocngX86Block ghost γ)
        physAvail slotsAvail stackNeed maxReq) := by
  intro rb retAddr cap hsp hdf hcap
  dsimp only [mallocFnSpec]
  cases hArgs : readCallConvArgs sysv6Cc rb with
  | nil =>
    exact reaches_fnSpec_false
  | cons a0 rest =>
    cases a0 with
    | int w0 reqBv =>
      cases w0 with
      | w64 =>
        dsimp only [MallocngX86Heap]
        refine X86.Reaches.mono_pre (by sep_perm :
          _ ⊢ (⌜1 ≤ reqBv.toNat ∧ reqBv.toNat ≤ maxReq ∧
                 Pure.mallocPhysCost reqBv.toNat ≤ physAvail ∧
                 Pure.mallocSlotsCost reqBv.toNat ≤ slotsAvail⌝ ∗
               (∃ₛ st pe se ret,
                 ghost.auth γ st.allocTable ∗
                 sepList (fun k => ghost.frag γ k .full []) ret ∗
                 MallocngHeapInv x86VmResources vg pl (physAvail + pe) (slotsAvail + se) st ∗
                 AllocatorExtraInv (physAvail + pe) st ∗ ErrnoOwn tp) ∗
               (ctx ∗ tlsRes none ∗ x86V4Arch.ditInv .erased ∗
                X86.regsOwn rb ∗ X86.retSlot (rb.readReg64 .rsp) retAddr ∗
                X86.stackBytes (rb.readReg64 .rsp) cap))) ?_
        refine X86.Reaches.pure_left fun ⟨h1, hMax, hPhys, hSlots⟩ => ?_
        rw [X86.sepExists_sepConj_left]
        refine X86.Reaches.exists_left fun st => ?_
        rw [X86.sepExists_sepConj_left]
        refine X86.Reaches.exists_left fun pe => ?_
        rw [X86.sepExists_sepConj_left]
        refine X86.Reaches.exists_left fun se => ?_
        rw [X86.sepExists_sepConj_left]
        refine X86.Reaches.exists_left fun ret => ?_
        have hCall := X86.Reaches.frame
          (ghost.auth γ st.allocTable ∗
           sepList (fun k => ghost.frag γ k .full []) ret ∗
           ErrnoOwn tp)
          (hOpen st pe se rb retAddr cap hsp hdf hcap)
        refine X86.Reaches.bupd_post (X86.Reaches.conseq ?_ (fun pc' => ?_) hCall)
        · dsimp only [mallocOpenResFnSpec]
          rw [hArgs]
          refine X86.Entails.trans (by sep_perm :
            _ ⊢ ((ctx ∗ tlsRes none ∗ x86V4Arch.ditInv .erased ∗
                  X86.regsOwn rb ∗ X86.retSlot (rb.readReg64 .rsp) retAddr ∗
                  X86.stackBytes (rb.readReg64 .rsp) cap ∗
                  (MallocngHeapInv x86VmResources vg pl (physAvail + pe) (slotsAvail + se) st ∗
                   AllocatorExtraInv (physAvail + pe) st)) ∗
                 (ghost.auth γ st.allocTable ∗
                  sepList (fun k => ghost.frag γ k .full []) ret ∗ ErrnoOwn tp))) ?_
          refine X86.sepConj_mono_left _ ?_
          refine X86.sepConj_mono_right _ (X86.sepConj_mono_right _ (X86.sepConj_mono_right _
            (X86.sepConj_mono_right _ (X86.sepConj_mono_right _ (X86.sepConj_mono_right _ ?_)))))
          exact X86.pure_sepConj_intro_left ⟨h1, hMax, by omega, by omega⟩ X86.Entails.rfl
        · dsimp only [mallocOpenResFnSpec, mallocImplAllocExtraPost]
          rw [hArgs, X86.sepConj_comm _ (ghost.auth _ _ ∗ _), ← X86.sepConj_assoc,
              X86.sepConj_comm _ (⌜pc' = retAddr⌝), X86.sepConj_assoc]
          refine X86.Entails.trans ?_ (X86.bupd_frame_l _ _)
          refine X86.sepConj_mono_right _ ?_
          rw [X86.sepConj_comm _ (∃ₛ rb', _), X86.sepExists_sepConj_left]
          refine X86.sepExists_elim fun rb' => ?_
          refine X86.Entails.trans ?_ (X86.bupd_mono (X86.sepExists_intro _ rb'))
          cases hRets : readCallConvRets sysv6Cc rb' with
          | nil =>
            exact entails_post_false
          | cons r0 rs =>
            cases rs with
            | cons _ _ =>
              cases r0 with
              | int w _ => cases w <;> exact entails_post_false
              | _ => exact entails_post_false
            | nil =>
              cases r0 with
              | int wr ptr =>
                cases wr with
                | w64 =>
                  dsimp only
                  refine bupd_strip4_frame ?_
                  simp only [X86.sepExists_sepConj_left]
                  refine X86.sepExists_elim fun st' =>
                    X86.sepExists_elim fun gPos =>
                    X86.sepExists_elim fun idx =>
                    X86.sepExists_elim fun aid =>
                    X86.sepExists_elim fun offUnits =>
                    X86.sepExists_elim fun physRem =>
                    X86.sepExists_elim fun slotsRem => ?_
                  refine X86.Entails.trans (by sep_perm :
                    _ ⊢ (⌜∃ (hgPos : gPos < st'.groups.length)
                            (hidx : idx < (st'.groups[gPos]'hgPos).slots.length),
                          ptr = (st'.groups[gPos]'hgPos).slotAddr idx + BitVec.ofNat 64 (Pure.UNIT * offUnits) ∧
                          (st'.groups[gPos]'hgPos).slots[idx]'hidx = .userAlloc aid reqBv.toNat offUnits ∧
                          ptr ≠ 0#64 ∧ ptr.toNat % 16 = 0 ∧
                          ptr.toNat + reqBv.toNat ≤ X86_USER_VA_LIMIT.toNat ∧
                          ptr.toNat + reqBv.toNat ≤ 2 ^ 64 ∧
                          physAvail + pe - Pure.mallocPhysCost reqBv.toNat ≤ physRem ∧
                          slotsAvail + se - Pure.mallocSlotsCost reqBv.toNat ≤ slotsRem⌝ ∗
                         ⌜∃ hgPos : gPos < st'.groups.length,
                            st.allocTable aid = none ∧
                            st'.allocTable = fun k =>
                              if k = aid then
                                some (Pure.encodeBlockInfo
                                  { ptr := ptr, reqSize := reqBv.toNat,
                                    groupId := (st'.groups[gPos]'hgPos).groupId,
                                    slotIdx := idx, offUnits := offUnits,
                                    sc := (st'.groups[gPos]'hgPos).sc,
                                    mapPages := (st'.groups[gPos]'hgPos).mapPages })
                              else st.allocTable k⌝ ∗
                         (ghost.auth γ st.allocTable ∗
                          X86.ptsToUninit ptr reqBv.toNat ∗
                          MallocngHeapInv x86VmResources vg pl physRem slotsRem st' ∗
                          AllocatorExtraInv physRem st' ∗
                          sepList (fun k => ghost.frag γ k .full []) ret ∗
                          ErrnoOwn tp))) ?_
                  refine X86.pure_sepConj_elim_left fun ⟨_, _, _, _, hNe0, hMod16, hVa, h64, hPhRem, hSlRem⟩ => ?_
                  refine X86.pure_sepConj_elim_left fun ⟨hgPos, hFresh, hTbl'⟩ => ?_
                  let info : Pure.BlockInfo :=
                    { ptr := ptr, reqSize := reqBv.toNat,
                      groupId := (st'.groups[gPos]'hgPos).groupId,
                      slotIdx := idx, offUnits := offUnits,
                      sc := (st'.groups[gPos]'hgPos).sc,
                      mapPages := (st'.groups[gPos]'hgPos).mapPages }
                  have hIns := ghost.insert (γ := γ) (m := st.allocTable) (k := aid)
                    (Pure.encodeBlockInfo info) hFresh
                  refine X86.Entails.trans (X86.sepConj_mono_left _ hIns) ?_
                  refine X86.Entails.trans (X86.bupd_frame_r _ _) (X86.bupd_mono ?_)
                  refine X86.pure_sepConj_intro_left ⟨hNe0, hMod16, hVa, h64⟩ ?_
                  have hPhEq : physAvail - Pure.mallocPhysCost reqBv.toNat +
                      (physRem - (physAvail - Pure.mallocPhysCost reqBv.toNat)) = physRem := by omega
                  have hSlEq : slotsAvail - Pure.mallocSlotsCost reqBv.toNat +
                      (slotsRem - (slotsAvail - Pure.mallocSlotsCost reqBv.toNat)) = slotsRem := by omega
                  refine X86.Entails.trans (by sep_perm :
                    _ ⊢ (X86.ptsToUninit ptr reqBv.toNat ∗
                         ghost.frag γ aid .full (Pure.encodeBlockInfo info) ∗
                         (ghost.auth γ (fun k => if k = aid then some (Pure.encodeBlockInfo info) else st.allocTable k) ∗
                          sepList (fun k => ghost.frag γ k .full []) ret ∗
                          MallocngHeapInv x86VmResources vg pl physRem slotsRem st' ∗
                          AllocatorExtraInv physRem st' ∗ ErrnoOwn tp))) ?_
                  refine X86.sepConj_mono_right _ (X86.sepConj_mono ?_ ?_)
                  · unfold MallocngX86Block
                    refine X86.Entails.trans ?_ (X86.sepExists_intro _ aid)
                    refine X86.Entails.trans ?_ (X86.sepExists_intro _ info)
                    exact X86.pure_sepConj_intro_left ⟨hNe0, hMod16, hVa, h64, rfl, rfl⟩ X86.Entails.rfl
                  · refine X86.Entails.trans ?_ (X86.sepExists_intro _ st')
                    refine X86.Entails.trans ?_ (X86.sepExists_intro _ (physRem - (physAvail - Pure.mallocPhysCost reqBv.toNat)))
                    refine X86.Entails.trans ?_ (X86.sepExists_intro _ (slotsRem - (slotsAvail - Pure.mallocSlotsCost reqBv.toNat)))
                    refine X86.Entails.trans ?_ (X86.sepExists_intro _ ret)
                    rw [hTbl', hPhEq, hSlEq]
                    exact X86.Entails.rfl
                | w8 | w16 | w32 =>
                  exact entails_post_false
              | _ =>
                exact entails_post_false
      | w8 | w16 | w32 =>
        exact reaches_fnSpec_false
    | _ =>
      exact reaches_fnSpec_false

/-- Closed `__libc_malloc_impl(0)` lifted from `mallocZeroOpenResFnSpec` over
    `(MallocngX86Heap, MallocngX86Block)`. -/
private theorem malloc_zero_closed_of_open {runCfg : X86.RunCfg} {addr : BitVec 64}
    {vg : VaGranularity} {pl : LinkPlacement} {tp : BitVec 64}
    {ghost : X86GhostNatMapOps} {γ : ghost.GName}
    {ctx : X86.SepProp} {physAvail slotsAvail stackNeed : Nat}
    (hOpen : ∀ (st : Pure.MallocngState) (pe se : Nat),
      FnSpecAt runCfg addr ctx
        (mallocZeroOpenResFnSpec x86VmResources vg pl (physAvail + pe) (slotsAvail + se) st
          (AllocatorExtraInv (physAvail + pe) st) (mallocImplAllocExtraPost st) stackNeed)) :
    FnSpecAt runCfg addr ctx
      (mallocZeroFnSpec (MallocngX86Heap ghost vg pl tp γ) (MallocngX86Block ghost γ)
        physAvail slotsAvail stackNeed) := by
  intro rb retAddr cap hsp hdf hcap
  dsimp only [mallocZeroFnSpec]
  cases hArgs : readCallConvArgs sysv6Cc rb with
  | nil =>
    exact reaches_fnSpec_false
  | cons a0 rest =>
    cases a0 with
    | int w0 reqBv =>
      cases w0 with
      | w64 =>
        dsimp only [MallocngX86Heap]
        refine X86.Reaches.mono_pre (by sep_perm :
          _ ⊢ (⌜reqBv = 0#64 ∧
                 Pure.mallocPhysCost 1 ≤ physAvail ∧
                 Pure.mallocSlotsCost 1 ≤ slotsAvail⌝ ∗
               (∃ₛ st pe se ret,
                 ghost.auth γ st.allocTable ∗
                 sepList (fun k => ghost.frag γ k .full []) ret ∗
                 MallocngHeapInv x86VmResources vg pl (physAvail + pe) (slotsAvail + se) st ∗
                 AllocatorExtraInv (physAvail + pe) st ∗ ErrnoOwn tp) ∗
               (ctx ∗ tlsRes none ∗ x86V4Arch.ditInv .erased ∗
                X86.regsOwn rb ∗ X86.retSlot (rb.readReg64 .rsp) retAddr ∗
                X86.stackBytes (rb.readReg64 .rsp) cap))) ?_
        refine X86.Reaches.pure_left fun ⟨hReq0, hPhys1, hSlots1⟩ => ?_
        have hPhys0 : Pure.mallocPhysCost 0 ≤ Pure.mallocPhysCost 1 := by decide
        have hSlots0 : Pure.mallocSlotsCost 0 = Pure.mallocSlotsCost 1 := by decide
        have hPhys : Pure.mallocPhysCost 0 ≤ physAvail := by omega
        have hSlots : Pure.mallocSlotsCost 0 ≤ slotsAvail := by omega
        rw [X86.sepExists_sepConj_left]
        refine X86.Reaches.exists_left fun st => ?_
        rw [X86.sepExists_sepConj_left]
        refine X86.Reaches.exists_left fun pe => ?_
        rw [X86.sepExists_sepConj_left]
        refine X86.Reaches.exists_left fun se => ?_
        rw [X86.sepExists_sepConj_left]
        refine X86.Reaches.exists_left fun ret => ?_
        have hCall := X86.Reaches.frame
          (ghost.auth γ st.allocTable ∗
           sepList (fun k => ghost.frag γ k .full []) ret ∗
           ErrnoOwn tp)
          (hOpen st pe se rb retAddr cap hsp hdf hcap)
        refine X86.Reaches.bupd_post (X86.Reaches.conseq ?_ (fun pc' => ?_) hCall)
        · dsimp only [mallocZeroOpenResFnSpec]
          rw [hArgs]
          refine X86.Entails.trans (by sep_perm :
            _ ⊢ ((ctx ∗ tlsRes none ∗ x86V4Arch.ditInv .erased ∗
                  X86.regsOwn rb ∗ X86.retSlot (rb.readReg64 .rsp) retAddr ∗
                  X86.stackBytes (rb.readReg64 .rsp) cap ∗
                  (MallocngHeapInv x86VmResources vg pl (physAvail + pe) (slotsAvail + se) st ∗
                   AllocatorExtraInv (physAvail + pe) st)) ∗
                 (ghost.auth γ st.allocTable ∗
                  sepList (fun k => ghost.frag γ k .full []) ret ∗ ErrnoOwn tp))) ?_
          refine X86.sepConj_mono_left _ ?_
          refine X86.sepConj_mono_right _ (X86.sepConj_mono_right _ (X86.sepConj_mono_right _
            (X86.sepConj_mono_right _ (X86.sepConj_mono_right _ (X86.sepConj_mono_right _ ?_)))))
          exact X86.pure_sepConj_intro_left ⟨hReq0, by omega, by omega⟩ X86.Entails.rfl
        · dsimp only [mallocZeroOpenResFnSpec, mallocImplAllocExtraPost]
          rw [hArgs, X86.sepConj_comm _ (ghost.auth _ _ ∗ _), ← X86.sepConj_assoc,
              X86.sepConj_comm _ (⌜pc' = retAddr⌝), X86.sepConj_assoc]
          refine X86.Entails.trans ?_ (X86.bupd_frame_l _ _)
          refine X86.sepConj_mono_right _ ?_
          rw [X86.sepConj_comm _ (∃ₛ rb', _), X86.sepExists_sepConj_left]
          refine X86.sepExists_elim fun rb' => ?_
          refine X86.Entails.trans ?_ (X86.bupd_mono (X86.sepExists_intro _ rb'))
          cases hRets : readCallConvRets sysv6Cc rb' with
          | nil =>
            exact entails_post_false
          | cons r0 rs =>
            cases rs with
            | cons _ _ =>
              cases r0 with
              | int w _ => cases w <;> exact entails_post_false
              | _ => exact entails_post_false
            | nil =>
              cases r0 with
              | int wr ptr =>
                cases wr with
                | w64 =>
                  dsimp only
                  refine bupd_strip4_frame ?_
                  simp only [X86.sepExists_sepConj_left]
                  refine X86.sepExists_elim fun st' =>
                    X86.sepExists_elim fun gPos =>
                    X86.sepExists_elim fun idx =>
                    X86.sepExists_elim fun aid =>
                    X86.sepExists_elim fun offUnits =>
                    X86.sepExists_elim fun physRem =>
                    X86.sepExists_elim fun slotsRem => ?_
                  refine X86.Entails.trans (by sep_perm :
                    _ ⊢ (⌜∃ (hgPos : gPos < st'.groups.length)
                            (hidx : idx < (st'.groups[gPos]'hgPos).slots.length),
                          ptr = (st'.groups[gPos]'hgPos).slotAddr idx + BitVec.ofNat 64 (Pure.UNIT * offUnits) ∧
                          (st'.groups[gPos]'hgPos).slots[idx]'hidx = .userAlloc aid 0 offUnits ∧
                          ptr ≠ 0#64 ∧ ptr.toNat % 16 = 0 ∧
                          ptr.toNat ≤ X86_USER_VA_LIMIT.toNat ∧
                          ptr.toNat ≤ 2 ^ 64 ∧
                          physAvail + pe - Pure.mallocPhysCost 0 ≤ physRem ∧
                          slotsAvail + se - Pure.mallocSlotsCost 0 ≤ slotsRem⌝ ∗
                         ⌜∃ hgPos : gPos < st'.groups.length,
                            st.allocTable aid = none ∧
                            st'.allocTable = fun k =>
                              if k = aid then
                                some (Pure.encodeBlockInfo
                                  { ptr := ptr, reqSize := 0,
                                    groupId := (st'.groups[gPos]'hgPos).groupId,
                                    slotIdx := idx, offUnits := offUnits,
                                    sc := (st'.groups[gPos]'hgPos).sc,
                                    mapPages := (st'.groups[gPos]'hgPos).mapPages })
                              else st.allocTable k⌝ ∗
                         (ghost.auth γ st.allocTable ∗
                          X86.ptsToUninit ptr 0 ∗
                          MallocngHeapInv x86VmResources vg pl physRem slotsRem st' ∗
                          AllocatorExtraInv physRem st' ∗
                          sepList (fun k => ghost.frag γ k .full []) ret ∗
                          ErrnoOwn tp))) ?_
                  refine X86.pure_sepConj_elim_left fun ⟨_, _, _, _, hNe0, hMod16, hVa, h64, hPhRem, hSlRem⟩ => ?_
                  refine X86.pure_sepConj_elim_left fun ⟨hgPos, hFresh, hTbl'⟩ => ?_
                  let info : Pure.BlockInfo :=
                    { ptr := ptr, reqSize := 0,
                      groupId := (st'.groups[gPos]'hgPos).groupId,
                      slotIdx := idx, offUnits := offUnits,
                      sc := (st'.groups[gPos]'hgPos).sc,
                      mapPages := (st'.groups[gPos]'hgPos).mapPages }
                  have hIns := ghost.insert (γ := γ) (m := st.allocTable) (k := aid)
                    (Pure.encodeBlockInfo info) hFresh
                  refine X86.Entails.trans (X86.sepConj_mono_left _ hIns) ?_
                  refine X86.Entails.trans (X86.bupd_frame_r _ _) (X86.bupd_mono ?_)
                  refine X86.pure_sepConj_intro_left ⟨hNe0, hMod16, hVa⟩ ?_
                  have hPhEq : physAvail - Pure.mallocPhysCost 1 +
                      (physRem - (physAvail - Pure.mallocPhysCost 1)) = physRem := by omega
                  have hSlEq : slotsAvail - Pure.mallocSlotsCost 1 +
                      (slotsRem - (slotsAvail - Pure.mallocSlotsCost 1)) = slotsRem := by omega
                  refine X86.Entails.trans (by sep_perm :
                    _ ⊢ ((ghost.frag γ aid .full (Pure.encodeBlockInfo info) ∗
                          (ghost.auth γ (fun k => if k = aid then some (Pure.encodeBlockInfo info) else st.allocTable k) ∗
                           sepList (fun k => ghost.frag γ k .full []) ret ∗
                           MallocngHeapInv x86VmResources vg pl physRem slotsRem st' ∗
                           AllocatorExtraInv physRem st' ∗ ErrnoOwn tp)) ∗
                         X86.ptsToUninit ptr 0)) ?_
                  refine X86.Entails.trans (X86.sepConj_elim_left _ _) ?_
                  refine X86.sepConj_mono ?_ ?_
                  · unfold MallocngX86Block
                    refine X86.Entails.trans ?_ (X86.sepExists_intro _ aid)
                    refine X86.Entails.trans ?_ (X86.sepExists_intro _ info)
                    exact X86.pure_sepConj_intro_left
                      ⟨hNe0, hMod16, by omega, by omega, rfl, rfl⟩ X86.Entails.rfl
                  · refine X86.Entails.trans ?_ (X86.sepExists_intro _ st')
                    refine X86.Entails.trans ?_ (X86.sepExists_intro _ (physRem - (physAvail - Pure.mallocPhysCost 1)))
                    refine X86.Entails.trans ?_ (X86.sepExists_intro _ (slotsRem - (slotsAvail - Pure.mallocSlotsCost 1)))
                    refine X86.Entails.trans ?_ (X86.sepExists_intro _ ret)
                    rw [hTbl', hPhEq, hSlEq]
                    exact X86.Entails.rfl
                | w8 | w16 | w32 =>
                  exact entails_post_false
              | _ =>
                exact entails_post_false
      | w8 | w16 | w32 =>
        exact reaches_fnSpec_false
    | _ =>
      exact reaches_fnSpec_false

/-- Closed `__libc_realloc(ptr, newReq)` (`ptr ≠ 0`, grow) lifted from
    `Realloc.libc_realloc_grow_open_fnSpecAt` over `(MallocngX86Heap, MallocngX86Block)`. -/
private theorem realloc_grow_closed_of_open {runCfg : X86.RunCfg} {addr : BitVec 64}
    {vg : VaGranularity} {pl : LinkPlacement} {tp ptr : BitVec 64}
    {ghost : X86GhostNatMapOps} {γ : ghost.GName}
    {ctx : X86.SepProp} [X86.SepPersistent ctx]
    {bs : List (BitVec 8)} {oldReq physAvail slotsAvail sn maxReq : Nat}
    (hTls : ctx ⊢ tlsRes (some tp))
    (hOpen : ∀ (st : Pure.MallocngState) (pe se gPos idx oldAid offUnits : Nat)
      (hgPos : gPos < st.groups.length),
      FnSpecAt runCfg addr ctx
        (Realloc.libcReallocGrowOpenFnSpec vg pl tp ptr bs oldReq
          (physAvail + pe) (slotsAvail + se) st gPos idx oldAid offUnits hgPos sn maxReq)) :
    FnSpecAt runCfg addr ctx
      (reallocGrowFnSpec (MallocngX86Heap ghost vg pl tp γ) (MallocngX86Block ghost γ)
        ptr bs oldReq physAvail slotsAvail sn maxReq) := by
  refine fnSpecAt_drop_tls (tp := tp)
    (s := reallocGrowFnSpec (MallocngX86Heap ghost vg pl tp γ) (MallocngX86Block ghost γ)
      ptr bs oldReq physAvail slotsAvail sn maxReq) hTls ?_
  intro rb retAddr cap hsp hdf hcap
  dsimp only [reallocGrowFnSpec]
  cases hArgs : readCallConvArgs sysv6Cc rb with
  | nil =>
    exact reaches_fnSpec_false
  | cons a0 tl0 =>
    cases a0 with
    | int w0 p =>
      cases w0 with
      | w64 =>
        cases tl0 with
        | nil =>
          exact reaches_fnSpec_false
        | cons a1 tl1 =>
          cases a1 with
          | int w1 newReqBv =>
            cases w1 with
            | w64 =>
              dsimp only [MallocngX86Block, MallocngX86Heap]
              refine X86.Reaches.mono_pre (by sep_perm :
                _ ⊢ (⌜p = ptr ∧ ptr ≠ 0#64 ∧
                       bs.length ≤ oldReq ∧ oldReq ≤ newReqBv.toNat ∧
                       1 ≤ newReqBv.toNat ∧ newReqBv.toNat ≤ maxReq ∧
                       Pure.reallocPhysCost newReqBv.toNat ≤ physAvail ∧
                       Pure.reallocSlotsCost newReqBv.toNat ≤ slotsAvail⌝ ∗
                     (∃ₛ oldAid info,
                       ⌜ptr ≠ 0#64 ∧ ptr.toNat % 16 = 0 ∧
                         ptr.toNat + oldReq ≤ X86_USER_VA_LIMIT.toNat ∧
                         ptr.toNat + oldReq ≤ 2 ^ 64 ∧
                         info.ptr = ptr ∧ info.reqSize = oldReq⌝ ∗
                       ghost.frag γ oldAid .full (Pure.encodeBlockInfo info)) ∗
                     (∃ₛ st pe se ret,
                       ghost.auth γ st.allocTable ∗
                       sepList (fun k => ghost.frag γ k .full []) ret ∗
                       MallocngHeapInv x86VmResources vg pl (physAvail + pe) (slotsAvail + se) st ∗
                       AllocatorExtraInv (physAvail + pe) st ∗ ErrnoOwn tp) ∗
                     (X86.ptsTo ptr .full bs ∗
                      X86.ptsToUninit (ptr + BitVec.ofNat 64 bs.length) (oldReq - bs.length) ∗
                      ctx ∗ tlsRes (some tp) ∗ x86V4Arch.ditInv .erased ∗
                      X86.regsOwn rb ∗ X86.retSlot (rb.readReg64 .rsp) retAddr ∗
                      X86.stackBytes (rb.readReg64 .rsp) cap))) ?_
              refine X86.Reaches.pure_left fun ⟨hpEq, hPtrNe0, hBsLe, hGrow, hNew1, hNewMax, hPhys, hSlots⟩ => ?_
              rw [X86.sepExists_sepConj_left]
              refine X86.Reaches.exists_left fun oldAid => ?_
              rw [X86.sepExists_sepConj_left]
              refine X86.Reaches.exists_left fun info => ?_
              rw [X86.sepConj_assoc]
              refine X86.Reaches.pure_left fun ⟨_, _, _, h64, hInfoPtr, hInfoReq⟩ => ?_
              refine X86.Reaches.mono_pre (by sep_perm :
                _ ⊢ ((∃ₛ st pe se ret,
                       ghost.auth γ st.allocTable ∗
                       sepList (fun k => ghost.frag γ k .full []) ret ∗
                       MallocngHeapInv x86VmResources vg pl (physAvail + pe) (slotsAvail + se) st ∗
                       AllocatorExtraInv (physAvail + pe) st ∗ ErrnoOwn tp) ∗
                     (ghost.frag γ oldAid .full (Pure.encodeBlockInfo info) ∗
                      X86.ptsTo ptr .full bs ∗
                      X86.ptsToUninit (ptr + BitVec.ofNat 64 bs.length) (oldReq - bs.length) ∗
                      ctx ∗ tlsRes (some tp) ∗ x86V4Arch.ditInv .erased ∗
                      X86.regsOwn rb ∗ X86.retSlot (rb.readReg64 .rsp) retAddr ∗
                      X86.stackBytes (rb.readReg64 .rsp) cap))) ?_
              rw [X86.sepExists_sepConj_left]
              refine X86.Reaches.exists_left fun st => ?_
              rw [X86.sepExists_sepConj_left]
              refine X86.Reaches.exists_left fun pe => ?_
              rw [X86.sepExists_sepConj_left]
              refine X86.Reaches.exists_left fun se => ?_
              rw [X86.sepExists_sepConj_left]
              refine X86.Reaches.exists_left fun ret => ?_
              have hInvOpen : MallocngHeapInv x86VmResources vg pl (physAvail + pe) (slotsAvail + se) st ⊢
                  (⌜Pure.MallocngStateInv st ∧ X86VaBounds st⌝ ∗
                   MallocngHeapInv x86VmResources vg pl (physAvail + pe) (slotsAvail + se) st) := by
                unfold MallocngHeapInv
                refine X86.pure_sepConj_elim_left fun h =>
                  X86.pure_sepConj_intro_left h (X86.pure_sepConj_intro_left h X86.Entails.rfl)
              have hLk : (ghost.auth γ st.allocTable ∗ ghost.frag γ oldAid .full (Pure.encodeBlockInfo info)) ⊢
                  (⌜st.allocTable oldAid = some (Pure.encodeBlockInfo info)⌝ ∗
                   ghost.auth γ st.allocTable ∗ ghost.frag γ oldAid .full (Pure.encodeBlockInfo info)) := by
                have h := X86.extract_pers (ghost.lookup (γ := γ) (m := st.allocTable) (k := oldAid)
                  (dq := .full) (bs := Pure.encodeBlockInfo info))
                exact X86.Entails.trans h (by sep_perm)
              refine X86.Reaches.mono_pre (P' :=
                ⌜Pure.MallocngStateInv st ∧ X86VaBounds st⌝ ∗
                ⌜st.allocTable oldAid = some (Pure.encodeBlockInfo info)⌝ ∗
                (ctx ∗ tlsRes (some tp) ∗ x86V4Arch.ditInv .erased ∗
                 X86.regsOwn rb ∗ X86.retSlot (rb.readReg64 .rsp) retAddr ∗
                 X86.stackBytes (rb.readReg64 .rsp) cap ∗
                 X86.ptsTo ptr .full bs ∗
                 X86.ptsToUninit (ptr + BitVec.ofNat 64 bs.length) (oldReq - bs.length) ∗
                 MallocngHeapInv x86VmResources vg pl (physAvail + pe) (slotsAvail + se) st ∗
                 AllocatorExtraInv (physAvail + pe) st ∗ ErrnoOwn tp) ∗
                (ghost.auth γ st.allocTable ∗
                 ghost.frag γ oldAid .full (Pure.encodeBlockInfo info) ∗
                 sepList (fun k => ghost.frag γ k .full []) ret)) ?_ ?_
              · refine X86.Entails.trans (by sep_perm :
                  _ ⊢ (MallocngHeapInv x86VmResources vg pl (physAvail + pe) (slotsAvail + se) st ∗
                       (ghost.auth γ st.allocTable ∗ ghost.frag γ oldAid .full (Pure.encodeBlockInfo info)) ∗
                       (sepList (fun k => ghost.frag γ k .full []) ret ∗
                        AllocatorExtraInv (physAvail + pe) st ∗ ErrnoOwn tp ∗
                        X86.ptsTo ptr .full bs ∗
                        X86.ptsToUninit (ptr + BitVec.ofNat 64 bs.length) (oldReq - bs.length) ∗
                        ctx ∗ tlsRes (some tp) ∗ x86V4Arch.ditInv .erased ∗
                        X86.regsOwn rb ∗ X86.retSlot (rb.readReg64 .rsp) retAddr ∗
                        X86.stackBytes (rb.readReg64 .rsp) cap))) ?_
                refine X86.Entails.trans (X86.sepConj_mono hInvOpen (X86.sepConj_mono_left _ hLk)) ?_
                sep_perm
              refine X86.Reaches.pure_left fun ⟨hInv, _⟩ => X86.Reaches.pure_left fun hTbl => ?_
              have hPtrPos : 0 < ptr.toNat := Classical.byContradiction fun h0 =>
                hPtrNe0 (BitVec.eq_of_toNat_eq (by change ptr.toNat = (0#64).toNat; simp; omega))
              have hReqLt64 : info.reqSize < 2 ^ 64 := by omega
              obtain ⟨gPos, idx, hgPos, hidx, offUnits, _, hSl, hInfoPtrEq, _⟩ :=
                Pure.lookupUserAlloc hInv hReqLt64 hTbl
              rw [hInfoReq] at hSl
              have hPEq : p = (st.groups[gPos]'hgPos).slotAddr idx + BitVec.ofNat 64 (Pure.UNIT * offUnits) := by
                rw [hpEq, ← hInfoPtr, hInfoPtrEq]; rfl
              have hCall := X86.Reaches.frame
                (ghost.auth γ st.allocTable ∗
                 ghost.frag γ oldAid .full (Pure.encodeBlockInfo info) ∗
                 sepList (fun k => ghost.frag γ k .full []) ret)
                (hOpen st pe se gPos idx oldAid offUnits hgPos rb retAddr cap hsp hdf hcap)
              refine X86.Reaches.bupd_post (X86.Reaches.conseq ?_ (fun pc' => ?_) hCall)
              · dsimp only [Realloc.libcReallocGrowOpenFnSpec]
                rw [hArgs]
                refine X86.sepConj_mono_left _ ?_
                refine X86.sepConj_mono_right _ (X86.sepConj_mono_right _ (X86.sepConj_mono_right _
                  (X86.sepConj_mono_right _ (X86.sepConj_mono_right _ (X86.sepConj_mono_right _ ?_)))))
                exact X86.pure_sepConj_intro_left
                  ⟨hpEq, hPtrNe0, hPEq, ⟨hidx, hSl⟩, hBsLe, hGrow, hNew1, hNewMax, by omega, by omega⟩
                  X86.Entails.rfl
              · dsimp only [Realloc.libcReallocGrowOpenFnSpec]
                rw [hArgs, X86.sepConj_comm _ (ghost.auth _ _ ∗ _), ← X86.sepConj_assoc,
                    X86.sepConj_comm _ (⌜pc' = retAddr⌝), X86.sepConj_assoc]
                refine X86.Entails.trans ?_ (X86.bupd_frame_l _ _)
                refine X86.sepConj_mono_right _ ?_
                rw [X86.sepConj_comm _ (∃ₛ rb', _), X86.sepExists_sepConj_left]
                refine X86.sepExists_elim fun rb' => ?_
                refine X86.Entails.trans ?_ (X86.bupd_mono (X86.sepExists_intro _ rb'))
                cases hRets : readCallConvRets sysv6Cc rb' with
                | nil =>
                  exact entails_post_false
                | cons r0 rs =>
                  cases rs with
                  | cons _ _ =>
                    cases r0 with
                    | int w _ => cases w <;> exact entails_post_false
                    | _ => exact entails_post_false
                  | nil =>
                    cases r0 with
                    | int wr newPtr =>
                      cases wr with
                      | w64 =>
                        dsimp only
                        refine bupd_strip4_frame ?_
                        simp only [X86.sepExists_sepConj_left]
                        refine X86.sepExists_elim fun st' =>
                          X86.sepExists_elim fun gPos' =>
                          X86.sepExists_elim fun idx' =>
                          X86.sepExists_elim fun newAid =>
                          X86.sepExists_elim fun offUnits' =>
                          X86.sepExists_elim fun hgPos' => ?_
                        rw [X86.sepConj_assoc]
                        refine X86.pure_sepConj_elim_left
                          fun ⟨hNe0, hMod16, hVa, h64', _, _, hAidCase, hOther, hTomb, hNewTbl⟩ => ?_
                        let info' : Pure.BlockInfo :=
                          { ptr := newPtr, reqSize := newReqBv.toNat,
                            groupId := (st'.groups[gPos']'hgPos').groupId,
                            slotIdx := idx', offUnits := offUnits',
                            sc := (st'.groups[gPos']'hgPos').sc,
                            mapPages := (st'.groups[gPos']'hgPos').mapPages }
                        have hPhysEq :
                            physAvail + pe - Pure.reallocPhysCost newReqBv.toNat + Pure.freePhysRefund oldReq =
                            (physAvail - Pure.reallocPhysCost newReqBv.toNat + Pure.freePhysRefund oldReq) + pe := by
                          omega
                        have hSlotsEq :
                            slotsAvail + se - Pure.reallocSlotsCost newReqBv.toNat =
                            (slotsAvail - Pure.reallocSlotsCost newReqBv.toNat) + se := by
                          omega
                        rw [hPhysEq, hSlotsEq]
                        rcases hAidCase with hAidEq | hNewFresh
                        · -- In-place / mremap resize keeping the same `oldAid`
                          subst hAidEq
                          have hTblEq : st'.allocTable =
                              fun k => if k = newAid then some (Pure.encodeBlockInfo info') else st.allocTable k := by
                            funext k
                            by_cases hk : k = newAid
                            · subst hk; simpa [info'] using hNewTbl
                            · simp [hk, hOther k hk hk]
                          refine X86.Entails.trans (by sep_perm :
                            _ ⊢ ((ghost.auth γ st.allocTable ∗
                                  ghost.frag γ newAid .full (Pure.encodeBlockInfo info)) ∗
                                 (X86.ptsTo newPtr .full bs ∗
                                  X86.ptsToUninit (newPtr + BitVec.ofNat 64 bs.length) (newReqBv.toNat - bs.length) ∗
                                  sepList (fun k => ghost.frag γ k .full []) ret ∗
                                  MallocngHeapInv x86VmResources vg pl
                                    (physAvail - Pure.reallocPhysCost newReqBv.toNat + Pure.freePhysRefund oldReq + pe)
                                    (slotsAvail - Pure.reallocSlotsCost newReqBv.toNat + se) st' ∗
                                  AllocatorExtraInv
                                    (physAvail - Pure.reallocPhysCost newReqBv.toNat + Pure.freePhysRefund oldReq + pe) st' ∗
                                  ErrnoOwn tp))) ?_
                          refine X86.Entails.trans
                            (X86.sepConj_mono_left _ (ghost.update (Pure.encodeBlockInfo info) (Pure.encodeBlockInfo info'))) ?_
                          refine X86.Entails.trans (X86.bupd_frame_r _ _) (X86.bupd_mono ?_)
                          refine X86.pure_sepConj_intro_left ⟨hNe0, hMod16, hVa, h64'⟩ ?_
                          refine X86.Entails.trans (by sep_perm :
                            _ ⊢ (X86.ptsTo newPtr .full bs ∗
                                 X86.ptsToUninit (newPtr + BitVec.ofNat 64 bs.length) (newReqBv.toNat - bs.length) ∗
                                 ghost.frag γ newAid .full (Pure.encodeBlockInfo info') ∗
                                 (ghost.auth γ (fun k => if k = newAid then some (Pure.encodeBlockInfo info') else st.allocTable k) ∗
                                  sepList (fun k => ghost.frag γ k .full []) ret ∗
                                  MallocngHeapInv x86VmResources vg pl
                                    (physAvail - Pure.reallocPhysCost newReqBv.toNat + Pure.freePhysRefund oldReq + pe)
                                    (slotsAvail - Pure.reallocSlotsCost newReqBv.toNat + se) st' ∗
                                  AllocatorExtraInv
                                    (physAvail - Pure.reallocPhysCost newReqBv.toNat + Pure.freePhysRefund oldReq + pe) st' ∗
                                  ErrnoOwn tp))) ?_
                          refine X86.sepConj_mono_right _ (X86.sepConj_mono_right _ ?_)
                          refine X86.Entails.trans ?_ (X86.sepExists_intro _ newAid)
                          refine X86.Entails.trans ?_ (X86.sepExists_intro _ info')
                          refine X86.sepConj_mono
                            (X86.pure_sepConj_intro_left ⟨hNe0, hMod16, hVa, h64', rfl, rfl⟩ X86.Entails.rfl) ?_
                          refine X86.Entails.trans ?_ (X86.sepExists_intro _ st')
                          refine X86.Entails.trans ?_ (X86.sepExists_intro _ pe)
                          refine X86.Entails.trans ?_ (X86.sepExists_intro _ se)
                          refine X86.Entails.trans ?_ (X86.sepExists_intro _ ret)
                          rw [hTblEq]; exact X86.Entails.rfl
                        · -- Fallback `malloc + memcpy + free`: tombstone `oldAid`, insert fresh `newAid`
                          have hNeAid : newAid ≠ oldAid := by
                            intro hEq; subst hEq; rw [hTbl] at hNewFresh; cases hNewFresh
                          let mMid : Nat → Option (List (BitVec 8)) :=
                            fun k => if k = oldAid then some [] else st.allocTable k
                          have hMidFresh : mMid newAid = none := by
                            dsimp only [mMid]; simp [hNeAid, hNewFresh]
                          have hTblEq : st'.allocTable =
                              fun k => if k = newAid then some (Pure.encodeBlockInfo info') else mMid k := by
                            funext k
                            by_cases hkn : k = newAid
                            · subst hkn; simpa [info'] using hNewTbl
                            · by_cases hko : k = oldAid
                              · subst hko; simp [hkn, mMid, hTomb hNeAid]
                              · simp [hkn, hko, mMid, hOther k hko hkn]
                          refine X86.Entails.trans (by sep_perm :
                            _ ⊢ ((ghost.auth γ st.allocTable ∗
                                  ghost.frag γ oldAid .full (Pure.encodeBlockInfo info)) ∗
                                 (X86.ptsTo newPtr .full bs ∗
                                  X86.ptsToUninit (newPtr + BitVec.ofNat 64 bs.length) (newReqBv.toNat - bs.length) ∗
                                  sepList (fun k => ghost.frag γ k .full []) ret ∗
                                  MallocngHeapInv x86VmResources vg pl
                                    (physAvail - Pure.reallocPhysCost newReqBv.toNat + Pure.freePhysRefund oldReq + pe)
                                    (slotsAvail - Pure.reallocSlotsCost newReqBv.toNat + se) st' ∗
                                  AllocatorExtraInv
                                    (physAvail - Pure.reallocPhysCost newReqBv.toNat + Pure.freePhysRefund oldReq + pe) st' ∗
                                  ErrnoOwn tp))) ?_
                          refine X86.Entails.trans
                            (X86.sepConj_mono_left _ (ghost.update (Pure.encodeBlockInfo info) [])) ?_
                          refine X86.Entails.trans (X86.bupd_frame_r _ _) ?_
                          have hStep2 :
                              ((ghost.auth γ mMid ∗ ghost.frag γ oldAid .full []) ∗
                               (X86.ptsTo newPtr .full bs ∗
                                X86.ptsToUninit (newPtr + BitVec.ofNat 64 bs.length) (newReqBv.toNat - bs.length) ∗
                                sepList (fun k => ghost.frag γ k .full []) ret ∗
                                MallocngHeapInv x86VmResources vg pl
                                  (physAvail - Pure.reallocPhysCost newReqBv.toNat + Pure.freePhysRefund oldReq + pe)
                                  (slotsAvail - Pure.reallocSlotsCost newReqBv.toNat + se) st' ∗
                                AllocatorExtraInv
                                  (physAvail - Pure.reallocPhysCost newReqBv.toNat + Pure.freePhysRefund oldReq + pe) st' ∗
                                ErrnoOwn tp)) ⊢
                              |==> ((ghost.auth γ (fun k => if k = newAid then some (Pure.encodeBlockInfo info') else mMid k) ∗
                                     ghost.frag γ newAid .full (Pure.encodeBlockInfo info')) ∗
                                    (ghost.frag γ oldAid .full [] ∗
                                     X86.ptsTo newPtr .full bs ∗
                                     X86.ptsToUninit (newPtr + BitVec.ofNat 64 bs.length) (newReqBv.toNat - bs.length) ∗
                                     sepList (fun k => ghost.frag γ k .full []) ret ∗
                                     MallocngHeapInv x86VmResources vg pl
                                       (physAvail - Pure.reallocPhysCost newReqBv.toNat + Pure.freePhysRefund oldReq + pe)
                                       (slotsAvail - Pure.reallocSlotsCost newReqBv.toNat + se) st' ∗
                                     AllocatorExtraInv
                                       (physAvail - Pure.reallocPhysCost newReqBv.toNat + Pure.freePhysRefund oldReq + pe) st' ∗
                                     ErrnoOwn tp)) := by
                            refine X86.Entails.trans (by sep_perm) ?_
                            refine X86.Entails.trans
                              (X86.sepConj_mono_left _ (ghost.insert (Pure.encodeBlockInfo info') hMidFresh)) ?_
                            exact X86.bupd_frame_r _ _
                          refine X86.Entails.trans (X86.bupd_mono hStep2) ?_
                          refine X86.Entails.trans (X86.bupd_idemp _) (X86.bupd_mono ?_)
                          refine X86.pure_sepConj_intro_left ⟨hNe0, hMod16, hVa, h64'⟩ ?_
                          refine X86.Entails.trans (by sep_perm :
                            _ ⊢ (X86.ptsTo newPtr .full bs ∗
                                 X86.ptsToUninit (newPtr + BitVec.ofNat 64 bs.length) (newReqBv.toNat - bs.length) ∗
                                 ghost.frag γ newAid .full (Pure.encodeBlockInfo info') ∗
                                 (ghost.auth γ (fun k => if k = newAid then some (Pure.encodeBlockInfo info') else mMid k) ∗
                                  (ghost.frag γ oldAid .full [] ∗
                                   sepList (fun k => ghost.frag γ k .full []) ret) ∗
                                  MallocngHeapInv x86VmResources vg pl
                                    (physAvail - Pure.reallocPhysCost newReqBv.toNat + Pure.freePhysRefund oldReq + pe)
                                    (slotsAvail - Pure.reallocSlotsCost newReqBv.toNat + se) st' ∗
                                  AllocatorExtraInv
                                    (physAvail - Pure.reallocPhysCost newReqBv.toNat + Pure.freePhysRefund oldReq + pe) st' ∗
                                  ErrnoOwn tp))) ?_
                          refine X86.sepConj_mono_right _ (X86.sepConj_mono_right _ ?_)
                          refine X86.Entails.trans ?_ (X86.sepExists_intro _ newAid)
                          refine X86.Entails.trans ?_ (X86.sepExists_intro _ info')
                          refine X86.sepConj_mono
                            (X86.pure_sepConj_intro_left ⟨hNe0, hMod16, hVa, h64', rfl, rfl⟩ X86.Entails.rfl) ?_
                          refine X86.Entails.trans ?_ (X86.sepExists_intro _ st')
                          refine X86.Entails.trans ?_ (X86.sepExists_intro _ pe)
                          refine X86.Entails.trans ?_ (X86.sepExists_intro _ se)
                          refine X86.Entails.trans ?_ (X86.sepExists_intro _ (oldAid :: ret))
                          rw [hTblEq]; dsimp only [sepList]; exact X86.Entails.rfl
                      | w8 | w16 | w32 => exact entails_post_false
                    | _ => exact entails_post_false
            | w8 | w16 | w32 => exact reaches_fnSpec_false
          | _ => exact reaches_fnSpec_false
      | w8 | w16 | w32 =>
        exact reaches_fnSpec_false
    | _ =>
      exact reaches_fnSpec_false

/-! ## 6. Turnkey `MallocngX86Iface` & `MallocngX86OomIface` Constructors -/

private theorem isPow2U64_le_16_cases {a : BitVec 64}
    (hp : IsPow2U64 a) (hle : a.toNat ≤ Pure.UNIT) :
    a.toNat = 1 ∨ a.toNat = 2 ∨ a.toNat = 4 ∨ a.toNat = 8 ∨ a.toNat = 16 := by
  rcases hp with ⟨hne, hand⟩
  have h16 : a.toNat ≤ 16 := hle
  have hnz : a.toNat ≠ 0 := fun h0 => hne (BitVec.eq_of_toNat_eq (by simpa using h0))
  have hEq : a = BitVec.ofNat 64 a.toNat := by apply BitVec.eq_of_toNat_eq; simp
  rw [hEq] at hand
  have hCheck : ∀ n : Nat, 1 ≤ n → n ≤ 16 →
      (BitVec.ofNat 64 n &&& (BitVec.ofNat 64 n - 1#64)) = 0#64 →
      n = 1 ∨ n = 2 ∨ n = 4 ∨ n = 8 ∨ n = 16 := by
    intro n h1 h2 hAnd
    match n with
    | 1 => exact Or.inl rfl
    | 2 => exact Or.inr (Or.inl rfl)
    | 4 => exact Or.inr (Or.inr (Or.inl rfl))
    | 8 => exact Or.inr (Or.inr (Or.inr (Or.inl rfl)))
    | 16 => exact Or.inr (Or.inr (Or.inr (Or.inr rfl)))
    | 3 | 5 | 6 | 7 | 9 | 10 | 11 | 12 | 13 | 14 | 15 => contradiction
    | 0 | _ + 17 => omega
  exact hCheck a.toNat (by omega) h16 hand

/-- Closed `aligned_alloc(align, len)` (`align ∈ {1, 2, 4, 8, 16}`, `1 ≤ len ≤ maxReq`) lifted from
    `alignedAllocSmallOpenFnSpec` over `(MallocngX86Heap, MallocngX86Block)`. -/
private theorem aligned_alloc_closed_of_open {runCfg : X86.RunCfg} {addr : BitVec 64}
    {vg : VaGranularity} {pl : LinkPlacement} {tp : BitVec 64}
    {ghost : X86GhostNatMapOps} {γ : ghost.GName}
    {ctx : X86.SepProp} {physAvail slotsAvail stackNeed maxReq : Nat}
    (hOpen : ∀ (st : Pure.MallocngState) (pe se : Nat),
      FnSpecAt runCfg addr ctx
        (alignedAllocSmallOpenFnSpec x86VmResources vg pl (physAvail + pe) (slotsAvail + se) st
          (AllocatorExtraInv (physAvail + pe) st) (mallocImplAllocExtraPost st) stackNeed maxReq)) :
    FnSpecAt runCfg addr ctx
      (alignedAllocFnSpec (MallocngX86Heap ghost vg pl tp γ) (MallocngX86Block ghost γ)
        physAvail slotsAvail stackNeed maxReq) := by
  intro rb retAddr cap hsp hdf hcap
  dsimp only [alignedAllocFnSpec]
  cases hArgs : readCallConvArgs sysv6Cc rb with
  | nil => exact reaches_fnSpec_false
  | cons a0 r0 =>
    cases a0 with
    | int w0 alignBv =>
      cases w0 with
      | w64 =>
        cases r0 with
        | nil => exact reaches_fnSpec_false
        | cons a1 rest =>
          cases a1 with
          | int w1 lenBv =>
            cases w1 with
            | w64 =>
              dsimp only [MallocngX86Heap]
              refine X86.Reaches.mono_pre (by sep_perm :
                _ ⊢ (⌜IsPow2U64 alignBv ∧ alignBv.toNat ≤ Pure.UNIT ∧
                       1 ≤ lenBv.toNat ∧
                       (if alignBv.toNat ≤ Pure.UNIT then lenBv.toNat else lenBv.toNat + alignBv.toNat) ≤ maxReq ∧
                       Pure.mallocPhysCost (if alignBv.toNat ≤ Pure.UNIT then lenBv.toNat else lenBv.toNat + alignBv.toNat) ≤ physAvail ∧
                       Pure.mallocSlotsCost (if alignBv.toNat ≤ Pure.UNIT then lenBv.toNat else lenBv.toNat + alignBv.toNat) ≤ slotsAvail⌝ ∗
                     (∃ₛ st pe se ret,
                       ghost.auth γ st.allocTable ∗
                       sepList (fun k => ghost.frag γ k .full []) ret ∗
                       MallocngHeapInv x86VmResources vg pl (physAvail + pe) (slotsAvail + se) st ∗
                       AllocatorExtraInv (physAvail + pe) st ∗ ErrnoOwn tp) ∗
                     (ctx ∗ tlsRes none ∗ x86V4Arch.ditInv .erased ∗
                      X86.regsOwn rb ∗ X86.retSlot (rb.readReg64 .rsp) retAddr ∗
                      X86.stackBytes (rb.readReg64 .rsp) cap))) ?_
              refine X86.Reaches.pure_left fun ⟨hPow2, hLeUnit, hLen1, hMax, hPhys, hSlots⟩ => ?_
              simp only [hLeUnit, ↓reduceIte] at hMax hPhys hSlots
              have hAlignCases := isPow2U64_le_16_cases hPow2 hLeUnit
              rw [X86.sepExists_sepConj_left]
              refine X86.Reaches.exists_left fun st => ?_
              rw [X86.sepExists_sepConj_left]
              refine X86.Reaches.exists_left fun pe => ?_
              rw [X86.sepExists_sepConj_left]
              refine X86.Reaches.exists_left fun se => ?_
              rw [X86.sepExists_sepConj_left]
              refine X86.Reaches.exists_left fun ret => ?_
              have hCall := X86.Reaches.frame
                (ghost.auth γ st.allocTable ∗
                 sepList (fun k => ghost.frag γ k .full []) ret ∗
                 ErrnoOwn tp)
                (hOpen st pe se rb retAddr cap hsp hdf hcap)
              refine X86.Reaches.bupd_post (X86.Reaches.conseq ?_ (fun pc' => ?_) hCall)
              · dsimp only [alignedAllocSmallOpenFnSpec]
                rw [hArgs]
                refine X86.Entails.trans (by sep_perm :
                  _ ⊢ ((ctx ∗ tlsRes none ∗ x86V4Arch.ditInv .erased ∗
                        X86.regsOwn rb ∗ X86.retSlot (rb.readReg64 .rsp) retAddr ∗
                        X86.stackBytes (rb.readReg64 .rsp) cap ∗
                        (MallocngHeapInv x86VmResources vg pl (physAvail + pe) (slotsAvail + se) st ∗
                         AllocatorExtraInv (physAvail + pe) st)) ∗
                       (ghost.auth γ st.allocTable ∗
                        sepList (fun k => ghost.frag γ k .full []) ret ∗ ErrnoOwn tp))) ?_
                refine X86.sepConj_mono_left _ ?_
                refine X86.sepConj_mono_right _ (X86.sepConj_mono_right _ (X86.sepConj_mono_right _
                  (X86.sepConj_mono_right _ (X86.sepConj_mono_right _ (X86.sepConj_mono_right _ ?_)))))
                exact X86.pure_sepConj_intro_left ⟨hAlignCases, hLen1, hMax, by omega, by omega⟩ X86.Entails.rfl
              · dsimp only [alignedAllocSmallOpenFnSpec, mallocImplAllocExtraPost]
                rw [hArgs, X86.sepConj_comm _ (ghost.auth _ _ ∗ _), ← X86.sepConj_assoc,
                    X86.sepConj_comm _ (⌜pc' = retAddr⌝), X86.sepConj_assoc]
                refine X86.Entails.trans ?_ (X86.bupd_frame_l _ _)
                refine X86.sepConj_mono_right _ ?_
                rw [X86.sepConj_comm _ (∃ₛ rb', _), X86.sepExists_sepConj_left]
                refine X86.sepExists_elim fun rb' => ?_
                refine X86.Entails.trans ?_ (X86.bupd_mono (X86.sepExists_intro _ rb'))
                cases hRets : readCallConvRets sysv6Cc rb' with
                | nil => exact entails_post_false
                | cons r0 rs =>
                  cases rs with
                  | cons _ _ =>
                    cases r0 with
                    | int w _ => cases w <;> exact entails_post_false
                    | _ => exact entails_post_false
                  | nil =>
                    cases r0 with
                    | int wr ptr =>
                      cases wr with
                      | w64 =>
                        dsimp only
                        simp only [hLeUnit, ↓reduceIte]
                        refine bupd_strip4_frame ?_
                        simp only [X86.sepExists_sepConj_left]
                        refine X86.sepExists_elim fun st' =>
                          X86.sepExists_elim fun gPos =>
                          X86.sepExists_elim fun idx =>
                          X86.sepExists_elim fun aid =>
                          X86.sepExists_elim fun offUnits =>
                          X86.sepExists_elim fun physRem =>
                          X86.sepExists_elim fun slotsRem => ?_
                        refine X86.Entails.trans (by sep_perm :
                          _ ⊢ (⌜∃ (hgPos : gPos < st'.groups.length)
                                  (hidx : idx < (st'.groups[gPos]'hgPos).slots.length),
                                ptr = (st'.groups[gPos]'hgPos).slotAddr idx + BitVec.ofNat 64 (Pure.UNIT * offUnits) ∧
                                (st'.groups[gPos]'hgPos).slots[idx]'hidx = .userAlloc aid lenBv.toNat offUnits ∧
                                ptr ≠ 0#64 ∧ ptr.toNat % alignBv.toNat = 0 ∧ ptr.toNat % 16 = 0 ∧
                                ptr.toNat + lenBv.toNat ≤ X86_USER_VA_LIMIT.toNat ∧
                                ptr.toNat + lenBv.toNat ≤ 2 ^ 64 ∧
                                physAvail + pe - Pure.mallocPhysCost lenBv.toNat ≤ physRem ∧
                                slotsAvail + se - Pure.mallocSlotsCost lenBv.toNat ≤ slotsRem⌝ ∗
                               ⌜∃ hgPos : gPos < st'.groups.length,
                                  st.allocTable aid = none ∧
                                  st'.allocTable = fun k =>
                                    if k = aid then
                                      some (Pure.encodeBlockInfo
                                        { ptr := ptr, reqSize := lenBv.toNat,
                                          groupId := (st'.groups[gPos]'hgPos).groupId,
                                          slotIdx := idx, offUnits := offUnits,
                                          sc := (st'.groups[gPos]'hgPos).sc,
                                          mapPages := (st'.groups[gPos]'hgPos).mapPages })
                                    else st.allocTable k⌝ ∗
                               (ghost.auth γ st.allocTable ∗
                                X86.ptsToUninit ptr lenBv.toNat ∗
                                MallocngHeapInv x86VmResources vg pl physRem slotsRem st' ∗
                                AllocatorExtraInv physRem st' ∗
                                sepList (fun k => ghost.frag γ k .full []) ret ∗
                                ErrnoOwn tp))) ?_
                        refine X86.pure_sepConj_elim_left fun ⟨_, _, _, _, hNe0, hModAl, hMod16, hVa, h64, hPhRem, hSlRem⟩ => ?_
                        refine X86.pure_sepConj_elim_left fun ⟨hgPos, hFresh, hTbl'⟩ => ?_
                        let info : Pure.BlockInfo :=
                          { ptr := ptr, reqSize := lenBv.toNat,
                            groupId := (st'.groups[gPos]'hgPos).groupId,
                            slotIdx := idx, offUnits := offUnits,
                            sc := (st'.groups[gPos]'hgPos).sc,
                            mapPages := (st'.groups[gPos]'hgPos).mapPages }
                        have hIns := ghost.insert (γ := γ) (m := st.allocTable) (k := aid)
                          (Pure.encodeBlockInfo info) hFresh
                        refine X86.Entails.trans (X86.sepConj_mono_left _ hIns) ?_
                        refine X86.Entails.trans (X86.bupd_frame_r _ _) (X86.bupd_mono ?_)
                        refine X86.pure_sepConj_intro_left ⟨hNe0, hModAl, hMod16, hVa, h64⟩ ?_
                        have hPhEq : physAvail - Pure.mallocPhysCost lenBv.toNat +
                            (physRem - (physAvail - Pure.mallocPhysCost lenBv.toNat)) = physRem := by omega
                        have hSlEq : slotsAvail - Pure.mallocSlotsCost lenBv.toNat +
                            (slotsRem - (slotsAvail - Pure.mallocSlotsCost lenBv.toNat)) = slotsRem := by omega
                        refine X86.Entails.trans (by sep_perm :
                          _ ⊢ (X86.ptsToUninit ptr lenBv.toNat ∗
                               ghost.frag γ aid .full (Pure.encodeBlockInfo info) ∗
                               (ghost.auth γ (fun k => if k = aid then some (Pure.encodeBlockInfo info) else st.allocTable k) ∗
                                sepList (fun k => ghost.frag γ k .full []) ret ∗
                                MallocngHeapInv x86VmResources vg pl physRem slotsRem st' ∗
                                AllocatorExtraInv physRem st' ∗ ErrnoOwn tp))) ?_
                        refine X86.sepConj_mono_right _ (X86.sepConj_mono ?_ ?_)
                        · unfold MallocngX86Block
                          refine X86.Entails.trans ?_ (X86.sepExists_intro _ aid)
                          refine X86.Entails.trans ?_ (X86.sepExists_intro _ info)
                          exact X86.pure_sepConj_intro_left ⟨hNe0, hMod16, hVa, h64, rfl, rfl⟩ X86.Entails.rfl
                        · refine X86.Entails.trans ?_ (X86.sepExists_intro _ st')
                          refine X86.Entails.trans ?_ (X86.sepExists_intro _ (physRem - (physAvail - Pure.mallocPhysCost lenBv.toNat)))
                          refine X86.Entails.trans ?_ (X86.sepExists_intro _ (slotsRem - (slotsAvail - Pure.mallocSlotsCost lenBv.toNat)))
                          refine X86.Entails.trans ?_ (X86.sepExists_intro _ ret)
                          rw [hTbl', hPhEq, hSlEq]
                          exact X86.Entails.rfl
                      | w8 | w16 | w32 => exact entails_post_false
                    | _ => exact entails_post_false
            | w8 | w16 | w32 => exact reaches_fnSpec_false
          | _ => exact reaches_fnSpec_false
      | w8 | w16 | w32 => exact reaches_fnSpec_false
    | _ => exact reaches_fnSpec_false

private theorem core_alloc_slot_open
    {onExit : AsmCore.Process.ProcessOutcome → Prop}
    {oom : X86.State → Prop} {onFault : String → Prop}
    {vg : VaGranularity} {pl : LinkPlacement}
    {tp auxvPtr randPtr : BitVec 64} {auxvPairs : List (BitVec 64 × BitVec 64)}
    {rand16 : List (BitVec 8)} {secureByte : BitVec 8}
    (hPl : MallocngX86Placement pl) (hLh : MallocngX86CoreLinkHyps pl)
    (hvg : 2 ^ 36 ≤ vg.maxVmaBytes)
    (hRandUnique : ∀ v, (25#64, v) ∈ auxvPairs → v = randPtr)
    (td : MallocngX86CoreTurnkeyDeps vg (pureMemCfg onExit oom onFault) pl tp)
    (sc' req physAvail slotsAvail : Nat) (st : Pure.MallocngState)
    (hPhysLe : Pure.allocSlotPhysNeed sc' req ≤ Pure.mallocPhysCost req) :
    let cfg := pureMemCfg onExit oom onFault
    let Ctx := MallocngX86CoreTurnkeyCtx pl tp auxvPtr randPtr auxvPairs rand16 secureByte td.Ctx
    FnSpecAt cfg (pl.atomAddr alloc_slotAtomId) Ctx
      (allocSlotOpenFnSpec vg pl sc' req physAvail slotsAvail st 688) := by
  intro cfg Ctx
  have hNoExt : ∀ pc, cfg.prog.externAt? pc = none := fun _ => rfl
  have hVgMax : Pure.MAX_MALLOC_REQ + 65536 ≤ vg.maxVmaBytes := by
    have : Pure.MAX_MALLOC_REQ + 65536 ≤ 2 ^ 36 := by decide
    omega
  have hAllocMetaExact : ∀ p s st',
      FnSpecAt cfg (pl.symAddr "__malloc_alloc_meta") Ctx
        (AllocMetaSlow.allocMetaExactFnSpec vg pl p s st' 128) := fun p s st' => by
    rw [hPl.sym_alloc_meta]
    have hCtxAM : Ctx ⊢
        (CodeAtomLoaded malloc_alloc_metaAtom pl ∗ td.Ctx ∗
         MallocngX86LibcAuxvCtx (pl.symAddr "__libc") auxvPtr auxvPairs randPtr rand16 secureByte) :=
      fnSpecAt_ctx_dup (X86.Entails.trans coreCtx_core core_code_allocMeta)
        (fnSpecAt_ctx_dup coreCtx_deps coreCtx_libcAuxv)
    exact FnSpecAt.mono_ctx hCtxAM
      (AllocMeta.malloc_alloc_meta_exact_open_fnSpecAt hPl hLh.toAllocMeta hvg
        td.toAllocMetaCalleeSpecs hRandUnique)
  exact AllocSlot.alloc_slot_open_fnSpecAt (tls := none) hPhysLe (Nat.le_refl 688) (by omega)
    hNoExt hPl
    (X86.Entails.trans coreCtx_core core_code_allocSlot)
    (X86.Entails.trans coreCtx_rodata rodata_sc)
    (X86.Entails.trans coreCtx_rodata rodata_db3108)
    (X86.Entails.trans coreCtx_rodata rodata_smallTab)
    (X86.Entails.trans coreCtx_rodata rodata_medTab)
    hAllocMetaExact
    (fun len _ _ => FnSpecAt.mono_ctx coreCtx_deps (td.mmap_internal_rw_zero_vma hPl len))
    hLh.ndef_ctx hLh.ndef_sc hLh.ndef_smallTab hLh.ndef_db3108 hLh.ndef_medTab
    hPl.ndef_alloc_meta hLh.ndef_mmap hLh.ndef_allocSlot

private theorem core_malloc_open
    {onExit : AsmCore.Process.ProcessOutcome → Prop}
    {oom : X86.State → Prop} {onFault : String → Prop}
    {vg : VaGranularity} {pl : LinkPlacement}
    {tp auxvPtr randPtr : BitVec 64} {auxvPairs : List (BitVec 64 × BitVec 64)}
    {rand16 : List (BitVec 8)} {secureByte : BitVec 8} {maxReq : Nat}
    (hPl : MallocngX86Placement pl) (hLh : MallocngX86CoreLinkHyps pl)
    (hvg : 2 ^ 36 ≤ vg.maxVmaBytes) (hMaxReq : maxReq ≤ Pure.MAX_MALLOC_REQ)
    (hRandUnique : ∀ v, (25#64, v) ∈ auxvPairs → v = randPtr)
    (td : MallocngX86CoreTurnkeyDeps vg (pureMemCfg onExit oom onFault) pl tp)
    (physAvail slotsAvail : Nat) (st : Pure.MallocngState) :
    let cfg := pureMemCfg onExit oom onFault
    let Ctx := MallocngX86CoreTurnkeyCtx pl tp auxvPtr randPtr auxvPairs rand16 secureByte td.Ctx
    FnSpecAt cfg (pl.symAddr "__libc_malloc_impl") Ctx
      (mallocOpenResFnSpec x86VmResources vg pl physAvail slotsAvail st
        (AllocatorExtraInv physAvail st) (mallocImplAllocExtraPost st)
        (max 752 (64 + td.unlockStack)) maxReq) := by
  intro cfg Ctx
  have hNoExt : ∀ pc, cfg.prog.externAt? pc = none := fun _ => rfl
  have hVgMax : Pure.MAX_MALLOC_REQ + 65536 ≤ vg.maxVmaBytes := by
    have : Pure.MAX_MALLOC_REQ + 65536 ≤ 2 ^ 36 := by decide
    omega
  have hMaxReqVma : Pure.MMAP_THRESHOLD ≤ maxReq →
      AsmCore.pageAlignUp (maxReq + 20) ≤ vg.maxVmaBytes := fun _ => by
    have h1 : AsmCore.pageAlignUp (maxReq + 20) ≤ maxReq + 20 + 4096 := by
      unfold AsmCore.pageAlignUp AsmCore.PAGE_SIZE; omega
    omega
  have hAllocMeta : ∀ p s st',
      FnSpecAt cfg (pl.symAddr "__malloc_alloc_meta") Ctx
        (allocMetaOpenFnSpec vg pl p s st' 128) := fun p s st' => by
    rw [hPl.sym_alloc_meta]
    have hCtxAM : Ctx ⊢
        (CodeAtomLoaded malloc_alloc_metaAtom pl ∗ td.Ctx ∗
         MallocngX86LibcAuxvCtx (pl.symAddr "__libc") auxvPtr auxvPairs randPtr rand16 secureByte) :=
      fnSpecAt_ctx_dup (X86.Entails.trans coreCtx_core core_code_allocMeta)
        (fnSpecAt_ctx_dup coreCtx_deps coreCtx_libcAuxv)
    exact FnSpecAt.mono_ctx hCtxAM
      (AllocMeta.malloc_alloc_meta_open_fnSpecAt hPl hLh.toAllocMeta hvg
        td.toAllocMetaCalleeSpecs hRandUnique)
  rw [hPl.sym_libc_malloc_impl]
  exact libc_malloc_impl_open_fnSpecAt (runCfg := cfg) (vg := vg) (pl := pl) (ctx := Ctx)
    (physAvail := physAvail) (slotsAvail := slotsAvail) (st := st)
    (unlockStack := td.unlockStack) (allocMetaStack := 128)
    (allocSlotStack := 688) (stackNeed := max 752 (64 + td.unlockStack)) (maxReq := maxReq)
    hNoExt hPl
    (X86.Entails.trans coreCtx_core core_code_mallocImpl)
    (X86.Entails.trans coreCtx_rodata rodata_db3108)
    (X86.Entails.trans coreCtx_rodata rodata_sc)
    coreCtx_mt0
    (FnSpecAt.mono_ctx coreCtx_deps td.unlock_sysv6)
    (fun req _ _ _ => FnSpecAt.mono_ctx coreCtx_deps (td.mmap_internal_rw_zero_vma hPl (req + 20)))
    (fun req stCur _ _ _ _ => hAllocMeta _ _ stCur)
    (fun sc' req _ _ _ hNeed _ _ =>
      core_alloc_slot_open (auxvPtr := auxvPtr) (rand16 := rand16) (secureByte := secureByte)
        hPl hLh hvg hRandUnique td sc' req physAvail slotsAvail st hNeed)
    hLh.ndef_db3108 hLh.ndef_sc hLh.ndef_libc hLh.ndef_ctx hLh.ndef_lockData
    hLh.ndef_unlock hLh.ndef_errno hLh.ndef_mmap hPl.ndef_alloc_meta
    hLh.ndef_lockFn hLh.ndef_munmap hLh.ndef_allocSlot
    hMaxReq hMaxReqVma (by omega) (by omega) (by omega) (by omega)

/-- Turnkey budgeted core `MallocngX86Iface` constructor wiring ONLY the 9 core verified x86-64
    `mallocng` code atoms (`malloc`, `__libc_malloc_impl`, `__malloc_alloc_meta`, `alloc_slot`,
    `free`, `__libc_free`, `nontrivial_free`, `realloc`, `__libc_realloc`) and 5 `.rodata` tables
    over `MallocngX86Placement` and the 7 core runtime deps (`mmap`, `mprotect`, `munmap`,
    `mremap`, `memcpy`, `__errno_location`, `__unlock`) — zero `libc_mallocAtom`, `calloc`,
    `aligned_alloc`, `malloc_usable_size`, `__malloc_allzerop`, `__malloc_replaced`, `memset`,
    `madvise`, or `getauxval` obligations. -/
public def mkMallocngX86CoreIface
    {onExit : AsmCore.Process.ProcessOutcome → Prop}
    {oom : X86.State → Prop} {onFault : String → Prop}
    {vg : VaGranularity} {pl : LinkPlacement}
    {tp auxvPtr randPtr : BitVec 64} {auxvPairs : List (BitVec 64 × BitVec 64)}
    {rand16 : List (BitVec 8)} {secureByte : BitVec 8}
    {maxReq : Nat}
    (ghost : X86GhostNatMapOps := X86.ghostNatMapOps) (γ : ghost.GName)
    (hPl : MallocngX86Placement pl)
    (hLh : MallocngX86CoreLinkHyps pl)
    (hvg : 2 ^ 36 ≤ vg.maxVmaBytes)
    (hMaxReq : maxReq ≤ Pure.MAX_MALLOC_REQ)
    (hRandUnique : ∀ v, (25#64, v) ∈ auxvPairs → v = randPtr)
    (td : MallocngX86CoreTurnkeyDeps vg (pureMemCfg onExit oom onFault) pl tp) :
    MallocngX86Iface (pureMemCfg onExit oom onFault) pl :=
  let cfg := pureMemCfg onExit oom onFault
  let Ctx := MallocngX86CoreTurnkeyCtx pl tp auxvPtr randPtr auxvPairs rand16 secureByte td.Ctx
  let freeCalleeStack := max 784 td.unlockStack
  let mallocStack := max 752 (64 + td.unlockStack)
  let coreStack := max 912 (td.unlockStack + 832)
  have hNoExt : ∀ pc, cfg.prog.externAt? pc = none := fun _ => rfl
  have hVgMax : Pure.MAX_MALLOC_REQ + 65536 ≤ vg.maxVmaBytes := by
    have : Pure.MAX_MALLOC_REQ + 65536 ≤ 2 ^ 36 := by decide
    omega
  have hMallocOpen := core_malloc_open (auxvPtr := auxvPtr) (rand16 := rand16)
    (secureByte := secureByte) (maxReq := maxReq) hPl hLh hvg hMaxReq hRandUnique td
  have hImplMalloc : ∀ p s,
      FnSpecAt cfg (pl.symAddr "__libc_malloc_impl") Ctx
        (mallocFnSpec (MallocngX86Heap ghost vg pl tp γ) (MallocngX86Block ghost γ)
          p s coreStack maxReq) := fun p s =>
    fnSpecAt_withStackNeed (by dsimp only [mallocFnSpec]; omega)
      (malloc_closed_of_open (ghost := ghost) (γ := γ) (tp := tp)
        (fun st pe se => hMallocOpen (p + pe) (s + se) st))
  have hImplMallocZero : ∀ p s,
      FnSpecAt cfg (pl.symAddr "__libc_malloc_impl") Ctx
        (mallocZeroFnSpec (MallocngX86Heap ghost vg pl tp γ) (MallocngX86Block ghost γ)
          p s coreStack) := fun p s =>
    fnSpecAt_withStackNeed (by dsimp only [mallocZeroFnSpec]; omega)
      (malloc_zero_closed_of_open (ghost := ghost) (γ := γ) (tp := tp) (stackNeed := mallocStack)
        (fun st pe se => by
          rw [hPl.sym_libc_malloc_impl]
          exact libc_malloc_impl_zero_open_fnSpecAt (runCfg := cfg) (vg := vg) (pl := pl) (ctx := Ctx)
            (physAvail := p + pe) (slotsAvail := s + se) (st := st)
            (unlockStack := td.unlockStack) (allocSlotStack := 688)
            (stackNeed := mallocStack)
            hNoExt hPl
            (X86.Entails.trans coreCtx_core core_code_mallocImpl)
            (X86.Entails.trans coreCtx_rodata rodata_db3108)
            (X86.Entails.trans coreCtx_rodata rodata_sc)
            coreCtx_mt0
            (FnSpecAt.mono_ctx coreCtx_deps td.unlock_sysv6)
            (fun sc' _ _ hNeed _ _ =>
              core_alloc_slot_open (auxvPtr := auxvPtr) (rand16 := rand16) (secureByte := secureByte)
                hPl hLh hvg hRandUnique td sc' 0 (p + pe) (s + se) st hNeed)
            hLh.ndef_db3108 hLh.ndef_sc hLh.ndef_libc hLh.ndef_ctx hLh.ndef_lockData
            hLh.ndef_unlock hLh.ndef_errno hLh.ndef_mmap hPl.ndef_alloc_meta
            hLh.ndef_lockFn hLh.ndef_munmap hLh.ndef_allocSlot
            (by omega) (by omega)))
  have hUnlockFree : FnSpecAt cfg (pl.symAddr "__unlock") Ctx
      { unlockNoopFnSpec (pl.atomAddr malloc_lockAtomId) freeCalleeStack with tls := some tp } :=
    fnSpecAt_withStackNeed (by dsimp only [unlockNoopFnSpec]; omega) (FnSpecAt.mono_ctx coreCtx_deps td.unlock_ret2)
  have hErrnoFree : FnSpecAt cfg (pl.symAddr "___errno_location") Ctx
      { errnoLocationFnSpec tp with stackNeed := freeCalleeStack, tls := some tp } :=
    fnSpecAt_withStackNeed (by dsimp only [errnoLocationFnSpec]; omega)
      (FnSpecAt.mono_ctx coreCtx_deps (td.errno_internal_location_ok hPl))
  have hMunmapFree : ∀ (addr : BitVec 64) (len : Nat) (Preg : X86.SepProp),
      X86.MunmapRegion Preg addr (AsmCore.pageAlignUp len) len →
      FnSpecAt cfg (pl.symAddr "munmap") Ctx
        { munmapVmaExactFnSpecAt vg addr len Preg len with stackNeed := freeCalleeStack, tls := some tp } :=
    fun addr len Preg hReg =>
      fnSpecAt_withStackNeed (by dsimp only [munmapVmaExactFnSpecAt]; omega)
        (fnSpecAt_add_tls (s := munmapVmaExactFnSpecAt vg addr len Preg len) (tp := tp)
          (FnSpecAt.mono_ctx coreCtx_deps (td.munmap_vma_exact addr len Preg len hReg)))
  have hImplFree : ∀ ptr req p s,
      FnSpecAt cfg (pl.symAddr "__libc_free") Ctx
        (freeFnSpec (MallocngX86Heap ghost vg pl tp γ) (MallocngX86Block ghost γ)
          ptr req p s coreStack) := fun ptr req p s => by
    rw [hPl.sym_libc_free]
    exact fnSpecAt_withStackNeed (by dsimp only [freeFnSpec]; omega)
      (libc_free_closed_heap_fnSpecAt (runCfg := cfg) (vg := vg) (pl := pl) (tp := tp)
        (ghost := ghost) (γ := γ) (ctx := Ctx) (ptr := ptr) (req := req)
        (physAvail := p) (slotsAvail := s) (calleeStack := freeCalleeStack)
        (by omega) hNoExt hPl coreCtx_tls
        (X86.Entails.trans coreCtx_core core_code_libcFree)
        (X86.Entails.trans coreCtx_core core_code_ntf)
        (X86.Entails.trans coreCtx_rodata rodata_sc)
        coreCtx_mt0 hLh.ndef_ctx hLh.ndef_sc hLh.ndef_libc hLh.ndef_lockData hLh.ndef_ntf
        hLh.ndef_unlock hLh.ndef_errno hLh.ndef_munmap hLh.ndef_lockFn
        hUnlockFree hErrnoFree hMunmapFree)
  have hImplReallocNull : ∀ p s,
      FnSpecAt cfg (pl.symAddr "__libc_realloc") Ctx
        (reallocNullFnSpec (MallocngX86Heap ghost vg pl tp γ) (MallocngX86Block ghost γ)
          p s coreStack maxReq) := fun p s => by
    rw [hPl.sym_libc_realloc]
    exact fnSpecAt_withStackNeed (by dsimp only [reallocNullFnSpec]; omega)
      (Realloc.libc_realloc_null_fnSpecAt (runCfg := cfg) (pl := pl) (ctx := Ctx)
        (Heap := MallocngX86Heap ghost vg pl tp γ) (Block := MallocngX86Block ghost γ)
        (physAvail := p) (slotsAvail := s) (mallocStackNeed := mallocStack) (maxReq := maxReq)
        hNoExt (X86.Entails.trans coreCtx_core core_code_libcRealloc)
        hLh.ndef_ctx hLh.ndef_sc hLh.ndef_db3475 hPl.ndef_libc_malloc_impl
        hLh.ndef_errno hLh.ndef_mremap hLh.ndef_memcpy hPl.ndef_libc_free
        (malloc_closed_of_open (ghost := ghost) (γ := γ) (tp := tp)
          (fun st pe se => hMallocOpen (p + pe) (s + se) st)))
  have hImplReallocGrow : ∀ ptr bs oldReq p s,
      FnSpecAt cfg (pl.symAddr "__libc_realloc") Ctx
        (reallocGrowFnSpec (MallocngX86Heap ghost vg pl tp γ) (MallocngX86Block ghost γ)
          ptr bs oldReq p s coreStack maxReq) := fun ptr bs oldReq p s => by
    rw [hPl.sym_libc_realloc]
    exact realloc_grow_closed_of_open (ghost := ghost) (γ := γ) (tp := tp) coreCtx_tls
      (fun st pe se gPos idx oldAid offUnits hgPos =>
        Realloc.libc_realloc_grow_open_fnSpecAt (runCfg := cfg) (vg := vg) (pl := pl) (ctx := Ctx)
          (tp := tp) (ptr := ptr) (bs := bs) (oldReq := oldReq)
          (physAvail := p + pe) (slotsAvail := s + se) (st := st)
          (gPos := gPos) (idx := idx) (oldAid := oldAid) (offUnits := offUnits) (hgPos := hgPos)
          (sn := coreStack) (mremapStack := 160) (mallocStack := mallocStack)
          (memcpyStack := 0) (freeStack := freeCalleeStack + 48) (maxReq := maxReq)
          hNoExt hPl
          (X86.Entails.trans coreCtx_core core_code_libcRealloc)
          (X86.Entails.trans coreCtx_rodata rodata_sc)
          (X86.Entails.trans coreCtx_rodata rodata_db3475)
          hLh.ndef_ctx hLh.ndef_sc hLh.ndef_db3475 hPl.ndef_libc_malloc_impl
          hLh.ndef_errno hLh.ndef_mremap hLh.ndef_memcpy hPl.ndef_libc_free
          hMaxReq hVgMax (by omega) (by omega) (by omega) (by omega) (by omega)
          (fun oldAddr oldSize newSize mbs =>
            FnSpecAt.mono_ctx coreCtx_deps
              (td.mremap_internal_maymove_vma hPl oldAddr oldSize newSize mbs))
          (hMallocOpen (p + pe) (s + se) st)
          (fun newPtr bsAll =>
            fnSpecAt_add_tls (tp := tp)
              (FnSpecAt.mono_ctx coreCtx_deps (td.memcpy_uninit_ok newPtr ptr .full bsAll)))
          (fun st1 gPos1 idx1 off1 phys1 slots1 hg1 => by
            rw [hPl.sym_libc_free]
            exact libc_free_closed_fnSpecAt hg1 (by omega) hNoExt hPl
              (X86.Entails.trans coreCtx_core core_code_libcFree)
              (X86.Entails.trans coreCtx_core core_code_ntf)
              (X86.Entails.trans coreCtx_rodata rodata_sc)
              coreCtx_mt0 hLh.ndef_ctx hLh.ndef_sc hLh.ndef_libc hLh.ndef_lockData hLh.ndef_ntf
              hLh.ndef_unlock hLh.ndef_errno hLh.ndef_munmap hLh.ndef_lockFn
              hUnlockFree hErrnoFree hMunmapFree))
  MallocngX86Iface.ofCore
    (cfg := cfg) (pl := pl) (Ctx := Ctx)
    (Heap := MallocngX86Heap ghost vg pl tp γ) (Block := MallocngX86Block ghost γ)
    (coreStack := coreStack) (maxReq := maxReq)
    rfl hPl coreCtx_core hLh.ndef_implWeak
    (fun hp hs => mallocngX86Heap_mono ghost vg pl tp γ hp hs)
    (mallocngX86Block_align ghost γ)
    hImplMalloc hImplMallocZero hImplFree hImplReallocNull hImplReallocGrow

@[simp] public theorem mkMallocngX86CoreIface_Ctx
    {onExit : AsmCore.Process.ProcessOutcome → Prop}
    {oom : X86.State → Prop} {onFault : String → Prop}
    {vg : VaGranularity} {pl : LinkPlacement}
    {tp auxvPtr randPtr : BitVec 64} {auxvPairs : List (BitVec 64 × BitVec 64)}
    {rand16 : List (BitVec 8)} {secureByte : BitVec 8} {maxReq : Nat}
    (ghost : X86GhostNatMapOps) (γ : ghost.GName)
    (hPl : MallocngX86Placement pl) (hLh : MallocngX86CoreLinkHyps pl)
    (hvg : 2 ^ 36 ≤ vg.maxVmaBytes) (hMaxReq : maxReq ≤ Pure.MAX_MALLOC_REQ)
    (hRandUnique : ∀ v, (25#64, v) ∈ auxvPairs → v = randPtr)
    (td : MallocngX86CoreTurnkeyDeps vg (pureMemCfg onExit oom onFault) pl tp) :
    (mkMallocngX86CoreIface (auxvPtr := auxvPtr) (rand16 := rand16) (secureByte := secureByte)
      (maxReq := maxReq) ghost γ hPl hLh hvg hMaxReq hRandUnique td).Ctx =
      MallocngX86CoreTurnkeyCtx pl tp auxvPtr randPtr auxvPairs rand16 secureByte td.Ctx := by
  unfold mkMallocngX86CoreIface; exact MallocngX86Iface.ofCore_Ctx ..

@[simp] public theorem mkMallocngX86CoreIface_Heap
    {onExit : AsmCore.Process.ProcessOutcome → Prop}
    {oom : X86.State → Prop} {onFault : String → Prop}
    {vg : VaGranularity} {pl : LinkPlacement}
    {tp auxvPtr randPtr : BitVec 64} {auxvPairs : List (BitVec 64 × BitVec 64)}
    {rand16 : List (BitVec 8)} {secureByte : BitVec 8} {maxReq : Nat}
    (ghost : X86GhostNatMapOps) (γ : ghost.GName)
    (hPl : MallocngX86Placement pl) (hLh : MallocngX86CoreLinkHyps pl)
    (hvg : 2 ^ 36 ≤ vg.maxVmaBytes) (hMaxReq : maxReq ≤ Pure.MAX_MALLOC_REQ)
    (hRandUnique : ∀ v, (25#64, v) ∈ auxvPairs → v = randPtr)
    (td : MallocngX86CoreTurnkeyDeps vg (pureMemCfg onExit oom onFault) pl tp) :
    (mkMallocngX86CoreIface (auxvPtr := auxvPtr) (rand16 := rand16) (secureByte := secureByte)
      (maxReq := maxReq) ghost γ hPl hLh hvg hMaxReq hRandUnique td).Heap =
      MallocngX86Heap ghost vg pl tp γ := by
  unfold mkMallocngX86CoreIface; exact MallocngX86Iface.ofCore_Heap ..

@[simp] public theorem mkMallocngX86CoreIface_Block
    {onExit : AsmCore.Process.ProcessOutcome → Prop}
    {oom : X86.State → Prop} {onFault : String → Prop}
    {vg : VaGranularity} {pl : LinkPlacement}
    {tp auxvPtr randPtr : BitVec 64} {auxvPairs : List (BitVec 64 × BitVec 64)}
    {rand16 : List (BitVec 8)} {secureByte : BitVec 8} {maxReq : Nat}
    (ghost : X86GhostNatMapOps) (γ : ghost.GName)
    (hPl : MallocngX86Placement pl) (hLh : MallocngX86CoreLinkHyps pl)
    (hvg : 2 ^ 36 ≤ vg.maxVmaBytes) (hMaxReq : maxReq ≤ Pure.MAX_MALLOC_REQ)
    (hRandUnique : ∀ v, (25#64, v) ∈ auxvPairs → v = randPtr)
    (td : MallocngX86CoreTurnkeyDeps vg (pureMemCfg onExit oom onFault) pl tp) :
    (mkMallocngX86CoreIface (auxvPtr := auxvPtr) (rand16 := rand16) (secureByte := secureByte)
      (maxReq := maxReq) ghost γ hPl hLh hvg hMaxReq hRandUnique td).Block =
      MallocngX86Block ghost γ := by
  unfold mkMallocngX86CoreIface; exact MallocngX86Iface.ofCore_Block ..

@[simp] public theorem mkMallocngX86CoreIface_stackNeed
    {onExit : AsmCore.Process.ProcessOutcome → Prop}
    {oom : X86.State → Prop} {onFault : String → Prop}
    {vg : VaGranularity} {pl : LinkPlacement}
    {tp auxvPtr randPtr : BitVec 64} {auxvPairs : List (BitVec 64 × BitVec 64)}
    {rand16 : List (BitVec 8)} {secureByte : BitVec 8} {maxReq : Nat}
    (ghost : X86GhostNatMapOps) (γ : ghost.GName)
    (hPl : MallocngX86Placement pl) (hLh : MallocngX86CoreLinkHyps pl)
    (hvg : 2 ^ 36 ≤ vg.maxVmaBytes) (hMaxReq : maxReq ≤ Pure.MAX_MALLOC_REQ)
    (hRandUnique : ∀ v, (25#64, v) ∈ auxvPairs → v = randPtr)
    (td : MallocngX86CoreTurnkeyDeps vg (pureMemCfg onExit oom onFault) pl tp) :
    (mkMallocngX86CoreIface (auxvPtr := auxvPtr) (rand16 := rand16) (secureByte := secureByte)
      (maxReq := maxReq) ghost γ hPl hLh hvg hMaxReq hRandUnique td).stackNeed =
      max 912 (td.unlockStack + 832) := by
  unfold mkMallocngX86CoreIface; exact MallocngX86Iface.ofCore_stackNeed ..

@[simp] public theorem mkMallocngX86CoreIface_maxReq
    {onExit : AsmCore.Process.ProcessOutcome → Prop}
    {oom : X86.State → Prop} {onFault : String → Prop}
    {vg : VaGranularity} {pl : LinkPlacement}
    {tp auxvPtr randPtr : BitVec 64} {auxvPairs : List (BitVec 64 × BitVec 64)}
    {rand16 : List (BitVec 8)} {secureByte : BitVec 8} {maxReq : Nat}
    (ghost : X86GhostNatMapOps) (γ : ghost.GName)
    (hPl : MallocngX86Placement pl) (hLh : MallocngX86CoreLinkHyps pl)
    (hvg : 2 ^ 36 ≤ vg.maxVmaBytes) (hMaxReq : maxReq ≤ Pure.MAX_MALLOC_REQ)
    (hRandUnique : ∀ v, (25#64, v) ∈ auxvPairs → v = randPtr)
    (td : MallocngX86CoreTurnkeyDeps vg (pureMemCfg onExit oom onFault) pl tp) :
    (mkMallocngX86CoreIface (auxvPtr := auxvPtr) (rand16 := rand16) (secureByte := secureByte)
      (maxReq := maxReq) ghost γ hPl hLh hvg hMaxReq hRandUnique td).maxReq = maxReq := by
  unfold mkMallocngX86CoreIface; exact MallocngX86Iface.ofCore_maxReq ..

/-- Turnkey `.oomAllowed` core `MallocngX86OomIface` constructor wiring ONLY the 9 core verified
    x86-64 `mallocng` code atoms and 5 `.rodata` tables over `MallocngX86Placement` and the 7 core
    runtime deps (requires only an `.oomAllowed` budget-refill witness `hHeapInf`). -/
public def mkMallocngX86CoreOomIface
    {onExit : AsmCore.Process.ProcessOutcome → Prop}
    {oom : X86.State → Prop} {onFault : String → Prop}
    {vg : VaGranularity} {pl : LinkPlacement}
    {tp auxvPtr randPtr : BitVec 64} {auxvPairs : List (BitVec 64 × BitVec 64)}
    {rand16 : List (BitVec 8)} {secureByte : BitVec 8}
    {maxReq : Nat}
    (ghost : X86GhostNatMapOps := X86.ghostNatMapOps) (γ : ghost.GName)
    (hPl : MallocngX86Placement pl)
    (hLh : MallocngX86CoreLinkHyps pl)
    (hvg : 2 ^ 36 ≤ vg.maxVmaBytes)
    (hMaxReq : maxReq ≤ Pure.MAX_MALLOC_REQ)
    (hRandUnique : ∀ v, (25#64, v) ∈ auxvPairs → v = randPtr)
    (td : MallocngX86CoreTurnkeyDeps vg (pureMemCfg onExit oom onFault) pl tp)
    (hHeapInf : ∀ (p s : Nat),
      (∃ₛ p' s', MallocngX86Heap ghost vg pl tp γ p' s') ⊢ MallocngX86Heap ghost vg pl tp γ p s) :
    MallocngX86OomIface (pureMemCfg onExit oom onFault) pl :=
  (mkMallocngX86CoreIface (auxvPtr := auxvPtr) (rand16 := rand16) (secureByte := secureByte)
    (maxReq := maxReq) ghost γ hPl hLh hvg hMaxReq hRandUnique td).toOomIface (by
      rw [mkMallocngX86CoreIface_Heap]; exact hHeapInf)

@[simp] public theorem mkMallocngX86CoreOomIface_Ctx
    {onExit : AsmCore.Process.ProcessOutcome → Prop}
    {oom : X86.State → Prop} {onFault : String → Prop}
    {vg : VaGranularity} {pl : LinkPlacement}
    {tp auxvPtr randPtr : BitVec 64} {auxvPairs : List (BitVec 64 × BitVec 64)}
    {rand16 : List (BitVec 8)} {secureByte : BitVec 8} {maxReq : Nat}
    (ghost : X86GhostNatMapOps) (γ : ghost.GName)
    (hPl : MallocngX86Placement pl) (hLh : MallocngX86CoreLinkHyps pl)
    (hvg : 2 ^ 36 ≤ vg.maxVmaBytes) (hMaxReq : maxReq ≤ Pure.MAX_MALLOC_REQ)
    (hRandUnique : ∀ v, (25#64, v) ∈ auxvPairs → v = randPtr)
    (td : MallocngX86CoreTurnkeyDeps vg (pureMemCfg onExit oom onFault) pl tp)
    (hHeapInf : ∀ (p s : Nat),
      (∃ₛ p' s', MallocngX86Heap ghost vg pl tp γ p' s') ⊢ MallocngX86Heap ghost vg pl tp γ p s) :
    (mkMallocngX86CoreOomIface (auxvPtr := auxvPtr) (rand16 := rand16) (secureByte := secureByte)
      (maxReq := maxReq) ghost γ hPl hLh hvg hMaxReq hRandUnique td hHeapInf).Ctx =
      MallocngX86CoreTurnkeyCtx pl tp auxvPtr randPtr auxvPairs rand16 secureByte td.Ctx := by
  unfold mkMallocngX86CoreOomIface
  rw [MallocngX86Iface.toOomIface_Ctx, mkMallocngX86CoreIface_Ctx]

@[simp] public theorem mkMallocngX86CoreOomIface_Heap
    {onExit : AsmCore.Process.ProcessOutcome → Prop}
    {oom : X86.State → Prop} {onFault : String → Prop}
    {vg : VaGranularity} {pl : LinkPlacement}
    {tp auxvPtr randPtr : BitVec 64} {auxvPairs : List (BitVec 64 × BitVec 64)}
    {rand16 : List (BitVec 8)} {secureByte : BitVec 8} {maxReq : Nat}
    (ghost : X86GhostNatMapOps) (γ : ghost.GName)
    (hPl : MallocngX86Placement pl) (hLh : MallocngX86CoreLinkHyps pl)
    (hvg : 2 ^ 36 ≤ vg.maxVmaBytes) (hMaxReq : maxReq ≤ Pure.MAX_MALLOC_REQ)
    (hRandUnique : ∀ v, (25#64, v) ∈ auxvPairs → v = randPtr)
    (td : MallocngX86CoreTurnkeyDeps vg (pureMemCfg onExit oom onFault) pl tp)
    (hHeapInf : ∀ (p s : Nat),
      (∃ₛ p' s', MallocngX86Heap ghost vg pl tp γ p' s') ⊢ MallocngX86Heap ghost vg pl tp γ p s) :
    (mkMallocngX86CoreOomIface (auxvPtr := auxvPtr) (rand16 := rand16) (secureByte := secureByte)
      (maxReq := maxReq) ghost γ hPl hLh hvg hMaxReq hRandUnique td hHeapInf).Heap =
      (∃ₛ p s, MallocngX86Heap ghost vg pl tp γ p s) := by
  unfold mkMallocngX86CoreOomIface
  rw [MallocngX86Iface.toOomIface_Heap, mkMallocngX86CoreIface_Heap]

@[simp] public theorem mkMallocngX86CoreOomIface_Block
    {onExit : AsmCore.Process.ProcessOutcome → Prop}
    {oom : X86.State → Prop} {onFault : String → Prop}
    {vg : VaGranularity} {pl : LinkPlacement}
    {tp auxvPtr randPtr : BitVec 64} {auxvPairs : List (BitVec 64 × BitVec 64)}
    {rand16 : List (BitVec 8)} {secureByte : BitVec 8} {maxReq : Nat}
    (ghost : X86GhostNatMapOps) (γ : ghost.GName)
    (hPl : MallocngX86Placement pl) (hLh : MallocngX86CoreLinkHyps pl)
    (hvg : 2 ^ 36 ≤ vg.maxVmaBytes) (hMaxReq : maxReq ≤ Pure.MAX_MALLOC_REQ)
    (hRandUnique : ∀ v, (25#64, v) ∈ auxvPairs → v = randPtr)
    (td : MallocngX86CoreTurnkeyDeps vg (pureMemCfg onExit oom onFault) pl tp)
    (hHeapInf : ∀ (p s : Nat),
      (∃ₛ p' s', MallocngX86Heap ghost vg pl tp γ p' s') ⊢ MallocngX86Heap ghost vg pl tp γ p s) :
    (mkMallocngX86CoreOomIface (auxvPtr := auxvPtr) (rand16 := rand16) (secureByte := secureByte)
      (maxReq := maxReq) ghost γ hPl hLh hvg hMaxReq hRandUnique td hHeapInf).Block =
      MallocngX86Block ghost γ := by
  unfold mkMallocngX86CoreOomIface
  rw [MallocngX86Iface.toOomIface_Block, mkMallocngX86CoreIface_Block]

@[simp] public theorem mkMallocngX86CoreOomIface_stackNeed
    {onExit : AsmCore.Process.ProcessOutcome → Prop}
    {oom : X86.State → Prop} {onFault : String → Prop}
    {vg : VaGranularity} {pl : LinkPlacement}
    {tp auxvPtr randPtr : BitVec 64} {auxvPairs : List (BitVec 64 × BitVec 64)}
    {rand16 : List (BitVec 8)} {secureByte : BitVec 8} {maxReq : Nat}
    (ghost : X86GhostNatMapOps) (γ : ghost.GName)
    (hPl : MallocngX86Placement pl) (hLh : MallocngX86CoreLinkHyps pl)
    (hvg : 2 ^ 36 ≤ vg.maxVmaBytes) (hMaxReq : maxReq ≤ Pure.MAX_MALLOC_REQ)
    (hRandUnique : ∀ v, (25#64, v) ∈ auxvPairs → v = randPtr)
    (td : MallocngX86CoreTurnkeyDeps vg (pureMemCfg onExit oom onFault) pl tp)
    (hHeapInf : ∀ (p s : Nat),
      (∃ₛ p' s', MallocngX86Heap ghost vg pl tp γ p' s') ⊢ MallocngX86Heap ghost vg pl tp γ p s) :
    (mkMallocngX86CoreOomIface (auxvPtr := auxvPtr) (rand16 := rand16) (secureByte := secureByte)
      (maxReq := maxReq) ghost γ hPl hLh hvg hMaxReq hRandUnique td hHeapInf).stackNeed =
      max 912 (td.unlockStack + 832) := by
  unfold mkMallocngX86CoreOomIface
  rw [MallocngX86Iface.toOomIface_stackNeed, mkMallocngX86CoreIface_stackNeed]

@[simp] public theorem mkMallocngX86CoreOomIface_maxReq
    {onExit : AsmCore.Process.ProcessOutcome → Prop}
    {oom : X86.State → Prop} {onFault : String → Prop}
    {vg : VaGranularity} {pl : LinkPlacement}
    {tp auxvPtr randPtr : BitVec 64} {auxvPairs : List (BitVec 64 × BitVec 64)}
    {rand16 : List (BitVec 8)} {secureByte : BitVec 8} {maxReq : Nat}
    (ghost : X86GhostNatMapOps) (γ : ghost.GName)
    (hPl : MallocngX86Placement pl) (hLh : MallocngX86CoreLinkHyps pl)
    (hvg : 2 ^ 36 ≤ vg.maxVmaBytes) (hMaxReq : maxReq ≤ Pure.MAX_MALLOC_REQ)
    (hRandUnique : ∀ v, (25#64, v) ∈ auxvPairs → v = randPtr)
    (td : MallocngX86CoreTurnkeyDeps vg (pureMemCfg onExit oom onFault) pl tp)
    (hHeapInf : ∀ (p s : Nat),
      (∃ₛ p' s', MallocngX86Heap ghost vg pl tp γ p' s') ⊢ MallocngX86Heap ghost vg pl tp γ p s) :
    (mkMallocngX86CoreOomIface (auxvPtr := auxvPtr) (rand16 := rand16) (secureByte := secureByte)
      (maxReq := maxReq) ghost γ hPl hLh hvg hMaxReq hRandUnique td hHeapInf).maxReq =
      maxReq := by
  unfold mkMallocngX86CoreOomIface
  rw [MallocngX86Iface.toOomIface_maxReq, mkMallocngX86CoreIface_maxReq]

private theorem turnkeyCtx_to_core {pl : LinkPlacement} {tp auxvPtr randPtr : BitVec 64}
    {auxvPairs : List (BitVec 64 × BitVec 64)} {rand16 : List (BitVec 8)}
    {secureByte : BitVec 8} {depsCtx : X86.SepProp} [X86.SepPersistent depsCtx] :
    MallocngX86TurnkeyCtx pl tp auxvPtr randPtr auxvPairs rand16 secureByte depsCtx ⊢
      MallocngX86CoreTurnkeyCtx pl tp auxvPtr randPtr auxvPairs rand16 secureByte depsCtx := by
  unfold MallocngX86CoreTurnkeyCtx
  exact fnSpecAt_ctx_dup (X86.Entails.trans ctx_loaded loaded_core)
    (fnSpecAt_ctx_dup (X86.Entails.trans ctx_loaded loaded_rodata)
      (fnSpecAt_ctx_dup ctx_libcAuxv (fnSpecAt_ctx_dup ctx_tls ctx_deps)))

/-- Turnkey budgeted `MallocngX86ExtIface` constructor wiring ALL 19 verified x86-64 `mallocng` atoms
    (`malloc`, `__libc_malloc_impl`, `__malloc_alloc_meta`, `alloc_slot`, `free`, `__libc_free`,
    `nontrivial_free`, `realloc`, `__libc_realloc`, `calloc`, `aligned_alloc`, `malloc_usable_size`,
    and weak `__malloc_allzerop`), with zero open internal allocator obligations. -/
public def mkMallocngX86Iface
    {onExit : AsmCore.Process.ProcessOutcome → Prop}
    {oom : X86.State → Prop} {onFault : String → Prop}
    {vg : VaGranularity} {pl : LinkPlacement}
    {tp auxvPtr randPtr : BitVec 64} {auxvPairs : List (BitVec 64 × BitVec 64)}
    {rand16 : List (BitVec 8)} {secureByte : BitVec 8}
    {maxReq : Nat}
    (ghost : X86GhostNatMapOps := X86.ghostNatMapOps) (γ : ghost.GName)
    (hPl : MallocngX86ExtPlacement pl)
    (hLh : MallocngX86LinkHyps pl)
    (hvg : 2 ^ 36 ≤ vg.maxVmaBytes)
    (hMaxReq : maxReq ≤ Pure.MAX_MALLOC_REQ)
    (hRandUnique : ∀ v, (25#64, v) ∈ auxvPairs → v = randPtr)
    (td : MallocngX86TurnkeyDeps vg (pureMemCfg onExit oom onFault) pl tp) :
    MallocngX86ExtIface (pureMemCfg onExit oom onFault) pl :=
  let cfg := pureMemCfg onExit oom onFault
  let Ctx := MallocngX86TurnkeyCtx pl tp auxvPtr randPtr auxvPairs rand16 secureByte td.deps.Ctx
  let Heap := MallocngX86Heap ghost vg pl tp γ
  let Block := MallocngX86Block ghost γ
  let mallocStack := max 752 (64 + td.unlockStack)
  let coreStack := max 912 (td.unlockStack + 832)
  let sn := coreStack + 32
  have hSnGe : coreStack ≤ sn := by omega
  have hNoExt : ∀ pc, cfg.prog.externAt? pc = none := fun _ => rfl
  have hCoreCtx : Ctx ⊢ MallocngX86CoreTurnkeyCtx pl tp auxvPtr randPtr auxvPairs rand16 secureByte td.deps.Ctx :=
    turnkeyCtx_to_core
  let core : MallocngX86Iface cfg pl :=
    mkMallocngX86CoreIface (auxvPtr := auxvPtr) (rand16 := rand16) (secureByte := secureByte)
      (maxReq := maxReq) ghost γ hPl.toMallocngX86Placement hLh.toMallocngX86CoreLinkHyps
      hvg hMaxReq hRandUnique td.toCore
  have hCtxEq : core.Ctx = MallocngX86CoreTurnkeyCtx pl tp auxvPtr randPtr auxvPairs rand16 secureByte td.deps.Ctx :=
    mkMallocngX86CoreIface_Ctx (auxvPtr := auxvPtr) (rand16 := rand16) (secureByte := secureByte)
      (maxReq := maxReq) ghost γ hPl.toMallocngX86Placement hLh.toMallocngX86CoreLinkHyps
      hvg hMaxReq hRandUnique td.toCore
  have hHeapEq : core.Heap = Heap :=
    mkMallocngX86CoreIface_Heap (auxvPtr := auxvPtr) (rand16 := rand16) (secureByte := secureByte)
      (maxReq := maxReq) ghost γ hPl.toMallocngX86Placement hLh.toMallocngX86CoreLinkHyps
      hvg hMaxReq hRandUnique td.toCore
  have hBlockEq : core.Block = Block :=
    mkMallocngX86CoreIface_Block (auxvPtr := auxvPtr) (rand16 := rand16) (secureByte := secureByte)
      (maxReq := maxReq) ghost γ hPl.toMallocngX86Placement hLh.toMallocngX86CoreLinkHyps
      hvg hMaxReq hRandUnique td.toCore
  have hStackEq : core.stackNeed = coreStack :=
    mkMallocngX86CoreIface_stackNeed (auxvPtr := auxvPtr) (rand16 := rand16) (secureByte := secureByte)
      (maxReq := maxReq) ghost γ hPl.toMallocngX86Placement hLh.toMallocngX86CoreLinkHyps
      hvg hMaxReq hRandUnique td.toCore
  have hMaxEq : core.maxReq = maxReq :=
    mkMallocngX86CoreIface_maxReq (auxvPtr := auxvPtr) (rand16 := rand16) (secureByte := secureByte)
      (maxReq := maxReq) ghost γ hPl.toMallocngX86Placement hLh.toMallocngX86CoreLinkHyps
      hvg hMaxReq hRandUnique td.toCore
  have hCallocCode : Ctx ⊢ CodeAtomLoaded callocAtom pl :=
    X86.Entails.trans ctx_loaded
      (X86.Entails.trans (X86.sepConj_elim_right _ _)
        (X86.Entails.trans (X86.sepConj_elim_right _ _) (X86.sepConj_elim_left _ _)))
  have hMallocCore : ∀ p s,
      FnSpecAt cfg (pl.symAddr "malloc") Ctx (mallocFnSpec Heap Block p s coreStack maxReq) := fun p s => by
    rw [← hHeapEq, ← hBlockEq, ← hStackEq, ← hMaxEq]
    exact FnSpecAt.mono_ctx (by rw [hCtxEq]; exact hCoreCtx) (core.malloc_ok p s)
  have hMallocOpen : ∀ p s st,
      FnSpecAt cfg (pl.symAddr "__libc_malloc_impl") Ctx
        (mallocOpenResFnSpec x86VmResources vg pl p s st
          (AllocatorExtraInv p st) (mallocImplAllocExtraPost st) mallocStack maxReq) := fun p s st =>
    FnSpecAt.mono_ctx hCoreCtx
      (core_malloc_open (auxvPtr := auxvPtr) (rand16 := rand16) (secureByte := secureByte)
        (maxReq := maxReq) hPl.toMallocngX86Placement hLh.toMallocngX86CoreLinkHyps
        hvg hMaxReq hRandUnique td.toCore p s st)
  { Ctx := Ctx
    ctx_pers := inferInstance
    Heap := Heap
    Block := Block
    stackNeed := sn
    maxReq := maxReq
    heap_mono := fun hp hs => mallocngX86Heap_mono ghost vg pl tp γ hp hs
    block_align := mallocngX86Block_align ghost γ
    malloc_ok := fun p s =>
      fnSpecAt_withStackNeed (by dsimp only [mallocFnSpec]; exact hSnGe) (hMallocCore p s)
    malloc_zero_ok := fun p s => by
      have h0 : FnSpecAt cfg (pl.symAddr "malloc") Ctx (mallocZeroFnSpec Heap Block p s coreStack) := by
        rw [← hHeapEq, ← hBlockEq, ← hStackEq]
        exact FnSpecAt.mono_ctx (by rw [hCtxEq]; exact hCoreCtx) (core.malloc_zero_ok p s)
      exact fnSpecAt_withStackNeed (by dsimp only [mallocZeroFnSpec]; exact hSnGe) h0
    free_null_ok := by
      have h0 : FnSpecAt cfg (pl.symAddr "free") Ctx (freeNullFnSpec coreStack) := by
        rw [← hStackEq]
        exact FnSpecAt.mono_ctx (by rw [hCtxEq]; exact hCoreCtx) core.free_null_ok
      exact fnSpecAt_withStackNeed (by dsimp only [freeNullFnSpec]; exact hSnGe) h0
    free_ok := fun ptr req p s => by
      have h0 : FnSpecAt cfg (pl.symAddr "free") Ctx (freeFnSpec Heap Block ptr req p s coreStack) := by
        rw [← hHeapEq, ← hBlockEq, ← hStackEq]
        exact FnSpecAt.mono_ctx (by rw [hCtxEq]; exact hCoreCtx) (core.free_ok ptr req p s)
      exact fnSpecAt_withStackNeed (by dsimp only [freeFnSpec]; exact hSnGe) h0
    realloc_null_ok := fun p s => by
      have h0 : FnSpecAt cfg (pl.symAddr "realloc") Ctx (reallocNullFnSpec Heap Block p s coreStack maxReq) := by
        rw [← hHeapEq, ← hBlockEq, ← hStackEq, ← hMaxEq]
        exact FnSpecAt.mono_ctx (by rw [hCtxEq]; exact hCoreCtx) (core.realloc_null_ok p s)
      exact fnSpecAt_withStackNeed (by dsimp only [reallocNullFnSpec]; exact hSnGe) h0
    realloc_grow_ok := fun ptr bs oldReq p s => by
      have h0 : FnSpecAt cfg (pl.symAddr "realloc") Ctx
          (reallocGrowFnSpec Heap Block ptr bs oldReq p s coreStack maxReq) := by
        rw [← hHeapEq, ← hBlockEq, ← hStackEq, ← hMaxEq]
        exact FnSpecAt.mono_ctx (by rw [hCtxEq]; exact hCoreCtx) (core.realloc_grow_ok ptr bs oldReq p s)
      exact fnSpecAt_withStackNeed (by dsimp only [reallocGrowFnSpec]; exact hSnGe) h0
    calloc_ok := fun p s => by
      rw [hPl.sym_calloc]
      exact calloc_of_malloc_weak_allzerop_fnSpecAt rfl hCallocCode ctx_weakAllzerop
        hLh.sym_weakAllzerop ctx_replaced hLh.ndef_malloc hLh.ndef_memset hLh.ndef_errno
        hLh.ndef_allzeropWeak hLh.ndef_replaced (hMallocCore p s)
        (fun dst len => FnSpecAt.mono_ctx ctx_deps (td.deps.memset_uninit_ok dst 0#8 len))
    aligned_alloc_ok := fun p s => by
      rw [hPl.sym_aligned_alloc]
      exact fnSpecAt_withStackNeed (by dsimp only [alignedAllocFnSpec]; omega)
        (aligned_alloc_closed_of_open (ghost := ghost) (γ := γ) (tp := tp)
          (stackNeed := 32 + mallocStack)
          (fun st pe se =>
            aligned_alloc_small_open_fnSpecAt (runCfg := cfg) (vm := x86VmResources)
              (vg := vg) (pl := pl) (ctx := Ctx) (qRep := .discarded)
              (physAvail := p + pe) (slotsAvail := s + se) (mallocStackNeed := mallocStack)
              (maxReq := maxReq) (st := st)
              hNoExt hPl hMaxReq
              (X86.Entails.trans ctx_loaded loaded_code_alignedAlloc)
              (X86.Entails.trans ctx_loaded loaded_rodata_sc)
              ctx_replaced hPl.ndef_libc_malloc_impl hLh.ndef_errno
              hLh.ndef_replaced hLh.ndef_alignedReplaced hLh.ndef_ctx hLh.ndef_sc
              (hMallocOpen (p + pe) (s + se) st)))
    malloc_usable_size_null_ok := by
      rw [hPl.sym_malloc_usable_size]
      exact FnSpecAt.mono_ctx (X86.Entails.trans ctx_loaded loaded_code_usableSize)
        (malloc_usable_size_null_fnSpecAt rfl sn)
    malloc_usable_size_ok := fun ptr req p s => by
      rw [hPl.sym_malloc_usable_size]
      exact malloc_usable_size_closed_fnSpecAt (runCfg := cfg) (vg := vg) (pl := pl) (tp := tp)
        (ghost := ghost) (γ := γ) (ctx := Ctx) (ptr := ptr) (req := req)
        (physAvail := p) (slotsAvail := s) (stackNeed := sn)
        hNoExt hPl.toMallocngX86Placement
        (X86.Entails.trans ctx_loaded loaded_code_usableSize)
        (X86.Entails.trans ctx_loaded loaded_rodata_sc)
        hLh.ndef_ctx hLh.ndef_sc }

/-- Alias for `mkMallocngX86Iface` emphasizing that it returns the full `MallocngX86ExtIface`. -/
public abbrev mkMallocngX86ExtIface := @mkMallocngX86Iface

@[simp] public theorem mkMallocngX86Iface_Ctx
    {onExit : AsmCore.Process.ProcessOutcome → Prop}
    {oom : X86.State → Prop} {onFault : String → Prop}
    {vg : VaGranularity} {pl : LinkPlacement}
    {tp auxvPtr randPtr : BitVec 64} {auxvPairs : List (BitVec 64 × BitVec 64)}
    {rand16 : List (BitVec 8)} {secureByte : BitVec 8} {maxReq : Nat}
    (ghost : X86GhostNatMapOps) (γ : ghost.GName)
    (hPl : MallocngX86ExtPlacement pl) (hLh : MallocngX86LinkHyps pl)
    (hvg : 2 ^ 36 ≤ vg.maxVmaBytes) (hMaxReq : maxReq ≤ Pure.MAX_MALLOC_REQ)
    (hRandUnique : ∀ v, (25#64, v) ∈ auxvPairs → v = randPtr)
    (td : MallocngX86TurnkeyDeps vg (pureMemCfg onExit oom onFault) pl tp) :
    (mkMallocngX86Iface (auxvPtr := auxvPtr) (rand16 := rand16) (secureByte := secureByte)
      (maxReq := maxReq) ghost γ hPl hLh hvg hMaxReq hRandUnique td).Ctx =
      MallocngX86TurnkeyCtx pl tp auxvPtr randPtr auxvPairs rand16 secureByte td.deps.Ctx := by
  rfl

@[simp] public theorem mkMallocngX86Iface_Heap
    {onExit : AsmCore.Process.ProcessOutcome → Prop}
    {oom : X86.State → Prop} {onFault : String → Prop}
    {vg : VaGranularity} {pl : LinkPlacement}
    {tp auxvPtr randPtr : BitVec 64} {auxvPairs : List (BitVec 64 × BitVec 64)}
    {rand16 : List (BitVec 8)} {secureByte : BitVec 8} {maxReq : Nat}
    (ghost : X86GhostNatMapOps) (γ : ghost.GName)
    (hPl : MallocngX86ExtPlacement pl) (hLh : MallocngX86LinkHyps pl)
    (hvg : 2 ^ 36 ≤ vg.maxVmaBytes) (hMaxReq : maxReq ≤ Pure.MAX_MALLOC_REQ)
    (hRandUnique : ∀ v, (25#64, v) ∈ auxvPairs → v = randPtr)
    (td : MallocngX86TurnkeyDeps vg (pureMemCfg onExit oom onFault) pl tp) :
    (mkMallocngX86Iface (auxvPtr := auxvPtr) (rand16 := rand16) (secureByte := secureByte)
      (maxReq := maxReq) ghost γ hPl hLh hvg hMaxReq hRandUnique td).Heap =
      MallocngX86Heap ghost vg pl tp γ := by
  rfl

@[simp] public theorem mkMallocngX86Iface_Block
    {onExit : AsmCore.Process.ProcessOutcome → Prop}
    {oom : X86.State → Prop} {onFault : String → Prop}
    {vg : VaGranularity} {pl : LinkPlacement}
    {tp auxvPtr randPtr : BitVec 64} {auxvPairs : List (BitVec 64 × BitVec 64)}
    {rand16 : List (BitVec 8)} {secureByte : BitVec 8} {maxReq : Nat}
    (ghost : X86GhostNatMapOps) (γ : ghost.GName)
    (hPl : MallocngX86ExtPlacement pl) (hLh : MallocngX86LinkHyps pl)
    (hvg : 2 ^ 36 ≤ vg.maxVmaBytes) (hMaxReq : maxReq ≤ Pure.MAX_MALLOC_REQ)
    (hRandUnique : ∀ v, (25#64, v) ∈ auxvPairs → v = randPtr)
    (td : MallocngX86TurnkeyDeps vg (pureMemCfg onExit oom onFault) pl tp) :
    (mkMallocngX86Iface (auxvPtr := auxvPtr) (rand16 := rand16) (secureByte := secureByte)
      (maxReq := maxReq) ghost γ hPl hLh hvg hMaxReq hRandUnique td).Block =
      MallocngX86Block ghost γ := by
  rfl

@[simp] public theorem mkMallocngX86Iface_stackNeed
    {onExit : AsmCore.Process.ProcessOutcome → Prop}
    {oom : X86.State → Prop} {onFault : String → Prop}
    {vg : VaGranularity} {pl : LinkPlacement}
    {tp auxvPtr randPtr : BitVec 64} {auxvPairs : List (BitVec 64 × BitVec 64)}
    {rand16 : List (BitVec 8)} {secureByte : BitVec 8} {maxReq : Nat}
    (ghost : X86GhostNatMapOps) (γ : ghost.GName)
    (hPl : MallocngX86ExtPlacement pl) (hLh : MallocngX86LinkHyps pl)
    (hvg : 2 ^ 36 ≤ vg.maxVmaBytes) (hMaxReq : maxReq ≤ Pure.MAX_MALLOC_REQ)
    (hRandUnique : ∀ v, (25#64, v) ∈ auxvPairs → v = randPtr)
    (td : MallocngX86TurnkeyDeps vg (pureMemCfg onExit oom onFault) pl tp) :
    (mkMallocngX86Iface (auxvPtr := auxvPtr) (rand16 := rand16) (secureByte := secureByte)
      (maxReq := maxReq) ghost γ hPl hLh hvg hMaxReq hRandUnique td).stackNeed =
      max 912 (td.unlockStack + 832) + 32 := by
  rfl

@[simp] public theorem mkMallocngX86Iface_maxReq
    {onExit : AsmCore.Process.ProcessOutcome → Prop}
    {oom : X86.State → Prop} {onFault : String → Prop}
    {vg : VaGranularity} {pl : LinkPlacement}
    {tp auxvPtr randPtr : BitVec 64} {auxvPairs : List (BitVec 64 × BitVec 64)}
    {rand16 : List (BitVec 8)} {secureByte : BitVec 8} {maxReq : Nat}
    (ghost : X86GhostNatMapOps) (γ : ghost.GName)
    (hPl : MallocngX86ExtPlacement pl) (hLh : MallocngX86LinkHyps pl)
    (hvg : 2 ^ 36 ≤ vg.maxVmaBytes) (hMaxReq : maxReq ≤ Pure.MAX_MALLOC_REQ)
    (hRandUnique : ∀ v, (25#64, v) ∈ auxvPairs → v = randPtr)
    (td : MallocngX86TurnkeyDeps vg (pureMemCfg onExit oom onFault) pl tp) :
    (mkMallocngX86Iface (auxvPtr := auxvPtr) (rand16 := rand16) (secureByte := secureByte)
      (maxReq := maxReq) ghost γ hPl hLh hvg hMaxReq hRandUnique td).maxReq = maxReq := by
  rfl

set_option maxRecDepth 2000 in
/-- Turnkey `.oomAllowed` extended `MallocngX86ExtOomIface` constructor wiring all verified
    x86-64 `mallocng` atoms including `alloc_slot` and `malloc_usable_size` with zero open
    internal allocator obligations (requires only an `.oomAllowed` budget-refill witness
    `hHeapInf`). -/
public def mkMallocngX86OomIface
    {onExit : AsmCore.Process.ProcessOutcome → Prop}
    {oom : X86.State → Prop} {onFault : String → Prop}
    {vg : VaGranularity} {pl : LinkPlacement}
    {tp auxvPtr randPtr : BitVec 64} {auxvPairs : List (BitVec 64 × BitVec 64)}
    {rand16 : List (BitVec 8)} {secureByte : BitVec 8}
    {maxReq : Nat}
    (ghost : X86GhostNatMapOps := X86.ghostNatMapOps) (γ : ghost.GName)
    (hPl : MallocngX86ExtPlacement pl)
    (hLh : MallocngX86LinkHyps pl)
    (hvg : 2 ^ 36 ≤ vg.maxVmaBytes)
    (hMaxReq : maxReq ≤ Pure.MAX_MALLOC_REQ)
    (hRandUnique : ∀ v, (25#64, v) ∈ auxvPairs → v = randPtr)
    (td : MallocngX86TurnkeyDeps vg (pureMemCfg onExit oom onFault) pl tp)
    (hHeapInf : ∀ (p s : Nat),
      (∃ₛ p' s', MallocngX86Heap ghost vg pl tp γ p' s') ⊢ MallocngX86Heap ghost vg pl tp γ p s) :
    MallocngX86ExtOomIface (pureMemCfg onExit oom onFault) pl :=
  let cfg := pureMemCfg onExit oom onFault
  let Ctx := MallocngX86TurnkeyCtx pl tp auxvPtr randPtr auxvPairs rand16 secureByte td.deps.Ctx
  let Heap := MallocngX86Heap ghost vg pl tp γ
  let Block := MallocngX86Block ghost γ
  let OomHeap := ∃ₛ p s, Heap p s
  let coreStack := max 912 (td.unlockStack + 832)
  have hNoExt : ∀ pc, cfg.prog.externAt? pc = none := fun _ => rfl
  have hToEx : ∀ p s, Heap p s ⊢ OomHeap := fun p s =>
    X86.Entails.trans (X86.sepExists_intro (fun s' => Heap p s') s)
      (X86.sepExists_intro (fun p' => ∃ₛ s', Heap p' s') p)
  have hCoreCtx : Ctx ⊢ MallocngX86CoreTurnkeyCtx pl tp auxvPtr randPtr auxvPairs rand16 secureByte td.deps.Ctx :=
    turnkeyCtx_to_core
  let coreOom : MallocngX86OomIface cfg pl :=
    mkMallocngX86CoreOomIface (auxvPtr := auxvPtr) (rand16 := rand16) (secureByte := secureByte)
      (maxReq := maxReq) ghost γ hPl.toMallocngX86Placement hLh.toMallocngX86CoreLinkHyps
      hvg hMaxReq hRandUnique td.toCore hHeapInf
  have hCtxEq : coreOom.Ctx = MallocngX86CoreTurnkeyCtx pl tp auxvPtr randPtr auxvPairs rand16 secureByte td.deps.Ctx :=
    mkMallocngX86CoreOomIface_Ctx (auxvPtr := auxvPtr) (rand16 := rand16) (secureByte := secureByte)
      (maxReq := maxReq) ghost γ hPl.toMallocngX86Placement hLh.toMallocngX86CoreLinkHyps
      hvg hMaxReq hRandUnique td.toCore hHeapInf
  have hHeapEq : coreOom.Heap = OomHeap :=
    mkMallocngX86CoreOomIface_Heap (auxvPtr := auxvPtr) (rand16 := rand16) (secureByte := secureByte)
      (maxReq := maxReq) ghost γ hPl.toMallocngX86Placement hLh.toMallocngX86CoreLinkHyps
      hvg hMaxReq hRandUnique td.toCore hHeapInf
  have hBlockEq : coreOom.Block = Block :=
    mkMallocngX86CoreOomIface_Block (auxvPtr := auxvPtr) (rand16 := rand16) (secureByte := secureByte)
      (maxReq := maxReq) ghost γ hPl.toMallocngX86Placement hLh.toMallocngX86CoreLinkHyps
      hvg hMaxReq hRandUnique td.toCore hHeapInf
  have hStackEq : coreOom.stackNeed = coreStack :=
    mkMallocngX86CoreOomIface_stackNeed (auxvPtr := auxvPtr) (rand16 := rand16) (secureByte := secureByte)
      (maxReq := maxReq) ghost γ hPl.toMallocngX86Placement hLh.toMallocngX86CoreLinkHyps
      hvg hMaxReq hRandUnique td.toCore hHeapInf
  have hMaxEq : coreOom.maxReq = maxReq :=
    mkMallocngX86CoreOomIface_maxReq (auxvPtr := auxvPtr) (rand16 := rand16) (secureByte := secureByte)
      (maxReq := maxReq) ghost γ hPl.toMallocngX86Placement hLh.toMallocngX86CoreLinkHyps
      hvg hMaxReq hRandUnique td.toCore hHeapInf
  { Ctx := Ctx
    ctx_pers := inferInstance
    Heap := OomHeap
    Block := Block
    stackNeed := coreStack
    maxReq := maxReq
    block_align := by rw [← hBlockEq]; exact coreOom.block_align
    malloc_ok := by
      rw [← hHeapEq, ← hBlockEq, ← hStackEq, ← hMaxEq]
      exact FnSpecAt.mono_ctx (by rw [hCtxEq]; exact hCoreCtx) coreOom.malloc_ok
    malloc_zero_ok := by
      rw [← hHeapEq, ← hBlockEq, ← hStackEq]
      exact FnSpecAt.mono_ctx (by rw [hCtxEq]; exact hCoreCtx) coreOom.malloc_zero_ok
    free_null_ok := by
      rw [← hStackEq]
      exact FnSpecAt.mono_ctx (by rw [hCtxEq]; exact hCoreCtx) coreOom.free_null_ok
    free_ok := fun ptr req => by
      rw [← hHeapEq, ← hBlockEq, ← hStackEq]
      exact FnSpecAt.mono_ctx (by rw [hCtxEq]; exact hCoreCtx) (coreOom.free_ok ptr req)
    realloc_null_ok := by
      rw [← hHeapEq, ← hBlockEq, ← hStackEq, ← hMaxEq]
      exact FnSpecAt.mono_ctx (by rw [hCtxEq]; exact hCoreCtx) coreOom.realloc_null_ok
    realloc_grow_ok := fun ptr bs oldReq => by
      rw [← hHeapEq, ← hBlockEq, ← hStackEq, ← hMaxEq]
      exact FnSpecAt.mono_ctx (by rw [hCtxEq]; exact hCoreCtx) (coreOom.realloc_grow_ok ptr bs oldReq)
    malloc_usable_size_null_ok := by
      rw [hPl.sym_malloc_usable_size]
      exact FnSpecAt.mono_ctx (X86.Entails.trans ctx_loaded loaded_code_usableSize)
        (malloc_usable_size_null_fnSpecAt rfl coreStack)
    malloc_usable_size_ok := fun ptr req => by
      rw [hPl.sym_malloc_usable_size]
      refine FnSpec.weaken (Nat.le_refl coreStack) (fun args => ?_) (fun _ rets => ?_)
        (malloc_usable_size_closed_fnSpecAt (runCfg := cfg) (vg := vg) (pl := pl) (tp := tp)
          (ghost := ghost) (γ := γ) (ctx := Ctx) (ptr := ptr) (req := req)
          (physAvail := 0) (slotsAvail := 0) (stackNeed := coreStack)
          hNoExt hPl.toMallocngX86Placement
          (X86.Entails.trans ctx_loaded loaded_code_usableSize)
          (X86.Entails.trans ctx_loaded loaded_rodata_sc)
          hLh.ndef_ctx hLh.ndef_sc)
      · dsimp only [mallocUsableSizeFnSpec]
        cases args with
        | nil => exact X86.Entails.rfl
        | cons a0 _ =>
          cases a0 with
          | int w0 _ =>
            cases w0 with
            | w64 => exact X86.sepConj_mono_right _ (X86.sepConj_mono_right _ (hHeapInf 0 0))
            | w8 | w16 | w32 => exact X86.Entails.rfl
          | _ => exact X86.Entails.rfl
      · dsimp only [mallocUsableSizeFnSpec]
        cases rets with
        | nil => exact X86.Entails.rfl
        | cons r0 rs =>
          cases rs with
          | nil =>
            cases r0 with
            | int wr _ =>
              cases wr with
              | w64 => exact X86.sepConj_mono_right _ (X86.sepConj_mono_right _ (hToEx _ _))
              | w8 | w16 | w32 => exact X86.Entails.rfl
            | _ => exact X86.Entails.rfl
          | cons _ _ => cases r0 with | int w _ => (cases w <;> exact X86.Entails.rfl) | _ => exact X86.Entails.rfl }

@[simp] public theorem mkMallocngX86OomIface_Ctx
    {onExit : AsmCore.Process.ProcessOutcome → Prop}
    {oom : X86.State → Prop} {onFault : String → Prop}
    {vg : VaGranularity} {pl : LinkPlacement}
    {tp auxvPtr randPtr : BitVec 64} {auxvPairs : List (BitVec 64 × BitVec 64)}
    {rand16 : List (BitVec 8)} {secureByte : BitVec 8} {maxReq : Nat}
    (ghost : X86GhostNatMapOps) (γ : ghost.GName)
    (hPl : MallocngX86ExtPlacement pl) (hLh : MallocngX86LinkHyps pl)
    (hvg : 2 ^ 36 ≤ vg.maxVmaBytes) (hMaxReq : maxReq ≤ Pure.MAX_MALLOC_REQ)
    (hRandUnique : ∀ v, (25#64, v) ∈ auxvPairs → v = randPtr)
    (td : MallocngX86TurnkeyDeps vg (pureMemCfg onExit oom onFault) pl tp)
    (hHeapInf : ∀ (p s : Nat),
      (∃ₛ p' s', MallocngX86Heap ghost vg pl tp γ p' s') ⊢ MallocngX86Heap ghost vg pl tp γ p s) :
    (mkMallocngX86OomIface (auxvPtr := auxvPtr) (rand16 := rand16) (secureByte := secureByte)
      (maxReq := maxReq) ghost γ hPl hLh hvg hMaxReq hRandUnique td hHeapInf).Ctx =
      MallocngX86TurnkeyCtx pl tp auxvPtr randPtr auxvPairs rand16 secureByte td.deps.Ctx := by
  rfl

@[simp] public theorem mkMallocngX86OomIface_Heap
    {onExit : AsmCore.Process.ProcessOutcome → Prop}
    {oom : X86.State → Prop} {onFault : String → Prop}
    {vg : VaGranularity} {pl : LinkPlacement}
    {tp auxvPtr randPtr : BitVec 64} {auxvPairs : List (BitVec 64 × BitVec 64)}
    {rand16 : List (BitVec 8)} {secureByte : BitVec 8} {maxReq : Nat}
    (ghost : X86GhostNatMapOps) (γ : ghost.GName)
    (hPl : MallocngX86ExtPlacement pl) (hLh : MallocngX86LinkHyps pl)
    (hvg : 2 ^ 36 ≤ vg.maxVmaBytes) (hMaxReq : maxReq ≤ Pure.MAX_MALLOC_REQ)
    (hRandUnique : ∀ v, (25#64, v) ∈ auxvPairs → v = randPtr)
    (td : MallocngX86TurnkeyDeps vg (pureMemCfg onExit oom onFault) pl tp)
    (hHeapInf : ∀ (p s : Nat),
      (∃ₛ p' s', MallocngX86Heap ghost vg pl tp γ p' s') ⊢ MallocngX86Heap ghost vg pl tp γ p s) :
    (mkMallocngX86OomIface (auxvPtr := auxvPtr) (rand16 := rand16) (secureByte := secureByte)
      (maxReq := maxReq) ghost γ hPl hLh hvg hMaxReq hRandUnique td hHeapInf).Heap =
      (∃ₛ p s, MallocngX86Heap ghost vg pl tp γ p s) := by
  rfl

@[simp] public theorem mkMallocngX86OomIface_Block
    {onExit : AsmCore.Process.ProcessOutcome → Prop}
    {oom : X86.State → Prop} {onFault : String → Prop}
    {vg : VaGranularity} {pl : LinkPlacement}
    {tp auxvPtr randPtr : BitVec 64} {auxvPairs : List (BitVec 64 × BitVec 64)}
    {rand16 : List (BitVec 8)} {secureByte : BitVec 8} {maxReq : Nat}
    (ghost : X86GhostNatMapOps) (γ : ghost.GName)
    (hPl : MallocngX86ExtPlacement pl) (hLh : MallocngX86LinkHyps pl)
    (hvg : 2 ^ 36 ≤ vg.maxVmaBytes) (hMaxReq : maxReq ≤ Pure.MAX_MALLOC_REQ)
    (hRandUnique : ∀ v, (25#64, v) ∈ auxvPairs → v = randPtr)
    (td : MallocngX86TurnkeyDeps vg (pureMemCfg onExit oom onFault) pl tp)
    (hHeapInf : ∀ (p s : Nat),
      (∃ₛ p' s', MallocngX86Heap ghost vg pl tp γ p' s') ⊢ MallocngX86Heap ghost vg pl tp γ p s) :
    (mkMallocngX86OomIface (auxvPtr := auxvPtr) (rand16 := rand16) (secureByte := secureByte)
      (maxReq := maxReq) ghost γ hPl hLh hvg hMaxReq hRandUnique td hHeapInf).Block =
      MallocngX86Block ghost γ := by
  rfl

@[simp] public theorem mkMallocngX86OomIface_stackNeed
    {onExit : AsmCore.Process.ProcessOutcome → Prop}
    {oom : X86.State → Prop} {onFault : String → Prop}
    {vg : VaGranularity} {pl : LinkPlacement}
    {tp auxvPtr randPtr : BitVec 64} {auxvPairs : List (BitVec 64 × BitVec 64)}
    {rand16 : List (BitVec 8)} {secureByte : BitVec 8} {maxReq : Nat}
    (ghost : X86GhostNatMapOps) (γ : ghost.GName)
    (hPl : MallocngX86ExtPlacement pl) (hLh : MallocngX86LinkHyps pl)
    (hvg : 2 ^ 36 ≤ vg.maxVmaBytes) (hMaxReq : maxReq ≤ Pure.MAX_MALLOC_REQ)
    (hRandUnique : ∀ v, (25#64, v) ∈ auxvPairs → v = randPtr)
    (td : MallocngX86TurnkeyDeps vg (pureMemCfg onExit oom onFault) pl tp)
    (hHeapInf : ∀ (p s : Nat),
      (∃ₛ p' s', MallocngX86Heap ghost vg pl tp γ p' s') ⊢ MallocngX86Heap ghost vg pl tp γ p s) :
    (mkMallocngX86OomIface (auxvPtr := auxvPtr) (rand16 := rand16) (secureByte := secureByte)
      (maxReq := maxReq) ghost γ hPl hLh hvg hMaxReq hRandUnique td hHeapInf).stackNeed =
      max 912 (td.unlockStack + 832) := by
  rfl

@[simp] public theorem mkMallocngX86OomIface_maxReq
    {onExit : AsmCore.Process.ProcessOutcome → Prop}
    {oom : X86.State → Prop} {onFault : String → Prop}
    {vg : VaGranularity} {pl : LinkPlacement}
    {tp auxvPtr randPtr : BitVec 64} {auxvPairs : List (BitVec 64 × BitVec 64)}
    {rand16 : List (BitVec 8)} {secureByte : BitVec 8} {maxReq : Nat}
    (ghost : X86GhostNatMapOps) (γ : ghost.GName)
    (hPl : MallocngX86ExtPlacement pl) (hLh : MallocngX86LinkHyps pl)
    (hvg : 2 ^ 36 ≤ vg.maxVmaBytes) (hMaxReq : maxReq ≤ Pure.MAX_MALLOC_REQ)
    (hRandUnique : ∀ v, (25#64, v) ∈ auxvPairs → v = randPtr)
    (td : MallocngX86TurnkeyDeps vg (pureMemCfg onExit oom onFault) pl tp)
    (hHeapInf : ∀ (p s : Nat),
      (∃ₛ p' s', MallocngX86Heap ghost vg pl tp γ p' s') ⊢ MallocngX86Heap ghost vg pl tp γ p s) :
    (mkMallocngX86OomIface (auxvPtr := auxvPtr) (rand16 := rand16) (secureByte := secureByte)
      (maxReq := maxReq) ghost γ hPl hLh hvg hMaxReq hRandUnique td hHeapInf).maxReq =
      maxReq := by
  rfl

end VerifiedLibraries.MallocngX86
