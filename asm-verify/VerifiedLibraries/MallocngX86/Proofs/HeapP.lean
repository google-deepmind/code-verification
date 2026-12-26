/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import ProofLib.X86.ABI.Contract
public import VerifiedLibraries.Mallocng.Proofs.Pure.TablePool
public import VerifiedLibraries.Mallocng.Proofs.Pure.TablePoolInv
public import VerifiedLibraries.Mallocng.Proofs.Pure.OpenPoolPure
public import VerifiedLibraries.MallocngX86.Proofs.Spec
public import VerifiedLibraries.MallocngX86.Proofs.HeapInv
public import VerifiedLibraries.MallocngX86.Proofs.Deps
public import VerifiedLibraries.MallocngX86.Proofs.MallocImplEnframe

import ProofLib.X86.Sep.Tactics
import VerifiedLibraries.Mallocng.Proofs.Pure.SlabPool
import VerifiedLibraries.MallocngX86.Proofs.HeapOps

/-!
# Predicate-Parameterized x86-64 `mallocng` Heap Ownership & Open-Step Contracts (`HeapP`)

DAG leaf for open-state x86-64 `mallocng` pool refinements (zero imports of `AllocSlot`,
`MallocImpl`, `NontrivialFree`, `FreeImpl`, `ReallocImpl`, or `Turnkey`):
1. `VaGranularity`-parameterized limits (`maxHeapPhysInit`, `maxMallocReqAt`, `metaShiftGuardAt`,
   `metaShiftGuardAt_implies_metaVma`) enabling `.mib512`/`.mib256`/`.mib64` alongside `.gib64`.
2. `HeapStatePred`, `HeapStatePred.ShiftMono`, `MallocngX86HeapCorePAt`, `MallocngX86HeapPAt`
   (plus `.gib64` abbreviations `MallocngX86HeapCoreP`, `MallocngX86HeapP`) and monotonicity /
   implication / rebudgeting / initialization lemmas.
3. Authoritative two-half ghost mode token (`modeTokAuth`, `modeTokFrag`, `modeTokFull`) backed
   directly by `X86.ghostNatMapAuth` / `X86.ghostNatMapFrag`.
4. Pure open-step state-transition contracts (`SlottedSizeClassChoice`, `SlottedBumpUsageGuard`,
   `AllocSlotFastSmallPre`, `AllocSlotFastSmallPost`, `smallUsagePhysCap`, `AllocSlotStdPost`,
   `AllocSlotGroupsRel`, `AllocSlotExtraPost`, `SlottedOpenStepAt`, `Mmap63OpenStepAt`,
   `UserAllocCountsEq`, `GroupsSubPreserved`, `FreeBlockOpenPost`, `ReallocInplaceStepAt`,
   `ReallocMremapStepAt`).
-/

set_option autoImplicit false

namespace VerifiedLibraries.MallocngX86

open _root_.X86 (X86_USER_VA_LIMIT)
open _root_.X86.ObjLink (LinkPlacement)
open AtomSep (Dfrac VaGranularity vmaTokenSlotCost)
open ProofLib.X86.ABI
open VerifiedLibraries.Mallocng
open scoped X86.SepNotation

/-! ## 1. Granularity-Parameterized Heap Limits & `metaShiftGuardAt` -/

/-- Initial heap physical-memory ceiling parameterized by `VaGranularity` (aligned with
    `X86_MAX_HEAP_PHYS_INIT = 120 GiB` for 47-bit Linux x86-64 user VA bounds). -/
@[expose] public def maxHeapPhysInit : VaGranularity → Nat
  | .gib64  => X86_MAX_HEAP_PHYS_INIT
  | .gib2   => X86_MAX_HEAP_PHYS_INIT
  | .gib1   => X86_MAX_HEAP_PHYS_INIT
  | .mib512 => X86_MAX_HEAP_PHYS_INIT
  | .mib256 => X86_MAX_HEAP_PHYS_INIT
  | .mib64  => X86_MAX_HEAP_PHYS_INIT

@[simp] public theorem maxHeapPhysInit_eq (vg : VaGranularity) :
    maxHeapPhysInit vg = X86_MAX_HEAP_PHYS_INIT := by
  cases vg <;> rfl

/-- Maximum individual `malloc`/`realloc` request size parameterized by `VaGranularity`. -/
@[expose] public def maxMallocReqAt : VaGranularity → Nat
  | .gib64  => Pure.MAX_MALLOC_REQ
  | .gib2   => 2 ^ 30
  | .gib1   => 2 ^ 30
  | .mib512 => 3 * 2 ^ 27
  | .mib256 => 2 ^ 28
  | .mib64  => 2 ^ 29

public theorem maxMallocReqAt_le_max (vg : VaGranularity) :
    maxMallocReqAt vg ≤ Pure.MAX_MALLOC_REQ := by
  cases vg <;> decide

/-- Granularity-specific bound on `st.metaAreas.length + extra` ensuring slow-path `PROT_NONE`
    `meta_area` `mmap` (`4096 * 2 ^ (st.metaAllocShift + 1)`) fits in `vg.maxVmaBytes`.
    Holds unconditionally (`True`) at `.gib64`. -/
@[expose] public def metaShiftGuardAt : VaGranularity → Pure.MallocngState → Nat → Prop
  | .gib64,  _,  _     => True
  | .gib2,   st, extra => st.metaAreas.length + extra ≤ 1048535
  | .gib1,   st, extra => st.metaAreas.length + extra ≤ 524249
  | .mib512, st, extra => st.metaAreas.length + extra ≤ 262107
  | .mib256, st, extra => st.metaAreas.length + extra ≤ 131037
  | .mib64,  st, extra => st.metaAreas.length + extra ≤ 32737

public theorem metaShiftGuardAt_mono {vg : VaGranularity} {st st' : Pure.MallocngState}
    {e e' : Nat} (h : metaShiftGuardAt vg st e)
    (hle : st'.metaAreas.length + e' ≤ st.metaAreas.length + e) :
    metaShiftGuardAt vg st' e' := by
  cases vg <;> simp only [metaShiftGuardAt] at h ⊢ <;> omega

/-- `metaShiftGuardAt vg st 0` together with `Pure.MallocngStateInv st` and the heap physical
    ceiling directly discharges `AllocMeta`'s `hMetaVma` obligation for every `VaGranularity`. -/
public theorem metaShiftGuardAt_implies_metaVma {vg : VaGranularity}
    {st : Pure.MallocngState} {physAvail : Nat}
    (hInv : Pure.MallocngStateInv st)
    (hCap : 4096 * st.metaAreas.length + (st.groups.map Pure.GroupDesc.physBytes).sum +
      physAvail ≤ X86_MAX_HEAP_PHYS_INIT)
    (hGuard : metaShiftGuardAt vg st 0)
    (hav0 : st.availMetaAreas = 0) :
    4096 * 2 ^ (st.metaAllocShift + 1) ≤ vg.maxVmaBytes := by
  cases vg with
  | gib64 =>
    have hmprot_lt : Pure.mprotectMetaCount st.metaAreas < 33554382 := by
      have hle := Pure.mprotectMetaCount_le_length st.metaAreas
      unfold X86_MAX_HEAP_PHYS_INIT at hCap; omega
    have hsh23 := Pure.metaAllocShift_le_23_of_avail0 hInv hav0 hmprot_lt
    have hpow := Nat.pow_le_pow_right (n := 2) (by decide) (show st.metaAllocShift + 1 ≤ 24 by omega)
    have h24 : (2 : Nat) ^ 24 = 16777216 := by decide
    have hmax : VaGranularity.gib64.maxVmaBytes = 68719476736 := by decide
    omega
  | gib2 =>
    simp only [metaShiftGuardAt, Nat.add_zero] at hGuard
    have ⟨_, hbytes⟩ := Pure.metaAllocShift_le_of_avail0 (maxShift := 18) hInv (by omega) hav0
    have h19 : 4096 * (2 : Nat) ^ (18 + 1) = VaGranularity.gib2.maxVmaBytes := by decide
    omega
  | gib1 =>
    simp only [metaShiftGuardAt, Nat.add_zero] at hGuard
    have ⟨_, hbytes⟩ := Pure.metaAllocShift_le_of_avail0 (maxShift := 17) hInv (by omega) hav0
    have h18 : 4096 * (2 : Nat) ^ (17 + 1) ≤ VaGranularity.gib1.maxVmaBytes := by decide
    omega
  | mib512 =>
    simp only [metaShiftGuardAt, Nat.add_zero] at hGuard
    have ⟨_, hbytes⟩ := Pure.metaAllocShift_le_of_avail0 (maxShift := 16) hInv (by omega) hav0
    have h17 : 4096 * (2 : Nat) ^ (16 + 1) = VaGranularity.mib512.maxVmaBytes := by decide
    omega
  | mib256 =>
    simp only [metaShiftGuardAt, Nat.add_zero] at hGuard
    have ⟨_, hbytes⟩ := Pure.metaAllocShift_le_of_avail0 (maxShift := 15) hInv (by omega) hav0
    have h16 : 4096 * (2 : Nat) ^ (15 + 1) ≤ VaGranularity.mib256.maxVmaBytes := by decide
    omega
  | mib64 =>
    simp only [metaShiftGuardAt, Nat.add_zero] at hGuard
    have ⟨_, hbytes⟩ := Pure.metaAllocShift_le_of_avail0 (maxShift := 13) hInv (by omega) hav0
    have h14 : 4096 * (2 : Nat) ^ (13 + 1) = VaGranularity.mib64.maxVmaBytes := by decide
    omega

/-! ## 2. Predicate-Parameterized Heap Ownership (`MallocngX86HeapCorePAt`, `MallocngX86HeapPAt`) -/

/-- Pure invariant predicate over `(st, physAvail, physExtra, slotsAvail, slotsExtra)` carried
    alongside `MallocngHeapInv` inside `MallocngX86HeapCorePAt` and `MallocngX86HeapPAt`. -/
public abbrev HeapStatePred : Type :=
  Pure.MallocngState → Nat → Nat → Nat → Nat → Prop

/-- Downward `(physAvail, slotsAvail)` shift-monotonicity for `P : HeapStatePred`: moving
    `phys1 - phys2` bytes from `physAvail` into `physExtra` and `slots1 - slots2` slots from
    `slotsAvail` into `slotsExtra` preserves `P`. -/
@[irreducible] public def HeapStatePred.ShiftMono (P : HeapStatePred) : Prop :=
  ∀ {st : Pure.MallocngState} {phys1 phys2 physExtra slots1 slots2 slotsExtra : Nat},
    phys2 ≤ phys1 → slots2 ≤ slots1 →
    P st phys1 physExtra slots1 slotsExtra →
    P st phys2 (phys1 - phys2 + physExtra) slots2 (slots1 - slots2 + slotsExtra)

public theorem HeapStatePred.ShiftMono.mk {P : HeapStatePred}
    (h : ∀ {st : Pure.MallocngState} {phys1 phys2 physExtra slots1 slots2 slotsExtra : Nat},
      phys2 ≤ phys1 → slots2 ≤ slots1 →
      P st phys1 physExtra slots1 slotsExtra →
      P st phys2 (phys1 - phys2 + physExtra) slots2 (slots1 - slots2 + slotsExtra)) :
    HeapStatePred.ShiftMono P := by
  unfold HeapStatePred.ShiftMono
  exact h

public theorem HeapStatePred.shiftMono_true :
    HeapStatePred.ShiftMono (fun _ _ _ _ _ => True) :=
  HeapStatePred.ShiftMono.mk fun _ _ _ => trivial

/-- `ErrnoOwn`-free x86-64 `mallocng` heap ownership parameterized by `vg : VaGranularity` and
    `P : HeapStatePred`. -/
@[expose] public def MallocngX86HeapCorePAt
    (ghost : X86.GhostNatMapOps := X86.ghostNatMapOps)
    (vg : VaGranularity) (P : HeapStatePred) (pl : LinkPlacement)
    (γ : ghost.GName) (physAvail slotsAvail : Nat) : X86.SepProp :=
  ∃ₛ (st : Pure.MallocngState) (physExtra slotsExtra : Nat) (retired : List Nat),
    ⌜P st physAvail physExtra slotsAvail slotsExtra⌝ ∗
    ghost.auth γ st.allocTable ∗
    sepList (fun aid => ghost.frag γ aid .full []) retired ∗
    MallocngHeapInv x86VmResources vg pl (physAvail + physExtra) (slotsAvail + slotsExtra) st ∗
    AllocatorExtraInv (physAvail + physExtra) st

/-- Full x86-64 `mallocng` heap ownership (`ErrnoOwn tp ∗ MallocngX86HeapCorePAt`) parameterized
    by `vg : VaGranularity` and `P : HeapStatePred`. -/
@[expose] public def MallocngX86HeapPAt
    (ghost : X86.GhostNatMapOps := X86.ghostNatMapOps)
    (vg : VaGranularity) (P : HeapStatePred) (pl : LinkPlacement)
    (tp : BitVec 64) (γ : ghost.GName) (physAvail slotsAvail : Nat) : X86.SepProp :=
  ∃ₛ (st : Pure.MallocngState) (physExtra slotsExtra : Nat) (retired : List Nat),
    ⌜P st physAvail physExtra slotsAvail slotsExtra⌝ ∗
    ghost.auth γ st.allocTable ∗
    sepList (fun aid => ghost.frag γ aid .full []) retired ∗
    MallocngHeapInv x86VmResources vg pl (physAvail + physExtra) (slotsAvail + slotsExtra) st ∗
    AllocatorExtraInv (physAvail + physExtra) st ∗
    ErrnoOwn tp

/-- Default `.gib64` specialization of `MallocngX86HeapCorePAt`. -/
public abbrev MallocngX86HeapCoreP (P : HeapStatePred) (pl : LinkPlacement)
    (γ : X86.GName) (physAvail slotsAvail : Nat) : X86.SepProp :=
  MallocngX86HeapCorePAt X86.ghostNatMapOps .gib64 P pl γ physAvail slotsAvail

/-- Default `.gib64` specialization of `MallocngX86HeapPAt`. -/
public abbrev MallocngX86HeapP (P : HeapStatePred) (pl : LinkPlacement)
    (tp : BitVec 64) (γ : X86.GName) (physAvail slotsAvail : Nat) : X86.SepProp :=
  MallocngX86HeapPAt X86.ghostNatMapOps .gib64 P pl tp γ physAvail slotsAvail

public theorem MallocngX86HeapPAt_eq_errno_sep
    (ghost : X86.GhostNatMapOps) (vg : VaGranularity) (P : HeapStatePred)
    (pl : LinkPlacement) (tp : BitVec 64) (γ : ghost.GName)
    (physAvail slotsAvail : Nat) :
    MallocngX86HeapPAt ghost vg P pl tp γ physAvail slotsAvail =
      (ErrnoOwn tp ∗ MallocngX86HeapCorePAt ghost vg P pl γ physAvail slotsAvail) := by
  unfold MallocngX86HeapPAt MallocngX86HeapCorePAt
  simp only [X86.sepExists_sepConj_right]
  congr 1; funext st
  congr 1; funext physExtra
  congr 1; funext slotsExtra
  congr 1; funext retired
  apply X86.Entails.antisymm <;> sep_perm

public theorem MallocngX86HeapCorePAt_imp
    {ghost : X86.GhostNatMapOps} {vg : VaGranularity} {P Q : HeapStatePred}
    {pl : LinkPlacement} {γ : ghost.GName} {physAvail slotsAvail : Nat}
    (himp : ∀ st pe se,
      Pure.MallocngStateInv st →
      P st physAvail pe slotsAvail se →
      Q st physAvail pe slotsAvail se) :
    MallocngX86HeapCorePAt ghost vg P pl γ physAvail slotsAvail ⊢
      MallocngX86HeapCorePAt ghost vg Q pl γ physAvail slotsAvail := by
  unfold MallocngX86HeapCorePAt
  refine X86.sepExists_mono fun st => X86.sepExists_mono fun pe =>
    X86.sepExists_mono fun se => X86.sepExists_mono fun ret => ?_
  refine X86.pure_sepConj_elim_left fun hP => ?_
  have hInvEx : MallocngHeapInv x86VmResources vg pl (physAvail + pe) (slotsAvail + se) st ⊢
      (⌜Pure.MallocngStateInv st⌝ ∗
       MallocngHeapInv x86VmResources vg pl (physAvail + pe) (slotsAvail + se) st) := by
    unfold MallocngHeapInv
    refine X86.pure_sepConj_elim_left fun ⟨hInv, hVa⟩ =>
      X86.pure_sepConj_intro_left hInv (X86.pure_sepConj_intro_left ⟨hInv, hVa⟩ X86.Entails.rfl)
  refine X86.Entails.trans (X86.sepConj_mono_right _ (X86.sepConj_mono_right _
    (X86.sepConj_mono_left _ hInvEx))) ?_
  refine X86.Entails.trans (by sep_perm :
    _ ⊢ (⌜Pure.MallocngStateInv st⌝ ∗
      (ghost.auth γ st.allocTable ∗ sepList (fun aid => ghost.frag γ aid .full []) ret ∗
       MallocngHeapInv x86VmResources vg pl (physAvail + pe) (slotsAvail + se) st ∗
       AllocatorExtraInv (physAvail + pe) st))) ?_
  refine X86.pure_sepConj_elim_left fun hInv => ?_
  exact X86.pure_sepConj_intro_left (himp st pe se hInv hP) X86.Entails.rfl

public theorem MallocngX86HeapPAt_imp
    {ghost : X86.GhostNatMapOps} {vg : VaGranularity} {P Q : HeapStatePred}
    {pl : LinkPlacement} {tp : BitVec 64} {γ : ghost.GName} {physAvail slotsAvail : Nat}
    (himp : ∀ st pe se,
      Pure.MallocngStateInv st →
      P st physAvail pe slotsAvail se →
      Q st physAvail pe slotsAvail se) :
    MallocngX86HeapPAt ghost vg P pl tp γ physAvail slotsAvail ⊢
      MallocngX86HeapPAt ghost vg Q pl tp γ physAvail slotsAvail := by
  rw [MallocngX86HeapPAt_eq_errno_sep, MallocngX86HeapPAt_eq_errno_sep]
  exact X86.sepConj_mono_right _ (MallocngX86HeapCorePAt_imp himp)

public theorem MallocngX86HeapCorePAt_rebudget
    {ghost : X86.GhostNatMapOps} {vg : VaGranularity} {P Q : HeapStatePred}
    {pl : LinkPlacement} {γ : ghost.GName} {pa1 sa1 pa2 sa2 : Nat}
    (himp : ∀ st pe1 se1,
      Pure.MallocngStateInv st →
      P st pa1 pe1 sa1 se1 →
      ∃ pe2 se2, pa2 + pe2 = pa1 + pe1 ∧ sa2 + se2 = sa1 + se1 ∧ Q st pa2 pe2 sa2 se2) :
    MallocngX86HeapCorePAt ghost vg P pl γ pa1 sa1 ⊢
      MallocngX86HeapCorePAt ghost vg Q pl γ pa2 sa2 := by
  unfold MallocngX86HeapCorePAt
  refine X86.sepExists_elim fun st => X86.sepExists_elim fun pe1 =>
    X86.sepExists_elim fun se1 => X86.sepExists_elim fun ret => ?_
  refine X86.pure_sepConj_elim_left fun hP => ?_
  have hInvEx : MallocngHeapInv x86VmResources vg pl (pa1 + pe1) (sa1 + se1) st ⊢
      (⌜Pure.MallocngStateInv st⌝ ∗
       MallocngHeapInv x86VmResources vg pl (pa1 + pe1) (sa1 + se1) st) := by
    unfold MallocngHeapInv
    refine X86.pure_sepConj_elim_left fun ⟨hInv, hVa⟩ =>
      X86.pure_sepConj_intro_left hInv (X86.pure_sepConj_intro_left ⟨hInv, hVa⟩ X86.Entails.rfl)
  refine X86.Entails.trans (X86.sepConj_mono_right _ (X86.sepConj_mono_right _
    (X86.sepConj_mono_left _ hInvEx))) ?_
  refine X86.Entails.trans (by sep_perm :
    _ ⊢ (⌜Pure.MallocngStateInv st⌝ ∗
      (ghost.auth γ st.allocTable ∗ sepList (fun aid => ghost.frag γ aid .full []) ret ∗
       MallocngHeapInv x86VmResources vg pl (pa1 + pe1) (sa1 + se1) st ∗
       AllocatorExtraInv (pa1 + pe1) st))) ?_
  refine X86.pure_sepConj_elim_left fun hInv => ?_
  obtain ⟨pe2, se2, hp, hs, hQ⟩ := himp st pe1 se1 hInv hP
  refine X86.Entails.trans ?_ (X86.sepExists_intro _ st)
  refine X86.Entails.trans ?_ (X86.sepExists_intro _ pe2)
  refine X86.Entails.trans ?_ (X86.sepExists_intro _ se2)
  refine X86.Entails.trans ?_ (X86.sepExists_intro _ ret)
  rw [hp, hs]
  exact X86.pure_sepConj_intro_left hQ X86.Entails.rfl

public theorem MallocngX86HeapCorePAt_mono
    {ghost : X86.GhostNatMapOps} {vg : VaGranularity} {P : HeapStatePred}
    (hmono : P.ShiftMono) {pl : LinkPlacement} {γ : ghost.GName}
    {phys1 phys2 slots1 slots2 : Nat} (hp : phys2 ≤ phys1) (hs : slots2 ≤ slots1) :
    MallocngX86HeapCorePAt ghost vg P pl γ phys1 slots1 ⊢
      MallocngX86HeapCorePAt ghost vg P pl γ phys2 slots2 := by
  refine MallocngX86HeapCorePAt_rebudget fun st pe1 se1 _ hP => ?_
  unfold HeapStatePred.ShiftMono at hmono
  exact ⟨phys1 - phys2 + pe1, slots1 - slots2 + se1, by omega, by omega, hmono hp hs hP⟩

public theorem MallocngX86HeapPAt_mono
    {ghost : X86.GhostNatMapOps} {vg : VaGranularity} {P : HeapStatePred}
    (hmono : P.ShiftMono) {pl : LinkPlacement} {tp : BitVec 64} {γ : ghost.GName}
    {phys1 phys2 slots1 slots2 : Nat} (hp : phys2 ≤ phys1) (hs : slots2 ≤ slots1) :
    MallocngX86HeapPAt ghost vg P pl tp γ phys1 slots1 ⊢
      MallocngX86HeapPAt ghost vg P pl tp γ phys2 slots2 := by
  rw [MallocngX86HeapPAt_eq_errno_sep, MallocngX86HeapPAt_eq_errno_sep]
  exact X86.sepConj_mono_right _ (MallocngX86HeapCorePAt_mono hmono hp hs)

private theorem allocTable_empty_hp (brk0 : BitVec 64) :
    (Pure.MallocngState.empty brk0).allocTable = (fun _ => none) := by
  funext k; simp [Pure.MallocngState.allocTable, Pure.MallocngState.empty]

/-- Initialize `MallocngX86HeapCorePAt` (without `ErrnoOwn`) from zeroed ELF `.bss` globals
    (`__malloc_context`, `__malloc_lock`), `brkOwn brk0 brk0`, `physMemOwn`, and `vaSlotsAt`. -/
public theorem MallocngX86HeapCorePAt_init
    (ghost : X86.GhostNatMapOps := X86.ghostNatMapOps)
    (vg : VaGranularity) {P : HeapStatePred} (pl : LinkPlacement)
    (brk0 : BitVec 64) (physInit slotsInit : Nat)
    (hmin : Pure.PURE_MMAP_MIN_ADDR ≤ brk0.toNat)
    (hlim : brk0.toNat + 2 ^ 40 ≤ X86_USER_VA_LIMIT.toNat)
    (hcap : physInit ≤ maxHeapPhysInit vg)
    (hP0 : P (Pure.MallocngState.empty brk0) physInit 0 slotsInit 0) :
    (X86.ptsTo (pl.atomAddr malloc_contextAtomId) .full (List.replicate Pure.MALLOC_CONTEXT_BYTES 0#8) ∗
     X86.ptsTo (pl.atomAddr malloc_lockAtomId) .full (List.replicate 4 0#8) ∗
     X86.brkOwn brk0 brk0 ∗
     X86.physMemOwn physInit ∗
     X86.vaSlotsAt vg slotsInit) ⊢
    |==> ∃ₛ γ : ghost.GName, MallocngX86HeapCorePAt ghost vg P pl γ physInit slotsInit := by
  have hcap' : physInit ≤ X86_MAX_HEAP_PHYS_INIT := by simpa [maxHeapPhysInit_eq] using hcap
  have hBrkLim : brk0.toNat + 16384 + X86_MAX_HEAP_PHYS_INIT ≤ X86_USER_VA_LIMIT.toNat := by
    have hM : 16384 + X86_MAX_HEAP_PHYS_INIT ≤ 2 ^ 40 := by decide
    omega
  have hHeapInit := mallocngHeapInv_init_from_bss (vg := vg) (pl := pl)
    (brk0 := brk0) (physAvail := physInit) (slotsAvail := slotsInit) hmin hlim
  have hExtra := allocatorExtraInv_empty_intro (brk0 := brk0) (physAvail := physInit) hcap' hBrkLim
  refine X86.Entails.trans (by sep_perm :
    _ ⊢ ((X86.ptsTo (pl.atomAddr malloc_contextAtomId) .full (List.replicate Pure.MALLOC_CONTEXT_BYTES 0#8) ∗
          X86.ptsTo (pl.atomAddr malloc_lockAtomId) .full (List.replicate 4 0#8) ∗
          X86.brkOwn brk0 brk0 ∗ X86.physMemOwn physInit ∗ X86.vaSlotsAt vg slotsInit) ∗
         X86.emp ∗ X86.emp)) ?_
  refine X86.Entails.trans (X86.sepConj_mono hHeapInit
    (X86.sepConj_mono ghost.alloc_empty hExtra)) ?_
  refine X86.Entails.trans (X86.sepConj_mono_right _ (X86.bupd_frame_r _ _)) ?_
  refine X86.Entails.trans (X86.bupd_sepConj _ _) (X86.bupd_mono ?_)
  refine X86.Entails.trans (by sep_perm :
    _ ⊢ ((∃ₛ γ, ghost.auth γ (fun _ => none)) ∗
         (MallocngHeapInv x86VmResources vg pl physInit slotsInit (Pure.MallocngState.empty brk0) ∗
          AllocatorExtraInv physInit (Pure.MallocngState.empty brk0)))) ?_
  rw [X86.sepExists_sepConj_left]
  refine X86.sepExists_mono fun γ => ?_
  unfold MallocngX86HeapCorePAt
  refine X86.Entails.trans ?_ (X86.sepExists_intro _ (Pure.MallocngState.empty brk0))
  refine X86.Entails.trans ?_ (X86.sepExists_intro _ 0)
  refine X86.Entails.trans ?_ (X86.sepExists_intro _ 0)
  refine X86.Entails.trans ?_ (X86.sepExists_intro _ [])
  rw [allocTable_empty_hp, Nat.add_zero, Nat.add_zero]
  dsimp only [sepList]
  exact X86.pure_sepConj_intro_left hP0 (by sep_perm)

/-! ## 3. Authoritative Two-Half Ghost Mode Token (`modeTokAuth` / `modeTokFrag` / `modeTokFull`) -/

/-- Authoritative half of a byte-list ghost mode token at key `0` (backed by `X86.ghostNatMapAuth`). -/
@[expose] public def modeTokAuth (γ : X86.GName) (bs : List (BitVec 8)) : X86.SepProp :=
  X86.ghostNatMapAuth γ (fun k => if k = 0 then some bs else none)

/-- Fragment half of a byte-list ghost mode token at key `0` (backed by `X86.ghostNatMapFrag`). -/
@[expose] public def modeTokFrag (γ : X86.GName) (bs : List (BitVec 8)) : X86.SepProp :=
  X86.ghostNatMapFrag γ 0 .full bs

/-- Full updatable byte-list ghost mode token (`modeTokAuth γ bs ∗ modeTokFrag γ bs`). -/
@[expose] public def modeTokFull (γ : X86.GName) (bs : List (BitVec 8)) : X86.SepProp :=
  modeTokAuth γ bs ∗ modeTokFrag γ bs

public theorem modeTokFull_eq (γ : X86.GName) (bs : List (BitVec 8)) :
    modeTokFull γ bs = (modeTokAuth γ bs ∗ modeTokFrag γ bs) := rfl

public theorem modeTok_alloc (bs : List (BitVec 8)) :
    X86.emp ⊢ |==> ∃ₛ γ : X86.GName, modeTokFull γ bs := by
  refine X86.Entails.trans X86.ghostNatMap_alloc_empty ?_
  refine X86.Entails.trans (X86.bupd_mono (X86.sepExists_elim fun γ =>
    X86.Entails.trans (X86.ghostNatMap_insert (γ := γ) (m := fun _ => none) (k := 0) bs rfl)
      (X86.bupd_mono (X86.sepExists_intro (fun g => modeTokFull g bs) γ)))) ?_
  exact X86.bupd_idemp _

public theorem modeTok_agree (γ : X86.GName) (bs1 bs2 : List (BitVec 8)) :
    (modeTokAuth γ bs1 ∗ modeTokFrag γ bs2) ⊢ ⌜bs1 = bs2⌝ := by
  unfold modeTokAuth modeTokFrag
  refine X86.Entails.trans X86.ghostNatMap_lookup (X86.pure_elim fun h => ?_)
  simp only [↓reduceIte, Option.some.injEq] at h
  exact X86.pure_intro h

public theorem modeTok_update (γ : X86.GName) (bs bs' : List (BitVec 8)) :
    modeTokFull γ bs ⊢ |==> modeTokFull γ bs' := by
  unfold modeTokFull modeTokAuth modeTokFrag
  have hfn :
      (fun k' : Nat => if k' = 0 then some bs' else if k' = 0 then some bs else none) =
      (fun k' : Nat => if k' = 0 then some bs' else none) := by
    funext k'; split <;> rfl
  have hupd := X86.ghostNatMap_update (γ := γ)
    (m := fun k => if k = 0 then some bs else none) (k := 0) bs bs'
  rw [hfn] at hupd
  exact hupd

/-! ## 4. Open-Step State Transition Contracts (Shared by Lanes A–D & Pool Proofs) -/

/-- Exact size-class choice (`sc0` or `+1` neighbor bump on even `sc0 < 32`, `sc0 ≠ 6`) made by
    `__libc_malloc_impl` for `req < MMAP_THRESHOLD`. -/
@[expose] public def SlottedSizeClassChoice (req sc : Nat) : Prop :=
  sc = Pure.sizeToClass req ∨
  (Pure.sizeToClass req < 32 ∧ Pure.sizeToClass req % 2 = 0 ∧
    Pure.sizeToClass req ≠ 6 ∧ sc = Pure.sizeToClass req + 1)

public theorem SlottedSizeClassChoice.to_or {req sc : Nat} (h : SlottedSizeClassChoice req sc) :
    sc = Pure.sizeToClass req ∨ sc = Pure.sizeToClass req + 1 :=
  h.imp id fun h2 => h2.2.2.2

/-- Musl's size-class bump usage guard in `__libc_malloc_impl`: bumping an even class `sc0 < 32`
    (`sc0 ≠ 6`) to `sc0 + 1` requires `usage_by_class[sc0] = 0` and
    `usage_by_class[sc0 + 1] ≤ 12` (under `PoolStructInv`). -/
@[expose] public def SlottedBumpUsageGuard (st : Pure.MallocngState) (req sc : Nat) : Prop :=
  let sc0 := Pure.sizeToClass req
  sc = sc0 + 1 →
    (st.usageByClass.getD sc0 0#64).toNat = 0 ∧
    ((st.usageByClass.getD (sc0 + 1) 0#64).toNat ≤ 12 ∨
      (st.usageByClass.getD (sc0 + 1) 0#64 + 3#64).toNat ≤ 12) ∧
    (Pure.PoolStructInv st → (st.usageByClass.getD (sc0 + 1) 0#64).toNat ≤ 12)

public theorem SlottedBumpUsageGuard.of_eq {st : Pure.MallocngState} {req sc : Nat}
    (heq : sc = Pure.sizeToClass req) : SlottedBumpUsageGuard st req sc :=
  fun h => absurd (heq.symm.trans h) (by omega)

/-- Fast-pool precondition for `alloc_slot(sc, req)` when `fastSmall = true`. -/
@[expose] public def AllocSlotFastSmallPre (sc req : Nat) (st : Pure.MallocngState)
    (physBudget slotsBudget : Nat) : Prop :=
  (∀ c < 48, (∀ g ∈ st.groups, g.sc = c → g.availMask = 0#32 ∧ g.freedMask = 0#32) →
    (st.usageByClass.getD c 0#64).toNat < 8) ∧
  Pure.allocSlotMaxDepth sc + 1 ≤ st.freeMetaRing.length + st.availMetaCount ∧
  (((39 ≤ sc ∧ 1 ≤ req ∧ AsmCore.pageAlignUp (req + 20) < Pure.sizeClassStride sc + 16 ∧
      AsmCore.pageAlignUp (req + 20) ≤ physBudget ∧ 2 ≤ slotsBudget)) ∨
    ((((Pure.isSwissSmallChainSc sc = true ∧
          ((∀ g0 ∈ st.groups, g0.sc = sc → g0.availMask = 0#32 ∧ g0.freedMask = 0#32) →
            (if sc ≤ 23 then 8192 else Pure.maxSmallRootPhys sc) ≤ physBudget)) ∨
        ((sc = 32 ∨ sc = 36) ∧
          ((∀ g0 ∈ st.groups, g0.sc = sc → g0.availMask = 0#32 ∧ g0.freedMask = 0#32) →
            Pure.maxSmallRootPhys sc ≤ physBudget))) ∧
      Pure.sizeClassStride sc + 16 ≤ AsmCore.pageAlignUp (req + 20) ∧
      2 ≤ slotsBudget)) ∨
    (∃ (gPos0 : Nat) (hg0 : gPos0 < st.groups.length) (rest0 : List Nat),
      st.activeRings[sc]? = some ((st.groups[gPos0]'hg0).groupId :: rest0) ∧
      ((st.groups[gPos0]'hg0).availMask ||| (st.groups[gPos0]'hg0).freedMask) ≠ 0#32))

/-- Sharp postcondition of `alloc_slot(sc, req)` when `fastSmall = true`. -/
@[expose] public def AllocSlotFastSmallPost (sc req : Nat) (st st' : Pure.MallocngState)
    (gPos physBudget slotsBudget physBudget' slotsBudget' : Nat) : Prop :=
  st'.metaAreas.length = st.metaAreas.length ∧
  st'.groups.length + st'.freeMetaRing.length + st'.availMetaCount =
    st.groups.length + st.freeMetaRing.length + st.availMetaCount ∧
  (((∀ g' ∈ st'.groups, 0 < g'.mapPages → ∃ g0 ∈ st.groups, g'.groupId = g0.groupId) ∧
      (st'.groups.map Pure.GroupDesc.physBytes).sum =
        (st.groups.map Pure.GroupDesc.physBytes).sum ∧
      physBudget' = physBudget ∧
      slotsBudget' = slotsBudget) ∨
    (∃ newG ∈ st'.groups,
      0 < newG.mapPages ∧
      st.nextGroupId ≤ newG.groupId ∧
      (∀ g0 ∈ st.groups, g0.sc = newG.sc → g0.availMask = 0#32 ∧ g0.freedMask = 0#32) ∧
      (∀ g' ∈ st'.groups, 0 < g'.mapPages →
        g'.groupId = newG.groupId ∨ ∃ g0 ∈ st.groups, g'.groupId = g0.groupId) ∧
      (st'.groups.map Pure.GroupDesc.physBytes).sum =
        (st.groups.map Pure.GroupDesc.physBytes).sum + newG.physBytes ∧
      physBudget' + newG.physBytes = physBudget ∧
      slotsBudget' + 2 = slotsBudget ∧
      ((39 ≤ sc ∧ 1 ≤ req ∧ AsmCore.pageAlignUp (req + 20) < Pure.sizeClassStride sc + 16 →
          gPos < st'.groups.length ∧ st'.groups[gPos]? = some newG ∧
          newG.sc = sc ∧ newG.lastIdx = 0 ∧
          newG.physBytes = AsmCore.pageAlignUp (req + 20) ∧
          newG.stride < Pure.sizeClassStride sc) ∧
        ((Pure.isSwissSmallChainSc sc = true ∨ sc = 32) ∧
            Pure.sizeClassStride sc + 16 ≤ AsmCore.pageAlignUp (req + 20) →
          Pure.isSwissRetainedRootSc newG.sc = true ∧
          newG.sc ≤ 32 ∧
          (Pure.isSwissSmallChainSc sc = true → newG.sc ≤ 29) ∧
          1 ≤ newG.lastIdx ∧
          (newG.sc % 4 = 0 ∨ newG.sc % 4 = 2 → 2 ≤ newG.lastIdx) ∧
          Pure.sizeClassStride newG.sc ≤ newG.stride ∧
          newG.physBytes ≤ Pure.maxSmallRootPhys newG.sc) ∧
        (sc = 36 ∧ Pure.sizeClassStride sc + 16 ≤ AsmCore.pageAlignUp (req + 20) →
          Pure.isSwissRetainedRootSc newG.sc = true ∧
          newG.sc = 36 ∧
          Pure.sizeClassStride 36 ≤ newG.stride ∧
          newG.physBytes ≤ Pure.maxSmallRootPhys 36 ∧
          (2 ≤ newG.lastIdx ∨
            (gPos < st'.groups.length ∧ st'.groups[gPos]? = some newG ∧
              newG.lastIdx = 0 ∧ newG.physBytes = AsmCore.pageAlignUp (req + 20)))))))

/-- Tighter physical-memory consumption cap under `∀ c < 48, usageByClass[c] < 8`. -/
@[expose] public def smallUsagePhysCap (sc req : Nat) : Nat :=
  if sc ≤ 23 then 4096 * (Pure.allocSlotMaxDepth sc + 1) + 16384
  else 4096 +
    (if 39 ≤ sc ∧ 1 ≤ req ∧ AsmCore.pageAlignUp (req + 20) < Pure.sizeClassStride sc + 16 then
      AsmCore.pageAlignUp (req + 20)
    else Pure.maxSmallRootPhys sc)

/-- Standard (`fastSmall = false`) budget and open-trace postcondition of `alloc_slot(sc, req)`. -/
@[expose] public def AllocSlotStdPost (sc req : Nat) (st st' : Pure.MallocngState)
    (physBudget slotsBudget physBudget' slotsBudget' : Nat) : Prop :=
  physBudget - Pure.allocSlotPhysNeed sc req ≤ physBudget' ∧
  slotsBudget - Pure.allocSlotSlotsNeed sc ≤ slotsBudget' ∧
  ((∀ c < 48, (∀ g ∈ st.groups, g.sc = c → g.availMask = 0#32 ∧ g.freedMask = 0#32) →
      (st.usageByClass.getD c 0#64).toNat < 8) →
    physBudget - smallUsagePhysCap sc req ≤ physBudget') ∧
  Pure.AllocSlotOpenTrace sc req st st' physBudget slotsBudget physBudget' slotsBudget'

/-- Group-level correspondence across `alloc_slot`. -/
@[expose] public def AllocSlotGroupsRel (st st' : Pure.MallocngState) : Prop :=
  (∀ g' ∈ st'.groups,
    (∃ g0 ∈ st.groups,
      g'.groupId = g0.groupId ∧ g'.sc = g0.sc ∧ g'.lastIdx = g0.lastIdx ∧
      g'.mapPages = g0.mapPages ∧ g'.stride = g0.stride ∧
      (g'.slots.filterMap fun sl => match sl with | .userAlloc _ r _ => some r | _ => none) =
        (g0.slots.filterMap fun sl => match sl with | .userAlloc _ r _ => some r | _ => none)) ∨
    (st.nextGroupId ≤ g'.groupId ∧
      (g'.slots.filterMap fun sl => match sl with | .userAlloc _ r _ => some r | _ => none) = [])) ∧
  (∀ g0 ∈ st.groups, ∃ g' ∈ st'.groups,
    g'.groupId = g0.groupId ∧ g'.sc = g0.sc ∧ g'.lastIdx = g0.lastIdx ∧
    g'.mapPages = g0.mapPages ∧ g'.stride = g0.stride)

/-- Structural invariant, user-alloc count, group preservation, and mode-specific budget bundle
    exported by open-pool `alloc_slot(sc, req)`. -/
@[expose] public def AllocSlotExtraPost (fastSmall : Bool) (sc req : Nat)
    (st st' : Pure.MallocngState) (gPos physBudget slotsBudget physBudget' slotsBudget' : Nat) : Prop :=
  (∀ k, Pure.PoolStructInvWithInFlight st k → Pure.PoolStructInvExceptAt st' gPos k) ∧
  Pure.slottedUserAllocCount st' = Pure.slottedUserAllocCount st ∧
  Pure.mmap63UserAllocCount st' = Pure.mmap63UserAllocCount st ∧
  (∀ gidLo, Pure.slottedUserAllocCountAfter st' gidLo = Pure.slottedUserAllocCountAfter st gidLo) ∧
  st.nextGroupId ≤ st'.nextGroupId ∧
  AllocSlotGroupsRel st st' ∧
  (if fastSmall then
    AllocSlotFastSmallPost sc req st st' gPos physBudget slotsBudget physBudget' slotsBudget'
   else
    AllocSlotStdPost sc req st st' physBudget slotsBudget physBudget' slotsBudget')

/-- Granularity-parameterized pure state-transition relation for slotted (`req < MMAP_THRESHOLD`)
    `malloc`. -/
@[expose] public def SlottedOpenStepAt (vg : VaGranularity) (fastSmall : Bool)
    (req physBudget slotsBudget : Nat) (st st'' : Pure.MallocngState)
    (physRem slotsRem : Nat) : Prop :=
  Pure.MallocngStateInv st'' ∧
  4096 * st''.metaAreas.length + (st''.groups.map Pure.GroupDesc.physBytes).sum +
    physRem ≤ maxHeapPhysInit vg ∧
  physRem ≤ physBudget ∧ slotsRem ≤ slotsBudget ∧
  ∃ (sc gPos : Nat) (st' : Pure.MallocngState) (hgPos : gPos < st'.groups.length) (off : Nat),
    sc < 48 ∧ SlottedSizeClassChoice req sc ∧ Pure.AllocSlotPostOk sc req st' gPos ∧
    AllocSlotExtraPost fastSmall sc req st st' gPos physBudget slotsBudget physRem slotsRem ∧
    (off < 256 ∧ SlottedBumpUsageGuard st req sc) ∧ 16 * off + req + 4 ≤ (st'.groups[gPos]'hgPos).stride ∧
    let g := st'.groups[gPos]'hgPos
    let g' : Pure.GroupDesc :=
      { g with availMask := Pure.popLowestBit32 g.availMask
               slots := g.slots.set (Pure.ctz32Pure g.availMask) (.userAlloc st'.nextAllocId req off) }
    st'' = Pure.commitUserAllocState st' gPos g'

public abbrev SlottedOpenStep := SlottedOpenStepAt .gib64

/-- Pure `ctx.seq` / `ctx.unmap_seq` advance performed before individual `mmap` (`sc = 63`). -/
@[expose] public def advanceSeqState (st : Pure.MallocngState) : Pure.MallocngState :=
  match st.seq == 0xff#8 with
  | true => { st with unmapSeq := List.replicate 32 0#8, seq := 1#8 }
  | false => { st with seq := st.seq + 1#8 }

/-- Granularity-parameterized pure state-transition and exact resource-conservation relation for
    the individual-`mmap` (`sc = 63`, `MMAP_THRESHOLD ≤ req`) path of `__libc_malloc_impl`. -/
@[expose] public def Mmap63OpenStepAt (vg : VaGranularity) (fastOnly : Bool)
    (req physBudget slotsBudget : Nat) (st st' : Pure.MallocngState)
    (newG : Pure.GroupDesc) (physRem slotsRem : Nat) : Prop :=
  Pure.MallocngStateInv st' ∧
  4096 * st'.metaAreas.length + (st'.groups.map Pure.GroupDesc.physBytes).sum +
    physRem ≤ maxHeapPhysInit vg ∧
  (∃ (st2 : Pure.MallocngState) (m grpAddr : BitVec 64) (off : Nat),
    Pure.AllocMetaPostPure (advanceSeqState st) st2 m ∧
    let st2_mc : Pure.MallocngState := { st2 with mmapCounter := (st2.mmapCounter + 1) % 2 ^ 32 }
    newG = Pure.mkMmap63Group st2_mc m grpAddr (AsmCore.pageAlignUp (req + 20) / 4096) req off ∧
    st' = Pure.insertMmap63GroupState st2_mc newG) ∧
  newG.groupId = st.nextGroupId ∧
  st'.nextGroupId = st.nextGroupId + 1 ∧
  st'.nextAllocId = st.nextAllocId + 1 ∧
  newG.sc = Pure.MMAP_SC ∧
  newG.lastIdx = 0 ∧
  newG.mapPages = AsmCore.pageAlignUp (req + 20) / 4096 ∧
  newG.physBytes = AsmCore.pageAlignUp (req + 20) ∧
  (∃ off, newG.slots = [.userAlloc st.nextAllocId req off]) ∧
  st'.groups = st.groups ++ [newG] ∧
  st'.activeRings = st.activeRings ∧
  st'.usageByClass = st.usageByClass ∧
  (((st.freeMetaRing ≠ [] ∨ 0 < st.availMetaCount) ∧
      st'.metaAreas.length = st.metaAreas.length ∧
      st'.freeMetaRing.length + st'.availMetaCount + 1 =
        st.freeMetaRing.length + st.availMetaCount ∧
      physRem = physBudget - AsmCore.pageAlignUp (req + 20) ∧
      slotsRem = slotsBudget - vmaTokenSlotCost vg (AsmCore.pageAlignUp (req + 20))) ∨
    (fastOnly = false ∧
      st.freeMetaRing = [] ∧
      st.availMetaCount = 0 ∧
      st'.metaAreas.length = st.metaAreas.length + 1 ∧
      st'.freeMetaRing = [] ∧
      st'.availMetaCount = 100 ∧
      physBudget - AsmCore.pageAlignUp (req + 20) - 4096 ≤ physRem ∧
      physRem ≤ physBudget - AsmCore.pageAlignUp (req + 20) - 4096 ∧
      slotsBudget - (vmaTokenSlotCost vg (AsmCore.pageAlignUp (req + 20)) + 2) ≤ slotsRem ∧
      slotsRem ≤ slotsBudget - vmaTokenSlotCost vg (AsmCore.pageAlignUp (req + 20))))

public abbrev Mmap63OpenStep := Mmap63OpenStepAt .gib64

/-- List of live user-allocation request sizes held inside group `g`. -/
@[expose] public def groupUserAllocReqs (g : Pure.GroupDesc) : List Nat :=
  g.slots.filterMap fun sl => match sl with | .userAlloc _ r _ => some r | _ => none

/-- Exact group preservation across `nontrivial_free` (preserving identity, layout, request sizes,
    parent link, and live allocation IDs). -/
@[expose] public def GroupPreservedFrom (g' g : Pure.GroupDesc) : Prop :=
  g'.groupId = g.groupId ∧ g'.sc = g.sc ∧ g'.lastIdx = g.lastIdx ∧
    g'.mapPages = g.mapPages ∧ g'.stride = g.stride ∧
    groupUserAllocReqs g' = groupUserAllocReqs g ∧ g'.parentSlot = g.parentSlot ∧
    Pure.userAllocIds g' = Pure.userAllocIds g

@[expose] public def GroupsSubPreserved (gs' gs : List Pure.GroupDesc) : Prop :=
  ∀ g' ∈ gs', ∃ g ∈ gs, GroupPreservedFrom g' g

@[expose] public def UserAllocCountsEq (st' st : Pure.MallocngState) : Prop :=
  Pure.slottedUserAllocCount st' = Pure.slottedUserAllocCount st ∧
  Pure.mmap63UserAllocCount st' = Pure.mmap63UserAllocCount st ∧
  ∀ gidLo, Pure.slottedUserAllocCountAfter st' gidLo = Pure.slottedUserAllocCountAfter st gidLo

public theorem UserAllocCountsEq.refl (st : Pure.MallocngState) : UserAllocCountsEq st st :=
  ⟨rfl, rfl, fun _ => rfl⟩

public theorem UserAllocCountsEq.trans {st2 st1 st0 : Pure.MallocngState}
    (h1 : UserAllocCountsEq st2 st1) (h2 : UserAllocCountsEq st1 st0) : UserAllocCountsEq st2 st0 :=
  ⟨h1.1.trans h2.1, h1.2.1.trans h2.2.1, fun gidLo => (h1.2.2 gidLo).trans (h2.2.2 gidLo)⟩

/-- Vacated 3-byte header written by `__libc_free` (`[ptr - 3] = 0xff, [ptr - 2] = 0`). -/
@[expose] public def vacatedHdr3Hp (offUnits : Nat) : BitVec 8 × BitVec 16 :=
  if offUnits == 0 then (0xff#8, 0#16) else (0xe0#8, BitVec.ofNat 16 offUnits)

/-- Open-state postcondition facts relating pre-state `st` (where `(gPos, idx)` held
    `.userAlloc allocId req off`) to post-state `st'` and `unmapPages` after `free(ptr)`. -/
public structure FreeBlockOpenPost (st : Pure.MallocngState) (gPos idx allocId req off : Nat)
    (st' : Pure.MallocngState) (unmapPages : Nat) : Prop where
  hgPos : gPos < st.groups.length
  inv : Pure.MallocngStateInv st'
  pool_inv : Pure.PoolStructInv st → Pure.PoolStructInv st'
  allocTable_eq : st'.allocTable = (fun k' => if k' = allocId then some [] else st.allocTable k')
  meta_next : st'.metaAreas.length = st.metaAreas.length ∧ st'.nextGroupId = st.nextGroupId
  meta_budget_eq :
    st'.groups.length + st'.freeMetaRing.length + st'.availMetaCount =
      st.groups.length + st.freeMetaRing.length + st.availMetaCount
  vac_counts_sub :
    let stVac := Pure.vacateSlotState st gPos idx (vacatedHdr3Hp off)
    UserAllocCountsEq st' stVac ∧ GroupsSubPreserved st'.groups stVac.groups
  phys_sum :
    (st'.groups.map Pure.GroupDesc.physBytes).sum + unmapPages * 4096 =
      (st.groups.map Pure.GroupDesc.physBytes).sum
  mapped_count_eq :
    (st'.groups.filter (fun g => decide (0 < g.mapPages))).length +
      (if 0 < unmapPages then 1 else 0) =
      (st.groups.filter (fun g => decide (0 < g.mapPages))).length
  mmap_and_refund :
    let g0 := st.groups[gPos]'hgPos
    (g0.sc = Pure.MMAP_SC → unmapPages = g0.mapPages ∧ ∀ g' ∈ st'.groups, g'.groupId ≠ g0.groupId) ∧
      Pure.freePhysRefund req ≤ unmapPages * 4096
  singleton_short_unmap :
    let g0 := st.groups[gPos]'hgPos
    g0.sc < 48 ∧ g0.lastIdx = 0 ∧ 0 < g0.mapPages ∧ g0.stride < Pure.sizeClassStride g0.sc →
      unmapPages = g0.mapPages
  large_last_unmap :
    let g0 := st.groups[gPos]'hgPos
    Pure.PoolStructInv st →
      39 ≤ g0.sc ∧ g0.sc < 48 ∧ g0.userAllocCount = 1 →
      0 < g0.mapPages ∧ unmapPages = g0.mapPages
  unmapped_erased :
    0 < unmapPages →
      ∃ g ∈ (Pure.vacateSlotState st gPos idx (vacatedHdr3Hp off)).groups,
        0 < g.mapPages ∧ unmapPages = g.mapPages ∧ ∀ g' ∈ st'.groups, g'.groupId ≠ g.groupId

/-- Universal-`newReq` in-place slack-resize preservation obligation (`P → R`) for `realloc`. -/
public abbrev ReallocInplaceStepAt (vg : VaGranularity) (P R : HeapStatePred)
    (oldReq physAvail slotsAvail : Nat) : Prop :=
  ∀ (st : Pure.MallocngState) (physExtra slotsExtra allocId newReq gPos idx off : Nat)
    (hgPos : gPos < st.groups.length) (hidx : idx < (st.groups[gPos]'hgPos).slots.length),
    Pure.MallocngStateInv st →
    4096 * st.metaAreas.length + (st.groups.map Pure.GroupDesc.physBytes).sum +
      physAvail + physExtra ≤ maxHeapPhysInit vg →
    P st physAvail physExtra slotsAvail slotsExtra →
    (st.groups[gPos]'hgPos).slots[idx]'hidx = .userAlloc allocId oldReq off →
    (st.groups[gPos]'hgPos).sc < 48 → oldReq ≤ newReq →
    newReq ≤ ((st.groups[gPos]'hgPos).stride - 4) - 16 * off → newReq ≤ 131051 →
    Pure.reallocPhysCost newReq ≤ physAvail → Pure.reallocSlotsCost newReq ≤ slotsAvail →
    R (Pure.inPlaceResizeState st gPos idx allocId newReq off)
      (physAvail - Pure.reallocPhysCost newReq + Pure.freePhysRefund oldReq)
      (physAvail - (physAvail - Pure.reallocPhysCost newReq + Pure.freePhysRefund oldReq) + physExtra)
      (slotsAvail - Pure.reallocSlotsCost newReq)
      (slotsAvail - (slotsAvail - Pure.reallocSlotsCost newReq) + slotsExtra)

/-- Universal-`newReq` `MMAP_SC` `mremap` resize preservation obligation (`P → R`) for `realloc`. -/
public abbrev ReallocMremapStepAt (vg : VaGranularity) (P R : HeapStatePred)
    (oldReq physAvail slotsAvail : Nat) : Prop :=
  ∀ (st : Pure.MallocngState) (physExtra slotsExtra allocId newReq gPos off : Nat)
    (hgPos : gPos < st.groups.length) (hidx0 : 0 < (st.groups[gPos]'hgPos).slots.length)
    (newBase : BitVec 64) (newPages : Nat),
    Pure.MallocngStateInv st →
    4096 * st.metaAreas.length + (st.groups.map Pure.GroupDesc.physBytes).sum +
      physAvail + physExtra ≤ maxHeapPhysInit vg →
    P st physAvail physExtra slotsAvail slotsExtra →
    (st.groups[gPos]'hgPos).slots[0]'hidx0 = .userAlloc allocId oldReq off →
    (st.groups[gPos]'hgPos).sc = Pure.MMAP_SC → (st.groups[gPos]'hgPos).mapPages ≤ newPages →
    newPages * 4096 = Pure.mmapAllocPageBytes newReq (16 * off) →
    oldReq ≤ newReq → Pure.MMAP_THRESHOLD ≤ newReq → newReq ≤ maxMallocReqAt vg →
    Pure.reallocPhysCost newReq ≤ physAvail → Pure.reallocSlotsCost newReq ≤ slotsAvail →
    Pure.PURE_MMAP_MIN_ADDR ≤ newBase.toNat → newBase.toNat % AsmCore.PAGE_SIZE = 0 →
    newBase.toNat + newPages * 4096 ≤ X86_USER_VA_LIMIT.toNat →
    R (Pure.mremapResizeState st gPos newBase newPages allocId newReq off)
      (physAvail - (newPages * 4096 - (st.groups[gPos]'hgPos).mapPages * 4096))
      physExtra
      (slotsAvail - (vmaTokenSlotCost vg (newPages * 4096) -
        vmaTokenSlotCost vg ((st.groups[gPos]'hgPos).mapPages * 4096)))
      slotsExtra

end VerifiedLibraries.MallocngX86
