/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import CaseStudies.Hashbrown.Spec.Core
public import CaseStudies.Hashbrown.Proofs.X86.MapSpecs
public import VerifiedLibraries.MallocngX86.Proofs.TablePool
public import VerifiedLibraries.MuslRustX86.Proofs.VmMmap
public import VerifiedLibraries.MuslRustX86.Proofs.MemOps
public import VerifiedLibraries.MuslRustX86.Proofs.Spec
public import VerifiedLibraries.RustStdX86.Proofs.RawVecGrow
public import VerifiedLibraries.RustStd.Proofs.Pure.HashbrownPool
public import ProofLib.X86.Process.ElfInit

import VerifiedLibraries.MuslRustX86.Proofs.VmOps
import VerifiedLibraries.MuslRustX86.Proofs.Leaves
import VerifiedLibraries.MallocngX86.Proofs.Leaves
import VerifiedLibraries.MallocngX86.Proofs.TablePoolBase
import VerifiedLibraries.Mallocng.Proofs.Pure.SlabPoolInv
import VerifiedLibraries.RustStdX86.Proofs.AllocLeaves
import ProofLib.X86.Sep.Tactics

/-!
# Placement-Generic Allocator, `TablePool`, & Budget Adapters (`CaseStudies.Hashbrown.Proofs.X86.LinkAlloc`)

Bridges `VerifiedLibraries.MallocngX86.Proofs.TablePool` (`TablePool`, `PoolInitHeap`,
`PoolModeHeap`, `mkPoolMallocngX86Iface`), `VerifiedLibraries.MuslRustX86` VM/mem/lock/errno
leaves, and `CaseStudies.Hashbrown`'s 1-instruction Rust allocator shims (`__rust_alloc`,
`__rust_dealloc`, `__rust_realloc`, `__rust_no_alloc_shim_is_unstable_v2`) into the
single-heap `HbAllocModel` and `RawVecGrow` / `OnceLockInit` / `StdoutPrintChain` contracts.
-/

set_option autoImplicit false

namespace CaseStudies.Hashbrown.X86

open AtomSep (Dfrac VaGranularity)
open _root_.X86 (X86Regs Reg64 X86_USER_VA_LIMIT)
open _root_.X86.ObjLink (LinkPlacement CodeAtom CodeAtomLoaded GotSlotFrozen)
open ProofLib.V4 ProofLib.X86.V4 ProofLib.X86.ABI
open VerifiedLibraries.MallocngX86
open VerifiedLibraries.MuslRustX86
open VerifiedLibraries.RustStdX86
open scoped _root_.X86.SepNotation

public section

/-! ## 1. General `FnSpecAt` Combinators -/

/-- General consequence + ghost-update + frame rule for `FnSpecAt`. -/
theorem fnSpecAt_conseq_frame {runCfg : _root_.X86.RunCfg} {entryAddr : BitVec 64}
    {ctx : _root_.X86.SepProp} {s s' : FnSpec}
    (hOk : FnSpecAt runCfg entryAddr ctx s)
    (Φ : X86Regs → Prop) (F : X86Regs → _root_.X86.SepProp)
    (hCc : s'.cc = s.cc) (hLm : s'.lm = s.lm) (hTls : s'.tls = s.tls)
    (hStack : s.stackNeed ≤ s'.stackNeed)
    (hPre : ∀ rb, s'.spec.pre (readCallConvArgs s.cc rb) ⊢
      |==> (⌜Φ rb⌝ ∗ s.spec.pre (readCallConvArgs s.cc rb) ∗ F rb))
    (hPost : ∀ rb rb', Φ rb →
      (s.spec.post (readCallConvArgs s.cc rb) (readCallConvRets s.cc rb') ∗ F rb) ⊢
        |==> s'.spec.post (readCallConvArgs s.cc rb) (readCallConvRets s.cc rb')) :
    FnSpecAt runCfg entryAddr ctx s' := by
  intro rb retAddr cap hAlign hDf hCap
  rw [hCc, hLm, hTls]
  have hBase := hOk rb retAddr cap hAlign hDf (Nat.le_trans hStack hCap)
  refine _root_.X86.Reaches.bupd_left
    (Q := ⌜Φ rb⌝ ∗ (ctx ∗ tlsRes s.tls ∗ x86V4Arch.ditInv s.lm ∗ _root_.X86.regsOwn rb ∗
      _root_.X86.retSlot (rb.readReg64 .rsp) retAddr ∗ _root_.X86.stackBytes (rb.readReg64 .rsp) cap ∗
      s.spec.pre (readCallConvArgs s.cc rb)) ∗ F rb)
    (by
      refine _root_.X86.Entails.trans (by sep_perm :
        _ ⊢ s'.spec.pre (readCallConvArgs s.cc rb) ∗
          (ctx ∗ tlsRes s.tls ∗ x86V4Arch.ditInv s.lm ∗ _root_.X86.regsOwn rb ∗
           _root_.X86.retSlot (rb.readReg64 .rsp) retAddr ∗ _root_.X86.stackBytes (rb.readReg64 .rsp) cap)) ?_
      refine _root_.X86.Entails.trans
        (_root_.X86.sepConj_mono_left _ (hPre rb))
        (_root_.X86.Entails.trans (_root_.X86.bupd_frame_r _ _) (_root_.X86.bupd_mono (by sep_perm)))) ?_
  refine _root_.X86.Reaches.pure_left fun hPhi => ?_
  have hFramed := _root_.X86.reaches_frame (F rb) hBase
  refine _root_.X86.Reaches.bupd_post (_root_.X86.Reaches.mono_post (fun pc' => ?_) hFramed)
  refine _root_.X86.Entails.trans (by sep_perm :
    _ ⊢ ⌜pc' = retAddr⌝ ∗
      ((∃ₛ rb' : X86Regs,
          ⌜SysvPreserved s.cc rb rb'⌝ ∗ _root_.X86.regsOwn rb' ∗
          _root_.X86.retSlot (rb.readReg64 .rsp) retAddr ∗
          _root_.X86.stackBytes (rb.readReg64 .rsp) cap ∗
          s.spec.post (readCallConvArgs s.cc rb) (readCallConvRets s.cc rb')) ∗ F rb)) ?_
  refine _root_.X86.pure_sepConj_elim_left fun hPc => ?_
  rw [_root_.X86.sepExists_sepConj_left]
  refine _root_.X86.sepExists_elim fun rb' => ?_
  refine _root_.X86.Entails.trans (by sep_perm :
    _ ⊢ (s.spec.post (readCallConvArgs s.cc rb) (readCallConvRets s.cc rb') ∗ F rb) ∗
      (⌜SysvPreserved s.cc rb rb'⌝ ∗ _root_.X86.regsOwn rb' ∗
        _root_.X86.retSlot (rb.readReg64 .rsp) retAddr ∗
        _root_.X86.stackBytes (rb.readReg64 .rsp) cap)) ?_
  refine _root_.X86.Entails.trans (_root_.X86.sepConj_mono_left _ (hPost rb rb' hPhi))
    (_root_.X86.Entails.trans (_root_.X86.bupd_frame_r _ _) (_root_.X86.bupd_mono ?_))
  refine _root_.X86.pure_sepConj_intro_left hPc ?_
  exact _root_.X86.Entails.trans (by sep_perm) (_root_.X86.sepExists_intro _ rb')

theorem fnSpecAt_weaken_ctx {cfg : _root_.X86.RunCfg} {entry : BitVec 64}
    {ctx1 ctx2 : _root_.X86.SepProp} {fs : FnSpec}
    (h : ctx2 ⊢ ctx1) (hf : FnSpecAt cfg entry ctx1 fs) :
    FnSpecAt cfg entry ctx2 fs := by
  intro rb retAddr cap hAlign hDf hCap
  exact _root_.X86.Reaches.mono_pre (_root_.X86.sepConj_mono_left _ h)
    (hf rb retAddr cap hAlign hDf hCap)

theorem fnSpecAt_lift_tls {cfg : _root_.X86.RunCfg} {entry : BitVec 64}
    {ctx : _root_.X86.SepProp} {fs : FnSpec} (tls : Option (BitVec 64))
    (hNone : fs.tls = none) (h : FnSpecAt cfg entry ctx fs) :
    FnSpecAt cfg entry ctx { fs with tls := tls } := by
  intro rb retAddr cap hAlign hDf hCap
  have hBase := h rb retAddr cap hAlign hDf hCap
  rw [hNone] at hBase
  refine _root_.X86.Reaches.mono_pre ?_ hBase
  cases tls with
  | none => exact _root_.X86.Entails.rfl
  | some tp =>
    dsimp only [tlsRes]
    refine _root_.X86.sepConj_mono_right _ ?_
    refine _root_.X86.Entails.trans (_root_.X86.sepConj_elim_right _ _) ?_
    rw [_root_.X86.emp_sepConj]
    exact _root_.X86.Entails.rfl

/-! ## 2. Pure Physical-Memory, `vaSlots` Budget, & Tight `1000`-Slot `TablePool` Transition -/

/-- Exact physical-memory budget partition for `hashbrown_cli_x86_64.elf`:
    after deducting `make_handler` altstack (`altRes ≤ 528,384` B) and capping at
    `X86_MAX_HEAP_PHYS_INIT` (`120 GiB`), the remaining pool covers `OnceLock<Stdin>`
    (`mallocPhysCost 8192 = 524,288` B), `Stdin::read_to_end` (`hashbrownStdinPhysBound N`),
    `HASHBROWN_POOL_OVERHEAD` (`524,288` B), and `hashbrownNetBudget N` for every `N ≤ 10 GiB`. -/
theorem hb_physInit_budget_bounds {N physAvail altRes : Nat}
    (hN : N ≤ CaseStudies.Hashbrown.HashbrownCliMaxStdin)
    (hBud : 8 * 2 ^ 20 + 8 * N ≤ physAvail)
    (hAlt : altRes ≤ 528384) :
    let physInit := min (physAvail - altRes) X86_MAX_HEAP_PHYS_INIT
    physInit ≤ X86_MAX_HEAP_PHYS_INIT ∧
    VerifiedLibraries.Mallocng.Pure.mallocPhysCost 8192 +
      (VerifiedLibraries.RustStd.Pure.hashbrownStdinPhysBound N +
        (VerifiedLibraries.Mallocng.Pure.HASHBROWN_POOL_OVERHEAD +
          VerifiedLibraries.RustStd.Pure.hashbrownNetBudget N)) ≤ physInit := by
  dsimp only
  constructor
  · exact Nat.min_le_right _ _
  · have hMaxN : CaseStudies.Hashbrown.HashbrownCliMaxStdin = 10 * 2 ^ 30 := rfl
    have hMaxHeap : X86_MAX_HEAP_PHYS_INIT = 120 * 2 ^ 30 := rfl
    have hStdinCost : VerifiedLibraries.Mallocng.Pure.mallocPhysCost 8192 = 524288 := by decide
    have hPoolOvh : VerifiedLibraries.Mallocng.Pure.HASHBROWN_POOL_OVERHEAD = 524288 := rfl
    have hBoundLe : VerifiedLibraries.RustStd.Pure.hashbrownStdinPhysBound N ≤ 6811648 + 8 * N := by
      unfold VerifiedLibraries.RustStd.Pure.hashbrownStdinPhysBound
      split <;> try omega
      split <;> try omega
      split <;> try omega
      split <;> try omega
      split <;> omega
    have hNet : VerifiedLibraries.RustStd.Pure.hashbrownNetBudget N =
        6811648 + 8 * N - VerifiedLibraries.RustStd.Pure.hashbrownStdinPhysBound N := rfl
    rw [hStdinCost, hPoolOvh, hNet]
    have hSum :
        524288 + (VerifiedLibraries.RustStd.Pure.hashbrownStdinPhysBound N +
          (524288 + (6811648 + 8 * N - VerifiedLibraries.RustStd.Pure.hashbrownStdinPhysBound N))) =
        7860224 + 8 * N := by omega
    rw [hSum]
    exact Nat.le_min.mpr ⟨by omega, by omega⟩

private theorem growLoopSlotsNeed_mono_maxLen :
    ∀ {fuel cap L1 L2 : Nat}, L1 ≤ L2 →
      VerifiedLibraries.RustStd.Pure.growLoopSlotsNeed fuel cap L1 ≤
        VerifiedLibraries.RustStd.Pure.growLoopSlotsNeed fuel cap L2
  | 0, _, _, _, _ => Nat.le_refl 0
  | fuel + 1, cap, L1, L2, hle => by
    unfold VerifiedLibraries.RustStd.Pure.growLoopSlotsNeed
    by_cases h1 : cap ≤ L1
    · have h2 : cap ≤ L2 := Nat.le_trans h1 hle
      simp only [h1, h2, ↓reduceIte]
      have ih := growLoopSlotsNeed_mono_maxLen (fuel := fuel)
        (cap := VerifiedLibraries.RustStd.Pure.defaultReadGrowCap cap) hle
      omega
    · simp only [h1, ↓reduceIte]
      exact Nat.zero_le _

private theorem stdin_slots_fin25 (i : Fin 25) :
    VerifiedLibraries.Mallocng.Pure.mallocSlotsCost (i.val + 8) +
      VerifiedLibraries.RustStd.Pure.growLoopSlotsNeed
        VerifiedLibraries.RustStd.Pure.STDIN_GROW_FUEL (i.val + 8) (10 * 2 ^ 30) ≤ 800 := by
  revert i; decide

/-- Tightened `vaSlots` bound (`≤ 800` slots) for `Stdin::read_to_end` up to `10 GiB`,
    fitting cleanly inside 47-bit x86-64's `x86VaInitSupply .gib64 = 1998` alongside
    `OnceLock<Stdin>` (`32`), altstack `mmap` (`2`), and `TablePool` (`1000`). -/
theorem hb_stdin_probe_and_loop_slots_le_800 {n0 L : Nat} (hn32 : n0 ≤ 32)
    (hL : L ≤ CaseStudies.Hashbrown.HashbrownCliMaxStdin) :
    let cap0 := VerifiedLibraries.RustStd.Pure.rawVecGrowCap 0 n0
    VerifiedLibraries.Mallocng.Pure.mallocSlotsCost cap0 +
      VerifiedLibraries.RustStd.Pure.growLoopSlotsNeed
        VerifiedLibraries.RustStd.Pure.STDIN_GROW_FUEL cap0 L ≤ 800 := by
  dsimp only
  let cap0 := VerifiedLibraries.RustStd.Pure.rawVecGrowCap 0 n0
  have h8 : 8 ≤ cap0 := VerifiedLibraries.RustStd.Pure.rawVecGrowCap_ge_eight 0 n0
  have h32 : cap0 ≤ 32 :=
    VerifiedLibraries.RustStd.Pure.rawVecGrowCap_le_of_bounds hn32 (by omega) (by omega)
  let idx : Fin 25 := ⟨cap0 - 8, by omega⟩
  have hfin := stdin_slots_fin25 idx
  have hEq : idx.val + 8 = cap0 := by dsimp [idx]; omega
  rw [hEq] at hfin
  have hMax : CaseStudies.Hashbrown.HashbrownCliMaxStdin = 10 * 2 ^ 30 := rfl
  rw [hMax] at hL
  have hmono := growLoopSlotsNeed_mono_maxLen
    (fuel := VerifiedLibraries.RustStd.Pure.STDIN_GROW_FUEL) (cap := cap0) hL
  change VerifiedLibraries.Mallocng.Pure.mallocSlotsCost cap0 +
    VerifiedLibraries.RustStd.Pure.growLoopSlotsNeed
      VerifiedLibraries.RustStd.Pure.STDIN_GROW_FUEL cap0 L ≤ 800
  omega

/-- `vaSlots` supply at `.gib64` (`1998` slots on 47-bit x86-64) covers altstack `mmap` (`2`),
    `OnceLock<Stdin>` (`32`), `Stdin::read_to_end` (`800`), and `TablePool` (`1000`). -/
theorem hb_slots_budget_bounds :
    2 + VerifiedLibraries.Mallocng.Pure.mallocSlotsCost 8192 + 800 + 1000 ≤
      _root_.X86.x86VaInitSupply .gib64 := by
  decide

/-- Tight `1000`-slot transition from `PoolInitHeapCore 2` into `TablePoolCore` (since
    `PoolStatePred` only requires `1000 ≤ 2 * mappedGroupCount st + se`, matching 47-bit x86-64's
    `x86VaInitSupply .gib64 = 1998`). -/
theorem poolCore_of_initHeapCore_1000 (γm γh : _root_.X86.GName) (pl : LinkPlacement)
    (netBudget : Nat) :
    PoolInitHeapCore γm γh pl 2 (VerifiedLibraries.Mallocng.Pure.HASHBROWN_POOL_OVERHEAD + netBudget)
      1000 ⊢
      |==> TablePoolCore γm γh pl netBudget 0 0 true := by
  refine _root_.X86.Entails.trans ?_ (_root_.X86.bupd_intro _)
  refine _root_.X86.sepConj_mono_right _
    (MallocngX86HeapCorePAt_rebudget (ghost := _root_.X86.ghostNatMapOps) (vg := .gib64)
      fun st pe1 se1 hinv hP => ?_)
  refine ⟨VerifiedLibraries.Mallocng.Pure.HASHBROWN_POOL_OVERHEAD + netBudget + pe1,
    1000 + se1, by omega, by omega, ?_⟩
  obtain ⟨hcw, htot2, hma, hsurp⟩ := hP
  have hma1 : 1 ≤ st.metaAreas.length := hma (by decide)
  let e := VerifiedLibraries.Mallocng.Pure.totalUserAllocCount st
  let gid := st.nextGroupId
  have hres := poolReserve_eq_add_initSurplus e
  have hovh : VerifiedLibraries.Mallocng.Pure.HASHBROWN_POOL_OVERHEAD = 524288 := rfl
  have hIsFalse : ∀ g ∈ st.groups, isPoolSmall gid gid gid g = false := by
    intro g hg
    have hlt : g.groupId < gid := (VerifiedLibraries.Mallocng.Pure.inv_group_wf hinv g hg).1
    unfold isPoolSmall isPoolGid
    simp [show ¬(gid ≤ g.groupId) by omega]
  have hFiltNil : st.groups.filter (isPoolSmall gid gid gid) = [] := by
    rw [List.filter_eq_nil_iff]
    intro g hg
    simp [hIsFalse g hg]
  refine ⟨rfl, rfl, hcw, hma1, by decide, e, gid, gid, gid, by omega,
    fun _ => ⟨htot2, rfl, rfl⟩, Nat.le_refl _, Nat.le_refl _, Nat.le_refl _,
    by omega, ?_, ?_, by simp; omega, ?_⟩
  · intro g hg hps
    rw [hIsFalse g hg] at hps; cases hps
  · intro r _
    have hNil : st.groups.filter (fun g => isPoolSmall gid gid gid g && (g.sc == r)) = [] := by
      rw [List.filter_eq_nil_iff]
      intro g hg
      simp [hIsFalse g hg]
    rw [hNil]; simp
  · unfold smallSpent
    rw [hFiltNil]
    simp only [List.map_nil, List.sum_nil, Bool.toNat_true, Nat.mul_one, Nat.sub_zero, Nat.add_zero]
    dsimp only [e] at hres ⊢; omega

/-! ## 3. `ExecveStackLayout` → `MuslRustX86` / `MallocngX86` Auxv & Libc Bridges -/

private theorem execveStackLayout_muslAuxvMem_from (sp : BitVec 64)
    (inputs : AsmCore.Process.ProcessInputs) (phdrAddr : BitVec 64) (phent phnum : Nat)
    (entryAddr : BitVec 64)
    (hauxv : AsmCore.Process.AuxvValidFor _root_.X86.Process.x86Assumptions inputs.init.auxv) :
    let entries := _root_.X86.Process.execveAuxvEntries inputs phdrAddr phent phnum entryAddr
    ∀ (k : Nat), k ≤ entries.length →
      _root_.X86.Process.ExecveStackLayout sp inputs phdrAddr phent phnum entryAddr ⊢
        VerifiedLibraries.MuslRustX86.AuxvMem
          (ElfInitCore.execveAuxvPtr sp inputs + BitVec.ofNat 64 (16 * (entries.length - k)))
          (entries.drop (entries.length - k)) := by
  intro entries k
  have hnz := ElfInitCore.execveAuxvEntries_tag_ne_zero_for
    (cfg := _root_.X86.Process.x86ElfCfg)
    (assump := _root_.X86.Process.x86Assumptions)
    phdrAddr phent phnum entryAddr hauxv
  induction k with
  | zero =>
    intro _
    simp only [Nat.sub_zero, List.drop_length]
    dsimp only [VerifiedLibraries.MuslRustX86.AuxvMem]
    have hnull := _root_.X86.Process.ExecveStackLayout.auxv_null_ptsTo
      (sp := sp) (inputs := inputs) (phdrAddr := phdrAddr) (phent := phent)
      (phnum := phnum) (entryAddr := entryAddr)
    exact _root_.X86.Entails.trans hnull (_root_.X86.sepConj_elim_left _ _)
  | succ k ih =>
    intro hle
    let i := entries.length - (k + 1)
    have hi : i < entries.length := by omega
    have hdrop : entries.drop i = entries[i]'hi :: entries.drop (i + 1) := List.drop_eq_getElem_cons hi
    have hi1 : i + 1 = entries.length - k := by omega
    have hmem : entries[i]'hi ∈ entries := List.getElem_mem hi
    have hne0 : (entries[i]'hi).1 ≠ 0#64 := hnz _ hmem
    have hent := _root_.X86.Process.ExecveStackLayout.auxv_entry_ptsTo
      (sp := sp) (inputs := inputs) (phdrAddr := phdrAddr) (phent := phent)
      (phnum := phnum) (entryAddr := entryAddr) hi
    have htail := ih (by omega)
    rw [← hi1] at htail
    have haddr :
        ElfInitCore.execveAuxvPtr sp inputs + BitVec.ofNat 64 (16 * i) + 16#64 =
          ElfInitCore.execveAuxvPtr sp inputs + BitVec.ofNat 64 (16 * (i + 1)) := by
      have hmul : BitVec.ofNat 64 (16 * (i + 1)) = BitVec.ofNat 64 (16 * i) + 16#64 := by
        rw [Nat.mul_add, Nat.mul_one, BitVec.ofNat_add]
      rw [hmul, BitVec.add_assoc]
    have haddr8 :
        ElfInitCore.execveAuxvPtr sp inputs + BitVec.ofNat 64 (16 * i + 8) =
          ElfInitCore.execveAuxvPtr sp inputs + BitVec.ofNat 64 (16 * i) + 8#64 := by
      rw [BitVec.ofNat_add, BitVec.add_assoc]
    rw [hdrop]
    dsimp only [VerifiedLibraries.MuslRustX86.AuxvMem]
    rw [haddr]
    refine _root_.X86.Entails.trans
      (_root_.X86.Entails.of_eq (_root_.X86.pers_dup
        (_root_.X86.Process.ExecveStackLayout sp inputs phdrAddr phent phnum entryAddr))) ?_
    refine _root_.X86.Entails.trans (_root_.X86.sepConj_mono hent htail) ?_
    refine _root_.X86.pure_sepConj_intro_left hne0 ?_
    rw [haddr8]
    dsimp only [AtomSep.ptsToU64G, _root_.X86.ptsToU64, _root_.X86.ObjLink.instIpmLogicX86,
      AtomSep.IPM.IpmLogic.ptsTo]
    sep_perm

theorem execveStackLayout_muslAuxvMem (sp : BitVec 64)
    (inputs : AsmCore.Process.ProcessInputs) (phdrAddr : BitVec 64) (phent phnum : Nat)
    (entryAddr : BitVec 64)
    (hauxv : AsmCore.Process.AuxvValidFor _root_.X86.Process.x86Assumptions inputs.init.auxv) :
    _root_.X86.Process.ExecveStackLayout sp inputs phdrAddr phent phnum entryAddr ⊢
      VerifiedLibraries.MuslRustX86.AuxvMem (ElfInitCore.execveAuxvPtr sp inputs)
        (_root_.X86.Process.execveAuxvEntries inputs phdrAddr phent phnum entryAddr) := by
  have h := execveStackLayout_muslAuxvMem_from sp inputs phdrAddr phent phnum entryAddr hauxv
    (_root_.X86.Process.execveAuxvEntries inputs phdrAddr phent phnum entryAddr).length (Nat.le_refl _)
  simpa [Nat.sub_self, List.drop_zero, BitVec.add_zero] using h

theorem muslAuxvMem_to_mallocng (auxvPtr : BitVec 64) (pairs : List (BitVec 64 × BitVec 64)) :
    VerifiedLibraries.MuslRustX86.AuxvMem auxvPtr pairs ⊢
      VerifiedLibraries.MallocngX86.AuxvMem auxvPtr pairs := by
  induction pairs generalizing auxvPtr with
  | nil => exact _root_.X86.Entails.rfl
  | cons kv rest ih =>
    rcases kv with ⟨k, v⟩
    dsimp only [VerifiedLibraries.MuslRustX86.AuxvMem, VerifiedLibraries.MallocngX86.AuxvMem]
    exact _root_.X86.sepConj_mono_right _ (_root_.X86.sepConj_mono_right _
      (_root_.X86.sepConj_mono_right _ (ih (auxvPtr + 16#64))))

theorem muslLibcPostInitCtx_to_mallocng (libcAddr auxvPtr : BitVec 64)
    (secureByte : BitVec 8 := 0#8) :
    VerifiedLibraries.MuslRustX86.LibcPostInitCtx libcAddr auxvPtr secureByte ⊢
      VerifiedLibraries.MallocngX86.LibcPostInitCtx libcAddr auxvPtr secureByte := by
  unfold VerifiedLibraries.MuslRustX86.LibcPostInitCtx VerifiedLibraries.MallocngX86.LibcPostInitCtx
  have hSplit :
      _root_.X86.ptsTo (libcAddr + 2#64) .discarded [secureByte, 0#8] ⊢
        _root_.X86.ptsTo (libcAddr + 2#64) .discarded [secureByte] ∗
        _root_.X86.ptsTo (libcAddr + 3#64) .discarded [0#8] := by
    have h1 := _root_.X86.ptsTo_append (addr := libcAddr + 2#64) (q := .discarded)
      (bs1 := [secureByte]) (bs2 := [0#8]) (by simp)
    have hAddr : libcAddr + 2#64 + 1#64 = libcAddr + 3#64 := by bv_omega
    simpa only [List.length_singleton, List.cons_append, List.nil_append, hAddr] using
      _root_.X86.Entails.of_eq h1
  refine _root_.X86.Entails.trans (_root_.X86.sepConj_mono_left _ hSplit) ?_
  sep_perm

theorem execveAuxvEntries_atRandom_unique (inputs : AsmCore.Process.ProcessInputs)
    (phdrAddr : BitVec 64) (phent phnum : Nat) (entryAddr : BitVec 64)
    (hauxv : AsmCore.Process.AuxvValidFor _root_.X86.Process.x86Assumptions inputs.init.auxv) :
    ∀ v : BitVec 64,
      (25#64, v) ∈ _root_.X86.Process.execveAuxvEntries inputs phdrAddr phent phnum entryAddr →
      v = _root_.X86.Process.execveRandomAddr inputs := by
  have hpw := ElfInitCore.execveAuxvEntries_pairwise_tags_for
    (cfg := _root_.X86.Process.x86ElfCfg)
    (assump := _root_.X86.Process.x86Assumptions)
    phdrAddr phent phnum entryAddr hauxv
  intro v hv
  unfold _root_.X86.Process.execveAuxvEntries ElfInitCore.execveAuxvEntriesFor
    ElfInitCore.execveFixedAuxvEntriesFor at hv hpw
  simp only [List.mem_append, List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at hv
  rcases hv with (⟨h, _⟩ | ⟨h, _⟩ | ⟨h, _⟩ | ⟨h, _⟩ | ⟨h, _⟩ | ⟨h, _⟩ | ⟨h, _⟩ | ⟨h, _⟩ |
    ⟨h, _⟩ | ⟨h, _⟩ | ⟨h, _⟩ | ⟨h, _⟩ | ⟨h, _⟩ | ⟨h, _⟩ | ⟨h, _⟩ | ⟨h, hv'⟩ | ⟨h, _⟩ | ⟨h, _⟩) | hEx
  · cases h
  · cases h
  · cases h
  · cases h
  · cases h
  · cases h
  · cases h
  · cases h
  · cases h
  · cases h
  · cases h
  · cases h
  · cases h
  · cases h
  · cases h
  · exact hv'
  · cases h
  · cases h
  · exfalso
    have hMem25 : (25#64 : BitVec 64) ∈ (inputs.init.auxv.extra.map Prod.fst) :=
      List.mem_map.mpr ⟨(25#64, v), hEx, rfl⟩
    simp only [List.map_cons, List.cons_append, List.nil_append, List.pairwise_cons] at hpw
    have h25 := hpw.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
    exact h25 25#64 (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ hMem25)) rfl

private theorem auxvLookup_mem_extra {k : BitVec 64} {pairs : List (BitVec 64 × BitVec 64)}
    {v : BitVec 64} (h : VerifiedLibraries.MuslRustX86.auxvLookup k pairs = some v) :
    (k, v) ∈ pairs := by
  induction pairs with
  | nil => simp [VerifiedLibraries.MuslRustX86.auxvLookup] at h
  | cons p rest ih =>
    rcases p with ⟨k', v'⟩
    simp only [VerifiedLibraries.MuslRustX86.auxvLookup] at h
    split at h
    · rename_i heq
      have hv : v' = v := Option.some.inj h
      subst heq; subst hv
      exact List.mem_cons_self ..
    · exact List.mem_cons_of_mem _ (ih h)

theorem execveAuxvEntries_minSigStkSz_le (inputs : AsmCore.Process.ProcessInputs)
    (phdrAddr : BitVec 64) (phent phnum : Nat) (entryAddr : BitVec 64)
    (hauxv : AsmCore.Process.AuxvValidFor _root_.X86.Process.x86Assumptions inputs.init.auxv) :
    ((VerifiedLibraries.MuslRustX86.auxvLookup 51#64
      (_root_.X86.Process.execveAuxvEntries inputs phdrAddr phent phnum entryAddr)).getD 0#64).toNat
      ≤ 524288 := by
  cases hlu : VerifiedLibraries.MuslRustX86.auxvLookup 51#64
      (_root_.X86.Process.execveAuxvEntries inputs phdrAddr phent phnum entryAddr) with
  | none => simp
  | some v =>
    simp only [Option.getD_some]
    have hmem := auxvLookup_mem_extra hlu
    unfold _root_.X86.Process.execveAuxvEntries ElfInitCore.execveAuxvEntriesFor
      ElfInitCore.execveFixedAuxvEntriesFor at hmem
    simp only [List.mem_append, List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at hmem
    rcases hmem with (⟨h, _⟩ | ⟨h, _⟩ | ⟨h, _⟩ | ⟨h, _⟩ | ⟨h, _⟩ | ⟨h, _⟩ | ⟨h, _⟩ | ⟨h, _⟩ |
      ⟨h, _⟩ | ⟨h, _⟩ | ⟨h, _⟩ | ⟨h, _⟩ | ⟨h, _⟩ | ⟨h, _⟩ | ⟨h, _⟩ | ⟨h, _⟩ | ⟨h, _⟩ | ⟨h, _⟩) | hEx
    · cases h
    · cases h
    · cases h
    · cases h
    · cases h
    · cases h
    · cases h
    · cases h
    · cases h
    · cases h
    · cases h
    · cases h
    · cases h
    · cases h
    · cases h
    · cases h
    · cases h
    · cases h
    · exact hauxv.minsigstksz_bound (51#64, v) hEx rfl

/-! ## 4. `MallocngX86CoreTurnkeyDeps` Construction from `MuslRustX86` -/

@[expose] def mallocngDepsCodeBundle (pl : LinkPlacement) : _root_.X86.SepProp :=
  vmCodeBundle pl ∗
  CodeAtomLoaded memcpyAtom pl ∗
  CodeAtomLoaded errno_locationAtom pl ∗
  CodeAtomLoaded unlockAtom pl

instance sepPersistent_mallocngDepsCodeBundle (pl : LinkPlacement) :
    _root_.X86.SepPersistent (mallocngDepsCodeBundle pl) := by
  unfold mallocngDepsCodeBundle; infer_instance

private theorem unlock_noop_sysv6_of_musl {cfg : _root_.X86.RunCfg} {pl : LinkPlacement}
    (hprog : cfg.prog = _root_.X86.Program.pureMem) (lockAddr : BitVec 64) :
    FnSpecAt cfg (pl.atomAddr unlockAtomId) (CodeAtomLoaded unlockAtom pl)
      (VerifiedLibraries.MallocngX86.unlockNoopSysv6FnSpec lockAddr 0) := by
  have hBase := VerifiedLibraries.MuslRustX86.unlock_noop_fnSpecAt
    (cfg := cfg) (pl := pl) (l := lockAddr) (q := .full) (v := 0#32) hprog
  refine fnSpecAt_conseq_frame hBase (fun _ => True) (fun _ => _root_.X86.emp)
    rfl rfl rfl (Nat.le_refl 0) (fun rb => ?_) (fun _ rb' _ => ?_)
  · dsimp only [VerifiedLibraries.MallocngX86.unlockNoopSysv6FnSpec,
      VerifiedLibraries.MuslRustX86.unlockNoopFnSpec, readCallConvArgs,
      VerifiedLibraries.MuslRustX86.sysv6Cc, mkX86Cc, x86LocEnv, List.map]
    refine _root_.X86.pure_sepConj_elim_left fun ha => ?_
    refine _root_.X86.Entails.trans ?_ (_root_.X86.bupd_intro _)
    refine _root_.X86.pure_sepConj_intro_left trivial ?_
    refine _root_.X86.Entails.trans
      (_root_.X86.pure_sepConj_intro_left (φ := rb.readReg64 .rdi = lockAddr ∧ (0#32 : BitVec 32).msb = false)
        ⟨ha, rfl⟩ _root_.X86.Entails.rfl) ?_
    sep_perm
  · dsimp only [VerifiedLibraries.MallocngX86.unlockNoopSysv6FnSpec,
      VerifiedLibraries.MuslRustX86.unlockNoopFnSpec, readCallConvRets,
      VerifiedLibraries.MuslRustX86.sysv6Cc, mkX86Cc, x86LocEnv, List.map]
    exact _root_.X86.Entails.trans (_root_.X86.sepConj_elim_left _ _) (_root_.X86.bupd_intro _)

/-- Construct `MallocngX86CoreTurnkeyDeps .gib64` from `MuslRustX86` VM, `memcpy`,
    `__errno_location`, and `__unlock` leaf proofs. -/
def mkCoreTurnkeyDeps {onExit : AsmCore.Process.ProcessOutcome → Prop}
    {oom : _root_.X86.State → Prop} {onFault : String → Prop}
    {vg : VaGranularity} {pl : LinkPlacement} {tp : BitVec 64}
    (hVm : MuslRustX86VmPlacement pl)
    (hMmapSym : pl.symAddr "mmap" = pl.atomAddr mmapAtomId)
    (hMremapSym : pl.symAddr "mremap" = pl.atomAddr mremapAtomId)
    (hMemcpySym : pl.symAddr "memcpy" = pl.atomAddr memcpyAtomId)
    (hErrnoSym : pl.symAddr "__errno_location" = pl.atomAddr errno_locationAtomId)
    (hUnlockSym : pl.symAddr "__unlock" = pl.atomAddr unlockAtomId) :
    MallocngX86CoreTurnkeyDeps vg (VerifiedLibraries.MallocngX86.pureMemCfg onExit oom onFault) pl tp where
  Ctx := mallocngDepsCodeBundle pl
  ctx_pers := inferInstance
  mmap_anon_rw_zero_vma := fun len => by
    rw [hMmapSym]
    exact fnSpecAt_weaken_ctx (ctx2 := mallocngDepsCodeBundle pl)
      (_root_.X86.sepConj_elim_left _ _)
      (mmap_anon_rw_zero_vma_fnSpecAt vg len hVm)
  mmap_anon_protNone := fun len => by
    rw [hMmapSym]
    exact fnSpecAt_weaken_ctx (ctx2 := mallocngDepsCodeBundle pl)
      (_root_.X86.sepConj_elim_left _ _)
      (mmap_anon_protNone_fnSpecAt vg len hVm)
  mmap_fixed_protNone := fun addr len Preg refund hreg => by
    rw [hMmapSym]
    exact fnSpecAt_weaken_ctx (ctx2 := mallocngDepsCodeBundle pl)
      (_root_.X86.sepConj_elim_left _ _)
      (mmap_fixed_protNone_fnSpecAt addr len Preg refund hVm hreg)
  mprotect_protNone_to_uninit := fun addr len =>
    fnSpecAt_weaken_ctx (ctx2 := mallocngDepsCodeBundle pl)
      (_root_.X86.sepConj_elim_left _ _)
      (mprotect_protNone_to_uninit_fnSpecAt hVm addr len)
  munmap_vma_exact := fun addr len Preg refund hreg =>
    fnSpecAt_weaken_ctx (ctx2 := mallocngDepsCodeBundle pl)
      (_root_.X86.sepConj_elim_left _ _)
      (munmap_vma_exact_fnSpecAt hVm vg addr len Preg refund hreg)
  mremap_maymove_vma := fun oldAddr oldSize newSize bs => by
    rw [hMremapSym]
    exact fnSpecAt_weaken_ctx (ctx2 := mallocngDepsCodeBundle pl)
      (_root_.X86.sepConj_elim_left _ _)
      (mremap_maymove_vma_fnSpecAt vg tp oldAddr oldSize newSize bs hVm)
  memcpy_ok := fun dst src qSrc srcBs dstOld => by
    rw [hMemcpySym]
    exact fnSpecAt_weaken_ctx (ctx2 := mallocngDepsCodeBundle pl)
      (_root_.X86.Entails.trans (_root_.X86.sepConj_elim_right _ _) (_root_.X86.sepConj_elim_left _ _))
      (memcpy_fnSpecAt dst src qSrc srcBs dstOld rfl)
  memcpy_uninit_ok := fun dst src qSrc srcBs => by
    rw [hMemcpySym]
    exact fnSpecAt_weaken_ctx (ctx2 := mallocngDepsCodeBundle pl)
      (_root_.X86.Entails.trans (_root_.X86.sepConj_elim_right _ _) (_root_.X86.sepConj_elim_left _ _))
      (memcpy_uninit_fnSpecAt dst src qSrc srcBs rfl)
  errno_location_ok := by
    rw [hErrnoSym]
    exact fnSpecAt_weaken_ctx (ctx2 := mallocngDepsCodeBundle pl)
      (_root_.X86.Entails.trans (_root_.X86.sepConj_elim_right _ _)
        (_root_.X86.Entails.trans (_root_.X86.sepConj_elim_right _ _) (_root_.X86.sepConj_elim_left _ _)))
      (errno_location_fnSpecAt (tp := tp) rfl)
  unlockStack := 0
  unlock_sysv6 := by
    rw [hUnlockSym]
    exact fnSpecAt_weaken_ctx (ctx2 := mallocngDepsCodeBundle pl)
      (_root_.X86.Entails.trans (_root_.X86.sepConj_elim_right _ _)
        (_root_.X86.Entails.trans (_root_.X86.sepConj_elim_right _ _) (_root_.X86.sepConj_elim_right _ _)))
      (unlock_noop_sysv6_of_musl rfl (pl.atomAddr malloc_lockAtomId))
  unlock_ret2 := by
    rw [hUnlockSym]
    have hSys := unlock_noop_sysv6_of_musl
      (cfg := VerifiedLibraries.MallocngX86.pureMemCfg onExit oom onFault) (pl := pl)
      rfl (pl.atomAddr malloc_lockAtomId)
    have hCtx := fnSpecAt_weaken_ctx (ctx2 := mallocngDepsCodeBundle pl)
      (_root_.X86.Entails.trans (_root_.X86.sepConj_elim_right _ _)
        (_root_.X86.Entails.trans (_root_.X86.sepConj_elim_right _ _) (_root_.X86.sepConj_elim_right _ _)))
      hSys
    have hRet2 := VerifiedLibraries.RustStdX86.fnSpecAt_sysv6_to_ret2 rfl hCtx
    have hTls := fnSpecAt_lift_tls (some tp) rfl hRet2
    refine fnSpecAt_conseq_frame hTls (fun _ => True) (fun _ => _root_.X86.emp)
      rfl rfl rfl (Nat.le_refl 0) (fun rb => ?_) (fun _ rb' _ => ?_)
    · dsimp only [VerifiedLibraries.MallocngX86.unlockNoopFnSpec,
        VerifiedLibraries.MallocngX86.unlockNoopSysv6FnSpec, readCallConvArgs,
        VerifiedLibraries.RustStdX86.sysv6Ret2Cc, sysv6Ret2Cc, mkX86Cc, x86LocEnv, List.map]
      refine _root_.X86.Entails.trans ?_ (_root_.X86.bupd_intro _)
      exact _root_.X86.pure_sepConj_intro_left trivial (by sep_perm)
    · dsimp only [VerifiedLibraries.MallocngX86.unlockNoopFnSpec,
        VerifiedLibraries.MallocngX86.unlockNoopSysv6FnSpec, readCallConvRets,
        VerifiedLibraries.RustStdX86.sysv6Ret2Cc, sysv6Ret2Cc, mkX86Cc, x86LocEnv, List.map]
      exact _root_.X86.Entails.trans (_root_.X86.sepConj_elim_left _ _) (_root_.X86.bupd_intro _)

@[simp] theorem mkCoreTurnkeyDeps_Ctx {onExit : AsmCore.Process.ProcessOutcome → Prop}
    {oom : _root_.X86.State → Prop} {onFault : String → Prop}
    {vg : VaGranularity} {pl : LinkPlacement} {tp : BitVec 64}
    (hVm : MuslRustX86VmPlacement pl)
    (hMmapSym : pl.symAddr "mmap" = pl.atomAddr mmapAtomId)
    (hMremapSym : pl.symAddr "mremap" = pl.atomAddr mremapAtomId)
    (hMemcpySym : pl.symAddr "memcpy" = pl.atomAddr memcpyAtomId)
    (hErrnoSym : pl.symAddr "__errno_location" = pl.atomAddr errno_locationAtomId)
    (hUnlockSym : pl.symAddr "__unlock" = pl.atomAddr unlockAtomId) :
    (mkCoreTurnkeyDeps (onExit := onExit) (oom := oom) (onFault := onFault) (vg := vg) (tp := tp)
      hVm hMmapSym hMremapSym hMemcpySym hErrnoSym hUnlockSym).Ctx =
      mallocngDepsCodeBundle pl := by
  unfold mkCoreTurnkeyDeps; rfl

@[simp] theorem mkCoreTurnkeyDeps_unlockStack {onExit : AsmCore.Process.ProcessOutcome → Prop}
    {oom : _root_.X86.State → Prop} {onFault : String → Prop}
    {vg : VaGranularity} {pl : LinkPlacement} {tp : BitVec 64}
    (hVm : MuslRustX86VmPlacement pl)
    (hMmapSym : pl.symAddr "mmap" = pl.atomAddr mmapAtomId)
    (hMremapSym : pl.symAddr "mremap" = pl.atomAddr mremapAtomId)
    (hMemcpySym : pl.symAddr "memcpy" = pl.atomAddr memcpyAtomId)
    (hErrnoSym : pl.symAddr "__errno_location" = pl.atomAddr errno_locationAtomId)
    (hUnlockSym : pl.symAddr "__unlock" = pl.atomAddr unlockAtomId) :
    (mkCoreTurnkeyDeps (onExit := onExit) (oom := oom) (onFault := onFault) (vg := vg) (tp := tp)
      hVm hMmapSym hMremapSym hMemcpySym hErrnoSym hUnlockSym).unlockStack = 0 := by
  unfold mkCoreTurnkeyDeps; rfl

/-! ## 5. Tight-Stack 1-Instruction `jmp rel32` Rust Allocator Shims -/

/-- Placement, code, and GOT obligations for `Hashbrown`'s Rust allocator shims
    (`__rust_no_alloc_shim_is_unstable_v2`, `__rust_alloc`, `__rust_dealloc`, `__rust_realloc`)
    and `RustStdX86`'s `__rdl_{alloc,dealloc,realloc}`. -/
structure HbRustAllocEnv (pl : LinkPlacement) (ctx : _root_.X86.SepProp) : Prop where
  hNoShimAddr : pl.symAddr rustNoAllocShimSym = pl.atomAddr rustNoAllocShimAtom.id
  hAllocShimAddr : pl.symAddr rustAllocSym = pl.atomAddr rustAllocShimAtom.id
  hDeallocShimAddr : pl.symAddr rustDeallocSym = pl.atomAddr rustDeallocShimAtom.id
  hReallocShimAddr : pl.symAddr rustReallocSym = pl.atomAddr rustReallocShimAtom.id
  hRdlAllocAddr :
    pl.symAddr rdlAllocSym =
      pl.atomAddr VerifiedLibraries.RustStdX86.rNvCs1njKG4L9aB3_7_rustc11_rdl_allocAtomId
  hRdlDeallocAddr :
    pl.symAddr rdlDeallocSym =
      pl.atomAddr VerifiedLibraries.RustStdX86.rNvCs1njKG4L9aB3_7_rustc13_rdl_deallocAtomId
  hRdlReallocAddr :
    pl.symAddr rdlReallocSym =
      pl.atomAddr VerifiedLibraries.RustStdX86.rNvCs1njKG4L9aB3_7_rustc13_rdl_reallocAtomId
  hDefRdlAlloc : pl.isUndefWeakTarget (.sym rdlAllocSym false) = false
  hDefRdlDealloc : pl.isUndefWeakTarget (.sym rdlDeallocSym false) = false
  hDefRdlRealloc : pl.isUndefWeakTarget (.sym rdlReallocSym false) = false
  hDefMalloc : pl.isUndefWeakTarget (.sym "malloc" false) = false
  hDefFree : pl.isUndefWeakTarget (.sym "free" false) = false
  hDefRealloc : pl.isUndefWeakTarget (.sym "realloc" false) = false
  hCodeNoShim : ctx ⊢ CodeAtomLoaded rustNoAllocShimAtom pl
  hCodeAllocShim : ctx ⊢ CodeAtomLoaded rustAllocShimAtom pl
  hCodeDeallocShim : ctx ⊢ CodeAtomLoaded rustDeallocShimAtom pl
  hCodeReallocShim : ctx ⊢ CodeAtomLoaded rustReallocShimAtom pl
  hCodeRdlAlloc :
    ctx ⊢ CodeAtomLoaded VerifiedLibraries.RustStdX86.rNvCs1njKG4L9aB3_7_rustc11_rdl_allocAtom pl
  hCodeRdlDealloc :
    ctx ⊢ CodeAtomLoaded VerifiedLibraries.RustStdX86.rNvCs1njKG4L9aB3_7_rustc13_rdl_deallocAtom pl
  hCodeRdlRealloc :
    ctx ⊢ CodeAtomLoaded VerifiedLibraries.RustStdX86.rNvCs1njKG4L9aB3_7_rustc13_rdl_reallocAtom pl
  hGotMalloc : ctx ⊢ GotSlotFrozen pl (.sym "malloc" false)
  hGotFree : ctx ⊢ GotSlotFrozen pl (.sym "free" false)
  hGotRealloc : ctx ⊢ GotSlotFrozen pl (.sym "realloc" false)

/-- Zero-stack `FnSpecAt` for `__rust_no_alloc_shim_is_unstable_v2` (matching both
    `rustNoAllocShimFnSpec` and `RustStdX86.rustNoAllocShimTlsFnSpec 0`). -/
theorem rustNoAllocShim_zero_fnSpecAt {runCfg : _root_.X86.RunCfg} {pl : LinkPlacement}
    {ctx : _root_.X86.SepProp} [_root_.X86.SepPersistent ctx]
    (env : HbRustAllocEnv pl ctx) (tls : Option (BitVec 64))
    (hNoExt : ∀ pc, runCfg.prog.externAt? pc = none) :
    FnSpecAt runCfg (pl.symAddr rustNoAllocShimSym) ctx (rustNoAllocShimFnSpec tls) := by
  rw [env.hNoShimAddr]
  intro rb retAddr cap _ _ _
  have hBytes : rustNoAllocShimAtom.bytes = [0xC3#8] := by decide
  have hNoRel : rustNoAllocShimAtom.relocs = [] := by decide
  have hCodeAt : ctx ⊢ _root_.X86.codeAt (pl.atomAddr rustNoAllocShimAtom.id) [0xC3#8] := by
    rw [← hBytes]
    exact _root_.X86.Entails.trans env.hCodeNoShim
      (_root_.X86.ObjLink.codeAtomLoaded_bytes_noReloc hNoRel)
  have hStep := _root_.X86.step_ret (cfg := runCfg) (pc := pl.atomAddr rustNoAllocShimAtom.id)
    (retAddr := retAddr) (rb := rb) (q := .full) (hNoExt _)
  have hFramed := _root_.X86.reaches_frame
    (tlsRes tls ∗ x86V4Arch.ditInv .erased ∗ _root_.X86.stackBytes (rb.readReg64 .rsp) cap) hStep
  refine _root_.X86.Reaches.mono_pre ?_ (_root_.X86.Reaches.mono_post (fun pc' => ?_) hFramed)
  · dsimp only [rustNoAllocShimFnSpec, rustNoAllocShimV4Spec, _root_.X86.retSlot]
    refine _root_.X86.Entails.trans (_root_.X86.sepConj_mono_left _ hCodeAt) ?_
    sep_perm
  · dsimp only [rustNoAllocShimFnSpec, rustNoAllocShimV4Spec, _root_.X86.retSlot]
    refine _root_.X86.Entails.trans (by sep_perm :
      _ ⊢ ⌜pc' = retAddr⌝ ∗
        (_root_.X86.regsOwn (rb.writeReg64 .rsp (rb.readReg64 .rsp + 8#64)) ∗
          _root_.X86.ptsToU64 (rb.readReg64 .rsp) .full retAddr ∗
          _root_.X86.stackBytes (rb.readReg64 .rsp) cap ∗
          (tlsRes tls ∗ x86V4Arch.ditInv .erased))) ?_
    refine _root_.X86.sepConj_mono_right _ ?_
    refine _root_.X86.Entails.trans ?_
      (_root_.X86.sepExists_intro _ (rb.writeReg64 .rsp (rb.readReg64 .rsp + 8#64)))
    have hPres : SysvPreserved VerifiedLibraries.MallocngX86.sysv6Cc rb
        (rb.writeReg64 .rsp (rb.readReg64 .rsp + 8#64)) := by
      refine ⟨rfl, rfl, fun loc hmem => ?_⟩
      simp only [VerifiedLibraries.MallocngX86.sysv6Cc, mkX86Cc, x86PreservedLocs, List.mem_cons,
        List.not_mem_nil, or_false] at hmem
      rcases hmem with rfl | rfl | rfl | rfl | rfl | rfl <;> rfl
    refine _root_.X86.pure_sepConj_intro_left hPres ?_
    refine _root_.X86.Entails.trans (_root_.X86.sepConj_mono_right _ (_root_.X86.sepConj_mono_right _
      (_root_.X86.sepConj_elim_left _ _))) ?_
    refine _root_.X86.sepConj_mono_right _ (_root_.X86.sepConj_mono_right _ ?_)
    refine _root_.X86.Entails.trans
      (_root_.X86.pure_sepConj_intro_left
        (⟨_, rfl⟩ : ∃ v, readCallConvRets VerifiedLibraries.MallocngX86.sysv6Cc
          (rb.writeReg64 .rsp (rb.readReg64 .rsp + 8#64)) = [v])
        _root_.X86.Entails.rfl) ?_
    sep_perm

/-- Zero-stack `FnSpecAt` for `__rust_no_alloc_shim_is_unstable_v2` matching
    `VerifiedLibraries.RustStdX86.rustNoAllocShimTlsFnSpec 0 tls`. -/
theorem rustNoAllocShim_std_fnSpecAt {runCfg : _root_.X86.RunCfg} {pl : LinkPlacement}
    {ctx : _root_.X86.SepProp} [_root_.X86.SepPersistent ctx]
    (env : HbRustAllocEnv pl ctx) (tls : Option (BitVec 64))
    (hNoExt : ∀ pc, runCfg.prog.externAt? pc = none) :
    FnSpecAt runCfg (pl.symAddr VerifiedLibraries.RustStdX86.rustNoAllocShimSym) ctx
      (rustNoAllocShimTlsFnSpec 0 tls) := by
  have h := rustNoAllocShim_zero_fnSpecAt env tls hNoExt
  refine FnSpec.weaken (Nat.le_refl 0) (fun _ => _root_.X86.Entails.rfl) (fun _ _ => ?_) h
  dsimp only [rustNoAllocShimFnSpec, rustNoAllocShimV4Spec, rustNoAllocShimTlsFnSpec]
  exact _root_.X86.pure_elim fun _ => _root_.X86.Entails.rfl

/-- Tight-stack tail-jump adapter for `__rust_alloc` → `__rdl_alloc`. -/
theorem rustAllocShim_tight_fnSpecAt {runCfg : _root_.X86.RunCfg} {pl : LinkPlacement}
    {ctx : _root_.X86.SepProp} [_root_.X86.SepPersistent ctx]
    (env : HbRustAllocEnv pl ctx) {fs : FnSpec}
    (hProg : runCfg.prog = _root_.X86.Program.pureMem)
    (hRdl : FnSpecAt runCfg (pl.symAddr rdlAllocSym) ctx fs) :
    FnSpecAt runCfg (pl.symAddr rustAllocSym) ctx fs := by
  rw [env.hAllocShimAddr]
  exact VerifiedLibraries.MallocngX86.tail_jmp_rel32_fnSpecAt hProg
    (by decide) (by decide) env.hDefRdlAlloc env.hCodeAllocShim hRdl

/-- Tight-stack tail-jump adapter for `__rust_dealloc` → `__rdl_dealloc`. -/
theorem rustDeallocShim_tight_fnSpecAt {runCfg : _root_.X86.RunCfg} {pl : LinkPlacement}
    {ctx : _root_.X86.SepProp} [_root_.X86.SepPersistent ctx]
    (env : HbRustAllocEnv pl ctx) {fs : FnSpec}
    (hProg : runCfg.prog = _root_.X86.Program.pureMem)
    (hRdl : FnSpecAt runCfg (pl.symAddr rdlDeallocSym) ctx fs) :
    FnSpecAt runCfg (pl.symAddr rustDeallocSym) ctx fs := by
  rw [env.hDeallocShimAddr]
  exact VerifiedLibraries.MallocngX86.tail_jmp_rel32_fnSpecAt hProg
    (by decide) (by decide) env.hDefRdlDealloc env.hCodeDeallocShim hRdl

/-- Tight-stack tail-jump adapter for `__rust_realloc` → `__rdl_realloc`. -/
theorem rustReallocShim_tight_fnSpecAt {runCfg : _root_.X86.RunCfg} {pl : LinkPlacement}
    {ctx : _root_.X86.SepProp} [_root_.X86.SepPersistent ctx]
    (env : HbRustAllocEnv pl ctx) {fs : FnSpec}
    (hProg : runCfg.prog = _root_.X86.Program.pureMem)
    (hRdl : FnSpecAt runCfg (pl.symAddr rdlReallocSym) ctx fs) :
    FnSpecAt runCfg (pl.symAddr rustReallocSym) ctx fs := by
  rw [env.hReallocShimAddr]
  exact VerifiedLibraries.MallocngX86.tail_jmp_rel32_fnSpecAt hProg
    (by decide) (by decide) env.hDefRdlRealloc env.hCodeReallocShim hRdl

/-! ## 6. Concrete `TablePool` `HbAllocModel` & Rust Allocator Bridges -/

/-- Concrete `HbAllocModel` backed by `VerifiedLibraries.MallocngX86.TablePool`. -/
@[expose] def hbPoolAllocModel (γm γh : _root_.X86.GName) (pl : LinkPlacement)
    (tp : BitVec 64) : HbAllocModel where
  Pool := TablePool γm γh pl tp
  Block := MallocngX86Block _root_.X86.ghostNatMapOps γh
  cost := CaseStudies.Hashbrown.X86.tableAllocCost16

theorem hbPoolAllocModel_cost_le (γm γh : _root_.X86.GName) (pl : LinkPlacement)
    (tp : BitVec 64) (k : Nat) (hk2 : 2 ≤ k) (hk30 : k ≤ 30) :
    (hbPoolAllocModel γm γh pl tp).cost (tableAllocBytes16 (2 ^ k)) ≤
      CaseStudies.Hashbrown.Pure.tableAllocCost
        (CaseStudies.Hashbrown.Pure.tableAllocBytes (2 ^ k)) := by
  dsimp only [hbPoolAllocModel]
  exact Nat.le_of_eq (CaseStudies.Hashbrown.X86.tableAllocCost16_eq_tableAllocCost hk2 hk30)

/-- `__rust_alloc` over `TablePool` for SSE2 `SwissTable` backing allocations (`stackNeed = 752`). -/
theorem hb_rust_alloc_table_fnSpecAt {onExit : AsmCore.Process.ProcessOutcome → Prop}
    {oom : _root_.X86.State → Prop} {onFault : String → Prop}
    {pl : LinkPlacement} {ctx : _root_.X86.SepProp} [_root_.X86.SepPersistent ctx]
    {tp auxvPtr randPtr : BitVec 64} {auxvPairs : List (BitVec 64 × BitVec 64)}
    {rand16 : List (BitVec 8)} {secureByte : BitVec 8}
    (env : HbRustAllocEnv pl ctx)
    (hPl : MallocngX86Placement pl) (hLh : MallocngX86CoreLinkHyps pl)
    (hRandUnique : ∀ v, (25#64, v) ∈ auxvPairs → v = randPtr)
    (td : MallocngX86CoreTurnkeyDeps .gib64
      (VerifiedLibraries.MallocngX86.pureMemCfg onExit oom onFault) pl tp)
    (hUnlock : td.unlockStack = 0)
    (γm γh : _root_.X86.GName)
    (hCtxM : ctx ⊢ (mkPoolMallocngX86Iface (auxvPtr := auxvPtr) (randPtr := randPtr)
      (auxvPairs := auxvPairs) (rand16 := rand16) (secureByte := secureByte)
      hPl hLh hRandUnique td γm γh).Ctx)
    (size align : BitVec 64) (nb lu lt : Nat) (sc : Bool) :
    FnSpecAt (VerifiedLibraries.MallocngX86.pureMemCfg onExit oom onFault)
      (pl.symAddr rustAllocSym) ctx
      (rustAllocFnSpec (hbPoolAllocModel γm γh pl tp) size align nb lu lt sc 752 (some tp)) := by
  refine rustAllocShim_tight_fnSpecAt env rfl ?_
  let cfg := VerifiedLibraries.MallocngX86.pureMemCfg onExit oom onFault
  refine fnSpecAt_pure_pre
    (φ := fun _ => align = 16#64 ∧
      CaseStudies.Hashbrown.X86.IsSwissTableReq16 size.toNat ∧
      lt < 2 ∧ lu + CaseStudies.Hashbrown.X86.tableAllocCost16 size.toNat ≤ nb)
    (fun args => by
      dsimp only [rustAllocFnSpec, rustAllocV4Spec, hbPoolAllocModel]
      split
      · refine _root_.X86.pure_sepConj_elim_left fun h => ?_
        exact _root_.X86.pure_sepConj_intro_left ⟨h.2.2.1, h.2.2.2.1, h.2.2.2.2.1, h.2.2.2.2.2⟩
          (_root_.X86.pure_sepConj_intro_left h _root_.X86.Entails.rfl)
      · exact _root_.X86.pure_elim False.elim)
    (fun _ ⟨hAl16, hSwiss, hLt2, hCostLe⟩ => ?_)
  have hBds := isSwissTableReq16_bounds hSwiss
  let alloc : RustAllocModel :=
    { Heap := fun k =>
        if k = 0 then TablePool γm γh pl tp nb lu lt sc
        else TablePool γm γh pl tp nb (lu + tableAllocCost16 size.toNat) (lt + 1) sc
      Block := fun p n => ⌜n = size.toNat⌝ ∗ MallocngX86Block _root_.X86.ghostNatMapOps γh p size.toNat
      mayOom := False }
  have hMallocRaw := malloc_table_fnSpecAt (auxvPtr := auxvPtr) (randPtr := randPtr)
    (auxvPairs := auxvPairs) (rand16 := rand16) (secureByte := secureByte)
    hPl hLh hRandUnique td γm γh nb lu lt sc
  rw [hUnlock] at hMallocRaw
  have hMallocCtx := fnSpecAt_weaken_ctx hCtxM hMallocRaw
  have hCMalloc : FnSpecAt cfg (pl.symAddr "malloc") ctx (cMallocFnSpec alloc 0 size.toNat 752) := by
    refine fnSpecAt_conseq_frame hMallocCtx
      (fun rb => rb.readReg64 .rdi = BitVec.ofNat 64 size.toNat) (fun _ => _root_.X86.emp)
      rfl rfl rfl (by dsimp only [mallocTableFnSpec, cMallocFnSpec]; omega) (fun rb => ?_) (fun rb rb' hRdi => ?_)
    · dsimp only [cMallocFnSpec, mallocTableFnSpec, alloc, readCallConvArgs,
        VerifiedLibraries.MallocngX86.sysv6Cc, mkX86Cc, x86LocEnv, List.map]
      refine _root_.X86.pure_sepConj_elim_left fun ⟨hn, _⟩ => ?_
      have hToNat : (rb.readReg64 .rdi).toNat = size.toNat := by
        rw [hn, BitVec.toNat_ofNat, Nat.mod_eq_of_lt size.isLt]
      refine _root_.X86.Entails.trans ?_ (_root_.X86.bupd_intro _)
      refine _root_.X86.pure_sepConj_intro_left hn ?_
      rw [hToNat]
      refine _root_.X86.Entails.trans
        (_root_.X86.pure_sepConj_intro_left
          (φ := VerifiedLibraries.MallocngX86.IsSwissTableReq16 size.toNat ∧ lt < 2 ∧
            lu + VerifiedLibraries.MallocngX86.tableAllocCost16 size.toNat ≤ nb)
          ⟨hSwiss, hLt2, hCostLe⟩ _root_.X86.Entails.rfl) ?_
      simp only [↓reduceIte]; sep_perm
    · dsimp only [cMallocFnSpec, mallocTableFnSpec, alloc, readCallConvArgs, readCallConvRets,
        VerifiedLibraries.MallocngX86.sysv6Cc, mkX86Cc, x86LocEnv, List.map]
      have hToNat : (rb.readReg64 .rdi).toNat = size.toNat := by
        rw [hRdi, BitVec.toNat_ofNat, Nat.mod_eq_of_lt size.isLt]
      rw [hToNat]
      refine _root_.X86.Entails.trans (_root_.X86.sepConj_elim_left _ _) ?_
      refine _root_.X86.pure_sepConj_elim_left fun ⟨hNe, hAl, hVa, _⟩ => ?_
      refine _root_.X86.Entails.trans ?_ (_root_.X86.bupd_intro _)
      refine _root_.X86.Entails.trans ?_ (_root_.X86.sepOr_intro_right _ _)
      refine _root_.X86.Entails.trans ?_ (_root_.X86.sepExists_intro _ size.toNat)
      refine _root_.X86.pure_sepConj_intro_left ⟨hNe, hAl, Nat.le_refl _, hVa⟩ ?_
      simp only [Nat.add_eq_zero_iff, Nat.one_ne_zero, and_false, ↓reduceIte]
      refine _root_.X86.Entails.trans
        (_root_.X86.pure_sepConj_intro_left (φ := True) trivial _root_.X86.Entails.rfl) ?_
      sep_perm
  have hRdl := rdl_alloc_fnSpecAt (cfg := cfg) (pl := pl) (ctx := ctx)
    (alloc := alloc) (k := 0) (size := size.toNat) (align := 16) (stackNeed := 752)
    rfl env.hRdlAllocAddr env.hDefMalloc env.hCodeRdlAlloc env.hGotMalloc hCMalloc
  have hRdlTls := fnSpecAt_lift_tls (some tp) rfl hRdl
  refine FnSpec.weaken (Nat.le_refl 752) (fun args => ?_) (fun _ rets => ?_) hRdlTls
  · dsimp only [rustAllocFnSpec, rustAllocV4Spec, rdlAllocFnSpec, alloc, hbPoolAllocModel]
    split
    · refine _root_.X86.pure_sepConj_elim_left fun ⟨hsz, hal, _, _, _, _⟩ => ?_
      simp only [↓reduceIte]
      refine _root_.X86.pure_sepConj_intro_left ?_ _root_.X86.Entails.rfl
      refine ⟨by rw [hsz]; simp, by rw [hal, hAl16], by omega, by omega, by omega, size.isLt⟩
    · exact _root_.X86.pure_elim False.elim
  · dsimp only [rustAllocFnSpec, rustAllocV4Spec, rdlAllocFnSpec, alloc, hbPoolAllocModel]
    split
    · rename_i ptr
      refine _root_.X86.sepOr_elim
        (_root_.X86.pure_sepConj_elim_left fun ⟨_, hF⟩ => False.elim hF)
        (_root_.X86.sepExists_elim fun cap => ?_)
      refine _root_.X86.pure_sepConj_elim_left fun ⟨hNe, hAl, _, hVa⟩ => ?_
      refine _root_.X86.Entails.trans (by sep_perm :
        _ ⊢ ⌜cap = size.toNat⌝ ∗ _) ?_
      refine _root_.X86.pure_sepConj_elim_left fun hCapEq => ?_
      subst hCapEq
      simp only [Nat.add_eq_zero_iff, Nat.one_ne_zero, and_false, ↓reduceIte]
      have hLim : X86_USER_VA_LIMIT.toNat ≤ 2 ^ 64 := by decide
      refine _root_.X86.Entails.trans ?_ (_root_.X86.sepExists_intro _ ptr)
      refine _root_.X86.pure_sepConj_intro_left ⟨rfl, hNe, hAl, hVa, by omega⟩ (by sep_perm)
    · exact _root_.X86.pure_elim False.elim

/-- `__rust_dealloc` over `TablePool` for SSE2 `SwissTable` backing blocks (`stackNeed = 832`). -/
theorem hb_rust_dealloc_table_fnSpecAt {onExit : AsmCore.Process.ProcessOutcome → Prop}
    {oom : _root_.X86.State → Prop} {onFault : String → Prop}
    {pl : LinkPlacement} {ctx : _root_.X86.SepProp} [_root_.X86.SepPersistent ctx]
    {tp auxvPtr randPtr : BitVec 64} {auxvPairs : List (BitVec 64 × BitVec 64)}
    {rand16 : List (BitVec 8)} {secureByte : BitVec 8}
    (env : HbRustAllocEnv pl ctx)
    (hPl : MallocngX86Placement pl) (hLh : MallocngX86CoreLinkHyps pl)
    (hRandUnique : ∀ v, (25#64, v) ∈ auxvPairs → v = randPtr)
    (td : MallocngX86CoreTurnkeyDeps .gib64
      (VerifiedLibraries.MallocngX86.pureMemCfg onExit oom onFault) pl tp)
    (hUnlock : td.unlockStack = 0)
    (γm γh : _root_.X86.GName)
    (hCtxM : ctx ⊢ (mkPoolMallocngX86Iface (auxvPtr := auxvPtr) (randPtr := randPtr)
      (auxvPairs := auxvPairs) (rand16 := rand16) (secureByte := secureByte)
      hPl hLh hRandUnique td γm γh).Ctx)
    (ptr size align : BitVec 64) (nb lu lt : Nat) (sc : Bool) :
    FnSpecAt (VerifiedLibraries.MallocngX86.pureMemCfg onExit oom onFault)
      (pl.symAddr rustDeallocSym) ctx
      (rustDeallocFnSpec (hbPoolAllocModel γm γh pl tp) ptr size align nb lu lt sc 832 (some tp)) := by
  refine rustDeallocShim_tight_fnSpecAt env rfl ?_
  let cfg := VerifiedLibraries.MallocngX86.pureMemCfg onExit oom onFault
  refine fnSpecAt_pure_pre
    (φ := fun _ => ptr ≠ 0#64 ∧
      CaseStudies.Hashbrown.X86.IsSwissTableReq16 size.toNat ∧
      1 ≤ lt ∧ CaseStudies.Hashbrown.X86.tableAllocCost16 size.toNat ≤ lu ∧ lu ≤ nb)
    (fun args => by
      dsimp only [rustDeallocFnSpec, rustDeallocV4Spec, hbPoolAllocModel]
      split
      · refine _root_.X86.pure_sepConj_elim_left fun h => ?_
        exact _root_.X86.pure_sepConj_intro_left
          ⟨h.2.2.2.1, h.2.2.2.2.2.1, h.2.2.2.2.2.2.1, h.2.2.2.2.2.2.2.1, h.2.2.2.2.2.2.2.2⟩
          (_root_.X86.pure_sepConj_intro_left h _root_.X86.Entails.rfl)
      · exact _root_.X86.pure_elim False.elim)
    (fun _ ⟨hNe, hSwiss, hLt1, hCostLe, hLuLe⟩ => ?_)
  let alloc : RustAllocModel :=
    { Heap := fun k =>
        if k = 0 then TablePool γm γh pl tp nb lu lt sc
        else TablePool γm γh pl tp nb (lu - tableAllocCost16 size.toNat) (lt - 1) sc
      Block := MallocngX86Block _root_.X86.ghostNatMapOps γh
      mayOom := False }
  have hFreeRaw := free_table_fnSpecAt (auxvPtr := auxvPtr) (randPtr := randPtr)
    (auxvPairs := auxvPairs) (rand16 := rand16) (secureByte := secureByte)
    hPl hLh hRandUnique td γm γh ptr size.toNat nb lu lt sc
  rw [hUnlock] at hFreeRaw
  have hFreeCtx := fnSpecAt_weaken_ctx hCtxM hFreeRaw
  have hCFree : FnSpecAt cfg (pl.symAddr "free") ctx (cFreeFnSpec alloc 0 ptr size.toNat 832) := by
    refine FnSpec.weaken (by dsimp only [freeTableFnSpec]; omega) (fun args => ?_) (fun _ _ => ?_) hFreeCtx
    · dsimp only [cFreeFnSpec, freeTableFnSpec, alloc]
      split
      · refine _root_.X86.pure_sepConj_elim_left fun ⟨hp, hne⟩ => ?_
        simp only [↓reduceIte]
        refine _root_.X86.pure_sepConj_intro_left ⟨hp, hne, hSwiss, hLt1, hCostLe, hLuLe⟩ (by sep_perm)
      · exact _root_.X86.pure_elim False.elim
    · dsimp only [cFreeFnSpec, freeTableFnSpec, alloc]
      simp only [Nat.add_eq_zero_iff, Nat.one_ne_zero, and_false, ↓reduceIte]
      exact _root_.X86.Entails.rfl
  have hRdl := rdl_dealloc_fnSpecAt (cfg := cfg) (pl := pl) (ctx := ctx)
    (alloc := alloc) (k := 0) (ptr := ptr) (cap := size.toNat) (stackNeed := 832)
    rfl env.hRdlDeallocAddr env.hDefFree env.hCodeRdlDealloc env.hGotFree hCFree
  have hRdlTls := fnSpecAt_lift_tls (some tp) rfl hRdl
  refine FnSpec.weaken (Nat.le_refl 832) (fun args => ?_) (fun _ _ => ?_) hRdlTls
  · dsimp only [rustDeallocFnSpec, rustDeallocV4Spec, rdlDeallocFnSpec, alloc, hbPoolAllocModel]
    split
    · refine _root_.X86.pure_sepConj_elim_left fun h => ?_
      simp only [↓reduceIte]
      exact _root_.X86.pure_sepConj_intro_left ⟨h.1, h.2.2.2.1⟩ (by sep_perm)
    · exact _root_.X86.pure_elim False.elim
  · dsimp only [rustDeallocFnSpec, rustDeallocV4Spec, rdlDeallocFnSpec, alloc, hbPoolAllocModel]
    simp only [Nat.add_eq_zero_iff, Nat.one_ne_zero, and_false, ↓reduceIte]
    exact _root_.X86.Entails.rfl

/-- `__rust_alloc` over `PoolInitHeap` (`k → k + 1` for `k < 2`, `stackNeed = 752`), producing
    `RawVecGrow.rustAllocBytesOkFnSpec` for `OnceLock<Stdin>` (`8192` B) and initial `Vec<u8>`. -/
theorem hb_rust_alloc_init_step_fnSpecAt {onExit : AsmCore.Process.ProcessOutcome → Prop}
    {oom : _root_.X86.State → Prop} {onFault : String → Prop}
    {pl : LinkPlacement} {ctx : _root_.X86.SepProp} [_root_.X86.SepPersistent ctx]
    {tp auxvPtr randPtr : BitVec 64} {auxvPairs : List (BitVec 64 × BitVec 64)}
    {rand16 : List (BitVec 8)} {secureByte : BitVec 8}
    (env : HbRustAllocEnv pl ctx)
    (hPl : MallocngX86Placement pl) (hLh : MallocngX86CoreLinkHyps pl)
    (hRandUnique : ∀ v, (25#64, v) ∈ auxvPairs → v = randPtr)
    (td : MallocngX86CoreTurnkeyDeps .gib64
      (VerifiedLibraries.MallocngX86.pureMemCfg onExit oom onFault) pl tp)
    (hUnlock : td.unlockStack = 0)
    (γm γh : _root_.X86.GName)
    (hCtxM : ctx ⊢ (mkPoolMallocngX86Iface (auxvPtr := auxvPtr) (randPtr := randPtr)
      (auxvPairs := auxvPairs) (rand16 := rand16) (secureByte := secureByte)
      hPl hLh hRandUnique td γm γh).Ctx)
    (k size pa sa : Nat) (hk : k < 2)
    (hPos : 1 ≤ size) (hMax : size ≤ VerifiedLibraries.Mallocng.Pure.MAX_MALLOC_REQ)
    (hPhys : VerifiedLibraries.Mallocng.Pure.mallocPhysCost size ≤ pa)
    (hSlots : VerifiedLibraries.Mallocng.Pure.mallocSlotsCost size ≤ sa) :
    FnSpecAt (VerifiedLibraries.MallocngX86.pureMemCfg onExit oom onFault)
      (pl.symAddr rustAllocSym) ctx
      (rustAllocBytesOkFnSpec size
        (PoolInitHeap γm γh pl tp k pa sa)
        (fun ptr =>
          ⌜ptr ≠ 0#64 ∧ ptr.toNat % 16 = 0 ∧ ptr.toNat + size ≤ X86_USER_VA_LIMIT.toNat⌝ ∗
          _root_.X86.ptsToUninit ptr size ∗
          MallocngX86Block _root_.X86.ghostNatMapOps γh ptr size ∗
          PoolInitHeap γm γh pl tp (k + 1)
            (pa - VerifiedLibraries.Mallocng.Pure.mallocPhysCost size)
            (sa - VerifiedLibraries.Mallocng.Pure.mallocSlotsCost size))
        752 (some tp)) := by
  refine rustAllocShim_tight_fnSpecAt env rfl ?_
  let cfg := VerifiedLibraries.MallocngX86.pureMemCfg onExit oom onFault
  have hSizeLt : size < 2 ^ 64 := by
    have hM : VerifiedLibraries.Mallocng.Pure.MAX_MALLOC_REQ = 20 * 2 ^ 30 := rfl; omega
  let alloc : RustAllocModel :=
    { Heap := fun j =>
        if j = 0 then PoolInitHeap γm γh pl tp k pa sa
        else PoolInitHeap γm γh pl tp (k + 1)
          (pa - VerifiedLibraries.Mallocng.Pure.mallocPhysCost size)
          (sa - VerifiedLibraries.Mallocng.Pure.mallocSlotsCost size)
      Block := fun p n => ⌜n = size⌝ ∗ MallocngX86Block _root_.X86.ghostNatMapOps γh p size
      mayOom := False }
  have hMallocRaw := malloc_init_step_fnSpecAt (auxvPtr := auxvPtr) (randPtr := randPtr)
    (auxvPairs := auxvPairs) (rand16 := rand16) (secureByte := secureByte)
    hPl hLh hRandUnique td γm γh k pa sa hk
  rw [hUnlock] at hMallocRaw
  have hMallocCtx := fnSpecAt_weaken_ctx hCtxM hMallocRaw
  have hCMalloc : FnSpecAt cfg (pl.symAddr "malloc") ctx (cMallocFnSpec alloc 0 size 752) := by
    refine fnSpecAt_conseq_frame hMallocCtx
      (fun rb => rb.readReg64 .rdi = BitVec.ofNat 64 size) (fun _ => _root_.X86.emp)
      rfl rfl rfl (by dsimp only [mallocInitStepFnSpec, cMallocFnSpec]; omega) (fun rb => ?_) (fun rb rb' hRdi => ?_)
    · dsimp only [cMallocFnSpec, mallocInitStepFnSpec, alloc, readCallConvArgs,
        VerifiedLibraries.MallocngX86.sysv6Cc, mkX86Cc, x86LocEnv, List.map]
      refine _root_.X86.pure_sepConj_elim_left fun ⟨hn, _⟩ => ?_
      have hToNat : (rb.readReg64 .rdi).toNat = size := by
        rw [hn, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hSizeLt]
      refine _root_.X86.Entails.trans ?_ (_root_.X86.bupd_intro _)
      refine _root_.X86.pure_sepConj_intro_left hn ?_
      rw [hToNat]
      simp only [↓reduceIte]
      refine _root_.X86.Entails.trans
        (_root_.X86.pure_sepConj_intro_left
          (φ := 1 ≤ size ∧ size ≤ VerifiedLibraries.Mallocng.Pure.MAX_MALLOC_REQ ∧
            VerifiedLibraries.Mallocng.Pure.mallocPhysCost size ≤ pa ∧
            VerifiedLibraries.Mallocng.Pure.mallocSlotsCost size ≤ sa)
          ⟨hPos, hMax, hPhys, hSlots⟩ _root_.X86.Entails.rfl) ?_
      sep_perm
    · dsimp only [cMallocFnSpec, mallocInitStepFnSpec, alloc, readCallConvArgs, readCallConvRets,
        VerifiedLibraries.MallocngX86.sysv6Cc, mkX86Cc, x86LocEnv, List.map]
      have hToNat : (rb.readReg64 .rdi).toNat = size := by
        rw [hRdi, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hSizeLt]
      rw [hToNat]
      refine _root_.X86.Entails.trans (_root_.X86.sepConj_elim_left _ _) ?_
      refine _root_.X86.pure_sepConj_elim_left fun ⟨hNe, hAl, hVa, _⟩ => ?_
      refine _root_.X86.Entails.trans ?_ (_root_.X86.bupd_intro _)
      refine _root_.X86.Entails.trans ?_ (_root_.X86.sepOr_intro_right _ _)
      refine _root_.X86.Entails.trans ?_ (_root_.X86.sepExists_intro _ size)
      refine _root_.X86.pure_sepConj_intro_left ⟨hNe, hAl, Nat.le_refl _, hVa⟩ ?_
      simp only [Nat.add_eq_zero_iff, Nat.one_ne_zero, and_false, ↓reduceIte]
      refine _root_.X86.Entails.trans
        (_root_.X86.pure_sepConj_intro_left (φ := True) trivial _root_.X86.Entails.rfl) ?_
      sep_perm
  have hRdl := rdl_alloc_fnSpecAt (cfg := cfg) (pl := pl) (ctx := ctx)
    (alloc := alloc) (k := 0) (size := size) (align := 1) (stackNeed := 752)
    rfl env.hRdlAllocAddr env.hDefMalloc env.hCodeRdlAlloc env.hGotMalloc hCMalloc
  have hRdlTls := fnSpecAt_lift_tls (some tp) rfl hRdl
  refine FnSpec.weaken (Nat.le_refl 752) (fun args => ?_) (fun _ rets => ?_) hRdlTls
  · dsimp only [rustAllocBytesOkFnSpec, rdlAllocFnSpec, alloc]
    split
    · refine _root_.X86.pure_sepConj_elim_left fun ⟨hsz, hal⟩ => ?_
      simp only [↓reduceIte]
      exact _root_.X86.pure_sepConj_intro_left ⟨hsz, hal, hPos, by omega, by omega, hSizeLt⟩
        _root_.X86.Entails.rfl
    · exact _root_.X86.pure_elim False.elim
  · dsimp only [rustAllocBytesOkFnSpec, rdlAllocFnSpec, alloc]
    split
    · rename_i ptr
      refine _root_.X86.sepOr_elim
        (_root_.X86.pure_sepConj_elim_left fun ⟨_, hF⟩ => False.elim hF)
        (_root_.X86.sepExists_elim fun cap => ?_)
      refine _root_.X86.pure_sepConj_elim_left fun ⟨hNe, hAl, _, hVa⟩ => ?_
      refine _root_.X86.Entails.trans (by sep_perm : _ ⊢ ⌜cap = size⌝ ∗ _) ?_
      refine _root_.X86.pure_sepConj_elim_left fun hCapEq => ?_
      subst hCapEq
      simp only [Nat.add_eq_zero_iff, Nat.one_ne_zero, and_false, ↓reduceIte]
      refine _root_.X86.Entails.trans ?_ (_root_.X86.sepExists_intro _ ptr)
      refine _root_.X86.pure_sepConj_intro_left ⟨rfl, hNe⟩ ?_
      refine _root_.X86.pure_sepConj_intro_left ⟨hNe, hAl, hVa⟩ (by sep_perm)
    · exact _root_.X86.pure_elim False.elim

/-- `__rust_realloc` over `PoolInitHeap 2` (`stackNeed = 976`), producing
    `RawVecGrow.rustReallocBytesOkFnSpec` for `Stdin::read_to_end` `Vec<u8>` doublings. -/
theorem hb_rust_realloc_init2_fnSpecAt {onExit : AsmCore.Process.ProcessOutcome → Prop}
    {oom : _root_.X86.State → Prop} {onFault : String → Prop}
    {pl : LinkPlacement} {ctx : _root_.X86.SepProp} [_root_.X86.SepPersistent ctx]
    {tp auxvPtr randPtr : BitVec 64} {auxvPairs : List (BitVec 64 × BitVec 64)}
    {rand16 : List (BitVec 8)} {secureByte : BitVec 8}
    (env : HbRustAllocEnv pl ctx)
    (hPl : MallocngX86Placement pl) (hLh : MallocngX86CoreLinkHyps pl)
    (hRandUnique : ∀ v, (25#64, v) ∈ auxvPairs → v = randPtr)
    (td : MallocngX86CoreTurnkeyDeps .gib64
      (VerifiedLibraries.MallocngX86.pureMemCfg onExit oom onFault) pl tp)
    (hUnlock : td.unlockStack = 0)
    (γm γh : _root_.X86.GName)
    (hCtxM : ctx ⊢ (mkPoolMallocngX86Iface (auxvPtr := auxvPtr) (randPtr := randPtr)
      (auxvPairs := auxvPairs) (rand16 := rand16) (secureByte := secureByte)
      hPl hLh hRandUnique td γm γh).Ctx)
    (oldPtr : BitVec 64) (bs : List (BitVec 8)) (oldCap newSize pa sa : Nat)
    (hOldNe : oldPtr ≠ 0#64) (hBsLe : bs.length ≤ oldCap) (hGrow : oldCap ≤ newSize)
    (hNewPos : 1 ≤ newSize) (hNewMax : newSize ≤ VerifiedLibraries.Mallocng.Pure.MAX_MALLOC_REQ)
    (hPhys : VerifiedLibraries.Mallocng.Pure.reallocPhysCost newSize ≤ pa)
    (hSlots : VerifiedLibraries.Mallocng.Pure.reallocSlotsCost newSize ≤ sa) :
    FnSpecAt (VerifiedLibraries.MallocngX86.pureMemCfg onExit oom onFault)
      (pl.symAddr rustReallocSym) ctx
      (rustReallocBytesOkFnSpec oldPtr oldCap newSize
        (_root_.X86.ptsTo oldPtr .full bs ∗
          _root_.X86.ptsToUninit (oldPtr + BitVec.ofNat 64 bs.length) (oldCap - bs.length) ∗
          MallocngX86Block _root_.X86.ghostNatMapOps γh oldPtr oldCap ∗
          PoolInitHeap γm γh pl tp 2 pa sa)
        (fun newPtr =>
          ⌜newPtr ≠ 0#64 ∧ newPtr.toNat % 16 = 0 ∧
            newPtr.toNat + newSize ≤ X86_USER_VA_LIMIT.toNat⌝ ∗
          _root_.X86.ptsTo newPtr .full bs ∗
          _root_.X86.ptsToUninit (newPtr + BitVec.ofNat 64 bs.length) (newSize - bs.length) ∗
          MallocngX86Block _root_.X86.ghostNatMapOps γh newPtr newSize ∗
          PoolInitHeap γm γh pl tp 2
            (pa - VerifiedLibraries.Mallocng.Pure.reallocPhysCost newSize +
              VerifiedLibraries.Mallocng.Pure.freePhysRefund oldCap)
            (sa - VerifiedLibraries.Mallocng.Pure.reallocSlotsCost newSize))
        976 (some tp)) := by
  refine rustReallocShim_tight_fnSpecAt env rfl ?_
  let cfg := VerifiedLibraries.MallocngX86.pureMemCfg onExit oom onFault
  have hNewLt : newSize < 2 ^ 64 := by
    have hM : VerifiedLibraries.Mallocng.Pure.MAX_MALLOC_REQ = 20 * 2 ^ 30 := rfl; omega
  let alloc : RustAllocModel :=
    { Heap := fun j =>
        if j = 0 then PoolInitHeap γm γh pl tp 2 pa sa
        else PoolInitHeap γm γh pl tp 2
          (pa - VerifiedLibraries.Mallocng.Pure.reallocPhysCost newSize +
            VerifiedLibraries.Mallocng.Pure.freePhysRefund oldCap)
          (sa - VerifiedLibraries.Mallocng.Pure.reallocSlotsCost newSize)
      Block := fun p n =>
        if p = oldPtr ∧ n = oldCap then MallocngX86Block _root_.X86.ghostNatMapOps γh p n
        else ⌜n = newSize⌝ ∗ MallocngX86Block _root_.X86.ghostNatMapOps γh p newSize
      mayOom := False }
  have hReallocRaw := realloc_init2_fnSpecAt (auxvPtr := auxvPtr) (randPtr := randPtr)
    (auxvPairs := auxvPairs) (rand16 := rand16) (secureByte := secureByte)
    hPl hLh hRandUnique td γm γh oldPtr bs oldCap pa sa
  rw [hUnlock] at hReallocRaw
  have hReallocCtx := fnSpecAt_weaken_ctx hCtxM hReallocRaw
  have hCRealloc : FnSpecAt cfg (pl.symAddr "realloc") ctx
      (cReallocFnSpec alloc 0 oldPtr bs oldCap newSize 912) := by
    refine fnSpecAt_conseq_frame hReallocCtx
      (fun rb => rb.readReg64 .rsi = BitVec.ofNat 64 newSize) (fun _ => _root_.X86.emp)
      rfl rfl rfl (by dsimp only [reallocGrowFnSpec, cReallocFnSpec]; omega) (fun rb => ?_) (fun rb rb' hRsi => ?_)
    · dsimp only [cReallocFnSpec, reallocGrowFnSpec, alloc, readCallConvArgs,
        VerifiedLibraries.MallocngX86.sysv6Cc, mkX86Cc, x86LocEnv, List.map]
      refine _root_.X86.pure_sepConj_elim_left fun ⟨hp, hne, hn, hbl, _, _⟩ => ?_
      have hToNat : (rb.readReg64 .rsi).toNat = newSize := by
        rw [hn, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hNewLt]
      refine _root_.X86.Entails.trans ?_ (_root_.X86.bupd_intro _)
      refine _root_.X86.pure_sepConj_intro_left hn ?_
      rw [hToNat]
      simp only [true_and, ↓reduceIte]
      refine _root_.X86.Entails.trans
        (_root_.X86.pure_sepConj_intro_left
          (φ := rb.readReg64 .rdi = oldPtr ∧ oldPtr ≠ 0#64 ∧ bs.length ≤ oldCap ∧
            oldCap ≤ newSize ∧ 1 ≤ newSize ∧ newSize ≤ VerifiedLibraries.Mallocng.Pure.MAX_MALLOC_REQ ∧
            VerifiedLibraries.Mallocng.Pure.reallocPhysCost newSize ≤ pa ∧
            VerifiedLibraries.Mallocng.Pure.reallocSlotsCost newSize ≤ sa)
          ⟨hp, hne, hbl, hGrow, hNewPos, hNewMax, hPhys, hSlots⟩
          _root_.X86.Entails.rfl) ?_
      sep_perm
    · dsimp only [cReallocFnSpec, reallocGrowFnSpec, alloc, readCallConvArgs, readCallConvRets,
        VerifiedLibraries.MallocngX86.sysv6Cc, mkX86Cc, x86LocEnv, List.map]
      have hToNat : (rb.readReg64 .rsi).toNat = newSize := by
        rw [hRsi, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hNewLt]
      rw [hToNat]
      refine _root_.X86.Entails.trans (_root_.X86.sepConj_elim_left _ _) ?_
      refine _root_.X86.pure_sepConj_elim_left fun ⟨hNe, hAl, hVa, _⟩ => ?_
      refine _root_.X86.Entails.trans ?_ (_root_.X86.bupd_intro _)
      refine _root_.X86.Entails.trans ?_ (_root_.X86.sepOr_intro_right _ _)
      refine _root_.X86.Entails.trans ?_ (_root_.X86.sepExists_intro _ newSize)
      refine _root_.X86.pure_sepConj_intro_left ⟨hNe, hAl, Nat.le_refl _, hVa⟩ ?_
      simp only [Nat.add_eq_zero_iff, Nat.one_ne_zero, and_false, ↓reduceIte]
      split
      · rename_i hEq
        rcases hEq with ⟨_, hszEq⟩
        rw [← hszEq]
        sep_perm
      · refine _root_.X86.Entails.trans
          (_root_.X86.pure_sepConj_intro_left (φ := True) trivial _root_.X86.Entails.rfl) ?_
        sep_perm
  have hRdl := rdl_realloc_fnSpecAt (cfg := cfg) (pl := pl) (ctx := ctx)
    (alloc := alloc) (k := 0) (ptr := oldPtr) (bs := bs) (oldCap := oldCap)
    (newSize := newSize) (align := 1) (stackNeed := 912)
    rfl env.hRdlReallocAddr env.hDefRealloc env.hCodeRdlRealloc env.hGotRealloc hCRealloc
  have hRdlTls := fnSpecAt_lift_tls (some tp) rfl hRdl
  refine FnSpec.weaken (by dsimp only [rdlReallocFnSpec]; omega) (fun args => ?_) (fun _ rets => ?_) hRdlTls
  · dsimp only [rustReallocBytesOkFnSpec, rdlReallocFnSpec, alloc]
    split
    · refine _root_.X86.pure_sepConj_elim_left fun ⟨hp, _, hal, hnsz⟩ => ?_
      simp only [true_and, ↓reduceIte]
      refine _root_.X86.pure_sepConj_intro_left
        ⟨hp, hOldNe, hal, hnsz, hBsLe, by omega, hNewPos, by omega, by omega, hNewLt⟩
        (by sep_perm)
    · exact _root_.X86.pure_elim False.elim
  · dsimp only [rustReallocBytesOkFnSpec, rdlReallocFnSpec, alloc]
    split
    · rename_i np
      refine _root_.X86.sepOr_elim
        (_root_.X86.pure_sepConj_elim_left fun ⟨_, hF⟩ => False.elim hF)
        (_root_.X86.sepExists_elim fun newCap => ?_)
      refine _root_.X86.pure_sepConj_elim_left fun ⟨hNe, hAl, hSzLe, hVa⟩ => ?_
      simp only [Nat.add_eq_zero_iff, Nat.one_ne_zero, and_false, ↓reduceIte]
      split
      · rename_i hEq
        have hCapEq : newCap = newSize := by omega
        subst hCapEq
        refine _root_.X86.Entails.trans ?_ (_root_.X86.sepExists_intro _ np)
        refine _root_.X86.pure_sepConj_intro_left ⟨rfl, hNe⟩ ?_
        refine _root_.X86.pure_sepConj_intro_left ⟨hNe, hAl, hVa⟩ (by sep_perm)
      · refine _root_.X86.Entails.trans (by sep_perm : _ ⊢ ⌜newCap = newSize⌝ ∗ _) ?_
        refine _root_.X86.pure_sepConj_elim_left fun hCapEq => ?_
        subst hCapEq
        refine _root_.X86.Entails.trans ?_ (_root_.X86.sepExists_intro _ np)
        refine _root_.X86.pure_sepConj_intro_left ⟨rfl, hNe⟩ ?_
        refine _root_.X86.pure_sepConj_intro_left ⟨hNe, hAl, hVa⟩ (by sep_perm)
    · exact _root_.X86.pure_elim False.elim

/-- `__rust_alloc` over `PoolModeHeap` (`mkPoolMallocngX86Iface`, `stackNeed = 912`), producing
    `RawVecGrow.rustAllocBytesOkFnSpec` for lazy `STDOUT` `LineWriter` (`1024` B). -/
theorem hb_rust_alloc_mode_fnSpecAt {onExit : AsmCore.Process.ProcessOutcome → Prop}
    {oom : _root_.X86.State → Prop} {onFault : String → Prop}
    {pl : LinkPlacement} {ctx : _root_.X86.SepProp} [_root_.X86.SepPersistent ctx]
    {tp auxvPtr randPtr : BitVec 64} {auxvPairs : List (BitVec 64 × BitVec 64)}
    {rand16 : List (BitVec 8)} {secureByte : BitVec 8}
    (env : HbRustAllocEnv pl ctx)
    (hPl : MallocngX86Placement pl) (hLh : MallocngX86CoreLinkHyps pl)
    (hRandUnique : ∀ v, (25#64, v) ∈ auxvPairs → v = randPtr)
    (td : MallocngX86CoreTurnkeyDeps .gib64
      (VerifiedLibraries.MallocngX86.pureMemCfg onExit oom onFault) pl tp)
    (hUnlock : td.unlockStack = 0)
    (γm γh : _root_.X86.GName)
    (hCtxM : ctx ⊢ (mkPoolMallocngX86Iface (auxvPtr := auxvPtr) (randPtr := randPtr)
      (auxvPairs := auxvPairs) (rand16 := rand16) (secureByte := secureByte)
      hPl hLh hRandUnique td γm γh).Ctx)
    (size pa sa : Nat)
    (hPos : 1 ≤ size) (hMax : size ≤ VerifiedLibraries.Mallocng.Pure.MAX_MALLOC_REQ)
    (hPhys : VerifiedLibraries.Mallocng.Pure.mallocPhysCost size ≤ pa)
    (hSlots : VerifiedLibraries.Mallocng.Pure.mallocSlotsCost size ≤ sa) :
    FnSpecAt (VerifiedLibraries.MallocngX86.pureMemCfg onExit oom onFault)
      (pl.symAddr rustAllocSym) ctx
      (rustAllocBytesOkFnSpec size
        (PoolModeHeap γm γh pl tp pa sa)
        (fun ptr =>
          ⌜ptr ≠ 0#64 ∧ ptr.toNat % 16 = 0 ∧ ptr.toNat + size ≤ X86_USER_VA_LIMIT.toNat⌝ ∗
          _root_.X86.ptsToUninit ptr size ∗
          MallocngX86Block _root_.X86.ghostNatMapOps γh ptr size ∗
          PoolModeHeap γm γh pl tp
            (pa - VerifiedLibraries.Mallocng.Pure.mallocPhysCost size)
            (sa - VerifiedLibraries.Mallocng.Pure.mallocSlotsCost size))
        912 (some tp)) := by
  refine rustAllocShim_tight_fnSpecAt env rfl ?_
  let cfg := VerifiedLibraries.MallocngX86.pureMemCfg onExit oom onFault
  let M := mkPoolMallocngX86Iface (auxvPtr := auxvPtr) (randPtr := randPtr)
    (auxvPairs := auxvPairs) (rand16 := rand16) (secureByte := secureByte)
    hPl hLh hRandUnique td γm γh
  have hSizeLt : size < 2 ^ 64 := by
    have hM : VerifiedLibraries.Mallocng.Pure.MAX_MALLOC_REQ = 20 * 2 ^ 30 := rfl; omega
  have hMStack : M.stackNeed = 912 := by simp [M, hUnlock]
  let alloc : RustAllocModel :=
    { Heap := fun j =>
        if j = 0 then PoolModeHeap γm γh pl tp pa sa
        else PoolModeHeap γm γh pl tp
          (pa - VerifiedLibraries.Mallocng.Pure.mallocPhysCost size)
          (sa - VerifiedLibraries.Mallocng.Pure.mallocSlotsCost size)
      Block := fun p n => ⌜n = size⌝ ∗ MallocngX86Block _root_.X86.ghostNatMapOps γh p size
      mayOom := False }
  have hMallocCtx := fnSpecAt_weaken_ctx hCtxM (M.malloc_ok pa sa)
  have hCMalloc : FnSpecAt cfg (pl.symAddr "malloc") ctx (cMallocFnSpec alloc 0 size 912) := by
    refine fnSpecAt_conseq_frame hMallocCtx
      (fun rb => rb.readReg64 .rdi = BitVec.ofNat 64 size) (fun _ => _root_.X86.emp)
      rfl rfl rfl (by dsimp only [mallocFnSpec, cMallocFnSpec]; rw [hMStack]; omega) (fun rb => ?_) (fun rb rb' hRdi => ?_)
    · dsimp only [cMallocFnSpec, mallocFnSpec, alloc, readCallConvArgs,
        VerifiedLibraries.MallocngX86.sysv6Cc, mkX86Cc, x86LocEnv, List.map]
      refine _root_.X86.pure_sepConj_elim_left fun ⟨hn, _⟩ => ?_
      have hToNat : (rb.readReg64 .rdi).toNat = size := by
        rw [hn, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hSizeLt]
      refine _root_.X86.Entails.trans ?_ (_root_.X86.bupd_intro _)
      refine _root_.X86.pure_sepConj_intro_left hn ?_
      rw [hToNat]
      simp only [↓reduceIte, M, mkPoolMallocngX86Iface_Heap, mkPoolMallocngX86Iface_maxReq]
      refine _root_.X86.Entails.trans
        (_root_.X86.pure_sepConj_intro_left
          (φ := 1 ≤ size ∧ size ≤ VerifiedLibraries.Mallocng.Pure.MAX_MALLOC_REQ ∧
            VerifiedLibraries.Mallocng.Pure.mallocPhysCost size ≤ pa ∧
            VerifiedLibraries.Mallocng.Pure.mallocSlotsCost size ≤ sa)
          ⟨hPos, hMax, hPhys, hSlots⟩ _root_.X86.Entails.rfl) ?_
      sep_perm
    · dsimp only [cMallocFnSpec, mallocFnSpec, alloc, readCallConvArgs, readCallConvRets,
        VerifiedLibraries.MallocngX86.sysv6Cc, mkX86Cc, x86LocEnv, List.map]
      have hToNat : (rb.readReg64 .rdi).toNat = size := by
        rw [hRdi, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hSizeLt]
      rw [hToNat]
      refine _root_.X86.Entails.trans (_root_.X86.sepConj_elim_left _ _) ?_
      refine _root_.X86.pure_sepConj_elim_left fun ⟨hNe, hAl, hVa, _⟩ => ?_
      refine _root_.X86.Entails.trans ?_ (_root_.X86.bupd_intro _)
      refine _root_.X86.Entails.trans ?_ (_root_.X86.sepOr_intro_right _ _)
      refine _root_.X86.Entails.trans ?_ (_root_.X86.sepExists_intro _ size)
      refine _root_.X86.pure_sepConj_intro_left ⟨hNe, hAl, Nat.le_refl _, hVa⟩ ?_
      simp only [Nat.add_eq_zero_iff, Nat.one_ne_zero, and_false, ↓reduceIte,
        M, mkPoolMallocngX86Iface_Heap, mkPoolMallocngX86Iface_Block]
      refine _root_.X86.Entails.trans
        (_root_.X86.pure_sepConj_intro_left (φ := True) trivial _root_.X86.Entails.rfl) ?_
      sep_perm
  have hRdl := rdl_alloc_fnSpecAt (cfg := cfg) (pl := pl) (ctx := ctx)
    (alloc := alloc) (k := 0) (size := size) (align := 1) (stackNeed := 912)
    rfl env.hRdlAllocAddr env.hDefMalloc env.hCodeRdlAlloc env.hGotMalloc hCMalloc
  have hRdlTls := fnSpecAt_lift_tls (some tp) rfl hRdl
  refine FnSpec.weaken (Nat.le_refl 912) (fun args => ?_) (fun _ rets => ?_) hRdlTls
  · dsimp only [rustAllocBytesOkFnSpec, rdlAllocFnSpec, alloc]
    split
    · refine _root_.X86.pure_sepConj_elim_left fun ⟨hsz, hal⟩ => ?_
      simp only [↓reduceIte]
      exact _root_.X86.pure_sepConj_intro_left ⟨hsz, hal, hPos, by omega, by omega, hSizeLt⟩
        _root_.X86.Entails.rfl
    · exact _root_.X86.pure_elim False.elim
  · dsimp only [rustAllocBytesOkFnSpec, rdlAllocFnSpec, alloc]
    split
    · rename_i ptr
      refine _root_.X86.sepOr_elim
        (_root_.X86.pure_sepConj_elim_left fun ⟨_, hF⟩ => False.elim hF)
        (_root_.X86.sepExists_elim fun cap => ?_)
      refine _root_.X86.pure_sepConj_elim_left fun ⟨hNe, hAl, _, hVa⟩ => ?_
      refine _root_.X86.Entails.trans (by sep_perm : _ ⊢ ⌜cap = size⌝ ∗ _) ?_
      refine _root_.X86.pure_sepConj_elim_left fun hCapEq => ?_
      subst hCapEq
      simp only [Nat.add_eq_zero_iff, Nat.one_ne_zero, and_false, ↓reduceIte]
      refine _root_.X86.Entails.trans ?_ (_root_.X86.sepExists_intro _ ptr)
      refine _root_.X86.pure_sepConj_intro_left ⟨rfl, hNe⟩ ?_
      refine _root_.X86.pure_sepConj_intro_left ⟨hNe, hAl, hVa⟩ (by sep_perm)
    · exact _root_.X86.pure_elim False.elim

/-- `__rust_dealloc` over `PoolModeHeap` (`mkPoolMallocngX86Iface`, `stackNeed = 912`), used for
    both `input : Vec<u8>` teardown and `LineWriter<StdoutRaw>` drop glue. -/
theorem hb_rust_dealloc_mode_fnSpecAt {onExit : AsmCore.Process.ProcessOutcome → Prop}
    {oom : _root_.X86.State → Prop} {onFault : String → Prop}
    {pl : LinkPlacement} {ctx : _root_.X86.SepProp} [_root_.X86.SepPersistent ctx]
    {tp auxvPtr randPtr : BitVec 64} {auxvPairs : List (BitVec 64 × BitVec 64)}
    {rand16 : List (BitVec 8)} {secureByte : BitVec 8}
    (env : HbRustAllocEnv pl ctx)
    (hPl : MallocngX86Placement pl) (hLh : MallocngX86CoreLinkHyps pl)
    (hRandUnique : ∀ v, (25#64, v) ∈ auxvPairs → v = randPtr)
    (td : MallocngX86CoreTurnkeyDeps .gib64
      (VerifiedLibraries.MallocngX86.pureMemCfg onExit oom onFault) pl tp)
    (hUnlock : td.unlockStack = 0)
    (γm γh : _root_.X86.GName)
    (hCtxM : ctx ⊢ (mkPoolMallocngX86Iface (auxvPtr := auxvPtr) (randPtr := randPtr)
      (auxvPairs := auxvPairs) (rand16 := rand16) (secureByte := secureByte)
      hPl hLh hRandUnique td γm γh).Ctx)
    (ptr : BitVec 64) (cap pa sa : Nat) :
    FnSpecAt (VerifiedLibraries.MallocngX86.pureMemCfg onExit oom onFault)
      (pl.symAddr rustDeallocSym) ctx
      { cc := VerifiedLibraries.MallocngX86.sysv6Cc
        stackNeed := 912
        tls := some tp
        spec :=
          { cc := ccSysv6
            pre := fun args =>
              match args with
              | .int .w64 p :: _ =>
                ⌜p = ptr ∧ ptr ≠ 0#64⌝ ∗
                _root_.X86.ptsToUninit ptr cap ∗
                MallocngX86Block _root_.X86.ghostNatMapOps γh ptr cap ∗
                PoolModeHeap γm γh pl tp pa sa
              | _ => ⌜False⌝
            post := fun _ _ =>
              PoolModeHeap γm γh pl tp (pa + VerifiedLibraries.Mallocng.Pure.freePhysRefund cap) sa } } := by
  refine rustDeallocShim_tight_fnSpecAt env rfl ?_
  let cfg := VerifiedLibraries.MallocngX86.pureMemCfg onExit oom onFault
  let M := mkPoolMallocngX86Iface (auxvPtr := auxvPtr) (randPtr := randPtr)
    (auxvPairs := auxvPairs) (rand16 := rand16) (secureByte := secureByte)
    hPl hLh hRandUnique td γm γh
  have hMStack : M.stackNeed = 912 := by simp [M, hUnlock]
  let alloc : RustAllocModel :=
    { Heap := fun j =>
        if j = 0 then PoolModeHeap γm γh pl tp pa sa
        else PoolModeHeap γm γh pl tp (pa + VerifiedLibraries.Mallocng.Pure.freePhysRefund cap) sa
      Block := MallocngX86Block _root_.X86.ghostNatMapOps γh
      mayOom := False }
  have hFreeCtx := fnSpecAt_weaken_ctx hCtxM (M.free_ok ptr cap pa sa)
  have hCFree : FnSpecAt cfg (pl.symAddr "free") ctx (cFreeFnSpec alloc 0 ptr cap 912) := by
    refine FnSpec.weaken (by dsimp only [freeFnSpec]; rw [hMStack]; omega) (fun args => ?_) (fun _ _ => ?_) hFreeCtx
    · dsimp only [cFreeFnSpec, freeFnSpec, alloc]
      split
      · simp only [↓reduceIte, M, mkPoolMallocngX86Iface_Heap, mkPoolMallocngX86Iface_Block]
        sep_perm
      · exact _root_.X86.pure_elim False.elim
    · dsimp only [cFreeFnSpec, freeFnSpec, alloc]
      simp only [Nat.add_eq_zero_iff, Nat.one_ne_zero, and_false, ↓reduceIte,
        M, mkPoolMallocngX86Iface_Heap]
      exact _root_.X86.Entails.rfl
  have hRdl := rdl_dealloc_fnSpecAt (cfg := cfg) (pl := pl) (ctx := ctx)
    (alloc := alloc) (k := 0) (ptr := ptr) (cap := cap) (stackNeed := 912)
    rfl env.hRdlDeallocAddr env.hDefFree env.hCodeRdlDealloc env.hGotFree hCFree
  have hRdlTls := fnSpecAt_lift_tls (some tp) rfl hRdl
  refine FnSpec.weaken (Nat.le_refl 912) (fun args => ?_) (fun _ _ => ?_) hRdlTls
  · dsimp only [rdlDeallocFnSpec, alloc]
    split
    · simp only [↓reduceIte]; sep_perm
    · exact _root_.X86.pure_elim False.elim
  · dsimp only [rdlDeallocFnSpec, alloc]
    simp only [Nat.add_eq_zero_iff, Nat.one_ne_zero, and_false, ↓reduceIte]
    exact _root_.X86.Entails.rfl

end

end CaseStudies.Hashbrown.X86
