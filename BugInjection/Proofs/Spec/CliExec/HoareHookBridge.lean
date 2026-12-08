/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import Arm64
public import ProofLib.Core.GroundDefs
public import ProofLib.Logic.Core
public import ProofLib.Logic.ABI

/-!
# Masked-Substate Non-Syscall Frame Theorem & `AbiCallOk` Hook Bridge (`HoareHookBridge`)

Provides a zero-TCB bridge for lifting verified `AtomSep` (`AbiCallOk` / `Reaches`) subroutine
proofs onto full `Arm64.State` process execution under hook-free `Program.pureMem`:

1. **`maskMem` & `NoSvcInMem`**: Restricts `s0.mem` to a carved substate `keepDom = frozenDom ∪ preDom`
   so every byte outside `keepDom` is unmapped (`none`) and no `SVC #0` instruction exists in
   executable memory.
2. **`stepReaches_lift_masked_nosvc_core` / `stepReaches_lift_masked_nosvc`**: Lifts any
   non-faulting `StepReaches Program.pureMem` derivation on the masked substate `s0_sub` back to
   the full real state `s0`, preserving all Linux OS state (`fs`, `trace`, `brk`, `brkStart`,
   `physMemAvail`, `sigActions`, `sigAltStack`, `sigMask`, `sigPending`), all cells outside
   `writableDom`, all permissions and `isAnon` flags everywhere, `vmMeta` on non-`lazyFree` bytes,
   `UserVaMappedMem`, `SigStateInvState`, and `KeepsFrozen`.
3. **`abiCallOk_stepReaches_nosvc` / `abiCallOk_stepReaches_nosvc_bupd` /
   `abiCallOk_stepReaches_nosvc_exact`**: Combines `stepReaches_lift_masked_nosvc` with
   `Reaches.ground_adequacy_stepReaches` and `AbiCallOk .sysv` (including seamless `tpidrOwn`
   framing for `ErrnoOwn` / `tpidrOwn .discarded`).
4. **`processRunsTo_bind_stepReaches`**: Composes a `StepReaches` prefix into a trace-agnostic
   `ProcessRunsTo` suffix (`tracePost := fun _ _ => True`).
-/

public section

set_option autoImplicit false

namespace Symbolic.BugInjection.Proofs.CliExec.HoareHookBridge

open Arm64
open Arm64.Process (ProcessOutcome ProcessRunsTo ProcessTerminatedOutcome)
open AtomSep (
  AbiCallOk AbiFlavor AbiSpec CalleeSavedPreserved Dfrac Entails GroundCell GroundHeap
  GroundHoldsAt GroundHoldsExact MachineRegs Reaches SepNoStop SepPersistent SepProp
  SigStateInvState StackBelow UserVaMappedMem bupd_frame_l bupd_frame_r bupd_intro bupd_mono
  memPool pers_dup pure_elim pure_intro pure_sepConj_pure regsOwn sepConj_assoc sepConj_elim_left
  sepConj_elim_right sepConj_mono sepExists_elim sepExists_intro sepExists_sepConj_right
  sepNoStop_sepConj sepNoStop_stackBelow sepNoStop_tpidrOwn tpidrOwn tpidrOwn_persist
)

/-! ## 1. Masked Memory, `NoSvcInMem`, and `writableIn` -/

open Classical in
/-- Restrict `m : Arm64.Memory` to addresses satisfying `dom`, setting all other cells to `none`. -/
@[expose] noncomputable def maskMem (m : Memory) (dom : BitVec 64 → Prop) : Memory :=
  ⟨fun a => if dom a then m.cells a else none⟩

/-- Executable memory in `m` contains no raw `SVC #0` (`Instr.system false 0#16`) supervisor-call
    instruction, so `Step Program.pureMem` can never dispatch to `Step.exec_svc`. -/
@[expose] def NoSvcInMem (m : Memory) : Prop :=
  ∀ pc : BitVec 64,
    pc.toNat % 4 = 0 →
    m.canExec pc 4 = true →
    Arm64.decode (m.read32 pc) ≠ some (.system false 0#16)

/-- Addresses in `dom` that are writable and non-executable (`canWrite`-eligible) in `m`. -/
@[expose] def writableIn (m : Memory) (dom : BitVec 64 → Prop) (a : BitVec 64) : Prop :=
  dom a ∧ (m.perm a).w = true ∧ (m.perm a).x = false

theorem maskMem_cells_of_mem {m : Memory} {dom : BitVec 64 → Prop} {a : BitVec 64}
    (h : dom a) : (maskMem m dom).cells a = m.cells a := by
  classical
  simp [maskMem, h]

theorem maskMem_cells_of_not_mem {m : Memory} {dom : BitVec 64 → Prop} {a : BitVec 64}
    (h : ¬ dom a) : (maskMem m dom).cells a = none := by
  classical
  simp [maskMem, h]

theorem maskMem_perm_of_mem {m : Memory} {dom : BitVec 64 → Prop} {a : BitVec 64}
    (h : dom a) : (maskMem m dom).perm a = m.perm a := by
  simp only [Mem.perm, maskMem_cells_of_mem h]

theorem maskMem_perm_of_not_mem {m : Memory} {dom : BitVec 64 → Prop} {a : BitVec 64}
    (h : ¬ dom a) : (maskMem m dom).perm a = none := by
  simp only [Mem.perm, maskMem_cells_of_not_mem h]

theorem maskMem_read8_of_mem {m : Memory} {dom : BitVec 64 → Prop} {a : BitVec 64}
    (h : dom a) : (maskMem m dom).read8 a = m.read8 a := by
  simp only [Mem.read8, maskMem_cells_of_mem h]

theorem maskMem_vmMeta_of_mem {m : Memory} {dom : BitVec 64 → Prop} {a : BitVec 64}
    (h : dom a) : (maskMem m dom).vmMeta a = m.vmMeta a := by
  simp only [Mem.vmMeta, maskMem_cells_of_mem h]

theorem maskMem_isLazyFree_of_mem {m : Memory} {dom : BitVec 64 → Prop} {a : BitVec 64}
    (h : dom a) : (maskMem m dom).isLazyFree a = m.isLazyFree a := by
  simp only [Mem.isLazyFree, maskMem_cells_of_mem h]

theorem maskMem_isLazyFree_of_not_mem {m : Memory} {dom : BitVec 64 → Prop} {a : BitVec 64}
    (h : ¬ dom a) : (maskMem m dom).isLazyFree a = false := by
  simp only [Mem.isLazyFree, maskMem_cells_of_not_mem h]

theorem maskMem_metaReadable_of_mem {m : Memory} {dom : BitVec 64 → Prop} {a : BitVec 64}
    (h : dom a) : (maskMem m dom).metaReadable a = m.metaReadable a := by
  simp only [Mem.metaReadable, maskMem_cells_of_mem h]

theorem maskMem_isAnon_of_mem {m : Memory} {dom : BitVec 64 → Prop} {a : BitVec 64}
    (h : dom a) : (maskMem m dom).isAnon a = m.isAnon a := by
  simp only [Mem.isAnon, maskMem_cells_of_mem h]

theorem dom_of_maskMem_perm_mapped {m : Memory} {dom : BitVec 64 → Prop} {a : BitVec 64}
    (h : ((maskMem m dom).perm a).mapped = true) : dom a :=
  Classical.byContradiction fun hnot => by
    rw [maskMem_perm_of_not_mem hnot] at h
    cases h

theorem dom_of_maskMem_perm_r {m : Memory} {dom : BitVec 64 → Prop} {a : BitVec 64}
    (h : ((maskMem m dom).perm a).r = true) : dom a :=
  Classical.byContradiction fun hnot => by
    rw [maskMem_perm_of_not_mem hnot] at h
    cases h

theorem dom_of_maskMem_perm_w {m : Memory} {dom : BitVec 64 → Prop} {a : BitVec 64}
    (h : ((maskMem m dom).perm a).w = true) : dom a :=
  Classical.byContradiction fun hnot => by
    rw [maskMem_perm_of_not_mem hnot] at h
    cases h

theorem dom_of_maskMem_perm_x {m : Memory} {dom : BitVec 64 → Prop} {a : BitVec 64}
    (h : ((maskMem m dom).perm a).x = true) : dom a :=
  Classical.byContradiction fun hnot => by
    rw [maskMem_perm_of_not_mem hnot] at h
    cases h

theorem userVaMappedMem_maskMem {m : Memory} {dom : BitVec 64 → Prop}
    (hva : UserVaMappedMem m) : UserVaMappedMem (maskMem m dom) := by
  intro a hmap
  have hdom : dom a := dom_of_maskMem_perm_mapped hmap
  rw [maskMem_perm_of_mem hdom] at hmap
  exact hva a hmap

/-- Lift `GroundHeap.Matches` from `m` to `maskMem m dom` whenever `dom` covers every physical
    cell in `h`. -/
theorem groundHeap_matches_maskMem_of_dom {h : GroundHeap} {m : Memory} {dom : BitVec 64 → Prop}
    (hm : h.Matches m) (hdom : ∀ a c, h.phys a = some c → dom a) :
    h.Matches (maskMem m dom) := by
  refine ⟨fun a c hc => ?_, hm.2⟩
  have hda : dom a := hdom a c hc
  have hcell := hm.1 a c hc
  cases c with
  | rw b =>
    simpa only [maskMem_read8_of_mem hda, maskMem_perm_of_mem hda, maskMem_isLazyFree_of_mem hda]
      using hcell
  | ro b =>
    simpa only [maskMem_read8_of_mem hda, maskMem_perm_of_mem hda, maskMem_isLazyFree_of_mem hda]
      using hcell
  | protNone =>
    simpa only [maskMem_perm_of_mem hda, maskMem_isLazyFree_of_mem hda] using hcell
  | lazy =>
    simpa only [maskMem_perm_of_mem hda] using hcell

/-- Any physical cell of a `GroundHeap` matching `maskMem m dom` lies in `dom`. -/
theorem groundHeap_phys_dom_of_matches_maskMem {h : GroundHeap} {m : Memory} {dom : BitVec 64 → Prop}
    (hm : h.Matches (maskMem m dom)) {a : BitVec 64} {c : GroundCell}
    (hc : h.phys a = some c) : dom a := by
  have hcell := hm.1 a c hc
  cases c with
  | rw b =>
    exact dom_of_maskMem_perm_mapped (by rw [hcell.2.1]; rfl)
  | ro b =>
    exact dom_of_maskMem_perm_r hcell.2.1
  | protNone =>
    exact dom_of_maskMem_perm_mapped (by rw [hcell.1]; rfl)
  | lazy =>
    exact dom_of_maskMem_perm_mapped (by rw [hcell]; rfl)

/-- Project `GroundHeap.Matches` from `maskMem m dom` back to the full memory `m`. -/
theorem groundHeap_matches_of_maskMem {h : GroundHeap} {m : Memory} {dom : BitVec 64 → Prop}
    (hm : h.Matches (maskMem m dom)) : h.Matches m := by
  refine ⟨fun a c hc => ?_, hm.2⟩
  have hda : dom a := groundHeap_phys_dom_of_matches_maskMem hm hc
  have hcell := hm.1 a c hc
  cases c with
  | rw b =>
    simpa only [maskMem_read8_of_mem hda, maskMem_perm_of_mem hda, maskMem_isLazyFree_of_mem hda]
      using hcell
  | ro b =>
    simpa only [maskMem_read8_of_mem hda, maskMem_perm_of_mem hda, maskMem_isLazyFree_of_mem hda]
      using hcell
  | protNone =>
    simpa only [maskMem_perm_of_mem hda, maskMem_isLazyFree_of_mem hda] using hcell
  | lazy =>
    simpa only [maskMem_perm_of_mem hda] using hcell

private theorem bv64_add_one_add_ofNat (ea : BitVec 64) (k : Nat) :
    (ea + 1#64) + BitVec.ofNat 64 k = ea + BitVec.ofNat 64 (k + 1) := by
  apply BitVec.eq_of_toNat_eq
  simp only [BitVec.toNat_add, BitVec.toNat_ofNat]
  omega

private theorem allPerm_maskMem_imp {m : Memory} {dom : BitVec 64 → Prop}
    {p : Option Perm → Bool} (hp_none : p none = false) :
    ∀ (n : Nat) (ea : BitVec 64),
      (maskMem m dom).allPerm p ea n = true →
      (∀ k, k < n → dom (ea + BitVec.ofNat 64 k) ∧ p (m.perm (ea + BitVec.ofNat 64 k)) = true) ∧
      m.allPerm p ea n = true
  | 0, _, _ => ⟨fun _ hk => absurd hk (Nat.not_lt_zero _), rfl⟩
  | n + 1, ea, h => by
    simp only [Mem.allPerm, Bool.and_eq_true] at h
    have hdom0 : dom ea := Classical.byContradiction fun hnot => by
      rw [maskMem_perm_of_not_mem hnot, hp_none] at h
      exact Bool.noConfusion h.1
    have hp0 : p (m.perm ea) = true := by
      have h1 := h.1
      rwa [maskMem_perm_of_mem hdom0] at h1
    obtain ⟨hrec, hall⟩ := allPerm_maskMem_imp hp_none n (ea + 1#64) h.2
    refine ⟨fun k hk => ?_, by simp only [Mem.allPerm, hp0, hall, Bool.and_self]⟩
    cases k with
    | zero => simpa using And.intro hdom0 hp0
    | succ k' =>
      have hk' := hrec k' (Nat.lt_of_succ_lt_succ hk)
      rwa [bv64_add_one_add_ofNat] at hk'

private theorem allMetaReadable_of_maskMem_dom {m : Memory} {dom : BitVec 64 → Prop} :
    ∀ (n : Nat) (ea : BitVec 64),
      (∀ k, k < n → dom (ea + BitVec.ofNat 64 k)) →
      (maskMem m dom).allMetaReadable ea n = m.allMetaReadable ea n
  | 0, _, _ => rfl
  | n + 1, ea, hdom => by
    have h0 : dom ea := by simpa using hdom 0 (Nat.zero_lt_succ n)
    have hrest : ∀ k, k < n → dom ((ea + 1#64) + BitVec.ofNat 64 k) := by
      intro k hk
      rw [bv64_add_one_add_ofNat]
      exact hdom (k + 1) (Nat.succ_lt_succ hk)
    simp only [Mem.allMetaReadable, maskMem_metaReadable_of_mem h0,
      allMetaReadable_of_maskMem_dom n (ea + 1#64) hrest]

private theorem maskMem_canRead_elim {m : Memory} {dom : BitVec 64 → Prop}
    {ea : BitVec 64} {n : Nat}
    (hcr : (maskMem m dom).canRead ea n = true) :
    (∀ k, k < n → dom (ea + BitVec.ofNat 64 k)) ∧
    m.canRead ea n = true ∧
    (∀ k, k < n → (maskMem m dom).read8 (ea + BitVec.ofNat 64 k) = m.read8 (ea + BitVec.ofNat 64 k)) := by
  unfold Mem.canRead at hcr ⊢
  simp only [Bool.and_eq_true] at hcr ⊢
  obtain ⟨hdom_p, hall_p⟩ := allPerm_maskMem_imp (p := (·.r)) rfl n ea hcr.1
  have hdom : ∀ k, k < n → dom (ea + BitVec.ofNat 64 k) := fun k hk => (hdom_p k hk).1
  have hmr : m.allMetaReadable ea n = true := by
    rw [← allMetaReadable_of_maskMem_dom n ea hdom]
    exact hcr.2
  exact ⟨hdom, ⟨hall_p, hmr⟩, fun k hk => maskMem_read8_of_mem (hdom k hk)⟩

private theorem maskMem_canExec_elim {m : Memory} {dom : BitVec 64 → Prop}
    {ea : BitVec 64} {n : Nat}
    (hce : (maskMem m dom).canExec ea n = true) :
    (∀ k, k < n → dom (ea + BitVec.ofNat 64 k) ∧ (m.perm (ea + BitVec.ofNat 64 k)).x = true) ∧
    m.canExec ea n = true ∧
    (∀ k, k < n → (maskMem m dom).read8 (ea + BitVec.ofNat 64 k) = m.read8 (ea + BitVec.ofNat 64 k)) := by
  unfold Mem.canExec at hce ⊢
  obtain ⟨hdom_p, hall_p⟩ := allPerm_maskMem_imp (p := (·.x)) rfl n ea hce
  exact ⟨hdom_p, hall_p, fun k hk => maskMem_read8_of_mem (hdom_p k hk).1⟩

private theorem maskMem_canWrite_elim {m : Memory} {dom : BitVec 64 → Prop}
    {ea : BitVec 64} {n : Nat}
    (hcw : (maskMem m dom).canWrite ea n = true) :
    (∀ k, k < n → writableIn m dom (ea + BitVec.ofNat 64 k)) ∧
    m.canWrite ea n = true := by
  unfold Mem.canWrite at hcw ⊢
  obtain ⟨hdom_p, hall_p⟩ := allPerm_maskMem_imp (p := fun p => p.w && !p.x) rfl n ea hcw
  refine ⟨fun k hk => ?_, hall_p⟩
  obtain ⟨hd, hwx⟩ := hdom_p k hk
  simp only [Bool.and_eq_true, Bool.not_eq_true'] at hwx
  exact ⟨hd, hwx.1, hwx.2⟩

/-- Lift `NoSvcInMem` from `frozenDom` to `frozenDom ∪ preDom` when `preDom` has no executable bytes. -/
theorem noSvcInMem_maskMem_union {m : Memory} {frozenDom preDom : BitVec 64 → Prop}
    (hns : NoSvcInMem (maskMem m frozenDom))
    (hpre_nx : ∀ a, preDom a → (m.perm a).x = false) :
    NoSvcInMem (maskMem m (fun a => frozenDom a ∨ preDom a)) := by
  intro pc halign hce
  obtain ⟨hdom_x, _, hr8⟩ := maskMem_canExec_elim hce
  have hfrz : ∀ k, k < 4 → frozenDom (pc + BitVec.ofNat 64 k) := by
    intro k hk
    obtain ⟨hd, hx⟩ := hdom_x k hk
    rcases hd with hf | hp
    · exact hf
    · rw [hpre_nx _ hp] at hx; cases hx
  have hce_frz : (maskMem m frozenDom).canExec pc 4 = true := by
    have h0 := hdom_x 0 (by decide)
    have h1 := hdom_x 1 (by decide)
    have h2 := hdom_x 2 (by decide)
    have h3 := hdom_x 3 (by decide)
    have hf0 : frozenDom pc := by simpa using hfrz 0 (by decide)
    have hf1 : frozenDom (pc + 1#64) := hfrz 1 (by decide)
    have hf2 : frozenDom (pc + 1#64 + 1#64) := by
      simpa [BitVec.add_assoc] using hfrz 2 (by decide)
    have hf3 : frozenDom (pc + 1#64 + 1#64 + 1#64) := by
      simpa [BitVec.add_assoc] using hfrz 3 (by decide)
    have hx0 : (m.perm pc).x = true := by simpa using h0.2
    have hx1 : (m.perm (pc + 1#64)).x = true := h1.2
    have hx2 : (m.perm (pc + 1#64 + 1#64)).x = true := by simpa [BitVec.add_assoc] using h2.2
    have hx3 : (m.perm (pc + 1#64 + 1#64 + 1#64)).x = true := by simpa [BitVec.add_assoc] using h3.2
    simp only [Mem.canExec, Mem.allPerm, maskMem_perm_of_mem hf0, maskMem_perm_of_mem hf1,
      maskMem_perm_of_mem hf2, maskMem_perm_of_mem hf3, hx0, hx1, hx2, hx3, Bool.and_self]
  have hr32 : (maskMem m (fun a => frozenDom a ∨ preDom a)).read32 pc =
      (maskMem m frozenDom).read32 pc := by
    simp only [Mem.read32,
      hr8 0 (by decide), hr8 1 (by decide), hr8 2 (by decide), hr8 3 (by decide),
      maskMem_read8_of_mem (hfrz 0 (by decide)), maskMem_read8_of_mem (hfrz 1 (by decide)),
      maskMem_read8_of_mem (hfrz 2 (by decide)), maskMem_read8_of_mem (hfrz 3 (by decide))]
  rw [hr32]
  exact hns pc halign hce_frz

/-- Convenience rule to prove `NoSvcInMem (maskMem m frozenDom)` directly from `m` on `frozenDom`. -/
theorem noSvcInMem_maskMem_of_frozen {m : Memory} {frozenDom : BitVec 64 → Prop}
    (h : ∀ pc : BitVec 64,
      pc.toNat % 4 = 0 →
      (∀ k, k < 4 → frozenDom (pc + BitVec.ofNat 64 k)) →
      m.canExec pc 4 = true →
      Arm64.decode (m.read32 pc) ≠ some (.system false 0#16)) :
    NoSvcInMem (maskMem m frozenDom) := by
  intro pc halign hce
  obtain ⟨hdom_x, hce_m, hr8⟩ := maskMem_canExec_elim hce
  have hr32 : (maskMem m frozenDom).read32 pc = m.read32 pc := by
    simp only [Mem.read32,
      hr8 0 (by decide), hr8 1 (by decide), hr8 2 (by decide), hr8 3 (by decide)]
  rw [hr32]
  exact h pc halign (fun k hk => (hdom_x k hk).1) hce_m

private theorem fetchMem_some_parts {prog : Program} {m : Memory} {pc : BitVec 64} {inst : Instr}
    (hfetch : prog.fetchMem m pc = some inst) :
    pc.toNat % 4 = 0 ∧ m.canExec pc 4 = true ∧ Arm64.decode (m.read32 pc) = some inst := by
  unfold CpuProgram.fetchMem at hfetch
  by_cases ha : pc.toNat % 4 ≠ 0
  · simp [ha] at hfetch
  · have ha' : pc.toNat % 4 = 0 := Classical.not_not.mp ha
    simp only [ha', ne_eq, not_true_eq_false, ↓reduceIte] at hfetch
    cases hce : m.canExec pc 4 with
    | false => simp [hce] at hfetch
    | true =>
      simp only [hce, Bool.not_true, Bool.false_eq_true, ↓reduceIte] at hfetch
      exact ⟨ha', rfl, hfetch⟩

private theorem fetchMem_of_maskMem {prog : Program} {m : Memory} {dom : BitVec 64 → Prop}
    {pc : BitVec 64} {inst : Instr}
    (hfetch : prog.fetchMem (maskMem m dom) pc = some inst) :
    prog.fetchMem m pc = some inst := by
  obtain ⟨halign, hce_sub, hdec_sub⟩ := fetchMem_some_parts hfetch
  obtain ⟨_, hce_real, hr8⟩ := maskMem_canExec_elim hce_sub
  have hr32 : (maskMem m dom).read32 pc = m.read32 pc := by
    simp only [Mem.read32,
      hr8 0 (by decide), hr8 1 (by decide), hr8 2 (by decide), hr8 3 (by decide)]
  unfold CpuProgram.fetchMem
  simp only [halign, ne_eq, not_true_eq_false, ↓reduceIte, hce_real, Bool.not_true,
    Bool.false_eq_true, ← hr32, hdec_sub]

/-! ## 2. Masked Read/Write Commutation & Frame Invariants -/

/-- Postcondition relation between initial real state `s0`, final real state `sf`, and final masked
    substate `sf_sub` across pure non-syscall execution over `keepDom` with writable subset
    `writableDom`. -/
structure MaskedPostRel (keepDom writableDom : BitVec 64 → Prop)
    (s0 sf sf_sub : State) : Prop where
  sub_eq : sf_sub = { sf with mem := maskMem sf.mem keepDom }
  os_eq : sf.os = s0.os
  excl_suffix : sf.exclFails <:+ s0.exclFails
  mem_outside : ∀ a, ¬ writableDom a → sf.mem.cells a = s0.mem.cells a
  mem_perm : ∀ a, sf.mem.perm a = s0.mem.perm a
  mem_anon : ∀ a, sf.mem.isAnon a = s0.mem.isAnon a
  mem_nlf : ∀ a, s0.mem.isLazyFree a = false → sf.mem.isLazyFree a = false

namespace MaskedPostRel

theorem fs_eq {k w s0 sf sf_sub} (h : MaskedPostRel k w s0 sf sf_sub) : sf.fs = s0.fs :=
  congrArg LinuxOsState.fs h.os_eq

theorem trace_eq {k w s0 sf sf_sub} (h : MaskedPostRel k w s0 sf sf_sub) : sf.trace = s0.trace :=
  congrArg LinuxOsState.trace h.os_eq

theorem brk_eq {k w s0 sf sf_sub} (h : MaskedPostRel k w s0 sf sf_sub) : sf.brk = s0.brk :=
  congrArg LinuxOsState.brk h.os_eq

theorem brkStart_eq {k w s0 sf sf_sub} (h : MaskedPostRel k w s0 sf sf_sub) :
    sf.brkStart = s0.brkStart :=
  congrArg LinuxOsState.brkStart h.os_eq

theorem physMemAvail_eq {k w s0 sf sf_sub} (h : MaskedPostRel k w s0 sf sf_sub) :
    sf.physMemAvail = s0.physMemAvail :=
  congrArg LinuxOsState.physMemAvail h.os_eq

theorem sigActions_eq {k w s0 sf sf_sub} (h : MaskedPostRel k w s0 sf sf_sub) :
    sf.sigActions = s0.sigActions :=
  congrArg LinuxOsState.sigActions h.os_eq

theorem sigAltStack_eq {k w s0 sf sf_sub} (h : MaskedPostRel k w s0 sf sf_sub) :
    sf.sigAltStack = s0.sigAltStack :=
  congrArg LinuxOsState.sigAltStack h.os_eq

theorem sigMask_eq {k w s0 sf sf_sub} (h : MaskedPostRel k w s0 sf sf_sub) :
    sf.sigMask = s0.sigMask :=
  congrArg LinuxOsState.sigMask h.os_eq

theorem sigPending_eq {k w s0 sf sf_sub} (h : MaskedPostRel k w s0 sf sf_sub) :
    sf.sigPending = s0.sigPending :=
  congrArg LinuxOsState.sigPending h.os_eq

theorem regs_eq {k w s0 sf sf_sub} (h : MaskedPostRel k w s0 sf sf_sub) : sf.regs = sf_sub.regs := by
  rw [h.sub_eq]

theorem vregs_eq {k w s0 sf sf_sub} (h : MaskedPostRel k w s0 sf sf_sub) :
    sf.vregs = sf_sub.vregs := by
  rw [h.sub_eq]

theorem sp_eq {k w s0 sf sf_sub} (h : MaskedPostRel k w s0 sf sf_sub) : sf.sp = sf_sub.sp := by
  rw [h.sub_eq]

theorem pc_eq {k w s0 sf sf_sub} (h : MaskedPostRel k w s0 sf sf_sub) : sf.pc = sf_sub.pc := by
  rw [h.sub_eq]

theorem pstate_eq {k w s0 sf sf_sub} (h : MaskedPostRel k w s0 sf sf_sub) :
    sf.pstate = sf_sub.pstate := by
  rw [h.sub_eq]

theorem fpsr_eq {k w s0 sf sf_sub} (h : MaskedPostRel k w s0 sf sf_sub) : sf.fpsr = sf_sub.fpsr := by
  rw [h.sub_eq]

theorem dit_eq {k w s0 sf sf_sub} (h : MaskedPostRel k w s0 sf sf_sub) : sf.dit = sf_sub.dit := by
  rw [h.sub_eq]

theorem tpidrEl0_eq_sub {k w s0 sf sf_sub} (h : MaskedPostRel k w s0 sf sf_sub) :
    sf.tpidrEl0 = sf_sub.tpidrEl0 := by
  rw [h.sub_eq]

theorem exclFails_eq_sub {k w s0 sf sf_sub} (h : MaskedPostRel k w s0 sf sf_sub) :
    sf.exclFails = sf_sub.exclFails := by
  rw [h.sub_eq]

theorem exclFails_eq_of_nil {k w s0 sf sf_sub} (h : MaskedPostRel k w s0 sf sf_sub)
    (hnil : s0.exclFails = []) : sf.exclFails = s0.exclFails := by
  have hsuf := h.excl_suffix
  rw [hnil] at hsuf ⊢
  rcases hsuf with ⟨pre, hpre⟩
  cases pre with
  | nil => exact hpre
  | cons _ _ => cases hpre

theorem status_eq {k w s0 sf sf_sub} (h : MaskedPostRel k w s0 sf sf_sub) :
    sf.status = sf_sub.status := by
  rw [h.sub_eq]

theorem machineRegs_eq {k w s0 sf sf_sub} (h : MaskedPostRel k w s0 sf sf_sub) :
    MachineRegs.ofState sf = MachineRegs.ofState sf_sub := by
  rw [h.sub_eq]; rfl

theorem mem_cells_in {k w s0 sf sf_sub} (h : MaskedPostRel k w s0 sf sf_sub)
    {a : BitVec 64} (ha : k a) : sf.mem.cells a = sf_sub.mem.cells a := by
  rw [h.sub_eq]
  exact (maskMem_cells_of_mem ha).symm

theorem mem_read8_in {k w s0 sf sf_sub} (h : MaskedPostRel k w s0 sf sf_sub)
    {a : BitVec 64} (ha : k a) : sf.mem.read8 a = sf_sub.mem.read8 a := by
  rw [h.sub_eq]
  exact (maskMem_read8_of_mem ha).symm

theorem vmMeta_eq_of_not_lazyFree {k w s0 sf sf_sub} (h : MaskedPostRel k w s0 sf sf_sub)
    {a : BitVec 64} (hnlf : s0.mem.isLazyFree a = false) :
    sf.mem.vmMeta a = s0.mem.vmMeta a := by
  have hperm := h.mem_perm a
  have hanon := h.mem_anon a
  have hnlf' := h.mem_nlf a hnlf
  simp only [Mem.vmMeta, Mem.perm, Mem.isAnon, Mem.isLazyFree] at hperm hanon hnlf hnlf' ⊢
  cases hc0 : s0.mem.cells a <;> cases hcf : sf.mem.cells a
  · rfl
  · rename_i cb; rcases cb with ⟨_ | ⟨_, _⟩, _⟩ <;> simp [hc0, hcf] at hperm ⊢
  · rename_i cb; rcases cb with ⟨_ | ⟨_, _⟩, _⟩ <;> simp [hc0, hcf] at hperm ⊢
  · rename_i cb0 cbf
    rcases cb0 with ⟨_ | ⟨p0, v0⟩, b0⟩ <;> rcases cbf with ⟨_ | ⟨pf, vf⟩, bf⟩ <;>
      simp [hc0, hcf] at hperm hanon hnlf hnlf' ⊢
    rcases v0 with ⟨lf0, an0⟩
    rcases vf with ⟨lff, anf⟩
    simp at hanon hnlf hnlf'
    subst hanon; rw [hnlf, hnlf']

theorem userVaMapped {k w s0 sf sf_sub} (h : MaskedPostRel k w s0 sf sf_sub)
    (hva : UserVaMappedMem s0.mem) : UserVaMappedMem sf.mem := by
  intro a hm
  rw [h.mem_perm a] at hm
  exact hva a hm

theorem sigStateInv {k w s0 sf sf_sub} (h : MaskedPostRel k w s0 sf sf_sub)
    (hsig : SigStateInvState s0) : SigStateInvState sf := by
  unfold SigStateInvState at hsig ⊢
  rwa [h.sigPending_eq, h.sigMask_eq]

theorem keepsFrozen {k w s0 sf sf_sub} (h : MaskedPostRel k w s0 sf sf_sub)
    (hw_not_frozen : ∀ a, w a → (s0.mem.perm a).frozen = false) :
    s0.mem.KeepsFrozen sf.mem := by
  intro a hfrz
  have hnw : ¬ w a := by
    intro hwa
    have hf := hw_not_frozen a hwa
    unfold Mem.Frozen at hfrz
    rw [hf] at hfrz
    cases hfrz
  have hcell := h.mem_outside a hnw
  exact ⟨by simp [Mem.read8, hcell], by simp [Mem.perm, hcell], by simp [Mem.vmMeta, hcell]⟩

theorem mono_writable {k w1 w2 s0 sf sf_sub}
    (hw : ∀ a, w1 a → w2 a) (h : MaskedPostRel k w1 s0 sf sf_sub) :
    MaskedPostRel k w2 s0 sf sf_sub where
  sub_eq := h.sub_eq
  os_eq := h.os_eq
  excl_suffix := h.excl_suffix
  mem_outside a hnw2 := h.mem_outside a (fun hw1 => hnw2 (hw a hw1))
  mem_perm := h.mem_perm
  mem_anon := h.mem_anon
  mem_nlf := h.mem_nlf

end MaskedPostRel

private theorem maskedPostRel_refl (keepDom : BitVec 64 → Prop) (s : State) :
    MaskedPostRel keepDom (writableIn s.mem keepDom) s s { s with mem := maskMem s.mem keepDom } where
  sub_eq := rfl
  os_eq := rfl
  excl_suffix := List.suffix_refl _
  mem_outside _ _ := rfl
  mem_perm _ := rfl
  mem_anon _ := rfl
  mem_nlf _ h := h

private theorem maskedPostRel_trans {keepDom : BitVec 64 → Prop} {s0 s1 s1_sub s2 s2_sub : State}
    (h1 : MaskedPostRel keepDom (writableIn s0.mem keepDom) s0 s1 s1_sub)
    (h2 : MaskedPostRel keepDom (writableIn s1.mem keepDom) s1 s2 s2_sub) :
    MaskedPostRel keepDom (writableIn s0.mem keepDom) s0 s2 s2_sub where
  sub_eq := h2.sub_eq
  os_eq := h2.os_eq.trans h1.os_eq
  excl_suffix := h2.excl_suffix.trans h1.excl_suffix
  mem_outside a hnw0 := by
    have hnw1 : ¬ writableIn s1.mem keepDom a := by
      unfold writableIn at hnw0 ⊢
      rwa [h1.mem_perm a]
    exact (h2.mem_outside a hnw1).trans (h1.mem_outside a hnw0)
  mem_perm a := (h2.mem_perm a).trans (h1.mem_perm a)
  mem_anon a := (h2.mem_anon a).trans (h1.mem_anon a)
  mem_nlf a h := h2.mem_nlf a (h1.mem_nlf a h)

private theorem noSvcInMem_of_maskedPostRel {keepDom : BitVec 64 → Prop} {s0 s1 s1_sub : State}
    (hns0 : NoSvcInMem (maskMem s0.mem keepDom))
    (hrel : MaskedPostRel keepDom (writableIn s0.mem keepDom) s0 s1 s1_sub) :
    NoSvcInMem (maskMem s1.mem keepDom) := by
  intro pc halign hce1
  obtain ⟨hdom_x1, _, hr8_1⟩ := maskMem_canExec_elim hce1
  have hcell_eq : ∀ k, k < 4 → s1.mem.cells (pc + BitVec.ofNat 64 k) = s0.mem.cells (pc + BitVec.ofNat 64 k) := by
    intro k hk
    have hx1 : (s1.mem.perm (pc + BitVec.ofNat 64 k)).x = true := (hdom_x1 k hk).2
    have hx0 : (s0.mem.perm (pc + BitVec.ofNat 64 k)).x = true := by
      rwa [hrel.mem_perm] at hx1
    exact hrel.mem_outside _ (fun hw => by rw [hw.2.2] at hx0; cases hx0)
  have hce0 : (maskMem s0.mem keepDom).canExec pc 4 = true := by
    have hd0 : keepDom pc := by simpa using (hdom_x1 0 (by decide)).1
    have hd1 : keepDom (pc + 1#64) := (hdom_x1 1 (by decide)).1
    have hd2 : keepDom (pc + 1#64 + 1#64) := by simpa [BitVec.add_assoc] using (hdom_x1 2 (by decide)).1
    have hd3 : keepDom (pc + 1#64 + 1#64 + 1#64) := by simpa [BitVec.add_assoc] using (hdom_x1 3 (by decide)).1
    have hx0 : (s0.mem.perm pc).x = true := by
      simpa [hrel.mem_perm] using (hdom_x1 0 (by decide)).2
    have hx1 : (s0.mem.perm (pc + 1#64)).x = true := by
      simpa [hrel.mem_perm] using (hdom_x1 1 (by decide)).2
    have hx2 : (s0.mem.perm (pc + 1#64 + 1#64)).x = true := by
      simpa [BitVec.add_assoc, hrel.mem_perm] using (hdom_x1 2 (by decide)).2
    have hx3 : (s0.mem.perm (pc + 1#64 + 1#64 + 1#64)).x = true := by
      simpa [BitVec.add_assoc, hrel.mem_perm] using (hdom_x1 3 (by decide)).2
    simp only [Mem.canExec, Mem.allPerm, maskMem_perm_of_mem hd0, maskMem_perm_of_mem hd1,
      maskMem_perm_of_mem hd2, maskMem_perm_of_mem hd3, hx0, hx1, hx2, hx3, Bool.and_self]
  have hr32 : (maskMem s1.mem keepDom).read32 pc = (maskMem s0.mem keepDom).read32 pc := by
    have hrk : ∀ k, k < 4 →
        (maskMem s1.mem keepDom).read8 (pc + BitVec.ofNat 64 k) =
        (maskMem s0.mem keepDom).read8 (pc + BitVec.ofNat 64 k) := by
      intro k hk
      rw [hr8_1 k hk, maskMem_read8_of_mem (hdom_x1 k hk).1]
      simp only [Mem.read8, hcell_eq k hk]
    simp only [Mem.read32, hrk 0 (by decide), hrk 1 (by decide), hrk 2 (by decide), hrk 3 (by decide)]
  rw [hr32]
  exact hns0 pc halign hce0

/-! ### Memory Write Preservation Lemmas -/

private structure MemWriteRel (keepDom : BitVec 64 → Prop) (m0 m m_sub : Memory) : Prop where
  sub_eq : m_sub = maskMem m keepDom
  outside : ∀ a, ¬ writableIn m0 keepDom a → m.cells a = m0.cells a
  perm : ∀ a, m.perm a = m0.perm a
  anon : ∀ a, m.isAnon a = m0.isAnon a
  nlf : ∀ a, m0.isLazyFree a = false → m.isLazyFree a = false

private theorem memWriteRel_refl (keepDom : BitVec 64 → Prop) (m : Memory) :
    MemWriteRel keepDom m m (maskMem m keepDom) where
  sub_eq := rfl
  outside _ _ := rfl
  perm _ := rfl
  anon _ := rfl
  nlf _ h := h

private theorem memWriteRel_write8 {keepDom : BitVec 64 → Prop} {m0 m m_sub : Memory}
    {ea : BitVec 64} (val : BitVec 8)
    (hm : MemWriteRel keepDom m0 m m_sub)
    (hw : writableIn m0 keepDom ea) :
    MemWriteRel keepDom m0 (m.write8 ea val) (m_sub.write8 ea val) where
  sub_eq := by
    rw [hm.sub_eq]
    apply Mem.ext; funext a
    by_cases ha : a = ea
    · subst ha
      simp only [Mem.write8, ↓reduceIte, maskMem_cells_of_mem hw.1]
    · by_cases hd : keepDom a
      · simp only [Mem.write8, ha, ↓reduceIte, maskMem_cells_of_mem hd]
      · simp only [Mem.write8, ha, ↓reduceIte, maskMem_cells_of_not_mem hd]
  outside a hnw := by
    have hne : a ≠ ea := fun heq => hnw (heq ▸ hw)
    simp only [Mem.write8, hne, ↓reduceIte]
    exact hm.outside a hnw
  perm a := by
    by_cases ha : a = ea
    · subst ha
      have hp0 := hm.perm a
      simp only [Mem.perm, Mem.write8, ↓reduceIte] at hp0 ⊢
      cases hc : m.cells a with
      | none => rw [hc] at hp0; exact hp0
      | some cb => rcases cb with ⟨_ | ⟨_, _⟩, _⟩ <;> rwa [hc] at hp0
    · simp only [Mem.perm, Mem.write8, ha, ↓reduceIte]
      exact hm.perm a
  anon a := by
    by_cases ha : a = ea
    · subst ha
      have ha0 := hm.anon a
      simp only [Mem.isAnon, Mem.write8, ↓reduceIte] at ha0 ⊢
      cases hc : m.cells a with
      | none => rw [hc] at ha0; exact ha0
      | some cb =>
        rcases cb with ⟨_ | ⟨_, v⟩, _⟩
        · rwa [hc] at ha0
        · rw [hc] at ha0; exact ha0
    · simp only [Mem.isAnon, Mem.write8, ha, ↓reduceIte]
      exact hm.anon a
  nlf a hnlf0 := by
    by_cases ha : a = ea
    · subst ha
      simp only [Mem.isLazyFree, Mem.write8, ↓reduceIte]
      cases m.cells a with
      | none => rfl
      | some cb => rcases cb with ⟨_ | ⟨_, _⟩, _⟩ <;> rfl
    · simp only [Mem.isLazyFree, Mem.write8, ha, ↓reduceIte]
      exact hm.nlf a hnlf0

private theorem memWriteRel_write16 {keepDom : BitVec 64 → Prop} {m0 m m_sub : Memory}
    {ea : BitVec 64} (val : BitVec 16)
    (hm : MemWriteRel keepDom m0 m m_sub)
    (hcw : (maskMem m0 keepDom).canWrite ea 2 = true) :
    MemWriteRel keepDom m0 (m.write16 ea val) (m_sub.write16 ea val) := by
  have hw := (maskMem_canWrite_elim hcw).1
  unfold Mem.write16
  exact memWriteRel_write8 _ (memWriteRel_write8 _ hm (hw 0 (by decide))) (hw 1 (by decide))

private theorem memWriteRel_write32 {keepDom : BitVec 64 → Prop} {m0 m m_sub : Memory}
    {ea : BitVec 64} (val : BitVec 32)
    (hm : MemWriteRel keepDom m0 m m_sub)
    (hcw : (maskMem m0 keepDom).canWrite ea 4 = true) :
    MemWriteRel keepDom m0 (m.write32 ea val) (m_sub.write32 ea val) := by
  have hw := (maskMem_canWrite_elim hcw).1
  unfold Mem.write32
  exact memWriteRel_write8 _
    (memWriteRel_write8 _
      (memWriteRel_write8 _
        (memWriteRel_write8 _ hm (hw 0 (by decide)))
        (hw 1 (by decide)))
      (hw 2 (by decide)))
    (hw 3 (by decide))

private theorem memWriteRel_write64 {keepDom : BitVec 64 → Prop} {m0 m m_sub : Memory}
    {ea : BitVec 64} (val : BitVec 64)
    (hm : MemWriteRel keepDom m0 m m_sub)
    (hcw : (maskMem m0 keepDom).canWrite ea 8 = true) :
    MemWriteRel keepDom m0 (m.write64 ea val) (m_sub.write64 ea val) := by
  have hw := (maskMem_canWrite_elim hcw).1
  unfold Mem.write64
  exact memWriteRel_write8 _ (memWriteRel_write8 _ (memWriteRel_write8 _
    (memWriteRel_write8 _ (memWriteRel_write8 _ (memWriteRel_write8 _
      (memWriteRel_write8 _ (memWriteRel_write8 _ hm (hw 0 (by decide)))
        (hw 1 (by decide))) (hw 2 (by decide))) (hw 3 (by decide)))
      (hw 4 (by decide))) (hw 5 (by decide))) (hw 6 (by decide))) (hw 7 (by decide))

private theorem allPerm_split {m : Memory} {p : Option Perm → Bool} :
    ∀ (a b : Nat) (ea : BitVec 64),
      m.allPerm p ea (a + b) = true →
      m.allPerm p ea a = true ∧ m.allPerm p (ea + BitVec.ofNat 64 a) b = true
  | 0, _, _, h => ⟨rfl, by simpa using h⟩
  | a + 1, b, ea, h => by
    rw [Nat.succ_add] at h
    simp only [Mem.allPerm, Bool.and_eq_true] at h ⊢
    obtain ⟨ha, hb⟩ := allPerm_split a b (ea + 1#64) h.2
    refine ⟨⟨h.1, ha⟩, ?_⟩
    rwa [bv64_add_one_add_ofNat] at hb

private theorem canWrite_split {m : Memory} {ea : BitVec 64} {a b : Nat}
    (hcw : m.canWrite ea (a + b) = true) :
    m.canWrite ea a = true ∧ m.canWrite (ea + BitVec.ofNat 64 a) b = true :=
  allPerm_split a b ea hcw

private theorem canWrite_two_mul {m : Memory} {ea : BitVec 64} {n : Nat}
    (hcw : m.canWrite ea (2 * n) = true) :
    m.canWrite ea n = true ∧ m.canWrite (ea + BitVec.ofNat 64 n) n = true := by
  rw [Nat.two_mul] at hcw
  exact canWrite_split hcw

private theorem allMetaReadable_split {m : Memory} :
    ∀ (a b : Nat) (ea : BitVec 64),
      m.allMetaReadable ea (a + b) = true →
      m.allMetaReadable ea a = true ∧ m.allMetaReadable (ea + BitVec.ofNat 64 a) b = true
  | 0, _, _, h => ⟨rfl, by simpa using h⟩
  | a + 1, b, ea, h => by
    rw [Nat.succ_add] at h
    simp only [Mem.allMetaReadable, Bool.and_eq_true] at h ⊢
    obtain ⟨ha, hb⟩ := allMetaReadable_split a b (ea + 1#64) h.2
    refine ⟨⟨h.1, ha⟩, ?_⟩
    rwa [bv64_add_one_add_ofNat] at hb

private theorem canRead_split {m : Memory} {ea : BitVec 64} {a b : Nat}
    (hcr : m.canRead ea (a + b) = true) :
    m.canRead ea a = true ∧ m.canRead (ea + BitVec.ofNat 64 a) b = true := by
  unfold Mem.canRead at hcr ⊢
  simp only [Bool.and_eq_true] at hcr ⊢
  obtain ⟨hp1, hp2⟩ := allPerm_split a b ea hcr.1
  obtain ⟨hm1, hm2⟩ := allMetaReadable_split a b ea hcr.2
  exact ⟨⟨hp1, hm1⟩, ⟨hp2, hm2⟩⟩

private theorem canRead_two_mul {m : Memory} {ea : BitVec 64} {n : Nat}
    (hcr : m.canRead ea (2 * n) = true) :
    m.canRead ea n = true ∧ m.canRead (ea + BitVec.ofNat 64 n) n = true := by
  rw [Nat.two_mul] at hcr
  exact canRead_split hcr

private theorem memWriteRel_write128 {keepDom : BitVec 64 → Prop} {m0 m m_sub : Memory}
    {ea : BitVec 64} (val : BitVec 128)
    (hm : MemWriteRel keepDom m0 m m_sub)
    (hcw : (maskMem m0 keepDom).canWrite ea 16 = true) :
    MemWriteRel keepDom m0 (m.write128 ea val) (m_sub.write128 ea val) := by
  obtain ⟨h1, h2⟩ := canWrite_split (a := 8) (b := 8) hcw
  unfold Mem.write128
  exact memWriteRel_write64 _ (memWriteRel_write64 _ hm h1) h2

private theorem memWriteRel_writeSized {keepDom : BitVec 64 → Prop} {m0 m m_sub : Memory}
    {sz : MemWidth} {ea : BitVec 64} (val : BitVec 64)
    (hm : MemWriteRel keepDom m0 m m_sub)
    (hcw : (maskMem m0 keepDom).canWrite ea sz.bytes = true) :
    MemWriteRel keepDom m0 (m.writeSized sz ea val) (m_sub.writeSized sz ea val) := by
  cases sz with
  | B8 => exact memWriteRel_write8 _ hm (by simpa using (maskMem_canWrite_elim hcw).1 0 (by decide))
  | H16 => exact memWriteRel_write16 _ hm hcw
  | W32 => exact memWriteRel_write32 _ hm hcw
  | X64 => exact memWriteRel_write64 _ hm hcw

private theorem memWriteRel_writeSimdSized {keepDom : BitVec 64 → Prop} {m0 m m_sub : Memory}
    {sz : SimdMemSize} {ea : BitVec 64} (val : BitVec 128)
    (hm : MemWriteRel keepDom m0 m m_sub)
    (hcw : (maskMem m0 keepDom).canWrite ea sz.bytes = true) :
    MemWriteRel keepDom m0 (m.writeSimdSized sz ea val) (m_sub.writeSimdSized sz ea val) := by
  cases sz with
  | B8 => exact memWriteRel_write8 _ hm (by simpa using (maskMem_canWrite_elim hcw).1 0 (by decide))
  | H16 => exact memWriteRel_write16 _ hm hcw
  | S32 => exact memWriteRel_write32 _ hm hcw
  | D64 => exact memWriteRel_write64 _ hm hcw
  | Q128 => exact memWriteRel_write128 _ hm hcw

private theorem memWriteRel_simdStoreRegs {keepDom : BitVec 64 → Prop} {m0 : Memory}
    (sz : SimdMemSize) (rd : BitVec 5 → BitVec 128) :
    ∀ (k : Nat) (vt : BitVec 5) (ea : BitVec 64) {m m_sub : Memory},
      MemWriteRel keepDom m0 m m_sub →
      (maskMem m0 keepDom).canWrite ea (k * sz.bytes) = true →
      MemWriteRel keepDom m0 (simdStoreRegs sz rd k vt ea m) (simdStoreRegs sz rd k vt ea m_sub)
  | 0, _, _, _, _, hm, _ => hm
  | k + 1, vt, ea, _, _, hm, hcw => by
    rw [Nat.succ_mul, Nat.add_comm] at hcw
    obtain ⟨hcw1, hcw_rest⟩ := canWrite_split hcw
    exact memWriteRel_simdStoreRegs sz rd k (vt + 1#5) (ea + BitVec.ofNat 64 sz.bytes)
      (memWriteRel_writeSimdSized _ hm hcw1) hcw_rest

/-! ### Masked Read Agreement Lemmas -/

private theorem read16_eq_of_maskMem_canRead {m : Memory} {dom : BitVec 64 → Prop} {ea : BitVec 64}
    (hcr : (maskMem m dom).canRead ea 2 = true) :
    (maskMem m dom).read16 ea = m.read16 ea := by
  have hr := (maskMem_canRead_elim hcr).2.2
  simp only [Mem.read16, hr 0 (by decide), hr 1 (by decide)]

private theorem read32_eq_of_maskMem_canRead {m : Memory} {dom : BitVec 64 → Prop} {ea : BitVec 64}
    (hcr : (maskMem m dom).canRead ea 4 = true) :
    (maskMem m dom).read32 ea = m.read32 ea := by
  have hr := (maskMem_canRead_elim hcr).2.2
  simp only [Mem.read32, hr 0 (by decide), hr 1 (by decide), hr 2 (by decide), hr 3 (by decide)]

private theorem read64_eq_of_maskMem_canRead {m : Memory} {dom : BitVec 64 → Prop} {ea : BitVec 64}
    (hcr : (maskMem m dom).canRead ea 8 = true) :
    (maskMem m dom).read64 ea = m.read64 ea := by
  have hr := (maskMem_canRead_elim hcr).2.2
  simp only [Mem.read64,
    hr 0 (by decide), hr 1 (by decide), hr 2 (by decide), hr 3 (by decide),
    hr 4 (by decide), hr 5 (by decide), hr 6 (by decide), hr 7 (by decide)]

private theorem read128_eq_of_maskMem_canRead {m : Memory} {dom : BitVec 64 → Prop} {ea : BitVec 64}
    (hcr : (maskMem m dom).canRead ea 16 = true) :
    (maskMem m dom).read128 ea = m.read128 ea := by
  obtain ⟨h1, h2⟩ := canRead_split (a := 8) (b := 8) hcr
  simp only [Mem.read128, read64_eq_of_maskMem_canRead h1, read64_eq_of_maskMem_canRead h2]

private theorem readSized_eq_of_maskMem_canRead {m : Memory} {dom : BitVec 64 → Prop}
    {sz : MemWidth} {signed : Bool} {ea : BitVec 64}
    (hcr : (maskMem m dom).canRead ea sz.bytes = true) :
    (maskMem m dom).readSized sz signed ea = m.readSized sz signed ea := by
  cases sz with
  | B8 =>
    have hr := (maskMem_canRead_elim hcr).2.2 0 (by decide)
    simp only [Mem.readSized, show ea + BitVec.ofNat 64 0 = ea by simp] at hr ⊢
    rw [hr]
  | H16 => simp only [Mem.readSized, read16_eq_of_maskMem_canRead hcr]
  | W32 => simp only [Mem.readSized, read32_eq_of_maskMem_canRead hcr]
  | X64 => simp only [Mem.readSized, read64_eq_of_maskMem_canRead hcr]

private theorem readSimdSized_eq_of_maskMem_canRead {m : Memory} {dom : BitVec 64 → Prop}
    {sz : SimdMemSize} {ea : BitVec 64}
    (hcr : (maskMem m dom).canRead ea sz.bytes = true) :
    (maskMem m dom).readSimdSized sz ea = m.readSimdSized sz ea := by
  cases sz with
  | B8 =>
    have hr := (maskMem_canRead_elim hcr).2.2 0 (by decide)
    simp only [Mem.readSimdSized, show ea + BitVec.ofNat 64 0 = ea by simp] at hr ⊢
    rw [hr]
  | H16 => simp only [Mem.readSimdSized, read16_eq_of_maskMem_canRead hcr]
  | S32 => simp only [Mem.readSimdSized, read32_eq_of_maskMem_canRead hcr]
  | D64 => simp only [Mem.readSimdSized, read64_eq_of_maskMem_canRead hcr]
  | Q128 => simp only [Mem.readSimdSized, read128_eq_of_maskMem_canRead hcr]

/-! ## 3. Single-Step Masked Execution Simulation (`execInstPure_masked_step`) -/

private abbrev StepRel (keepDom : BitVec 64 → Prop) (s s' s_sub' : State) : Prop :=
  MaskedPostRel keepDom (writableIn s.mem keepDom) s s' s_sub'

private theorem stepRel_refl (keepDom : BitVec 64 → Prop) (s : State) :
    StepRel keepDom s s { s with mem := maskMem s.mem keepDom } :=
  maskedPostRel_refl keepDom s

private theorem stepRel_ite {keepDom : BitVec 64 → Prop} {s : State}
    {c : Prop} [Decidable c] {a b a' b' : State}
    (ht : c → StepRel keepDom s a a') (hf : ¬ c → StepRel keepDom s b b') :
    StepRel keepDom s (if c then a else b) (if c then a' else b') := by
  by_cases hc : c
  · simp only [hc, ↓reduceIte]; exact ht hc
  · simp only [hc, ↓reduceIte]; exact hf hc

private theorem stepRel_writeReg64 {keepDom : BitVec 64 → Prop} {s0 s s_sub : State}
    (r : Reg) (v : BitVec 64) (h : StepRel keepDom s0 s s_sub) :
    StepRel keepDom s0 (s.writeReg64 r v) (s_sub.writeReg64 r v) where
  sub_eq := by
    rw [h.sub_eq]
    cases r <;> rfl
  os_eq := h.os_eq
  excl_suffix := h.excl_suffix
  mem_outside := h.mem_outside
  mem_perm := h.mem_perm
  mem_anon := h.mem_anon
  mem_nlf := h.mem_nlf

private theorem stepRel_writeReg32 {keepDom : BitVec 64 → Prop} {s0 s s_sub : State}
    (r : Reg) (v : BitVec 32) (h : StepRel keepDom s0 s s_sub) :
    StepRel keepDom s0 (s.writeReg32 r v) (s_sub.writeReg32 r v) :=
  stepRel_writeReg64 r _ h

private theorem stepRel_writeReg {keepDom : BitVec 64 → Prop} {s0 s s_sub : State}
    (w : Width) (r : Reg) (v : BitVec 64) (h : StepRel keepDom s0 s s_sub) :
    StepRel keepDom s0 (s.writeReg w r v) (s_sub.writeReg w r v) := by
  cases w
  · exact stepRel_writeReg32 r _ h
  · exact stepRel_writeReg64 r v h

private theorem stepRel_writeVReg128 {keepDom : BitVec 64 → Prop} {s0 s s_sub : State}
    (i : BitVec 5) (v : BitVec 128) (h : StepRel keepDom s0 s s_sub) :
    StepRel keepDom s0 (s.writeVReg128 i v) (s_sub.writeVReg128 i v) where
  sub_eq := by rw [h.sub_eq]; rfl
  os_eq := h.os_eq
  excl_suffix := h.excl_suffix
  mem_outside := h.mem_outside
  mem_perm := h.mem_perm
  mem_anon := h.mem_anon
  mem_nlf := h.mem_nlf

private theorem stepRel_writeVReg64 {keepDom : BitVec 64 → Prop} {s0 s s_sub : State}
    (i : BitVec 5) (v : BitVec 64) (h : StepRel keepDom s0 s s_sub) :
    StepRel keepDom s0 (s.writeVReg64 i v) (s_sub.writeVReg64 i v) :=
  stepRel_writeVReg128 i _ h

private theorem stepRel_writeVReg32 {keepDom : BitVec 64 → Prop} {s0 s s_sub : State}
    (i : BitVec 5) (v : BitVec 32) (h : StepRel keepDom s0 s s_sub) :
    StepRel keepDom s0 (s.writeVReg32 i v) (s_sub.writeVReg32 i v) :=
  stepRel_writeVReg128 i _ h

private theorem stepRel_advancePC {keepDom : BitVec 64 → Prop} {s0 s s_sub : State}
    (h : StepRel keepDom s0 s s_sub) :
    StepRel keepDom s0 s.advancePC s_sub.advancePC where
  sub_eq := by rw [h.sub_eq]; rfl
  os_eq := h.os_eq
  excl_suffix := h.excl_suffix
  mem_outside := h.mem_outside
  mem_perm := h.mem_perm
  mem_anon := h.mem_anon
  mem_nlf := h.mem_nlf

private theorem stepRel_setPC {keepDom : BitVec 64 → Prop} {s0 s s_sub : State}
    (pc : BitVec 64) (h : StepRel keepDom s0 s s_sub) :
    StepRel keepDom s0 (s.setPC pc) (s_sub.setPC pc) where
  sub_eq := by rw [h.sub_eq]; rfl
  os_eq := h.os_eq
  excl_suffix := h.excl_suffix
  mem_outside := h.mem_outside
  mem_perm := h.mem_perm
  mem_anon := h.mem_anon
  mem_nlf := h.mem_nlf

private theorem stepRel_setPState {keepDom : BitVec 64 → Prop} {s0 s s_sub : State}
    (ps : PState) (h : StepRel keepDom s0 s s_sub) :
    StepRel keepDom s0 (s.setPState ps) (s_sub.setPState ps) where
  sub_eq := by rw [h.sub_eq]; rfl
  os_eq := h.os_eq
  excl_suffix := h.excl_suffix
  mem_outside := h.mem_outside
  mem_perm := h.mem_perm
  mem_anon := h.mem_anon
  mem_nlf := h.mem_nlf

private theorem stepRel_setFpsr {keepDom : BitVec 64 → Prop} {s0 s s_sub : State}
    (f : BitVec 32) (h : StepRel keepDom s0 s s_sub) :
    StepRel keepDom s0 (s.setFpsr f) (s_sub.setFpsr f) where
  sub_eq := by rw [h.sub_eq]; rfl
  os_eq := h.os_eq
  excl_suffix := h.excl_suffix
  mem_outside := h.mem_outside
  mem_perm := h.mem_perm
  mem_anon := h.mem_anon
  mem_nlf := h.mem_nlf

private theorem stepRel_orFpsr {keepDom : BitVec 64 → Prop} {s0 s s_sub : State}
    (f : BitVec 32) (h : StepRel keepDom s0 s s_sub) :
    StepRel keepDom s0 (s.orFpsr f) (s_sub.orFpsr f) where
  sub_eq := by rw [h.sub_eq]; rfl
  os_eq := h.os_eq
  excl_suffix := h.excl_suffix
  mem_outside := h.mem_outside
  mem_perm := h.mem_perm
  mem_anon := h.mem_anon
  mem_nlf := h.mem_nlf

private theorem stepRel_setDit {keepDom : BitVec 64 → Prop} {s0 s s_sub : State}
    (d : Bool) (h : StepRel keepDom s0 s s_sub) :
    StepRel keepDom s0 (s.setDit d) (s_sub.setDit d) where
  sub_eq := by rw [h.sub_eq]; rfl
  os_eq := h.os_eq
  excl_suffix := h.excl_suffix
  mem_outside := h.mem_outside
  mem_perm := h.mem_perm
  mem_anon := h.mem_anon
  mem_nlf := h.mem_nlf

private theorem stepRel_setStatus {keepDom : BitVec 64 → Prop} {s0 s s_sub : State}
    (st : ExecStatus) (h : StepRel keepDom s0 s s_sub) :
    StepRel keepDom s0 (s.setStatus st) (s_sub.setStatus st) where
  sub_eq := by rw [h.sub_eq]; rfl
  os_eq := h.os_eq
  excl_suffix := h.excl_suffix
  mem_outside := h.mem_outside
  mem_perm := h.mem_perm
  mem_anon := h.mem_anon
  mem_nlf := h.mem_nlf

private theorem stepRel_withStatus {keepDom : BitVec 64 → Prop} {s0 s s_sub : State}
    (st : ExecStatus) (h : StepRel keepDom s0 s s_sub) :
    StepRel keepDom s0 { s with status := st } { s_sub with status := st } :=
  stepRel_setStatus st h

private theorem stepRel_withTpidrEl0 {keepDom : BitVec 64 → Prop} {s0 s s_sub : State}
    (tp : BitVec 64) (h : StepRel keepDom s0 s s_sub) :
    StepRel keepDom s0 { s with tpidrEl0 := tp } { s_sub with tpidrEl0 := tp } where
  sub_eq := by rw [h.sub_eq]
  os_eq := h.os_eq
  excl_suffix := h.excl_suffix
  mem_outside := h.mem_outside
  mem_perm := h.mem_perm
  mem_anon := h.mem_anon
  mem_nlf := h.mem_nlf

private theorem stepRel_stepExclOracle {keepDom : BitVec 64 → Prop} {s0 s s_sub : State}
    (h : StepRel keepDom s0 s s_sub) :
    StepRel keepDom s0 s.stepExclOracle s_sub.stepExclOracle where
  sub_eq := by rw [h.sub_eq]; rfl
  os_eq := h.os_eq
  excl_suffix := by
    have htail : s.exclFails.tail <:+ s.exclFails := by
      cases s.exclFails with
      | nil => exact List.suffix_refl []
      | cons x xs => exact ⟨[x], rfl⟩
    exact htail.trans h.excl_suffix
  mem_outside := h.mem_outside
  mem_perm := h.mem_perm
  mem_anon := h.mem_anon
  mem_nlf := h.mem_nlf

private theorem stepRel_setMem {keepDom : BitVec 64 → Prop} {s0 s s_sub : State}
    {m' m_sub' : Memory}
    (hs : StepRel keepDom s0 s s_sub)
    (hm : MemWriteRel keepDom s0.mem m' m_sub') :
    StepRel keepDom s0 (s.setMem m') (s_sub.setMem m_sub') where
  sub_eq := by rw [hs.sub_eq, hm.sub_eq]; rfl
  os_eq := hs.os_eq
  excl_suffix := hs.excl_suffix
  mem_outside := hm.outside
  mem_perm := hm.perm
  mem_anon := hm.anon
  mem_nlf := hm.nlf

private theorem stepRel_applySimdResult {keepDom : BitVec 64 → Prop} {s0 s s_sub : State}
    (rd : BitVec 5) (r : Except String (BitVec 128)) (h : StepRel keepDom s0 s s_sub) :
    StepRel keepDom s0 (applySimdResult s rd r) (applySimdResult s_sub rd r) := by
  cases r
  · exact stepRel_setStatus _ h
  · exact stepRel_advancePC (stepRel_writeVReg128 rd _ h)

private theorem stepRel_applySimdSatResult {keepDom : BitVec 64 → Prop} {s0 s s_sub : State}
    (rd : BitVec 5) (r : Except String (BitVec 128)) (f : Option (BitVec 32))
    (h : StepRel keepDom s0 s s_sub) :
    StepRel keepDom s0 (applySimdSatResult s rd r f) (applySimdSatResult s_sub rd r f) := by
  cases r with
  | error _ => exact stepRel_setStatus _ h
  | ok _ =>
    cases f with
    | none => exact stepRel_advancePC (stepRel_writeVReg128 rd _ h)
    | some fl => exact stepRel_advancePC (stepRel_orFpsr fl (stepRel_writeVReg128 rd _ h))

private theorem stepRel_simdLoadRegs {keepDom : BitVec 64 → Prop} {s0 : State}
    (sz : SimdMemSize) :
    ∀ (k : Nat) (vt : BitVec 5) (ea : BitVec 64) {s s_sub : State},
      StepRel keepDom s0 s s_sub →
      (maskMem s0.mem keepDom).canRead ea (k * sz.bytes) = true →
      StepRel keepDom s0
        (simdLoadRegs sz s0.mem k vt ea s)
        (simdLoadRegs sz (maskMem s0.mem keepDom) k vt ea s_sub)
  | 0, _, _, _, _, h, _ => h
  | k + 1, vt, ea, _, _, h, hcr => by
    rw [Nat.succ_mul, Nat.add_comm] at hcr
    obtain ⟨hcr1, hcr_rest⟩ := canRead_split hcr
    simp only [simdLoadRegs, readSimdSized_eq_of_maskMem_canRead hcr1]
    exact stepRel_simdLoadRegs sz k (vt + 1#5) (ea + BitVec.ofNat 64 sz.bytes)
      (stepRel_writeVReg128 vt _ h) hcr_rest

/-! ### Fault-Eliminating Guard Combinators -/

private theorem stepRel_guard_cond {keepDom : BitVec 64 → Prop} {s : State}
    {c : Prop} [Decidable c] {st : ExecStatus} {body_real body_sub : State}
    (hne : st ≠ .Running)
    (hrun' : (if c then ({ s with mem := maskMem s.mem keepDom }).setStatus st else body_sub).status = .Running)
    (hcont : ¬ c → body_sub.status = .Running → StepRel keepDom s body_real body_sub) :
    StepRel keepDom s
      (if c then s.setStatus st else body_real)
      (if c then ({ s with mem := maskMem s.mem keepDom }).setStatus st else body_sub) := by
  by_cases hc : c
  · simp only [hc, ↓reduceIte, CpuState.setStatus] at hrun'
    exact absurd hrun' hne
  · simp only [hc, ↓reduceIte] at hrun' ⊢
    exact hcont hc hrun'

private theorem stepRel_guard_canRead {keepDom : BitVec 64 → Prop} {s : State}
    {ea : BitVec 64} {n : Nat} {msg : String} {body_real body_sub : State}
    (hrun' : (if !(maskMem s.mem keepDom).canRead ea n then
                ({ s with mem := maskMem s.mem keepDom }).setStatus (.Exception msg)
              else body_sub).status = .Running)
    (hcont : (maskMem s.mem keepDom).canRead ea n = true →
             s.mem.canRead ea n = true →
             body_sub.status = .Running →
             StepRel keepDom s body_real body_sub) :
    StepRel keepDom s
      (if !s.mem.canRead ea n then s.setStatus (.Exception msg) else body_real)
      (if !(maskMem s.mem keepDom).canRead ea n then
        ({ s with mem := maskMem s.mem keepDom }).setStatus (.Exception msg)
      else body_sub) := by
  cases hcr : (maskMem s.mem keepDom).canRead ea n with
  | false => simp [hcr, CpuState.setStatus] at hrun'
  | true =>
    have hcr_real : s.mem.canRead ea n = true := (maskMem_canRead_elim hcr).2.1
    simp only [hcr, hcr_real, Bool.not_true, Bool.false_eq_true, ↓reduceIte] at hrun' ⊢
    exact hcont hcr hcr_real hrun'

private theorem stepRel_guard_canRead2 {keepDom : BitVec 64 → Prop} {s : State}
    {ea1 ea2 : BitVec 64} {n1 n2 : Nat} {msg : String} {body_real body_sub : State}
    (hrun' : (if !((maskMem s.mem keepDom).canRead ea1 n1 && (maskMem s.mem keepDom).canRead ea2 n2) then
                ({ s with mem := maskMem s.mem keepDom }).setStatus (.Exception msg)
              else body_sub).status = .Running)
    (hcont : (maskMem s.mem keepDom).canRead ea1 n1 = true →
             (maskMem s.mem keepDom).canRead ea2 n2 = true →
             s.mem.canRead ea1 n1 = true →
             s.mem.canRead ea2 n2 = true →
             body_sub.status = .Running →
             StepRel keepDom s body_real body_sub) :
    StepRel keepDom s
      (if !(s.mem.canRead ea1 n1 && s.mem.canRead ea2 n2) then s.setStatus (.Exception msg) else body_real)
      (if !((maskMem s.mem keepDom).canRead ea1 n1 && (maskMem s.mem keepDom).canRead ea2 n2) then
        ({ s with mem := maskMem s.mem keepDom }).setStatus (.Exception msg)
      else body_sub) := by
  cases h1 : (maskMem s.mem keepDom).canRead ea1 n1 with
  | false => simp [h1, CpuState.setStatus] at hrun'
  | true =>
    cases h2 : (maskMem s.mem keepDom).canRead ea2 n2 with
    | false => simp [h1, h2, CpuState.setStatus] at hrun'
    | true =>
      have h1r : s.mem.canRead ea1 n1 = true := (maskMem_canRead_elim h1).2.1
      have h2r : s.mem.canRead ea2 n2 = true := (maskMem_canRead_elim h2).2.1
      simp only [h1, h2, h1r, h2r, Bool.and_self, Bool.not_true, Bool.false_eq_true, ↓reduceIte] at hrun' ⊢
      exact hcont h1 h2 h1r h2r hrun'

private theorem stepRel_guard_canWrite {keepDom : BitVec 64 → Prop} {s : State}
    {ea : BitVec 64} {n : Nat} {msg : String} {body_real body_sub : State}
    (hrun' : (if !(maskMem s.mem keepDom).canWrite ea n then
                ({ s with mem := maskMem s.mem keepDom }).setStatus (.Exception msg)
              else body_sub).status = .Running)
    (hcont : (maskMem s.mem keepDom).canWrite ea n = true →
             s.mem.canWrite ea n = true →
             body_sub.status = .Running →
             StepRel keepDom s body_real body_sub) :
    StepRel keepDom s
      (if !s.mem.canWrite ea n then s.setStatus (.Exception msg) else body_real)
      (if !(maskMem s.mem keepDom).canWrite ea n then
        ({ s with mem := maskMem s.mem keepDom }).setStatus (.Exception msg)
      else body_sub) := by
  cases hcw : (maskMem s.mem keepDom).canWrite ea n with
  | false => simp [hcw, CpuState.setStatus] at hrun'
  | true =>
    have hcw_real : s.mem.canWrite ea n = true := (maskMem_canWrite_elim hcw).2
    simp only [hcw, hcw_real, Bool.not_true, Bool.false_eq_true, ↓reduceIte] at hrun' ⊢
    exact hcont hcw hcw_real hrun'

private theorem stepRel_guard_canWrite2 {keepDom : BitVec 64 → Prop} {s : State}
    {ea1 ea2 : BitVec 64} {n1 n2 : Nat} {msg : String} {body_real body_sub : State}
    (hrun' : (if !((maskMem s.mem keepDom).canWrite ea1 n1 && (maskMem s.mem keepDom).canWrite ea2 n2) then
                ({ s with mem := maskMem s.mem keepDom }).setStatus (.Exception msg)
              else body_sub).status = .Running)
    (hcont : (maskMem s.mem keepDom).canWrite ea1 n1 = true →
             (maskMem s.mem keepDom).canWrite ea2 n2 = true →
             s.mem.canWrite ea1 n1 = true →
             s.mem.canWrite ea2 n2 = true →
             body_sub.status = .Running →
             StepRel keepDom s body_real body_sub) :
    StepRel keepDom s
      (if !(s.mem.canWrite ea1 n1 && s.mem.canWrite ea2 n2) then s.setStatus (.Exception msg) else body_real)
      (if !((maskMem s.mem keepDom).canWrite ea1 n1 && (maskMem s.mem keepDom).canWrite ea2 n2) then
        ({ s with mem := maskMem s.mem keepDom }).setStatus (.Exception msg)
      else body_sub) := by
  cases h1 : (maskMem s.mem keepDom).canWrite ea1 n1 with
  | false => simp [h1, CpuState.setStatus] at hrun'
  | true =>
    cases h2 : (maskMem s.mem keepDom).canWrite ea2 n2 with
    | false => simp [h1, h2, CpuState.setStatus] at hrun'
    | true =>
      have h1r : s.mem.canWrite ea1 n1 = true := (maskMem_canWrite_elim h1).2
      have h2r : s.mem.canWrite ea2 n2 = true := (maskMem_canWrite_elim h2).2
      simp only [h1, h2, h1r, h2r, Bool.and_self, Bool.not_true, Bool.false_eq_true, ↓reduceIte] at hrun' ⊢
      exact hcont h1 h2 h1r h2r hrun'

private theorem stepRel_guard_canReadWrite {keepDom : BitVec 64 → Prop} {s : State}
    {ea : BitVec 64} {n : Nat} {msg : String} {body_real body_sub : State}
    (hrun' : (if !((maskMem s.mem keepDom).canRead ea n && (maskMem s.mem keepDom).canWrite ea n) then
                ({ s with mem := maskMem s.mem keepDom }).setStatus (.Exception msg)
              else body_sub).status = .Running)
    (hcont : (maskMem s.mem keepDom).canRead ea n = true →
             (maskMem s.mem keepDom).canWrite ea n = true →
             s.mem.canRead ea n = true →
             s.mem.canWrite ea n = true →
             body_sub.status = .Running →
             StepRel keepDom s body_real body_sub) :
    StepRel keepDom s
      (if !(s.mem.canRead ea n && s.mem.canWrite ea n) then s.setStatus (.Exception msg) else body_real)
      (if !((maskMem s.mem keepDom).canRead ea n && (maskMem s.mem keepDom).canWrite ea n) then
        ({ s with mem := maskMem s.mem keepDom }).setStatus (.Exception msg)
      else body_sub) := by
  cases hcr : (maskMem s.mem keepDom).canRead ea n with
  | false => simp [hcr, CpuState.setStatus] at hrun'
  | true =>
    cases hcw : (maskMem s.mem keepDom).canWrite ea n with
    | false => simp [hcr, hcw, CpuState.setStatus] at hrun'
    | true =>
      have hcr_r : s.mem.canRead ea n = true := (maskMem_canRead_elim hcr).2.1
      have hcw_r : s.mem.canWrite ea n = true := (maskMem_canWrite_elim hcw).2
      simp only [hcr, hcw, hcr_r, hcw_r, Bool.and_self, Bool.not_true, Bool.false_eq_true, ↓reduceIte] at hrun' ⊢
      exact hcont hcr hcw hcr_r hcw_r hrun'

/-! ### Accessor Simplification on `{ s with mem := m }` -/

private theorem withMem_readReg64 (s : State) (m : Memory) (r : Reg) :
    ({ s with mem := m } : State).readReg64 r = s.readReg64 r := by
  cases r <;> rfl

private theorem withMem_readReg32 (s : State) (m : Memory) (r : Reg) :
    ({ s with mem := m } : State).readReg32 r = s.readReg32 r := by
  simp only [CpuState.readReg32, withMem_readReg64]

private theorem withMem_readReg (s : State) (m : Memory) (w : Width) (r : Reg) :
    ({ s with mem := m } : State).readReg w r = s.readReg w r := by
  cases w <;> simp only [CpuState.readReg, withMem_readReg32, withMem_readReg64]

private theorem withMem_readVReg128 (s : State) (m : Memory) (i : BitVec 5) :
    ({ s with mem := m } : State).readVReg128 i = s.readVReg128 i := rfl

private theorem withMem_readVReg64 (s : State) (m : Memory) (i : BitVec 5) :
    ({ s with mem := m } : State).readVReg64 i = s.readVReg64 i := rfl

private theorem withMem_readVReg32 (s : State) (m : Memory) (i : BitVec 5) :
    ({ s with mem := m } : State).readVReg32 i = s.readVReg32 i := rfl

private theorem withMem_checkRegSPAligned (s : State) (m : Memory) (r : Reg) :
    checkRegSPAligned ({ s with mem := m } : State) r = checkRegSPAligned s r := by
  cases r <;> rfl

private theorem withMem_checkAddrSPAligned (s : State) (m : Memory) (a : AddrMode) :
    checkAddrSPAligned ({ s with mem := m } : State) a = checkAddrSPAligned s a :=
  withMem_checkRegSPAligned s m a.baseReg

private theorem withMem_evalAddrMode (s : State) (m : Memory) (a : AddrMode) :
    evalAddrMode ({ s with mem := m } : State) a = evalAddrMode s a := by
  cases a <;> simp only [evalAddrMode, withMem_readReg64]

/-! ### Partition of `Instr`: Memory/Atomic vs Pure Register Instructions -/

private def isMemInst : Instr → Bool
  | .ldr .. | .ldrLit .. | .str .. | .ldp .. | .stp .. | .ldnp .. | .stnp ..
  | .ldpSimd .. | .stpSimd .. | .ldrSimd .. | .strSimd .. | .ldrSimdLit ..
  | .ldnpSimd .. | .stnpSimd .. | .st1SinglePost ..
  | .simdLdSt1Single .. | .simdLdStSingle .. | .simdLdSt1Multi .. | .simdLdStMulti ..
  | .simdLd1r .. | .simdLd2r .. | .simdLd3r .. | .simdLd4r ..
  | .dcZva .. | .ldarStlr .. | .ldxr .. | .stxr .. | .ldxp .. | .stxp ..
  | .cas .. | .casp .. | .atomicRmw .. | .ldapr .. | .ldapurStlur .. => true
  | _ => false

private theorem execLdp_masked_step (keepDom : BitVec 64 → Prop)
    (w : Width) (signed : Bool) (rt1 rt2 : Reg) (addr : AddrMode) (s : State)
    (hrun' : (execLdp w signed rt1 rt2 addr { s with mem := maskMem s.mem keepDom }).status = .Running) :
    StepRel keepDom s (execLdp w signed rt1 rt2 addr s)
      (execLdp w signed rt1 rt2 addr { s with mem := maskMem s.mem keepDom }) := by
  have hrefl := stepRel_refl keepDom s
  dsimp only [execLdp] at hrun' ⊢
  simp only [withMem_checkAddrSPAligned, withMem_evalAddrMode] at hrun' ⊢
  refine stepRel_guard_cond (by decide) hrun' fun _ hrun' => ?_
  refine stepRel_guard_canRead2 hrun' fun hcr1 hcr2 _ _ _ => ?_
  rw [readSized_eq_of_maskMem_canRead hcr1, readSized_eq_of_maskMem_canRead hcr2]
  cases (evalAddrMode s addr).2 with
  | none => exact stepRel_advancePC (stepRel_writeReg _ rt2 _ (stepRel_writeReg _ rt1 _ hrefl))
  | some p =>
    rcases p with ⟨base, newBase⟩
    exact stepRel_advancePC (stepRel_writeReg _ rt2 _
      (stepRel_writeReg _ rt1 _ (stepRel_writeReg64 base newBase hrefl)))

private theorem execStp_masked_step (keepDom : BitVec 64 → Prop)
    (w : Width) (rt1 rt2 : Reg) (addr : AddrMode) (s : State)
    (hrun' : (execStp w rt1 rt2 addr { s with mem := maskMem s.mem keepDom }).status = .Running) :
    StepRel keepDom s (execStp w rt1 rt2 addr s)
      (execStp w rt1 rt2 addr { s with mem := maskMem s.mem keepDom }) := by
  have hrefl := stepRel_refl keepDom s
  cases w <;> {
    dsimp only [execStp] at hrun' ⊢
    simp only [withMem_checkAddrSPAligned, withMem_evalAddrMode, withMem_readReg64] at hrun' ⊢
    refine stepRel_guard_cond (by decide) hrun' fun _ hrun' => ?_
    refine stepRel_guard_canWrite2 hrun' fun hcw1 hcw2 _ _ _ => ?_
    have hmw := memWriteRel_writeSized (s.readReg64 rt2)
      (memWriteRel_writeSized (s.readReg64 rt1) (memWriteRel_refl keepDom s.mem) hcw1) hcw2
    cases (evalAddrMode s addr).2 with
    | none => exact stepRel_advancePC (stepRel_setMem hrefl hmw)
    | some p =>
      rcases p with ⟨base, newBase⟩
      exact stepRel_advancePC (stepRel_writeReg64 base newBase (stepRel_setMem hrefl hmw))
  }

private theorem execInstPure_masked_mem (keepDom : BitVec 64 → Prop)
    (inst : Instr) (s : State) (hmem : isMemInst inst = true)
    (hrun' : (execInstPure inst { s with mem := maskMem s.mem keepDom }).status = .Running) :
    StepRel keepDom s (execInstPure inst s) (execInstPure inst { s with mem := maskMem s.mem keepDom }) := by
  have hrefl := stepRel_refl keepDom s
  have hmrefl := memWriteRel_refl keepDom s.mem
  cases inst with
  | ldr w sz signed rt addr =>
    dsimp only [execInstPure, execLdr] at hrun' ⊢
    simp only [withMem_checkAddrSPAligned, withMem_evalAddrMode] at hrun' ⊢
    refine stepRel_guard_cond (by decide) hrun' fun _ hrun' => ?_
    refine stepRel_guard_canRead hrun' fun hcr _ _ => ?_
    rw [readSized_eq_of_maskMem_canRead hcr]
    cases (evalAddrMode s addr).2 with
    | none => exact stepRel_advancePC (stepRel_writeReg w rt _ hrefl)
    | some p =>
      rcases p with ⟨base, newBase⟩
      exact stepRel_advancePC (stepRel_writeReg w rt _ (stepRel_writeReg64 base newBase hrefl))
  | ldrLit w signed rt offset =>
    dsimp only [execInstPure, execLdrLit] at hrun' ⊢
    refine stepRel_guard_canRead hrun' fun hcr _ _ => ?_
    rw [readSized_eq_of_maskMem_canRead hcr]
    exact stepRel_advancePC (stepRel_writeReg w rt _ hrefl)
  | str sz rt addr =>
    dsimp only [execInstPure, execStr] at hrun' ⊢
    simp only [withMem_checkAddrSPAligned, withMem_evalAddrMode, withMem_readReg64] at hrun' ⊢
    refine stepRel_guard_cond (by decide) hrun' fun _ hrun' => ?_
    refine stepRel_guard_canWrite hrun' fun hcw _ _ => ?_
    have hmw := memWriteRel_writeSized (s.readReg64 rt) hmrefl hcw
    cases (evalAddrMode s addr).2 with
    | none => exact stepRel_advancePC (stepRel_setMem hrefl hmw)
    | some p =>
      rcases p with ⟨base, newBase⟩
      exact stepRel_advancePC (stepRel_writeReg64 base newBase (stepRel_setMem hrefl hmw))
  | ldp w signed rt1 rt2 addr => exact execLdp_masked_step keepDom w signed rt1 rt2 addr s hrun'
  | stp w rt1 rt2 addr => exact execStp_masked_step keepDom w rt1 rt2 addr s hrun'
  | ldnp sz rn rt rt2 offset =>
    exact execLdp_masked_step keepDom _ false rt rt2 (.Offset rn offset) s hrun'
  | stnp sz rn rt rt2 offset =>
    exact execStp_masked_step keepDom _ rt rt2 (.Offset rn offset) s hrun'
  | ldpSimd sz vt1 vt2 addr =>
    dsimp only [execInstPure] at hrun' ⊢
    simp only [withMem_checkAddrSPAligned, withMem_evalAddrMode] at hrun' ⊢
    refine stepRel_guard_cond (by decide) hrun' fun _ hrun' => ?_
    refine stepRel_guard_canRead2 hrun' fun hcr1 hcr2 _ _ _ => ?_
    rw [readSimdSized_eq_of_maskMem_canRead hcr1, readSimdSized_eq_of_maskMem_canRead hcr2]
    cases (evalAddrMode s addr).2 with
    | none => exact stepRel_advancePC (stepRel_writeVReg128 vt2 _ (stepRel_writeVReg128 vt1 _ hrefl))
    | some p =>
      rcases p with ⟨base, newBase⟩
      exact stepRel_advancePC (stepRel_writeVReg128 vt2 _
        (stepRel_writeVReg128 vt1 _ (stepRel_writeReg64 base newBase hrefl)))
  | stpSimd sz vt1 vt2 addr =>
    dsimp only [execInstPure] at hrun' ⊢
    simp only [withMem_checkAddrSPAligned, withMem_evalAddrMode, withMem_readVReg128] at hrun' ⊢
    refine stepRel_guard_cond (by decide) hrun' fun _ hrun' => ?_
    refine stepRel_guard_canWrite2 hrun' fun hcw1 hcw2 _ _ _ => ?_
    have hmw := memWriteRel_writeSimdSized (s.readVReg128 vt2)
      (memWriteRel_writeSimdSized (s.readVReg128 vt1) hmrefl hcw1) hcw2
    cases (evalAddrMode s addr).2 with
    | none => exact stepRel_advancePC (stepRel_setMem hrefl hmw)
    | some p =>
      rcases p with ⟨base, newBase⟩
      exact stepRel_advancePC (stepRel_writeReg64 base newBase (stepRel_setMem hrefl hmw))
  | ldrSimd sz vt addr =>
    dsimp only [execInstPure] at hrun' ⊢
    simp only [withMem_checkAddrSPAligned, withMem_evalAddrMode] at hrun' ⊢
    refine stepRel_guard_cond (by decide) hrun' fun _ hrun' => ?_
    refine stepRel_guard_canRead hrun' fun hcr _ _ => ?_
    rw [readSimdSized_eq_of_maskMem_canRead hcr]
    cases (evalAddrMode s addr).2 with
    | none => exact stepRel_advancePC (stepRel_writeVReg128 vt _ hrefl)
    | some p =>
      rcases p with ⟨base, newBase⟩
      exact stepRel_advancePC (stepRel_writeVReg128 vt _ (stepRel_writeReg64 base newBase hrefl))
  | strSimd sz vt addr =>
    dsimp only [execInstPure] at hrun' ⊢
    simp only [withMem_checkAddrSPAligned, withMem_evalAddrMode, withMem_readVReg128] at hrun' ⊢
    refine stepRel_guard_cond (by decide) hrun' fun _ hrun' => ?_
    refine stepRel_guard_canWrite hrun' fun hcw _ _ => ?_
    have hmw := memWriteRel_writeSimdSized (s.readVReg128 vt) hmrefl hcw
    cases (evalAddrMode s addr).2 with
    | none => exact stepRel_advancePC (stepRel_setMem hrefl hmw)
    | some p =>
      rcases p with ⟨base, newBase⟩
      exact stepRel_advancePC (stepRel_writeReg64 base newBase (stepRel_setMem hrefl hmw))
  | ldrSimdLit sz vt offset =>
    dsimp only [execInstPure] at hrun' ⊢
    refine stepRel_guard_canRead hrun' fun hcr _ _ => ?_
    rw [readSimdSized_eq_of_maskMem_canRead hcr]
    exact stepRel_advancePC (stepRel_writeVReg128 vt _ hrefl)
  | ldnpSimd sz vt1 vt2 rn offset =>
    dsimp only [execInstPure] at hrun' ⊢
    simp only [withMem_checkRegSPAligned, withMem_readReg64] at hrun' ⊢
    refine stepRel_guard_cond (by decide) hrun' fun _ hrun' => ?_
    refine stepRel_guard_canRead2 hrun' fun hcr1 hcr2 _ _ _ => ?_
    rw [readSimdSized_eq_of_maskMem_canRead hcr1, readSimdSized_eq_of_maskMem_canRead hcr2]
    exact stepRel_advancePC (stepRel_writeVReg128 vt2 _ (stepRel_writeVReg128 vt1 _ hrefl))
  | stnpSimd sz vt1 vt2 rn offset =>
    dsimp only [execInstPure] at hrun' ⊢
    simp only [withMem_checkRegSPAligned, withMem_readReg64, withMem_readVReg128] at hrun' ⊢
    refine stepRel_guard_cond (by decide) hrun' fun _ hrun' => ?_
    refine stepRel_guard_canWrite2 hrun' fun hcw1 hcw2 _ _ _ => ?_
    have hmw := memWriteRel_writeSimdSized (s.readVReg128 vt2)
      (memWriteRel_writeSimdSized (s.readVReg128 vt1) hmrefl hcw1) hcw2
    exact stepRel_advancePC (stepRel_setMem hrefl hmw)
  | st1SinglePost q rm opcode sBit size rn vt =>
    dsimp only [execInstPure] at hrun' ⊢
    simp only [withMem_checkRegSPAligned, withMem_readReg64] at hrun' ⊢
    refine stepRel_guard_cond (fun h => by cases h) hrun' fun _ hrun' => ?_
    refine stepRel_guard_cond (by decide) hrun' fun _ hrun' => ?_
    refine stepRel_guard_canWrite hrun' fun hcw _ _ => ?_
    by_cases h0 : opcode.extractLsb' 1 2 == 0#2
    · simp only [h0, ↓reduceIte] at hcw ⊢
      have hw0 : writableIn s.mem keepDom (s.readReg64 rn) := by
        simpa using (maskMem_canWrite_elim hcw).1 0 (by decide)
      exact stepRel_advancePC (stepRel_writeReg64 rn _ (stepRel_setMem hrefl (memWriteRel_write8 _ hmrefl hw0)))
    · simp only [h0, Bool.false_eq_true, ↓reduceIte] at hcw ⊢
      by_cases h1 : opcode.extractLsb' 1 2 == 1#2
      · simp only [h1, ↓reduceIte] at hcw ⊢
        exact stepRel_advancePC (stepRel_writeReg64 rn _ (stepRel_setMem hrefl (memWriteRel_write16 _ hmrefl hcw)))
      · simp only [h1, Bool.false_eq_true, ↓reduceIte] at hcw ⊢
        by_cases h2 : size.extractLsb' 0 1 == 0#1
        · simp only [h2, ↓reduceIte] at hcw ⊢
          exact stepRel_advancePC (stepRel_writeReg64 rn _ (stepRel_setMem hrefl (memWriteRel_write32 _ hmrefl hcw)))
        · simp only [h2, Bool.false_eq_true, ↓reduceIte] at hcw ⊢
          exact stepRel_advancePC (stepRel_writeReg64 rn _ (stepRel_setMem hrefl (memWriteRel_write64 _ hmrefl hcw)))
  | simdLdSt1Single isLoad q postIdx rm opcode sBit size rn vt =>
    dsimp only [execInstPure] at hrun' ⊢
    simp only [withMem_checkRegSPAligned, withMem_readReg64] at hrun' ⊢
    refine stepRel_guard_cond (fun h => by cases h) hrun' fun _ hrun' => ?_
    refine stepRel_guard_cond (by decide) hrun' fun _ hrun' => ?_
    cases isLoad
    · simp only [Bool.false_eq_true, ↓reduceIte] at hrun' ⊢
      refine stepRel_guard_canWrite hrun' fun hcw _ _ => ?_
      cases postIdx
      · exact stepRel_advancePC (stepRel_setMem hrefl (memWriteRel_writeSized _ hmrefl hcw))
      · exact stepRel_advancePC (stepRel_writeReg64 rn _ (stepRel_setMem hrefl (memWriteRel_writeSized _ hmrefl hcw)))
    · simp only [↓reduceIte] at hrun' ⊢
      refine stepRel_guard_canRead hrun' fun hcr _ _ => ?_
      rw [readSized_eq_of_maskMem_canRead hcr]
      cases postIdx
      · exact stepRel_advancePC (stepRel_writeVReg128 vt _ hrefl)
      · exact stepRel_advancePC (stepRel_writeReg64 rn _ (stepRel_writeVReg128 vt _ hrefl))
  | simdLdStSingle isLoad q postIdx selem rm scale sBit size rn vt =>
    dsimp only [execInstPure] at hrun' ⊢
    simp only [withMem_checkRegSPAligned, withMem_readReg64] at hrun' ⊢
    refine stepRel_guard_cond (fun h => by cases h) hrun' fun hbad hrun' => ?_
    have hselem : selem = 2 ∨ selem = 3 ∨ selem = 4 := by
      cases h2 : (selem == 2)
      · cases h3 : (selem == 3)
        · cases h4 : (selem == 4)
          · exfalso; apply hbad; simp [h2, h3, h4]
          · exact Or.inr (Or.inr (beq_iff_eq.mp h4))
        · exact Or.inr (Or.inl (beq_iff_eq.mp h3))
      · exact Or.inl (beq_iff_eq.mp h2)
    refine stepRel_guard_cond (by decide) hrun' fun _ hrun' => ?_
    cases isLoad
    · simp only [Bool.false_eq_true, ↓reduceIte] at hrun' ⊢
      refine stepRel_guard_canWrite hrun' fun hcw _ _ => ?_
      let msz := simdLdStSingleWidth scale size
      change StepRel keepDom s _ _
      rcases hselem with rfl | rfl | rfl
      · simp only [(by decide : ¬(2 ≥ 3)), (by decide : ¬(2 ≥ 4)), ↓reduceIte]
        have h2 : 2 * msz.bytes = msz.bytes + msz.bytes := by omega
        rw [h2] at hcw
        obtain ⟨hcw0, hcw1⟩ := canWrite_split hcw
        cases postIdx
        · exact stepRel_advancePC (stepRel_setMem hrefl
            (memWriteRel_writeSized _ (memWriteRel_writeSized _ hmrefl hcw0) hcw1))
        · exact stepRel_advancePC (stepRel_writeReg64 rn _ (stepRel_setMem hrefl
            (memWriteRel_writeSized _ (memWriteRel_writeSized _ hmrefl hcw0) hcw1)))
      · simp only [(by decide : 3 ≥ 3), (by decide : ¬(3 ≥ 4)), ↓reduceIte]
        have h3 : 3 * msz.bytes = msz.bytes + (msz.bytes + msz.bytes) := by omega
        rw [h3] at hcw
        obtain ⟨hcw0, hcw12⟩ := canWrite_split hcw
        obtain ⟨hcw1, hcw2⟩ := canWrite_split hcw12
        have hcw2' : (maskMem s.mem keepDom).canWrite
            (s.readReg64 rn + BitVec.ofNat 64 msz.bytes + BitVec.ofNat 64 msz.bytes) msz.bytes = true := by
          simpa [BitVec.add_assoc] using hcw2
        cases postIdx
        · exact stepRel_advancePC (stepRel_setMem hrefl
            (memWriteRel_writeSized _
              (memWriteRel_writeSized _ (memWriteRel_writeSized _ hmrefl hcw0) hcw1) hcw2'))
        · exact stepRel_advancePC (stepRel_writeReg64 rn _ (stepRel_setMem hrefl
            (memWriteRel_writeSized _
              (memWriteRel_writeSized _ (memWriteRel_writeSized _ hmrefl hcw0) hcw1) hcw2')))
      · simp only [(by decide : 4 ≥ 3), (by decide : 4 ≥ 4), ↓reduceIte]
        have h4 : 4 * msz.bytes = msz.bytes + (msz.bytes + (msz.bytes + msz.bytes)) := by omega
        rw [h4] at hcw
        obtain ⟨hcw0, hcw123⟩ := canWrite_split hcw
        obtain ⟨hcw1, hcw23⟩ := canWrite_split hcw123
        obtain ⟨hcw2, hcw3⟩ := canWrite_split hcw23
        have hcw2' : (maskMem s.mem keepDom).canWrite
            (s.readReg64 rn + BitVec.ofNat 64 msz.bytes + BitVec.ofNat 64 msz.bytes) msz.bytes = true := by
          simpa [BitVec.add_assoc] using hcw2
        have hcw3' : (maskMem s.mem keepDom).canWrite
            (s.readReg64 rn + BitVec.ofNat 64 msz.bytes + BitVec.ofNat 64 msz.bytes + BitVec.ofNat 64 msz.bytes)
            msz.bytes = true := by
          simpa [BitVec.add_assoc] using hcw3
        cases postIdx
        · exact stepRel_advancePC (stepRel_setMem hrefl
            (memWriteRel_writeSized _
              (memWriteRel_writeSized _
                (memWriteRel_writeSized _ (memWriteRel_writeSized _ hmrefl hcw0) hcw1) hcw2') hcw3'))
        · exact stepRel_advancePC (stepRel_writeReg64 rn _ (stepRel_setMem hrefl
            (memWriteRel_writeSized _
              (memWriteRel_writeSized _
                (memWriteRel_writeSized _ (memWriteRel_writeSized _ hmrefl hcw0) hcw1) hcw2') hcw3')))
    · simp only [↓reduceIte] at hrun' ⊢
      refine stepRel_guard_canRead hrun' fun hcr _ _ => ?_
      let msz := simdLdStSingleWidth scale size
      change StepRel keepDom s _ _
      rcases hselem with rfl | rfl | rfl
      · simp only [(by decide : ¬(2 ≥ 3)), (by decide : ¬(2 ≥ 4)), ↓reduceIte]
        have h2 : 2 * msz.bytes = msz.bytes + msz.bytes := by omega
        rw [h2] at hcr
        obtain ⟨hcr0, hcr1⟩ := canRead_split hcr
        rw [readSized_eq_of_maskMem_canRead hcr0, readSized_eq_of_maskMem_canRead hcr1]
        cases postIdx
        · exact stepRel_advancePC (stepRel_writeVReg128 _ _ (stepRel_writeVReg128 _ _ hrefl))
        · exact stepRel_advancePC (stepRel_writeReg64 rn _ (stepRel_writeVReg128 _ _ (stepRel_writeVReg128 _ _ hrefl)))
      · simp only [(by decide : 3 ≥ 3), (by decide : ¬(3 ≥ 4)), ↓reduceIte]
        have h3 : 3 * msz.bytes = msz.bytes + (msz.bytes + msz.bytes) := by omega
        rw [h3] at hcr
        obtain ⟨hcr0, hcr12⟩ := canRead_split hcr
        obtain ⟨hcr1, hcr2⟩ := canRead_split hcr12
        have hcr2' : (maskMem s.mem keepDom).canRead
            (s.readReg64 rn + BitVec.ofNat 64 msz.bytes + BitVec.ofNat 64 msz.bytes) msz.bytes = true := by
          simpa [BitVec.add_assoc] using hcr2
        rw [readSized_eq_of_maskMem_canRead hcr0, readSized_eq_of_maskMem_canRead hcr1,
          readSized_eq_of_maskMem_canRead hcr2']
        cases postIdx
        · exact stepRel_advancePC (stepRel_writeVReg128 _ _ (stepRel_writeVReg128 _ _ (stepRel_writeVReg128 _ _ hrefl)))
        · exact stepRel_advancePC (stepRel_writeReg64 rn _
            (stepRel_writeVReg128 _ _ (stepRel_writeVReg128 _ _ (stepRel_writeVReg128 _ _ hrefl))))
      · simp only [(by decide : 4 ≥ 3), (by decide : 4 ≥ 4), ↓reduceIte]
        have h4 : 4 * msz.bytes = msz.bytes + (msz.bytes + (msz.bytes + msz.bytes)) := by omega
        rw [h4] at hcr
        obtain ⟨hcr0, hcr123⟩ := canRead_split hcr
        obtain ⟨hcr1, hcr23⟩ := canRead_split hcr123
        obtain ⟨hcr2, hcr3⟩ := canRead_split hcr23
        have hcr2' : (maskMem s.mem keepDom).canRead
            (s.readReg64 rn + BitVec.ofNat 64 msz.bytes + BitVec.ofNat 64 msz.bytes) msz.bytes = true := by
          simpa [BitVec.add_assoc] using hcr2
        have hcr3' : (maskMem s.mem keepDom).canRead
            (s.readReg64 rn + BitVec.ofNat 64 msz.bytes + BitVec.ofNat 64 msz.bytes + BitVec.ofNat 64 msz.bytes)
            msz.bytes = true := by
          simpa [BitVec.add_assoc] using hcr3
        rw [readSized_eq_of_maskMem_canRead hcr0, readSized_eq_of_maskMem_canRead hcr1,
          readSized_eq_of_maskMem_canRead hcr2', readSized_eq_of_maskMem_canRead hcr3']
        cases postIdx
        · exact stepRel_advancePC (stepRel_writeVReg128 _ _
            (stepRel_writeVReg128 _ _ (stepRel_writeVReg128 _ _ (stepRel_writeVReg128 _ _ hrefl))))
        · exact stepRel_advancePC (stepRel_writeReg64 rn _ (stepRel_writeVReg128 _ _
            (stepRel_writeVReg128 _ _ (stepRel_writeVReg128 _ _ (stepRel_writeVReg128 _ _ hrefl)))))
  | simdLdSt1Multi isLoad q _ nregs rn postIdx rm vt =>
    dsimp only [execInstPure] at hrun' ⊢
    simp only [withMem_checkRegSPAligned, withMem_readReg64] at hrun' ⊢
    refine stepRel_guard_cond (by decide) hrun' fun _ hrun' => ?_
    cases isLoad
    · simp only [Bool.false_eq_true, ↓reduceIte] at hrun' ⊢
      refine stepRel_guard_canWrite hrun' fun hcw _ _ => ?_
      have hr_eq : ({ s with mem := maskMem s.mem keepDom } : State).readVReg128 = s.readVReg128 := rfl
      rw [hr_eq]
      have hmw := memWriteRel_simdStoreRegs (SimdMemSize.ofQ q) s.readVReg128 nregs vt (s.readReg64 rn) hmrefl hcw
      cases postIdx
      · exact stepRel_advancePC (stepRel_setMem hrefl hmw)
      · exact stepRel_advancePC (stepRel_writeReg64 rn _ (stepRel_setMem hrefl hmw))
    · simp only [↓reduceIte] at hrun' ⊢
      refine stepRel_guard_canRead hrun' fun hcr _ _ => ?_
      have hld := stepRel_simdLoadRegs (SimdMemSize.ofQ q) nregs vt (s.readReg64 rn) hrefl hcr
      cases postIdx
      · exact stepRel_advancePC hld
      · exact stepRel_advancePC (stepRel_writeReg64 rn _ hld)
  | simdLdStMulti isLoad q size selem rn postIdx rm vt =>
    dsimp only [execInstPure] at hrun' ⊢
    simp only [withMem_checkRegSPAligned, withMem_readReg64] at hrun' ⊢
    refine stepRel_guard_cond (fun h => by cases h) hrun' fun hbad hrun' => ?_
    have hselem : selem = 2 ∨ selem = 3 ∨ selem = 4 := by
      cases h2 : (selem == 2)
      · cases h3 : (selem == 3)
        · cases h4 : (selem == 4)
          · exfalso; apply hbad; simp [h2, h3, h4]
          · exact Or.inr (Or.inr (beq_iff_eq.mp h4))
        · exact Or.inr (Or.inl (beq_iff_eq.mp h3))
      · exact Or.inl (beq_iff_eq.mp h2)
    refine stepRel_guard_cond (by decide) hrun' fun _ hrun' => ?_
    cases isLoad
    · simp only [Bool.false_eq_true, ↓reduceIte] at hrun' ⊢
      refine stepRel_guard_canWrite hrun' fun hcw _ _ => ?_
      have hr_eq : ({ s with mem := maskMem s.mem keepDom } : State).readVReg128 = s.readVReg128 := rfl
      rw [hr_eq]
      have hmw := memWriteRel_simdStoreRegs (SimdMemSize.ofQ q)
        (simdInterleaveChunk q size selem vt s.readVReg128) selem vt (s.readReg64 rn) hmrefl hcw
      cases postIdx
      · exact stepRel_advancePC (stepRel_setMem hrefl hmw)
      · exact stepRel_advancePC (stepRel_writeReg64 rn _ (stepRel_setMem hrefl hmw))
    · simp only [↓reduceIte] at hrun' ⊢
      refine stepRel_guard_canRead hrun' fun hcr _ _ => ?_
      let sz := SimdMemSize.ofQ q
      change StepRel keepDom s _ _
      rcases hselem with rfl | rfl | rfl
      · simp only [(by decide : ¬(2 ≥ 3)), (by decide : ¬(2 ≥ 4)), ↓reduceIte]
        have h2 : 2 * sz.bytes = sz.bytes + sz.bytes := by omega
        rw [h2] at hcr
        obtain ⟨hcr0, hcr1⟩ := canRead_split hcr
        rw [readSimdSized_eq_of_maskMem_canRead hcr0, readSimdSized_eq_of_maskMem_canRead hcr1]
        cases postIdx
        · exact stepRel_advancePC (stepRel_writeVReg128 _ _ (stepRel_writeVReg128 _ _ hrefl))
        · exact stepRel_advancePC (stepRel_writeReg64 rn _ (stepRel_writeVReg128 _ _ (stepRel_writeVReg128 _ _ hrefl)))
      · simp only [(by decide : 3 ≥ 3), (by decide : ¬(3 ≥ 4)), ↓reduceIte]
        have h3 : 3 * sz.bytes = sz.bytes + (sz.bytes + sz.bytes) := by omega
        rw [h3] at hcr
        obtain ⟨hcr0, hcr12⟩ := canRead_split hcr
        obtain ⟨hcr1, hcr2⟩ := canRead_split hcr12
        have hcr2' : (maskMem s.mem keepDom).canRead
            (s.readReg64 rn + BitVec.ofNat 64 sz.bytes + BitVec.ofNat 64 sz.bytes) sz.bytes = true := by
          simpa [BitVec.add_assoc] using hcr2
        rw [readSimdSized_eq_of_maskMem_canRead hcr0, readSimdSized_eq_of_maskMem_canRead hcr1,
          readSimdSized_eq_of_maskMem_canRead hcr2']
        cases postIdx
        · exact stepRel_advancePC (stepRel_writeVReg128 _ _ (stepRel_writeVReg128 _ _ (stepRel_writeVReg128 _ _ hrefl)))
        · exact stepRel_advancePC (stepRel_writeReg64 rn _
            (stepRel_writeVReg128 _ _ (stepRel_writeVReg128 _ _ (stepRel_writeVReg128 _ _ hrefl))))
      · simp only [(by decide : 4 ≥ 3), (by decide : 4 ≥ 4), ↓reduceIte]
        have h4 : 4 * sz.bytes = sz.bytes + (sz.bytes + (sz.bytes + sz.bytes)) := by omega
        rw [h4] at hcr
        obtain ⟨hcr0, hcr123⟩ := canRead_split hcr
        obtain ⟨hcr1, hcr23⟩ := canRead_split hcr123
        obtain ⟨hcr2, hcr3⟩ := canRead_split hcr23
        have hcr2' : (maskMem s.mem keepDom).canRead
            (s.readReg64 rn + BitVec.ofNat 64 sz.bytes + BitVec.ofNat 64 sz.bytes) sz.bytes = true := by
          simpa [BitVec.add_assoc] using hcr2
        have hcr3' : (maskMem s.mem keepDom).canRead
            (s.readReg64 rn + BitVec.ofNat 64 sz.bytes + BitVec.ofNat 64 sz.bytes + BitVec.ofNat 64 sz.bytes)
            sz.bytes = true := by
          simpa [BitVec.add_assoc] using hcr3
        rw [readSimdSized_eq_of_maskMem_canRead hcr0, readSimdSized_eq_of_maskMem_canRead hcr1,
          readSimdSized_eq_of_maskMem_canRead hcr2', readSimdSized_eq_of_maskMem_canRead hcr3']
        cases postIdx
        · exact stepRel_advancePC (stepRel_writeVReg128 _ _
            (stepRel_writeVReg128 _ _ (stepRel_writeVReg128 _ _ (stepRel_writeVReg128 _ _ hrefl))))
        · exact stepRel_advancePC (stepRel_writeReg64 rn _ (stepRel_writeVReg128 _ _
            (stepRel_writeVReg128 _ _ (stepRel_writeVReg128 _ _ (stepRel_writeVReg128 _ _ hrefl)))))
  | simdLd1r q size rn postIdx rm vt =>
    dsimp only [execInstPure] at hrun' ⊢
    simp only [withMem_checkRegSPAligned, withMem_readReg64] at hrun' ⊢
    refine stepRel_guard_cond (by decide) hrun' fun _ hrun' => ?_
    refine stepRel_guard_canRead hrun' fun hcr _ _ => ?_
    rw [readSized_eq_of_maskMem_canRead hcr]
    cases postIdx
    · exact stepRel_advancePC (stepRel_writeVReg128 _ _ hrefl)
    · exact stepRel_advancePC (stepRel_writeReg64 _ _ (stepRel_writeVReg128 _ _ hrefl))
  | simdLd2r q size rn postIdx rm vt =>
    dsimp only [execInstPure] at hrun' ⊢
    simp only [withMem_checkRegSPAligned, withMem_readReg64] at hrun' ⊢
    refine stepRel_guard_cond (by decide) hrun' fun _ hrun' => ?_
    refine stepRel_guard_canRead hrun' fun hcr _ _ => ?_
    obtain ⟨hcr0, hcr1⟩ := canRead_two_mul hcr
    have hcr0' : (maskMem s.mem keepDom).canRead (s.readReg64 rn + 0#64) (MemWidth.ofBits size).bytes = true := by
      simpa using hcr0
    rw [readSized_eq_of_maskMem_canRead hcr0', readSized_eq_of_maskMem_canRead hcr1]
    cases postIdx
    · exact stepRel_advancePC (stepRel_writeVReg128 _ _ (stepRel_writeVReg128 _ _ hrefl))
    · exact stepRel_advancePC (stepRel_writeReg64 _ _ (stepRel_writeVReg128 _ _ (stepRel_writeVReg128 _ _ hrefl)))
  | simdLd3r q size rn postIdx rm vt =>
    dsimp only [execInstPure] at hrun' ⊢
    simp only [withMem_checkRegSPAligned, withMem_readReg64] at hrun' ⊢
    refine stepRel_guard_cond (by decide) hrun' fun _ hrun' => ?_
    refine stepRel_guard_canRead hrun' fun hcr _ _ => ?_
    let msz := MemWidth.ofBits size
    have h3 : 3 * msz.bytes = msz.bytes + (msz.bytes + msz.bytes) := by omega
    rw [h3] at hcr
    obtain ⟨hcr0, hcr12⟩ := canRead_split hcr
    obtain ⟨hcr1, hcr2⟩ := canRead_split hcr12
    have hcr0' : (maskMem s.mem keepDom).canRead (s.readReg64 rn + 0#64) msz.bytes = true := by simpa using hcr0
    have hcr2' : (maskMem s.mem keepDom).canRead
        (s.readReg64 rn + (BitVec.ofNat 64 msz.bytes + BitVec.ofNat 64 msz.bytes)) msz.bytes = true := by
      simpa [BitVec.add_assoc] using hcr2
    rw [readSized_eq_of_maskMem_canRead hcr0', readSized_eq_of_maskMem_canRead hcr1,
      readSized_eq_of_maskMem_canRead hcr2']
    cases postIdx
    · exact stepRel_advancePC (stepRel_writeVReg128 _ _ (stepRel_writeVReg128 _ _ (stepRel_writeVReg128 _ _ hrefl)))
    · exact stepRel_advancePC (stepRel_writeReg64 _ _
        (stepRel_writeVReg128 _ _ (stepRel_writeVReg128 _ _ (stepRel_writeVReg128 _ _ hrefl))))
  | simdLd4r q size rn postIdx rm vt =>
    dsimp only [execInstPure] at hrun' ⊢
    simp only [withMem_checkRegSPAligned, withMem_readReg64] at hrun' ⊢
    refine stepRel_guard_cond (by decide) hrun' fun _ hrun' => ?_
    refine stepRel_guard_canRead hrun' fun hcr _ _ => ?_
    let msz := MemWidth.ofBits size
    have h4 : 4 * msz.bytes = msz.bytes + (msz.bytes + (msz.bytes + msz.bytes)) := by omega
    rw [h4] at hcr
    obtain ⟨hcr0, hcr123⟩ := canRead_split hcr
    obtain ⟨hcr1, hcr23⟩ := canRead_split hcr123
    obtain ⟨hcr2, hcr3⟩ := canRead_split hcr23
    have hcr0' : (maskMem s.mem keepDom).canRead (s.readReg64 rn + 0#64) msz.bytes = true := by simpa using hcr0
    have hcr2' : (maskMem s.mem keepDom).canRead
        (s.readReg64 rn + (BitVec.ofNat 64 msz.bytes + BitVec.ofNat 64 msz.bytes)) msz.bytes = true := by
      simpa [BitVec.add_assoc] using hcr2
    have hcr3' : (maskMem s.mem keepDom).canRead
        (s.readReg64 rn + (BitVec.ofNat 64 msz.bytes + BitVec.ofNat 64 msz.bytes + BitVec.ofNat 64 msz.bytes))
        msz.bytes = true := by
      simpa [BitVec.add_assoc] using hcr3
    rw [readSized_eq_of_maskMem_canRead hcr0', readSized_eq_of_maskMem_canRead hcr1,
      readSized_eq_of_maskMem_canRead hcr2', readSized_eq_of_maskMem_canRead hcr3']
    cases postIdx
    · exact stepRel_advancePC (stepRel_writeVReg128 _ _
        (stepRel_writeVReg128 _ _ (stepRel_writeVReg128 _ _ (stepRel_writeVReg128 _ _ hrefl))))
    · exact stepRel_advancePC (stepRel_writeReg64 _ _ (stepRel_writeVReg128 _ _
        (stepRel_writeVReg128 _ _ (stepRel_writeVReg128 _ _ (stepRel_writeVReg128 _ _ hrefl)))))
  | dcZva rt =>
    dsimp only [execInstPure] at hrun' ⊢
    simp only [withMem_readReg64] at hrun' ⊢
    refine stepRel_guard_canWrite hrun' fun hcw _ _ => ?_
    have hmw := memWriteRel_simdStoreRegs .Q128 (fun _ => 0#128) 4 0#5 _ hmrefl hcw
    exact stepRel_advancePC (stepRel_setMem hrefl hmw)
  | ldarStlr sz isLoad rn rt =>
    dsimp only [execInstPure] at hrun' ⊢
    simp only [withMem_checkRegSPAligned, withMem_readReg64] at hrun' ⊢
    refine stepRel_guard_cond (by decide) hrun' fun _ hrun' => ?_
    refine stepRel_guard_cond (by decide) hrun' fun _ hrun' => ?_
    cases isLoad
    · simp only [Bool.false_eq_true, ↓reduceIte] at hrun' ⊢
      refine stepRel_guard_canWrite hrun' fun hcw _ _ => ?_
      exact stepRel_advancePC (stepRel_setMem hrefl (memWriteRel_writeSized _ hmrefl hcw))
    · simp only [↓reduceIte] at hrun' ⊢
      refine stepRel_guard_canRead hrun' fun hcr _ _ => ?_
      rw [readSized_eq_of_maskMem_canRead hcr]
      exact stepRel_advancePC (stepRel_writeReg _ rt _ hrefl)
  | ldxr sz _ rn rt =>
    dsimp only [execInstPure] at hrun' ⊢
    simp only [withMem_checkRegSPAligned, withMem_readReg64] at hrun' ⊢
    refine stepRel_guard_cond (by decide) hrun' fun _ hrun' => ?_
    refine stepRel_guard_cond (by decide) hrun' fun _ hrun' => ?_
    refine stepRel_guard_canRead hrun' fun hcr _ _ => ?_
    rw [readSized_eq_of_maskMem_canRead hcr]
    exact stepRel_advancePC (stepRel_writeReg _ rt _ hrefl)
  | stxr sz _ rs rn rt =>
    dsimp only [execInstPure] at hrun' ⊢
    simp only [withMem_checkRegSPAligned, withMem_readReg64] at hrun' ⊢
    refine stepRel_guard_cond (by decide) hrun' fun _ hrun' => ?_
    refine stepRel_guard_cond (by decide) hrun' fun _ hrun' => ?_
    refine stepRel_guard_canWrite hrun' fun hcw _ _ => ?_
    apply stepRel_ite
    · intro _; exact stepRel_advancePC (stepRel_writeReg .W32 rs 1#64 (stepRel_stepExclOracle hrefl))
    · intro _
      exact stepRel_advancePC (stepRel_writeReg .W32 rs 0#64
        (stepRel_setMem (stepRel_stepExclOracle hrefl) (memWriteRel_writeSized _ hmrefl hcw)))
  | ldxp sz _ rn rt rt2 =>
    dsimp only [execInstPure] at hrun' ⊢
    simp only [withMem_checkRegSPAligned, withMem_readReg64] at hrun' ⊢
    refine stepRel_guard_cond (by decide) hrun' fun _ hrun' => ?_
    refine stepRel_guard_cond (by decide) hrun' fun _ hrun' => ?_
    refine stepRel_guard_canRead hrun' fun hcr _ _ => ?_
    obtain ⟨hcr1, hcr2⟩ := canRead_two_mul hcr
    rw [readSized_eq_of_maskMem_canRead hcr1, readSized_eq_of_maskMem_canRead hcr2]
    exact stepRel_advancePC (stepRel_writeReg _ rt2 _ (stepRel_writeReg _ rt _ hrefl))
  | stxp sz _ rs rn rt rt2 =>
    dsimp only [execInstPure] at hrun' ⊢
    simp only [withMem_checkRegSPAligned, withMem_readReg64] at hrun' ⊢
    refine stepRel_guard_cond (by decide) hrun' fun _ hrun' => ?_
    refine stepRel_guard_cond (by decide) hrun' fun _ hrun' => ?_
    refine stepRel_guard_canWrite hrun' fun hcw _ _ => ?_
    obtain ⟨hcw1, hcw2⟩ := canWrite_two_mul hcw
    apply stepRel_ite
    · intro _; exact stepRel_advancePC (stepRel_writeReg .W32 rs 1#64 (stepRel_stepExclOracle hrefl))
    · intro _
      have hmw := memWriteRel_writeSized (s.readReg64 rt2)
        (memWriteRel_writeSized (s.readReg64 rt) hmrefl hcw1) hcw2
      exact stepRel_advancePC (stepRel_writeReg .W32 rs 0#64 (stepRel_setMem (stepRel_stepExclOracle hrefl) hmw))
  | cas sz _ _ rs rn rt =>
    dsimp only [execInstPure] at hrun' ⊢
    simp only [withMem_checkRegSPAligned, withMem_readReg64] at hrun' ⊢
    refine stepRel_guard_cond (by decide) hrun' fun _ hrun' => ?_
    refine stepRel_guard_cond (by decide) hrun' fun _ hrun' => ?_
    refine stepRel_guard_canReadWrite hrun' fun hcr hcw _ _ _ => ?_
    rw [readSized_eq_of_maskMem_canRead hcr]
    refine stepRel_advancePC (stepRel_writeReg _ rs _ ?_)
    apply stepRel_ite
    · intro _; exact stepRel_setMem hrefl (memWriteRel_writeSized _ hmrefl hcw)
    · intro _; exact hrefl
  | casp sz _ _ rs rs2 rn rt rt2 =>
    dsimp only [execInstPure] at hrun' ⊢
    simp only [withMem_checkRegSPAligned, withMem_readReg64, withMem_readReg] at hrun' ⊢
    refine stepRel_guard_cond (by decide) hrun' fun _ hrun' => ?_
    refine stepRel_guard_cond (by decide) hrun' fun _ hrun' => ?_
    refine stepRel_guard_canReadWrite hrun' fun hcr hcw _ _ _ => ?_
    obtain ⟨hcr1, hcr2⟩ := canRead_two_mul hcr
    obtain ⟨hcw1, hcw2⟩ := canWrite_two_mul hcw
    rw [readSized_eq_of_maskMem_canRead hcr1, readSized_eq_of_maskMem_canRead hcr2]
    refine stepRel_advancePC (stepRel_writeReg _ rs2 _ (stepRel_writeReg _ rs _ ?_))
    apply stepRel_ite
    · intro _
      exact stepRel_setMem hrefl (memWriteRel_writeSized _ (memWriteRel_writeSized _ hmrefl hcw1) hcw2)
    · intro _; exact hrefl
  | atomicRmw op sz _ _ rs rn rt =>
    dsimp only [execInstPure] at hrun' ⊢
    simp only [withMem_checkRegSPAligned, withMem_readReg64] at hrun' ⊢
    refine stepRel_guard_cond (by decide) hrun' fun _ hrun' => ?_
    refine stepRel_guard_cond (by decide) hrun' fun _ hrun' => ?_
    refine stepRel_guard_canReadWrite hrun' fun hcr hcw _ _ _ => ?_
    rw [readSized_eq_of_maskMem_canRead hcr]
    exact stepRel_advancePC (stepRel_writeReg _ rt _ (stepRel_setMem hrefl (memWriteRel_writeSized _ hmrefl hcw)))
  | ldapr sz rn rt =>
    dsimp only [execInstPure] at hrun' ⊢
    simp only [withMem_checkRegSPAligned, withMem_readReg64] at hrun' ⊢
    refine stepRel_guard_cond (by decide) hrun' fun _ hrun' => ?_
    refine stepRel_guard_cond (by decide) hrun' fun _ hrun' => ?_
    refine stepRel_guard_canRead hrun' fun hcr _ _ => ?_
    rw [readSized_eq_of_maskMem_canRead hcr]
    exact stepRel_advancePC (stepRel_writeReg _ rt _ hrefl)
  | ldapurStlur sz opc rn rt offset =>
    dsimp only [execInstPure] at hrun' ⊢
    simp only [withMem_checkRegSPAligned, withMem_readReg64] at hrun' ⊢
    refine stepRel_guard_cond (by decide) hrun' fun _ hrun' => ?_
    refine stepRel_guard_cond (by decide) hrun' fun _ hrun' => ?_
    by_cases h0 : opc == 0#2
    · simp only [h0, ↓reduceIte] at hrun' ⊢
      refine stepRel_guard_canWrite hrun' fun hcw _ _ => ?_
      exact stepRel_advancePC (stepRel_setMem hrefl (memWriteRel_writeSized _ hmrefl hcw))
    · simp only [h0, Bool.false_eq_true, ↓reduceIte] at hrun' ⊢
      refine stepRel_guard_canRead hrun' fun hcr _ _ => ?_
      by_cases h1 : opc == 1#2
      · simp only [h1, ↓reduceIte]
        rw [readSized_eq_of_maskMem_canRead hcr]
        exact stepRel_advancePC (stepRel_writeReg _ rt _ hrefl)
      · simp only [h1, Bool.false_eq_true, ↓reduceIte]
        by_cases h2 : opc == 2#2
        · simp only [h2, ↓reduceIte]
          rw [readSized_eq_of_maskMem_canRead hcr]
          exact stepRel_advancePC (stepRel_writeReg .W64 rt _ hrefl)
        · simp only [h2, Bool.false_eq_true, ↓reduceIte]
          rw [readSized_eq_of_maskMem_canRead hcr]
          exact stepRel_advancePC (stepRel_writeReg .W32 rt _ hrefl)
  | _ => cases hmem

private theorem execInstPure_masked_pure (keepDom : BitVec 64 → Prop)
    (inst : Instr) (s : State) (hpure : isMemInst inst = false) :
    StepRel keepDom s (execInstPure inst s) (execInstPure inst { s with mem := maskMem s.mem keepDom }) := by
  have hrefl := stepRel_refl keepDom s
  cases inst with
  | addSubImm w op rd rn imm12 shift12 =>
    dsimp only [execInstPure, execAddSubImm]
    simp only [withMem_readReg]
    cases (evalAddSub w op (s.readReg w rn) _ none).2 with
    | none => exact stepRel_advancePC (stepRel_writeReg w rd _ hrefl)
    | some ps => exact stepRel_advancePC (stepRel_setPState ps (stepRel_writeReg w rd _ hrefl))
  | addSubExt w op rd rn rm ext amount =>
    dsimp only [execInstPure, execAddSubExt]
    simp only [withMem_readReg, withMem_readReg64]
    cases (evalAddSub w op (s.readReg w rn) _ none).2 with
    | none => exact stepRel_advancePC (stepRel_writeReg w rd _ hrefl)
    | some ps => exact stepRel_advancePC (stepRel_setPState ps (stepRel_writeReg w rd _ hrefl))
  | addSubShift w op rd rn rm shift amount =>
    dsimp only [execInstPure, execAddSubShift]
    simp only [withMem_readReg]
    cases (evalAddSub w op (s.readReg w rn) _ none).2 with
    | none => exact stepRel_advancePC (stepRel_writeReg w rd _ hrefl)
    | some ps => exact stepRel_advancePC (stepRel_setPState ps (stepRel_writeReg w rd _ hrefl))
  | addSubCarry w op rd rn rm =>
    dsimp only [execInstPure, execAddSubCarry]
    simp only [withMem_readReg]
    cases (evalAddSub w op (s.readReg w rn) (s.readReg w rm) (some s.pstate.c)).2 with
    | none => exact stepRel_advancePC (stepRel_writeReg w rd _ hrefl)
    | some ps => exact stepRel_advancePC (stepRel_setPState ps (stepRel_writeReg w rd _ hrefl))
  | logicalImm w op rd rn mask =>
    dsimp only [execInstPure, execLogicalImm]
    simp only [withMem_readReg]
    cases (evalLogical w op (s.readReg w rn) mask s.pstate).2 with
    | none => exact stepRel_advancePC (stepRel_writeReg w rd _ hrefl)
    | some ps => exact stepRel_advancePC (stepRel_setPState ps (stepRel_writeReg w rd _ hrefl))
  | logicalShift w op rd rn rm shift amount =>
    dsimp only [execInstPure, execLogicalShift]
    simp only [withMem_readReg]
    cases (evalLogical w op (s.readReg w rn) _ s.pstate).2 with
    | none => exact stepRel_advancePC (stepRel_writeReg w rd _ hrefl)
    | some ps => exact stepRel_advancePC (stepRel_setPState ps (stepRel_writeReg w rd _ hrefl))
  | condCompareReg w isSub rn rm nzcv cond =>
    dsimp only [execInstPure, execCondCompare]
    simp only [withMem_readReg]
    apply stepRel_ite
    · intro _
      cases (evalAddSub w _ (s.readReg w rn) _ none).2 with
      | none => exact stepRel_advancePC hrefl
      | some ps => exact stepRel_advancePC (stepRel_setPState ps hrefl)
    · intro _; exact stepRel_advancePC (stepRel_setPState _ hrefl)
  | condCompareImm w isSub rn imm5 nzcv cond =>
    dsimp only [execInstPure, execCondCompare]
    simp only [withMem_readReg]
    apply stepRel_ite
    · intro _
      cases (evalAddSub w _ (s.readReg w rn) _ none).2 with
      | none => exact stepRel_advancePC hrefl
      | some ps => exact stepRel_advancePC (stepRel_setPState ps hrefl)
    · intro _; exact stepRel_advancePC (stepRel_setPState _ hrefl)
  | sysReg isRead sysreg rt =>
    dsimp only [execInstPure]
    simp only [withMem_readReg64]
    repeat (first
      | (apply stepRel_ite <;> intro _)
      | exact stepRel_advancePC (stepRel_writeReg64 _ _ hrefl)
      | exact stepRel_advancePC (stepRel_setPState _ hrefl)
      | exact stepRel_advancePC (stepRel_setFpsr _ hrefl)
      | exact stepRel_advancePC (stepRel_setDit _ hrefl)
      | exact stepRel_advancePC (stepRel_withTpidrEl0 _ hrefl)
      | exact stepRel_advancePC hrefl
      | exact stepRel_withStatus _ hrefl)
  | simdThreeSame q u size rm opcode rn rd =>
    dsimp (config := { zeta := false }) only [execInstPure]
    apply stepRel_ite
    · intro _
      rcases u with _ | _ <;> rcases size with ⟨⟨_ | _ | _ | _ | _, hlt⟩⟩ <;>
        first
        | omega
        | exact stepRel_advancePC (stepRel_writeVReg128 _ _ hrefl)
        | exact stepRel_applySimdSatResult rd _ _ hrefl
    · intro _
      repeat (first
        | (apply stepRel_ite <;> intro _)
        | exact stepRel_advancePC (stepRel_orFpsr _ (stepRel_writeVReg128 _ _ hrefl))
        | exact stepRel_advancePC (stepRel_writeVReg128 _ _ hrefl)
        | exact stepRel_applySimdSatResult rd _ _ hrefl)
  | dataProc3 w op rd rn rm ra =>
    dsimp only [execInstPure, execDataProc3]
    cases op <;> (try cases w) <;>
      (try rw [withMem_readReg32]; try rw [withMem_readReg32]; try rw [withMem_readReg32];
       try rw [withMem_readReg64]; try rw [withMem_readReg64]; try rw [withMem_readReg64];
       exact stepRel_advancePC (stepRel_writeReg _ rd _ hrefl))
  | fmovGprVec sf ftype rmode opcode rn rd =>
    dsimp (config := { zeta := false }) only [execInstPure]
    simp only [withMem_readReg32, withMem_readReg64, withMem_readVReg32, withMem_readVReg64, withMem_readVReg128]
    repeat (first
      | (apply stepRel_ite <;> intro _)
      | (apply stepRel_advancePC
         try apply stepRel_orFpsr
         first
         | (with_reducible apply stepRel_writeReg32; exact hrefl)
         | (with_reducible apply stepRel_writeReg64; exact hrefl)
         | (with_reducible apply stepRel_writeVReg32; exact hrefl)
         | (with_reducible apply stepRel_writeVReg64; exact hrefl)
         | (with_reducible apply stepRel_writeVReg128; exact hrefl))
      | exact stepRel_withStatus _ hrefl)
  | simdImmShift q op immh immb opc rn rd =>
    dsimp (config := { zeta := false }) only [execInstPure]
    apply stepRel_ite
    · intro _
      dsimp only
      repeat (first
        | (apply stepRel_ite <;> intro _)
        | (with_reducible apply stepRel_advancePC; with_reducible apply stepRel_writeVReg128; exact hrefl)
        | exact stepRel_applySimdResult rd _ hrefl)
    · intro _
      apply stepRel_ite; · intro _; exact stepRel_advancePC (stepRel_writeVReg128 _ _ hrefl)
      intro _; apply stepRel_ite; · intro _; exact stepRel_advancePC (stepRel_writeVReg128 _ _ hrefl)
      intro _; apply stepRel_ite; · intro _; exact stepRel_advancePC (stepRel_writeVReg128 _ _ hrefl)
      intro _; apply stepRel_ite
      · intro _; exact stepRel_advancePC (stepRel_writeVReg128 _ _ hrefl)
      · intro _; exact stepRel_applySimdSatResult rd _ _ hrefl
  | simdInsDup q op imm5 imm4 rn rd =>
    dsimp (config := { zeta := false }) only [execInstPure]
    simp only [withMem_readReg64, withMem_readVReg128]
    apply stepRel_ite; · intro _; exact stepRel_withStatus _ hrefl
    intro _
    repeat (first
      | (apply stepRel_ite <;> intro _)
      | (apply stepRel_advancePC
         first
         | (with_reducible apply stepRel_writeVReg128; exact hrefl)
         | (apply stepRel_writeReg; exact hrefl))
      | exact stepRel_withStatus _ hrefl)
  | simdTwoRegMisc q u size opcode rn rd =>
    dsimp (config := { zeta := false }) only [execInstPure]
    repeat (first
      | (apply stepRel_ite <;> intro _)
      | exact stepRel_advancePC (stepRel_writeVReg128 _ _ hrefl)
      | exact stepRel_applySimdSatResult rd _ _ hrefl)
  | simdAcrossLanes q u size opcode rn rd =>
    dsimp (config := { zeta := false }) only [execInstPure]
    repeat (first
      | (apply stepRel_ite <;> intro _)
      | exact stepRel_advancePC (stepRel_writeVReg128 _ _ hrefl)
      | exact stepRel_withStatus _ hrefl)
  | simdPermute q size rm opcode rn rd =>
    dsimp (config := { zeta := false }) only [execInstPure]
    apply stepRel_ite
    · intro _; exact stepRel_advancePC (stepRel_writeVReg128 _ _ hrefl)
    · intro _; apply stepRel_ite
      · intro _; exact stepRel_advancePC (stepRel_writeVReg128 _ _ hrefl)
      · intro _; exact stepRel_withStatus _ hrefl
  | simdTbl q rm len isTbx rn rd =>
    dsimp (config := { zeta := false }) only [execInstPure]
    exact stepRel_advancePC (stepRel_writeVReg128 _ _ hrefl)
  | cryptoSha2Reg opcode rn rd =>
    dsimp only [execInstPure]; exact stepRel_applySimdResult rd _ hrefl
  | cryptoSha3Reg opcode rm rn rd =>
    dsimp only [execInstPure]; exact stepRel_applySimdResult rd _ hrefl
  | simdElem op =>
    dsimp only [execInstPure]; rcases op.regs with ⟨rm, rn, rd⟩
    exact stepRel_applySimdSatResult rd _ _ hrefl
  | simdScalar op =>
    dsimp only [execInstPure]; rcases op.regs with ⟨rm, rn, rd⟩
    exact stepRel_applySimdSatResult rd _ _ hrefl
  | nop => dsimp only [execInstPure]; exact stepRel_advancePC hrefl
  | hint _ => dsimp only [execInstPure]; exact stepRel_advancePC hrefl
  | barrier _ _ => dsimp only [execInstPure]; exact stepRel_advancePC hrefl
  | prfm _ _ => dsimp only [execInstPure]; exact stepRel_advancePC hrefl
  | prfmLit _ _ => dsimp only [execInstPure]; exact stepRel_advancePC hrefl
  | msrDitImm _ => dsimp only [execInstPure]; exact stepRel_advancePC (stepRel_setDit _ hrefl)
  | udf _ => dsimp only [execInstPure]; exact stepRel_setStatus _ hrefl
  | system _ _ =>
    dsimp only [execInstPure]
    apply stepRel_ite
    · intro _; apply stepRel_ite <;> (intro _; exact stepRel_setStatus _ hrefl)
    · intro _; exact stepRel_setStatus _ hrefl
  | b _ => dsimp only [execInstPure]; exact stepRel_setPC _ hrefl
  | bl _ => dsimp only [execInstPure]; exact stepRel_setPC _ (stepRel_writeReg64 _ _ hrefl)
  | br _ => dsimp only [execInstPure]; rw [withMem_readReg64]; exact stepRel_setPC _ hrefl
  | ret _ => dsimp only [execInstPure]; rw [withMem_readReg64]; exact stepRel_setPC _ hrefl
  | blr _ =>
    dsimp only [execInstPure]; rw [withMem_readReg64]
    exact stepRel_setPC _ (stepRel_writeReg64 _ _ hrefl)
  | adr _ _ _ => dsimp only [execInstPure]; exact stepRel_advancePC (stepRel_writeReg64 _ _ hrefl)
  | moveWide _ _ _ _ _ =>
    dsimp only [execInstPure, execMoveWide]; try rw [withMem_readReg]
    exact stepRel_advancePC (stepRel_writeReg _ _ _ hrefl)
  | bitfield _ _ _ _ _ _ =>
    dsimp only [execInstPure, execBitfield]; rw [withMem_readReg, withMem_readReg]
    exact stepRel_advancePC (stepRel_writeReg _ _ _ hrefl)
  | extr w _ _ _ _ =>
    dsimp only [execInstPure]
    cases w
    · dsimp only; rw [withMem_readReg32, withMem_readReg32]
      exact stepRel_advancePC (stepRel_writeReg _ _ _ hrefl)
    · dsimp only; rw [withMem_readReg64, withMem_readReg64]
      exact stepRel_advancePC (stepRel_writeReg _ _ _ hrefl)
  | condSelect _ _ _ _ _ _ =>
    dsimp only [execInstPure, execCondSelect]
    rw [withMem_readReg, withMem_readReg]
    exact stepRel_advancePC (stepRel_writeReg _ _ _ hrefl)
  | dataProc1 _ _ _ _ =>
    dsimp only [execInstPure, execDataProc1]; rw [withMem_readReg]
    exact stepRel_advancePC (stepRel_writeReg _ _ _ hrefl)
  | dataProc2 _ _ _ _ _ =>
    dsimp only [execInstPure, execDataProc2]; rw [withMem_readReg, withMem_readReg]
    exact stepRel_advancePC (stepRel_writeReg _ _ _ hrefl)
  | crc32 _ _ _ _ _ =>
    dsimp only [execInstPure]; rw [withMem_readReg32, withMem_readReg64]
    exact stepRel_advancePC (stepRel_writeReg32 _ _ hrefl)
  | aes _ _ _ => dsimp only [execInstPure]; exact stepRel_advancePC (stepRel_writeVReg128 _ _ hrefl)
  | simdPmull _ _ _ _ _ =>
    dsimp only [execInstPure]; exact stepRel_advancePC (stepRel_writeVReg128 _ _ hrefl)
  | cryptoSha512Reg2 _ _ =>
    dsimp only [execInstPure]; exact stepRel_advancePC (stepRel_writeVReg128 _ _ hrefl)
  | cryptoXar _ _ _ _ =>
    dsimp only [execInstPure]; exact stepRel_advancePC (stepRel_writeVReg128 _ _ hrefl)
  | cryptoSha512Reg3 _ _ _ _ =>
    dsimp only [execInstPure]; exact stepRel_advancePC (stepRel_writeVReg128 _ _ hrefl)
  | cryptoSha3FourReg _ _ _ _ _ =>
    dsimp only [execInstPure]; exact stepRel_advancePC (stepRel_writeVReg128 _ _ hrefl)
  | simdAddpScalar _ _ =>
    dsimp only [execInstPure]; exact stepRel_advancePC (stepRel_writeVReg64 _ _ hrefl)
  | simdShlScalar _ _ _ =>
    dsimp only [execInstPure]; exact stepRel_advancePC (stepRel_writeVReg64 _ _ hrefl)
  | simdFmulElem2s _ _ _ _ =>
    dsimp only [execInstPure]; exact stepRel_advancePC (stepRel_orFpsr _ (stepRel_writeVReg64 _ _ hrefl))
  | bCond _ _ =>
    dsimp only [execInstPure]
    apply stepRel_ite
    · intro _; exact stepRel_setPC _ hrefl
    · intro _; exact stepRel_advancePC hrefl
  | cbz _ _ _ _ =>
    dsimp only [execInstPure]; rw [withMem_readReg]
    apply stepRel_ite
    · intro _; exact stepRel_setPC _ hrefl
    · intro _; exact stepRel_advancePC hrefl
  | tbz _ _ _ _ _ =>
    dsimp only [execInstPure]; rw [withMem_readReg64]
    apply stepRel_ite
    · intro _; exact stepRel_setPC _ hrefl
    · intro _; exact stepRel_advancePC hrefl
  | fpImm _ _ _ =>
    dsimp only [execInstPure]
    apply stepRel_ite; · intro _; exact stepRel_advancePC (stepRel_writeVReg32 _ _ hrefl)
    intro _; apply stepRel_ite; · intro _; exact stepRel_advancePC (stepRel_writeVReg64 _ _ hrefl)
    intro _; exact stepRel_withStatus _ hrefl
  | fpCondSelect _ _ _ _ _ =>
    dsimp (config := { zeta := false }) only [execInstPure]
    apply stepRel_ite
    · intro _; exact stepRel_advancePC (stepRel_writeVReg32 _ _ hrefl)
    · intro _; apply stepRel_ite
      · intro _; exact stepRel_advancePC (stepRel_writeVReg64 _ _ hrefl)
      · intro _; exact stepRel_withStatus _ hrefl
  | fpCondCompare _ _ _ _ _ _ =>
    dsimp (config := { zeta := false }) only [execInstPure]
    apply stepRel_ite
    · intro _; exact stepRel_advancePC (stepRel_orFpsr _ (stepRel_setPState _ hrefl))
    · intro _; apply stepRel_ite
      · intro _; exact stepRel_advancePC (stepRel_orFpsr _ (stepRel_setPState _ hrefl))
      · intro _; exact stepRel_withStatus _ hrefl
  | fpCompare _ _ _ _ _ =>
    dsimp (config := { zeta := false }) only [execInstPure]
    apply stepRel_ite
    · intro _; apply stepRel_ite
      · intro _; exact stepRel_advancePC (stepRel_orFpsr _ (stepRel_setPState _ hrefl))
      · intro _; apply stepRel_ite
        · intro _; exact stepRel_advancePC (stepRel_orFpsr _ (stepRel_setPState _ hrefl))
        · intro _; exact stepRel_withStatus _ hrefl
    · intro _; exact stepRel_withStatus _ hrefl
  | fpDataProc2 _ _ _ _ _ =>
    dsimp (config := { zeta := false }) only [execInstPure]
    apply stepRel_ite
    · intro _; apply stepRel_ite
      · intro _; exact stepRel_advancePC (stepRel_orFpsr _ (stepRel_writeVReg32 _ _ hrefl))
      · intro _; apply stepRel_ite
        · intro _; exact stepRel_advancePC (stepRel_orFpsr _ (stepRel_writeVReg64 _ _ hrefl))
        · intro _; exact stepRel_withStatus _ hrefl
    · intro _; exact stepRel_withStatus _ hrefl
  | fpDataProc3 _ _ _ _ _ _ _ =>
    dsimp (config := { zeta := false }) only [execInstPure]
    apply stepRel_ite
    · intro _; exact stepRel_advancePC (stepRel_orFpsr _ (stepRel_writeVReg32 _ _ hrefl))
    · intro _; apply stepRel_ite
      · intro _; exact stepRel_advancePC (stepRel_orFpsr _ (stepRel_writeVReg64 _ _ hrefl))
      · intro _; exact stepRel_withStatus _ hrefl
  | fpDataProc1 _ _ _ _ =>
    dsimp (config := { zeta := false }) only [execInstPure]
    simp only [withMem_readVReg32, withMem_readVReg64]
    repeat (first
      | (apply stepRel_ite <;> intro _)
      | (apply stepRel_advancePC
         try apply stepRel_orFpsr
         first
         | (with_reducible apply stepRel_writeVReg32; exact hrefl)
         | (with_reducible apply stepRel_writeVReg64; exact hrefl))
      | exact stepRel_withStatus _ hrefl)
  | fpFixedConv _ _ _ _ _ _ _ =>
    dsimp (config := { zeta := false }) only [execInstPure]
    simp only [withMem_readReg32, withMem_readReg64, withMem_readVReg32, withMem_readVReg64]
    repeat (first
      | (apply stepRel_ite <;> intro _)
      | (apply stepRel_advancePC
         try apply stepRel_orFpsr
         first
         | (with_reducible apply stepRel_writeReg32; exact hrefl)
         | (with_reducible apply stepRel_writeReg64; exact hrefl)
         | (with_reducible apply stepRel_writeVReg32; exact hrefl)
         | (with_reducible apply stepRel_writeVReg64; exact hrefl))
      | exact stepRel_withStatus _ hrefl)
  | simdExt _ _ _ _ _ =>
    dsimp (config := { zeta := false }) only [execInstPure]
    apply stepRel_ite; · intro _; exact stepRel_withStatus _ hrefl
    intro _; apply stepRel_ite
    · intro _; exact stepRel_advancePC (stepRel_writeVReg128 _ _ hrefl)
    · intro _; exact stepRel_advancePC (stepRel_writeVReg64 _ _ hrefl)
  | simdDupScalar _ _ _ =>
    dsimp only [execInstPure]
    apply stepRel_ite; · intro _; exact stepRel_withStatus _ hrefl
    intro _; exact stepRel_advancePC (stepRel_writeVReg128 _ _ hrefl)
  | simdThreeDiff _ _ _ _ _ _ _ =>
    dsimp only [execInstPure]
    apply stepRel_ite; · intro _; exact stepRel_withStatus _ hrefl
    intro _; exact stepRel_advancePC (stepRel_writeVReg128 _ _ hrefl)
  | simdFabdScalar _ _ _ _ =>
    dsimp (config := { zeta := false }) only [execInstPure]
    apply stepRel_ite
    · intro _; exact stepRel_advancePC (stepRel_orFpsr _ (stepRel_writeVReg64 _ _ hrefl))
    · intro _; exact stepRel_advancePC (stepRel_orFpsr _ (stepRel_writeVReg32 _ _ hrefl))
  | simdIntToFpScalar _ _ _ _ =>
    dsimp (config := { zeta := false }) only [execInstPure]
    apply stepRel_ite
    · intro _; exact stepRel_advancePC (stepRel_orFpsr _ (stepRel_writeVReg64 _ _ hrefl))
    · intro _; exact stepRel_advancePC (stepRel_orFpsr _ (stepRel_writeVReg32 _ _ hrefl))
  | simdFpToIntScalar _ _ _ _ =>
    dsimp (config := { zeta := false }) only [execInstPure]
    apply stepRel_ite
    · intro _; exact stepRel_advancePC (stepRel_orFpsr _ (stepRel_writeVReg64 _ _ hrefl))
    · intro _; exact stepRel_advancePC (stepRel_orFpsr _ (stepRel_writeVReg32 _ _ hrefl))
  | simdFaddpScalar _ _ _ =>
    dsimp (config := { zeta := false }) only [execInstPure]
    apply stepRel_ite
    · intro _; exact stepRel_advancePC (stepRel_orFpsr _ (stepRel_writeVReg64 _ _ hrefl))
    · intro _; exact stepRel_advancePC (stepRel_orFpsr _ (stepRel_writeVReg32 _ _ hrefl))
  | _ => exact Bool.noConfusion hpure

private theorem execInstPure_masked_step (keepDom : BitVec 64 → Prop)
    (inst : Instr) (s : State)
    (hrun' : (execInstPure inst { s with mem := maskMem s.mem keepDom }).status = .Running) :
    StepRel keepDom s (execInstPure inst s) (execInstPure inst { s with mem := maskMem s.mem keepDom }) := by
  cases hm : isMemInst inst with
  | true => exact execInstPure_masked_mem keepDom inst s hm hrun'
  | false => exact execInstPure_masked_pure keepDom inst s hm

/-! ## 4. Masked-Substate Non-Syscall Frame Theorem -/

private theorem stepReaches_running_of_post_running {prog : Program} {Q : State → Prop} {s : State}
    (hQ : ∀ sf, Q sf → sf.status = .Running)
    (hr : StepReaches prog Q s) : s.status = .Running := by
  cases hr with
  | here h => exact hQ _ h
  | step hrun _ _ => exact hrun

/-- Weaken the postcondition of `StepReaches`. -/
theorem stepReaches_mono {prog : Program} {Q₁ Q₂ : State → Prop} {s : State}
    (himp : ∀ sf, Q₁ sf → Q₂ sf)
    (hr : StepReaches prog Q₁ s) :
    StepReaches prog Q₂ s := by
  induction hr with
  | here h => exact .here (himp _ h)
  | step hrun hprog _ ih => exact .step hrun hprog ih

/-- Monadic bind / sequential composition for `StepReaches`. -/
theorem stepReaches_bind {prog : Program} {Q₁ Q₂ : State → Prop} {s : State}
    (h1 : StepReaches prog Q₁ s)
    (h2 : ∀ sf, Q₁ sf → StepReaches prog Q₂ sf) :
    StepReaches prog Q₂ s := by
  induction h1 with
  | here h => exact h2 _ h
  | step hrun hprog _ ih => exact .step hrun hprog ih

private theorem stepReaches_lift_masked_nosvc_aux {keepDom : BitVec 64 → Prop} {Q_sub : State → Prop}
    (hQ_run : ∀ sf_sub, Q_sub sf_sub → sf_sub.status = .Running)
    {s_sub : State}
    (hreach : StepReaches Program.pureMem Q_sub s_sub) :
    ∀ s : State,
      s_sub = { s with mem := maskMem s.mem keepDom } →
      NoSvcInMem (maskMem s.mem keepDom) →
      StepReaches Program.pureMem
        (fun sf => ∃ sf_sub, Q_sub sf_sub ∧
          MaskedPostRel keepDom (writableIn s.mem keepDom) s sf sf_sub)
        s := by
  induction hreach with
  | @here s_sub hdone =>
    intro s heq _
    subst heq
    exact .here ⟨_, hdone, maskedPostRel_refl keepDom s⟩
  | @step s_sub hrun_sub _ hnext_sub ih =>
    intro s heq hns
    subst heq
    have hrun_real : s.status = .Running := hrun_sub
    cases hfetch_sub : Program.pureMem.fetchMem (maskMem s.mem keepDom) s.pc with
    | none =>
      have hhalt : Step Program.pureMem { s with mem := maskMem s.mem keepDom }
          { ({ s with mem := maskMem s.mem keepDom } : State) with status := .Halted } :=
        Step.halt_unmapped hrun_sub hfetch_sub
      have hbad := stepReaches_running_of_post_running hQ_run (hnext_sub _ hhalt)
      cases hbad
    | some inst =>
      obtain ⟨halign, hce, hdec⟩ := fetchMem_some_parts hfetch_sub
      have hne_svc : inst ≠ .system false 0#16 := fun hsvc =>
        hns s.pc halign hce (hsvc ▸ hdec)
      have hstep_sub : Step Program.pureMem { s with mem := maskMem s.mem keepDom }
          (execInstPure inst { s with mem := maskMem s.mem keepDom }) :=
        Step.exec hrun_sub hfetch_sub hne_svc
      have hreach_sub' := hnext_sub _ hstep_sub
      have hrun_sub' : (execInstPure inst { s with mem := maskMem s.mem keepDom }).status = .Running :=
        stepReaches_running_of_post_running hQ_run hreach_sub'
      have hstep_rel := execInstPure_masked_step keepDom inst s hrun_sub'
      have hns' : NoSvcInMem (maskMem (execInstPure inst s).mem keepDom) :=
        noSvcInMem_of_maskedPostRel hns hstep_rel
      have hfetch_real : Program.pureMem.fetchMem s.mem s.pc = some inst :=
        fetchMem_of_maskMem hfetch_sub
      have hstep_real : Step Program.pureMem s (execInstPure inst s) :=
        Step.exec hrun_real hfetch_real hne_svc
      refine StepReaches.step hrun_real ⟨_, hstep_real⟩ ?_
      intro s1 hs1
      cases hs1 with
      | halt_unmapped _ hf => rw [hfetch_real] at hf; cases hf
      | exec_svc _ hf _ =>
        rw [hfetch_real] at hf
        injection hf with hinst
        exact absurd hinst hne_svc
      | @exec inst' _ hf _ =>
        rw [hfetch_real] at hf
        injection hf with hinst
        subst hinst
        have hih := ih _ hstep_sub (execInstPure inst s) hstep_rel.sub_eq hns'
        refine stepReaches_mono (fun sf ⟨sf_sub, hq, hrel_rest⟩ =>
          ⟨sf_sub, hq, maskedPostRel_trans hstep_rel hrel_rest⟩) hih

/-- Core Masked-Substate Non-Syscall Frame Theorem over a single domain `keepDom`: lifts any
    non-faulting `StepReaches Program.pureMem` derivation on `{ s0 with mem := maskMem s0.mem keepDom }`
    back to the full state `s0`, preserving all Linux OS state and every memory cell outside
    `writableIn s0.mem keepDom`. -/
theorem stepReaches_lift_masked_nosvc_core
    {s0 : State} {keepDom : BitVec 64 → Prop} {Q_sub : State → Prop}
    (hQ_run : ∀ sf_sub, Q_sub sf_sub → sf_sub.status = .Running)
    (hns : NoSvcInMem (maskMem s0.mem keepDom))
    (hreach : StepReaches Program.pureMem Q_sub { s0 with mem := maskMem s0.mem keepDom }) :
    StepReaches Program.pureMem
      (fun sf => ∃ sf_sub, Q_sub sf_sub ∧
        MaskedPostRel keepDom (writableIn s0.mem keepDom) s0 sf sf_sub)
      s0 :=
  stepReaches_lift_masked_nosvc_aux hQ_run hreach s0 rfl hns

/-- Masked-Substate Non-Syscall Frame Theorem split into frozen (`frozenDom`, non-writable,
    `NoSvcInMem`) and precondition (`preDom`, non-executable, with writable subset `writableDom`)
    domains: lifts `StepReaches Program.pureMem Q_sub` on `s0_sub` to `s0`, preserving all Linux
    OS state and every memory cell outside `writableDom`. -/
theorem stepReaches_lift_masked_nosvc
    {s0 : State} {frozenDom preDom writableDom : BitVec 64 → Prop} {Q_sub : State → Prop}
    (hQ_run : ∀ sf_sub, Q_sub sf_sub → sf_sub.status = .Running)
    (hfrozen_nw : ∀ a, frozenDom a → (s0.mem.perm a).w = false)
    (hpre_nx : ∀ a, preDom a → (s0.mem.perm a).x = false)
    (hwritable : ∀ a, preDom a → (s0.mem.perm a).w = true → writableDom a)
    (hns : NoSvcInMem (maskMem s0.mem frozenDom))
    (hreach : StepReaches Program.pureMem Q_sub
      { s0 with mem := maskMem s0.mem (fun a => frozenDom a ∨ preDom a) }) :
    StepReaches Program.pureMem
      (fun sf => ∃ sf_sub, Q_sub sf_sub ∧
        MaskedPostRel (fun a => frozenDom a ∨ preDom a) writableDom s0 sf sf_sub)
      s0 := by
  have hns_union : NoSvcInMem (maskMem s0.mem (fun a => frozenDom a ∨ preDom a)) :=
    noSvcInMem_maskMem_union hns hpre_nx
  have hcore := stepReaches_lift_masked_nosvc_core hQ_run hns_union hreach
  refine stepReaches_mono (fun sf ⟨sf_sub, hq, hrel⟩ => ⟨sf_sub, hq, hrel.mono_writable ?_⟩) hcore
  intro a ⟨hkeep, hw, _⟩
  rcases hkeep with hf | hp
  · rw [hfrozen_nw a hf] at hw; cases hw
  · exact hwritable a hp hw

/-! ## 5. `AbiCallOk` Masked-Substate Hoare Hook Bridge -/

private theorem gh_disjoint_empty_right (h : GroundHeap) : h.Disjoint GroundHeap.empty :=
  ⟨fun _ => Or.inr (Or.inl rfl), fun _ => Or.inr rfl, fun _ _ => Or.inr rfl,
   fun _ _ _ _ hv => by rcases hv with ⟨_, h⟩ | ⟨h, _⟩ <;> nomatch h⟩

private theorem gh_union_empty_right (h : GroundHeap) : h.union GroundHeap.empty = h := by
  apply GroundHeap.ext
  · funext a; dsimp only [GroundHeap.union, GroundHeap.empty]; cases h.phys a <;> rfl
  · funext γ; dsimp only [GroundHeap.union, GroundHeap.empty]; cases h.auth γ <;> rfl
  · funext γ k; dsimp only [GroundHeap.union, GroundHeap.empty]; cases h.frag γ k <;> rfl

/-- General `AbiCallOk .sysv` masked-substate bridge with an initial basic update `P_pre ⊢ |==> ...`
    (supporting ghost allocation and `tpidrOwn_persist` for `ErrnoOwn`). -/
theorem abiCallOk_stepReaches_nosvc_bupd
    {s0 : State} {entryPc : BitVec 64} {cap : Nat}
    {frozenDom : BitVec 64 → Bool} {preDom writableDom : BitVec 64 → Prop}
    {ctx P_pre : SepProp} {spec : AbiSpec} {h_pre : GroundHeap}
    [hns_post : ∀ rb', SepNoStop (spec.post (MachineRegs.ofState s0) rb')]
    (hrun : s0.status = .Running)
    (hpc : s0.pc = entryPc)
    (hsp16 : s0.sp.toNat % 16 = 0)
    (hcap : spec.stackNeed ≤ cap)
    (hva : UserVaMappedMem s0.mem)
    (hsig : SigStateInvState s0)
    (hfrozen : ∀ a, frozenDom a = true →
      (s0.mem.perm a = some Perm.rx ∨ s0.mem.perm a = some Perm.ro) ∧
      s0.mem.isLazyFree a = false)
    (hpre_nx : ∀ a, preDom a → (s0.mem.perm a).x = false)
    (hwritable : ∀ a, preDom a → (s0.mem.perm a).w = true → writableDom a)
    (hns_svc : NoSvcInMem (maskMem s0.mem (fun a => frozenDom a = true)))
    (hctx : memPool (maskMem s0.mem (fun a => frozenDom a = true ∨ preDom a)) frozenDom ⊢ |==> ctx)
    (hm_pre : h_pre.Matches (maskMem s0.mem (fun a => frozenDom a = true ∨ preDom a)))
    (hpre : GroundHoldsAt
      { s0 with mem := maskMem s0.mem (fun a => frozenDom a = true ∨ preDom a) }
      h_pre P_pre)
    (hbupd : P_pre ⊢ |==> (StackBelow s0.sp cap ∗ spec.pre (MachineRegs.ofState s0)))
    (hcall : AbiCallOk (fun _ => False) entryPc ctx spec .sysv) :
    StepReaches Program.pureMem (fun sf =>
      let keepDom : BitVec 64 → Prop := fun a => frozenDom a = true ∨ preDom a
      let sf_sub : State := { sf with mem := maskMem sf.mem keepDom }
      ∃ h_post : GroundHeap,
        MaskedPostRel keepDom writableDom s0 sf sf_sub ∧
        sf.status = .Running ∧
        sf.pc = s0.readReg64 Reg.x30 ∧
        CalleeSavedPreserved (MachineRegs.ofState s0) (MachineRegs.ofState sf) ∧
        UserVaMappedMem sf.mem ∧
        SigStateInvState sf ∧
        h_post.Matches sf_sub.mem ∧
        GroundHoldsAt sf_sub h_post
          (StackBelow s0.sp cap ∗ spec.post (MachineRegs.ofState s0) (MachineRegs.ofState sf)))
      s0 := by
  let keepDom : BitVec 64 → Prop := fun a => frozenDom a = true ∨ preDom a
  let s0_sub : State := { s0 with mem := maskMem s0.mem keepDom }
  have hrb_eq : MachineRegs.ofState s0_sub = MachineRegs.ofState s0 := rfl
  have hsp_eq : s0_sub.sp = s0.sp := rfl
  have hva_sub : UserVaMappedMem s0_sub.mem := userVaMappedMem_maskMem hva
  have hsig_sub : SigStateInvState s0_sub := hsig
  have hfrozen_sub : ∀ a, frozenDom a = true →
      (s0_sub.mem.perm a = some Perm.rx ∨ s0_sub.mem.perm a = some Perm.ro) ∧
      s0_sub.mem.isLazyFree a = false := by
    intro a ha
    have hkd : keepDom a := Or.inl ha
    rw [maskMem_perm_of_mem hkd, maskMem_isLazyFree_of_mem hkd]
    exact hfrozen a ha
  have hfrozen_nw : ∀ a, frozenDom a = true → (s0.mem.perm a).w = false := by
    intro a ha
    rcases (hfrozen a ha).1 with h | h <;> rw [h] <;> rfl
  have hd_empty : h_pre.Disjoint GroundHeap.empty := gh_disjoint_empty_right h_pre
  have hm_union : (h_pre.union GroundHeap.empty).Matches s0_sub.mem := by
    rwa [gh_union_empty_right]
  have hpre_bupd :
      (ctx ∗ regsOwn (MachineRegs.ofState s0_sub) ∗ P_pre) ⊢
        |==> (ctx ∗ regsOwn (MachineRegs.ofState s0_sub) ∗
          StackBelow (MachineRegs.ofState s0_sub).sp cap ∗
          spec.pre (MachineRegs.ofState s0_sub)) := by
    refine Entails.trans
      (sepConj_mono (Entails.refl _) (sepConj_mono (Entails.refl _) hbupd)) ?_
    refine Entails.trans (sepConj_mono (Entails.refl _) (bupd_frame_l _ _)) ?_
    exact bupd_frame_l _ _
  haveI : ∀ (_pc' : BitVec 64) (rb' : MachineRegs),
      SepNoStop (StackBelow s0.sp cap ∗ spec.post (MachineRegs.ofState s0) rb') :=
    fun _ rb' => @sepNoStop_sepConj _ _ (sepNoStop_stackBelow _ _) (hns_post rb')
  have hreaches :
      Reaches (fun _ => False) entryPc
        (ctx ∗ regsOwn (MachineRegs.ofState s0_sub) ∗ P_pre)
        (fun pc' => ∃ₛ rb',
          ⌜pc' = (MachineRegs.ofState s0).x30 ∧
            CalleeSavedPreserved (MachineRegs.ofState s0) rb'⌝ ∗
          regsOwn rb' ∗
          (StackBelow s0.sp cap ∗ spec.post (MachineRegs.ofState s0) rb')) := by
    refine Reaches.bupd_left hpre_bupd ?_
    have hraw := hcall (MachineRegs.ofState s0_sub) cap hsp16 hcap
    refine Reaches.mono_post (fun pc' => ?_) hraw
    rw [sepExists_sepConj_right]
    refine sepExists_elim fun rb' => ?_
    refine Entails.trans ?_ (sepExists_intro _ rb')
    rw [← sepConj_assoc ⌜pc' = _⌝, pure_sepConj_pure]
    exact sepConj_mono (pure_elim fun ⟨hpc', hcs⟩ => pure_intro ⟨hpc', hcs⟩) (Entails.refl _)
  have hreach_sub :=
    Reaches.ground_adequacy_stepReaches
      (s0 := s0_sub) (h_pre := h_pre) (h_frame := GroundHeap.empty)
      (hrun := hrun) (hpc := hpc) (hva := hva_sub) (hsig := hsig_sub)
      (hd := hd_empty) (hm := hm_union)
      (hfrozen := hfrozen_sub) (hctx := hctx) (hpre := hpre)
      hreaches
  have hlifted :=
    stepReaches_lift_masked_nosvc
      (s0 := s0) (frozenDom := fun a => frozenDom a = true)
      (preDom := preDom) (writableDom := writableDom)
      (hQ_run := fun _ ⟨_, hst, _⟩ => hst)
      hfrozen_nw hpre_nx hwritable hns_svc hreach_sub
  refine stepReaches_mono ?_ hlifted
  intro sf ⟨sf_sub, ⟨h_post, hsf_sub_run, ⟨hsf_sub_pc, hcs_sub⟩, _, hm_post_u, hpost_at⟩, hrel⟩
  have hsf_sub_eq : sf_sub = { sf with mem := maskMem sf.mem keepDom } := hrel.sub_eq
  have hm_post : h_post.Matches sf_sub.mem := by rwa [gh_union_empty_right] at hm_post_u
  have hsf_run : sf.status = .Running := hrel.status_eq.trans hsf_sub_run
  have hsf_pc : sf.pc = s0.readReg64 Reg.x30 := by
    have hx30 : (MachineRegs.ofState s0).x30 = s0.readReg64 Reg.x30 := rfl
    exact hrel.pc_eq.trans (hsf_sub_pc.trans hx30)
  have hcs : CalleeSavedPreserved (MachineRegs.ofState s0) (MachineRegs.ofState sf) := by
    rwa [hrel.machineRegs_eq]
  have hpost_sf : GroundHoldsAt { sf with mem := maskMem sf.mem keepDom } h_post
      (StackBelow s0.sp cap ∗ spec.post (MachineRegs.ofState s0) (MachineRegs.ofState sf)) := by
    rw [hrel.machineRegs_eq, ← hsf_sub_eq]
    exact hpost_at
  refine ⟨h_post, hsf_sub_eq ▸ hrel, hsf_run, hsf_pc, hcs,
    hrel.userVaMapped hva, hrel.sigStateInv hsig, hsf_sub_eq ▸ hm_post, hpost_sf⟩

/-- Direct `AbiCallOk .sysv` masked-substate bridge: lifts a verified `AbiCallOk` contract directly
    onto full `Arm64.State` execution (`StepReaches Program.pureMem`), preserving all non-`writableDom`
    memory and all Linux process state. -/
theorem abiCallOk_stepReaches_nosvc
    {s0 : State} {entryPc : BitVec 64} {cap : Nat}
    {frozenDom : BitVec 64 → Bool} {preDom writableDom : BitVec 64 → Prop}
    {ctx : SepProp} {spec : AbiSpec} {h_pre : GroundHeap}
    [hns_post : ∀ rb', SepNoStop (spec.post (MachineRegs.ofState s0) rb')]
    (hrun : s0.status = .Running)
    (hpc : s0.pc = entryPc)
    (hsp16 : s0.sp.toNat % 16 = 0)
    (hcap : spec.stackNeed ≤ cap)
    (hva : UserVaMappedMem s0.mem)
    (hsig : SigStateInvState s0)
    (hfrozen : ∀ a, frozenDom a = true →
      (s0.mem.perm a = some Perm.rx ∨ s0.mem.perm a = some Perm.ro) ∧
      s0.mem.isLazyFree a = false)
    (hpre_nx : ∀ a, preDom a → (s0.mem.perm a).x = false)
    (hwritable : ∀ a, preDom a → (s0.mem.perm a).w = true → writableDom a)
    (hns_svc : NoSvcInMem (maskMem s0.mem (fun a => frozenDom a = true)))
    (hctx : memPool (maskMem s0.mem (fun a => frozenDom a = true ∨ preDom a)) frozenDom ⊢ |==> ctx)
    (hm_pre : h_pre.Matches (maskMem s0.mem (fun a => frozenDom a = true ∨ preDom a)))
    (hpre : GroundHoldsAt
      { s0 with mem := maskMem s0.mem (fun a => frozenDom a = true ∨ preDom a) }
      h_pre (StackBelow s0.sp cap ∗ spec.pre (MachineRegs.ofState s0)))
    (hcall : AbiCallOk (fun _ => False) entryPc ctx spec .sysv) :
    StepReaches Program.pureMem (fun sf =>
      let keepDom : BitVec 64 → Prop := fun a => frozenDom a = true ∨ preDom a
      let sf_sub : State := { sf with mem := maskMem sf.mem keepDom }
      ∃ h_post : GroundHeap,
        MaskedPostRel keepDom writableDom s0 sf sf_sub ∧
        sf.status = .Running ∧
        sf.pc = s0.readReg64 Reg.x30 ∧
        CalleeSavedPreserved (MachineRegs.ofState s0) (MachineRegs.ofState sf) ∧
        UserVaMappedMem sf.mem ∧
        SigStateInvState sf ∧
        h_post.Matches sf_sub.mem ∧
        GroundHoldsAt sf_sub h_post
          (StackBelow s0.sp cap ∗ spec.post (MachineRegs.ofState s0) (MachineRegs.ofState sf)))
      s0 :=
  abiCallOk_stepReaches_nosvc_bupd hrun hpc hsp16 hcap hva hsig hfrozen hpre_nx hwritable
    hns_svc hctx hm_pre hpre (bupd_intro _) hcall

/-- Turnkey `GroundHoldsExact` + `tpidrOwn .discarded` bridge for `AbiCallOk .sysv`:
    automatically injects `tpidrOwn .discarded s0.tpidrEl0` into both the caller's precondition
    update (supporting `ErrnoOwn` / TLS consumers such as `PublicKey::verify_signature`) and a
    persistent frame around `hcall`, unconditionally establishing `sf.tpidrEl0 = s0.tpidrEl0` in
    the postcondition. -/
theorem abiCallOk_stepReaches_nosvc_exact
    {s0 : State} {entryPc : BitVec 64} {cap : Nat}
    {frozenDom : BitVec 64 → Bool} {preDom writableDom : BitVec 64 → Prop}
    {ctx P_exact : SepProp} {spec : AbiSpec} {h_pre : GroundHeap}
    [hns_post : ∀ rb', SepNoStop (spec.post (MachineRegs.ofState s0) rb')]
    (hrun : s0.status = .Running)
    (hpc : s0.pc = entryPc)
    (hsp16 : s0.sp.toNat % 16 = 0)
    (hcap : spec.stackNeed ≤ cap)
    (hva : UserVaMappedMem s0.mem)
    (hsig : SigStateInvState s0)
    (hfrozen : ∀ a, frozenDom a = true →
      (s0.mem.perm a = some Perm.rx ∨ s0.mem.perm a = some Perm.ro) ∧
      s0.mem.isLazyFree a = false)
    (hpre_nx : ∀ a, preDom a → (s0.mem.perm a).x = false)
    (hwritable : ∀ a, preDom a → (s0.mem.perm a).w = true → writableDom a)
    (hns_svc : NoSvcInMem (maskMem s0.mem (fun a => frozenDom a = true)))
    (hctx : memPool (maskMem s0.mem (fun a => frozenDom a = true ∨ preDom a)) frozenDom ⊢ |==> ctx)
    (hm_pre : h_pre.Matches (maskMem s0.mem (fun a => frozenDom a = true ∨ preDom a)))
    (hpre_exact : GroundHoldsExact h_pre P_exact)
    (hbupd : (P_exact ∗ tpidrOwn .discarded s0.tpidrEl0) ⊢
      |==> (StackBelow s0.sp cap ∗ spec.pre (MachineRegs.ofState s0)))
    (hcall : AbiCallOk (fun _ => False) entryPc ctx spec .sysv) :
    StepReaches Program.pureMem (fun sf =>
      let keepDom : BitVec 64 → Prop := fun a => frozenDom a = true ∨ preDom a
      let sf_sub : State := { sf with mem := maskMem sf.mem keepDom }
      ∃ h_post : GroundHeap,
        MaskedPostRel keepDom writableDom s0 sf sf_sub ∧
        sf.status = .Running ∧
        sf.pc = s0.readReg64 Reg.x30 ∧
        sf.tpidrEl0 = s0.tpidrEl0 ∧
        CalleeSavedPreserved (MachineRegs.ofState s0) (MachineRegs.ofState sf) ∧
        UserVaMappedMem sf.mem ∧
        SigStateInvState sf ∧
        h_post.Matches sf_sub.mem ∧
        GroundHoldsAt sf_sub h_post
          (StackBelow s0.sp cap ∗ spec.post (MachineRegs.ofState s0) (MachineRegs.ofState sf)))
      s0 := by
  let keepDom : BitVec 64 → Prop := fun a => frozenDom a = true ∨ preDom a
  let s0_sub : State := { s0 with mem := maskMem s0.mem keepDom }
  have hva_sub : UserVaMappedMem s0_sub.mem := userVaMappedMem_maskMem hva
  have htpidr0 : GroundHoldsAt s0_sub GroundHeap.empty (tpidrOwn .full s0.tpidrEl0) :=
    GroundHoldsAt.tpidrOwn_full_holdsAt hva_sub hsig
  have hpre_at : GroundHoldsAt s0_sub h_pre (P_exact ∗ tpidrOwn .full s0.tpidrEl0) := by
    have hsep := GroundHoldsExact.sep_holdsAt (gh_disjoint_empty_right h_pre) hm_pre hpre_exact htpidr0
    rwa [gh_union_empty_right] at hsep
  let framedSpec : AbiSpec := spec.frame (tpidrOwn .discarded s0.tpidrEl0)
  have hcall_framed : AbiCallOk (fun _ => False) entryPc ctx framedSpec .sysv :=
    AbiCallOk.frame (tpidrOwn .discarded s0.tpidrEl0) hcall
  haveI : ∀ rb', SepNoStop (framedSpec.post (MachineRegs.ofState s0) rb') :=
    fun rb' => @sepNoStop_sepConj _ _ (hns_post rb') (sepNoStop_tpidrOwn _ _)
  have hbupd_framed :
      (P_exact ∗ tpidrOwn .full s0.tpidrEl0) ⊢
        |==> (StackBelow s0.sp cap ∗ framedSpec.pre (MachineRegs.ofState s0)) := by
    dsimp only [framedSpec, AbiSpec.frame]
    have hstep1 :
        (P_exact ∗ tpidrOwn .full s0.tpidrEl0) ⊢
          |==> (P_exact ∗ tpidrOwn .discarded s0.tpidrEl0) :=
      Entails.trans (sepConj_mono (Entails.refl _) (tpidrOwn_persist .full s0.tpidrEl0))
        (bupd_frame_l _ _)
    have hdup :
        (P_exact ∗ tpidrOwn .discarded s0.tpidrEl0) ⊢
          ((P_exact ∗ tpidrOwn .discarded s0.tpidrEl0) ∗ tpidrOwn .discarded s0.tpidrEl0) := by
      have hp := pers_dup (tpidrOwn .discarded s0.tpidrEl0)
      rw [sepConj_assoc]
      exact Entails.of_eq (congrArg (P_exact ∗ ·) hp)
    have hstep2 :
        ((P_exact ∗ tpidrOwn .discarded s0.tpidrEl0) ∗ tpidrOwn .discarded s0.tpidrEl0) ⊢
          |==> (StackBelow s0.sp cap ∗ (spec.pre (MachineRegs.ofState s0) ∗ tpidrOwn .discarded s0.tpidrEl0)) := by
      rw [← sepConj_assoc]
      exact Entails.trans (sepConj_mono hbupd (Entails.refl _)) (bupd_frame_r _ _)
    exact Entails.trans hstep1
      (Entails.trans (bupd_mono (Entails.trans hdup hstep2)) (Entails.of_eq (AtomSep.bupd_trans _)))
  have hreach :=
    abiCallOk_stepReaches_nosvc_bupd
      (spec := framedSpec) hrun hpc hsp16 hcap hva hsig hfrozen hpre_nx hwritable
      hns_svc hctx hm_pre hpre_at hbupd_framed hcall_framed
  refine stepReaches_mono ?_ hreach
  intro sf ⟨h_post, hrel, hsf_run, hsf_pc, hcs, hva_sf, hsig_sf, hm_post, hpost_at⟩
  have htpidr_at : GroundHoldsAt { sf with mem := maskMem sf.mem keepDom } h_post
      (tpidrOwn .discarded s0.tpidrEl0) :=
    hpost_at.entails (by
      dsimp only [framedSpec, AbiSpec.frame]
      exact Entails.trans (sepConj_elim_right _ _) (sepConj_elim_right _ _))
  have htpidr_eq : sf.tpidrEl0 = s0.tpidrEl0 :=
    show ({ sf with mem := maskMem sf.mem keepDom } : State).tpidrEl0 = s0.tpidrEl0 from
      GroundHoldsAt.tpidrOwn_sound htpidr_at
  have hpost_clean : GroundHoldsAt { sf with mem := maskMem sf.mem keepDom } h_post
      (StackBelow s0.sp cap ∗ spec.post (MachineRegs.ofState s0) (MachineRegs.ofState sf)) :=
    hpost_at.entails (by
      dsimp only [framedSpec, AbiSpec.frame]
      exact sepConj_mono (Entails.refl _) (sepConj_elim_left _ _))
  exact ⟨h_post, hrel, hsf_run, hsf_pc, htpidr_eq, hcs, hva_sf, hsig_sf, hm_post, hpost_clean⟩

/-! ## 6. `StepReaches` → `ProcessRunsTo` Composition -/

/-- Any trace-independent `StepReachesTrace` derivation holds from any starting trace prefix. -/
theorem stepReachesTrace_of_ignore_trace {prog : Program} {done : State → Prop}
    {s : State} {tr₁ tr₂ : List Effect}
    (h : StepReachesTrace prog (fun sf _ => done sf) s tr₁) :
    StepReachesTrace prog (fun sf _ => done sf) s tr₂ := by
  induction h generalizing tr₂ with
  | here hdone => exact .here hdone
  | step hrun hprog _ ih => exact .step hrun hprog (fun s' hs' => ih s' hs')

/-- Compose a `StepReaches` prefix into a trace-independent `StepReachesTrace` continuation. -/
theorem stepReachesTrace_bind_stepReaches {prog : Program} {Q done : State → Prop}
    {s0 : State} {tr : List Effect}
    (h1 : StepReaches prog Q s0)
    (h2 : ∀ sf, Q sf → StepReachesTrace prog (fun s _ => done s) sf []) :
    StepReachesTrace prog (fun s _ => done s) s0 tr := by
  induction h1 generalizing tr with
  | here hq => exact stepReachesTrace_of_ignore_trace (h2 _ hq)
  | step hrun hprog _ ih => exact .step hrun hprog (fun s' hs' => ih s' hs')

/-- Compose a `StepReaches` prefix whose every terminal state satisfies `ProcessRunsTo` into a
    single `ProcessRunsTo` derivation (default `tracePost := fun _ _ => True`, matching `CliRunsTo`). -/
theorem processRunsTo_bind_stepReaches {prog : Program} {s0 : State}
    {post : ProcessOutcome → Prop} {oom : State → Prop}
    (h : StepReaches prog (fun sf => ProcessRunsTo prog sf post oom) s0) :
    ProcessRunsTo prog s0 post oom :=
  stepReachesTrace_bind_stepReaches h (fun _ hrun => hrun)

end Symbolic.BugInjection.Proofs.CliExec.HoareHookBridge

end
