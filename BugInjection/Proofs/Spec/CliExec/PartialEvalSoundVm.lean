/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import Arm64
public import BugInjection.Proofs.Spec.CliExec.RadixMemAux
public import BugInjection.Proofs.Spec.CliExec.RadixMem
public import BugInjection.Proofs.Spec.CliExec.RadixMemVm
public import BugInjection.Proofs.Spec.CliExec.RadixMemMmap
public import BugInjection.Proofs.Spec.CliExec.RadixMemVmBatched
public import BugInjection.Proofs.Spec.CliExec.FastFs
public import BugInjection.Proofs.Spec.CliExec.FastState
public import BugInjection.Proofs.Spec.CliExec.FastEval
public import BugInjection.Proofs.Spec.CliExec.FastSyscalls
public import BugInjection.Proofs.Spec.CliExec.PlacedExecCore
public import BugInjection.Proofs.Spec.CliExec.PlacedExecBatched
public import BugInjection.Proofs.Spec.CliExec.SyscallFsSound
public import BugInjection.Proofs.Spec.CliExec.SyscallSoundnessPlaced
public import BugInjection.Proofs.Spec.CliExec.InstKeepsFrozen
public import BugInjection.Proofs.Spec.CliExec.PartialFastState
public import BugInjection.Proofs.Spec.CliExec.PartialEvalCore
public import BugInjection.Proofs.Spec.CliExec.PartialEvalSoundAux
public import BugInjection.Proofs.Spec.CliExec.PartialEvalSoundMem

/-!
# VM Syscall, Shadow-State Bridge, and Hook-Return Soundness (`PartialEvalSoundVm`)

100% spec-free soundness primitives layered on top of `PartialEvalSoundMem`:
1. `noActiveMmaps` static VM memory operations (`unmapNonFrozen`, `mapZero`, `setPermNonFrozen`);
2. Relocatable non-fixed `SYS_mmap` pigeonhole gap existence (`exists_validMmapAddr_of_pigeonhole`),
   universal placement soundness (`memAgrees_mmap_rel_rw`, `memAgrees_mmap_rel_none`), and
   relocatable `SYS_munmap` soundness (`memAgrees_munmap_rel`);
3. `mkShadowState` concrete-projection bridge for reusing unchanged `FastEval` proofs;
4. Spec-free `PartialCalleeSaved`, `PartialHookPost`, `applyHookReturn_agrees`, and
   `initPartialState_agrees_of_fast`.
-/

public section

set_option autoImplicit false
set_option linter.dupNamespace false

namespace Symbolic.BugInjection.Proofs.CliExec.PartialEvalSoundVm

open Arm64 Arm64.Mem Arm64.Process
open Symbolic.BugInjection.Proofs.CliExec.RadixMemAux
open Symbolic.BugInjection.Proofs.CliExec.RadixMem
open Symbolic.BugInjection.Proofs.CliExec.RadixMemVm
open Symbolic.BugInjection.Proofs.CliExec.RadixMemVmBatched
open Symbolic.BugInjection.Proofs.CliExec.FastFs
open Symbolic.BugInjection.Proofs.CliExec.FastState
open Symbolic.BugInjection.Proofs.CliExec.FastEval
open Symbolic.BugInjection.Proofs.CliExec.FastSyscalls
open Symbolic.BugInjection.Proofs.CliExec.PlacedExecCore
open Symbolic.BugInjection.Proofs.CliExec.PlacedExecBatched
open Symbolic.BugInjection.Proofs.CliExec.SyscallFsSound
open Symbolic.BugInjection.Proofs.CliExec.SyscallSoundnessPlaced
open Symbolic.BugInjection.Proofs.CliExec.InstKeepsFrozen
open Symbolic.BugInjection.Proofs.CliExec.PartialFastState
open Symbolic.BugInjection.Proofs.CliExec.PartialFastState.PartialFastState
open Symbolic.BugInjection.Proofs.CliExec.PartialEvalCore
open Symbolic.BugInjection.Proofs.CliExec.PartialEvalSoundAux
open Symbolic.BugInjection.Proofs.CliExec.PartialEvalSoundMem

private theorem ite_true_of {α : Type _} {p : Prop} [Decidable p] {a b : α} (h : p) :
    (if p then a else b) = a := by simp only [eq_true h, ↓reduceIte]

private theorem ite_false_of {α : Type _} {p : Prop} [Decidable p] {a b : α} (h : ¬ p) :
    (if p then a else b) = b := by simp only [eq_false h, ↓reduceIte]

private theorem bv_add_sub_cancel_left (a b : BitVec 64) : a + b - a = b := by
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_sub, BitVec.toNat_add]
  have ha := a.isLt; have hb := b.isLt; omega

private theorem max_mmap_size_eq : MAX_MMAP_SIZE = 2 ^ 28 := rfl
private theorem shadow_mmap_stride_eq : SHADOW_MMAP_STRIDE = 2 ^ 29 := rfl
private theorem shadow_mmap_base_eq : SHADOW_MMAP_BASE = 2 ^ 49 := rfl
private theorem user_va_limit_eq : USER_VA_LIMIT = 2 ^ 48 := rfl

private theorem sub_lt_iff_nat {a base : BitVec 64} {len : Nat}
    (hwrap : base.toNat + len ≤ 2 ^ 64) :
    (a - base).toNat < len ↔ base.toNat ≤ a.toNat ∧ a.toNat < base.toNat + len := by
  have ha := a.isLt
  have hb := base.isLt
  rw [BitVec.toNat_sub]
  omega

private theorem fastMem_allPerm_byte {fm : FastMem} {pred : Option Perm → Bool}
    {base : BitVec 64} {n k : Nat} (hk : k < n) (hall : fm.allPerm pred base n = true) :
    pred (fm.perm (base + BitVec.ofNat 64 k)) = true := by
  have hag := fastMem_agrees_toMemory fm
  rw [FastMem.allPerm_eq hag] at hall
  have hb := allPerm_mem_byte (m := fastMemToMemory fm) hk hall
  rwa [← FastMem.perm_eq hag] at hb

private theorem countPerm_eq_const {m : Memory} {pred : Option Perm → Bool} {c : Bool} :
    ∀ (n : Nat) (base : BitVec 64),
      (∀ k < n, pred (m.perm (base + BitVec.ofNat 64 k)) = c) →
      m.countPerm pred base n = if c then n else 0
  | 0, _, _ => by cases c <;> rfl
  | r + 1, base, h => by
    dsimp only [Mem.countPerm]
    have h0 := h 0 (Nat.zero_lt_succ r)
    rw [BitVec.add_zero] at h0
    have htail := countPerm_eq_const r (base + 1#64) (fun k hk => by
      have ha : (base + 1#64) + BitVec.ofNat 64 k = base + BitVec.ofNat 64 (k + 1) := by
        rw [BitVec.add_assoc, ← BitVec.ofNat_add]; congr 2; omega
      rw [ha]; exact h (k + 1) (by omega))
    rw [h0, htail]
    cases c
    · simp only [Bool.false_eq_true, ↓reduceIte]
    · simp only [↓reduceIte]; omega

/-! ## 1. `noActiveMmaps` Static Queries & Static VM Memory Operations -/

theorem noActiveMmaps_not_active {ps : PartialFastState} (hno : ps.noActiveMmaps = true) :
    ∀ r ∈ ps.mmaps, r.active = false := by
  intro r hrmem
  have hall := List.all_eq_true.mp hno r hrmem
  cases ha : r.active with
  | false => rfl
  | true => rw [ha] at hall; cases hall

theorem noActiveMmaps_not_inActive {ρ : Nat → BitVec 64} {ps : PartialFastState}
    (hno : ps.noActiveMmaps = true) (a : BitVec 64) :
    ∀ r ∈ ps.mmaps, ¬ InActiveMmap ρ r a := by
  intro r hrmem hin
  have hf := noActiveMmaps_not_active hno r hrmem
  unfold InActiveMmap at hin
  rw [hf] at hin; cases hin.1

theorem noActiveMmaps_perm_eq {ρ : Nat → BitVec 64} {ps : PartialFastState} {m : Memory}
    (hm : MemAgrees ρ ps m) (hno : ps.noActiveMmaps = true) {a : BitVec 64}
    (hlt : a.toNat < USER_VA_LIMIT) :
    m.perm a = ps.fs.mem.perm a :=
  (hm.staticCells a hlt (noActiveMmaps_not_inActive hno a)).1

theorem noActiveMmaps_isAnon_eq {ρ : Nat → BitVec 64} {ps : PartialFastState} {m : Memory}
    (hm : MemAgrees ρ ps m) (hno : ps.noActiveMmaps = true) {a : BitVec 64}
    (hlt : a.toNat < USER_VA_LIMIT) :
    m.isAnon a = ps.fs.mem.isAnon a :=
  (hm.staticCells a hlt (noActiveMmaps_not_inActive hno a)).2.1

private theorem mem_allPerm_eq_of_perm_eq {m1 m2 : Memory} (pred : Option Perm → Bool)
    (hperm : ∀ a : BitVec 64, a.toNat < USER_VA_LIMIT → m1.perm a = m2.perm a) :
    ∀ (n : Nat) (base : BitVec 64), base.toNat + n ≤ USER_VA_LIMIT →
      m1.allPerm pred base n = m2.allPerm pred base n
  | 0, _, _ => by change true = true; rfl
  | n + 1, base, hle => by
    dsimp only [Mem.allPerm]
    rw [hperm base (by omega)]
    have h1 : (base + 1#64).toNat = base.toNat + 1 := by
      unfold USER_VA_LIMIT at hle
      rw [BitVec.toNat_add, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega),
          Nat.mod_eq_of_lt (by omega)]
    rw [mem_allPerm_eq_of_perm_eq pred hperm n (base + 1#64) (by omega)]

theorem noActiveMmaps_allPerm_eq {ρ : Nat → BitVec 64} {ps : PartialFastState} {m : Memory}
    (hm : MemAgrees ρ ps m) (hno : ps.noActiveMmaps = true)
    (pred : Option Perm → Bool) (n : Nat) (base : BitVec 64)
    (hle : base.toNat + n ≤ USER_VA_LIMIT) :
    ps.fs.mem.allPerm pred base n = m.allPerm pred base n := by
  have hag := fastMem_agrees_toMemory ps.fs.mem
  rw [FastMem.allPerm_eq hag]
  exact mem_allPerm_eq_of_perm_eq pred (fun a ha => by
    rw [← FastMem.perm_eq hag a]; exact (noActiveMmaps_perm_eq hm hno ha).symm) n base hle

theorem noActiveMmaps_canMap_eq {ρ : Nat → BitVec 64} {ps : PartialFastState} {m : Memory}
    (hm : MemAgrees ρ ps m) (hno : ps.noActiveMmaps = true)
    {base : BitVec 64} {n : Nat} (hle : base.toNat + n ≤ USER_VA_LIMIT) :
    ps.fs.mem.canMap base n = m.canMap base n :=
  noActiveMmaps_allPerm_eq hm hno (fun p => !p.mapped) n base hle

theorem noActiveMmaps_countPerm_eq {ρ : Nat → BitVec 64} {ps : PartialFastState} {m : Memory}
    (hm : MemAgrees ρ ps m) (hno : ps.noActiveMmaps = true)
    (pred : Option Perm → Bool) :
    ∀ (n : Nat) (base : BitVec 64), base.toNat + n ≤ USER_VA_LIMIT →
      ps.fs.mem.countPerm pred base n = m.countPerm pred base n
  | 0, _, _ => by change 0 = 0; rfl
  | n + 1, base, hle => by
    dsimp only [FastMem.countPerm, Mem.countPerm]
    have hlt : base.toNat < USER_VA_LIMIT := by omega
    rw [← noActiveMmaps_perm_eq hm hno hlt]
    have h1 : (base + 1#64).toNat = base.toNat + 1 := by
      unfold USER_VA_LIMIT at hle
      rw [BitVec.toNat_add, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega),
          Nat.mod_eq_of_lt (by omega)]
    rw [noActiveMmaps_countPerm_eq hm hno pred n (base + 1#64) (by omega)]

theorem noActiveMmaps_countRw_eq {ρ : Nat → BitVec 64} {ps : PartialFastState} {m : Memory}
    (hm : MemAgrees ρ ps m) (hno : ps.noActiveMmaps = true)
    {base : BitVec 64} {n : Nat} (hle : base.toNat + n ≤ USER_VA_LIMIT) :
    ps.fs.mem.countRw base n = m.countRw base n :=
  noActiveMmaps_countPerm_eq hm hno (· == some Perm.rw) n base hle

theorem noActiveMmaps_canWrite_eq {ρ : Nat → BitVec 64} {ps : PartialFastState} {m : Memory}
    (hm : MemAgrees ρ ps m) (hno : ps.noActiveMmaps = true)
    {base : BitVec 64} {n : Nat} (hle : base.toNat + n ≤ USER_VA_LIMIT) :
    ps.fs.mem.canWrite base n = m.canWrite base n := by
  have hagSh := fastMem_agrees_toMemory ps.fs.mem
  rw [FastMem.canWrite_eq hagSh]
  unfold Mem.canWrite
  rw [← FastMem.allPerm_eq hagSh]
  exact noActiveMmaps_allPerm_eq hm hno (fun p => p.w && !p.x) n base hle

theorem noActiveMmaps_canRead_eq {ρ : Nat → BitVec 64} {ps : PartialFastState} {m : Memory}
    (hm : MemAgrees ρ ps m) (hno : ps.noActiveMmaps = true)
    {base : BitVec 64} {n : Nat} (hle : base.toNat + n ≤ USER_VA_LIMIT) :
    ps.fs.mem.canRead base n = m.canRead base n := by
  have hagSh := fastMem_agrees_toMemory ps.fs.mem
  rw [FastMem.canRead_eq hagSh]
  unfold Mem.canRead
  rw [← FastMem.allPerm_eq hagSh, noActiveMmaps_allPerm_eq hm hno (·.r) n base hle]
  have hallM : ∀ (mm : Memory), (∀ x : BitVec 64, x.toNat < USER_VA_LIMIT → mm.isLazyFree x = false) →
      ∀ (k : Nat) (b : BitVec 64), b.toNat + k ≤ USER_VA_LIMIT → mm.allMetaReadable b k = true := by
    intro mm hlf k
    induction k with
    | zero => intro _ _; rfl
    | succ r ih =>
      intro b hb
      dsimp only [Mem.allMetaReadable]
      have hmr : mm.metaReadable b = true := by
        have h0 := hlf b (by omega)
        unfold Mem.metaReadable; unfold Mem.isLazyFree at h0
        cases hc : mm.cells b with
        | none => rfl
        | some c =>
          rcases c with ⟨_ | ⟨p, v⟩, bv⟩
          · rfl
          · rw [hc] at h0; dsimp only at h0
            change !v.lazyFree = true; rw [h0]; rfl
      rw [hmr, Bool.true_and]
      have hb1 : (b + 1#64).toNat = b.toNat + 1 := by
        unfold USER_VA_LIMIT at hb
        rw [BitVec.toNat_add, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega),
            Nat.mod_eq_of_lt (by omega)]
      exact ih (b + 1#64) (by omega)
  have h1 := hallM (fastMemToMemory ps.fs.mem)
    (fun x hx => by rw [← FastMem.isLazyFree_eq hagSh]; exact hm.shadowNoLazyFree x hx) n base hle
  have h2 := hallM m (fun x _ => hm.noLazyFree x) n base hle
  rw [h1, h2]

/-- Static `unmapNonFrozen` (when `noActiveMmaps = true`, `base + len ≤ USER_VA_LIMIT`, no frozen
bytes in `[base, base + len)`, and disjoint from `guardedStatic`) preserves `MemAgrees`,
`KeepsFrozen`, `GuardedPreserved`, and `GuardedStaticMapped`. -/
theorem memAgrees_static_unmapNonFrozen {ρ : Nat → BitVec 64} {ps : PartialFastState} {m : Memory}
    (hm : MemAgrees ρ ps m) (hgm : GuardedStaticMapped ps) (hno : ps.noActiveMmaps = true)
    {base : BitVec 64} {len : Nat}
    (hlim : base.toNat + len ≤ USER_VA_LIMIT)
    (hnfrz : ps.fs.mem.allPerm (fun p => !p.frozen) base len = true)
    (hguard : overlapsGuarded ps.guardedStatic base len = false) :
    let ps' : PartialFastState :=
      { ps with fs := ps.fs.setMem (ps.fs.mem.unmapNonFrozen base len),
                memTags := clearMemTagRange ps.memTags base.toNat len }
    MemAgrees ρ ps' (m.unmapNonFrozen base len) ∧
    m.KeepsFrozen (m.unmapNonFrozen base len) ∧
    GuardedPreserved ps.guardedStatic m (m.unmapNonFrozen base len) ∧
    GuardedStaticMapped ps' := by
  set ps' : PartialFastState :=
    { ps with fs := ps.fs.setMem (ps.fs.mem.unmapNonFrozen base len),
              memTags := clearMemTagRange ps.memTags base.toNat len }
  have hwrap : base.toNat + len ≤ 2 ^ 64 := by unfold USER_VA_LIMIT at hlim; omega
  have hag0 := fastMem_agrees_toMemory ps.fs.mem
  have hag1 := FastMem.unmapNonFrozen_agrees hag0 base len
  have hsh_cell : ∀ a : BitVec 64, (ps.fs.mem.unmapNonFrozen base len).cellAt a =
      if (a - base).toNat < len && !(ps.fs.mem.perm a).frozen then none else ps.fs.mem.cellAt a := by
    intro a; rw [hag1 a]; unfold Mem.unmapNonFrozen; dsimp only
    rw [FastMem.perm_eq hag0 a]; rfl
  have hkf : m.KeepsFrozen (m.unmapNonFrozen base len) := keepsFrozen_unmapNonFrozen m base len
  have hgp : GuardedPreserved ps.guardedStatic m (m.unmapNonFrozen base len) := by
    intro p hp a ha
    have hdisj := overlapsGuarded_false_disjoint hguard p hp a ha
    have hnot : ¬ ((a - base).toNat < len) := fun h => hdisj ((sub_lt_iff_nat hwrap).mp h)
    unfold Mem.unmapNonFrozen; dsimp only
    simp only [decide_eq_false hnot, Bool.false_and, Bool.false_eq_true, ↓reduceIte]
  have hgm' : GuardedStaticMapped ps' := by
    intro p hp
    obtain ⟨hplim, hpm⟩ := hgm p hp
    refine ⟨hplim, fun a ha => ?_⟩
    have hdisj := overlapsGuarded_false_disjoint hguard p hp a ha
    have hnot : ¬ ((a - base).toNat < len) := fun h => hdisj ((sub_lt_iff_nat hwrap).mp h)
    dsimp only [ps']; rw [setMem_mem]; unfold FastMem.perm; rw [hsh_cell a]
    simp only [decide_eq_false hnot, Bool.false_and, Bool.false_eq_true, ↓reduceIte]
    exact hpm a ha
  refine ⟨?_, hkf, hgp, hgm'⟩
  refine
    { mmapsWf := hm.mmapsWf
      relBounds := hm.relBounds
      relDisjoint := hm.relDisjoint
      relDisjointStatic := fun r hrmem hact =>
        absurd hact (by rw [noActiveMmaps_not_active hno r hrmem]; decide)
      staticGapBounds := hm.staticGapBounds
      staticGapUnmapped := fun a ha hmp => by
        dsimp only [ps'] at hmp; rw [setMem_mem] at hmp
        unfold FastMem.perm at hmp; rw [hsh_cell a] at hmp
        by_cases hc : ((a - base).toNat < len && !(ps.fs.mem.perm a).frozen) = true
        · rw [ite_true_of hc] at hmp; cases hmp
        · rw [ite_false_of hc] at hmp; exact hm.staticGapUnmapped a ha hmp
      shadowFresh := fun a ha => by
        dsimp only [ps']; rw [setMem_mem]; unfold FastMem.perm; rw [hsh_cell a]
        have hnot : ¬ ((a - base).toNat < len) := by
          intro h; have hr := (sub_lt_iff_nat hwrap).mp h
          have := user_va_limit_eq; have := shadow_mmap_base_eq; omega
        simp only [decide_eq_false hnot, Bool.false_and, Bool.false_eq_true, ↓reduceIte]
        exact hm.shadowFresh a ha
      shadowPerm := fun r hrmem hact =>
        absurd hact (by rw [noActiveMmaps_not_active hno r hrmem]; decide)
      userVa := fun a hmp => by
        unfold Mem.perm Mem.unmapNonFrozen at hmp; dsimp only at hmp
        by_cases hc : ((a - base).toNat < len && !(m.perm a).frozen) = true
        · rw [ite_true_of hc] at hmp; cases hmp
        · rw [ite_false_of hc] at hmp; exact hm.userVa a hmp
      noLazyFree := fun a => by
        unfold Mem.isLazyFree Mem.unmapNonFrozen; dsimp only
        by_cases hc : ((a - base).toNat < len && !(m.perm a).frozen) = true
        · rw [ite_true_of hc]
        · rw [ite_false_of hc]; exact hm.noLazyFree a
      shadowNoLazyFree := fun a ha => by
        dsimp only [ps']; rw [setMem_mem]; unfold FastMem.isLazyFree; rw [hsh_cell a]
        by_cases hc : ((a - base).toNat < len && !(ps.fs.mem.perm a).frozen) = true
        · rw [ite_true_of hc]
        · rw [ite_false_of hc]; exact hm.shadowNoLazyFree a ha
      staticCells := fun a ha hnot => ?_
      mmapCells := fun r hrmem hact =>
        absurd hact (by rw [noActiveMmaps_not_active hno r hrmem]; decide) }
  obtain ⟨hp0, han0, hb0⟩ := hm.staticCells a ha hnot
  dsimp only [ps']; rw [setMem_mem]
  have hcond_eq : ((a - base).toNat < len && !(m.perm a).frozen) =
      ((a - base).toNat < len && !(ps.fs.mem.perm a).frozen) := by rw [hp0]
  by_cases hc : ((a - base).toNat < len && !(ps.fs.mem.perm a).frozen) = true
  · have hcM : ((a - base).toNat < len && !(m.perm a).frozen) = true := by rw [hcond_eq]; exact hc
    have hp_sh : (ps.fs.mem.unmapNonFrozen base len).perm a = none := by
      unfold FastMem.perm; rw [hsh_cell a, ite_true_of hc]
    have hp_m : (m.unmapNonFrozen base len).perm a = none := by
      unfold Mem.perm Mem.unmapNonFrozen; dsimp only; rw [ite_true_of hcM]
    have han_sh : (ps.fs.mem.unmapNonFrozen base len).isAnon a = false := by
      unfold FastMem.isAnon; rw [hsh_cell a, ite_true_of hc]
    have han_m : (m.unmapNonFrozen base len).isAnon a = false := by
      unfold Mem.isAnon Mem.unmapNonFrozen; dsimp only; rw [ite_true_of hcM]
    refine ⟨by rw [hp_sh, hp_m], by rw [han_sh, han_m], fun hmp => by rw [hp_sh] at hmp; cases hmp⟩
  · have hcM : ¬ (((a - base).toNat < len && !(m.perm a).frozen) = true) := by rw [hcond_eq]; exact hc
    have hp_sh : (ps.fs.mem.unmapNonFrozen base len).perm a = ps.fs.mem.perm a := by
      unfold FastMem.perm; rw [hsh_cell a, ite_false_of hc]
    have hp_m : (m.unmapNonFrozen base len).perm a = m.perm a := by
      unfold Mem.perm Mem.unmapNonFrozen; dsimp only; rw [ite_false_of hcM]
    have han_sh : (ps.fs.mem.unmapNonFrozen base len).isAnon a = ps.fs.mem.isAnon a := by
      unfold FastMem.isAnon; rw [hsh_cell a, ite_false_of hc]
    have han_m : (m.unmapNonFrozen base len).isAnon a = m.isAnon a := by
      unfold Mem.isAnon Mem.unmapNonFrozen; dsimp only; rw [ite_false_of hcM]
    have hr_sh : (ps.fs.mem.unmapNonFrozen base len).read8 a = ps.fs.mem.read8 a := by
      rw [FastMem.read8_eq_of_cellAt, FastMem.read8_eq_of_cellAt, hsh_cell a, ite_false_of hc]
    have hr_m : (m.unmapNonFrozen base len).read8 a = m.read8 a := by
      unfold Mem.read8 Mem.unmapNonFrozen; dsimp only; rw [ite_false_of hcM]
    refine ⟨by rw [hp_sh, hp_m, hp0], by rw [han_sh, han_m, han0], fun hmp => ?_⟩
    rw [hp_sh] at hmp
    rw [hr_sh, hr_m]
    dsimp only [PartialFastState.getMemTag]
    rw [getMemTagAt_clearMemTagRange ps.memTags hwrap a.isLt]
    by_cases hin : base.toNat ≤ a.toNat ∧ a.toNat < base.toNat + len
    · exfalso
      have hsub : (a - base).toNat < len := (sub_lt_iff_nat hwrap).mpr hin
      have hnf := fastMem_allPerm_byte (k := a.toNat - base.toNat) (by omega) hnfrz
      have ha_eq : base + BitVec.ofNat 64 (a.toNat - base.toNat) = a := by
        apply BitVec.eq_of_toNat_eq
        rw [BitVec.toNat_add, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega),
            Nat.mod_eq_of_lt (by omega)]; omega
      rw [ha_eq] at hnf
      exact hc (by simp only [decide_eq_true hsub, hnf, Bool.and_self])
    · rw [ite_false_of hin]
      exact hb0 hmp

/-- Static `mapZero` (when `noActiveMmaps = true`, `base + len ≤ USER_VA_LIMIT`, `[base, base+len)`
is currently unmapped, and updated gap bounds `(lo', hi')` exclude `[base, base + len)`). -/
theorem memAgrees_static_mapZero {ρ : Nat → BitVec 64} {ps : PartialFastState} {m : Memory}
    (hm : MemAgrees ρ ps m) (hgm : GuardedStaticMapped ps) (hno : ps.noActiveMmaps = true)
    {base : BitVec 64} {len lo' hi' : Nat}
    (hlim : base.toNat + len ≤ USER_VA_LIMIT)
    (hcm : ps.fs.mem.canMap base len = true)
    (hguard : overlapsGuarded ps.guardedStatic base len = false)
    (hgapB : lo' ≤ hi' ∧ hi' ≤ USER_VA_LIMIT)
    (hlo_mono : ps.staticLoEnd ≤ lo')
    (hhi_mono : hi' ≤ ps.staticHiStart)
    (hnew_out : base.toNat + len ≤ lo' ∨ hi' ≤ base.toNat) :
    let ps' : PartialFastState :=
      { ps with fs := ps.fs.setMem (ps.fs.mem.mapZero base len),
                memTags := clearMemTagRange ps.memTags base.toNat len,
                staticLoEnd := lo',
                staticHiStart := hi' }
    MemAgrees ρ ps' (m.mapZero base len) ∧
    m.KeepsFrozen (m.mapZero base len) ∧
    GuardedPreserved ps.guardedStatic m (m.mapZero base len) ∧
    GuardedStaticMapped ps' := by
  set ps' : PartialFastState :=
    { ps with fs := ps.fs.setMem (ps.fs.mem.mapZero base len),
              memTags := clearMemTagRange ps.memTags base.toNat len,
              staticLoEnd := lo',
              staticHiStart := hi' }
  have hwrap : base.toNat + len ≤ 2 ^ 64 := by unfold USER_VA_LIMIT at hlim; omega
  have hag0 := fastMem_agrees_toMemory ps.fs.mem
  have hag1 := FastMem.mapZero_agrees hag0 base len
  have hsh_cell : ∀ a : BitVec 64, (ps.fs.mem.mapZero base len).cellAt a =
      if (a - base).toNat < len && !(ps.fs.mem.perm a).mapped then
        some (some (Perm.rw, {}), 0#8)
      else ps.fs.mem.cellAt a := by
    intro a; rw [hag1 a]; unfold Mem.mapZero; dsimp only
    rw [FastMem.perm_eq hag0 a]; rfl
  have hkf : m.KeepsFrozen (m.mapZero base len) := keepsFrozen_mapZero m base len
  have hgp : GuardedPreserved ps.guardedStatic m (m.mapZero base len) := by
    intro p hp a ha
    have hdisj := overlapsGuarded_false_disjoint hguard p hp a ha
    have hnot : ¬ ((a - base).toNat < len) := fun h => hdisj ((sub_lt_iff_nat hwrap).mp h)
    unfold Mem.mapZero; dsimp only
    simp only [decide_eq_false hnot, Bool.false_and, Bool.false_eq_true, ↓reduceIte]
  have hgm' : GuardedStaticMapped ps' := by
    intro p hp
    obtain ⟨hplim, hpm⟩ := hgm p hp
    refine ⟨hplim, fun a ha => ?_⟩
    have hdisj := overlapsGuarded_false_disjoint hguard p hp a ha
    have hnot : ¬ ((a - base).toNat < len) := fun h => hdisj ((sub_lt_iff_nat hwrap).mp h)
    dsimp only [ps']; rw [setMem_mem]; unfold FastMem.perm; rw [hsh_cell a]
    simp only [decide_eq_false hnot, Bool.false_and, Bool.false_eq_true, ↓reduceIte]
    exact hpm a ha
  refine ⟨?_, hkf, hgp, hgm'⟩
  refine
    { mmapsWf := hm.mmapsWf
      relBounds := hm.relBounds
      relDisjoint := hm.relDisjoint
      relDisjointStatic := fun r hrmem hact =>
        absurd hact (by rw [noActiveMmaps_not_active hno r hrmem]; decide)
      staticGapBounds := hgapB
      staticGapUnmapped := fun a ha hmp => by
        dsimp only [ps'] at hmp ⊢; rw [setMem_mem] at hmp
        unfold FastMem.perm at hmp; rw [hsh_cell a] at hmp
        by_cases hc : ((a - base).toNat < len && !(ps.fs.mem.perm a).mapped) = true
        · have hsub : (a - base).toNat < len := by
            simp only [Bool.and_eq_true, decide_eq_true_eq] at hc; exact hc.1
          have hr := (sub_lt_iff_nat hwrap).mp hsub
          omega
        · rw [ite_false_of hc] at hmp
          have h0 := hm.staticGapUnmapped a ha hmp
          omega
      shadowFresh := fun a ha => by
        dsimp only [ps']; rw [setMem_mem]; unfold FastMem.perm; rw [hsh_cell a]
        have hnot : ¬ ((a - base).toNat < len) := by
          intro h; have hr := (sub_lt_iff_nat hwrap).mp h
          have := user_va_limit_eq; have := shadow_mmap_base_eq; omega
        simp only [decide_eq_false hnot, Bool.false_and, Bool.false_eq_true, ↓reduceIte]
        exact hm.shadowFresh a ha
      shadowPerm := fun r hrmem hact =>
        absurd hact (by rw [noActiveMmaps_not_active hno r hrmem]; decide)
      userVa := fun a hmp => by
        unfold Mem.perm Mem.mapZero at hmp; dsimp only at hmp
        by_cases hc : ((a - base).toNat < len && !(m.perm a).mapped) = true
        · have hsub : (a - base).toNat < len := by
            simp only [Bool.and_eq_true, decide_eq_true_eq] at hc; exact hc.1
          have hr := (sub_lt_iff_nat hwrap).mp hsub
          omega
        · rw [ite_false_of hc] at hmp; exact hm.userVa a hmp
      noLazyFree := fun a => by
        unfold Mem.isLazyFree Mem.mapZero; dsimp only
        by_cases hc : ((a - base).toNat < len && !(m.perm a).mapped) = true
        · rw [ite_true_of hc]; rfl
        · rw [ite_false_of hc]; exact hm.noLazyFree a
      shadowNoLazyFree := fun a ha => by
        dsimp only [ps']; rw [setMem_mem]; unfold FastMem.isLazyFree; rw [hsh_cell a]
        by_cases hc : ((a - base).toNat < len && !(ps.fs.mem.perm a).mapped) = true
        · rw [ite_true_of hc]
        · rw [ite_false_of hc]; exact hm.shadowNoLazyFree a ha
      staticCells := fun a ha hnot => ?_
      mmapCells := fun r hrmem hact =>
        absurd hact (by rw [noActiveMmaps_not_active hno r hrmem]; decide) }
  obtain ⟨hp0, han0, hb0⟩ := hm.staticCells a ha hnot
  dsimp only [ps']; rw [setMem_mem]
  have hcond_eq : ((a - base).toNat < len && !(m.perm a).mapped) =
      ((a - base).toNat < len && !(ps.fs.mem.perm a).mapped) := by rw [hp0]
  by_cases hc : ((a - base).toNat < len && !(ps.fs.mem.perm a).mapped) = true
  · have hcM : ((a - base).toNat < len && !(m.perm a).mapped) = true := by rw [hcond_eq]; exact hc
    have hsub : (a - base).toNat < len := by
      simp only [Bool.and_eq_true, decide_eq_true_eq] at hc; exact hc.1
    have hin : base.toNat ≤ a.toNat ∧ a.toNat < base.toNat + len := (sub_lt_iff_nat hwrap).mp hsub
    have hp_sh : (ps.fs.mem.mapZero base len).perm a = some Perm.rw := by
      unfold FastMem.perm; rw [hsh_cell a, ite_true_of hc]
    have hp_m : (m.mapZero base len).perm a = some Perm.rw := by
      unfold Mem.perm Mem.mapZero; dsimp only; rw [ite_true_of hcM]
    have han_sh : (ps.fs.mem.mapZero base len).isAnon a = true := by
      unfold FastMem.isAnon; rw [hsh_cell a, ite_true_of hc]
    have han_m : (m.mapZero base len).isAnon a = true := by
      unfold Mem.isAnon Mem.mapZero; dsimp only; rw [ite_true_of hcM]; rfl
    have hr_sh : (ps.fs.mem.mapZero base len).read8 a = 0#8 := by
      rw [FastMem.read8_eq_of_cellAt, hsh_cell a, ite_true_of hc]
    have hr_m : (m.mapZero base len).read8 a = 0#8 := by
      unfold Mem.read8 Mem.mapZero; dsimp only; rw [ite_true_of hcM]
    refine ⟨by rw [hp_sh, hp_m], by rw [han_sh, han_m], fun _ => ?_⟩
    dsimp only [PartialFastState.getMemTag]
    rw [getMemTagAt_clearMemTagRange ps.memTags hwrap a.isLt, ite_true_of hin, hr_sh, hr_m]; rfl
  · have hcM : ¬ (((a - base).toNat < len && !(m.perm a).mapped) = true) := by rw [hcond_eq]; exact hc
    have hp_sh : (ps.fs.mem.mapZero base len).perm a = ps.fs.mem.perm a := by
      unfold FastMem.perm; rw [hsh_cell a, ite_false_of hc]
    have hp_m : (m.mapZero base len).perm a = m.perm a := by
      unfold Mem.perm Mem.mapZero; dsimp only; rw [ite_false_of hcM]
    have han_sh : (ps.fs.mem.mapZero base len).isAnon a = ps.fs.mem.isAnon a := by
      unfold FastMem.isAnon; rw [hsh_cell a, ite_false_of hc]
    have han_m : (m.mapZero base len).isAnon a = m.isAnon a := by
      unfold Mem.isAnon Mem.mapZero; dsimp only; rw [ite_false_of hcM]
    have hr_sh : (ps.fs.mem.mapZero base len).read8 a = ps.fs.mem.read8 a := by
      rw [FastMem.read8_eq_of_cellAt, FastMem.read8_eq_of_cellAt, hsh_cell a, ite_false_of hc]
    have hr_m : (m.mapZero base len).read8 a = m.read8 a := by
      unfold Mem.read8 Mem.mapZero; dsimp only; rw [ite_false_of hcM]
    refine ⟨by rw [hp_sh, hp_m, hp0], by rw [han_sh, han_m, han0], fun hmp => ?_⟩
    rw [hp_sh] at hmp; rw [hr_sh, hr_m]
    dsimp only [PartialFastState.getMemTag]
    rw [getMemTagAt_clearMemTagRange ps.memTags hwrap a.isLt]
    by_cases hin : base.toNat ≤ a.toNat ∧ a.toNat < base.toNat + len
    · exfalso
      have hunm := fastMem_allPerm_byte (pred := fun p => !p.mapped) (k := a.toNat - base.toNat)
        (by omega) hcm
      have ha_eq : base + BitVec.ofNat 64 (a.toNat - base.toNat) = a := by
        apply BitVec.eq_of_toNat_eq
        rw [BitVec.toNat_add, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega),
            Nat.mod_eq_of_lt (by omega)]; omega
      rw [ha_eq] at hunm
      rw [hmp] at hunm; cases hunm
    · rw [ite_false_of hin]; exact hb0 hmp

/-- Static `setPermNonFrozen` (when `noActiveMmaps = true`, `base + len ≤ USER_VA_LIMIT`, and
disjoint from `guardedStatic`) preserves `MemAgrees`, `KeepsFrozen`, `GuardedPreserved`, and
`GuardedStaticMapped` without changing `memTags`. -/
theorem memAgrees_static_setPermNonFrozen {ρ : Nat → BitVec 64} {ps : PartialFastState} {m : Memory}
    (hm : MemAgrees ρ ps m) (hgm : GuardedStaticMapped ps) (hno : ps.noActiveMmaps = true)
    {base : BitVec 64} {len : Nat} (p : Perm)
    (hlim : base.toNat + len ≤ USER_VA_LIMIT)
    (hguard : overlapsGuarded ps.guardedStatic base len = false) :
    let ps' : PartialFastState :=
      { ps with fs := ps.fs.setMem (ps.fs.mem.setPermNonFrozen base len p) }
    MemAgrees ρ ps' (m.setPermNonFrozen base len p) ∧
    m.KeepsFrozen (m.setPermNonFrozen base len p) ∧
    GuardedPreserved ps.guardedStatic m (m.setPermNonFrozen base len p) ∧
    GuardedStaticMapped ps' := by
  set ps' : PartialFastState :=
    { ps with fs := ps.fs.setMem (ps.fs.mem.setPermNonFrozen base len p) }
  have hwrap : base.toNat + len ≤ 2 ^ 64 := by unfold USER_VA_LIMIT at hlim; omega
  have hag0 := fastMem_agrees_toMemory ps.fs.mem
  have hag1 := FastMem.setPermNonFrozen_agrees hag0 base len p
  have hsh_cell : ∀ a : BitVec 64, (ps.fs.mem.setPermNonFrozen base len p).cellAt a =
      if (a - base).toNat < len && (ps.fs.mem.perm a).mapped && !(ps.fs.mem.perm a).frozen then
        some (some (p, { lazyFree := ps.fs.mem.isLazyFree a, anon := ps.fs.mem.isAnon a }),
          ps.fs.mem.read8 a)
      else ps.fs.mem.cellAt a := by
    intro a; rw [hag1 a]; unfold Mem.setPermNonFrozen; dsimp only
    rw [FastMem.perm_eq hag0 a, FastMem.isLazyFree_eq hag0 a, FastMem.isAnon_eq hag0 a,
        FastMem.read8_eq hag0 a]; rfl
  have hsh_mapped : ∀ a : BitVec 64,
      ((ps.fs.mem.setPermNonFrozen base len p).perm a).mapped = (ps.fs.mem.perm a).mapped := by
    intro a; unfold FastMem.perm; rw [hsh_cell a]
    by_cases hc : ((a - base).toNat < len && (ps.fs.mem.perm a).mapped && !(ps.fs.mem.perm a).frozen) = true
    · rw [ite_true_of hc]
      simp only [Bool.and_eq_true] at hc; exact hc.1.2.symm
    · rw [ite_false_of hc]
  have hkf : m.KeepsFrozen (m.setPermNonFrozen base len p) := keepsFrozen_setPermNonFrozen m base len p
  have hgp : GuardedPreserved ps.guardedStatic m (m.setPermNonFrozen base len p) := by
    intro q hq a ha
    have hdisj := overlapsGuarded_false_disjoint hguard q hq a ha
    have hnot : ¬ ((a - base).toNat < len) := fun h => hdisj ((sub_lt_iff_nat hwrap).mp h)
    unfold Mem.setPermNonFrozen; dsimp only
    simp only [decide_eq_false hnot, Bool.false_and, Bool.false_eq_true, ↓reduceIte]
  have hgm' : GuardedStaticMapped ps' := by
    intro q hq; obtain ⟨hqlim, hqm⟩ := hgm q hq
    refine ⟨hqlim, fun a ha => ?_⟩
    dsimp only [ps']; rw [setMem_mem, hsh_mapped a]; exact hqm a ha
  refine ⟨?_, hkf, hgp, hgm'⟩
  refine
    { mmapsWf := hm.mmapsWf
      relBounds := hm.relBounds
      relDisjoint := hm.relDisjoint
      relDisjointStatic := fun r hrmem hact =>
        absurd hact (by rw [noActiveMmaps_not_active hno r hrmem]; decide)
      staticGapBounds := hm.staticGapBounds
      staticGapUnmapped := fun a ha hmp => by
        dsimp only [ps'] at hmp; rw [setMem_mem, hsh_mapped a] at hmp
        exact hm.staticGapUnmapped a ha hmp
      shadowFresh := fun a ha => by
        dsimp only [ps']; rw [setMem_mem]; unfold FastMem.perm; rw [hsh_cell a]
        have hnot : ¬ ((a - base).toNat < len) := by
          intro h; have hr := (sub_lt_iff_nat hwrap).mp h
          have := user_va_limit_eq; have := shadow_mmap_base_eq; omega
        simp only [decide_eq_false hnot, Bool.false_and, Bool.false_eq_true, ↓reduceIte]
        exact hm.shadowFresh a ha
      shadowPerm := fun r hrmem hact =>
        absurd hact (by rw [noActiveMmaps_not_active hno r hrmem]; decide)
      userVa := fun a hmp => by
        unfold Mem.perm Mem.setPermNonFrozen at hmp; dsimp only at hmp
        by_cases hc : ((a - base).toNat < len && (m.perm a).mapped && !(m.perm a).frozen) = true
        · simp only [Bool.and_eq_true] at hc; exact hm.userVa a hc.1.2
        · rw [ite_false_of hc] at hmp; exact hm.userVa a hmp
      noLazyFree := fun a => by
        unfold Mem.isLazyFree Mem.setPermNonFrozen; dsimp only
        by_cases hc : ((a - base).toNat < len && (m.perm a).mapped && !(m.perm a).frozen) = true
        · rw [ite_true_of hc]; exact hm.noLazyFree a
        · rw [ite_false_of hc]; exact hm.noLazyFree a
      shadowNoLazyFree := fun a ha => by
        dsimp only [ps']; rw [setMem_mem]; unfold FastMem.isLazyFree; rw [hsh_cell a]
        by_cases hc : ((a - base).toNat < len && (ps.fs.mem.perm a).mapped && !(ps.fs.mem.perm a).frozen) = true
        · rw [ite_true_of hc]; exact hm.shadowNoLazyFree a ha
        · rw [ite_false_of hc]; exact hm.shadowNoLazyFree a ha
      staticCells := fun a ha hnot => ?_
      mmapCells := fun r hrmem hact =>
        absurd hact (by rw [noActiveMmaps_not_active hno r hrmem]; decide) }
  obtain ⟨hp0, han0, hb0⟩ := hm.staticCells a ha hnot
  dsimp only [ps']; rw [setMem_mem]
  have hcond_eq : ((a - base).toNat < len && (m.perm a).mapped && !(m.perm a).frozen) =
      ((a - base).toNat < len && (ps.fs.mem.perm a).mapped && !(ps.fs.mem.perm a).frozen) := by
    rw [hp0]
  have hr_sh : (ps.fs.mem.setPermNonFrozen base len p).read8 a = ps.fs.mem.read8 a := by
    rw [FastMem.read8_eq_of_cellAt, hsh_cell a]
    by_cases hc : ((a - base).toNat < len && (ps.fs.mem.perm a).mapped && !(ps.fs.mem.perm a).frozen) = true
    · rw [ite_true_of hc]
    · rw [ite_false_of hc, ← FastMem.read8_eq_of_cellAt]
  have hr_m : (m.setPermNonFrozen base len p).read8 a = m.read8 a := by
    unfold Mem.read8 Mem.setPermNonFrozen; dsimp only
    by_cases hc : ((a - base).toNat < len && (m.perm a).mapped && !(m.perm a).frozen) = true
    · rw [ite_true_of hc]; rfl
    · rw [ite_false_of hc]
  by_cases hc : ((a - base).toNat < len && (ps.fs.mem.perm a).mapped && !(ps.fs.mem.perm a).frozen) = true
  · have hcM : ((a - base).toNat < len && (m.perm a).mapped && !(m.perm a).frozen) = true := by
      rw [hcond_eq]; exact hc
    have hp_sh : (ps.fs.mem.setPermNonFrozen base len p).perm a = some p := by
      unfold FastMem.perm; rw [hsh_cell a, ite_true_of hc]
    have hp_m : (m.setPermNonFrozen base len p).perm a = some p := by
      unfold Mem.perm Mem.setPermNonFrozen; dsimp only; rw [ite_true_of hcM]
    have han_sh : (ps.fs.mem.setPermNonFrozen base len p).isAnon a = ps.fs.mem.isAnon a := by
      unfold FastMem.isAnon; rw [hsh_cell a, ite_true_of hc]; rfl
    have han_m : (m.setPermNonFrozen base len p).isAnon a = m.isAnon a := by
      unfold Mem.isAnon Mem.setPermNonFrozen; dsimp only; rw [ite_true_of hcM]; rfl
    refine ⟨by rw [hp_sh, hp_m], by rw [han_sh, han_m, han0], fun _ => ?_⟩
    rw [hr_sh, hr_m]
    simp only [Bool.and_eq_true] at hc
    exact hb0 hc.1.2
  · have hcM : ¬ (((a - base).toNat < len && (m.perm a).mapped && !(m.perm a).frozen) = true) := by
      rw [hcond_eq]; exact hc
    have hp_sh : (ps.fs.mem.setPermNonFrozen base len p).perm a = ps.fs.mem.perm a := by
      unfold FastMem.perm; rw [hsh_cell a, ite_false_of hc]
    have hp_m : (m.setPermNonFrozen base len p).perm a = m.perm a := by
      unfold Mem.perm Mem.setPermNonFrozen; dsimp only; rw [ite_false_of hcM]
    have han_sh : (ps.fs.mem.setPermNonFrozen base len p).isAnon a = ps.fs.mem.isAnon a := by
      unfold FastMem.isAnon; rw [hsh_cell a, ite_false_of hc]
    have han_m : (m.setPermNonFrozen base len p).isAnon a = m.isAnon a := by
      unfold Mem.isAnon Mem.setPermNonFrozen; dsimp only; rw [ite_false_of hcM]
    refine ⟨by rw [hp_sh, hp_m, hp0], by rw [han_sh, han_m, han0], fun hmp => ?_⟩
    rw [hp_sh] at hmp; rw [hr_sh, hr_m]; exact hb0 hmp

/-! ## 2. Relocatable `SYS_mmap` (Pigeonhole + Universal Placement) & `SYS_munmap` -/

private theorem nodup_filter_sublist {α : Type _} (p : α → Bool) :
    ∀ {l : List α}, l.Nodup → (l.filter p).Nodup
  | [], _ => List.nodup_nil
  | x :: xs, h => by
    rw [List.nodup_cons] at h
    dsimp only [List.filter]
    cases p x with
    | false => exact nodup_filter_sublist p h.2
    | true =>
      rw [List.nodup_cons]
      exact ⟨fun hmem => h.1 (List.mem_filter.mp hmem).1, nodup_filter_sublist p h.2⟩

private theorem length_le_filter_ne_add_one :
    ∀ (l : List Nat) (v : Nat), l.Nodup →
      l.length ≤ (l.filter (fun k => decide (k ≠ v))).length + 1
  | [], _, _ => by simp
  | x :: xs, v, h => by
    rw [List.nodup_cons] at h
    dsimp only [List.filter]
    by_cases hxv : x = v
    · subst hxv
      simp only [ne_eq, not_true_eq_false, decide_false]
      have hsame : xs.filter (fun k => decide (k ≠ x)) = xs := by
        apply List.filter_eq_self.mpr
        intro y hy
        simp only [decide_eq_true_eq]
        intro hEq; subst hEq; exact h.1 hy
      rw [hsame]; simp only [List.length_cons]; omega
    · simp only [decide_eq_true hxv, List.length_cons]
      have ih := length_le_filter_ne_add_one xs v h.2
      omega

private theorem length_le_filter_not_range :
    ∀ (B lo : Nat) (l : List Nat), l.Nodup →
      l.length ≤ (l.filter (fun k => decide (¬ (lo ≤ k ∧ k < lo + B)))).length + B
  | 0, lo, l, _ => by
    have hsame : l.filter (fun k => decide (¬ (lo ≤ k ∧ k < lo + 0))) = l := by
      apply List.filter_eq_self.mpr; intro y _; simp only [decide_eq_true_eq]; omega
    rw [hsame]; omega
  | B + 1, lo, l, hnd => by
    have ih := length_le_filter_not_range B lo l hnd
    set l1 := l.filter (fun k => decide (¬ (lo ≤ k ∧ k < lo + B)))
    have hnd1 : l1.Nodup := nodup_filter_sublist _ hnd
    have h1 := length_le_filter_ne_add_one l1 (lo + B) hnd1
    have hfilt : l1.filter (fun k => decide (k ≠ lo + B)) =
        l.filter (fun k => decide (¬ (lo ≤ k ∧ k < lo + (B + 1)))) := by
      dsimp only [l1]
      rw [List.filter_filter]
      congr 1; funext k
      by_cases hlt : lo ≤ k ∧ k < lo + B
      · have hlt2 : lo ≤ k ∧ k < lo + (B + 1) := by omega
        have hn1 : ¬ ¬ (lo ≤ k ∧ k < lo + B) := fun h => h hlt
        have hn2 : ¬ ¬ (lo ≤ k ∧ k < lo + (B + 1)) := fun h => h hlt2
        simp only [decide_eq_false hn1, decide_eq_false hn2, Bool.and_false]
      · by_cases heq : k = lo + B
        · have hlt2 : lo ≤ k ∧ k < lo + (B + 1) := by omega
          have hne : ¬ (k ≠ lo + B) := fun h => h heq
          have hn2 : ¬ ¬ (lo ≤ k ∧ k < lo + (B + 1)) := fun h => h hlt2
          simp only [decide_eq_true hlt, decide_eq_false hne, decide_eq_false hn2, Bool.false_and]
        · have hnot2 : ¬ (lo ≤ k ∧ k < lo + (B + 1)) := by omega
          simp only [decide_eq_true hlt, decide_eq_true heq, decide_eq_true hnot2, Bool.and_self]
    rw [hfilt] at h1
    omega

private theorem length_filter_mono {α : Type _} (p q : α → Bool)
    (himp : ∀ x, p x = true → q x = true) :
    ∀ (l : List α), (l.filter p).length ≤ (l.filter q).length
  | [] => Nat.le_refl 0
  | x :: xs => by
    dsimp only [List.filter]
    cases hp : p x with
    | false =>
      cases q x with
      | false => exact length_filter_mono p q himp xs
      | true => dsimp only [List.length]; have := length_filter_mono p q himp xs; omega
    | true =>
      rw [himp x hp]
      dsimp only [List.length]
      have := length_filter_mono p q himp xs; omega

private def mmapNeeded (size : Nat) (rs : List MmapRegion) : Nat :=
  rs.foldl (fun acc r => if r.active then acc + r.size / size + 2 else acc) 0

private theorem mmapNeeded_foldl_shift (size : Nat) :
    ∀ (rs : List MmapRegion) (acc : Nat),
      rs.foldl (fun a r => if r.active then a + r.size / size + 2 else a) acc =
      acc + mmapNeeded size rs
  | [], acc => by simp [mmapNeeded]
  | r :: rs, acc => by
    unfold mmapNeeded
    dsimp only [List.foldl]
    rw [mmapNeeded_foldl_shift size rs, mmapNeeded_foldl_shift size rs]
    cases r.active <;> simp only [↓reduceIte, Bool.false_eq_true] <;> omega

private theorem mmapNeeded_cons (size : Nat) (r : MmapRegion) (rs : List MmapRegion) :
    mmapNeeded size (r :: rs) = (if r.active then r.size / size + 2 else 0) + mmapNeeded size rs := by
  unfold mmapNeeded; dsimp only [List.foldl]
  rw [mmapNeeded_foldl_shift size rs]
  cases r.active <;> simp only [↓reduceIte, Bool.false_eq_true, Nat.zero_add] <;> rfl

private theorem exists_disjoint_slot_aux (ρ : Nat → BitVec 64) (gLo size : Nat) (hsz : 0 < size) :
    ∀ (rs : List MmapRegion) (ks : List Nat),
      ks.Nodup →
      mmapNeeded size rs < ks.length →
      ∃ k ∈ ks, ∀ r ∈ rs, r.active = true →
        (ρ r.id).toNat + r.size ≤ gLo + k * size ∨ gLo + (k + 1) * size ≤ (ρ r.id).toNat
  | [], ks, _, hlen => by
    cases ks with
    | nil => simp [mmapNeeded] at hlen
    | cons k _ => exact ⟨k, List.mem_cons_self, fun _ hr => nomatch hr⟩
  | r :: rs, ks, hnd, hlen => by
    rw [mmapNeeded_cons] at hlen
    cases hact : r.active with
    | false =>
      simp only [hact, Bool.false_eq_true, ↓reduceIte, Nat.zero_add] at hlen
      obtain ⟨k, hkmem, hkdisj⟩ := exists_disjoint_slot_aux ρ gLo size hsz rs ks hnd hlen
      refine ⟨k, hkmem, fun r' hr' hact' => ?_⟩
      rcases List.mem_cons.mp hr' with rfl | htl
      · rw [hact] at hact'; cases hact'
      · exact hkdisj r' htl hact'
    | true =>
      simp only [hact, ↓reduceIte] at hlen
      set a := (ρ r.id).toNat
      set kMin := if a ≤ gLo then 0 else (a - gLo) / size
      set B := r.size / size + 2
      let pDisj : Nat → Bool := fun k => decide (a + r.size ≤ gLo + k * size ∨ gLo + (k + 1) * size ≤ a)
      let pOut : Nat → Bool := fun k => decide (¬ (kMin ≤ k ∧ k < kMin + B))
      have himp : ∀ k : Nat, pOut k = true → pDisj k = true := by
        intro k hk
        simp only [pOut, pDisj, decide_eq_true_eq] at hk ⊢
        exact Classical.byContradiction fun hcon => by
          have h1 : gLo + k * size < a + r.size := by omega
          have h2 : a < gLo + (k + 1) * size := by omega
          have hlo : kMin ≤ k := by
            dsimp only [kMin]
            split
            · exact Nat.zero_le k
            · rename_i hgt
              have hlt_sub : a - gLo < (k + 1) * size := by omega
              have hdiv : (a - gLo) / size < k + 1 := Nat.div_lt_of_lt_mul (by rwa [Nat.mul_comm])
              omega
          have hhi : k < kMin + B := by
            have hrem_r : r.size = size * (r.size / size) + r.size % size := (Nat.div_add_mod r.size size).symm
            have hmod_r : r.size % size < size := Nat.mod_lt r.size hsz
            dsimp only [kMin, B]
            split
            · rename_i hle
              have hks : k * size < (r.size / size + 1) * size := by
                have h1' : k * size < r.size := by omega
                have : (r.size / size + 1) * size = size * (r.size / size) + size := by
                  rw [Nat.add_mul, Nat.one_mul, Nat.mul_comm]
                omega
              have hlt : k < r.size / size + 1 := Nat.lt_of_mul_lt_mul_right hks
              omega
            · rename_i hgt
              have hrem_a : a - gLo = size * ((a - gLo) / size) + (a - gLo) % size :=
                (Nat.div_add_mod (a - gLo) size).symm
              have hmod_a : (a - gLo) % size < size := Nat.mod_lt (a - gLo) hsz
              have hks : k * size < ((a - gLo) / size + (r.size / size + 2)) * size := by
                have h1' : k * size < (a - gLo) + r.size := by omega
                have hmul : ((a - gLo) / size + (r.size / size + 2)) * size =
                    size * ((a - gLo) / size) + size * (r.size / size) + size + size := by
                  rw [Nat.add_mul, Nat.add_mul, Nat.mul_comm size ((a - gLo) / size),
                      Nat.mul_comm size (r.size / size)]
                  omega
                omega
              exact Nat.lt_of_mul_lt_mul_right hks
          exact hk ⟨hlo, hhi⟩
      have hlen_out := length_le_filter_not_range B kMin ks hnd
      have hlen_mono := length_filter_mono pOut pDisj himp ks
      dsimp only [pOut] at hlen_mono
      set ks' := ks.filter pDisj
      have hnd' : ks'.Nodup := nodup_filter_sublist pDisj hnd
      have hlen' : mmapNeeded size rs < ks'.length := by omega
      obtain ⟨k, hkmem', hkdisj⟩ := exists_disjoint_slot_aux ρ gLo size hsz rs ks' hnd' hlen'
      have hkmem : k ∈ ks := (List.mem_filter.mp hkmem').1
      have hkp : pDisj k = true := (List.mem_filter.mp hkmem').2
      simp only [pDisj, decide_eq_true_eq] at hkp
      refine ⟨k, hkmem, fun r' hr' hact' => ?_⟩
      rcases List.mem_cons.mp hr' with rfl | htl
      · exact hkp
      · exact hkdisj r' htl hact'

/-- Pigeonhole theorem: whenever `hasMmapPigeonholeGap ps size = true` and `size % PAGE_SIZE = 0`,
there exists a valid unmapped placement `base` satisfying `ValidMmapAddr m base size` (so the OOM
branch of `execMmapRel` is unreachable!). -/
theorem exists_validMmapAddr_of_pigeonhole {ρ : Nat → BitVec 64} {ps : PartialFastState}
    {m : Memory} (hm : MemAgrees ρ ps m) {size : Nat}
    (hszAlign : size % PAGE_SIZE = 0)
    (hgap : hasMmapPigeonholeGap ps size = true) :
    ∃ base : BitVec 64, ValidMmapAddr m base size := by
  unfold hasMmapPigeonholeGap at hgap
  simp only [Bool.and_eq_true, decide_eq_true_eq] at hgap
  rcases hgap with ⟨hszPos, hfit⟩
  set gLo := max MMAP_MIN_ADDR (Arm64.pageAlignUp ps.staticLoEnd)
  set gHi := min USER_VA_LIMIT ps.staticHiStart
  set needed := mmapNeeded size ps.mmaps
  have hfit' : gLo + (needed + 1) * size ≤ gHi := hfit
  have hnd : (List.range (needed + 1)).Nodup := List.nodup_range
  have hlen : needed < (List.range (needed + 1)).length := by simp
  obtain ⟨k, hkmem, hkdisj⟩ := exists_disjoint_slot_aux ρ gLo size hszPos ps.mmaps
    (List.range (needed + 1)) hnd hlen
  have hk_lt : k < needed + 1 := List.mem_range.mp hkmem
  have hmul_le : (k + 1) * size ≤ (needed + 1) * size := Nat.mul_le_mul_right size hk_lt
  have hbase_hi : gLo + k * size + size ≤ USER_VA_LIMIT := by
    have : gLo + (k + 1) * size = gLo + k * size + size := by rw [Nat.add_mul, Nat.one_mul]; omega
    have hgHi : gHi ≤ USER_VA_LIMIT := Nat.min_le_left _ _
    omega
  have hbase_lt64 : gLo + k * size < 2 ^ 64 := by unfold USER_VA_LIMIT at hbase_hi; omega
  let base : BitVec 64 := BitVec.ofNat 64 (gLo + k * size)
  have hbase_toNat : base.toNat = gLo + k * size := by
    dsimp only [base]; rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt hbase_lt64]
  have hgLo_align : gLo % PAGE_SIZE = 0 := by
    dsimp only [gLo]
    by_cases hle : MMAP_MIN_ADDR ≤ Arm64.pageAlignUp ps.staticLoEnd
    · rw [Nat.max_eq_right hle]; unfold Arm64.pageAlignUp PAGE_SIZE; omega
    · rw [Nat.max_eq_left (by omega)]; unfold MMAP_MIN_ADDR PAGE_SIZE; omega
  have hbase_align : base.toNat % PAGE_SIZE = 0 := by
    rw [hbase_toNat]; unfold PAGE_SIZE at hgLo_align hszAlign ⊢
    rw [Nat.add_mod, hgLo_align, Nat.mul_mod, hszAlign]; simp
  have hbase_min : MMAP_MIN_ADDR ≤ base.toNat := by
    rw [hbase_toNat]; have : MMAP_MIN_ADDR ≤ gLo := Nat.le_max_left _ _; omega
  have hcanMap : m.canMap base size = true := by
    apply allPerm_of_bytes
    intro off hoff
    set a := base + BitVec.ofNat 64 off
    have ha_toNat : a.toNat = gLo + k * size + off := by
      dsimp only [a]; unfold USER_VA_LIMIT at hbase_hi
      rw [BitVec.toNat_add, hbase_toNat, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega),
          Nat.mod_eq_of_lt (by omega)]
    have ha_lt : a.toNat < USER_VA_LIMIT := by omega
    have hnot_in : ∀ r ∈ ps.mmaps, ¬ InActiveMmap ρ r a := by
      intro r hrmem hin
      have hinLo := hin.2.1
      have hinHi := hin.2.2
      rw [ha_toNat] at hinLo hinHi
      have hks : gLo + (k + 1) * size = gLo + k * size + size := by rw [Nat.add_mul, Nat.one_mul]; omega
      rcases hkdisj r hrmem hin.1 with hL | hR <;> omega
    have hpeq := (hm.staticCells a ha_lt hnot_in).1
    rw [hpeq]
    by_cases hmp : (ps.fs.mem.perm a).mapped = true
    · exfalso
      have hgap_a := hm.staticGapUnmapped a ha_lt hmp
      have hlo_le : ps.staticLoEnd ≤ gLo := by
        have h1 : ps.staticLoEnd ≤ Arm64.pageAlignUp ps.staticLoEnd := by
          unfold Arm64.pageAlignUp PAGE_SIZE; omega
        exact Nat.le_trans h1 (Nat.le_max_right _ _)
      have hhi_le : gHi ≤ ps.staticHiStart := Nat.min_le_right _ _
      have : gLo + (k + 1) * size = gLo + k * size + size := by rw [Nat.add_mul, Nat.one_mul]; omega
      omega
    · simp only [Bool.not_eq_true] at hmp; simp only [hmp, Bool.not_false]
  exact ⟨base, hszPos, hszAlign, hbase_min, hbase_align, by rw [hbase_toNat]; exact hbase_hi, hcanMap⟩

private theorem canMap_byte_unmapped {m : Memory} {base : BitVec 64} {size off : Nat}
    (hoff : off < size) (hcm : m.canMap base size = true) :
    (m.perm (base + BitVec.ofNat 64 off)).mapped = false := by
  have hb := allPerm_mem_byte hoff hcm
  simpa only [Bool.not_eq_true'] using hb

private theorem mmap_rel_fm_cell (fm : FastMem) (sBase a : BitVec 64) (size : Nat) (protRw : Bool)
    (hshUnmapped : (a - sBase).toNat < size → fm.perm a = none) :
    (if protRw then fm.mapZero sBase size
     else (fm.mapZero sBase size).setPermNonFrozen sBase size Perm.protNone).cellAt a =
      if (a - sBase).toNat < size then
        some (some (if protRw then Perm.rw else Perm.protNone, {}), 0#8)
      else fm.cellAt a := by
  have hag0 := fastMem_agrees_toMemory fm
  have hagMz := FastMem.mapZero_agrees hag0 sBase size
  have hagSp := FastMem.setPermNonFrozen_agrees hagMz sBase size Perm.protNone
  cases protRw with
  | true =>
    simp only [↓reduceIte]
    rw [hagMz a]; unfold Mem.mapZero; dsimp only
    by_cases ha : (a - sBase).toNat < size
    · have hp : (fastMemToMemory fm).perm a = none := by
        rw [← FastMem.perm_eq hag0]; exact hshUnmapped ha
      have hcond : (decide ((a - sBase).toNat < size) && !((fastMemToMemory fm).perm a).mapped) = true := by
        rw [decide_eq_true ha, hp]; rfl
      rw [ite_true_of hcond, ite_true_of ha]; rfl
    · have hcond : ¬ ((decide ((a - sBase).toNat < size) && !((fastMemToMemory fm).perm a).mapped) = true) := by
        simp only [decide_eq_false ha, Bool.false_and, Bool.false_eq_true, not_false_eq_true]
      rw [ite_false_of hcond, ite_false_of ha]; rfl
  | false =>
    simp only [Bool.false_eq_true, ↓reduceIte]
    rw [hagSp a]
    by_cases ha : (a - sBase).toNat < size
    · have hp : (fastMemToMemory fm).perm a = none := by
        rw [← FastMem.perm_eq hag0]; exact hshUnmapped ha
      have hmz : ((fastMemToMemory fm).mapZero sBase size).cells a =
          some (some (Perm.rw, {}), 0#8) := by
        unfold Mem.mapZero; dsimp only
        have hcond : (decide ((a - sBase).toNat < size) && !((fastMemToMemory fm).perm a).mapped) = true := by
          rw [decide_eq_true ha, hp]; rfl
        rw [ite_true_of hcond]; rfl
      have hpmz : ((fastMemToMemory fm).mapZero sBase size).perm a = some Perm.rw := by
        unfold Mem.perm; rw [hmz]
      have hanmz : ((fastMemToMemory fm).mapZero sBase size).isAnon a = true := by
        unfold Mem.isAnon; rw [hmz]
      have hlfmz : ((fastMemToMemory fm).mapZero sBase size).isLazyFree a = false := by
        unfold Mem.isLazyFree; rw [hmz]
      have hrmz : ((fastMemToMemory fm).mapZero sBase size).read8 a = 0#8 := by
        unfold Mem.read8; rw [hmz]
      have hcond2 : (decide ((a - sBase).toNat < size) &&
          (((fastMemToMemory fm).mapZero sBase size).perm a).mapped &&
          !(((fastMemToMemory fm).mapZero sBase size).perm a).frozen) = true := by
        rw [decide_eq_true ha, hpmz]; rfl
      unfold Mem.setPermNonFrozen; dsimp only
      rw [ite_true_of hcond2, ite_true_of ha, hlfmz, hanmz, hrmz]
    · have hmz : ((fastMemToMemory fm).mapZero sBase size).cells a =
          (fastMemToMemory fm).cells a := by
        unfold Mem.mapZero; dsimp only
        have hcond : ¬ ((decide ((a - sBase).toNat < size) && !((fastMemToMemory fm).perm a).mapped) = true) := by
          simp only [decide_eq_false ha, Bool.false_and, Bool.false_eq_true, not_false_eq_true]
        rw [ite_false_of hcond]
      have hcond2 : ¬ ((decide ((a - sBase).toNat < size) &&
          (((fastMemToMemory fm).mapZero sBase size).perm a).mapped &&
          !(((fastMemToMemory fm).mapZero sBase size).perm a).frozen) = true) := by
        simp only [decide_eq_false ha, Bool.false_and, Bool.false_eq_true, not_false_eq_true]
      unfold Mem.setPermNonFrozen; dsimp only
      rw [ite_false_of hcond2, ite_false_of ha, hmz]; rfl

private theorem mmap_rel_m_cell (m : Memory) (base a : BitVec 64) (size : Nat) (protRw : Bool)
    (hreUnmapped : (a - base).toNat < size → (m.perm a).mapped = false) :
    (if protRw then m.mapZero base size
     else (m.mapZero base size).setPermNonFrozen base size Perm.protNone).cells a =
      if (a - base).toNat < size then
        some (some (if protRw then Perm.rw else Perm.protNone, {}), 0#8)
      else m.cells a := by
  cases protRw with
  | true =>
    simp only [↓reduceIte]
    unfold Mem.mapZero; dsimp only
    by_cases ha : (a - base).toNat < size
    · have hp := hreUnmapped ha
      have hcond : (decide ((a - base).toNat < size) && !(m.perm a).mapped) = true := by
        rw [decide_eq_true ha, hp]; rfl
      rw [ite_true_of hcond, ite_true_of ha]; rfl
    · have hcond : ¬ ((decide ((a - base).toNat < size) && !(m.perm a).mapped) = true) := by
        simp only [decide_eq_false ha, Bool.false_and, Bool.false_eq_true, not_false_eq_true]
      rw [ite_false_of hcond, ite_false_of ha]
  | false =>
    simp only [Bool.false_eq_true, ↓reduceIte]
    by_cases ha : (a - base).toNat < size
    · have hp := hreUnmapped ha
      have hmz : (m.mapZero base size).cells a = some (some (Perm.rw, {}), 0#8) := by
        unfold Mem.mapZero; dsimp only
        have hcond : (decide ((a - base).toNat < size) && !(m.perm a).mapped) = true := by
          rw [decide_eq_true ha, hp]; rfl
        rw [ite_true_of hcond]; rfl
      have hpmz : (m.mapZero base size).perm a = some Perm.rw := by
        unfold Mem.perm; rw [hmz]
      have hanmz : (m.mapZero base size).isAnon a = true := by
        unfold Mem.isAnon; rw [hmz]
      have hlfmz : (m.mapZero base size).isLazyFree a = false := by
        unfold Mem.isLazyFree; rw [hmz]
      have hrmz : (m.mapZero base size).read8 a = 0#8 := by
        unfold Mem.read8; rw [hmz]
      have hcond2 : (decide ((a - base).toNat < size) &&
          ((m.mapZero base size).perm a).mapped &&
          !((m.mapZero base size).perm a).frozen) = true := by
        rw [decide_eq_true ha, hpmz]; rfl
      unfold Mem.setPermNonFrozen; dsimp only
      rw [ite_true_of hcond2, ite_true_of ha, hlfmz, hanmz, hrmz]
    · have hmz : (m.mapZero base size).cells a = m.cells a := by
        unfold Mem.mapZero; dsimp only
        have hcond : ¬ ((decide ((a - base).toNat < size) && !(m.perm a).mapped) = true) := by
          simp only [decide_eq_false ha, Bool.false_and, Bool.false_eq_true, not_false_eq_true]
        rw [ite_false_of hcond]
      have hcond2 : ¬ ((decide ((a - base).toNat < size) &&
          ((m.mapZero base size).perm a).mapped &&
          !((m.mapZero base size).perm a).frozen) = true) := by
        simp only [decide_eq_false ha, Bool.false_and, Bool.false_eq_true, not_false_eq_true]
      unfold Mem.setPermNonFrozen; dsimp only
      rw [ite_false_of hcond2, ite_false_of ha, hmz]

/-- Universal relocatable `SYS_mmap` memory agreement (`protRw = true` for `PROT_READ|PROT_WRITE`,
`protRw = false` for `PROT_NONE`), holding for EVERY concrete `base` satisfying
`ValidMmapAddr m base size` under the extended relocation map `ρ' := ρ[id ↦ base]`. -/
theorem memAgrees_mmap_rel {ρ : Nat → BitVec 64} {ps : PartialFastState} {m : Memory}
    (hm : MemAgrees ρ ps m) (hgm : GuardedStaticMapped ps)
    {size : Nat} (protRw : Bool)
    (hszMax : size ≤ MAX_MMAP_SIZE)
    (hcnt : ps.mmaps.length < MAX_MMAP_COUNT)
    {base : BitVec 64} (hval : ValidMmapAddr m base size) :
    let id := ps.mmaps.length
    let sBase := shadowBaseOfId id
    let ρ' : Nat → BitVec 64 := fun k => if k = id then base else ρ k
    let reg : MmapRegion := { id := id, size := size, protRw := protRw, active := true }
    let fm' : FastMem :=
      if protRw then ps.fs.mem.mapZero sBase size
      else (ps.fs.mem.mapZero sBase size).setPermNonFrozen sBase size Perm.protNone
    let m' : Memory :=
      if protRw then m.mapZero base size
      else (m.mapZero base size).setPermNonFrozen base size Perm.protNone
    let ps' : PartialFastState :=
      { ps with fs := ps.fs.setMem fm',
                memTags := clearMemTagRange ps.memTags sBase.toNat size,
                mmaps := ps.mmaps ++ [reg] }
    MemAgrees ρ' ps' m' ∧
    m.KeepsFrozen m' ∧
    GuardedPreserved ps.guardedStatic m m' ∧
    GuardedStaticMapped ps' := by
  obtain ⟨hszPos, hszAlign, hbaseMin, hbaseAlign, hbaseHi, hcm⟩ := hval
  set id := ps.mmaps.length
  set sBase := shadowBaseOfId id
  set ρ' : Nat → BitVec 64 := fun k => if k = id then base else ρ k
  set reg : MmapRegion := { id := id, size := size, protRw := protRw, active := true }
  set fm' : FastMem :=
    if protRw then ps.fs.mem.mapZero sBase size
    else (ps.fs.mem.mapZero sBase size).setPermNonFrozen sBase size Perm.protNone
  set m' : Memory :=
    if protRw then m.mapZero base size
    else (m.mapZero base size).setPermNonFrozen base size Perm.protNone
  set ps' : PartialFastState :=
    { ps with fs := ps.fs.setMem fm',
              memTags := clearMemTagRange ps.memTags sBase.toNat size,
              mmaps := ps.mmaps ++ [reg] }
  have hsProps := shadowBaseOfId_props hcnt
  have hshWrap : sBase.toNat + size ≤ 2 ^ 64 := by
    dsimp only [sBase]; have := max_mmap_size_eq; have := hsProps.2.2; omega
  have hreWrap : base.toNat + size ≤ 2 ^ 64 := by unfold USER_VA_LIMIT at hbaseHi; omega
  have hshUnmapped : ∀ a : BitVec 64, (a - sBase).toNat < size → ps.fs.mem.perm a = none := by
    intro a ha
    have hr := (sub_lt_iff_nat hshWrap).mp ha
    exact hm.shadowFresh a (by dsimp only [sBase] at hr; rw [hsProps.1] at hr; dsimp only [id] at hr; omega)
  have hreUnmapped : ∀ a : BitVec 64, (a - base).toNat < size → (m.perm a).mapped = false := by
    intro a ha
    have hr := (sub_lt_iff_nat hreWrap).mp ha
    have ha_eq : base + BitVec.ofNat 64 (a.toNat - base.toNat) = a := by
      apply BitVec.eq_of_toNat_eq
      rw [BitVec.toNat_add, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega),
          Nat.mod_eq_of_lt (by omega)]; omega
    have hb := canMap_byte_unmapped (off := a.toNat - base.toNat) (by omega) hcm
    rwa [ha_eq] at hb
  have hfm'_cell : ∀ a : BitVec 64, fm'.cellAt a =
      if (a - sBase).toNat < size then
        some (some (if protRw then Perm.rw else Perm.protNone, {}), 0#8)
      else ps.fs.mem.cellAt a := fun a =>
    mmap_rel_fm_cell ps.fs.mem sBase a size protRw (hshUnmapped a)
  have hm'_cell : ∀ a : BitVec 64, m'.cells a =
      if (a - base).toNat < size then
        some (some (if protRw then Perm.rw else Perm.protNone, {}), 0#8)
      else m.cells a := fun a =>
    mmap_rel_m_cell m base a size protRw (hreUnmapped a)
  have hkf : m.KeepsFrozen m' := by
    cases protRw with
    | true => exact keepsFrozen_mapZero m base size
    | false =>
      exact keepsFrozen_trans (keepsFrozen_mapZero m base size)
        (keepsFrozen_setPermNonFrozen (m.mapZero base size) base size Perm.protNone)
  have hbase_disj_static : ∀ off < size, (ps.fs.mem.perm (base + BitVec.ofNat 64 off)).mapped = false := by
    intro off hoff
    set a := base + BitVec.ofNat 64 off
    have ha_lt : a.toNat < USER_VA_LIMIT := by
      dsimp only [a]; unfold USER_VA_LIMIT at hbaseHi ⊢
      rw [BitVec.toNat_add, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega),
          Nat.mod_eq_of_lt (by omega)]; omega
    have hm_unm := canMap_byte_unmapped hoff hcm
    by_cases hin : ∃ r ∈ ps.mmaps, InActiveMmap ρ r a
    · rcases hin with ⟨r, hrmem, hact, hlo, hhi⟩
      have hrb := hm.relBounds r hrmem
      have ha_eq : a = ρ r.id + BitVec.ofNat 64 (a.toNat - (ρ r.id).toNat) := by
        have hrhs : (ρ r.id + BitVec.ofNat 64 (a.toNat - (ρ r.id).toNat)).toNat = a.toNat := by
          have := user_va_limit_eq; have := a.isLt
          rw [BitVec.toNat_add, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega),
              Nat.mod_eq_of_lt (by omega)]; omega
        exact BitVec.eq_of_toNat_eq hrhs.symm
      have hpm := (hm.mmapCells r hrmem hact (a.toNat - (ρ r.id).toNat) (by omega)).1
      have hsp := (hm.shadowPerm r hrmem hact (a.toNat - (ρ r.id).toNat) (by omega)).1
      rw [← ha_eq] at hpm
      rw [hpm, hsp] at hm_unm; cases r.protRw <;> cases hm_unm
    · have hnot : ∀ r ∈ ps.mmaps, ¬ InActiveMmap ρ r a := fun r hr h => hin ⟨r, hr, h⟩
      have hpeq := (hm.staticCells a ha_lt hnot).1
      rw [← hpeq]; exact hm_unm
  have hgp : GuardedPreserved ps.guardedStatic m m' := by
    intro p hp a ha
    rw [hm'_cell a]
    have hnot : ¬ ((a - base).toNat < size) := by
      intro hlt
      have hr := (sub_lt_iff_nat hreWrap).mp hlt
      have ha_eq : base + BitVec.ofNat 64 (a.toNat - base.toNat) = a := by
        apply BitVec.eq_of_toNat_eq
        rw [BitVec.toNat_add, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega),
            Nat.mod_eq_of_lt (by omega)]; omega
      have hunm := hbase_disj_static (a.toNat - base.toNat) (by omega)
      rw [ha_eq] at hunm
      have hmp := (hgm p hp).2 a ha
      rw [hmp] at hunm; cases hunm
    exact ite_false_of hnot
  have hgm' : GuardedStaticMapped ps' := by
    intro p hp; obtain ⟨hplim, hpm⟩ := hgm p hp
    refine ⟨hplim, fun a ha => ?_⟩
    dsimp only [ps']; rw [setMem_mem]; unfold FastMem.perm; rw [hfm'_cell a]
    have hnot : ¬ ((a - sBase).toNat < size) := by
      intro hlt; have hr := (sub_lt_iff_nat hshWrap).mp hlt
      dsimp only [sBase] at hr; have := user_va_limit_eq; have := shadow_mmap_base_eq; have := hsProps.1; omega
    rw [ite_false_of hnot]; exact hpm a ha
  have hwf' : MmapsWellFormed (ps.mmaps ++ [reg]) := by
    have hlen_new : (ps.mmaps ++ [reg]).length = id + 1 := by simp [id]
    refine ⟨by omega, ?_, ?_, ?_⟩
    · intro r hr
      rcases List.mem_append.mp hr with hold | hnew
      · obtain ⟨h1, h2, h3, h4⟩ := hm.mmapsWf.2.1 r hold
        exact ⟨by omega, h2, h3, h4⟩
      · have rfl_r : r = reg := List.mem_singleton.mp hnew
        subst rfl_r; exact ⟨by rw [hlen_new]; dsimp only [reg]; omega, hszPos, hszAlign, hszMax⟩
    · intro k hk
      rw [hlen_new] at hk
      by_cases hkeq : k = id
      · exact ⟨reg, List.mem_append_right _ (List.mem_singleton.mpr rfl), hkeq.symm⟩
      · obtain ⟨r, hrmem, hrid⟩ := hm.mmapsWf.2.2.1 k (by omega)
        exact ⟨r, List.mem_append_left _ hrmem, hrid⟩
    · intro r1 hr1 r2 hr2 hid_eq
      rcases List.mem_append.mp hr1 with h1 | h1 <;> rcases List.mem_append.mp hr2 with h2 | h2
      · exact hm.mmapsWf.2.2.2 r1 h1 r2 h2 hid_eq
      · have := List.mem_singleton.mp h2; subst this
        have hlt := (hm.mmapsWf.2.1 r1 h1).1; dsimp only [reg, id] at hid_eq; omega
      · have := List.mem_singleton.mp h1; subst this
        have hlt := (hm.mmapsWf.2.1 r2 h2).1; dsimp only [reg, id] at hid_eq; omega
      · rw [List.mem_singleton.mp h1, List.mem_singleton.mp h2]
  have hdisj_old : ∀ r ∈ ps.mmaps, r.active = true →
      (ρ r.id).toNat + r.size ≤ base.toNat ∨ base.toNat + size ≤ (ρ r.id).toNat := by
    intro r hrmem hact
    exact Classical.byContradiction fun hcon => by
      have hov : (ρ r.id).toNat < base.toNat + size ∧ base.toNat < (ρ r.id).toNat + r.size := by omega
      let x := max (ρ r.id).toNat base.toNat
      have hx_ge1 : (ρ r.id).toNat ≤ x := Nat.le_max_left _ _
      have hx_ge2 : base.toNat ≤ x := Nat.le_max_right _ _
      have hx_or : x = (ρ r.id).toNat ∨ x = base.toNat := by
        dsimp only [x]
        by_cases hle : (ρ r.id).toNat ≤ base.toNat
        · exact Or.inr (Nat.max_eq_right hle)
        · exact Or.inl (Nat.max_eq_left (by omega))
      have hrb := hm.relBounds r hrmem
      have hx_lt : x < USER_VA_LIMIT := by rcases hx_or with hx | hx <;> omega
      let ax : BitVec 64 := BitVec.ofNat 64 x
      have hax_toNat : ax.toNat = x := by
        dsimp only [ax]; have := user_va_limit_eq
        rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
      have hax_r : ax = ρ r.id + BitVec.ofNat 64 (x - (ρ r.id).toNat) := by
        apply BitVec.eq_of_toNat_eq; rw [hax_toNat]
        have := user_va_limit_eq
        rw [BitVec.toNat_add, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega),
            Nat.mod_eq_of_lt (by omega)]; omega
      have hax_b : ax = base + BitVec.ofNat 64 (x - base.toNat) := by
        apply BitVec.eq_of_toNat_eq; rw [hax_toNat]
        have := user_va_limit_eq
        rw [BitVec.toNat_add, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega),
            Nat.mod_eq_of_lt (by omega)]; omega
      have hr_pos := (hm.mmapsWf.2.1 r hrmem).2.1
      have hmp := (hm.mmapCells r hrmem hact (x - (ρ r.id).toNat) (by rcases hx_or with hx | hx <;> omega)).1
      have hsp := (hm.shadowPerm r hrmem hact (x - (ρ r.id).toNat) (by rcases hx_or with hx | hx <;> omega)).1
      have hunm := canMap_byte_unmapped (off := x - base.toNat) (by rcases hx_or with hx | hx <;> omega) hcm
      rw [← hax_r] at hmp; rw [← hax_b] at hunm
      rw [hmp, hsp] at hunm; cases r.protRw <;> cases hunm
  have hrho_old : ∀ r ∈ ps.mmaps, (if r.id = id then base else ρ r.id) = ρ r.id := by
    intro r hrmem
    have hlt := (hm.mmapsWf.2.1 r hrmem).1
    exact ite_false_of (by dsimp only [id]; omega)
  have hrho_new : (if reg.id = id then base else ρ reg.id) = base := ite_true_of rfl
  have hsh_lt_user : ∀ a : BitVec 64, a.toNat < USER_VA_LIMIT → ¬ ((a - sBase).toNat < size) := by
    intro a ha hlt; have hr := (sub_lt_iff_nat hshWrap).mp hlt
    dsimp only [sBase] at hr; have := user_va_limit_eq; have := shadow_mmap_base_eq; have := hsProps.1; omega
  refine ⟨?_, hkf, hgp, hgm'⟩
  refine
    { mmapsWf := hwf'
      relBounds := fun r hr => by
        rcases List.mem_append.mp hr with hold | hnew
        · rw [hrho_old r hold]; exact hm.relBounds r hold
        · have := List.mem_singleton.mp hnew; subst this
          rw [hrho_new]; exact ⟨hbaseMin, hbaseAlign, hbaseHi⟩
      relDisjoint := fun r1 hr1 r2 hr2 hact1 hact2 hne => by
        rcases List.mem_append.mp hr1 with h1 | h1 <;> rcases List.mem_append.mp hr2 with h2 | h2
        · rw [hrho_old r1 h1, hrho_old r2 h2]; exact hm.relDisjoint r1 h1 r2 h2 hact1 hact2 hne
        · have := List.mem_singleton.mp h2; subst this
          rw [hrho_old r1 h1, hrho_new]
          exact hdisj_old r1 h1 hact1
        · have := List.mem_singleton.mp h1; subst this
          rw [hrho_old r2 h2, hrho_new]
          exact (hdisj_old r2 h2 hact2).symm
        · rw [List.mem_singleton.mp h1, List.mem_singleton.mp h2] at hne; exact absurd rfl hne
      relDisjointStatic := fun r hr hact off hoff => by
        rcases List.mem_append.mp hr with hold | hnew
        · rw [hrho_old r hold]
          dsimp only [ps']; rw [setMem_mem]; unfold FastMem.perm; rw [hfm'_cell]
          have hrb := hm.relBounds r hold
          have ha_lt : (ρ r.id + BitVec.ofNat 64 off).toNat < USER_VA_LIMIT := by
            have := user_va_limit_eq
            rw [BitVec.toNat_add, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega),
                Nat.mod_eq_of_lt (by omega)]; omega
          rw [ite_false_of (hsh_lt_user _ ha_lt)]
          exact hm.relDisjointStatic r hold hact off hoff
        · have := List.mem_singleton.mp hnew; subst this
          dsimp only [reg] at hoff
          rw [hrho_new]
          dsimp only [ps']; rw [setMem_mem]; unfold FastMem.perm; rw [hfm'_cell]
          have ha_lt : (base + BitVec.ofNat 64 off).toNat < USER_VA_LIMIT := by
            have := user_va_limit_eq
            rw [BitVec.toNat_add, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega),
                Nat.mod_eq_of_lt (by omega)]; omega
          rw [ite_false_of (hsh_lt_user _ ha_lt)]
          exact hbase_disj_static off hoff
      staticGapBounds := hm.staticGapBounds
      staticGapUnmapped := fun a ha hmp => by
        dsimp only [ps'] at hmp; rw [setMem_mem] at hmp
        unfold FastMem.perm at hmp; rw [hfm'_cell a, ite_false_of (hsh_lt_user a ha)] at hmp
        exact hm.staticGapUnmapped a ha hmp
      shadowFresh := fun a ha => by
        dsimp only [ps'] at ha ⊢; rw [setMem_mem]; unfold FastMem.perm; rw [hfm'_cell a]
        have hlen_new : (ps.mmaps ++ [reg]).length = id + 1 := by simp [id]
        rw [hlen_new] at ha
        have hnot : ¬ ((a - sBase).toNat < size) := by
          intro hlt; have hr := (sub_lt_iff_nat hshWrap).mp hlt
          dsimp only [sBase] at hr
          have hmul : (id + 1) * SHADOW_MMAP_STRIDE = id * SHADOW_MMAP_STRIDE + SHADOW_MMAP_STRIDE := by
            rw [Nat.add_mul, Nat.one_mul]
          have := max_mmap_size_eq; have := shadow_mmap_stride_eq; have := hsProps.1
          omega
        rw [ite_false_of hnot]
        exact hm.shadowFresh a (by
          have hmul : (id + 1) * SHADOW_MMAP_STRIDE = id * SHADOW_MMAP_STRIDE + SHADOW_MMAP_STRIDE := by
            rw [Nat.add_mul, Nat.one_mul]
          have := shadow_mmap_stride_eq; dsimp only [id] at hmul ha; omega)
      shadowPerm := fun r hr hact off hoff => by
        dsimp only [ps']; rw [setMem_mem]
        rcases List.mem_append.mp hr with hold | hnew
        · have hwf_r := hm.mmapsWf.2.1 r hold
          have hcnt_r : r.id < MAX_MMAP_COUNT := Nat.lt_of_lt_of_le hwf_r.1 hm.mmapsWf.1
          have hnot : ¬ ((r.shadowBase + BitVec.ofNat 64 off - sBase).toNat < size) := by
            intro hlt; have hrng := (sub_lt_iff_nat hshWrap).mp hlt
            have hadd := shadowBaseOfId_add_toNat hcnt_r (show off ≤ MAX_MMAP_SIZE by omega)
            dsimp only [MmapRegion.shadowBase, sBase] at hrng
            rw [hadd] at hrng
            have hdisj := PartialEvalSoundAux.shadowBaseOfId_disjoint hcnt_r hcnt
              hwf_r.2.2.2 hszMax (by dsimp only [id]; omega)
            rcases hdisj with hL | hR <;> omega
          have hceq : fm'.cellAt (r.shadowBase + BitVec.ofNat 64 off) =
              ps.fs.mem.cellAt (r.shadowBase + BitVec.ofNat 64 off) := by
            rw [hfm'_cell, ite_false_of hnot]
          have hp_eq : fm'.perm (r.shadowBase + BitVec.ofNat 64 off) =
              ps.fs.mem.perm (r.shadowBase + BitVec.ofNat 64 off) := by simp only [FastMem.perm, hceq]
          have hlf_eq : fm'.isLazyFree (r.shadowBase + BitVec.ofNat 64 off) =
              ps.fs.mem.isLazyFree (r.shadowBase + BitVec.ofNat 64 off) := by simp only [FastMem.isLazyFree, hceq]
          have han_eq : fm'.isAnon (r.shadowBase + BitVec.ofNat 64 off) =
              ps.fs.mem.isAnon (r.shadowBase + BitVec.ofNat 64 off) := by simp only [FastMem.isAnon, hceq]
          rw [hp_eq, hlf_eq, han_eq]; exact hm.shadowPerm r hold hact off hoff
        · have := List.mem_singleton.mp hnew; subst this
          dsimp only [reg] at hoff
          have hin : (reg.shadowBase + BitVec.ofNat 64 off - sBase).toNat < size := by
            have hsub : reg.shadowBase + BitVec.ofNat 64 off - sBase = BitVec.ofNat 64 off := by
              dsimp only [reg, MmapRegion.shadowBase, sBase]
              exact bv_add_sub_cancel_left _ _
            have := max_mmap_size_eq
            rw [hsub, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
            exact hoff
          have hceq := hfm'_cell (reg.shadowBase + BitVec.ofNat 64 off)
          rw [ite_true_of hin] at hceq
          exact ⟨by unfold FastMem.perm; rw [hceq],
                 by unfold FastMem.isLazyFree; rw [hceq],
                 by unfold FastMem.isAnon; rw [hceq]⟩
      userVa := fun a hmp => by
        unfold Mem.perm at hmp; rw [hm'_cell a] at hmp
        by_cases ha : (a - base).toNat < size
        · have hr := (sub_lt_iff_nat hreWrap).mp ha; omega
        · rw [ite_false_of ha] at hmp; exact hm.userVa a hmp
      noLazyFree := fun a => by
        unfold Mem.isLazyFree; rw [hm'_cell a]
        by_cases ha : (a - base).toNat < size
        · rw [ite_true_of ha]
        · rw [ite_false_of ha]; exact hm.noLazyFree a
      shadowNoLazyFree := fun a ha => by
        dsimp only [ps']; rw [setMem_mem]; unfold FastMem.isLazyFree
        rw [hfm'_cell a, ite_false_of (hsh_lt_user a ha)]; exact hm.shadowNoLazyFree a ha
      staticCells := fun a ha hnot => ?_
      mmapCells := fun r hr hact off hoff => ?_ }
  · dsimp only [ps']; rw [setMem_mem]
    have hnot_new : ¬ ((a - base).toNat < size) := by
      intro hlt; have hr := (sub_lt_iff_nat hreWrap).mp hlt
      apply hnot reg (List.mem_append_right _ (List.mem_singleton.mpr rfl))
      exact ⟨rfl, by dsimp only; rw [hrho_new]; exact hr.1, by dsimp only; rw [hrho_new]; exact hr.2⟩
    have hnot_old : ∀ r ∈ ps.mmaps, ¬ InActiveMmap ρ r a := by
      intro r hrmem hin
      apply hnot r (List.mem_append_left _ hrmem)
      exact ⟨hin.1, by dsimp only; rw [hrho_old r hrmem]; exact hin.2.1,
             by dsimp only; rw [hrho_old r hrmem]; exact hin.2.2⟩
    have hnot_sh := hsh_lt_user a ha
    have hfm_eq : fm'.cellAt a = ps.fs.mem.cellAt a := by rw [hfm'_cell a, ite_false_of hnot_sh]
    have hm_eq : m'.cells a = m.cells a := by rw [hm'_cell a, ite_false_of hnot_new]
    have hp_sh : fm'.perm a = ps.fs.mem.perm a := by simp only [FastMem.perm, hfm_eq]
    have hp_m : m'.perm a = m.perm a := by simp only [Mem.perm, hm_eq]
    have han_sh : fm'.isAnon a = ps.fs.mem.isAnon a := by simp only [FastMem.isAnon, hfm_eq]
    have han_m : m'.isAnon a = m.isAnon a := by simp only [Mem.isAnon, hm_eq]
    have hr_sh : fm'.read8 a = ps.fs.mem.read8 a := by
      rw [FastMem.read8_eq_of_cellAt, FastMem.read8_eq_of_cellAt, hfm_eq]
    have hr_m : m'.read8 a = m.read8 a := by simp only [Mem.read8, hm_eq]
    obtain ⟨hp0, han0, hb0⟩ := hm.staticCells a ha hnot_old
    refine ⟨by rw [hp_m, hp_sh, hp0], by rw [han_m, han_sh, han0], fun hmp => ?_⟩
    rw [hp_sh] at hmp; rw [hr_sh, hr_m]
    dsimp only [PartialFastState.getMemTag]
    rw [getMemTagAt_clearMemTagRange ps.memTags hshWrap a.isLt]
    have hnot_in_sh : ¬ (sBase.toNat ≤ a.toNat ∧ a.toNat < sBase.toNat + size) := by
      intro h; dsimp only [sBase] at h
      have := user_va_limit_eq; have := shadow_mmap_base_eq; have := hsProps.1; omega
    rw [ite_false_of hnot_in_sh]
    have hlen_new : (ps.mmaps ++ [reg]).length = ps.mmaps.length + 1 := by simp
    rw [hlen_new]
    exact byteTag_agrees_extend_rho (base := base) (hb0 hmp)
  · rcases List.mem_append.mp hr with hold | hnew
    · rw [hrho_old r hold]
      dsimp only [ps']; rw [setMem_mem]
      have hwf_r := hm.mmapsWf.2.1 r hold
      have hcnt_r : r.id < MAX_MMAP_COUNT := Nat.lt_of_lt_of_le hwf_r.1 hm.mmapsWf.1
      have hnot_sh : ¬ ((r.shadowBase + BitVec.ofNat 64 off - sBase).toNat < size) := by
        intro hlt; have hrng := (sub_lt_iff_nat hshWrap).mp hlt
        have hadd := shadowBaseOfId_add_toNat hcnt_r (show off ≤ MAX_MMAP_SIZE by omega)
        dsimp only [MmapRegion.shadowBase, sBase] at hrng
        rw [hadd] at hrng
        have hdisj := PartialEvalSoundAux.shadowBaseOfId_disjoint hcnt_r hcnt
          hwf_r.2.2.2 hszMax (by dsimp only [id]; omega)
        rcases hdisj with hL | hR <;> omega
      have hnot_re : ¬ ((ρ r.id + BitVec.ofNat 64 off - base).toNat < size) := by
        intro hlt; have hrng := (sub_lt_iff_nat hreWrap).mp hlt
        have hrb := hm.relBounds r hold
        have ha_nat : (ρ r.id + BitVec.ofNat 64 off).toNat = (ρ r.id).toNat + off := by
          have := user_va_limit_eq
          rw [BitVec.toNat_add, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega),
              Nat.mod_eq_of_lt (by omega)]
        rw [ha_nat] at hrng
        rcases hdisj_old r hold hact with hL | hR <;> omega
      have hfm_eq : fm'.cellAt (r.shadowBase + BitVec.ofNat 64 off) =
          ps.fs.mem.cellAt (r.shadowBase + BitVec.ofNat 64 off) := by
        rw [hfm'_cell, ite_false_of hnot_sh]
      have hm_eq : m'.cells (ρ r.id + BitVec.ofNat 64 off) =
          m.cells (ρ r.id + BitVec.ofNat 64 off) := by
        rw [hm'_cell, ite_false_of hnot_re]
      have hp_sh : fm'.perm (r.shadowBase + BitVec.ofNat 64 off) =
          ps.fs.mem.perm (r.shadowBase + BitVec.ofNat 64 off) := by simp only [FastMem.perm, hfm_eq]
      have hp_m : m'.perm (ρ r.id + BitVec.ofNat 64 off) =
          m.perm (ρ r.id + BitVec.ofNat 64 off) := by simp only [Mem.perm, hm_eq]
      have han_sh : fm'.isAnon (r.shadowBase + BitVec.ofNat 64 off) =
          ps.fs.mem.isAnon (r.shadowBase + BitVec.ofNat 64 off) := by simp only [FastMem.isAnon, hfm_eq]
      have han_m : m'.isAnon (ρ r.id + BitVec.ofNat 64 off) =
          m.isAnon (ρ r.id + BitVec.ofNat 64 off) := by simp only [Mem.isAnon, hm_eq]
      have hr_sh : fm'.read8 (r.shadowBase + BitVec.ofNat 64 off) =
          ps.fs.mem.read8 (r.shadowBase + BitVec.ofNat 64 off) := by
        rw [FastMem.read8_eq_of_cellAt, FastMem.read8_eq_of_cellAt, hfm_eq]
      have hr_m : m'.read8 (ρ r.id + BitVec.ofNat 64 off) =
          m.read8 (ρ r.id + BitVec.ofNat 64 off) := by simp only [Mem.read8, hm_eq]
      obtain ⟨hp0, han0, hb0⟩ := hm.mmapCells r hold hact off hoff
      refine ⟨by rw [hp_m, hp_sh, hp0], by rw [han_m, han_sh, han0], ?_⟩
      rw [hr_sh, hr_m]
      dsimp only [PartialFastState.getMemTag]
      rw [getMemTagAt_clearMemTagRange ps.memTags hshWrap (r.shadowBase + BitVec.ofNat 64 off).isLt]
      have hnot_in_sh : ¬ (sBase.toNat ≤ (r.shadowBase + BitVec.ofNat 64 off).toNat ∧
          (r.shadowBase + BitVec.ofNat 64 off).toNat < sBase.toNat + size) :=
        fun h => hnot_sh ((sub_lt_iff_nat hshWrap).mpr h)
      rw [ite_false_of hnot_in_sh]
      have hlen_new : (ps.mmaps ++ [reg]).length = ps.mmaps.length + 1 := by simp
      rw [hlen_new]
      exact byteTag_agrees_extend_rho (base := base) hb0
    · have := List.mem_singleton.mp hnew; subst this
      dsimp only [reg] at hoff
      rw [hrho_new]
      dsimp only [ps']; rw [setMem_mem]
      have hin_sh : (reg.shadowBase + BitVec.ofNat 64 off - sBase).toNat < size := by
        have hsub : reg.shadowBase + BitVec.ofNat 64 off - sBase = BitVec.ofNat 64 off := by
          dsimp only [reg, MmapRegion.shadowBase, sBase]
          exact bv_add_sub_cancel_left _ _
        have := max_mmap_size_eq
        rw [hsub, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
        exact hoff
      have hin_re : (base + BitVec.ofNat 64 off - base).toNat < size := by
        have hsub : base + BitVec.ofNat 64 off - base = BitVec.ofNat 64 off :=
          bv_add_sub_cancel_left _ _
        have := max_mmap_size_eq
        rw [hsub, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
        exact hoff
      have hfm_eq := hfm'_cell (reg.shadowBase + BitVec.ofNat 64 off)
      rw [ite_true_of hin_sh] at hfm_eq
      have hm_eq := hm'_cell (base + BitVec.ofNat 64 off)
      rw [ite_true_of hin_re] at hm_eq
      have hp_eq : m'.perm (base + BitVec.ofNat 64 off) = fm'.perm (reg.shadowBase + BitVec.ofNat 64 off) := by
        unfold Mem.perm FastMem.perm; rw [hm_eq, hfm_eq]
      have han_eq : m'.isAnon (base + BitVec.ofNat 64 off) = fm'.isAnon (reg.shadowBase + BitVec.ofNat 64 off) := by
        unfold Mem.isAnon FastMem.isAnon; rw [hm_eq, hfm_eq]
      have hr_sh : fm'.read8 (reg.shadowBase + BitVec.ofNat 64 off) = 0#8 := by
        rw [FastMem.read8_eq_of_cellAt, hfm_eq]
      have hr_m : m'.read8 (base + BitVec.ofNat 64 off) = 0#8 := by
        unfold Mem.read8; rw [hm_eq]
      refine ⟨hp_eq, han_eq, ?_⟩
      rw [hr_sh, hr_m]
      dsimp only [PartialFastState.getMemTag]
      rw [getMemTagAt_clearMemTagRange ps.memTags hshWrap (reg.shadowBase + BitVec.ofNat 64 off).isLt]
      have hin_nat : sBase.toNat ≤ (reg.shadowBase + BitVec.ofNat 64 off).toNat ∧
          (reg.shadowBase + BitVec.ofNat 64 off).toNat < sBase.toNat + size :=
        (sub_lt_iff_nat hshWrap).mp hin_sh
      rw [ite_true_of hin_nat]; rfl

private theorem deactivateMmap_mem_iff (mmaps : List MmapRegion) (id : Nat) (r : MmapRegion) :
    r ∈ deactivateMmap mmaps id ↔
      ∃ r0 ∈ mmaps, r = if r0.id == id then { r0 with active := false } else r0 := by
  unfold deactivateMmap
  simp only [List.mem_map]
  constructor
  · rintro ⟨r0, h0, rfl⟩; exact ⟨r0, h0, rfl⟩
  · rintro ⟨r0, h0, rfl⟩; exact ⟨r0, h0, rfl⟩

/-- Relocatable `SYS_munmap` memory agreement for an active region `r ∈ ps.mmaps`. -/
theorem memAgrees_munmap_rel {ρ : Nat → BitVec 64} {ps : PartialFastState} {m : Memory}
    (hm : MemAgrees ρ ps m) (hgm : GuardedStaticMapped ps)
    {r0 : MmapRegion} (hr0mem : r0 ∈ ps.mmaps) (hact0 : r0.active = true) :
    let sBase := r0.shadowBase
    let rBase := ρ r0.id
    let ps' : PartialFastState :=
      { ps with fs := ps.fs.setMem (ps.fs.mem.unmapNonFrozen sBase r0.size),
                memTags := clearMemTagRange ps.memTags sBase.toNat r0.size,
                mmaps := deactivateMmap ps.mmaps r0.id }
    untaggedAddr rBase = rBase ∧
    m.allPerm (fun p => !p.frozen) rBase r0.size = true ∧
    m.countRw rBase r0.size = (if r0.protRw then r0.size else 0) ∧
    MemAgrees ρ ps' (m.unmapNonFrozen rBase r0.size) ∧
    m.KeepsFrozen (m.unmapNonFrozen rBase r0.size) ∧
    GuardedPreserved ps.guardedStatic m (m.unmapNonFrozen rBase r0.size) ∧
    GuardedStaticMapped ps' := by
  set sBase := r0.shadowBase
  set rBase := ρ r0.id
  set ps' : PartialFastState :=
    { ps with fs := ps.fs.setMem (ps.fs.mem.unmapNonFrozen sBase r0.size),
              memTags := clearMemTagRange ps.memTags sBase.toNat r0.size,
              mmaps := deactivateMmap ps.mmaps r0.id }
  have hwf0 := hm.mmapsWf.2.1 r0 hr0mem
  have hcnt0 : r0.id < MAX_MMAP_COUNT := Nat.lt_of_lt_of_le hwf0.1 hm.mmapsWf.1
  have hsProps0 := shadowBaseOfId_props hcnt0
  have hrb0 := hm.relBounds r0 hr0mem
  have hshWrap : sBase.toNat + r0.size ≤ 2 ^ 64 := by
    dsimp only [sBase, MmapRegion.shadowBase]; have := max_mmap_size_eq; have := hsProps0.2.2; omega
  have hreWrap : rBase.toNat + r0.size ≤ 2 ^ 64 := by
    dsimp only [rBase]; unfold USER_VA_LIMIT at hrb0; omega
  have huntag : untaggedAddr rBase = rBase := untaggedAddr_eq_of_lt_userVa (by dsimp only [rBase]; omega)
  have hperm_r0 : ∀ off < r0.size,
      m.perm (rBase + BitVec.ofNat 64 off) = some (if r0.protRw then Perm.rw else Perm.protNone) := by
    intro off hoff
    rw [(hm.mmapCells r0 hr0mem hact0 off hoff).1, (hm.shadowPerm r0 hr0mem hact0 off hoff).1]
  have hall_nfrz : m.allPerm (fun p => !p.frozen) rBase r0.size = true := by
    apply allPerm_of_bytes
    intro off hoff
    rw [hperm_r0 off hoff]
    cases r0.protRw <;> rfl
  have hcount : m.countRw rBase r0.size = if r0.protRw then r0.size else 0 := by
    unfold Mem.countRw
    exact countPerm_eq_const (c := r0.protRw) r0.size rBase (fun k hk => by
      rw [hperm_r0 k hk]; cases r0.protRw <;> rfl)
  have hag0 := fastMem_agrees_toMemory ps.fs.mem
  have hagUnm := FastMem.unmapNonFrozen_agrees hag0 sBase r0.size
  have hsh_cell : ∀ a : BitVec 64, (ps.fs.mem.unmapNonFrozen sBase r0.size).cellAt a =
      if (a - sBase).toNat < r0.size then none else ps.fs.mem.cellAt a := by
    intro a; rw [hagUnm a]; unfold Mem.unmapNonFrozen; dsimp only
    rw [← FastMem.perm_eq hag0 a]
    by_cases ha : (a - sBase).toNat < r0.size
    · have hr := (sub_lt_iff_nat hshWrap).mp ha
      have ha_eq : sBase + BitVec.ofNat 64 (a.toNat - sBase.toNat) = a := by
        apply BitVec.eq_of_toNat_eq
        rw [BitVec.toNat_add, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega),
            Nat.mod_eq_of_lt (by omega)]; omega
      have hsp := (hm.shadowPerm r0 hr0mem hact0 (a.toNat - sBase.toNat) (by omega)).1
      rw [ha_eq] at hsp
      have hnf : (!(ps.fs.mem.perm a).frozen) = true := by rw [hsp]; cases r0.protRw <;> rfl
      simp only [ha, decide_true, hnf, Bool.and_self, ↓reduceIte]
    · simp only [ha, decide_false, Bool.false_and, Bool.false_eq_true, ↓reduceIte]; rfl
  have hm_cell : ∀ a : BitVec 64, (m.unmapNonFrozen rBase r0.size).cells a =
      if (a - rBase).toNat < r0.size then none else m.cells a := by
    intro a; unfold Mem.unmapNonFrozen; dsimp only
    by_cases ha : (a - rBase).toNat < r0.size
    · have hr := (sub_lt_iff_nat hreWrap).mp ha
      have ha_eq : rBase + BitVec.ofNat 64 (a.toNat - rBase.toNat) = a := by
        apply BitVec.eq_of_toNat_eq
        rw [BitVec.toNat_add, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega),
            Nat.mod_eq_of_lt (by omega)]; omega
      have hp := hperm_r0 (a.toNat - rBase.toNat) (by omega)
      rw [ha_eq] at hp
      have hnf : (!(m.perm a).frozen) = true := by rw [hp]; cases r0.protRw <;> rfl
      simp only [ha, decide_true, hnf, Bool.and_self, ↓reduceIte]
    · simp only [ha, decide_false, Bool.false_and, Bool.false_eq_true, ↓reduceIte]
  have hsh_lt_user : ∀ a : BitVec 64, a.toNat < USER_VA_LIMIT → ¬ ((a - sBase).toNat < r0.size) := by
    intro a ha hlt; have hr := (sub_lt_iff_nat hshWrap).mp hlt
    dsimp only [sBase, MmapRegion.shadowBase] at hr; have := user_va_limit_eq; have := shadow_mmap_base_eq; have := hsProps0.1; omega
  have hkf : m.KeepsFrozen (m.unmapNonFrozen rBase r0.size) := keepsFrozen_unmapNonFrozen m rBase r0.size
  have hgp : GuardedPreserved ps.guardedStatic m (m.unmapNonFrozen rBase r0.size) := by
    intro p hp a ha
    rw [hm_cell a]
    have hnot : ¬ ((a - rBase).toNat < r0.size) := by
      intro hlt; have hr := (sub_lt_iff_nat hreWrap).mp hlt
      have ha_eq : rBase + BitVec.ofNat 64 (a.toNat - rBase.toNat) = a := by
        apply BitVec.eq_of_toNat_eq
        rw [BitVec.toNat_add, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega),
            Nat.mod_eq_of_lt (by omega)]; omega
      have hunm := hm.relDisjointStatic r0 hr0mem hact0 (a.toNat - rBase.toNat) (by omega)
      rw [ha_eq] at hunm
      have hmp := (hgm p hp).2 a ha
      rw [hmp] at hunm; cases hunm
    exact ite_false_of hnot
  have hgm' : GuardedStaticMapped ps' := by
    intro p hp; obtain ⟨hplim, hpm⟩ := hgm p hp
    refine ⟨hplim, fun a ha => ?_⟩
    dsimp only [ps']; rw [setMem_mem]; unfold FastMem.perm; rw [hsh_cell a]
    rw [ite_false_of (hsh_lt_user a (by omega))]; exact hpm a ha
  have hwf' : MmapsWellFormed (deactivateMmap ps.mmaps r0.id) := by
    have hlen : (deactivateMmap ps.mmaps r0.id).length = ps.mmaps.length := by
      unfold deactivateMmap; exact List.length_map _
    refine ⟨by rw [hlen]; exact hm.mmapsWf.1, ?_, ?_, ?_⟩
    · intro r hr
      rw [hlen]
      obtain ⟨ra, hramem, rfl⟩ := (deactivateMmap_mem_iff ps.mmaps r0.id r).mp hr
      have hwfa := hm.mmapsWf.2.1 ra hramem
      by_cases heq : (ra.id == r0.id) = true
      · rw [ite_true_of heq]; exact hwfa
      · rw [ite_false_of heq]; exact hwfa
    · intro id hid; rw [hlen] at hid
      obtain ⟨ra, hramem, hraid⟩ := hm.mmapsWf.2.2.1 id hid
      refine ⟨if ra.id == r0.id then { ra with active := false } else ra,
        (deactivateMmap_mem_iff ps.mmaps r0.id _).mpr ⟨ra, hramem, rfl⟩, ?_⟩
      split <;> exact hraid
    · intro r1 hr1 r2 hr2 hid_eq
      obtain ⟨ra1, hra1, rfl⟩ := (deactivateMmap_mem_iff ps.mmaps r0.id r1).mp hr1
      obtain ⟨ra2, hra2, rfl⟩ := (deactivateMmap_mem_iff ps.mmaps r0.id r2).mp hr2
      have h1 : (if (ra1.id == r0.id) = true then { ra1 with active := false } else ra1).id = ra1.id := by
        split <;> rfl
      have h2 : (if (ra2.id == r0.id) = true then { ra2 with active := false } else ra2).id = ra2.id := by
        split <;> rfl
      rw [h1, h2] at hid_eq
      have heq := hm.mmapsWf.2.2.2 ra1 hra1 ra2 hra2 hid_eq
      subst heq; rfl
  have hact_orig : ∀ r ∈ deactivateMmap ps.mmaps r0.id, r.active = true →
      r ∈ ps.mmaps ∧ r.id ≠ r0.id := by
    intro r hr hact
    obtain ⟨ra, hramem, rfl⟩ := (deactivateMmap_mem_iff ps.mmaps r0.id r).mp hr
    by_cases heq : (ra.id == r0.id) = true
    · rw [ite_true_of heq] at hact; cases hact
    · rw [ite_false_of heq]
      exact ⟨hramem, fun h => heq (beq_iff_eq.mpr h)⟩
  refine ⟨huntag, hall_nfrz, hcount, ?_, hkf, hgp, hgm'⟩
  refine
    { mmapsWf := hwf'
      relBounds := fun r hr => by
        obtain ⟨ra, hramem, rfl⟩ := (deactivateMmap_mem_iff ps.mmaps r0.id r).mp hr
        by_cases heq : (ra.id == r0.id) = true
        · rw [ite_true_of heq]; exact hm.relBounds ra hramem
        · rw [ite_false_of heq]; exact hm.relBounds ra hramem
      relDisjoint := fun r1 hr1 r2 hr2 hact1 hact2 hne => by
        obtain ⟨hm1, _⟩ := hact_orig r1 hr1 hact1
        obtain ⟨hm2, _⟩ := hact_orig r2 hr2 hact2
        exact hm.relDisjoint r1 hm1 r2 hm2 hact1 hact2 hne
      relDisjointStatic := fun r hr hact off hoff => by
        obtain ⟨hrmem, _⟩ := hact_orig r hr hact
        dsimp only [ps']; rw [setMem_mem]; unfold FastMem.perm; rw [hsh_cell]
        have hrb := hm.relBounds r hrmem
        have ha_lt : (ρ r.id + BitVec.ofNat 64 off).toNat < USER_VA_LIMIT := by
          unfold USER_VA_LIMIT at hrb ⊢
          rw [BitVec.toNat_add, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega),
              Nat.mod_eq_of_lt (by omega)]; omega
        rw [ite_false_of (hsh_lt_user _ ha_lt)]
        exact hm.relDisjointStatic r hrmem hact off hoff
      staticGapBounds := hm.staticGapBounds
      staticGapUnmapped := fun a ha hmp => by
        dsimp only [ps'] at hmp; rw [setMem_mem] at hmp
        unfold FastMem.perm at hmp; rw [hsh_cell a, ite_false_of (hsh_lt_user a ha)] at hmp
        exact hm.staticGapUnmapped a ha hmp
      shadowFresh := fun a ha => by
        dsimp only [ps'] at ha ⊢; rw [setMem_mem]; unfold FastMem.perm; rw [hsh_cell a]
        have hlen : (deactivateMmap ps.mmaps r0.id).length = ps.mmaps.length := by
          unfold deactivateMmap; exact List.length_map _
        rw [hlen] at ha
        by_cases hlt : (a - sBase).toNat < r0.size
        · rw [ite_true_of hlt]
        · rw [ite_false_of hlt]; exact hm.shadowFresh a ha
      shadowPerm := fun r hr hact off hoff => by
        obtain ⟨hrmem, hne0⟩ := hact_orig r hr hact
        dsimp only [ps']; rw [setMem_mem]
        have hwf_r := hm.mmapsWf.2.1 r hrmem
        have hcnt_r : r.id < MAX_MMAP_COUNT := Nat.lt_of_lt_of_le hwf_r.1 hm.mmapsWf.1
        have hnot_sh : ¬ ((r.shadowBase + BitVec.ofNat 64 off - sBase).toNat < r0.size) := by
          intro hlt; have hrng := (sub_lt_iff_nat hshWrap).mp hlt
          have hadd := shadowBaseOfId_add_toNat hcnt_r (show off ≤ MAX_MMAP_SIZE by omega)
          dsimp only [MmapRegion.shadowBase, sBase] at hrng
          rw [hadd] at hrng
          have hdisj := PartialEvalSoundAux.shadowBaseOfId_disjoint hcnt_r hcnt0
            hwf_r.2.2.2 hwf0.2.2.2 hne0
          rcases hdisj with hL | hR <;> omega
        have hceq : (ps.fs.mem.unmapNonFrozen sBase r0.size).cellAt (r.shadowBase + BitVec.ofNat 64 off) =
            ps.fs.mem.cellAt (r.shadowBase + BitVec.ofNat 64 off) := by
          rw [hsh_cell, ite_false_of hnot_sh]
        have hp_eq : (ps.fs.mem.unmapNonFrozen sBase r0.size).perm (r.shadowBase + BitVec.ofNat 64 off) =
            ps.fs.mem.perm (r.shadowBase + BitVec.ofNat 64 off) := by simp only [FastMem.perm, hceq]
        have hlf_eq : (ps.fs.mem.unmapNonFrozen sBase r0.size).isLazyFree (r.shadowBase + BitVec.ofNat 64 off) =
            ps.fs.mem.isLazyFree (r.shadowBase + BitVec.ofNat 64 off) := by simp only [FastMem.isLazyFree, hceq]
        have han_eq : (ps.fs.mem.unmapNonFrozen sBase r0.size).isAnon (r.shadowBase + BitVec.ofNat 64 off) =
            ps.fs.mem.isAnon (r.shadowBase + BitVec.ofNat 64 off) := by simp only [FastMem.isAnon, hceq]
        rw [hp_eq, hlf_eq, han_eq]; exact hm.shadowPerm r hrmem hact off hoff
      userVa := fun a hmp => by
        unfold Mem.perm at hmp; rw [hm_cell a] at hmp
        by_cases ha : (a - rBase).toNat < r0.size
        · rw [ite_true_of ha] at hmp; cases hmp
        · rw [ite_false_of ha] at hmp; exact hm.userVa a hmp
      noLazyFree := fun a => by
        unfold Mem.isLazyFree; rw [hm_cell a]
        by_cases ha : (a - rBase).toNat < r0.size
        · rw [ite_true_of ha]
        · rw [ite_false_of ha]; exact hm.noLazyFree a
      shadowNoLazyFree := fun a ha => by
        dsimp only [ps']; rw [setMem_mem]; unfold FastMem.isLazyFree
        rw [hsh_cell a, ite_false_of (hsh_lt_user a ha)]; exact hm.shadowNoLazyFree a ha
      staticCells := fun a ha hnot => ?_
      mmapCells := fun r hr hact off hoff => ?_ }
  · dsimp only [ps']; rw [setMem_mem]
    have hfm_eq : (ps.fs.mem.unmapNonFrozen sBase r0.size).cellAt a = ps.fs.mem.cellAt a := by
      rw [hsh_cell a, ite_false_of (hsh_lt_user a ha)]
    have hp_sh : (ps.fs.mem.unmapNonFrozen sBase r0.size).perm a = ps.fs.mem.perm a := by
      simp only [FastMem.perm, hfm_eq]
    have han_sh : (ps.fs.mem.unmapNonFrozen sBase r0.size).isAnon a = ps.fs.mem.isAnon a := by
      simp only [FastMem.isAnon, hfm_eq]
    have hr_sh : (ps.fs.mem.unmapNonFrozen sBase r0.size).read8 a = ps.fs.mem.read8 a := by
      rw [FastMem.read8_eq_of_cellAt, FastMem.read8_eq_of_cellAt, hfm_eq]
    by_cases hin0 : (a - rBase).toNat < r0.size
    · have hrng := (sub_lt_iff_nat hreWrap).mp hin0
      have ha_eq : rBase + BitVec.ofNat 64 (a.toNat - rBase.toNat) = a := by
        apply BitVec.eq_of_toNat_eq
        rw [BitVec.toNat_add, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega),
            Nat.mod_eq_of_lt (by omega)]; omega
      have hunm_sh := hm.relDisjointStatic r0 hr0mem hact0 (a.toNat - rBase.toNat) (by omega)
      rw [ha_eq] at hunm_sh
      have hsh_pnone : ps.fs.mem.perm a = none := by
        cases hp : ps.fs.mem.perm a with
        | none => rfl
        | some _ => rw [hp] at hunm_sh; cases hunm_sh
      have hsh_anon_f : ps.fs.mem.isAnon a = false := by
        unfold FastMem.perm at hsh_pnone; unfold FastMem.isAnon
        cases hc : ps.fs.mem.cellAt a with
        | none => rfl
        | some c =>
          rcases c with ⟨p, b⟩
          cases p with
          | none => rfl
          | some pv => rw [hc] at hsh_pnone; cases hsh_pnone
      have hm_eq : (m.unmapNonFrozen rBase r0.size).cells a = none := by rw [hm_cell a, ite_true_of hin0]
      refine ⟨by rw [hp_sh, hsh_pnone]; unfold Mem.perm; rw [hm_eq],
              by rw [han_sh, hsh_anon_f]; unfold Mem.isAnon; rw [hm_eq],
              fun hmp => by rw [hp_sh, hsh_pnone] at hmp; cases hmp⟩
    · have hnot_old : ∀ r ∈ ps.mmaps, ¬ InActiveMmap ρ r a := by
        intro r hrmem hin
        by_cases hid : r.id = r0.id
        · have hr_eq := hm.mmapsWf.2.2.2 r hrmem r0 hr0mem hid
          subst hr_eq
          exact hin0 ((sub_lt_iff_nat hreWrap).mpr ⟨hin.2.1, hin.2.2⟩)
        · apply hnot r ((deactivateMmap_mem_iff ps.mmaps r0.id r).mpr
            ⟨r, hrmem, by rw [ite_false_of (fun h => hid (beq_iff_eq.mp h))]⟩)
          exact hin
      have hm_eq : (m.unmapNonFrozen rBase r0.size).cells a = m.cells a := by
        rw [hm_cell a, ite_false_of hin0]
      have hp_m : (m.unmapNonFrozen rBase r0.size).perm a = m.perm a := by simp only [Mem.perm, hm_eq]
      have han_m : (m.unmapNonFrozen rBase r0.size).isAnon a = m.isAnon a := by simp only [Mem.isAnon, hm_eq]
      have hr_m : (m.unmapNonFrozen rBase r0.size).read8 a = m.read8 a := by simp only [Mem.read8, hm_eq]
      obtain ⟨hp0, han0, hb0⟩ := hm.staticCells a ha hnot_old
      refine ⟨by rw [hp_m, hp_sh, hp0], by rw [han_m, han_sh, han0], fun hmp => ?_⟩
      rw [hp_sh] at hmp; rw [hr_sh, hr_m]
      dsimp only [PartialFastState.getMemTag]
      rw [getMemTagAt_clearMemTagRange ps.memTags hshWrap a.isLt]
      have hnot_sh : ¬ (sBase.toNat ≤ a.toNat ∧ a.toNat < sBase.toNat + r0.size) :=
        fun h => hsh_lt_user a ha ((sub_lt_iff_nat hshWrap).mpr h)
      rw [ite_false_of hnot_sh]
      have hlen : (deactivateMmap ps.mmaps r0.id).length = ps.mmaps.length := by
        unfold deactivateMmap; exact List.length_map _
      rw [hlen]; exact hb0 hmp
  · obtain ⟨hrmem, hne0⟩ := hact_orig r hr hact
    dsimp only [ps']; rw [setMem_mem]
    have hwf_r := hm.mmapsWf.2.1 r hrmem
    have hcnt_r : r.id < MAX_MMAP_COUNT := Nat.lt_of_lt_of_le hwf_r.1 hm.mmapsWf.1
    have hnot_sh : ¬ ((r.shadowBase + BitVec.ofNat 64 off - sBase).toNat < r0.size) := by
      intro hlt; have hrng := (sub_lt_iff_nat hshWrap).mp hlt
      have hadd := shadowBaseOfId_add_toNat hcnt_r (show off ≤ MAX_MMAP_SIZE by omega)
      dsimp only [MmapRegion.shadowBase, sBase] at hrng
      rw [hadd] at hrng
      have hdisj := PartialEvalSoundAux.shadowBaseOfId_disjoint hcnt_r hcnt0
        hwf_r.2.2.2 hwf0.2.2.2 hne0
      rcases hdisj with hL | hR <;> omega
    have hnot_re : ¬ ((ρ r.id + BitVec.ofNat 64 off - rBase).toNat < r0.size) := by
      intro hlt; have hrng := (sub_lt_iff_nat hreWrap).mp hlt
      have hrb := hm.relBounds r hrmem
      have ha_nat : (ρ r.id + BitVec.ofNat 64 off).toNat = (ρ r.id).toNat + off := by
        unfold USER_VA_LIMIT at hrb
        rw [BitVec.toNat_add, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega),
            Nat.mod_eq_of_lt (by omega)]
      rw [ha_nat] at hrng
      dsimp only [rBase] at hrng
      rcases hm.relDisjoint r hrmem r0 hr0mem hact hact0 hne0 with hL | hR <;> omega
    have hfm_eq : (ps.fs.mem.unmapNonFrozen sBase r0.size).cellAt (r.shadowBase + BitVec.ofNat 64 off) =
        ps.fs.mem.cellAt (r.shadowBase + BitVec.ofNat 64 off) := by
      rw [hsh_cell, ite_false_of hnot_sh]
    have hm_eq : (m.unmapNonFrozen rBase r0.size).cells (ρ r.id + BitVec.ofNat 64 off) =
        m.cells (ρ r.id + BitVec.ofNat 64 off) := by
      rw [hm_cell, ite_false_of hnot_re]
    have hp_sh : (ps.fs.mem.unmapNonFrozen sBase r0.size).perm (r.shadowBase + BitVec.ofNat 64 off) =
        ps.fs.mem.perm (r.shadowBase + BitVec.ofNat 64 off) := by simp only [FastMem.perm, hfm_eq]
    have hp_m : (m.unmapNonFrozen rBase r0.size).perm (ρ r.id + BitVec.ofNat 64 off) =
        m.perm (ρ r.id + BitVec.ofNat 64 off) := by simp only [Mem.perm, hm_eq]
    have han_sh : (ps.fs.mem.unmapNonFrozen sBase r0.size).isAnon (r.shadowBase + BitVec.ofNat 64 off) =
        ps.fs.mem.isAnon (r.shadowBase + BitVec.ofNat 64 off) := by simp only [FastMem.isAnon, hfm_eq]
    have han_m : (m.unmapNonFrozen rBase r0.size).isAnon (ρ r.id + BitVec.ofNat 64 off) =
        m.isAnon (ρ r.id + BitVec.ofNat 64 off) := by simp only [Mem.isAnon, hm_eq]
    have hr_sh : (ps.fs.mem.unmapNonFrozen sBase r0.size).read8 (r.shadowBase + BitVec.ofNat 64 off) =
        ps.fs.mem.read8 (r.shadowBase + BitVec.ofNat 64 off) := by
      rw [FastMem.read8_eq_of_cellAt, FastMem.read8_eq_of_cellAt, hfm_eq]
    have hr_m : (m.unmapNonFrozen rBase r0.size).read8 (ρ r.id + BitVec.ofNat 64 off) =
        m.read8 (ρ r.id + BitVec.ofNat 64 off) := by simp only [Mem.read8, hm_eq]
    obtain ⟨hp0, han0, hb0⟩ := hm.mmapCells r hrmem hact off hoff
    refine ⟨by rw [hp_m, hp_sh, hp0], by rw [han_m, han_sh, han0], ?_⟩
    rw [hr_sh, hr_m]
    dsimp only [PartialFastState.getMemTag]
    rw [getMemTagAt_clearMemTagRange ps.memTags hshWrap (r.shadowBase + BitVec.ofNat 64 off).isLt]
    have hnot_in_sh : ¬ (sBase.toNat ≤ (r.shadowBase + BitVec.ofNat 64 off).toNat ∧
        (r.shadowBase + BitVec.ofNat 64 off).toNat < sBase.toNat + r0.size) :=
      fun h => hnot_sh ((sub_lt_iff_nat hshWrap).mpr h)
    rw [ite_false_of hnot_in_sh]
    have hlen : (deactivateMmap ps.mmaps r0.id).length = ps.mmaps.length := by
      unfold deactivateMmap; exact List.length_map _
    rw [hlen]; exact hb0

/-! ## 3. `mkShadowState` Concrete-Projection Bridge (Reusing Unchanged `FastEval`) -/

/-- Construct a concrete `Arm64.State` whose CPU/memory shadow matches `fs` while keeping `s`'s
OS/signal/exclusive-oracle state. Used to invoke existing `FastEval.*_sound` theorems directly on
pure non-memory instructions. -/
@[expose] def mkShadowState (fs : FastState) (s : State) : State :=
  { regs := { regs := fun i => fs.regs.readGpr i }
    vregs := { regs := fun i => fs.regs.readVReg i }
    sp := fs.sp
    pc := fs.pc
    pstate := fs.pstate
    mem := fastMemToMemory fs.mem
    tpidrEl0 := s.tpidrEl0
    dit := s.dit
    fpsr := fs.fpsr
    exclFails := s.exclFails
    status := s.status
    os := s.os }

theorem mkShadowState_agrees {ρ : Nat → BitVec 64} {ps : PartialFastState} {s : State}
    (h : ps.Agrees ρ s) : ps.fs.Agrees (mkShadowState ps.fs s) :=
  { regs := ⟨fun _ => rfl, fun _ => rfl⟩
    sp := rfl
    pc := rfl
    pstate := rfl
    mem := fastMem_agrees_toMemory ps.fs.mem
    tpidrEl0 := h.tpidrEl0
    fpsr := rfl
    brkStart := h.brkStart
    brk := h.brk
    physMemAvail := h.physMemAvail
    fs := h.fs
    exclFails := h.exclFails
    trace := h.trace
    status := h.status
    sigAltStack := h.sigAltStack }

/-- Lift a pure VReg-writing `FastEval` result (`fs'.Agrees sSh'`) to `PartialFastState.Agrees`
when `s'` and `sSh'` modify only `vreg rd`, `pc`, and optionally `fpsr` (preserving all other
registers, flags, memory, and OS state). -/
theorem agrees_of_shadow_vreg_op {ρ : Nat → BitVec 64} {ps : PartialFastState}
    {fs' : FastState} {s s' sSh' : State}
    (h : ps.Agrees ρ s) (rd : BitVec 5) (tag : VRegTag)
    (hag' : fs'.Agrees sSh')
    (hgpr_s : ∀ i : BitVec 5, i ≠ 31#5 → s'.readReg64 (.gpr i) = s.readReg64 (.gpr i))
    (hgpr_sh : ∀ i : BitVec 5, i ≠ 31#5 → sSh'.readReg64 (.gpr i) = ps.fs.readReg64 (.gpr i))
    (hvreg_other_s : ∀ i : BitVec 5, i ≠ rd → s'.readVReg128 i = s.readVReg128 i)
    (hvreg_other_sh : ∀ i : BitVec 5, i ≠ rd → sSh'.readVReg128 i = ps.fs.readVReg128 i)
    (hvreg_rd : VRegTag.Agrees ρ ps.mmaps.length (sSh'.readVReg128 rd) (s'.readVReg128 rd) tag)
    (hsp : s'.sp = s.sp ∧ sSh'.sp = ps.fs.sp)
    (hpc : s'.pc = sSh'.pc)
    (hpst : s'.pstate = s.pstate ∧ sSh'.pstate = ps.fs.pstate)
    (hfpsr : ps.fpsrPoison = false → s'.fpsr = sSh'.fpsr)
    (hmem : s'.mem = s.mem ∧ sSh'.mem = fastMemToMemory ps.fs.mem)
    (htpidr : s'.tpidrEl0 = s.tpidrEl0 ∧ sSh'.tpidrEl0 = s.tpidrEl0)
    (hos : s'.os = s.os ∧ sSh'.os = s.os)
    (hexcl : s'.exclFails = s.exclFails ∧ sSh'.exclFails = s.exclFails)
    (hstat : s'.status = s.status ∧ sSh'.status = s.status) :
    ({ ps with fs := fs' }.setVRegTag rd tag).Agrees ρ s' := by
  obtain ⟨v', hupd⟩ := setVRegTag_eq_update { ps with fs := fs' } rd tag
  have hfs_eq : ({ ps with fs := fs' }.setVRegTag rd tag).fs = fs' := by rw [hupd]
  have hmmaps_eq : ({ ps with fs := fs' }.setVRegTag rd tag).mmaps = ps.mmaps := by rw [hupd]
  have hmt_eq : ({ ps with fs := fs' }.setVRegTag rd tag).memTags = ps.memTags := by rw [hupd]
  have hlo_eq : ({ ps with fs := fs' }.setVRegTag rd tag).staticLoEnd = ps.staticLoEnd := by rw [hupd]
  have hhi_eq : ({ ps with fs := fs' }.setVRegTag rd tag).staticHiStart = ps.staticHiStart := by rw [hupd]
  have hpp_eq : ({ ps with fs := fs' }.setVRegTag rd tag).pstatePoison = ps.pstatePoison := by rw [hupd]
  have hfp_eq : ({ ps with fs := fs' }.setVRegTag rd tag).fpsrPoison = ps.fpsrPoison := by rw [hupd]
  have hgt_eq : ∀ r, ({ ps with fs := fs' }.setVRegTag rd tag).getGprTag r = ps.getGprTag r :=
    fun r => by rw [hupd]; rfl
  refine
    { gprs := fun i hne => by
        rw [hfs_eq, hmmaps_eq, hgt_eq, FastState.readReg64_eq hag', hgpr_sh i hne, hgpr_s i hne]
        exact h.gprs i hne
      vregs := fun i => by
        rw [hfs_eq, hmmaps_eq, FastState.readVReg128_eq hag']
        by_cases hi : i = rd
        · subst hi
          rw [getVRegTag_setVRegTag_same]; exact hvreg_rd
        · rw [getVRegTag_setVRegTag_ne _ (Ne.symm hi), hvreg_other_sh i hi, hvreg_other_s i hi]
          exact h.vregs i
      sp := by rw [hfs_eq, hag'.sp, hsp.2, hsp.1]; exact h.sp
      pc := by rw [hfs_eq, hag'.pc, hpc]
      pstate := fun hp => by
        rw [hpp_eq] at hp; rw [hfs_eq, hag'.pstate, hpst.2, hpst.1]; exact h.pstate hp
      fpsr := fun hf => by
        rw [hfp_eq] at hf; rw [hfs_eq, hag'.fpsr, hfpsr hf]
      mem := by
        rw [hmem.1]
        exact memAgrees_congr_cellAt h.mem
          (fun a => by rw [hfs_eq, hag'.mem a, hmem.2]; rfl) hmmaps_eq hmt_eq hlo_eq hhi_eq
      tpidrEl0 := by rw [hfs_eq, hag'.tpidrEl0, htpidr.2, htpidr.1]
      brkStart := by
        rw [hfs_eq, hag'.brkStart]; unfold CpuState.brkStart; rw [hos.2, hos.1]
      brk := by
        rw [hfs_eq, hag'.brk]; unfold CpuState.brk; rw [hos.2, hos.1]
      physMemAvail := by
        rw [hfs_eq, hag'.physMemAvail]; unfold CpuState.physMemAvail; rw [hos.2, hos.1]
      fs := by
        rw [hfs_eq]; have hf := hag'.fs
        unfold CpuState.fs at hf ⊢; rw [hos.2] at hf; rw [hos.1]; exact hf
      exclFails := by rw [hfs_eq, hag'.exclFails, hexcl.2, hexcl.1]
      trace := by
        rw [hfs_eq, hag'.trace]; unfold CpuState.trace; rw [hos.2, hos.1]
      status := by rw [hfs_eq, hag'.status, hstat.2, hstat.1]
      sigAltStack := by
        rw [hfs_eq, hag'.sigAltStack]; unfold CpuState.sigAltStack; rw [hos.2, hos.1]
      sigInv := by
        have hsi := h.sigInv
        unfold PartialSigStateInv CpuState.sigPending CpuState.sigMask at hsi ⊢
        rw [hos.1]; exact hsi }

/-- Lift a pure GPR-writing `FastEval` result (`fs'.Agrees sSh'`) to `PartialFastState.Agrees`
when `s'` and `sSh'` modify only `gpr rd` (`rd ≠ .sp`), `pc`, and optionally `fpsr`. -/
theorem agrees_of_shadow_gpr_op {ρ : Nat → BitVec 64} {ps : PartialFastState}
    {fs' : FastState} {s s' sSh' : State}
    (h : ps.Agrees ρ s) (rd : Reg) (_hrd_sp : rd ≠ .sp) (tag : RegTag)
    (hag' : fs'.Agrees sSh')
    (hgpr_other_s : ∀ i : BitVec 5, i ≠ 31#5 → Reg.gpr i ≠ rd → s'.readReg64 (.gpr i) = s.readReg64 (.gpr i))
    (hgpr_other_sh : ∀ i : BitVec 5, i ≠ 31#5 → Reg.gpr i ≠ rd → sSh'.readReg64 (.gpr i) = ps.fs.readReg64 (.gpr i))
    (hgpr_rd : ∀ i : BitVec 5, i ≠ 31#5 → Reg.gpr i = rd →
      RegTag.Agrees ρ ps.mmaps.length (sSh'.readReg64 (.gpr i)) (s'.readReg64 (.gpr i)) tag)
    (hvreg_s : ∀ i : BitVec 5, s'.readVReg128 i = s.readVReg128 i)
    (hvreg_sh : ∀ i : BitVec 5, sSh'.readVReg128 i = ps.fs.readVReg128 i)
    (hsp : s'.sp = s.sp ∧ sSh'.sp = ps.fs.sp)
    (hpc : s'.pc = sSh'.pc)
    (hpst : s'.pstate = s.pstate ∧ sSh'.pstate = ps.fs.pstate)
    (hfpsr : ps.fpsrPoison = false → s'.fpsr = sSh'.fpsr)
    (hmem : s'.mem = s.mem ∧ sSh'.mem = fastMemToMemory ps.fs.mem)
    (htpidr : s'.tpidrEl0 = s.tpidrEl0 ∧ sSh'.tpidrEl0 = s.tpidrEl0)
    (hos : s'.os = s.os ∧ sSh'.os = s.os)
    (hexcl : s'.exclFails = s.exclFails ∧ sSh'.exclFails = s.exclFails)
    (hstat : s'.status = s.status ∧ sSh'.status = s.status) :
    ({ ps with fs := fs' }.setGprTag rd tag).Agrees ρ s' := by
  obtain ⟨g', hupd⟩ := setGprTag_eq_update { ps with fs := fs' } rd tag
  have hfs_eq : ({ ps with fs := fs' }.setGprTag rd tag).fs = fs' := by rw [hupd]
  have hmmaps_eq : ({ ps with fs := fs' }.setGprTag rd tag).mmaps = ps.mmaps := by rw [hupd]
  have hmt_eq : ({ ps with fs := fs' }.setGprTag rd tag).memTags = ps.memTags := by rw [hupd]
  have hlo_eq : ({ ps with fs := fs' }.setGprTag rd tag).staticLoEnd = ps.staticLoEnd := by rw [hupd]
  have hhi_eq : ({ ps with fs := fs' }.setGprTag rd tag).staticHiStart = ps.staticHiStart := by rw [hupd]
  have hpp_eq : ({ ps with fs := fs' }.setGprTag rd tag).pstatePoison = ps.pstatePoison := by rw [hupd]
  have hfp_eq : ({ ps with fs := fs' }.setGprTag rd tag).fpsrPoison = ps.fpsrPoison := by rw [hupd]
  have hvt_eq : ∀ i, ({ ps with fs := fs' }.setGprTag rd tag).getVRegTag i = ps.getVRegTag i :=
    fun i => by rw [hupd]; rfl
  refine
    { gprs := fun i hne => by
        rw [hfs_eq, hmmaps_eq, FastState.readReg64_eq hag']
        by_cases hi : Reg.gpr i = rd
        · rw [← hi, getGprTag_setGprTag_same _ (.gpr i) tag hne]
          exact hgpr_rd i hne hi
        · rw [getGprTag_setGprTag_ne _ (Ne.symm hi), hgpr_other_sh i hne hi, hgpr_other_s i hne hi]
          exact h.gprs i hne
      vregs := fun i => by
        rw [hfs_eq, hmmaps_eq, hvt_eq, FastState.readVReg128_eq hag', hvreg_sh i, hvreg_s i]
        exact h.vregs i
      sp := by rw [hfs_eq, hag'.sp, hsp.2, hsp.1]; exact h.sp
      pc := by rw [hfs_eq, hag'.pc, hpc]
      pstate := fun hp => by
        rw [hpp_eq] at hp; rw [hfs_eq, hag'.pstate, hpst.2, hpst.1]; exact h.pstate hp
      fpsr := fun hf => by
        rw [hfp_eq] at hf; rw [hfs_eq, hag'.fpsr, hfpsr hf]
      mem := by
        rw [hmem.1]
        exact memAgrees_congr_cellAt h.mem
          (fun a => by rw [hfs_eq, hag'.mem a, hmem.2]; rfl) hmmaps_eq hmt_eq hlo_eq hhi_eq
      tpidrEl0 := by rw [hfs_eq, hag'.tpidrEl0, htpidr.2, htpidr.1]
      brkStart := by
        rw [hfs_eq, hag'.brkStart]; unfold CpuState.brkStart; rw [hos.2, hos.1]
      brk := by
        rw [hfs_eq, hag'.brk]; unfold CpuState.brk; rw [hos.2, hos.1]
      physMemAvail := by
        rw [hfs_eq, hag'.physMemAvail]; unfold CpuState.physMemAvail; rw [hos.2, hos.1]
      fs := by
        rw [hfs_eq]; have hf := hag'.fs
        unfold CpuState.fs at hf ⊢; rw [hos.2] at hf; rw [hos.1]; exact hf
      exclFails := by rw [hfs_eq, hag'.exclFails, hexcl.2, hexcl.1]
      trace := by
        rw [hfs_eq, hag'.trace]; unfold CpuState.trace; rw [hos.2, hos.1]
      status := by rw [hfs_eq, hag'.status, hstat.2, hstat.1]
      sigAltStack := by
        rw [hfs_eq, hag'.sigAltStack]; unfold CpuState.sigAltStack; rw [hos.2, hos.1]
      sigInv := by
        have hsi := h.sigInv
        unfold PartialSigStateInv CpuState.sigPending CpuState.sigMask at hsi ⊢
        rw [hos.1]; exact hsi }

/-- Lift a pure flag-setting `FastEval` result (`fs'.Agrees sSh'`, e.g. `fpCompare`) to
`PartialFastState.Agrees` with `pstatePoison := false`. -/
theorem agrees_of_shadow_pstate_op {ρ : Nat → BitVec 64} {ps : PartialFastState}
    {fs' : FastState} {s s' sSh' : State}
    (h : ps.Agrees ρ s)
    (hag' : fs'.Agrees sSh')
    (hgpr_s : ∀ i : BitVec 5, i ≠ 31#5 → s'.readReg64 (.gpr i) = s.readReg64 (.gpr i))
    (hgpr_sh : ∀ i : BitVec 5, i ≠ 31#5 → sSh'.readReg64 (.gpr i) = ps.fs.readReg64 (.gpr i))
    (hvreg_s : ∀ i : BitVec 5, s'.readVReg128 i = s.readVReg128 i)
    (hvreg_sh : ∀ i : BitVec 5, sSh'.readVReg128 i = ps.fs.readVReg128 i)
    (hsp : s'.sp = s.sp ∧ sSh'.sp = ps.fs.sp)
    (hpc : s'.pc = sSh'.pc)
    (hpst : s'.pstate = sSh'.pstate)
    (hfpsr : ps.fpsrPoison = false → s'.fpsr = sSh'.fpsr)
    (hmem : s'.mem = s.mem ∧ sSh'.mem = fastMemToMemory ps.fs.mem)
    (htpidr : s'.tpidrEl0 = s.tpidrEl0 ∧ sSh'.tpidrEl0 = s.tpidrEl0)
    (hos : s'.os = s.os ∧ sSh'.os = s.os)
    (hexcl : s'.exclFails = s.exclFails ∧ sSh'.exclFails = s.exclFails)
    (hstat : s'.status = s.status ∧ sSh'.status = s.status) :
    ({ ps with fs := fs', pstatePoison := false }).Agrees ρ s' :=
  { gprs := fun i hne => by
      dsimp only [PartialFastState.getGprTag]
      rw [FastState.readReg64_eq hag', hgpr_sh i hne, hgpr_s i hne]; exact h.gprs i hne
    vregs := fun i => by
      dsimp only [PartialFastState.getVRegTag]
      rw [FastState.readVReg128_eq hag', hvreg_sh i, hvreg_s i]; exact h.vregs i
    sp := by rw [hag'.sp, hsp.2, hsp.1]; exact h.sp
    pc := by rw [hag'.pc, hpc]
    pstate := fun _ => by rw [hag'.pstate, hpst]
    fpsr := fun hf => by rw [hag'.fpsr, hfpsr hf]
    mem := by
      rw [hmem.1]
      exact memAgrees_congr_cellAt h.mem (fun a => by rw [hag'.mem a, hmem.2]; rfl) rfl rfl rfl rfl
    tpidrEl0 := by rw [hag'.tpidrEl0, htpidr.2, htpidr.1]
    brkStart := by rw [hag'.brkStart]; unfold CpuState.brkStart; rw [hos.2, hos.1]
    brk := by rw [hag'.brk]; unfold CpuState.brk; rw [hos.2, hos.1]
    physMemAvail := by rw [hag'.physMemAvail]; unfold CpuState.physMemAvail; rw [hos.2, hos.1]
    fs := by
      have hf := hag'.fs
      unfold CpuState.fs at hf ⊢; rw [hos.2] at hf; rw [hos.1]; exact hf
    exclFails := by rw [hag'.exclFails, hexcl.2, hexcl.1]
    trace := by rw [hag'.trace]; unfold CpuState.trace; rw [hos.2, hos.1]
    status := by rw [hag'.status, hstat.2, hstat.1]
    sigAltStack := by rw [hag'.sigAltStack]; unfold CpuState.sigAltStack; rw [hos.2, hos.1]
    sigInv := by
      have hsi := h.sigInv
      unfold PartialSigStateInv CpuState.sigPending CpuState.sigMask at hsi ⊢
      rw [hos.1]; exact hsi }

/-! ## 4. Spec-Free `PartialHookPost`, `applyHookReturn_agrees`, and `initPartialState_agrees_of_fast` -/

/-- Spec-free AAPCS64 callee-saved register preservation (`sp`, `x19..x29`, low 64 bits of `v8..v15`). -/
structure PartialCalleeSaved (s0 sf : State) : Prop where
  sp : sf.sp = s0.sp
  gpr : ∀ idx : BitVec 5, 19 ≤ idx.toNat → idx.toNat ≤ 29 →
    sf.readReg64 (.gpr idx) = s0.readReg64 (.gpr idx)
  vreg_lo64 : ∀ idx : BitVec 5, 8 ≤ idx.toNat → idx.toNat ≤ 15 →
    (sf.readVReg128 idx).truncate 64 = (s0.readVReg128 idx).truncate 64

/-- Spec-free Hoare-hook postcondition summary matching `Stage1HookRules.Stage1HookPost`
field-for-field without importing `ProofLib` or any crypto specifications. -/
structure PartialHookPost (writableDom : BitVec 64 → Prop) (s0 sf : State) : Prop where
  status_eq : sf.status = .Running
  pc_eq : sf.pc = s0.readReg64 Reg.x30
  os_eq : sf.os = s0.os
  tpidrEl0_eq : sf.tpidrEl0 = s0.tpidrEl0
  excl_suffix : sf.exclFails <:+ s0.exclFails
  calleeSaved : PartialCalleeSaved s0 sf
  userVaMapped : PartialUserVaMappedMem sf.mem
  sigStateInv : PartialSigStateInv sf
  mem_outside : ∀ a, ¬ writableDom a → sf.mem.cells a = s0.mem.cells a
  mem_perm : ∀ a, sf.mem.perm a = s0.mem.perm a
  mem_anon : ∀ a, sf.mem.isAnon a = s0.mem.isAnon a
  mem_lazyFree : ∀ a, sf.mem.isLazyFree a = s0.mem.isLazyFree a
  keepsFrozen : s0.mem.KeepsFrozen sf.mem

private theorem btGet5_btSet {α : Type _} (t : BinTree α) (k i : Nat) (v : α)
    (hk : k < 32) (hi : i < 32) :
    btGet 5 (btSet 5 t k v) i = if i = k then some v else btGet 5 t i := by
  by_cases heq : i = k
  · subst heq; rw [ite_true_of rfl, btGet_btSet_same' 5 i t v]
  · rw [ite_false_of heq, btGet_btSet_ne 5 k i t v hk hi (Ne.symm heq)]

private theorem btGet5_btSet_getD {α : Type _} (d : α) (t : BinTree α) (k i : Nat) (v : α)
    (hk : k < 32) (hi : i < 32) :
    (btGet 5 (btSet 5 t k v) i).getD d = if i = k then v else (btGet 5 t i).getD d := by
  rw [btGet5_btSet t k i v hk hi]
  by_cases heq : i = k
  · rw [ite_true_of heq, ite_true_of heq]; rfl
  · rw [ite_false_of heq, ite_false_of heq]

private theorem btGet5_pHi_getD (t : BinTree VRegTag) (k i : Nat) (hk : k < 32) (hi : i < 32) :
    (btGet 5 (btSet 5 t k ((btGet 5 t k).getD .conc).poisonHi64) i).getD .conc =
      if i = k then ((btGet 5 t i).getD .conc).poisonHi64 else (btGet 5 t i).getD .conc := by
  rw [btGet5_btSet_getD .conc t k i _ hk hi]
  by_cases heq : i = k
  · subst heq; rw [ite_true_of rfl]
  · rw [ite_false_of heq, ite_false_of heq]

private theorem btGet_poisonCallerSavedGprs (g : BinTree RegTag) (i : Nat) (hi : i < 31) :
    (btGet 5 (poisonCallerSavedGprs g) i).getD .conc =
      if i ≤ 18 ∨ i = 30 then .unknown else (btGet 5 g i).getD .conc := by
  unfold poisonCallerSavedGprs
  dsimp only
  have hi32 : i < 32 := by omega
  have hstep : ∀ (t : BinTree RegTag) (k : Nat), k < 32 →
      (btGet 5 (btSet 5 t k .unknown) i).getD .conc =
        if i = k then .unknown else (btGet 5 t i).getD .conc :=
    fun t k hk => btGet5_btSet_getD .conc t k i .unknown hk hi32
  rw [hstep _ 30 (by decide), hstep _ 18 (by decide), hstep _ 17 (by decide),
      hstep _ 16 (by decide), hstep _ 15 (by decide), hstep _ 14 (by decide),
      hstep _ 13 (by decide), hstep _ 12 (by decide), hstep _ 11 (by decide),
      hstep _ 10 (by decide), hstep _ 9 (by decide), hstep _ 8 (by decide),
      hstep _ 7 (by decide), hstep _ 6 (by decide), hstep _ 5 (by decide),
      hstep _ 4 (by decide), hstep _ 3 (by decide), hstep _ 2 (by decide),
      hstep _ 1 (by decide), hstep _ 0 (by decide)]
  by_cases h30 : i = 30
  · rw [ite_true_of h30, ite_true_of (Or.inr h30)]
  · rw [ite_false_of h30]
    by_cases h18 : i ≤ 18
    · rw [ite_true_of (Or.inl h18)]
      rcases (by omega : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 ∨ i = 4 ∨ i = 5 ∨ i = 6 ∨ i = 7 ∨
          i = 8 ∨ i = 9 ∨ i = 10 ∨ i = 11 ∨ i = 12 ∨ i = 13 ∨ i = 14 ∨ i = 15 ∨
          i = 16 ∨ i = 17 ∨ i = 18) with
        rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
        rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
        simp only [↓reduceIte, Nat.reduceEqDiff]
    · rw [ite_false_of (by omega : ¬ (i ≤ 18 ∨ i = 30))]
      simp only [ite_false_of (by omega : i ≠ 18), ite_false_of (by omega : i ≠ 17),
        ite_false_of (by omega : i ≠ 16), ite_false_of (by omega : i ≠ 15),
        ite_false_of (by omega : i ≠ 14), ite_false_of (by omega : i ≠ 13),
        ite_false_of (by omega : i ≠ 12), ite_false_of (by omega : i ≠ 11),
        ite_false_of (by omega : i ≠ 10), ite_false_of (by omega : i ≠ 9),
        ite_false_of (by omega : i ≠ 8), ite_false_of (by omega : i ≠ 7),
        ite_false_of (by omega : i ≠ 6), ite_false_of (by omega : i ≠ 5),
        ite_false_of (by omega : i ≠ 4), ite_false_of (by omega : i ≠ 3),
        ite_false_of (by omega : i ≠ 2), ite_false_of (by omega : i ≠ 1),
        ite_false_of (by omega : i ≠ 0)]

private theorem btGet_poisonCallerSavedVRegs (v : BinTree VRegTag) (i : Nat) (hi : i < 32) :
    (btGet 5 (poisonCallerSavedVRegs v) i).getD .conc =
      if 8 ≤ i ∧ i ≤ 15 then ((btGet 5 v i).getD .conc).poisonHi64 else .unknown := by
  unfold poisonCallerSavedVRegs
  extract_lets pHi v0 v1 v2 v3 v4 v5 v6 v7 v8 v9 v10 v11 v12 v13 v14 v15
    v16 v17 v18 v19 v20 v21 v22 v23 v24 v25 v26 v27 v28 v29 v30
  have hs : ∀ (t : BinTree VRegTag) (k : Nat), k < 32 →
      (btGet 5 (btSet 5 t k .unknown) i).getD .conc =
        if i = k then .unknown else (btGet 5 t i).getD .conc :=
    fun t k hk => btGet5_btSet_getD .conc t k i .unknown hk hi
  have hp : ∀ (t : BinTree VRegTag) (k : Nat), k < 32 →
      (btGet 5 (pHi t k) i).getD .conc =
        if i = k then ((btGet 5 t i).getD .conc).poisonHi64 else (btGet 5 t i).getD .conc :=
    fun t k hk => btGet5_pHi_getD t k i hk hi
  have e31 : (btGet 5 (btSet 5 v30 31 .unknown) i).getD .conc = if i = 31 then .unknown else (btGet 5 v30 i).getD .conc := hs v30 31 (by decide)
  have e30 : (btGet 5 v30 i).getD .conc = if i = 30 then .unknown else (btGet 5 v29 i).getD .conc := hs v29 30 (by decide)
  have e29 : (btGet 5 v29 i).getD .conc = if i = 29 then .unknown else (btGet 5 v28 i).getD .conc := hs v28 29 (by decide)
  have e28 : (btGet 5 v28 i).getD .conc = if i = 28 then .unknown else (btGet 5 v27 i).getD .conc := hs v27 28 (by decide)
  have e27 : (btGet 5 v27 i).getD .conc = if i = 27 then .unknown else (btGet 5 v26 i).getD .conc := hs v26 27 (by decide)
  have e26 : (btGet 5 v26 i).getD .conc = if i = 26 then .unknown else (btGet 5 v25 i).getD .conc := hs v25 26 (by decide)
  have e25 : (btGet 5 v25 i).getD .conc = if i = 25 then .unknown else (btGet 5 v24 i).getD .conc := hs v24 25 (by decide)
  have e24 : (btGet 5 v24 i).getD .conc = if i = 24 then .unknown else (btGet 5 v23 i).getD .conc := hs v23 24 (by decide)
  have e23 : (btGet 5 v23 i).getD .conc = if i = 23 then .unknown else (btGet 5 v22 i).getD .conc := hs v22 23 (by decide)
  have e22 : (btGet 5 v22 i).getD .conc = if i = 22 then .unknown else (btGet 5 v21 i).getD .conc := hs v21 22 (by decide)
  have e21 : (btGet 5 v21 i).getD .conc = if i = 21 then .unknown else (btGet 5 v20 i).getD .conc := hs v20 21 (by decide)
  have e20 : (btGet 5 v20 i).getD .conc = if i = 20 then .unknown else (btGet 5 v19 i).getD .conc := hs v19 20 (by decide)
  have e19 : (btGet 5 v19 i).getD .conc = if i = 19 then .unknown else (btGet 5 v18 i).getD .conc := hs v18 19 (by decide)
  have e18 : (btGet 5 v18 i).getD .conc = if i = 18 then .unknown else (btGet 5 v17 i).getD .conc := hs v17 18 (by decide)
  have e17 : (btGet 5 v17 i).getD .conc = if i = 17 then .unknown else (btGet 5 v16 i).getD .conc := hs v16 17 (by decide)
  have e16 : (btGet 5 v16 i).getD .conc = if i = 16 then .unknown else (btGet 5 v15 i).getD .conc := hs v15 16 (by decide)
  have e15 : (btGet 5 v15 i).getD .conc = if i = 15 then ((btGet 5 v14 i).getD .conc).poisonHi64 else (btGet 5 v14 i).getD .conc := hp v14 15 (by decide)
  have e14 : (btGet 5 v14 i).getD .conc = if i = 14 then ((btGet 5 v13 i).getD .conc).poisonHi64 else (btGet 5 v13 i).getD .conc := hp v13 14 (by decide)
  have e13 : (btGet 5 v13 i).getD .conc = if i = 13 then ((btGet 5 v12 i).getD .conc).poisonHi64 else (btGet 5 v12 i).getD .conc := hp v12 13 (by decide)
  have e12 : (btGet 5 v12 i).getD .conc = if i = 12 then ((btGet 5 v11 i).getD .conc).poisonHi64 else (btGet 5 v11 i).getD .conc := hp v11 12 (by decide)
  have e11 : (btGet 5 v11 i).getD .conc = if i = 11 then ((btGet 5 v10 i).getD .conc).poisonHi64 else (btGet 5 v10 i).getD .conc := hp v10 11 (by decide)
  have e10 : (btGet 5 v10 i).getD .conc = if i = 10 then ((btGet 5 v9 i).getD .conc).poisonHi64 else (btGet 5 v9 i).getD .conc := hp v9 10 (by decide)
  have e9 : (btGet 5 v9 i).getD .conc = if i = 9 then ((btGet 5 v8 i).getD .conc).poisonHi64 else (btGet 5 v8 i).getD .conc := hp v8 9 (by decide)
  have e8 : (btGet 5 v8 i).getD .conc = if i = 8 then ((btGet 5 v7 i).getD .conc).poisonHi64 else (btGet 5 v7 i).getD .conc := hp v7 8 (by decide)
  have e7 : (btGet 5 v7 i).getD .conc = if i = 7 then .unknown else (btGet 5 v6 i).getD .conc := hs v6 7 (by decide)
  have e6 : (btGet 5 v6 i).getD .conc = if i = 6 then .unknown else (btGet 5 v5 i).getD .conc := hs v5 6 (by decide)
  have e5 : (btGet 5 v5 i).getD .conc = if i = 5 then .unknown else (btGet 5 v4 i).getD .conc := hs v4 5 (by decide)
  have e4 : (btGet 5 v4 i).getD .conc = if i = 4 then .unknown else (btGet 5 v3 i).getD .conc := hs v3 4 (by decide)
  have e3 : (btGet 5 v3 i).getD .conc = if i = 3 then .unknown else (btGet 5 v2 i).getD .conc := hs v2 3 (by decide)
  have e2 : (btGet 5 v2 i).getD .conc = if i = 2 then .unknown else (btGet 5 v1 i).getD .conc := hs v1 2 (by decide)
  have e1 : (btGet 5 v1 i).getD .conc = if i = 1 then .unknown else (btGet 5 v0 i).getD .conc := hs v0 1 (by decide)
  have e0 : (btGet 5 v0 i).getD .conc = if i = 0 then .unknown else (btGet 5 v i).getD .conc := hs v 0 (by decide)
  rcases (by omega : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 ∨ i = 4 ∨ i = 5 ∨ i = 6 ∨ i = 7 ∨
      i = 8 ∨ i = 9 ∨ i = 10 ∨ i = 11 ∨ i = 12 ∨ i = 13 ∨ i = 14 ∨ i = 15 ∨
      i = 16 ∨ i = 17 ∨ i = 18 ∨ i = 19 ∨ i = 20 ∨ i = 21 ∨ i = 22 ∨ i = 23 ∨
      i = 24 ∨ i = 25 ∨ i = 26 ∨ i = 27 ∨ i = 28 ∨ i = 29 ∨ i = 30 ∨ i = 31) with
    rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
    rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
    simp only [e31, e30, e29, e28, e27, e26, e25, e24, e23, e22, e21, e20, e19, e18, e17, e16,
      e15, e14, e13, e12, e11, e10, e9, e8, e7, e6, e5, e4, e3, e2, e1, e0,
      ↓reduceIte, Nat.reduceEqDiff, Nat.reduceLeDiff, and_self, and_false, false_and, Nat.le_refl]

private theorem vregTag_poisonHi64_agrees {ρ : Nat → BitVec 64} {n : Nat} {sh re0 re1 : BitVec 128}
    {t : VRegTag} (h : VRegTag.Agrees ρ n sh re0 t)
    (hlo : re1.truncate 64 = re0.truncate 64) :
    VRegTag.Agrees ρ n sh re1 t.poisonHi64 := by
  have hbyte_lo : ∀ j < 8, re1.extractLsb' (8 * j) 8 = re0.extractLsb' (8 * j) 8 := by
    intro j hj
    have hex : ∀ v : BitVec 128, v.extractLsb' (8 * j) 8 = (v.truncate 64).extractLsb' (8 * j) 8 := by
      intro v; apply BitVec.eq_of_getLsbD_eq; intro i hi
      simp only [BitVec.truncate, BitVec.getLsbD_extractLsb', BitVec.getLsbD_setWidth, hi,
        decide_true, Bool.true_and]
      have h1 : 8 * j + i < 64 := by omega
      simp only [h1, decide_true, Bool.true_and]
    rw [hex re1, hex re0, hlo]
  cases t with
  | conc => dsimp only [VRegTag.poisonHi64, VRegTag.Agrees] at h ⊢; rw [hlo, h]
  | unknown => trivial
  | hiUnknown => dsimp only [VRegTag.poisonHi64, VRegTag.Agrees] at h ⊢; rw [hlo, h]
  | bytes lo hi =>
    dsimp only [VRegTag.poisonHi64]
    apply vregTag_ofByteTag8s_agrees
    · intro j hj; rw [hbyte_lo j hj]; exact h.1 j hj
    · intro j hj
      have hu : ByteTag8.allUnknown.get j = .unknown := by
        rcases (by omega : j = 0 ∨ j = 1 ∨ j = 2 ∨ j = 3 ∨ j = 4 ∨ j = 5 ∨ j = 6 ∨ j = 7) with
          rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> rfl
      rw [hu]; trivial

private theorem getMemTagAt_poisonExtraMemRanges :
    ∀ (rs : List (BitVec 64 × Nat)) (mt : BinTree LineTag) (a : Nat),
      a < 2 ^ 64 →
      (∀ p ∈ rs, p.1.toNat + p.2 ≤ 2 ^ 64) →
      getMemTagAt (poisonExtraMemRanges mt rs) a =
        if ∃ p ∈ rs, p.1.toNat ≤ a ∧ a < p.1.toNat + p.2 then .unknown else getMemTagAt mt a
  | [], mt, a, _, _ => by
    dsimp only [poisonExtraMemRanges]
    have hno : ¬ ∃ p ∈ ([] : List (BitVec 64 × Nat)), p.1.toNat ≤ a ∧ a < p.1.toNat + p.2 := by
      rintro ⟨_, h, _⟩; cases h
    rw [ite_false_of hno]
  | (b, len) :: rest, mt, a, ha, hwrap => by
    dsimp only [poisonExtraMemRanges]
    have hwb : b.toNat + len ≤ 2 ^ 64 := hwrap (b, len) List.mem_cons_self
    have hwr : ∀ p ∈ rest, p.1.toNat + p.2 ≤ 2 ^ 64 := fun p hp => hwrap p (List.mem_cons_of_mem _ hp)
    rw [getMemTagAt_poisonExtraMemRanges rest (poisonMemTagRange mt b.toNat len) a ha hwr,
        getMemTagAt_poisonMemTagRange mt hwb ha]
    by_cases hrest : ∃ p ∈ rest, p.1.toNat ≤ a ∧ a < p.1.toNat + p.2
    · have hall : ∃ p ∈ (b, len) :: rest, p.1.toNat ≤ a ∧ a < p.1.toNat + p.2 := by
        rcases hrest with ⟨p, hp, h1, h2⟩; exact ⟨p, List.mem_cons_of_mem _ hp, h1, h2⟩
      rw [ite_true_of hrest, ite_true_of hall]
    · rw [ite_false_of hrest]
      by_cases hhd : b.toNat ≤ a ∧ a < b.toNat + len
      · have hall : ∃ p ∈ (b, len) :: rest, p.1.toNat ≤ a ∧ a < p.1.toNat + p.2 :=
          ⟨(b, len), List.mem_cons_self, hhd.1, hhd.2⟩
        rw [ite_true_of hhd, ite_true_of hall]
      · have hnot : ¬ ∃ p ∈ (b, len) :: rest, p.1.toNat ≤ a ∧ a < p.1.toNat + p.2 := by
          rintro ⟨p, hp, h1, h2⟩
          rcases List.mem_cons.mp hp with rfl | htl
          · exact hhd ⟨h1, h2⟩
          · exact hrest ⟨p, htl, h1, h2⟩
        rw [ite_false_of hhd, ite_false_of hnot]

private theorem mem_writeBytes_props :
    ∀ (bs : List (BitVec 8)) (m : Memory) (base a : BitVec 64),
      base.toNat + bs.length ≤ 2 ^ 64 →
      (m.writeBytes base bs).perm a = m.perm a ∧
      (m.writeBytes base bs).isAnon a = m.isAnon a ∧
      ((m.writeBytes base bs).isLazyFree a =
        if base.toNat ≤ a.toNat ∧ a.toNat < base.toNat + bs.length then false else m.isLazyFree a) ∧
      ((m.writeBytes base bs).read8 a =
        if h : base.toNat ≤ a.toNat ∧ a.toNat < base.toNat + bs.length then
          bs[a.toNat - base.toNat]'(by omega)
        else m.read8 a)
  | [], m, base, a, _ => by
    dsimp only [Mem.writeBytes, List.length_nil]
    have hn : ¬ (base.toNat ≤ a.toNat ∧ a.toNat < base.toNat + 0) := by omega
    refine ⟨rfl, rfl, (ite_false_of hn).symm, ?_⟩
    rw [dite_eq_right hn]
  | b :: rest, m, base, a, hwrap => by
    simp only [List.length_cons] at hwrap ⊢
    dsimp only [Mem.writeBytes]
    have hp1 : (m.write8 base b).perm a = m.perm a := perm_write8_eq m base b a
    have han1 : (m.write8 base b).isAnon a = m.isAnon a := by
      unfold Mem.isAnon Mem.write8; dsimp only
      by_cases heq : a = base
      · subst heq; simp only [↓reduceIte]
        cases hc : m.cells a with | none => rfl | some c => rcases c with ⟨_ | ⟨p, v⟩, x⟩ <;> rfl
      · simp only [heq, ↓reduceIte]
    have hlf1 : (m.write8 base b).isLazyFree a = if a = base then false else m.isLazyFree a := by
      unfold Mem.isLazyFree Mem.write8; dsimp only
      by_cases heq : a = base
      · subst heq; simp only [↓reduceIte]
        cases hc : m.cells a with | none => rfl | some c => rcases c with ⟨_ | ⟨p, v⟩, x⟩ <;> rfl
      · simp only [heq, ↓reduceIte]
    have hr1 : (m.write8 base b).read8 a = if a = base then b else m.read8 a := by
      unfold Mem.read8 Mem.write8; dsimp only
      by_cases heq : a = base <;> simp only [heq, ↓reduceIte]
    cases rest with
    | nil =>
      dsimp only [Mem.writeBytes, List.length_nil]
      refine ⟨hp1, han1, ?_, ?_⟩
      · rw [hlf1]
        by_cases heq : a = base
        · subst heq
          have hall : a.toNat ≤ a.toNat ∧ a.toNat < a.toNat + (0 + 1) := by omega
          rw [ite_true_of rfl, ite_true_of hall]
        · have hne : a.toNat ≠ base.toNat := fun h => heq (BitVec.eq_of_toNat_eq h)
          have hnot : ¬ (base.toNat ≤ a.toNat ∧ a.toNat < base.toNat + (0 + 1)) := by omega
          rw [ite_false_of heq, ite_false_of hnot]
      · rw [hr1]
        by_cases heq : a = base
        · subst heq
          have hall : a.toNat ≤ a.toNat ∧ a.toNat < a.toNat + (0 + 1) := by omega
          rw [ite_true_of rfl, dite_eq_left hall]
          simp only [Nat.sub_self, List.getElem_cons_zero]
        · have hne : a.toNat ≠ base.toNat := fun h => heq (BitVec.eq_of_toNat_eq h)
          have hnot : ¬ (base.toNat ≤ a.toNat ∧ a.toNat < base.toNat + (0 + 1)) := by omega
          rw [ite_false_of heq, dite_eq_right hnot]
    | cons b2 rest2 =>
      simp only [List.length_cons] at hwrap
      have hb1 : (base + 1#64).toNat = base.toNat + 1 := by
        rw [BitVec.toNat_add, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega),
            Nat.mod_eq_of_lt (by omega)]
      obtain ⟨hpR, hanR, hlfR, hrR⟩ :=
        mem_writeBytes_props (b2 :: rest2) (m.write8 base b) (base + 1#64) a (by simp only [List.length_cons]; omega)
      refine ⟨hpR.trans hp1, hanR.trans han1, ?_, ?_⟩
      · rw [hlfR, hlf1, hb1]
        by_cases htail : base.toNat + 1 ≤ a.toNat ∧ a.toNat < base.toNat + 1 + (b2 :: rest2).length
        · have hall : base.toNat ≤ a.toNat ∧ a.toNat < base.toNat + ((b2 :: rest2).length + 1) := by omega
          rw [ite_true_of htail, ite_true_of hall]
        · rw [ite_false_of htail]
          by_cases heq : a = base
          · subst heq
            have hall : a.toNat ≤ a.toNat ∧ a.toNat < a.toNat + ((b2 :: rest2).length + 1) := by omega
            rw [ite_true_of rfl, ite_true_of hall]
          · have hne : a.toNat ≠ base.toNat := fun h => heq (BitVec.eq_of_toNat_eq h)
            have hnot : ¬ (base.toNat ≤ a.toNat ∧ a.toNat < base.toNat + ((b2 :: rest2).length + 1)) := by omega
            rw [ite_false_of heq, ite_false_of hnot]
      · rw [hrR, hr1]
        by_cases htail : (base + 1#64).toNat ≤ a.toNat ∧ a.toNat < (base + 1#64).toNat + (b2 :: rest2).length
        · have hall : base.toNat ≤ a.toNat ∧ a.toNat < base.toNat + ((b2 :: rest2).length + 1) := by omega
          rw [dite_eq_left htail, dite_eq_left hall]
          have hidx : a.toNat - base.toNat = (a.toNat - (base + 1#64).toNat) + 1 := by omega
          simp only [hidx, List.getElem_cons_succ]
        · rw [dite_eq_right htail]
          by_cases heq : a = base
          · subst heq
            have hall : a.toNat ≤ a.toNat ∧ a.toNat < a.toNat + ((b2 :: rest2).length + 1) := by omega
            rw [ite_true_of rfl, dite_eq_left hall]
            simp only [Nat.sub_self, List.getElem_cons_zero]
          · have hne : a.toNat ≠ base.toNat := fun h => heq (BitVec.eq_of_toNat_eq h)
            have hnot : ¬ (base.toNat ≤ a.toNat ∧ a.toNat < base.toNat + ((b2 :: rest2).length + 1)) := by omega
            rw [ite_false_of heq, dite_eq_right hnot]

private theorem applyHookMemWrites_fields :
    ∀ (ws : List HookMemWrite) (ps : PartialFastState),
      (applyHookMemWrites ps ws).gprTags = ps.gprTags ∧
      (applyHookMemWrites ps ws).vregTags = ps.vregTags ∧
      (applyHookMemWrites ps ws).pstatePoison = ps.pstatePoison ∧
      (applyHookMemWrites ps ws).fpsrPoison = ps.fpsrPoison ∧
      (applyHookMemWrites ps ws).mmaps = ps.mmaps ∧
      (applyHookMemWrites ps ws).staticLoEnd = ps.staticLoEnd ∧
      (applyHookMemWrites ps ws).staticHiStart = ps.staticHiStart ∧
      (applyHookMemWrites ps ws).guardedStatic = ps.guardedStatic ∧
      (∀ r, (applyHookMemWrites ps ws).fs.readReg64 r = ps.fs.readReg64 r) ∧
      (∀ i, (applyHookMemWrites ps ws).fs.readVReg128 i = ps.fs.readVReg128 i) ∧
      (applyHookMemWrites ps ws).fs.sp = ps.fs.sp ∧
      (applyHookMemWrites ps ws).fs.pc = ps.fs.pc ∧
      (applyHookMemWrites ps ws).fs.pstate = ps.fs.pstate ∧
      (applyHookMemWrites ps ws).fs.tpidrEl0 = ps.fs.tpidrEl0 ∧
      (applyHookMemWrites ps ws).fs.fpsr = ps.fs.fpsr ∧
      (applyHookMemWrites ps ws).fs.brkStart = ps.fs.brkStart ∧
      (applyHookMemWrites ps ws).fs.brk = ps.fs.brk ∧
      (applyHookMemWrites ps ws).fs.physMemAvail = ps.fs.physMemAvail ∧
      (applyHookMemWrites ps ws).fs.fs = ps.fs.fs ∧
      (applyHookMemWrites ps ws).fs.exclFails = ps.fs.exclFails ∧
      (applyHookMemWrites ps ws).fs.trace = ps.fs.trace ∧
      (applyHookMemWrites ps ws).fs.status = ps.fs.status ∧
      (applyHookMemWrites ps ws).fs.sigAltStack = ps.fs.sigAltStack
  | [], ps => ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, fun _ => rfl, fun _ => rfl,
      rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
  | w :: rest, ps => by
    dsimp only [applyHookMemWrites]
    have h1 := applyHookMemWrites_fields rest
      { ps with fs := ps.fs.setMem (ps.fs.mem.writeBytes w.shadowAddr w.bytes),
                memTags := clearMemTagRange ps.memTags w.shadowAddr.toNat w.bytes.length }
    have hset : ∀ (fs : FastState) (fm : FastMem),
        (∀ r, (fs.setMem fm).readReg64 r = fs.readReg64 r) ∧
        (∀ i, (fs.setMem fm).readVReg128 i = fs.readVReg128 i) ∧
        (fs.setMem fm).sp = fs.sp ∧ (fs.setMem fm).pc = fs.pc ∧
        (fs.setMem fm).pstate = fs.pstate ∧ (fs.setMem fm).tpidrEl0 = fs.tpidrEl0 ∧
        (fs.setMem fm).fpsr = fs.fpsr ∧ (fs.setMem fm).brkStart = fs.brkStart ∧
        (fs.setMem fm).brk = fs.brk ∧ (fs.setMem fm).physMemAvail = fs.physMemAvail ∧
        (fs.setMem fm).fs = fs.fs ∧ (fs.setMem fm).exclFails = fs.exclFails ∧
        (fs.setMem fm).trace = fs.trace ∧ (fs.setMem fm).status = fs.status ∧
        (fs.setMem fm).sigAltStack = fs.sigAltStack := by
      intro fs fm
      rcases fs with ⟨_,_,_,_,_,_,_,_,_,_,_,_,_,_,_⟩; rcases fm with ⟨_,_,_⟩
      exact ⟨fun _ => rfl, fun _ => rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
    have hs := hset ps.fs (ps.fs.mem.writeBytes w.shadowAddr w.bytes)
    exact ⟨h1.1, h1.2.1, h1.2.2.1, h1.2.2.2.1, h1.2.2.2.2.1, h1.2.2.2.2.2.1, h1.2.2.2.2.2.2.1,
      h1.2.2.2.2.2.2.2.1,
      fun r => (h1.2.2.2.2.2.2.2.2.1 r).trans (hs.1 r),
      fun i => (h1.2.2.2.2.2.2.2.2.2.1 i).trans (hs.2.1 i),
      h1.2.2.2.2.2.2.2.2.2.2.1.trans hs.2.2.1,
      h1.2.2.2.2.2.2.2.2.2.2.2.1.trans hs.2.2.2.1,
      h1.2.2.2.2.2.2.2.2.2.2.2.2.1.trans hs.2.2.2.2.1,
      h1.2.2.2.2.2.2.2.2.2.2.2.2.2.1.trans hs.2.2.2.2.2.1,
      h1.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1.trans hs.2.2.2.2.2.2.1,
      h1.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1.trans hs.2.2.2.2.2.2.2.1,
      h1.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1.trans hs.2.2.2.2.2.2.2.2.1,
      h1.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1.trans hs.2.2.2.2.2.2.2.2.2.1,
      h1.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1.trans hs.2.2.2.2.2.2.2.2.2.2.1,
      h1.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1.trans hs.2.2.2.2.2.2.2.2.2.2.2.1,
      h1.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1.trans hs.2.2.2.2.2.2.2.2.2.2.2.2.1,
      h1.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1.trans hs.2.2.2.2.2.2.2.2.2.2.2.2.2.1,
      h1.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.trans hs.2.2.2.2.2.2.2.2.2.2.2.2.2.2⟩

private theorem applyHookMemWrites_mem :
    ∀ (ws : List HookMemWrite) (ps : PartialFastState) (a : BitVec 64),
      (∀ w ∈ ws, w.shadowAddr.toNat + w.bytes.length ≤ 2 ^ 64) →
      (applyHookMemWrites ps ws).fs.mem.perm a = ps.fs.mem.perm a ∧
      (applyHookMemWrites ps ws).fs.mem.isAnon a = ps.fs.mem.isAnon a ∧
      (ps.fs.mem.isLazyFree a = false → (applyHookMemWrites ps ws).fs.mem.isLazyFree a = false) ∧
      ((∀ w ∈ ws, ¬ (w.shadowAddr.toNat ≤ a.toNat ∧ a.toNat < w.shadowAddr.toNat + w.bytes.length)) →
        (applyHookMemWrites ps ws).fs.mem.read8 a = ps.fs.mem.read8 a ∧
        getMemTagAt (applyHookMemWrites ps ws).memTags a.toNat = getMemTagAt ps.memTags a.toNat) ∧
      ((∀ w ∈ ws, ∀ h : w.shadowAddr.toNat ≤ a.toNat ∧ a.toNat < w.shadowAddr.toNat + w.bytes.length,
          ∀ w' ∈ ws, ∀ h' : w'.shadowAddr.toNat ≤ a.toNat ∧ a.toNat < w'.shadowAddr.toNat + w'.bytes.length,
            w.bytes[a.toNat - w.shadowAddr.toNat]'(by omega) =
            w'.bytes[a.toNat - w'.shadowAddr.toNat]'(by omega)) →
        ∀ w ∈ ws, ∀ h : w.shadowAddr.toNat ≤ a.toNat ∧ a.toNat < w.shadowAddr.toNat + w.bytes.length,
          (applyHookMemWrites ps ws).fs.mem.read8 a = w.bytes[a.toNat - w.shadowAddr.toNat]'(by omega) ∧
          getMemTagAt (applyHookMemWrites ps ws).memTags a.toNat = .conc)
  | [], ps, a, _ =>
    ⟨rfl, rfl, id, fun _ => ⟨rfl, rfl⟩, fun _ _ h => nomatch h⟩
  | w0 :: rest, ps, a, hwrap => by
    dsimp only [applyHookMemWrites]
    have hw0 := hwrap w0 List.mem_cons_self
    have hwr : ∀ w ∈ rest, w.shadowAddr.toNat + w.bytes.length ≤ 2 ^ 64 :=
      fun w hw => hwrap w (List.mem_cons_of_mem _ hw)
    set ps1 : PartialFastState :=
      { ps with fs := ps.fs.setMem (ps.fs.mem.writeBytes w0.shadowAddr w0.bytes),
                memTags := clearMemTagRange ps.memTags w0.shadowAddr.toNat w0.bytes.length }
    obtain ⟨hpR, hanR, hlfR, houtR, hinR⟩ := applyHookMemWrites_mem rest ps1 a hwr
    have hag0 := fastMem_agrees_toMemory ps.fs.mem
    have hag1 := FastMem.writeBytes_agrees hag0 w0.shadowAddr w0.bytes
    obtain ⟨hp1, han1, hlf1, hr1⟩ := mem_writeBytes_props w0.bytes (fastMemToMemory ps.fs.mem) w0.shadowAddr a hw0
    have hp_step : ps1.fs.mem.perm a = ps.fs.mem.perm a := by
      dsimp only [ps1]; rw [setMem_mem, FastMem.perm_eq hag1, hp1, ← FastMem.perm_eq hag0]
    have han_step : ps1.fs.mem.isAnon a = ps.fs.mem.isAnon a := by
      dsimp only [ps1]; rw [setMem_mem, FastMem.isAnon_eq hag1, han1, ← FastMem.isAnon_eq hag0]
    have hlf_step : ps.fs.mem.isLazyFree a = false → ps1.fs.mem.isLazyFree a = false := by
      intro h0; dsimp only [ps1]; rw [setMem_mem, FastMem.isLazyFree_eq hag1, hlf1]
      split
      · rfl
      · rw [← FastMem.isLazyFree_eq hag0]; exact h0
    have hr_step : ps1.fs.mem.read8 a =
        if h : w0.shadowAddr.toNat ≤ a.toNat ∧ a.toNat < w0.shadowAddr.toNat + w0.bytes.length then
          w0.bytes[a.toNat - w0.shadowAddr.toNat]'(by omega)
        else ps.fs.mem.read8 a := by
      dsimp only [ps1]; rw [setMem_mem, FastMem.read8_eq hag1, hr1, ← FastMem.read8_eq hag0]
    have ht_step : getMemTagAt ps1.memTags a.toNat =
        if w0.shadowAddr.toNat ≤ a.toNat ∧ a.toNat < w0.shadowAddr.toNat + w0.bytes.length then
          .conc else getMemTagAt ps.memTags a.toNat := by
      dsimp only [ps1]; exact getMemTagAt_clearMemTagRange ps.memTags hw0 a.isLt
    refine ⟨hpR.trans hp_step, hanR.trans han_step, fun h0 => hlfR (hlf_step h0), ?_, ?_⟩
    · intro hout
      obtain ⟨hr2, ht2⟩ := houtR (fun w hw => hout w (List.mem_cons_of_mem _ hw))
      have hn0 := hout w0 List.mem_cons_self
      rw [hr2, hr_step, dite_eq_right hn0, ht2, ht_step, ite_false_of hn0]; exact ⟨rfl, rfl⟩
    · intro hcons w hw hin
      have hconsR : ∀ wa ∈ rest, ∀ ha : wa.shadowAddr.toNat ≤ a.toNat ∧ a.toNat < wa.shadowAddr.toNat + wa.bytes.length,
          ∀ wb ∈ rest, ∀ hb : wb.shadowAddr.toNat ≤ a.toNat ∧ a.toNat < wb.shadowAddr.toNat + wb.bytes.length,
            wa.bytes[a.toNat - wa.shadowAddr.toNat]'(by omega) =
            wb.bytes[a.toNat - wb.shadowAddr.toNat]'(by omega) :=
        fun wa hwa ha wb hwb hb => hcons wa (List.mem_cons_of_mem _ hwa) ha wb (List.mem_cons_of_mem _ hwb) hb
      by_cases hrest : ∃ wr ∈ rest, wr.shadowAddr.toNat ≤ a.toNat ∧ a.toNat < wr.shadowAddr.toNat + wr.bytes.length
      · rcases hrest with ⟨wr, hwr_mem, hwr_in⟩
        obtain ⟨hr2, ht2⟩ := hinR hconsR wr hwr_mem hwr_in
        rw [hr2, ht2, hcons wr (List.mem_cons_of_mem _ hwr_mem) hwr_in w hw hin]; exact ⟨rfl, rfl⟩
      · have hnotR : ∀ wr ∈ rest, ¬ (wr.shadowAddr.toNat ≤ a.toNat ∧ a.toNat < wr.shadowAddr.toNat + wr.bytes.length) :=
          fun wr hwr h => hrest ⟨wr, hwr, h⟩
        rcases List.mem_cons.mp hw with rfl | htl
        · obtain ⟨hr2, ht2⟩ := houtR hnotR
          rw [hr2, hr_step, dite_eq_left hin, ht2, ht_step, ite_true_of hin]; exact ⟨rfl, rfl⟩
        · exact absurd hin (hnotR w htl)

private theorem applyHookRegWrites_agrees {ρ : Nat → BitVec 64} {sf : State} :
    ∀ (rws : List (Reg × BitVec 64)) (ps : PartialFastState),
      ps.Agrees ρ sf →
      GuardedStaticMapped ps →
      (∀ p ∈ rws, p.1 ≠ .sp ∧ p.1 ≠ .xzr ∧ sf.readReg64 p.1 = p.2) →
      (applyHookRegWrites ps rws).Agrees ρ sf ∧ GuardedStaticMapped (applyHookRegWrites ps rws)
  | [], ps, h, hgm, _ => ⟨h, hgm⟩
  | (r, v) :: rest, ps, h, hgm, hspec => by
    dsimp only [applyHookRegWrites]
    obtain ⟨hne_sp, hne_xzr, hval⟩ := hspec (r, v) List.mem_cons_self
    have hstep := agrees_writeReg64_conc h r v
    have hs_eq : sf.writeReg64 r v = sf := by
      cases r with
      | sp => exact absurd rfl hne_sp
      | xzr => exact absurd rfl hne_xzr
      | gpr idx =>
        rcases sf with ⟨⟨rg⟩, sp, pc, pst, mm, tp, dt, fp, ex, st, os⟩
        dsimp only [CpuState.writeReg64, RegFile.write, CpuState.readReg64, RegFile.read] at hval ⊢
        congr 1
        by_cases h31 : (idx == 31#5) = true
        · simp only [h31, ↓reduceIte]
        · simp only [h31, Bool.false_eq_true, ↓reduceIte] at hval ⊢
          congr 1; funext j
          by_cases hj : j = idx
          · subst hj; simp only [↓reduceIte]; exact hval.symm
          · simp only [hj, ↓reduceIte]
    rw [hs_eq] at hstep
    have hgm1 : GuardedStaticMapped ({ ps with fs := ps.fs.writeReg64 r v }.setGprTag r .conc) := by
      obtain ⟨g', hupd⟩ := setGprTag_eq_update { ps with fs := ps.fs.writeReg64 r v } r .conc
      have hfm : ({ ps with fs := ps.fs.writeReg64 r v }.setGprTag r .conc).fs.mem = ps.fs.mem := by
        rw [hupd]; dsimp only
        cases r with
        | gpr idx =>
          rcases ps.fs with ⟨rg, _, _, _, _, _, _, _, _, _, _, _, _, _, _⟩
          dsimp only [FastState.writeReg64]
          by_cases h31 : (idx == 31#5) = true
          · rw [ite_true_of h31]
          · rw [ite_false_of h31]
        | sp => exact absurd rfl hne_sp
        | xzr => exact absurd rfl hne_xzr
      intro q hq; rw [hupd] at hq; obtain ⟨hl, hm⟩ := hgm q hq
      exact ⟨hl, fun a ha => by rw [hfm]; exact hm a ha⟩
    exact applyHookRegWrites_agrees rest _ hstep hgm1 (fun p hp => hspec p (List.mem_cons_of_mem _ hp))

/-- Soundness of `PartialFastState.applyHookReturn` against any spec-free `PartialHookPost`
(supports arbitrary `stackNeed`, static or relocatable `memWrites` via `writeTargets`,
`extraPoisonRanges` such as `STORAGE.0`/`errno`, and concrete `regWrites` such as `[(Reg.x0, ret)]`). -/
theorem applyHookReturn_agrees {ρ : Nat → BitVec 64} {ps : PartialFastState} {s0 sf : State}
    {writableDom : BitVec 64 → Prop}
    (h : ps.Agrees ρ s0) (hgm : GuardedStaticMapped ps)
    (hpost : PartialHookPost writableDom s0 sf)
    (hrun : ps.fs.status = .Running)
    (hexcl : ps.fs.exclFails = [])
    (hlr : ps.getGprTag Reg.x30 = .conc)
    (stackNeed : Nat) (hsp_ge : stackNeed ≤ ps.fs.sp.toNat)
    (writeTargets : List (ResolvedAddr × List (BitVec 8)))
    (regWrites : List (Reg × BitVec 64))
    (extraPoisonRanges : List (BitVec 64 × Nat) := [])
    (hextra_wrap : ∀ p ∈ extraPoisonRanges, p.1.toNat + p.2 ≤ 2 ^ 64)
    (hwt_valid : ∀ t ∈ writeTargets, resolvedAddrValid ps t.2.length t.1)
    (hwt_bytes : ∀ t ∈ writeTargets, ∀ k (hk : k < t.2.length),
      sf.mem.read8 (t.1.realEa ρ + BitVec.ofNat 64 k) = t.2[k])
    (hwt_disj : ∀ t1 ∈ writeTargets, ∀ t2 ∈ writeTargets, ∀ a : BitVec 64,
      ∀ h1 : t1.1.shadowEa.toNat ≤ a.toNat ∧ a.toNat < t1.1.shadowEa.toNat + t1.2.length,
      ∀ h2 : t2.1.shadowEa.toNat ≤ a.toNat ∧ a.toNat < t2.1.shadowEa.toNat + t2.2.length,
        t1.2[a.toNat - t1.1.shadowEa.toNat]'(by omega) =
        t2.2[a.toNat - t2.1.shadowEa.toNat]'(by omega))
    (hdom_static : ∀ a : BitVec 64, a.toNat < USER_VA_LIMIT →
      (∀ r ∈ ps.mmaps, ¬ InActiveMmap ρ r a) →
      (ps.fs.mem.perm a).mapped = true →
      writableDom a →
      (ps.fs.sp.toNat - stackNeed ≤ a.toNat ∧ a.toNat < ps.fs.sp.toNat) ∨
      (∃ p ∈ extraPoisonRanges, p.1.toNat ≤ a.toNat ∧ a.toNat < p.1.toNat + p.2) ∨
      (∃ t ∈ writeTargets, t.1 = .static t.1.shadowEa ∧
        t.1.shadowEa.toNat ≤ a.toNat ∧ a.toNat < t.1.shadowEa.toNat + t.2.length))
    (hdom_mmap : ∀ r ∈ ps.mmaps, r.active = true → ∀ off < r.size,
      writableDom (ρ r.id + BitVec.ofNat 64 off) →
      let aSh := r.shadowBase + BitVec.ofNat 64 off
      (ps.fs.sp.toNat - stackNeed ≤ aSh.toNat ∧ aSh.toNat < ps.fs.sp.toNat) ∨
      (∃ p ∈ extraPoisonRanges, p.1.toNat ≤ aSh.toNat ∧ aSh.toNat < p.1.toNat + p.2) ∨
      (∃ t ∈ writeTargets, ∃ off0 : BitVec 64, t.1 = .rel r.id r.size off0 ∧
        t.1.shadowEa.toNat ≤ aSh.toNat ∧ aSh.toNat < t.1.shadowEa.toNat + t.2.length))
    (hregs : ∀ p ∈ regWrites, p.1 ≠ .sp ∧ p.1 ≠ .xzr ∧ sf.readReg64 p.1 = p.2) :
    let memWrites := writeTargets.map fun t => HookMemWrite.mk t.1.shadowEa t.2
    let ps' := ps.applyHookReturn stackNeed memWrites regWrites extraPoisonRanges
    ps'.Agrees ρ sf ∧ GuardedStaticMapped ps' := by
  set memWrites := writeTargets.map fun t => HookMemWrite.mk t.1.shadowEa t.2
  unfold PartialFastState.applyHookReturn
  set retPc := ps.fs.readReg64 Reg.x30
  set spLo := ps.fs.sp.toNat - stackNeed
  set mt1 := poisonMemTagRange ps.memTags spLo stackNeed
  set mt2 := poisonExtraMemRanges mt1 extraPoisonRanges
  set g1 := poisonCallerSavedGprs ps.gprTags
  set v1 := poisonCallerSavedVRegs ps.vregTags
  set ps1 : PartialFastState :=
    { ps with fs := ps.fs.setPC retPc, gprTags := g1, vregTags := v1, memTags := mt2,
              pstatePoison := true, fpsrPoison := true }
  set ps2 : PartialFastState := applyHookMemWrites ps1 memWrites
  have hwt_wrap : ∀ w ∈ memWrites, w.shadowAddr.toNat + w.bytes.length ≤ 2 ^ 64 := by
    intro w hw
    rcases List.mem_map.mp hw with ⟨⟨ra, bs⟩, hmem, rfl⟩
    have hv := hwt_valid (ra, bs) hmem
    cases ra with
    | static a => simp only [resolvedAddrValid, USER_VA_LIMIT] at hv; dsimp only [ResolvedAddr.shadowEa]; omega
    | rel id sz off =>
      rcases hv with ⟨r, hrmem, rfl, rfl, _, hle⟩
      dsimp only at hle
      have hwf := h.mem.mmapsWf.2.1 r hrmem
      have hcnt : r.id < MAX_MMAP_COUNT := Nat.lt_of_lt_of_le hwf.1 h.mem.mmapsWf.1
      have hpr := shadowBaseOfId_props hcnt
      have hoff := shadowBaseOfId_add_toNat hcnt (show off.toNat ≤ MAX_MMAP_SIZE by omega)
      rw [BitVec.ofNat_toNat, BitVec.setWidth_eq] at hoff
      have := max_mmap_size_eq; have := shadow_mmap_stride_eq
      dsimp only [ResolvedAddr.shadowEa]; rw [hoff]; omega
  have hf2 := applyHookMemWrites_fields memWrites ps1
  have hps1_fs : (ps.fs.setPC retPc).sp = ps.fs.sp ∧ (ps.fs.setPC retPc).pc = retPc ∧
      (ps.fs.setPC retPc).mem = ps.fs.mem ∧ (ps.fs.setPC retPc).tpidrEl0 = ps.fs.tpidrEl0 ∧
      (ps.fs.setPC retPc).brkStart = ps.fs.brkStart ∧ (ps.fs.setPC retPc).brk = ps.fs.brk ∧
      (ps.fs.setPC retPc).physMemAvail = ps.fs.physMemAvail ∧ (ps.fs.setPC retPc).fs = ps.fs.fs ∧
      (ps.fs.setPC retPc).exclFails = ps.fs.exclFails ∧ (ps.fs.setPC retPc).trace = ps.fs.trace ∧
      (ps.fs.setPC retPc).status = ps.fs.status ∧ (ps.fs.setPC retPc).sigAltStack = ps.fs.sigAltStack ∧
      (∀ r, (ps.fs.setPC retPc).readReg64 r = ps.fs.readReg64 r) ∧
      (∀ i, (ps.fs.setPC retPc).readVReg128 i = ps.fs.readVReg128 i) := by
    rcases ps.fs with ⟨_,_,_,_,_,_,_,_,_,_,_,_,_,_,_⟩
    unfold FastState.setPC
    cases hpc_nat : retPc.toNat with
    | zero =>
      have h0 : (0#64 : BitVec 64) = retPc := BitVec.eq_of_toNat_eq hpc_nat.symm
      exact ⟨rfl, h0, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, fun _ => rfl, fun _ => rfl⟩
    | succ k =>
      have hk : BitVec.ofNat 64 (Nat.succ k) = retPc := by
        change BitVec.ofNat 64 (k + 1) = retPc
        rw [← hpc_nat, BitVec.ofNat_toNat, BitVec.setWidth_eq]
      exact ⟨rfl, hk, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, fun _ => rfl, fun _ => rfl⟩
  have hexcl_sf : sf.exclFails = [] := by
    have hs0_ex : s0.exclFails = [] := by rw [← h.exclFails, hexcl]
    have hsuf := hpost.excl_suffix; rw [hs0_ex] at hsuf
    exact List.eq_nil_of_length_eq_zero (Nat.eq_zero_of_le_zero (hsuf.length_le))
  have hpc_eq : sf.pc = retPc := by
    rw [hpost.pc_eq]
    have h30 := h.gprs 30#5 (by decide)
    have hgt : ps.getGprTag Reg.x30 = .conc := hlr
    change ps.getGprTag (.gpr 30#5) = .conc at hgt
    rw [hgt] at h30; exact h30
  have hwt_cons : ∀ a : BitVec 64,
      ∀ w ∈ memWrites, ∀ h1 : w.shadowAddr.toNat ≤ a.toNat ∧ a.toNat < w.shadowAddr.toNat + w.bytes.length,
      ∀ w' ∈ memWrites, ∀ h2 : w'.shadowAddr.toNat ≤ a.toNat ∧ a.toNat < w'.shadowAddr.toNat + w'.bytes.length,
        w.bytes[a.toNat - w.shadowAddr.toNat]'(by omega) =
        w'.bytes[a.toNat - w'.shadowAddr.toNat]'(by omega) := by
    intro a w hw h1 w' hw' h2
    rcases List.mem_map.mp hw with ⟨t1, ht1, rfl⟩
    rcases List.mem_map.mp hw' with ⟨t2, ht2, rfl⟩
    exact hwt_disj t1 ht1 t2 ht2 a h1 h2
  have hsp_wrap : spLo + stackNeed ≤ 2 ^ 64 := by
    dsimp only [spLo]; have := ps.fs.sp.isLt; omega
  have hmt2_at : ∀ a : BitVec 64, getMemTagAt mt2 a.toNat =
      if (∃ p ∈ extraPoisonRanges, p.1.toNat ≤ a.toNat ∧ a.toNat < p.1.toNat + p.2) ∨
          (spLo ≤ a.toNat ∧ a.toNat < spLo + stackNeed) then
        .unknown else getMemTagAt ps.memTags a.toNat := by
    intro a
    dsimp only [mt2, mt1]
    rw [getMemTagAt_poisonExtraMemRanges extraPoisonRanges _ a.toNat a.isLt hextra_wrap,
        getMemTagAt_poisonMemTagRange ps.memTags hsp_wrap a.isLt]
    by_cases h1 : ∃ p ∈ extraPoisonRanges, p.1.toNat ≤ a.toNat ∧ a.toNat < p.1.toNat + p.2
    · rw [ite_true_of h1, ite_true_of (Or.inl h1)]
    · rw [ite_false_of h1]
      by_cases h2 : spLo ≤ a.toNat ∧ a.toNat < spLo + stackNeed
      · rw [ite_true_of h2, ite_true_of (Or.inr h2)]
      · rw [ite_false_of h2, ite_false_of (fun h => h.elim h1 h2)]
  have hps2_mem : MemAgrees ρ ps2 sf.mem := by
    have hperm2 : ∀ a, ps2.fs.mem.perm a = ps.fs.mem.perm a := fun a => by
      have hm := (applyHookMemWrites_mem memWrites ps1 a hwt_wrap).1
      rw [hm]; exact congrArg (fun fm => fm.perm a) hps1_fs.2.2.1
    have hanon2 : ∀ a, ps2.fs.mem.isAnon a = ps.fs.mem.isAnon a := fun a => by
      have hm := (applyHookMemWrites_mem memWrites ps1 a hwt_wrap).2.1
      rw [hm]; exact congrArg (fun fm => fm.isAnon a) hps1_fs.2.2.1
    have hlf2 : ∀ a, ps.fs.mem.isLazyFree a = false → ps2.fs.mem.isLazyFree a = false := fun a h0 => by
      have hm := (applyHookMemWrites_mem memWrites ps1 a hwt_wrap).2.2.1
      exact hm (by dsimp only [ps1]; rw [hps1_fs.2.2.1]; exact h0)
    refine
      { mmapsWf := by rw [hf2.2.2.2.2.1]; exact h.mem.mmapsWf
        relBounds := by rw [hf2.2.2.2.2.1]; exact h.mem.relBounds
        relDisjoint := by rw [hf2.2.2.2.2.1]; exact h.mem.relDisjoint
        relDisjointStatic := fun r hr hact off hoff => by
          rw [hf2.2.2.2.2.1] at hr; rw [hperm2]; exact h.mem.relDisjointStatic r hr hact off hoff
        staticGapBounds := by rw [hf2.2.2.2.2.2.1, hf2.2.2.2.2.2.2.1]; exact h.mem.staticGapBounds
        staticGapUnmapped := fun a ha hmp => by
          rw [hperm2] at hmp; rw [hf2.2.2.2.2.2.1, hf2.2.2.2.2.2.2.1]
          exact h.mem.staticGapUnmapped a ha hmp
        shadowFresh := fun a ha => by
          rw [hf2.2.2.2.2.1] at ha; rw [hperm2]; exact h.mem.shadowFresh a ha
        shadowPerm := fun r hr hact off hoff => by
          rw [hf2.2.2.2.2.1] at hr
          obtain ⟨hp, hlf, han⟩ := h.mem.shadowPerm r hr hact off hoff
          exact ⟨by rw [hperm2, hp], hlf2 _ hlf, by rw [hanon2, han]⟩
        userVa := hpost.userVaMapped
        noLazyFree := fun a => by rw [hpost.mem_lazyFree a]; exact h.mem.noLazyFree a
        shadowNoLazyFree := fun a ha => hlf2 a (h.mem.shadowNoLazyFree a ha)
        staticCells := fun a ha hnot => ?_
        mmapCells := fun r hr hact off hoff => ?_ }
    · rw [hf2.2.2.2.2.1] at hnot
      obtain ⟨hp0, han0, hb0⟩ := h.mem.staticCells a ha hnot
      refine ⟨by rw [hpost.mem_perm a, hperm2 a, hp0],
              by rw [hpost.mem_anon a, hanon2 a, han0], fun hmp => ?_⟩
      rw [hperm2 a] at hmp
      obtain ⟨_, _, _, hout, hin⟩ := applyHookMemWrites_mem memWrites ps1 a hwt_wrap
      by_cases hwritten : ∃ t ∈ writeTargets, t.1.shadowEa.toNat ≤ a.toNat ∧
          a.toNat < t.1.shadowEa.toNat + t.2.length
      · rcases hwritten with ⟨⟨ra, bs⟩, htmem, hlo, hhi⟩
        dsimp only at hlo hhi
        have hstat_ra : ra = .static a ∨ ∃ b : BitVec 64, ra = .static b := by
          cases ra with
          | static b => exact Or.inr ⟨b, rfl⟩
          | rel id sz off =>
            exfalso
            have hv := hwt_valid (.rel id sz off, bs) htmem
            rcases hv with ⟨r, hrmem, rfl, rfl, _, _⟩
            have hwf := h.mem.mmapsWf.2.1 r hrmem
            have hcnt : r.id < MAX_MMAP_COUNT := Nat.lt_of_lt_of_le hwf.1 h.mem.mmapsWf.1
            have hpr := shadowBaseOfId_props hcnt
            have hoff := shadowBaseOfId_add_toNat hcnt (show off.toNat ≤ MAX_MMAP_SIZE by omega)
            rw [BitVec.ofNat_toNat, BitVec.setWidth_eq] at hoff
            dsimp only [ResolvedAddr.shadowEa] at hlo; rw [hoff] at hlo
            have := user_va_limit_eq; have := shadow_mmap_base_eq; omega
        have hbase_eq : ra.realEa ρ = ra.shadowEa := by
          rcases hstat_ra with rfl | ⟨b, rfl⟩ <;> rfl
        have hw_mem : HookMemWrite.mk ra.shadowEa bs ∈ memWrites :=
          List.mem_map.mpr ⟨(ra, bs), htmem, rfl⟩
        obtain ⟨hr_w, ht_w⟩ := hin (hwt_cons a) ⟨ra.shadowEa, bs⟩ hw_mem ⟨hlo, hhi⟩
        rw [hr_w]; dsimp only [PartialFastState.getMemTag]; rw [ht_w]
        dsimp only [ByteTag.Agrees]
        have ha_eq : ra.realEa ρ + BitVec.ofNat 64 (a.toNat - ra.shadowEa.toNat) = a := by
          rw [hbase_eq]; apply BitVec.eq_of_toNat_eq
          have hv := hwt_valid (ra, bs) htmem
          have hwrap_ra : ra.shadowEa.toNat + bs.length ≤ 2 ^ 64 := hwt_wrap ⟨ra.shadowEa, bs⟩ hw_mem
          rw [BitVec.toNat_add, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega),
              Nat.mod_eq_of_lt (by omega)]; omega
        have hsf_b := hwt_bytes (ra, bs) htmem (a.toNat - ra.shadowEa.toNat) (by dsimp only; omega)
        rwa [ha_eq] at hsf_b
      · have hnot_w : ∀ w ∈ memWrites, ¬ (w.shadowAddr.toNat ≤ a.toNat ∧ a.toNat < w.shadowAddr.toNat + w.bytes.length) := by
          intro w hw h1; rcases List.mem_map.mp hw with ⟨t, ht, rfl⟩; exact hwritten ⟨t, ht, h1⟩
        obtain ⟨hr_o, ht_o⟩ := hout hnot_w
        rw [hr_o]; dsimp only [PartialFastState.getMemTag]; rw [ht_o, hmt2_at a]
        by_cases hpois : (∃ p ∈ extraPoisonRanges, p.1.toNat ≤ a.toNat ∧ a.toNat < p.1.toNat + p.2) ∨
            (spLo ≤ a.toNat ∧ a.toNat < spLo + stackNeed)
        · rw [ite_true_of hpois]; trivial
        · rw [ite_false_of hpois]
          have hnw : ¬ writableDom a := by
            intro hwdom
            rcases hdom_static a ha hnot hmp hwdom with hst | hex | hwt
            · exact hpois (Or.inr (by dsimp only [spLo]; omega))
            · exact hpois (Or.inl hex)
            · rcases hwt with ⟨t, ht, _, h1, h2⟩; exact hwritten ⟨t, ht, h1, h2⟩
          have hcell := hpost.mem_outside a hnw
          have hsf_r : sf.mem.read8 a = s0.mem.read8 a := by simp only [Mem.read8, hcell]
          have hps1_r : ps1.fs.mem.read8 a = ps.fs.mem.read8 a := by
            dsimp only [ps1]; rw [hps1_fs.2.2.1]
          rw [hsf_r, hps1_r, hf2.2.2.2.2.1]; exact hb0 hmp
    · rw [hf2.2.2.2.2.1] at hr
      set aSh := r.shadowBase + BitVec.ofNat 64 off
      set aRe := ρ r.id + BitVec.ofNat 64 off
      obtain ⟨hp0, han0, hb0⟩ := h.mem.mmapCells r hr hact off hoff
      refine ⟨by rw [hpost.mem_perm aRe, hperm2 aSh, hp0],
              by rw [hpost.mem_anon aRe, hanon2 aSh, han0], ?_⟩
      obtain ⟨_, _, _, hout, hin⟩ := applyHookMemWrites_mem memWrites ps1 aSh hwt_wrap
      have hwf_r := h.mem.mmapsWf.2.1 r hr
      have hcnt_r : r.id < MAX_MMAP_COUNT := Nat.lt_of_lt_of_le hwf_r.1 h.mem.mmapsWf.1
      have hpr_r := shadowBaseOfId_props hcnt_r
      have haSh_nat : aSh.toNat = (shadowBaseOfId r.id).toNat + off := by
        dsimp only [aSh, MmapRegion.shadowBase]
        exact shadowBaseOfId_add_toNat hcnt_r (show off ≤ MAX_MMAP_SIZE by omega)
      by_cases hwritten : ∃ t ∈ writeTargets, t.1.shadowEa.toNat ≤ aSh.toNat ∧
          aSh.toNat < t.1.shadowEa.toNat + t.2.length
      · rcases hwritten with ⟨⟨ra, bs⟩, htmem, hlo, hhi⟩
        dsimp only at hlo hhi
        have hrel_ra : ∃ off0 : BitVec 64, ra = .rel r.id r.size off0 ∧
            off0.toNat ≤ off ∧ off < off0.toNat + bs.length := by
          have hv := hwt_valid (ra, bs) htmem
          cases ra with
          | static b =>
            exfalso; simp only [resolvedAddrValid] at hv
            dsimp only [ResolvedAddr.shadowEa] at hhi
            have := user_va_limit_eq; have := shadow_mmap_base_eq; omega
          | rel id0 sz0 off0 =>
            rcases hv with ⟨r1, hr1mem, rfl, rfl, _, hle1⟩
            dsimp only at hle1
            have hwf1 := h.mem.mmapsWf.2.1 r1 hr1mem
            have hcnt1 : r1.id < MAX_MMAP_COUNT := Nat.lt_of_lt_of_le hwf1.1 h.mem.mmapsWf.1
            have hpr1 := shadowBaseOfId_props hcnt1
            have hoff1 := shadowBaseOfId_add_toNat hcnt1 (show off0.toNat ≤ MAX_MMAP_SIZE by omega)
            rw [BitVec.ofNat_toNat, BitVec.setWidth_eq] at hoff1
            dsimp only [ResolvedAddr.shadowEa] at hlo hhi; rw [hoff1, haSh_nat] at hlo hhi
            by_cases hid : r.id = r1.id
            · have hr_eq := h.mem.mmapsWf.2.2.2 r hr r1 hr1mem hid
              subst hr_eq; exact ⟨off0, rfl, by omega, by omega⟩
            · exfalso
              have hdisj := PartialEvalSoundAux.shadowBaseOfId_disjoint hcnt_r hcnt1
                hwf_r.2.2.2 hwf1.2.2.2 hid
              rcases hdisj with hL | hR <;> omega
        rcases hrel_ra with ⟨off0, rfl, hoff_lo, hoff_hi⟩
        have hw_mem : HookMemWrite.mk (ResolvedAddr.rel r.id r.size off0).shadowEa bs ∈ memWrites :=
          List.mem_map.mpr ⟨(.rel r.id r.size off0, bs), htmem, rfl⟩
        obtain ⟨hr_w, ht_w⟩ := hin (hwt_cons aSh) ⟨(ResolvedAddr.rel r.id r.size off0).shadowEa, bs⟩ hw_mem ⟨hlo, hhi⟩
        rw [hr_w]; dsimp only [PartialFastState.getMemTag]; rw [ht_w]
        dsimp only [ByteTag.Agrees]
        have hoff0 := shadowBaseOfId_add_toNat hcnt_r (show off0.toNat ≤ MAX_MMAP_SIZE by omega)
        rw [BitVec.ofNat_toNat, BitVec.setWidth_eq] at hoff0
        have hk_eq : aSh.toNat - (ResolvedAddr.rel r.id r.size off0).shadowEa.toNat = off - off0.toNat := by
          dsimp only [ResolvedAddr.shadowEa]; rw [haSh_nat, hoff0]; omega
        have hare_eq : (ResolvedAddr.rel r.id r.size off0).realEa ρ +
            BitVec.ofNat 64 (aSh.toNat - (ResolvedAddr.rel r.id r.size off0).shadowEa.toNat) = aRe := by
          rw [hk_eq]; dsimp only [ResolvedAddr.realEa, aRe]
          rw [BitVec.add_assoc]; congr 1
          apply BitVec.eq_of_toNat_eq
          have hwf1 := h.mem.mmapsWf.2.1 r hr
          unfold MAX_MMAP_SIZE at hwf1
          rw [BitVec.toNat_add, BitVec.toNat_ofNat, BitVec.toNat_ofNat,
              Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega),
              Nat.mod_eq_of_lt (by omega)]; omega
        have hsf_b := hwt_bytes (.rel r.id r.size off0, bs) htmem
          (aSh.toNat - (ResolvedAddr.rel r.id r.size off0).shadowEa.toNat) (by dsimp only; rw [hk_eq]; omega)
        rwa [hare_eq] at hsf_b
      · have hnot_w : ∀ w ∈ memWrites, ¬ (w.shadowAddr.toNat ≤ aSh.toNat ∧ aSh.toNat < w.shadowAddr.toNat + w.bytes.length) := by
          intro w hw h1; rcases List.mem_map.mp hw with ⟨t, ht, rfl⟩; exact hwritten ⟨t, ht, h1⟩
        obtain ⟨hr_o, ht_o⟩ := hout hnot_w
        rw [hr_o]; dsimp only [PartialFastState.getMemTag]; rw [ht_o, hmt2_at aSh]
        by_cases hpois : (∃ p ∈ extraPoisonRanges, p.1.toNat ≤ aSh.toNat ∧ aSh.toNat < p.1.toNat + p.2) ∨
            (spLo ≤ aSh.toNat ∧ aSh.toNat < spLo + stackNeed)
        · rw [ite_true_of hpois]; trivial
        · rw [ite_false_of hpois]
          have hnw : ¬ writableDom aRe := by
            intro hwdom
            rcases hdom_mmap r hr hact off hoff hwdom with hst | hex | hwt
            · exact hpois (Or.inr (by dsimp only [spLo, aSh] at hst ⊢; omega))
            · exact hpois (Or.inl hex)
            · rcases hwt with ⟨t, ht, _, _, h1, h2⟩; exact hwritten ⟨t, ht, h1, h2⟩
          have hcell := hpost.mem_outside aRe hnw
          have hsf_r : sf.mem.read8 aRe = s0.mem.read8 aRe := by simp only [Mem.read8, hcell]
          have hps1_r : ps1.fs.mem.read8 aSh = ps.fs.mem.read8 aSh := by
            dsimp only [ps1]; rw [hps1_fs.2.2.1]
          rw [hsf_r, hps1_r, hf2.2.2.2.2.1]; exact hb0
  have hps2_ag : ps2.Agrees ρ sf :=
    { gprs := fun idx hne => by
        have hlt31 : idx.toNat < 31 := by
          have := idx.isLt
          have hne31 : idx.toNat ≠ 31 := fun h => hne (BitVec.eq_of_toNat_eq h)
          omega
        rw [hf2.2.2.2.2.2.2.2.2.1, hps1_fs.2.2.2.2.2.2.2.2.2.2.2.2.1, hf2.2.2.2.2.1]
        have hgt : ps2.getGprTag (.gpr idx) =
            if idx.toNat ≤ 18 ∨ idx.toNat = 30 then .unknown else ps.getGprTag (.gpr idx) := by
          unfold PartialFastState.getGprTag; dsimp only
          simp only [ite_false_of (fun hb => hne (beq_iff_eq.mp hb))]
          rw [hf2.1]; dsimp only [ps1, g1]
          have hne_empty : poisonCallerSavedGprs ps.gprTags ≠ .empty := by
            intro hemp
            have h0 := btGet_poisonCallerSavedGprs ps.gprTags 0 (by omega)
            rw [hemp, btGet_empty] at h0; cases h0
          cases hpc_g : poisonCallerSavedGprs ps.gprTags with
          | empty => exact absurd hpc_g hne_empty
          | twig _ _ | branch _ _ =>
            dsimp only
            rw [← hpc_g, btGet_poisonCallerSavedGprs ps.gprTags idx.toNat hlt31]
            cases ps.gprTags <;> simp only [btGet_empty, Option.getD_none]
        rw [hgt]
        by_cases hcs : idx.toNat ≤ 18 ∨ idx.toNat = 30
        · rw [ite_true_of hcs]; trivial
        · rw [ite_false_of hcs]
          rw [hpost.calleeSaved.gpr idx (by omega) (by omega)]
          exact h.gprs idx hne
      vregs := fun idx => by
        rw [hf2.2.2.2.2.2.2.2.2.2.1, hps1_fs.2.2.2.2.2.2.2.2.2.2.2.2.2, hf2.2.2.2.2.1]
        have hvt : ps2.getVRegTag idx =
            if 8 ≤ idx.toNat ∧ idx.toNat ≤ 15 then (ps.getVRegTag idx).poisonHi64 else .unknown := by
          unfold PartialFastState.getVRegTag
          rw [hf2.2.1]; dsimp only [ps1, v1]
          have hne_empty : poisonCallerSavedVRegs ps.vregTags ≠ .empty := by
            intro hemp
            have h0 := btGet_poisonCallerSavedVRegs ps.vregTags 0 (by omega)
            rw [hemp, btGet_empty] at h0; cases h0
          cases hpc_v : poisonCallerSavedVRegs ps.vregTags with
          | empty => exact absurd hpc_v hne_empty
          | twig _ _ | branch _ _ =>
            dsimp only
            rw [← hpc_v, btGet_poisonCallerSavedVRegs ps.vregTags idx.toNat idx.isLt]
            cases ps.vregTags <;> simp only [btGet_empty, Option.getD_none]
        rw [hvt]
        by_cases hcs : 8 ≤ idx.toNat ∧ idx.toNat ≤ 15
        · rw [ite_true_of hcs]
          exact vregTag_poisonHi64_agrees (h.vregs idx) (hpost.calleeSaved.vreg_lo64 idx hcs.1 hcs.2)
        · rw [ite_false_of hcs]; trivial
      sp := by rw [hf2.2.2.2.2.2.2.2.2.2.2.1, hps1_fs.1, hpost.calleeSaved.sp]; exact h.sp
      pc := by rw [hf2.2.2.2.2.2.2.2.2.2.2.2.1, hps1_fs.2.1, hpc_eq]
      pstate := fun hp => by rw [hf2.2.2.1] at hp; cases hp
      fpsr := fun hf => by rw [hf2.2.2.2.1] at hf; cases hf
      mem := hps2_mem
      tpidrEl0 := by rw [hf2.2.2.2.2.2.2.2.2.2.2.2.2.2.1, hps1_fs.2.2.2.1, hpost.tpidrEl0_eq]; exact h.tpidrEl0
      brkStart := by
        rw [hf2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1, hps1_fs.2.2.2.2.1]
        have : sf.brkStart = s0.brkStart := congrArg LinuxOsState.brkStart hpost.os_eq
        rw [this]; exact h.brkStart
      brk := by
        rw [hf2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1, hps1_fs.2.2.2.2.2.1]
        have : sf.brk = s0.brk := congrArg LinuxOsState.brk hpost.os_eq
        rw [this]; exact h.brk
      physMemAvail := by
        rw [hf2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1, hps1_fs.2.2.2.2.2.2.1]
        have : sf.physMemAvail = s0.physMemAvail := congrArg LinuxOsState.physMemAvail hpost.os_eq
        rw [this]; exact h.physMemAvail
      fs := by
        rw [hf2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1, hps1_fs.2.2.2.2.2.2.2.1]
        have : sf.os.fs = s0.os.fs := congrArg LinuxOsState.fs hpost.os_eq
        unfold CpuState.fs; rw [this]; exact h.fs
      exclFails := by
        rw [hf2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1, hps1_fs.2.2.2.2.2.2.2.2.1, hexcl, hexcl_sf]
      trace := by
        rw [hf2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1, hps1_fs.2.2.2.2.2.2.2.2.2.1]
        have : sf.trace = s0.trace := congrArg LinuxOsState.trace hpost.os_eq
        rw [this]; exact h.trace
      status := by
        rw [hf2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1, hps1_fs.2.2.2.2.2.2.2.2.2.2.1,
            hrun, hpost.status_eq]
      sigAltStack := by
        rw [hf2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2, hps1_fs.2.2.2.2.2.2.2.2.2.2.2.1]
        have : sf.sigAltStack = s0.sigAltStack := congrArg LinuxOsState.sigAltStack hpost.os_eq
        rw [this]; exact h.sigAltStack
      sigInv := hpost.sigStateInv }
  have hgm2 : GuardedStaticMapped ps2 := by
    intro q hq; rw [hf2.2.2.2.2.2.2.2.1] at hq
    obtain ⟨hl, hm⟩ := hgm q hq
    refine ⟨hl, fun a ha => ?_⟩
    have hp := (applyHookMemWrites_mem memWrites ps1 a hwt_wrap).1
    rw [hp]; dsimp only [ps1]; rw [hps1_fs.2.2.1]; exact hm a ha
  exact applyHookRegWrites_agrees regWrites ps2 hps2_ag hgm2 hregs

/-- Lift concrete `FastState.Agrees` + initial memory invariants through `initPartialState` to
`PartialFastState.Agrees` (under the trivial relocation map `fun _ => 0#64`) and
`GuardedStaticMapped`. -/
theorem initPartialState_agrees_of_fast {fs0 : FastState} {s0 : State} {ps0 : PartialFastState}
    (h : fs0.Agrees s0)
    (hva : PartialUserVaMappedMem s0.mem)
    (hsig : PartialSigStateInv s0)
    (hnlf : ∀ a : BitVec 64, s0.mem.isLazyFree a = false)
    (hgap : ∀ a : BitVec 64, a.toNat < USER_VA_LIMIT → (s0.mem.perm a).mapped = true →
      a.toNat < fs0.brkStart.toNat ∨ fs0.mem.stackBase ≤ a.toNat)
    (hinit : initPartialState fs0 = some ps0) :
    ps0.Agrees (fun _ => 0#64) s0 ∧ GuardedStaticMapped ps0 := by
  unfold initPartialState at hinit
  by_cases hc : (decide (fs0.brkStart.toNat ≤ fs0.mem.stackBase) &&
      decide (fs0.mem.stackBase ≤ fs0.mem.stackTop) &&
      decide (fs0.mem.stackTop ≤ USER_VA_LIMIT)) = true
  · rw [ite_true_of hc] at hinit
    injection hinit with hinit; subst hinit
    simp only [Bool.and_eq_true, decide_eq_true_eq] at hc
    rcases hc with ⟨⟨hlo_le, hsb_le⟩, htop_le⟩
    refine ⟨?_, guardedStaticMapped_nil rfl⟩
    refine
      { gprs := fun idx _ => by
          have hgt : ({ fs := fs0, staticLoEnd := fs0.brkStart.toNat, staticHiStart := fs0.mem.stackBase : PartialFastState }.getGprTag (.gpr idx)) = .conc := by
            unfold PartialFastState.getGprTag; dsimp only; cases (idx == 31#5) <;> rfl
          rw [hgt]; exact (FastState.readReg64_eq h (.gpr idx)).symm
        vregs := fun idx => by
          change s0.readVReg128 idx = fs0.readVReg128 idx
          exact (FastState.readVReg128_eq h idx).symm
        sp := h.sp
        pc := h.pc
        pstate := fun _ => h.pstate
        fpsr := fun _ => h.fpsr
        mem :=
          { mmapsWf := by
              dsimp only [MmapsWellFormed]
              refine ⟨by decide, ?_, ?_, ?_⟩
              · intro _ hr; cases hr
              · intro _ hk; simp at hk
              · intro _ hr; cases hr
            relBounds := fun _ hr => nomatch hr
            relDisjoint := fun _ hr => nomatch hr
            relDisjointStatic := fun _ hr => nomatch hr
            staticGapBounds := ⟨hlo_le, Nat.le_trans hsb_le htop_le⟩
            staticGapUnmapped := fun a ha hmp => by
              rw [FastMem.perm_eq h.mem a] at hmp; exact hgap a ha hmp
            shadowFresh := fun a ha => by
              rw [FastMem.perm_eq h.mem a]
              cases hp : s0.mem.perm a with
              | none => rfl
              | some _ =>
                have hlt := hva a (by rw [hp]; rfl)
                have := user_va_limit_eq; have := shadow_mmap_base_eq; omega
            shadowPerm := fun _ hr => nomatch hr
            userVa := hva
            noLazyFree := hnlf
            shadowNoLazyFree := fun a _ => by rw [FastMem.isLazyFree_eq h.mem a]; exact hnlf a
            staticCells := fun a _ _ =>
              ⟨(FastMem.perm_eq h.mem a).symm, (FastMem.isAnon_eq h.mem a).symm, fun _ => by
                change s0.mem.read8 a = fs0.mem.read8 a
                exact (FastMem.read8_eq h.mem a).symm⟩
            mmapCells := fun _ hr => nomatch hr }
        tpidrEl0 := h.tpidrEl0
        brkStart := h.brkStart
        brk := h.brk
        physMemAvail := h.physMemAvail
        fs := h.fs
        exclFails := h.exclFails
        trace := h.trace
        status := h.status
        sigAltStack := h.sigAltStack
        sigInv := hsig }
  · rw [ite_false_of hc] at hinit; nomatch hinit

end Symbolic.BugInjection.Proofs.CliExec.PartialEvalSoundVm
