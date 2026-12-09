/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import Arm64
public import BugInjection.Proofs.Spec.CliExec.RadixMemAux
public import BugInjection.Proofs.Spec.CliExec.RadixMemCore
public import BugInjection.Proofs.Spec.CliExec.FastState
public import BugInjection.Proofs.Spec.CliExec.Reloc.Types
public import BugInjection.Proofs.Spec.CliExec.Reloc.EvalSyscallAux
import BugInjection.Proofs.Spec.CliExec.RadixMem
import BugInjection.Proofs.Spec.CliExec.RadixMemVm
import BugInjection.Proofs.Spec.CliExec.SyscallFsSound

/-!
# Relocatable Buffer Read/Write, C-String, and `CellsHavePerm` Lemmas (`Reloc.EvalSyscallBuf`)

Provides base-memory and live-region buffer permission, read, write (`writeBytes`), and C-string
(`readCString`) agreement theorems on `RelocState`, plus `CellsHavePerm` preservation across all
`FastMem` VM and byte-write operations.
-/

namespace BugInjection.Proofs.Spec.CliExec.Reloc.EvalSyscallBuf

public section

set_option autoImplicit false

open Arm64 (Mem Memory Perm State USER_VA_LIMIT readCStringAux)
open Symbolic.BugInjection.Proofs.CliExec.RadixMemAux (Cell memory_writeBytes_cells_noWrap)
open Symbolic.BugInjection.Proofs.CliExec.RadixMem (FastMem)
open Symbolic.BugInjection.Proofs.CliExec.FastState (FastState)
open Symbolic.BugInjection.Proofs.CliExec.SyscallFsSound (keepsFrozen_writeBytes)
open BugInjection.Proofs.Spec.CliExec.Reloc.Types (
  BASE_VA_LIMIT ByteTag CellAgrees MemTags RelocAgrees RelocState allConcreteMemTags
  cellAgrees_concrete_iff clearMemTagsLoop getMemByteTag
)
open BugInjection.Proofs.Spec.CliExec.Reloc.EvalSyscallAux (
  CellsHavePerm bv64_add_ofNat_assoc bv64_add_sub_cancel bv64_toNat_add_ofNat fmToMemory
  fmToMemory_agrees getMemByteTag_clearMemTagsLoop not_inRealRegion_of_base_mapped
  perm_eq_of_cellAgrees
)

/-! ## Range Permission & Read Equality Lemmas -/

private theorem bv64_add1_add (a : BitVec 64) (j : Nat) :
    (a + 1#64) + BitVec.ofNat 64 j = a + BitVec.ofNat 64 (j + 1) := by
  simpa [Nat.add_comm] using bv64_add_ofNat_assoc a 1 j

theorem allPerm_eq_of_range {m1 m2 : Memory} {p : Option Perm → Bool}
    {a1 a2 : BitVec 64} {n : Nat}
    (h : ∀ k < n, m1.perm (a1 + BitVec.ofNat 64 k) = m2.perm (a2 + BitVec.ofNat 64 k)) :
    m1.allPerm p a1 n = m2.allPerm p a2 n := by
  induction n generalizing a1 a2 with
  | zero => rfl
  | succ k ih =>
    simp only [Mem.allPerm]
    have h0 := h 0 (Nat.zero_lt_succ k); simp only [BitVec.add_zero] at h0
    rw [h0]; congr 1
    exact ih fun j hj => by rw [bv64_add1_add, bv64_add1_add]; exact h (j + 1) (Nat.succ_lt_succ hj)

theorem allMetaReadable_eq_of_range {m1 m2 : Memory} {a1 a2 : BitVec 64} {n : Nat}
    (h : ∀ k < n, m1.metaReadable (a1 + BitVec.ofNat 64 k) = m2.metaReadable (a2 + BitVec.ofNat 64 k)) :
    m1.allMetaReadable a1 n = m2.allMetaReadable a2 n := by
  induction n generalizing a1 a2 with
  | zero => rfl
  | succ k ih =>
    simp only [Mem.allMetaReadable]
    have h0 := h 0 (Nat.zero_lt_succ k); simp only [BitVec.add_zero] at h0
    rw [h0]; congr 1
    exact ih fun j hj => by rw [bv64_add1_add, bv64_add1_add]; exact h (j + 1) (Nat.succ_lt_succ hj)

theorem countPerm_eq_of_range {m1 m2 : Memory} {p : Option Perm → Bool}
    {a1 a2 : BitVec 64} {n : Nat}
    (h : ∀ k < n, m1.perm (a1 + BitVec.ofNat 64 k) = m2.perm (a2 + BitVec.ofNat 64 k)) :
    m1.countPerm p a1 n = m2.countPerm p a2 n := by
  induction n generalizing a1 a2 with
  | zero => rfl
  | succ k ih =>
    simp only [Mem.countPerm]
    have h0 := h 0 (Nat.zero_lt_succ k); simp only [BitVec.add_zero] at h0
    rw [h0]; congr 1
    exact ih fun j hj => by rw [bv64_add1_add, bv64_add1_add]; exact h (j + 1) (Nat.succ_lt_succ hj)

theorem readBytes_eq_of_range {m1 m2 : Memory} {a1 a2 : BitVec 64} {n : Nat}
    (h : ∀ k < n, m1.cells (a1 + BitVec.ofNat 64 k) = m2.cells (a2 + BitVec.ofNat 64 k)) :
    m1.readBytes a1 n = m2.readBytes a2 n := by
  induction n generalizing a1 a2 with
  | zero => rfl
  | succ k ih =>
    simp only [Mem.readBytes]
    have h0 := h 0 (Nat.zero_lt_succ k); simp only [BitVec.add_zero] at h0
    rw [show m1.read8 a1 = m2.read8 a2 by simp [Mem.read8, h0]]; congr 1
    exact ih fun j hj => by rw [bv64_add1_add, bv64_add1_add]; exact h (j + 1) (Nat.succ_lt_succ hj)

theorem allPerm_get {m : Memory} {p : Option Perm → Bool} {a : BitVec 64} {n : Nat}
    (h : m.allPerm p a n = true) {k : Nat} (hk : k < n) :
    p (m.perm (a + BitVec.ofNat 64 k)) = true := by
  induction n generalizing a k with
  | zero => omega
  | succ j ih =>
    simp only [Mem.allPerm, Bool.and_eq_true] at h
    cases k with
    | zero => simpa using h.1
    | succ k' => rw [← bv64_add1_add]; exact ih h.2 (Nat.lt_of_succ_lt_succ hk)

theorem cellAt_ne_none_of_perm_r {fm : FastMem} {a : BitVec 64}
    (h : ((fmToMemory fm).perm a).r = true) : fm.cellAt a ≠ none := by
  intro hnone; unfold Mem.perm fmToMemory at h; dsimp only at h; rw [hnone] at h; cases h

theorem cellAt_ne_none_of_perm_w {fm : FastMem} {a : BitVec 64}
    (h : ((fmToMemory fm).perm a).w = true) : fm.cellAt a ≠ none := by
  intro hnone; unfold Mem.perm fmToMemory at h; dsimp only at h; rw [hnone] at h; cases h

/-! ## `CellsHavePerm` Preservation Across `FastMem` Ops -/

theorem cellsHavePerm_writeBytes {fm : FastMem} (hclean : CellsHavePerm fm)
    {buf : BitVec 64} {bs : List (BitVec 8)}
    (hwrap : buf.toNat + bs.length ≤ 2 ^ 64)
    (hcw : fm.canWrite buf bs.length = true) :
    CellsHavePerm (fm.writeBytes buf bs) := by
  intro a b hcell
  rw [FastMem.writeBytes_agrees (fmToMemory_agrees fm) buf bs a,
    memory_writeBytes_cells_noWrap _ _ _ hwrap] at hcell
  split at hcell
  · next hin =>
    rw [FastMem.canWrite_eq (fmToMemory_agrees fm)] at hcw
    have hw := allPerm_get hcw (show a.toNat - buf.toNat < bs.length by omega)
    rw [bv64_add_sub_cancel hin.1] at hw; simp only [Bool.and_eq_true] at hw
    cases h0 : fm.cellAt a with
    | none => exact cellAt_ne_none_of_perm_w hw.1 h0
    | some c =>
      rcases c with ⟨pm, b0⟩
      cases pm with
      | none => exact hclean a b0 h0
      | some _ => simp [fmToMemory, h0] at hcell
  · exact hclean a b hcell

theorem cellsHavePerm_mapZero {fm : FastMem} (hclean : CellsHavePerm fm)
    (base : BitVec 64) (len : Nat) : CellsHavePerm (fm.mapZero base len) := fun a b hcell => by
  rw [FastMem.mapZero_agrees (fmToMemory_agrees fm) base len a] at hcell
  unfold Mem.mapZero at hcell; dsimp only at hcell; split at hcell <;> first | cases hcell | exact hclean a b hcell
theorem cellsHavePerm_unmapNonFrozen {fm : FastMem} (hclean : CellsHavePerm fm)
    (base : BitVec 64) (len : Nat) : CellsHavePerm (fm.unmapNonFrozen base len) := fun a b hcell => by
  rw [FastMem.unmapNonFrozen_agrees (fmToMemory_agrees fm) base len a] at hcell
  unfold Mem.unmapNonFrozen at hcell; dsimp only at hcell; split at hcell <;> first | cases hcell | exact hclean a b hcell
theorem cellsHavePerm_setPermNonFrozen {fm : FastMem} (hclean : CellsHavePerm fm)
    (base : BitVec 64) (len : Nat) (p : Perm) : CellsHavePerm (fm.setPermNonFrozen base len p) := fun a b hcell => by
  rw [FastMem.setPermNonFrozen_agrees (fmToMemory_agrees fm) base len p a] at hcell
  unfold Mem.setPermNonFrozen at hcell; dsimp only at hcell; split at hcell <;> first | cases hcell | exact hclean a b hcell

/-! ## Base & Region Buffer Read/Write Helpers -/

theorem canRead_base_of_fast {st : RelocState} {env : Nat → BitVec 64} {s : State}
    (hag : RelocAgrees st env s) {buf : BitVec 64} {n : Nat}
    (hlim : buf.toNat + n ≤ BASE_VA_LIMIT) (hcr : st.fs.mem.canRead buf n = true) :
    s.mem.canRead buf n = true ∧
    ∀ k < n, CellAgrees env (st.fs.mem.cellAt (buf + BitVec.ofNat 64 k))
      (s.mem.cells (buf + BitVec.ofNat 64 k))
      (getMemByteTag st.rm.memTags (buf + BitVec.ofNat 64 k)) := by
  rw [FastMem.canRead_eq (fmToMemory_agrees st.fs.mem)] at hcr
  have hbase_lt : BASE_VA_LIMIT < 2 ^ 64 := by decide
  have hall : ∀ k < n, CellAgrees env (st.fs.mem.cellAt (buf + BitVec.ofNat 64 k))
      (s.mem.cells (buf + BitVec.ofNat 64 k))
      (getMemByteTag st.rm.memTags (buf + BitVec.ofNat 64 k)) := fun k hk => by
    have hlt : (buf + BitVec.ofNat 64 k).toNat < BASE_VA_LIMIT := by rw [bv64_toNat_add_ofNat (by omega)]; omega
    simp only [Mem.canRead, Bool.and_eq_true] at hcr
    exact hag.memAgrees.non_region_base _
      (not_inRealRegion_of_base_mapped hag.envValid hlt (cellAt_ne_none_of_perm_r (allPerm_get hcr.1 hk))) hlt
  refine ⟨?_, hall⟩
  have h1 : (fmToMemory st.fs.mem).canRead buf n = s.mem.canRead buf n := by
    unfold Mem.canRead
    rw [allPerm_eq_of_range (fun k hk => (perm_eq_of_cellAgrees (hall k hk)).1),
      allMetaReadable_eq_of_range (fun k hk => (perm_eq_of_cellAgrees (hall k hk)).2)]
  rw [← h1]; exact hcr

theorem canWrite_base_of_fast {st : RelocState} {env : Nat → BitVec 64} {s : State}
    (hag : RelocAgrees st env s) {buf : BitVec 64} {n : Nat}
    (hlim : buf.toNat + n ≤ BASE_VA_LIMIT) (hcw : st.fs.mem.canWrite buf n = true) :
    s.mem.canWrite buf n = true ∧
    ∀ k < n, CellAgrees env (st.fs.mem.cellAt (buf + BitVec.ofNat 64 k))
      (s.mem.cells (buf + BitVec.ofNat 64 k))
      (getMemByteTag st.rm.memTags (buf + BitVec.ofNat 64 k)) := by
  rw [FastMem.canWrite_eq (fmToMemory_agrees st.fs.mem)] at hcw
  have hbase_lt : BASE_VA_LIMIT < 2 ^ 64 := by decide
  have hall : ∀ k < n, CellAgrees env (st.fs.mem.cellAt (buf + BitVec.ofNat 64 k))
      (s.mem.cells (buf + BitVec.ofNat 64 k))
      (getMemByteTag st.rm.memTags (buf + BitVec.ofNat 64 k)) := fun k hk => by
    have hlt : (buf + BitVec.ofNat 64 k).toNat < BASE_VA_LIMIT := by rw [bv64_toNat_add_ofNat (by omega)]; omega
    have hw := allPerm_get hcw hk; simp only [Bool.and_eq_true] at hw
    exact hag.memAgrees.non_region_base _
      (not_inRealRegion_of_base_mapped hag.envValid hlt (cellAt_ne_none_of_perm_w hw.1)) hlt
  refine ⟨?_, hall⟩
  have h1 : (fmToMemory st.fs.mem).canWrite buf n = s.mem.canWrite buf n :=
    allPerm_eq_of_range (fun k hk => (perm_eq_of_cellAgrees (hall k hk)).1)
  rw [← h1]; exact hcw

theorem readBytes_base_eq {st : RelocState} {env : Nat → BitVec 64} {s : State}
    (hag : RelocAgrees st env s) {buf : BitVec 64} {n : Nat}
    (hlim : buf.toNat + n ≤ BASE_VA_LIMIT) (hcr : st.fs.mem.canRead buf n = true)
    (hconc : allConcreteMemTags st.rm.memTags buf n = true) :
    st.fs.mem.readBytes buf n = s.mem.readBytes buf n := by
  obtain ⟨_, hall⟩ := canRead_base_of_fast hag hlim hcr
  rw [FastMem.readBytes_eq (fmToMemory_agrees st.fs.mem)]
  exact readBytes_eq_of_range fun k hk => by
    have hca := hall k hk
    rw [BugInjection.Proofs.Spec.CliExec.Reloc.EvalSyscallAux.allConcreteMemTags_spec hconc k hk,
      cellAgrees_concrete_iff] at hca
    exact hca.symm

private theorem read8_base_range_eq {st : RelocState} {env : Nat → BitVec 64} {s : State}
    (hag : RelocAgrees st env s) {buf : BitVec 64} {n : Nat}
    (hlim : buf.toNat + n ≤ BASE_VA_LIMIT) (hcr : st.fs.mem.canRead buf n = true)
    (hconc : allConcreteMemTags st.rm.memTags buf n = true) :
    ∀ k < n, (fmToMemory st.fs.mem).read8 (buf + BitVec.ofNat 64 k) =
      s.mem.read8 (buf + BitVec.ofNat 64 k) := fun k hk => by
  have hca := (canRead_base_of_fast hag hlim hcr).2 k hk
  rw [BugInjection.Proofs.Spec.CliExec.Reloc.EvalSyscallAux.allConcreteMemTags_spec hconc k hk,
    cellAgrees_concrete_iff] at hca
  simp [Mem.read8, fmToMemory, hca]

theorem read64_base_eq {st : RelocState} {env : Nat → BitVec 64} {s : State}
    (hag : RelocAgrees st env s) {buf : BitVec 64} (hlim : buf.toNat + 8 ≤ BASE_VA_LIMIT)
    (hcr : st.fs.mem.canRead buf 8 = true) (hconc : allConcreteMemTags st.rm.memTags buf 8 = true) :
    st.fs.mem.read64 buf = s.mem.read64 buf := by
  have hb := read8_base_range_eq hag hlim hcr hconc
  rw [FastMem.read64_eq (fmToMemory_agrees st.fs.mem)]; unfold Mem.read64
  rw [hb 0 (by omega), hb 1 (by omega), hb 2 (by omega), hb 3 (by omega),
    hb 4 (by omega), hb 5 (by omega), hb 6 (by omega), hb 7 (by omega)]

theorem read32_base_eq {st : RelocState} {env : Nat → BitVec 64} {s : State}
    (hag : RelocAgrees st env s) {buf : BitVec 64} (hlim : buf.toNat + 4 ≤ BASE_VA_LIMIT)
    (hcr : st.fs.mem.canRead buf 4 = true) (hconc : allConcreteMemTags st.rm.memTags buf 4 = true) :
    st.fs.mem.read32 buf = s.mem.read32 buf := by
  have hb := read8_base_range_eq hag hlim hcr hconc
  rw [FastMem.read32_eq (fmToMemory_agrees st.fs.mem)]; unfold Mem.read32
  rw [hb 0 (by omega), hb 1 (by omega), hb 2 (by omega), hb 3 (by omega)]

theorem region_range_cellAgrees {st : RelocState} {env : Nat → BitVec 64} {s : State}
    (hag : RelocAgrees st env s) {r : Nat} (hr : r < st.rm.regions.length)
    (hlive : st.rm.regions[r].live = true) {off : BitVec 64} {n : Nat}
    (hoff : off.toNat + n ≤ st.rm.regions[r].size) :
    ∀ k < n, CellAgrees env
      (st.fs.mem.cellAt ((st.rm.regions[r].canonBase + off) + BitVec.ofNat 64 k))
      (s.mem.cells ((env r + off) + BitVec.ofNat 64 k))
      (getMemByteTag st.rm.memTags ((st.rm.regions[r].canonBase + off) + BitVec.ofNat 64 k)) := by
  intro k hk
  have hent := hag.regionsValid.entries r hr
  have hlim' : USER_VA_LIMIT = 2 ^ 48 := rfl
  have hnext := hag.regionsValid.next_le
  have hadd : ∀ b : BitVec 64, (b + off) + BitVec.ofNat 64 k = b + BitVec.ofNat 64 (off.toNat + k) := fun b => by
    rw [BitVec.add_assoc]; congr 1; apply BitVec.eq_of_toNat_eq
    rw [bv64_toNat_add_ofNat (by omega), BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
  rw [hadd, hadd]; exact hag.memAgrees.live_region r hr hlive (off.toNat + k) (by omega)

theorem fastState_setMem_eq (fs : FastState) (fm : FastMem) :
    fs.setMem fm = { fs with mem := fm } := by cases fs; cases fm; rfl

private theorem cellAgrees_cases {env : Nat → BitVec 64} {c1 c2 : Option Cell} {t : ByteTag}
    (hca : CellAgrees env c1 c2 t) :
    (c1 = none ∧ c2 = none) ∨ ∃ pm b1 b2, c1 = some (pm, b1) ∧ c2 = some (pm, b2) := by
  cases c1 with
  | none => cases c2 with | none => exact Or.inl ⟨rfl, rfl⟩ | some _ => exact False.elim hca
  | some p1 =>
    cases c2 with
    | none => exact False.elim hca
    | some p2 =>
      rcases p1 with ⟨pm1, b1⟩; rcases p2 with ⟨pm2, b2⟩
      simp only [CellAgrees] at hca; cases hca.1
      exact Or.inr ⟨pm1, b1, b2, rfl, rfl⟩

theorem relocAgrees_writeBytes_base {st : RelocState} {env : Nat → BitVec 64} {s : State}
    (hag : RelocAgrees st env s) {buf : BitVec 64} {bs : List (BitVec 8)}
    (hlim : buf.toNat + bs.length ≤ BASE_VA_LIMIT)
    (hcw : st.fs.mem.canWrite buf bs.length = true) :
    s.mem.canWrite buf bs.length = true ∧
    RelocAgrees
      { fs := st.fs.setMem (st.fs.mem.writeBytes buf bs)
        rm := { st.rm with memTags := clearMemTagsLoop st.rm.memTags buf bs.length } }
      env (s.setMem (s.mem.writeBytes buf bs)) ∧
    s.mem.KeepsFrozen (s.mem.writeBytes buf bs) := by
  rcases st with ⟨fs, rm⟩
  obtain ⟨hscw, _⟩ := canWrite_base_of_fast hag hlim hcw
  have hbase_lt : BASE_VA_LIMIT < 2 ^ 64 := by decide
  have hwrap : buf.toNat + bs.length ≤ 2 ^ 64 := by omega
  have hfm_c : ∀ a, (fs.mem.writeBytes buf bs).cellAt a =
      ((fmToMemory fs.mem).writeBytes buf bs).cells a :=
    FastMem.writeBytes_agrees (fmToMemory_agrees fs.mem) buf bs
  have hdisj_in : ∀ (r : Nat) (hr : r < rm.regions.length), rm.regions[r].live = true →
      ∀ off < rm.regions[r].size,
        ¬ (buf.toNat ≤ (env r + BitVec.ofNat 64 off).toNat ∧
           (env r + BitVec.ofNat 64 off).toNat < buf.toNat + bs.length) := by
    intro r hr hlive off hoff hin
    have hcw' := hcw; rw [FastMem.canWrite_eq (fmToMemory_agrees fs.mem)] at hcw'
    have hw := allPerm_get hcw' (show (env r + BitVec.ofNat 64 off).toNat - buf.toNat < bs.length by omega)
    rw [bv64_add_sub_cancel hin.1] at hw; simp only [Bool.and_eq_true] at hw
    exact cellAt_ne_none_of_perm_w hw.1 (hag.envValid.disjoint_base r hr hlive off hoff (by omega))
  have hcan_ge : ∀ (r : Nat) (hr : r < rm.regions.length) (off : Nat), off < rm.regions[r].size →
      BASE_VA_LIMIT ≤ (rm.regions[r].canonBase + BitVec.ofNat 64 off).toNat := by
    intro r hr off hoff
    have hent := hag.regionsValid.entries r hr
    have hlim' : USER_VA_LIMIT = 2 ^ 48 := rfl
    have hnext := hag.regionsValid.next_le
    dsimp only at hent hnext
    rw [bv64_toNat_add_ofNat (by omega)]; omega
  refine ⟨hscw, ?_, keepsFrozen_writeBytes bs hscw⟩
  rw [fastState_setMem_eq]
  refine { hag with
    envValid := { hag.envValid with
      disjoint_base := fun r hr hlive off hoff ha => by
        dsimp only at hr hlive hoff ⊢
        rw [hfm_c, memory_writeBytes_cells_noWrap _ _ _ hwrap]
        simp only [hdisj_in r hr hlive off hoff, ↓reduceDIte]
        exact hag.envValid.disjoint_base r hr hlive off hoff ha
    }
    canonValid := {
      live_mapped_rw := fun r hr hlive off hoff => by
        dsimp only at hr hlive hoff ⊢
        have hge := hcan_ge r hr off hoff
        rw [hfm_c, memory_writeBytes_cells_noWrap _ _ _ hwrap]
        have hnot : ¬ (buf.toNat ≤ (rm.regions[r].canonBase + BitVec.ofNat 64 off).toNat ∧
            (rm.regions[r].canonBase + BitVec.ofNat 64 off).toNat < buf.toNat + bs.length) := by omega
        simp only [hnot, ↓reduceDIte]
        exact hag.canonValid.live_mapped_rw r hr hlive off hoff
      upper_only_live := fun a ha hne => by
        dsimp only at hne ⊢
        rw [hfm_c, memory_writeBytes_cells_noWrap _ _ _ hwrap] at hne
        have hnot : ¬ (buf.toNat ≤ a.toNat ∧ a.toNat < buf.toNat + bs.length) := by omega
        simp only [hnot, ↓reduceDIte] at hne
        exact hag.canonValid.upper_only_live a ha hne
    }
    memAgrees := {
      live_region := fun r hr hlive off hoff => by
        dsimp only [Arm64.CpuState.setMem] at hr hlive hoff ⊢
        have hge := hcan_ge r hr off hoff
        have hnot_c : ¬ (buf.toNat ≤ (rm.regions[r].canonBase + BitVec.ofNat 64 off).toNat ∧
            (rm.regions[r].canonBase + BitVec.ofNat 64 off).toNat < buf.toNat + bs.length) := by omega
        rw [hfm_c, memory_writeBytes_cells_noWrap _ _ _ hwrap,
          memory_writeBytes_cells_noWrap _ _ _ hwrap, getMemByteTag_clearMemTagsLoop _ _ _ hwrap]
        simp only [hnot_c, hdisj_in r hr hlive off hoff, ↓reduceDIte, ↓reduceIte]
        exact hag.memAgrees.live_region r hr hlive off hoff
      non_region_base := fun a hnr ha => by
        dsimp only [Arm64.CpuState.setMem] at hnr ⊢
        rw [hfm_c, memory_writeBytes_cells_noWrap _ _ _ hwrap,
          memory_writeBytes_cells_noWrap _ _ _ hwrap, getMemByteTag_clearMemTagsLoop _ _ _ hwrap]
        by_cases hin : buf.toNat ≤ a.toNat ∧ a.toNat < buf.toNat + bs.length
        · simp only [hin, and_self, ↓reduceDIte, ↓reduceIte, cellAgrees_concrete_iff]
          rcases cellAgrees_cases (hag.memAgrees.non_region_base a hnr ha) with ⟨h1, h2⟩ | ⟨pm, b1, b2, h1, h2⟩
          · dsimp only at h1; simp [fmToMemory, h1, h2]
          · dsimp only at h1; cases pm <;> simp [fmToMemory, h1, h2]
        · simp only [hin, ↓reduceDIte, ↓reduceIte]
          exact hag.memAgrees.non_region_base a hnr ha
      non_region_upper := fun a hnr ha => by
        dsimp only [Arm64.CpuState.setMem] at hnr ⊢
        rw [memory_writeBytes_cells_noWrap _ _ _ hwrap]
        have hnot : ¬ (buf.toNat ≤ a.toNat ∧ a.toNat < buf.toNat + bs.length) := by omega
        simp only [hnot, ↓reduceDIte]
        exact hag.memAgrees.non_region_upper a hnr ha
    }
  }

theorem relocAgrees_writeBytes_region {st : RelocState} {env : Nat → BitVec 64} {s : State}
    (hag : RelocAgrees st env s) {r : Nat} (hr : r < st.rm.regions.length)
    (hlive : st.rm.regions[r].live = true) {off : BitVec 64} {bs : List (BitVec 8)}
    (hoff : off.toNat + bs.length ≤ st.rm.regions[r].size)
    (hcw : st.fs.mem.canWrite (st.rm.regions[r].canonBase + off) bs.length = true) :
    s.mem.canWrite (env r + off) bs.length = true ∧
    RelocAgrees
      { fs := st.fs.setMem (st.fs.mem.writeBytes (st.rm.regions[r].canonBase + off) bs)
        rm := { st.rm with
          memTags := clearMemTagsLoop st.rm.memTags (st.rm.regions[r].canonBase + off) bs.length } }
      env (s.setMem (s.mem.writeBytes (env r + off) bs)) ∧
    s.mem.KeepsFrozen (s.mem.writeBytes (env r + off) bs) := by
  rcases st with ⟨fs, rm⟩
  have hent := hag.regionsValid.entries r hr
  have hbnd := hag.envValid.bounds r hr
  have hlim' : USER_VA_LIMIT = 2 ^ 48 := rfl
  have hnext := hag.regionsValid.next_le
  dsimp only at hr hlive hoff hent hbnd hnext
  set cbuf := rm.regions[r].canonBase + off
  set rbuf := env r + off
  have hcbuf : cbuf.toNat = rm.regions[r].canonBase.toNat + off.toNat := by
    rw [BitVec.toNat_add, Nat.mod_eq_of_lt (by omega)]
  have hrbuf : rbuf.toNat = (env r).toNat + off.toNat := by
    rw [BitVec.toNat_add, Nat.mod_eq_of_lt (by omega)]
  have hcwrap : cbuf.toNat + bs.length ≤ 2 ^ 64 := by omega
  have hrwrap : rbuf.toNat + bs.length ≤ 2 ^ 64 := by omega
  have hscw : s.mem.canWrite rbuf bs.length = true := by
    rw [FastMem.canWrite_eq (fmToMemory_agrees fs.mem)] at hcw
    have heq : (fmToMemory fs.mem).canWrite cbuf bs.length = s.mem.canWrite rbuf bs.length :=
      allPerm_eq_of_range fun k hk =>
        (perm_eq_of_cellAgrees (region_range_cellAgrees hag hr hlive hoff k hk)).1
    rw [← heq]; exact hcw
  have hfm_c : ∀ a, (fs.mem.writeBytes cbuf bs).cellAt a =
      ((fmToMemory fs.mem).writeBytes cbuf bs).cells a :=
    FastMem.writeBytes_agrees (fmToMemory_agrees fs.mem) cbuf bs
  refine ⟨hscw, ?_, keepsFrozen_writeBytes bs hscw⟩
  rw [fastState_setMem_eq]
  refine { hag with
    envValid := { hag.envValid with
      disjoint_base := fun r' hr' hlive' o' ho' ha => by
        dsimp only at hr' hlive' ho' ⊢
        rw [hfm_c, memory_writeBytes_cells_noWrap _ _ _ hcwrap]
        have hnot : ¬ (cbuf.toNat ≤ (env r' + BitVec.ofNat 64 o').toNat ∧
            (env r' + BitVec.ofNat 64 o').toNat < cbuf.toNat + bs.length) := by omega
        simp only [hnot, ↓reduceDIte]
        exact hag.envValid.disjoint_base r' hr' hlive' o' ho' ha
    }
    canonValid := {
      live_mapped_rw := fun r' hr' hlive' o' ho' => by
        dsimp only at hr' hlive' ho' ⊢
        rw [hfm_c, memory_writeBytes_cells_noWrap _ _ _ hcwrap]
        obtain ⟨vm, b, hcell⟩ := hag.canonValid.live_mapped_rw r' hr' hlive' o' ho'
        dsimp only at hcell
        split
        · next hin =>
          refine ⟨{ vm with lazyFree := false }, bs[(rm.regions[r'].canonBase + BitVec.ofNat 64 o').toNat - cbuf.toNat]'(by omega), ?_⟩
          simp [fmToMemory, hcell]
        · exact ⟨vm, b, hcell⟩
      upper_only_live := fun a ha hne => by
        dsimp only at hne ⊢
        rw [hfm_c, memory_writeBytes_cells_noWrap _ _ _ hcwrap] at hne
        by_cases hin : cbuf.toNat ≤ a.toNat ∧ a.toNat < cbuf.toNat + bs.length
        · exact ⟨r, hr, hlive, by omega, by omega⟩
        · simp only [hin, ↓reduceDIte] at hne; exact hag.canonValid.upper_only_live a ha hne
    }
    memAgrees := {
      live_region := fun r' hr' hlive' o' ho' => by
        dsimp only [Arm64.CpuState.setMem] at hr' hlive' ho' ⊢
        rw [hfm_c, memory_writeBytes_cells_noWrap _ _ _ hcwrap,
          memory_writeBytes_cells_noWrap _ _ _ hrwrap, getMemByteTag_clearMemTagsLoop _ _ _ hcwrap]
        have hent' := hag.regionsValid.entries r' hr'
        have hbnd' := hag.envValid.bounds r' hr'
        dsimp only at hent' hbnd'
        have hcn : (rm.regions[r'].canonBase + BitVec.ofNat 64 o').toNat =
            rm.regions[r'].canonBase.toNat + o' := bv64_toNat_add_ofNat (by omega)
        have hrn : (env r' + BitVec.ofNat 64 o').toNat = (env r').toNat + o' :=
          bv64_toNat_add_ofNat (by omega)
        by_cases heq : r' = r
        · subst heq
          have hiff : (cbuf.toNat ≤ (rm.regions[r'].canonBase + BitVec.ofNat 64 o').toNat ∧
              (rm.regions[r'].canonBase + BitVec.ofNat 64 o').toNat < cbuf.toNat + bs.length) ↔
              (rbuf.toNat ≤ (env r' + BitVec.ofNat 64 o').toNat ∧
              (env r' + BitVec.ofNat 64 o').toNat < rbuf.toNat + bs.length) := by omega
          by_cases hin : cbuf.toNat ≤ (rm.regions[r'].canonBase + BitVec.ofNat 64 o').toNat ∧
              (rm.regions[r'].canonBase + BitVec.ofNat 64 o').toNat < cbuf.toNat + bs.length
          · simp only [hin, hiff.mp hin, and_self, ↓reduceDIte, ↓reduceIte, cellAgrees_concrete_iff]
            have hidx : (rm.regions[r'].canonBase + BitVec.ofNat 64 o').toNat - cbuf.toNat =
                (env r' + BitVec.ofNat 64 o').toNat - rbuf.toNat := by omega
            rcases cellAgrees_cases (hag.memAgrees.live_region r' hr' hlive' o' ho') with ⟨h1, h2⟩ | ⟨pm, b1, b2, h1, h2⟩
            · dsimp only at h1; simp only [fmToMemory, h1, h2, hidx]
            · dsimp only at h1; cases pm <;> simp only [fmToMemory, h1, h2, hidx]
          · have hin_r : ¬ (rbuf.toNat ≤ (env r' + BitVec.ofNat 64 o').toNat ∧
                (env r' + BitVec.ofNat 64 o').toNat < rbuf.toNat + bs.length) :=
              fun h => hin (hiff.mpr h)
            simp only [hin, hin_r, ↓reduceDIte, ↓reduceIte]
            exact hag.memAgrees.live_region r' hr' hlive' o' ho'
        · have hdis_c := hag.regionsValid.disjoint r' r hr' hr heq
          have hdis_r := hag.envValid.live_disjoint r' r hr' hr heq hlive' hlive
          dsimp only at hdis_c hdis_r
          have hnot_c : ¬ (cbuf.toNat ≤ (rm.regions[r'].canonBase + BitVec.ofNat 64 o').toNat ∧
              (rm.regions[r'].canonBase + BitVec.ofNat 64 o').toNat < cbuf.toNat + bs.length) := by omega
          have hnot_r : ¬ (rbuf.toNat ≤ (env r' + BitVec.ofNat 64 o').toNat ∧
              (env r' + BitVec.ofNat 64 o').toNat < rbuf.toNat + bs.length) := by omega
          simp only [hnot_c, hnot_r, ↓reduceDIte, ↓reduceIte]
          exact hag.memAgrees.live_region r' hr' hlive' o' ho'
      non_region_base := fun a hnr ha => by
        dsimp only [Arm64.CpuState.setMem] at hnr ⊢
        rw [hfm_c, memory_writeBytes_cells_noWrap _ _ _ hcwrap,
          memory_writeBytes_cells_noWrap _ _ _ hrwrap, getMemByteTag_clearMemTagsLoop _ _ _ hcwrap]
        have hnot_c : ¬ (cbuf.toNat ≤ a.toNat ∧ a.toNat < cbuf.toNat + bs.length) := by omega
        have hnot_r : ¬ (rbuf.toNat ≤ a.toNat ∧ a.toNat < rbuf.toNat + bs.length) := fun hin =>
          hnr r hr ⟨hlive, by omega, by omega⟩
        simp only [hnot_c, hnot_r, ↓reduceDIte, ↓reduceIte]
        exact hag.memAgrees.non_region_base a hnr ha
      non_region_upper := fun a hnr ha => by
        dsimp only [Arm64.CpuState.setMem] at hnr ⊢
        rw [memory_writeBytes_cells_noWrap _ _ _ hrwrap]
        have hnot_r : ¬ (rbuf.toNat ≤ a.toNat ∧ a.toNat < rbuf.toNat + bs.length) := fun hin =>
          hnr r hr ⟨hlive, by omega, by omega⟩
        simp only [hnot_r, ↓reduceDIte]
        exact hag.memAgrees.non_region_upper a hnr ha
    }
  }

/-! ## C-String Agreement Helpers -/

/-- Walk up to `fuel` bytes bounded by `bound` to verify a NUL-terminated C-string has all readable,
non-`lazyFree`, `.concrete`-tagged bytes. -/
@[expose] def checkCStringConcrete (fm : FastMem) (mt : MemTags) (ptr : BitVec 64) :
    Nat → Nat → Bool
  | 0, _ => false
  | _, 0 => false
  | fuel + 1, bound + 1 =>
    match fm.cellAt ptr with
    | some (some (p, vm), b) =>
      if p.r && !vm.lazyFree && getMemByteTag mt ptr == .concrete then
        if b == 0#8 then true
        else checkCStringConcrete fm mt (ptr + 1#64) fuel bound
      else false
    | _ => false

private theorem readCStringAux_step_eq {fm : FastMem} {m : Memory} {a1 a2 : BitVec 64}
    {p : Perm} {vm : Arm64.LinuxVmMeta} {b : BitVec 8}
    (hcell : fm.cellAt a1 = some (some (p, vm), b)) (hm : m.cells a2 = some (some (p, vm), b))
    (hpr : p.r = true) (hnlf : !vm.lazyFree = true) (f : Nat) (acc : List Char) :
    readCStringAux (fmToMemory fm) a1 (f + 1) acc =
      (if b == 0#8 then .ok (String.ofList acc.reverse)
       else readCStringAux (fmToMemory fm) (a1 + 1#64) f (Char.ofNat b.toNat :: acc)) ∧
    readCStringAux m a2 (f + 1) acc =
      (if b == 0#8 then .ok (String.ofList acc.reverse)
       else readCStringAux m (a2 + 1#64) f (Char.ofNat b.toNat :: acc)) := by
  have hlf : vm.lazyFree = false := by cases hv : vm.lazyFree <;> simp [hv] at hnlf ⊢
  have h1 : (fmToMemory fm).perm a1 = some p ∧ (fmToMemory fm).canRead a1 1 = true ∧
      (fmToMemory fm).read8 a1 = b := by
    refine ⟨by simp [Mem.perm, fmToMemory, hcell], ?_, by simp [Mem.read8, fmToMemory, hcell]⟩
    simp [Mem.canRead, Mem.allPerm, Mem.allMetaReadable, Mem.metaReadable, Mem.perm,
      fmToMemory, hcell, hpr, hlf, Arm64.VmMeta.readable]
  have h2 : m.perm a2 = some p ∧ m.canRead a2 1 = true ∧ m.read8 a2 = b := by
    refine ⟨by simp [Mem.perm, hm], ?_, by simp [Mem.read8, hm]⟩
    simp [Mem.canRead, Mem.allPerm, Mem.allMetaReadable, Mem.metaReadable, Mem.perm,
      hm, hpr, hlf, Arm64.VmMeta.readable]
  constructor
  · rw [readCStringAux.eq_2]; simp [h1, hpr, Option.r]
  · rw [readCStringAux.eq_2]; simp [h2, hpr, Option.r]

private theorem readCStringAux_of_step {fm : FastMem} {mt : MemTags} {m : Memory}
    {a1 a2 : BitVec 64} {fuel bound : Nat}
    (hstep : ∀ k < bound, fm.cellAt (a1 + BitVec.ofNat 64 k) ≠ none →
      getMemByteTag mt (a1 + BitVec.ofNat 64 k) = .concrete →
      m.cells (a2 + BitVec.ofNat 64 k) = fm.cellAt (a1 + BitVec.ofNat 64 k))
    (hchk : checkCStringConcrete fm mt a1 fuel bound = true) (acc : List Char) :
    readCStringAux (fmToMemory fm) a1 fuel acc = readCStringAux m a2 fuel acc := by
  induction fuel generalizing a1 a2 bound acc with
  | zero => cases hchk
  | succ f ih =>
    cases bound with
    | zero => cases hchk
    | succ bd =>
      unfold checkCStringConcrete at hchk
      cases hcell : fm.cellAt a1 with
      | none => rw [hcell] at hchk; cases hchk
      | some cell =>
        rw [hcell] at hchk; rcases cell with ⟨pm, b⟩
        cases pm with
        | none => cases hchk
        | some q =>
          rcases q with ⟨p, vm⟩; dsimp only at hchk
          split at hchk
          · next hok =>
            simp only [Bool.and_eq_true, beq_iff_eq] at hok
            rcases hok with ⟨⟨hpr, hnlf⟩, htag⟩
            have hm := hstep 0 (Nat.zero_lt_succ bd) (by simp [hcell]) (by simpa using htag)
            simp only [BitVec.add_zero, hcell] at hm
            obtain ⟨hs1, hs2⟩ := readCStringAux_step_eq hcell hm hpr hnlf f acc
            rw [hs1, hs2]
            by_cases hb0 : (b == 0#8) = true
            · simp [hb0]
            · simp only [Bool.eq_false_iff.mpr hb0, Bool.false_eq_true, ↓reduceIte] at hchk ⊢
              exact ih (fun k hk hne ht => by
                rw [bv64_add1_add] at hne ht ⊢; rw [bv64_add1_add]
                exact hstep (k + 1) (Nat.succ_lt_succ hk) hne ht) hchk _
          · cases hchk

theorem readCString_base_eq {st : RelocState} {env : Nat → BitVec 64} {s : State}
    (hag : RelocAgrees st env s) {ptr : BitVec 64} {fuel bound : Nat}
    (hlim : ptr.toNat + bound ≤ BASE_VA_LIMIT)
    (hchk : checkCStringConcrete st.fs.mem st.rm.memTags ptr fuel bound = true)
    (acc : List Char) :
    readCStringAux (fmToMemory st.fs.mem) ptr fuel acc = readCStringAux s.mem ptr fuel acc := by
  have hbase_lt : BASE_VA_LIMIT < 2 ^ 64 := by decide
  refine readCStringAux_of_step (fun k hk hne htag => ?_) hchk acc
  have hlt : (ptr + BitVec.ofNat 64 k).toNat < BASE_VA_LIMIT := by
    rw [bv64_toNat_add_ofNat (by omega)]; omega
  have hca := hag.memAgrees.non_region_base _ (not_inRealRegion_of_base_mapped hag.envValid hlt hne) hlt
  rwa [htag, cellAgrees_concrete_iff] at hca

theorem readCString_region_eq {st : RelocState} {env : Nat → BitVec 64} {s : State}
    (hag : RelocAgrees st env s) {r : Nat} (hr : r < st.rm.regions.length)
    (hlive : st.rm.regions[r].live = true) {off : BitVec 64} {fuel bound : Nat}
    (hlim : off.toNat + bound ≤ st.rm.regions[r].size)
    (hchk : checkCStringConcrete st.fs.mem st.rm.memTags (st.rm.regions[r].canonBase + off) fuel bound = true)
    (acc : List Char) :
    readCStringAux (fmToMemory st.fs.mem) (st.rm.regions[r].canonBase + off) fuel acc =
      readCStringAux s.mem (env r + off) fuel acc := by
  refine readCStringAux_of_step (fun k hk _ htag => ?_) hchk acc
  have hca := region_range_cellAgrees hag hr hlive hlim k hk
  rwa [htag, cellAgrees_concrete_iff] at hca

end

end BugInjection.Proofs.Spec.CliExec.Reloc.EvalSyscallBuf
