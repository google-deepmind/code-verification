/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import Arm64
public import BugInjection.Proofs.Spec.CliExec.Reloc.Types

/-!
# Virtual-Address Gap Existence for Region-Relocatable Execution (`Reloc.VaGap`)

Proves `exists_validMmapAddr_of_relocAgrees`: whenever a `RelocState` agrees with a real AArch64
`State` under `RelocAgrees`, the upper half `[BASE_VA_LIMIT, USER_VA_LIMIT)` (`[2^47, 2^48)`) has
enough room outside the at most `MAX_REGIONS` live relocated regions (each of size at most
`MAX_REGION_SIZE`) to place any page-aligned non-fixed `SYS_mmap` request of size
`0 < size ≤ MAX_REGION_SIZE`.
-/

namespace BugInjection.Proofs.Spec.CliExec.Reloc.VaGap

public section

set_option autoImplicit false

open Arm64 (MMAP_MIN_ADDR Mem Memory PAGE_SIZE State USER_VA_LIMIT ValidMmapAddr)
open BugInjection.Proofs.Spec.CliExec.Reloc.Types (
  BASE_VA_LIMIT InRealRegion MAX_REGIONS MAX_REGION_SIZE RegionInfo RelocAgrees RelocState
)

/-! ## Live Real Intervals -/

private def liveIntervalsAux (env : Nat → BitVec 64) : Nat → List RegionInfo → List (Nat × Nat)
  | _, [] => []
  | idx, reg :: rest =>
    if reg.live then
      ((env idx).toNat, reg.size) :: liveIntervalsAux env (idx + 1) rest
    else
      liveIntervalsAux env (idx + 1) rest

private def liveIntervals (regions : List RegionInfo) (env : Nat → BitVec 64) : List (Nat × Nat) :=
  liveIntervalsAux env 0 regions

private theorem liveIntervalsAux_length (env : Nat → BitVec 64) :
    ∀ (idx : Nat) (regs : List RegionInfo),
      (liveIntervalsAux env idx regs).length ≤ regs.length
  | _, [] => Nat.le_refl 0
  | idx, reg :: rest => by
    unfold liveIntervalsAux
    have ih := liveIntervalsAux_length env (idx + 1) rest
    split <;> simp only [List.length_cons] <;> omega

private theorem liveIntervalsAux_sum (env : Nat → BitVec 64) :
    ∀ (idx : Nat) (regs : List RegionInfo),
      (∀ (i : Nat) (hi : i < regs.length), regs[i].size ≤ MAX_REGION_SIZE) →
      ((liveIntervalsAux env idx regs).map Prod.snd).sum ≤ regs.length * MAX_REGION_SIZE
  | _, [], _ => by simp [liveIntervalsAux]
  | idx, reg :: rest, hsz => by
    have h0 : reg.size ≤ MAX_REGION_SIZE := hsz 0 (Nat.zero_lt_succ _)
    have hrest : ∀ (i : Nat) (hi : i < rest.length), rest[i].size ≤ MAX_REGION_SIZE :=
      fun i hi => hsz (i + 1) (Nat.succ_lt_succ hi)
    have ih := liveIntervalsAux_sum env (idx + 1) rest hrest
    unfold liveIntervalsAux
    split
    · simp only [List.map_cons, List.sum_cons, List.length_cons, Nat.add_mul, Nat.one_mul]
      omega
    · simp only [List.length_cons, Nat.add_mul, Nat.one_mul]
      omega

private theorem mem_liveIntervalsAux (env : Nat → BitVec 64) :
    ∀ (idx : Nat) (regs : List RegionInfo) (i : Nat) (hi : i < regs.length),
      regs[i].live = true →
      ((env (idx + i)).toNat, regs[i].size) ∈ liveIntervalsAux env idx regs
  | _, [], _, hi, _ => nomatch hi
  | idx, reg :: rest, 0, _, hlive => by
    simp only [Nat.add_zero, List.getElem_cons_zero] at hlive ⊢
    unfold liveIntervalsAux
    rw [hlive]
    exact List.mem_cons_self
  | idx, reg :: rest, i + 1, hi, hlive => by
    simp only [List.getElem_cons_succ] at hlive ⊢
    have hih := mem_liveIntervalsAux env (idx + 1) rest i (Nat.lt_of_succ_lt_succ hi) hlive
    have hidx : idx + (i + 1) = (idx + 1) + i := by omega
    rw [hidx]
    unfold liveIntervalsAux
    split
    · exact List.mem_cons_of_mem _ hih
    · exact hih

/-! ## Interval-Gap Pigeonhole & Page-Window Placement -/

private def insertObs (e : Nat × Nat) : List (Nat × Nat) → List (Nat × Nat)
  | [] => [e]
  | x :: xs => if e.1 ≤ x.1 then e :: x :: xs else x :: insertObs e xs

private def sortObs : List (Nat × Nat) → List (Nat × Nat)
  | [] => []
  | x :: xs => insertObs x (sortObs xs)

private theorem insertObs_length (e : Nat × Nat) :
    ∀ l : List (Nat × Nat), (insertObs e l).length = l.length + 1
  | [] => rfl
  | x :: xs => by
    unfold insertObs
    split
    · rfl
    · simp only [List.length_cons, insertObs_length e xs]

private theorem sortObs_length : ∀ l : List (Nat × Nat), (sortObs l).length = l.length
  | [] => rfl
  | x :: xs => by simp only [sortObs, insertObs_length, sortObs_length xs, List.length_cons]

private theorem insertObs_sum (e : Nat × Nat) :
    ∀ l : List (Nat × Nat), ((insertObs e l).map Prod.snd).sum = e.2 + (l.map Prod.snd).sum
  | [] => by simp [insertObs]
  | x :: xs => by
    unfold insertObs
    split
    · simp [List.map_cons, List.sum_cons]
    · simp only [List.map_cons, List.sum_cons, insertObs_sum e xs]
      omega

private theorem sortObs_sum :
    ∀ l : List (Nat × Nat), ((sortObs l).map Prod.snd).sum = (l.map Prod.snd).sum
  | [] => rfl
  | x :: xs => by simp only [sortObs, insertObs_sum, sortObs_sum xs, List.map_cons, List.sum_cons]

private theorem mem_insertObs_iff (e y : Nat × Nat) :
    ∀ l : List (Nat × Nat), y ∈ insertObs e l ↔ y = e ∨ y ∈ l
  | [] => by simp [insertObs]
  | x :: xs => by
    unfold insertObs
    split
    · simp [List.mem_cons]
    · simp only [List.mem_cons, mem_insertObs_iff e y xs]
      constructor
      · rintro (h | h | h)
        · exact Or.inr (Or.inl h)
        · exact Or.inl h
        · exact Or.inr (Or.inr h)
      · rintro (h | h | h)
        · exact Or.inr (Or.inl h)
        · exact Or.inl h
        · exact Or.inr (Or.inr h)

private theorem mem_sortObs_iff (y : Nat × Nat) :
    ∀ l : List (Nat × Nat), y ∈ sortObs l ↔ y ∈ l
  | [] => by simp [sortObs]
  | x :: xs => by simp only [sortObs, mem_insertObs_iff, mem_sortObs_iff y xs, List.mem_cons]

private theorem pairwise_insertObs (e : Nat × Nat) :
    ∀ {l : List (Nat × Nat)}, List.Pairwise (fun a b => a.1 ≤ b.1) l →
      List.Pairwise (fun a b => a.1 ≤ b.1) (insertObs e l)
  | [], _ => List.pairwise_singleton _ _
  | x :: xs, hpw => by
    obtain ⟨hx_le, hxs⟩ := List.pairwise_cons.mp hpw
    unfold insertObs
    split
    · next hle =>
      exact List.pairwise_cons.mpr ⟨fun y hy => by
        rcases List.mem_cons.mp hy with rfl | hys
        · exact hle
        · exact Nat.le_trans hle (hx_le y hys), hpw⟩
    · next hgt =>
      refine List.pairwise_cons.mpr ⟨fun y hy => ?_, pairwise_insertObs e hxs⟩
      rcases (mem_insertObs_iff e y xs).mp hy with rfl | hys
      · omega
      · exact hx_le y hys

private theorem pairwise_sortObs :
    ∀ l : List (Nat × Nat), List.Pairwise (fun a b => a.1 ≤ b.1) (sortObs l)
  | [] => List.Pairwise.nil
  | x :: xs => pairwise_insertObs x (pairwise_sortObs xs)

private theorem find_gap_in_sorted {size R : Nat} (hsize_pos : 0 < size) :
    ∀ (l : List (Nat × Nat)) (cur : Nat),
      List.Pairwise (fun a b => a.1 ≤ b.1) l →
      cur % 4096 = 0 →
      cur + l.length * (size + 4095) + (l.map Prod.snd).sum + size ≤ R →
      ∃ w : Nat,
        cur ≤ w ∧ w % 4096 = 0 ∧ w + size ≤ R ∧
        ∀ e ∈ l, ∀ x : Nat, w ≤ x → x < w + size → x < e.1 ∨ e.1 + e.2 ≤ x
  | [], cur, _, hmod, hbud =>
    ⟨cur, Nat.le_refl _, hmod, by simpa using hbud, fun _ hm => nomatch hm⟩
  | (a, len) :: rest, cur, hpw, hmod, hbud => by
    obtain ⟨ha_le, hrest_pw⟩ := List.pairwise_cons.mp hpw
    by_cases hfit : cur + size ≤ a
    · refine ⟨cur, Nat.le_refl _, hmod, ?_, fun e he x hxlo hxhi => ?_⟩
      · simp only [List.length_cons, List.map_cons, List.sum_cons] at hbud
        omega
      · rcases List.mem_cons.mp he with rfl | hmem
        · exact Or.inl (by omega)
        · have := ha_le e hmem
          exact Or.inl (by omega)
    · let endAligned := ((a + len + 4095) / 4096) * 4096
      let nextCur := if cur ≤ endAligned then endAligned else cur
      have hnext_ge_cur : cur ≤ nextCur := by dsimp only [nextCur]; split <;> omega
      have hnext_ge_end : a + len ≤ nextCur := by
        dsimp only [nextCur, endAligned]; split <;> omega
      have hnext_mod : nextCur % 4096 = 0 := by
        dsimp only [nextCur]
        split
        · exact Nat.mul_mod_left _ _
        · exact hmod
      have hnext_le : nextCur ≤ cur + (size + 4095) + len := by
        dsimp only [nextCur, endAligned]
        have h1 : ((a + len + 4095) / 4096) * 4096 ≤ a + len + 4095 := Nat.div_mul_le_self _ _
        split <;> omega
      have hbud_next :
          nextCur + rest.length * (size + 4095) + (rest.map Prod.snd).sum + size ≤ R := by
        simp only [List.length_cons, List.map_cons, List.sum_cons, Nat.add_mul, Nat.one_mul] at hbud
        omega
      obtain ⟨w, hw_ge, hw_mod, hw_lim, hw_out⟩ :=
        find_gap_in_sorted hsize_pos rest nextCur hrest_pw hnext_mod hbud_next
      refine ⟨w, Nat.le_trans hnext_ge_cur hw_ge, hw_mod, hw_lim, fun e he x hxlo hxhi => ?_⟩
      rcases List.mem_cons.mp he with rfl | hmem
      · exact Or.inr (by omega)
      · exact hw_out e hmem x hxlo hxhi

private theorem allPerm_unmapped_shift (m : Memory) (base : BitVec 64) (curOff rem : Nat)
    (h : ∀ k < rem, (m.perm (base + BitVec.ofNat 64 (curOff + k))).mapped = false) :
    m.allPerm (fun p => !p.mapped) (base + BitVec.ofNat 64 curOff) rem = true := by
  induction rem generalizing curOff with
  | zero => rfl
  | succ r ih =>
    simp only [Mem.allPerm]
    have h0 := h 0 (Nat.zero_lt_succ r)
    rw [Nat.add_zero] at h0
    have hstep : (base + BitVec.ofNat 64 curOff) + 1#64 = base + BitVec.ofNat 64 (curOff + 1) := by
      rw [BitVec.add_assoc]
      congr 1
      apply BitVec.eq_of_toNat_eq
      simp [BitVec.toNat_add, BitVec.toNat_ofNat]
    rw [h0, Bool.not_false, Bool.true_and, hstep]
    apply ih (curOff + 1)
    intro k hk
    have h1 : (curOff + 1) + k = curOff + (k + 1) := by omega
    rw [h1]
    exact h (k + 1) (Nat.succ_lt_succ hk)

private theorem validMmapAddr_of_page_window {m : Memory} {w size : Nat}
    (hw_min : MMAP_MIN_ADDR ≤ w)
    (hw_mod : w % 4096 = 0)
    (hw_lim : w + size ≤ USER_VA_LIMIT)
    (hw_unmap : ∀ off < size, m.perm (BitVec.ofNat 64 (w + off)) = none)
    (hpos : 0 < size)
    (halign : size % PAGE_SIZE = 0) :
    ∃ base : BitVec 64, ValidMmapAddr m base size := by
  have hlim_def : USER_VA_LIMIT = 2 ^ 48 := rfl
  have hw_lt64 : w < 2 ^ 64 := by omega
  let base := BitVec.ofNat 64 w
  have hbase_nat : base.toNat = w := by
    dsimp only [base]
    rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt hw_lt64]
  refine ⟨base, hpos, halign, by omega, by rw [hbase_nat]; exact hw_mod, by omega, ?_⟩
  unfold Mem.canMap
  have h0 : base + BitVec.ofNat 64 0 = base := by simp
  rw [← h0]
  apply allPerm_unmapped_shift m base 0 size
  intro k hk
  rw [Nat.zero_add]
  have hbv : base + BitVec.ofNat 64 k = BitVec.ofNat 64 (w + k) := by
    apply BitVec.eq_of_toNat_eq
    rw [BitVec.toNat_add, hbase_nat, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega),
      Nat.mod_eq_of_lt (by omega), BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
  rw [hbv, hw_unmap k hk]
  rfl

/-! ## Main Theorem -/

/-- Any state agreeing with a `RelocState` has a valid page-aligned unmapped `mmap` placement in
`[BASE_VA_LIMIT, USER_VA_LIMIT)` for any page-aligned request of size `0 < size ≤ MAX_REGION_SIZE`. -/
theorem exists_validMmapAddr_of_relocAgrees
    {st : RelocState} {env : Nat → BitVec 64} {s : State} {size : Nat}
    (hag : RelocAgrees st env s)
    (hpos : 0 < size)
    (halign : size % Arm64.PAGE_SIZE = 0)
    (hsize_le : size ≤ MAX_REGION_SIZE) :
    ∃ base : BitVec 64, Arm64.ValidMmapAddr s.mem base size := by
  let obs := liveIntervals st.rm.regions env
  let sorted := sortObs obs
  have hlen_obs : obs.length ≤ MAX_REGIONS :=
    Nat.le_trans (liveIntervalsAux_length env 0 st.rm.regions) hag.regionsValid.count_le
  have hlen : sorted.length ≤ MAX_REGIONS := by
    rw [sortObs_length]; exact hlen_obs
  have hsum_obs : (obs.map Prod.snd).sum ≤ st.rm.regions.length * MAX_REGION_SIZE :=
    liveIntervalsAux_sum env 0 st.rm.regions fun r hr =>
      (hag.regionsValid.entries r hr).2.2.1
  have hsum : (sorted.map Prod.snd).sum ≤ MAX_REGIONS * MAX_REGION_SIZE := by
    rw [sortObs_sum]
    exact Nat.le_trans hsum_obs (Nat.mul_le_mul_right MAX_REGION_SIZE hag.regionsValid.count_le)
  have hmul : sorted.length * (size + 4095) ≤ MAX_REGIONS * (MAX_REGION_SIZE + 4095) :=
    Nat.mul_le_mul hlen (Nat.add_le_add_right hsize_le 4095)
  have hbud :
      BASE_VA_LIMIT + sorted.length * (size + 4095) + (sorted.map Prod.snd).sum + size ≤
        USER_VA_LIMIT := by
    have h1 :
        BASE_VA_LIMIT + sorted.length * (size + 4095) + (sorted.map Prod.snd).sum + size ≤
          BASE_VA_LIMIT + MAX_REGIONS * (MAX_REGION_SIZE + 4095) +
            MAX_REGIONS * MAX_REGION_SIZE + MAX_REGION_SIZE :=
      Nat.add_le_add (Nat.add_le_add (Nat.add_le_add_left hmul BASE_VA_LIMIT) hsum) hsize_le
    have h2 :
        BASE_VA_LIMIT + MAX_REGIONS * (MAX_REGION_SIZE + 4095) +
          MAX_REGIONS * MAX_REGION_SIZE + MAX_REGION_SIZE ≤ USER_VA_LIMIT := by
      dsimp only [BASE_VA_LIMIT, MAX_REGIONS, MAX_REGION_SIZE, USER_VA_LIMIT]
      omega
    exact Nat.le_trans h1 h2
  have hcur_mod : BASE_VA_LIMIT % 4096 = 0 := rfl
  obtain ⟨w, hw_ge, hw_mod, hw_lim, hw_out⟩ :=
    find_gap_in_sorted hpos sorted BASE_VA_LIMIT (pairwise_sortObs obs) hcur_mod hbud
  have hw_min : MMAP_MIN_ADDR ≤ w := by
    dsimp only [MMAP_MIN_ADDR, BASE_VA_LIMIT] at *
    omega
  apply validMmapAddr_of_page_window hw_min hw_mod hw_lim _ hpos halign
  intro off hoff
  let a := BitVec.ofNat 64 (w + off)
  have hlim_def : USER_VA_LIMIT = 2 ^ 48 := rfl
  have ha_nat : a.toNat = w + off := by
    dsimp only [a]
    rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
  have hno_reg : ∀ (r : Nat) (hr : r < st.rm.regions.length),
      ¬ InRealRegion st.rm.regions env a r hr := by
    intro r hr hir
    obtain ⟨hlive, hlo, hhi⟩ := hir
    have hmem_obs : ((env r).toNat, st.rm.regions[r].size) ∈ obs := by
      have h := mem_liveIntervalsAux env 0 st.rm.regions r hr hlive
      dsimp only [obs, liveIntervals]
      simpa only [Nat.zero_add] using h
    have hmem_sorted : ((env r).toNat, st.rm.regions[r].size) ∈ sorted :=
      (mem_sortObs_iff _ obs).mpr hmem_obs
    have hout := hw_out _ hmem_sorted (w + off) (by omega) (by omega)
    dsimp only at hout
    omega
  have hcells : s.mem.cells a = none :=
    hag.memAgrees.non_region_upper a hno_reg (by omega)
  change s.mem.perm a = none
  unfold Mem.perm
  rw [hcells]

end

end BugInjection.Proofs.Spec.CliExec.Reloc.VaGap
