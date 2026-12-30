/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import AsmCore.Linux.State
public import AsmCore.Process.Types
public import AsmCore.Syscalls.Kernel.Signal
public import ProofLib.Core.SyscallFsDefsCore
public import ProofLib.Core.WorldBase

/-!
# Architecture-Neutral Linux Memory & OS Resource Algebra (`ProofLib.Core.LinuxWorld`)

- **Layer / Role**: Internal engine algebra (`ProofLib:Core`, zero ISA-specific imports).
- **Purpose**: Factors the 14-field Linux OS camera (`LinuxUR`), the combined memory+OS fragment
  camera (`LinuxMemFrag`), the VA-limit-parameterized invariants (`VaSlotConfig`,
  `UserVaMappedCore`, `SigStateInvCore`, `VaPoolRelAtCore`, `VaSlotsRelCore`), and the view
  relation `LinuxMemRel` so concrete ISA backends (such as `ProofLib.Core.World`)
  share a single proof of every generic Linux syscall transition.
-/

@[expose] public section

local stepindex Nat

set_option autoImplicit false

namespace AtomSep

open AsmCore

/-! ## 1. Virtual-Address Space Configuration & Invariants -/

/-- Architecture virtual-address space parameters for `VaSlotsRelCore` and `UserVaMappedCore`. -/
structure VaSlotConfig where
  /-- Upper bound of the canonical user virtual address space (e.g., `2 ^ 48` on AArch64). -/
  vaLimit : Nat
  /-- Initial free-slot supply after `execve` at each granularity `g`. -/
  initSupply : VaGranularity → Nat
  vaLimit_le : vaLimit ≤ 2 ^ 48
  vaLimit_ge_base : 2 ^ 38 ≤ vaLimit
  initSupply_ge_one : ∀ g, 1 ≤ initSupply g
  initSupply_le_numSlots : ∀ g, initSupply g ≤ g.numSlots
  gap_bound : ∀ g : VaGranularity,
    (initSupply g - 1) * (2 * g.maxVmaBytes + 4095) +
      2 * ((g.maxVmaBytes + 4095) + 2 * g.slotBytes + g.maxVmaBytes) ≤
      2 * (vaLimit - 2 ^ 38)

/-- Canonical user virtual-address mapping invariant: every mapped byte lies strictly below
    `vaLimit`. -/
def UserVaMappedCore (vaLimit : Nat) (m : Memory) : Prop :=
  ∀ a : BitVec 64, (m.perm a).mapped = true → a.toNat < vaLimit

/-- Inductive invariant on per-thread OS state across `.Running` states:
    1. Every pending signal bit is currently blocked in `os.sigMask`,
    2. Only `SIGABRT_MASK` (`0x20#64`) can ever be queued in `os.sigPending`, and
    3. Soft resource limits are unbounded (`os.rlimits = {}`, Linux `INIT_RLIMITS`). -/
def SigStateInvCore (os : LinuxOsState) : Prop :=
  (os.sigPending &&& ~~~os.sigMask) = 0#64 ∧
  (os.sigPending &&& ~~~SIGABRT_MASK) = 0#64 ∧
  os.rlimits = {}

theorem allPerm_at_offset_core {m : Memory} {p : Option Perm → Bool} {addr : BitVec 64} {n : Nat}
    (hall : m.allPerm p addr n = true) {i : Nat} (hi : i < n) :
    p (m.perm (addr + BitVec.ofNat 64 i)) = true := by
  induction i generalizing addr n with
  | zero =>
    cases n with
    | zero => omega
    | succ n' =>
      simp only [Mem.allPerm, Bool.and_eq_true] at hall
      simpa using hall.1
  | succ i' ih =>
    cases n with
    | zero => omega
    | succ n' =>
      simp only [Mem.allPerm, Bool.and_eq_true] at hall
      have hstep := ih hall.2 (by omega)
      have hadd : addr + 1#64 + BitVec.ofNat 64 i' = addr + BitVec.ofNat 64 (i' + 1) := by
        rw [BitVec.add_assoc]
        congr 1
        change BitVec.ofNat 64 1 + BitVec.ofNat 64 i' = BitVec.ofNat 64 (i' + 1)
        rw [← BitVec.ofNat_add, Nat.add_comm]
      rwa [hadd] at hstep

/-- Any non-empty mapped range `[addr, addr + n)` (`0 < n ≤ 2 ^ 64`) in a `UserVaMappedCore`
    memory with `vaLimit ≤ 2 ^ 48` satisfies `addr.toNat + n ≤ vaLimit` without wrap-around. -/
theorem va_bound_of_userVaMappedCore {vaLimit : Nat} (hlim : vaLimit ≤ 2 ^ 48) {m : Memory}
    (hva : UserVaMappedCore vaLimit m) {addr : BitVec 64} {n : Nat}
    (hn_pos : 0 < n) (hn_le : n ≤ 2 ^ 64)
    (hmapped : ∀ i < n, (m.perm (addr + BitVec.ofNat 64 i)).mapped = true) :
    addr.toNat + n ≤ vaLimit := by
  have h0 : addr.toNat < vaLimit := by
    have hm0 := hmapped 0 hn_pos
    simp only [BitVec.add_zero] at hm0
    exact hva addr hm0
  exact Classical.byContradiction fun hgt => by
    have hlt : vaLimit < addr.toNat + n := Nat.lt_of_not_ge hgt
    let k := vaLimit - addr.toNat
    have hk_lt : k < n := by omega
    have hsum_lt64 : addr.toNat + k < 2 ^ 64 := by omega
    have haddr_k : (addr + BitVec.ofNat 64 k).toNat = vaLimit := by
      rw [BitVec.toNat_add, BitVec.toNat_ofNat]
      have hk_lt64 : k < 2 ^ 64 := by omega
      rw [Nat.mod_eq_of_lt hk_lt64, Nat.mod_eq_of_lt hsum_lt64]
      omega
    have hmk := hva (addr + BitVec.ofNat 64 k) (hmapped k hk_lt)
    omega

theorem va_bound_of_canReadCore {vaLimit : Nat} (hlim : vaLimit ≤ 2 ^ 48) {m : Memory}
    (hva : UserVaMappedCore vaLimit m) {addr : BitVec 64} {n : Nat}
    (hn_pos : 0 < n) (hn_le : n ≤ 2 ^ 64) (hcr : m.canRead addr n = true) :
    addr.toNat + n ≤ vaLimit := by
  unfold Mem.canRead at hcr
  have hcr1 := (Bool.and_eq_true _ _).mp hcr |>.1
  refine va_bound_of_userVaMappedCore hlim hva hn_pos hn_le fun i hi => ?_
  have hr := allPerm_at_offset_core hcr1 hi
  cases hp : m.perm (addr + BitVec.ofNat 64 i) with
  | none => rw [hp] at hr; cases hr
  | some p => cases p <;> simp [Option.mapped]

theorem va_bound_of_canWriteCore {vaLimit : Nat} (hlim : vaLimit ≤ 2 ^ 48) {m : Memory}
    (hva : UserVaMappedCore vaLimit m) {addr : BitVec 64} {n : Nat}
    (hn_pos : 0 < n) (hn_le : n ≤ 2 ^ 64) (hcw : m.canWrite addr n = true) :
    addr.toNat + n ≤ vaLimit := by
  unfold Mem.canWrite at hcw
  refine va_bound_of_userVaMappedCore hlim hva hn_pos hn_le fun i hi => ?_
  have hw := allPerm_at_offset_core hcw hi
  cases hp : m.perm (addr + BitVec.ofNat 64 i) with
  | none => rw [hp] at hw; cases hw
  | some p => cases p <;> simp [Option.mapped]

/-! ## 2. Parameterized VA-Slot Invariant (`VaPoolRelAtCore` / `VaSlotsRelCore`) -/

/-- Single-granularity joint invariant tying `p.val` free-slot credits and `p.tokens` redeemable
    VMA tokens to `m` at granularity `g` via interval-gap accounting in `[2 ^ 38, cfg.vaLimit)`. -/
def VaPoolRelAtCore (cfg : VaSlotConfig) (g : VaGranularity) (m : Memory) (p : VaPool) : Prop :=
  VaPool.Empty p ∨
  ∃ (entries : List (BitVec 64 × Nat)) (obstacles : List (Nat × Nat)) (stackLo stackSize : Nat),
    stackSize ≤ 2 * g.slotBytes ∧
    (∀ addr sz, entries.count (addr, sz) = p.tokens addr sz) ∧
    (∀ e ∈ entries, e.2 ≤ g.maxLargeVmaBytes ∧ e.1.toNat + e.2 ≤ 2 ^ 64) ∧
    (∀ a : BitVec 64, 2 ^ 38 ≤ a.toNat → a.toNat < cfg.vaLimit →
      (a.toNat < stackLo ∨ stackLo + stackSize ≤ a.toNat) →
      (∀ e ∈ entries, a.toNat < e.1.toNat ∨ e.1.toNat + e.2 ≤ a.toNat) →
      (∀ e ∈ obstacles, a.toNat < e.1 ∨ e.1 + e.2 ≤ a.toNat) →
      m.perm a = none) ∧
    (∀ e ∈ obstacles,
      e.2 ≤ g.maxVmaBytes ∨
      (g = .gib2 ∧ e.2 ≤ 3 * g.slotBytes) ∨
      (g = .mib64 ∧ e.2 ≤ VaGranularity.mib64LargeMaxVmaBytes)) ∧
    p.val + (entries.map (fun e => vaObsSlotCost g e.2)).sum +
      (obstacles.map (fun e => vaObsSlotCost g e.2)).sum ≤ cfg.initSupply g

/-- Joint invariant tying `va` to `m` under `cfg`: either `brkWin` is inactive (`none`) and at
    most one granularity pool is populated, or `brkWin` exclusively owns an unmapped interval
    `[lo, hi) ⊆ [0, cfg.vaLimit)` while every granularity pool is empty. -/
def VaSlotsRelCore (cfg : VaSlotConfig) (m : Memory) (va : VaAccount) : Prop :=
  match va.brkWin with
  | none =>
    ∃ g : VaGranularity,
      (∀ g' : VaGranularity, g' ≠ g → VaPool.Empty (va.pool g')) ∧
      VaPoolRelAtCore cfg g m (va.pool g)
  | some (.excl ⟨(lo, hi)⟩) =>
    (∀ g : VaGranularity, VaPool.Empty (va.pool g)) ∧
    lo ≤ hi ∧
    hi ≤ cfg.vaLimit ∧
    ∀ a : BitVec 64, lo ≤ a.toNat → a.toNat < hi → m.perm a = none
  | some .invalid => False

theorem vaPoolRelAtCore_of_window (cfg : VaSlotConfig) {g : VaGranularity} {m : Memory}
    {stackLo stackSize : Nat}
    (hsize : stackSize ≤ 2 * g.slotBytes)
    (hunmap : ∀ a : BitVec 64, 2 ^ 38 ≤ a.toNat →
      (a.toNat < stackLo ∨ stackLo + stackSize ≤ a.toNat) → m.perm a = none) :
    VaPoolRelAtCore cfg g m { val := cfg.initSupply g } := by
  refine Or.inr ⟨[], [], stackLo, stackSize, hsize, fun _ _ => rfl, (fun _ hm => nomatch hm),
    fun a hlo _ hs _ _ => hunmap a hlo hs, (fun _ hm => nomatch hm), by simp⟩

theorem vaSlotsRelCore_of_window (cfg : VaSlotConfig) (g : VaGranularity) {m : Memory}
    {stackLo stackSize : Nat}
    (hsize : stackSize ≤ 2 * g.slotBytes)
    (hunmap : ∀ a : BitVec 64, 2 ^ 38 ≤ a.toNat →
      (a.toNat < stackLo ∨ stackLo + stackSize ≤ a.toNat) → m.perm a = none) :
    VaSlotsRelCore cfg m (VaAccount.ofPool g { val := cfg.initSupply g }) := by
  unfold VaSlotsRelCore
  rw [VaAccount.brkWin_ofPool]
  refine ⟨g, fun g' hne => ?_, ?_⟩
  · rw [VaAccount.pool_ofPool_ne _ hne]; exact VaPool.empty_unit
  · rw [VaAccount.pool_ofPool_self]; exact vaPoolRelAtCore_of_window cfg hsize hunmap

theorem vaPoolRelAtCore_to_gap (cfg : VaSlotConfig) {g : VaGranularity} {m : Memory} {k : Nat}
    (hk : 0 < k) (hr : VaPoolRelAtCore cfg g m { val := k }) :
    ∃ (obstacles : List (Nat × Nat)) (stackLo stackSize : Nat),
      stackSize ≤ 2 * g.slotBytes ∧
      (∀ a : BitVec 64, 2 ^ 38 ≤ a.toNat → a.toNat < cfg.vaLimit →
        (a.toNat < stackLo ∨ stackLo + stackSize ≤ a.toNat) →
        (∀ e ∈ obstacles, a.toNat < e.1 ∨ e.1 + e.2 ≤ a.toNat) →
        m.perm a = none) ∧
      (∀ e ∈ obstacles,
        e.2 ≤ g.maxVmaBytes ∨
        (g = .gib2 ∧ e.2 ≤ 3 * g.slotBytes) ∨
        (g = .mib64 ∧ e.2 ≤ VaGranularity.mib64LargeMaxVmaBytes)) ∧
      k + (obstacles.map (fun e => vaObsSlotCost g e.2)).sum ≤ cfg.initSupply g := by
  rcases hr with hemp | ⟨entries, obstacles, stackLo, stackSize, hst, hcnt, _, hunmap, hobs, hbud⟩
  · have h0 := hemp.1; dsimp only at h0; omega
  · have hent_nil : entries = [] := by
      cases entries with
      | nil => rfl
      | cons e es =>
        have hc := hcnt e.1 e.2
        have hself : (e :: es).count (e.1, e.2) = es.count (e.1, e.2) + 1 := by
          rcases e with ⟨_, _⟩; exact List.count_cons_self
        dsimp only at hc; omega
    subst hent_nil
    exact ⟨obstacles, stackLo, stackSize, hst,
      fun a hlo hhi hs ho => hunmap a hlo hhi hs (fun _ h => nomatch h) ho,
      hobs, by simpa using hbud⟩

theorem vaSlotsRelCore_to_gap (cfg : VaSlotConfig) (g : VaGranularity) {m : Memory} {k : Nat}
    (hk : 0 < k) (hr : VaSlotsRelCore cfg m (VaAccount.ofPool g { val := k })) :
    ∃ (obstacles : List (Nat × Nat)) (stackLo stackSize : Nat),
      stackSize ≤ 2 * g.slotBytes ∧
      (∀ a : BitVec 64, 2 ^ 38 ≤ a.toNat → a.toNat < cfg.vaLimit →
        (a.toNat < stackLo ∨ stackLo + stackSize ≤ a.toNat) →
        (∀ e ∈ obstacles, a.toNat < e.1 ∨ e.1 + e.2 ≤ a.toNat) →
        m.perm a = none) ∧
      (∀ e ∈ obstacles,
        e.2 ≤ g.maxVmaBytes ∨
        (g = .gib2 ∧ e.2 ≤ 3 * g.slotBytes) ∨
        (g = .mib64 ∧ e.2 ≤ VaGranularity.mib64LargeMaxVmaBytes)) ∧
      k + (obstacles.map (fun e => vaObsSlotCost g e.2)).sum ≤ cfg.initSupply g := by
  unfold VaSlotsRelCore at hr
  rw [VaAccount.brkWin_ofPool] at hr
  obtain ⟨g0, hemp, hr0⟩ := hr
  by_cases hgg : g = g0
  · subst hgg
    rw [VaAccount.pool_ofPool_self] at hr0
    exact vaPoolRelAtCore_to_gap cfg hk hr0
  · have he := hemp g hgg
    rw [VaAccount.pool_ofPool_self] at he
    have h0 := he.1; dsimp only at h0; omega

theorem vaSlotsRelCore_le_numSlots (cfg : VaSlotConfig) (g : VaGranularity) {m : Memory} {k : Nat}
    (hr : VaSlotsRelCore cfg m (VaAccount.ofPool g { val := k })) :
    k ≤ g.numSlots := by
  cases k with
  | zero => exact Nat.zero_le _
  | succ k' =>
    obtain ⟨_, _, _, _, _, _, hbud⟩ := vaSlotsRelCore_to_gap cfg g (Nat.succ_pos k') hr
    have hsup := cfg.initSupply_le_numSlots g
    omega

theorem vaSlotsRelCore_disjoint_granularity (cfg : VaSlotConfig) {g1 g2 : VaGranularity}
    {m : Memory} {k1 k2 : Nat}
    (hne : g1 ≠ g2) (h1 : 0 < k1) (h2 : 0 < k2)
    (hr : VaSlotsRelCore cfg m (VaAccount.ofPool g1 { val := k1 } • VaAccount.ofPool g2 { val := k2 })) :
    False := by
  unfold VaSlotsRelCore at hr
  have hbw : (VaAccount.ofPool g1 { val := k1 } • VaAccount.ofPool g2 { val := k2 }).brkWin = none := by
    change (VaAccount.ofPool g1 { val := k1 }).brkWin • (VaAccount.ofPool g2 { val := k2 }).brkWin = none
    rw [VaAccount.brkWin_ofPool, VaAccount.brkWin_ofPool]; rfl
  rw [hbw] at hr
  obtain ⟨g0, hemp, _⟩ := hr
  by_cases hg1 : g1 = g0
  · subst hg1
    have he2 := hemp g2 hne.symm
    rw [VaAccount.pool_op, VaAccount.pool_ofPool_self, VaAccount.pool_ofPool_ne _ hne.symm] at he2
    have hv := he2.1
    dsimp only [VaPool.add] at hv
    omega
  · have he1 := hemp g1 hg1
    rw [VaAccount.pool_op, VaAccount.pool_ofPool_self, VaAccount.pool_ofPool_ne _ hne] at he1
    have hv := he1.1
    dsimp only [VaPool.add] at hv
    omega

theorem vaSlotsRelCore_unit (cfg : VaSlotConfig) (m : Memory) : VaSlotsRelCore cfg m {} := by
  unfold VaSlotsRelCore
  change ∃ g : VaGranularity, (∀ g' : VaGranularity, g' ≠ g → VaPool.Empty (({} : VaAccount).pool g')) ∧
    VaPoolRelAtCore cfg g m (({} : VaAccount).pool g)
  exact ⟨.gib64, fun g' _ => by rw [VaAccount.pool_unit]; exact VaPool.empty_unit,
    Or.inl (by rw [VaAccount.pool_unit]; exact VaPool.empty_unit)⟩

private theorem split_vma_entries_core :
    ∀ (entries : List (BitVec 64 × Nat)) (t1 t2 : BitVec 64 → Nat → Nat),
      (∀ addr sz, entries.count (addr, sz) = t1 addr sz + t2 addr sz) →
      ∃ e1 e2 : List (BitVec 64 × Nat),
        (∀ addr sz, e1.count (addr, sz) = t1 addr sz) ∧
        (∀ addr sz, e2.count (addr, sz) = t2 addr sz) ∧
        (∀ g : VaGranularity,
          (e1.map (fun e => vaObsSlotCost g e.2)).sum +
            (e2.map (fun e => vaObsSlotCost g e.2)).sum =
            (entries.map (fun e => vaObsSlotCost g e.2)).sum) ∧
        (∀ x ∈ e1, x ∈ entries) ∧
        (∀ x ∈ e2, x ∈ entries) ∧
        (∀ x ∈ entries, x ∈ e1 ∨ x ∈ e2)
  | [], t1, t2, hcnt => by
    refine ⟨[], [], fun addr sz => ?_, fun addr sz => ?_, fun _ => rfl,
      (fun _ h => nomatch h), (fun _ h => nomatch h), (fun _ h => nomatch h)⟩
    · have hc := hcnt addr sz; simp only [List.count_nil] at hc ⊢; omega
    · have hc := hcnt addr sz; simp only [List.count_nil] at hc ⊢; omega
  | (a0, s0) :: es, t1, t2, hcnt => by
    have hc0 := hcnt a0 s0
    rw [List.count_cons_self] at hc0
    by_cases hpos1 : 0 < t1 a0 s0
    · let t1' : BitVec 64 → Nat → Nat := fun a s => if a == a0 && s == s0 then t1 a s - 1 else t1 a s
      obtain ⟨e1, e2, he1_cnt, he2_cnt, hsum, hsub1, hsub2, hcov⟩ :=
        split_vma_entries_core es t1' t2 (fun addr sz => by
          have hc := hcnt addr sz
          by_cases heq : (a0, s0) = (addr, sz)
          · rcases Prod.mk.inj heq with ⟨rfl, rfl⟩
            rw [List.count_cons_self] at hc
            dsimp only [t1']; simp only [beq_self_eq_true, Bool.and_self, ↓reduceIte]; omega
          · rw [List.count_cons_of_ne heq] at hc
            have hneq : (addr == a0 && sz == s0) = false := by
              cases ha : addr == a0 <;> cases hs : sz == s0 <;> simp_all [beq_iff_eq]
            dsimp only [t1']; rw [hneq]; simpa using hc)
      refine ⟨(a0, s0) :: e1, e2, fun addr sz => ?_, he2_cnt, fun g => ?_,
        fun x hx => ?_, fun x hx => List.mem_cons_of_mem _ (hsub2 x hx), fun x hx => ?_⟩
      · by_cases heq : (a0, s0) = (addr, sz)
        · rcases Prod.mk.inj heq with ⟨rfl, rfl⟩
          rw [List.count_cons_self, he1_cnt]
          dsimp only [t1']; simp only [beq_self_eq_true, Bool.and_self, ↓reduceIte]; omega
        · rw [List.count_cons_of_ne heq, he1_cnt]
          have hneq : (addr == a0 && sz == s0) = false := by
            cases ha : addr == a0 <;> cases hs : sz == s0 <;> simp_all [beq_iff_eq]
          dsimp only [t1']; simp [hneq]
      · simp only [List.map_cons, List.sum_cons]; have hs := hsum g; omega
      · rcases List.mem_cons.mp hx with rfl | hx'
        · exact List.mem_cons_self
        · exact List.mem_cons_of_mem _ (hsub1 x hx')
      · rcases List.mem_cons.mp hx with rfl | hx'
        · exact Or.inl List.mem_cons_self
        · rcases hcov x hx' with h1 | h2
          · exact Or.inl (List.mem_cons_of_mem _ h1)
          · exact Or.inr h2
    · let t2' : BitVec 64 → Nat → Nat := fun a s => if a == a0 && s == s0 then t2 a s - 1 else t2 a s
      obtain ⟨e1, e2, he1_cnt, he2_cnt, hsum, hsub1, hsub2, hcov⟩ :=
        split_vma_entries_core es t1 t2' (fun addr sz => by
          have hc := hcnt addr sz
          by_cases heq : (a0, s0) = (addr, sz)
          · rcases Prod.mk.inj heq with ⟨rfl, rfl⟩
            rw [List.count_cons_self] at hc
            dsimp only [t2']; simp only [beq_self_eq_true, Bool.and_self, ↓reduceIte]; omega
          · rw [List.count_cons_of_ne heq] at hc
            have hneq : (addr == a0 && sz == s0) = false := by
              cases ha : addr == a0 <;> cases hs : sz == s0 <;> simp_all [beq_iff_eq]
            dsimp only [t2']; rw [hneq]; simpa using hc)
      refine ⟨e1, (a0, s0) :: e2, he1_cnt, fun addr sz => ?_, fun g => ?_,
        fun x hx => List.mem_cons_of_mem _ (hsub1 x hx), fun x hx => ?_, fun x hx => ?_⟩
      · by_cases heq : (a0, s0) = (addr, sz)
        · rcases Prod.mk.inj heq with ⟨rfl, rfl⟩
          rw [List.count_cons_self, he2_cnt]
          dsimp only [t2']; simp only [beq_self_eq_true, Bool.and_self, ↓reduceIte]; omega
        · rw [List.count_cons_of_ne heq, he2_cnt]
          have hneq : (addr == a0 && sz == s0) = false := by
            cases ha : addr == a0 <;> cases hs : sz == s0 <;> simp_all [beq_iff_eq]
          dsimp only [t2']; simp [hneq]
      · simp only [List.map_cons, List.sum_cons]; have hs := hsum g; omega
      · rcases List.mem_cons.mp hx with rfl | hx'
        · exact List.mem_cons_self
        · exact List.mem_cons_of_mem _ (hsub2 x hx')
      · rcases List.mem_cons.mp hx with rfl | hx'
        · exact Or.inr List.mem_cons_self
        · rcases hcov x hx' with h1 | h2
          · exact Or.inl h1
          · exact Or.inr (List.mem_cons_of_mem _ h2)

theorem vaPoolRelAtCore_mono_left {cfg : VaSlotConfig} {g : VaGranularity} {m : Memory}
    {p1 p2 : VaPool} (hr : VaPoolRelAtCore cfg g m (VaPool.add p1 p2)) :
    VaPoolRelAtCore cfg g m p1 := by
  rcases hr with hemp | ⟨entries, obstacles, stackLo, stackSize, hst, hcnt, hbnd, hunmap, hobs, hbud⟩
  · exact Or.inl (VaPool.empty_of_add hemp).1
  · obtain ⟨e1, e2, he1_cnt, _, hsum, hsub1, hsub2, hcov⟩ :=
      split_vma_entries_core entries p1.tokens p2.tokens hcnt
    let e2Obs : List (Nat × Nat) := e2.map (fun e => (e.1.toNat, e.2))
    have he2_cost : (e2Obs.map (fun e => vaObsSlotCost g e.2)).sum =
        (e2.map (fun e => vaObsSlotCost g e.2)).sum := by
      dsimp only [e2Obs]
      rw [List.map_map]
      rfl
    refine Or.inr ⟨e1, e2Obs ++ obstacles, stackLo, stackSize, hst, he1_cnt,
      fun e he => hbnd e (hsub1 e he), ?_, ?_, ?_⟩
    · intro a hlo hhi hs hout1 hout_obs
      refine hunmap a hlo hhi hs (fun e he => ?_) (fun e he => hout_obs e (List.mem_append_right _ he))
      rcases hcov e he with h1 | h2
      · exact hout1 e h1
      · exact hout_obs (e.1.toNat, e.2) (List.mem_append_left _ (List.mem_map.mpr ⟨e, h2, rfl⟩))
    · intro e he
      rcases List.mem_append.mp he with h2 | ho
      · obtain ⟨x, hx, rfl⟩ := List.mem_map.mp h2
        have hle := (hbnd x (hsub2 x hx)).1
        cases g with
        | mib64 => exact Or.inr (Or.inr ⟨rfl, hle⟩)
        | gib64 | gib2 | gib1 | mib512 | mib256 => exact Or.inl hle
      · exact hobs e ho
    · have hv_op : (VaPool.add p1 p2).val = p1.val + p2.val := rfl
      have hs := hsum g
      rw [List.map_append, List.sum_append, he2_cost]
      omega

theorem vaSlotsRelCore_mono_left {cfg : VaSlotConfig} {m : Memory} {va1 va2 : VaAccount}
    (hr : VaSlotsRelCore cfg m (va1 • va2)) : VaSlotsRelCore cfg m va1 := by
  have hbw_op : (va1 • va2).brkWin = va1.brkWin • va2.brkWin := rfl
  unfold VaSlotsRelCore at hr ⊢
  rw [hbw_op] at hr
  cases hbw1 : va1.brkWin with
  | none =>
    rw [hbw1] at hr
    cases hbw2 : va2.brkWin with
    | none =>
      rw [hbw2] at hr
      obtain ⟨g, hemp, hrg⟩ := hr
      refine ⟨g, fun g' hne => ?_, ?_⟩
      · have he := hemp g' hne; rw [VaAccount.pool_op] at he; exact (VaPool.empty_of_add he).1
      · rw [VaAccount.pool_op] at hrg; exact vaPoolRelAtCore_mono_left hrg
    | some z2 =>
      rw [hbw2] at hr
      cases z2 with
      | invalid => exact False.elim hr
      | excl p =>
        rcases p with ⟨⟨_, _⟩⟩
        obtain ⟨he_all, _⟩ := hr
        have he64 := he_all .gib64; rw [VaAccount.pool_op] at he64
        obtain ⟨hv64, ht64⟩ := (VaPool.empty_of_add he64).1
        refine ⟨.gib64, fun g' _ => ?_, Or.inl ⟨hv64, ht64⟩⟩
        have heg := he_all g'; rw [VaAccount.pool_op] at heg
        exact (VaPool.empty_of_add heg).1
  | some z1 =>
    rw [hbw1] at hr
    cases z1 with
    | invalid =>
      cases hbw2 : va2.brkWin <;> (rw [hbw2] at hr; exact False.elim hr)
    | excl p =>
      rcases p with ⟨⟨lo, hi⟩⟩
      cases hbw2 : va2.brkWin with
      | some _ => rw [hbw2] at hr; exact False.elim hr
      | none =>
        rw [hbw2] at hr
        obtain ⟨he_all, hlo, hhi, hun⟩ := hr
        refine ⟨fun g => ?_, hlo, hhi, hun⟩
        have heg := he_all g; rw [VaAccount.pool_op] at heg
        exact (VaPool.empty_of_add heg).1

theorem vaSlotsRelCore_valid {cfg : VaSlotConfig} {m : Memory} {va : VaAccount}
    (h : VaSlotsRelCore cfg m va) : ✓ va := by
  show ✓ va.brkWin
  unfold VaSlotsRelCore at h
  cases hbw : va.brkWin with
  | none => trivial
  | some z =>
    rw [hbw] at h
    cases z with
    | excl _ => trivial
    | invalid => exact False.elim h

/-- OOM-mode single-granularity VA-pool relation: `.gib64` is unbounded in OOM mode (VA exhaustion
    transitions directly to `ExecStatus.OutOfMemory`), while finer granularities preserve their
    strict `VaPoolRelAtCore` accounting. -/
def VaPoolRelOomAtCore (cfg : VaSlotConfig) (g : VaGranularity) (m : Memory) (p : VaPool) : Prop :=
  match g with
  | .gib64 => True
  | _ => VaPoolRelAtCore cfg g m p

/-- OOM-mode VA-slot invariant matching `VaSlotsRelCore` for `brkWin` and single-granularity
    disjointness, while relaxing `.gib64` slot/token accounting to `True`. -/
def VaSlotsRelOomCore (cfg : VaSlotConfig) (m : Memory) (va : VaAccount) : Prop :=
  match va.brkWin with
  | none =>
    ∃ g : VaGranularity,
      (∀ g' : VaGranularity, g' ≠ g → VaPool.Empty (va.pool g')) ∧
      VaPoolRelOomAtCore cfg g m (va.pool g)
  | some (.excl ⟨(lo, hi)⟩) =>
    (∀ g : VaGranularity, VaPool.Empty (va.pool g)) ∧
    lo ≤ hi ∧
    hi ≤ cfg.vaLimit ∧
    ∀ a : BitVec 64, lo ≤ a.toNat → a.toNat < hi → m.perm a = none
  | some .invalid => False

theorem vaPoolRelAtCore_to_oom {cfg : VaSlotConfig} {g : VaGranularity} {m : Memory} {p : VaPool}
    (h : VaPoolRelAtCore cfg g m p) : VaPoolRelOomAtCore cfg g m p := by
  cases g <;> first | trivial | exact h

theorem vaSlotsRelCore_to_oom {cfg : VaSlotConfig} {m : Memory} {va : VaAccount}
    (h : VaSlotsRelCore cfg m va) : VaSlotsRelOomCore cfg m va := by
  unfold VaSlotsRelOomCore
  unfold VaSlotsRelCore at h
  cases hbw : va.brkWin with
  | none =>
    rw [hbw] at h
    obtain ⟨g, hemp, hp⟩ := h
    exact ⟨g, hemp, vaPoolRelAtCore_to_oom hp⟩
  | some e =>
    rw [hbw] at h
    cases e <;> exact h

theorem vaSlotsRelOomCore_unit (cfg : VaSlotConfig) (m : Memory) : VaSlotsRelOomCore cfg m {} :=
  vaSlotsRelCore_to_oom (vaSlotsRelCore_unit cfg m)

theorem vaSlotsRelOomCore_le_numSlots (cfg : VaSlotConfig) (g : VaGranularity)
    (hg : g ≠ .gib64) {m : Memory} {k : Nat}
    (hr : VaSlotsRelOomCore cfg m (VaAccount.ofPool g { val := k })) :
    k ≤ g.numSlots := by
  unfold VaSlotsRelOomCore at hr
  rw [VaAccount.brkWin_ofPool] at hr
  obtain ⟨g0, hemp, hr0⟩ := hr
  by_cases hgg : g = g0
  · subst hgg
    rw [VaAccount.pool_ofPool_self] at hr0
    have hstrict : VaPoolRelAtCore cfg g m { val := k } := by
      cases g with
      | gib64 => exact absurd rfl hg
      | gib2 | gib1 | mib512 | mib256 | mib64 => exact hr0
    cases k with
    | zero => exact Nat.zero_le _
    | succ k' =>
      obtain ⟨_, _, _, _, _, _, hbud⟩ := vaPoolRelAtCore_to_gap cfg (Nat.succ_pos k') hstrict
      have hsup := cfg.initSupply_le_numSlots g
      omega
  · have he := hemp g hgg
    rw [VaAccount.pool_ofPool_self] at he
    have h0 := he.1; dsimp only at h0; omega

theorem vaSlotsRelOomCore_disjoint_granularity (cfg : VaSlotConfig) {g1 g2 : VaGranularity}
    {m : Memory} {k1 k2 : Nat}
    (hne : g1 ≠ g2) (h1 : 0 < k1) (h2 : 0 < k2)
    (hr : VaSlotsRelOomCore cfg m (VaAccount.ofPool g1 { val := k1 } • VaAccount.ofPool g2 { val := k2 })) :
    False := by
  unfold VaSlotsRelOomCore at hr
  have hbw : (VaAccount.ofPool g1 { val := k1 } • VaAccount.ofPool g2 { val := k2 }).brkWin = none := by
    change (VaAccount.ofPool g1 { val := k1 }).brkWin • (VaAccount.ofPool g2 { val := k2 }).brkWin = none
    rw [VaAccount.brkWin_ofPool, VaAccount.brkWin_ofPool]; rfl
  rw [hbw] at hr
  obtain ⟨g0, hemp, _⟩ := hr
  by_cases h10 : g1 = g0
  · have h2ne : g2 ≠ g0 := fun h => hne (h10.trans h.symm)
    have he := hemp g2 h2ne
    rw [VaAccount.pool_op, VaAccount.pool_ofPool_ne _ hne.symm, VaAccount.pool_ofPool_self] at he
    have h0 := he.1; dsimp only [VaPool.add] at h0; omega
  · have he := hemp g1 h10
    rw [VaAccount.pool_op, VaAccount.pool_ofPool_self, VaAccount.pool_ofPool_ne _ hne] at he
    have h0 := he.1; dsimp only [VaPool.add] at h0; omega

theorem vaSlotsRelOomCore_add_gib64 (cfg : VaSlotConfig) {m : Memory} {k n : Nat}
    (hk : 0 < k) {va : VaAccount}
    (hr : VaSlotsRelOomCore cfg m (VaAccount.ofPool .gib64 { val := k } • va)) :
    VaSlotsRelOomCore cfg m (VaAccount.ofPool .gib64 { val := k + n } • va) := by
  unfold VaSlotsRelOomCore at hr ⊢
  have hbw_eq : (VaAccount.ofPool .gib64 { val := k } • va).brkWin = va.brkWin := by
    change (VaAccount.ofPool .gib64 { val := k }).brkWin • va.brkWin = va.brkWin
    rw [VaAccount.brkWin_ofPool]; exact Iris.UORA.unit_left_id
  have hbw_eq' : (VaAccount.ofPool .gib64 { val := k + n } • va).brkWin = va.brkWin := by
    change (VaAccount.ofPool .gib64 { val := k + n }).brkWin • va.brkWin = va.brkWin
    rw [VaAccount.brkWin_ofPool]; exact Iris.UORA.unit_left_id
  rw [hbw_eq] at hr
  rw [hbw_eq']
  cases hbw : va.brkWin with
  | none =>
    rw [hbw] at hr
    obtain ⟨g0, hemp, _⟩ := hr
    have hg0 : g0 = .gib64 := by
      apply Classical.byContradiction; intro hne
      have he := hemp .gib64 (Ne.symm hne)
      rw [VaAccount.pool_op, VaAccount.pool_ofPool_self] at he
      have h0 := he.1; dsimp only [VaPool.add] at h0; omega
    subst hg0
    refine ⟨.gib64, fun g' hne => ?_, trivial⟩
    have he := hemp g' hne
    rw [VaAccount.pool_op, VaAccount.pool_ofPool_ne _ hne] at he ⊢
    exact he
  | some e =>
    rw [hbw] at hr
    cases e with
    | invalid => exact False.elim hr
    | excl v =>
      have he := hr.1 .gib64
      rw [VaAccount.pool_op, VaAccount.pool_ofPool_self] at he
      have h0 := he.1; dsimp only [VaPool.add] at h0; omega

theorem vaSlotsRelOomCore_mono_left {cfg : VaSlotConfig} {m : Memory} {va1 va2 : VaAccount}
    (hr : VaSlotsRelOomCore cfg m (va1 • va2)) : VaSlotsRelOomCore cfg m va1 := by
  have hbw_op : (va1 • va2).brkWin = va1.brkWin • va2.brkWin := rfl
  unfold VaSlotsRelOomCore at hr ⊢
  rw [hbw_op] at hr
  cases hbw1 : va1.brkWin with
  | none =>
    rw [hbw1] at hr
    cases hbw2 : va2.brkWin with
    | none =>
      rw [hbw2] at hr
      obtain ⟨g, hemp, hp⟩ := hr
      refine ⟨g, fun g' hne => ?_, ?_⟩
      · have h := hemp g' hne
        rw [VaAccount.pool_op] at h
        exact (VaPool.empty_of_add h).1
      · rw [VaAccount.pool_op] at hp
        cases g with
        | gib64 => trivial
        | gib2 | gib1 | mib512 | mib256 | mib64 => exact vaPoolRelAtCore_mono_left hp
    | some e2 =>
      rw [hbw2] at hr
      cases e2 with
      | invalid => exact False.elim hr
      | excl v =>
        rcases v with ⟨⟨_, _⟩⟩
        refine ⟨.gib64, fun g' _ => ?_, trivial⟩
        have h := hr.1 g'
        rw [VaAccount.pool_op] at h
        exact (VaPool.empty_of_add h).1
  | some e1 =>
    rw [hbw1] at hr
    cases e1 with
    | invalid =>
      cases hbw2 : va2.brkWin <;> (rw [hbw2] at hr; exact False.elim hr)
    | excl v =>
      rcases v with ⟨⟨lo, hi⟩⟩
      cases hbw2 : va2.brkWin with
      | some _ => rw [hbw2] at hr; exact False.elim hr
      | none =>
        rw [hbw2] at hr
        obtain ⟨he_all, hlo, hhi, hun⟩ := hr
        refine ⟨fun g => ?_, hlo, hhi, hun⟩
        have h := he_all g
        rw [VaAccount.pool_op] at h
        exact (VaPool.empty_of_add h).1

theorem vaSlotsRelOomCore_valid {cfg : VaSlotConfig} {m : Memory} {va : VaAccount}
    (h : VaSlotsRelOomCore cfg m va) : ✓ va := by
  show ✓ va.brkWin
  unfold VaSlotsRelOomCore at h
  cases hbw : va.brkWin with
  | none => trivial
  | some z =>
    rw [hbw] at h
    cases z with
    | excl _ => trivial
    | invalid => exact False.elim h

theorem vaSlotsRelOomCore_mono_perm {cfg : VaSlotConfig} {m m' : Memory} {va : VaAccount}
    (h : VaSlotsRelOomCore cfg m va) (hperm : ∀ a, m.perm a = none → m'.perm a = none) :
    VaSlotsRelOomCore cfg m' va := by
  unfold VaSlotsRelOomCore at h ⊢
  cases hbw : va.brkWin with
  | none =>
    rw [hbw] at h
    obtain ⟨g, hemp, hp⟩ := h
    refine ⟨g, hemp, ?_⟩
    cases g with
    | gib64 => trivial
    | gib2 | gib1 | mib512 | mib256 | mib64 =>
      rcases hp with hemp' | ⟨entries, obstacles, stackLo, stackSize, hst, hcnt, hent, hunmap, hobs, hbud⟩
      · exact Or.inl hemp'
      · exact Or.inr ⟨entries, obstacles, stackLo, stackSize, hst, hcnt, hent,
          fun a hlo hhi hs he ho => hperm a (hunmap a hlo hhi hs he ho), hobs, hbud⟩
  | some e =>
    rw [hbw] at h
    cases e with
    | invalid => exact False.elim h
    | excl v =>
      exact ⟨h.1, h.2.1, h.2.2.1, fun a hlo hhi => hperm a (h.2.2.2 a hlo hhi)⟩

theorem vaSlotsRelOomCore_gib64_any_mem {cfg : VaSlotConfig} {m m' : Memory} {p1 p2 : VaPool}
    {va : VaAccount} (hnonempty : ¬ VaPool.Empty p1)
    (hr : VaSlotsRelOomCore cfg m (VaAccount.ofPool .gib64 p1 • va)) :
    VaSlotsRelOomCore cfg m' (VaAccount.ofPool .gib64 p2 • va) := by
  unfold VaSlotsRelOomCore at hr ⊢
  have hbw_eq : (VaAccount.ofPool .gib64 p1 • va).brkWin = va.brkWin := by
    change (VaAccount.ofPool .gib64 p1).brkWin • va.brkWin = va.brkWin
    rw [VaAccount.brkWin_ofPool]; exact Iris.UORA.unit_left_id
  have hbw_eq' : (VaAccount.ofPool .gib64 p2 • va).brkWin = va.brkWin := by
    change (VaAccount.ofPool .gib64 p2).brkWin • va.brkWin = va.brkWin
    rw [VaAccount.brkWin_ofPool]; exact Iris.UORA.unit_left_id
  rw [hbw_eq] at hr
  rw [hbw_eq']
  cases hbw : va.brkWin with
  | none =>
    rw [hbw] at hr
    obtain ⟨g0, hemp, _⟩ := hr
    have hg0 : g0 = .gib64 := by
      apply Classical.byContradiction; intro hne
      have he := hemp .gib64 (Ne.symm hne)
      rw [VaAccount.pool_op, VaAccount.pool_ofPool_self] at he
      exact hnonempty (VaPool.empty_of_add he).1
    subst hg0
    refine ⟨.gib64, fun g' hne => ?_, trivial⟩
    have he := hemp g' hne
    rw [VaAccount.pool_op, VaAccount.pool_ofPool_ne _ hne] at he ⊢
    exact he
  | some e =>
    rw [hbw] at hr
    cases e with
    | invalid => exact False.elim hr
    | excl v =>
      have he := hr.1 .gib64
      rw [VaAccount.pool_op, VaAccount.pool_ofPool_self] at he
      exact absurd (VaPool.empty_of_add he).1 hnonempty

/-! ## 3. Shared 15-Field Linux OS Camera (`LinuxUR`) & Memory+OS Fragment (`LinuxMemFrag`) -/

private theorem core_mono_total_linux {α : Type} [Iris.UCMRA α] {x y : α} (h : x ≼ y) :
    Iris.ORA.core x ≼ Iris.ORA.core y := by
  have hx : Iris.ORA.pcore x = some (Iris.ORA.core x) := Iris.ORA.pcore_eq_core x
  obtain ⟨cy, hcy, hinc⟩ := Iris.ORA.pcore_mono' h hx
  have hcy' : cy = Iris.ORA.core y := by
    rw [Iris.ORA.pcore_eq_core y] at hcy
    exact (Option.some.inj hcy).symm
  subst hcy'
  exact hinc

/-- `stdin` stream ghost payload: either flat batch remaining bytes (`.batch`) or full interactive
    state (`.interactive`: current `stdinPos`, unread current-chunk bytes, queued arrival chunks,
    stdio descriptor kinds, closed-stdio bitmask, and optional immutable full-stream history). -/
inductive StdinView where
  | batch (rem : List (BitVec 8))
  | interactive (pos : Nat) (avail : List (BitVec 8)) (queue : List (List (BitVec 8)))
      (kIn kOut kErr : StdioKind) (closed : BitVec 3)
      (allBytes : Option (List (BitVec 8)) := none)
  deriving DecidableEq, Repr, Inhabited

/-- `stdout` stream ghost payload: either flat batch `stdout` bytes (`.batch`) or the unified
    individual-byte standard-channel trace (`.channel`). -/
inductive StdoutView where
  | batch (bs : List (BitVec 8))
  | channel (events : List StdioChannelEvent)
  deriving DecidableEq, Repr, Inhabited

/-- `stderr` stream ghost payload: either flat batch `stderr` bytes (`.batch`) or subsumed into
    the unified `.channel` trace (`.inChannel`). -/
inductive StderrView where
  | batch (bs : List (BitVec 8))
  | inChannel
  deriving DecidableEq, Repr, Inhabited

/-- Filesystem ghost payload:
    - `.plain entries`: volatile path-to-entry map view;
    - `.tree t`: full inode-backed `FsTree` view. -/
inductive FsView where
  | plain (entries : FsPath → Option FsEntry)
  | tree (t : FsTree)
  deriving Inhabited

/-- Linux-specific OS resource algebra (16 discrete unital camera fields): anonymous-mapping tags,
    program break, physical-memory budget, file descriptors and free-slot credits, standard
    streams, filesystem view (`FsView`), VA-slot accounting, signal state, OOM-allowance mode
    (`oomMode`), and exclusive per-4KiB-page VMA-unmap authority (`mappedPages`). -/
@[ext]
structure LinuxUR where
  anonMem     : BitVec 64 → Option (Iris.Agree (DiscreteVal Bool)) := fun _ => none
  brk         : Option (Iris.Excl (DiscreteVal (BitVec 64 × BitVec 64))) := none
  physBudget  : NatAdd := ⟨0⟩
  fds         : BitVec 64 → Option (Iris.DFrac × Iris.Agree (DiscreteVal FdEntry)) := fun _ => none
  fdCredit    : NatAdd := ⟨0⟩
  stdin       : Option (Iris.Excl (DiscreteVal StdinView)) := none
  stdout      : Option (Iris.Excl (DiscreteVal StdoutView)) := none
  stderr      : Option (Iris.Excl (DiscreteVal StderrView)) := none
  fsEntries   : Option (Iris.DFrac × Iris.Agree (DiscreteVal FsView)) := none
  vaSlots     : VaAccount := {}
  sigActions  : Option (Iris.Excl (DiscreteVal (BitVec 32 → SigAction))) := none
  sigAltStack : Option (Iris.Excl (DiscreteVal SigAltStack)) := none
  sigMask     : Option (Iris.Excl (DiscreteVal (BitVec 64))) := none
  sigPending  : Option (Iris.Excl (DiscreteVal (BitVec 64))) := none
  oomMode     : Option (Iris.Agree (DiscreteVal Bool)) := none
  mappedPages : Nat → Option (Iris.Excl Unit) := fun _ => none

namespace LinuxUR

instance : Inhabited LinuxUR := ⟨{}⟩
instance : Iris.COFE LinuxUR := Iris.COFE.ofDiscrete LinuxUR
instance : Iris.OFE.Discrete LinuxUR := ⟨fun h => h⟩
instance (x : LinuxUR) : Iris.OFE.DiscreteE x := ⟨fun h => h⟩

def ValidProp (f : LinuxUR) : Prop :=
  ✓ f.anonMem ∧
  ✓ f.brk ∧
  ✓ f.physBudget ∧
  ✓ f.fds ∧
  ✓ f.fdCredit ∧
  ✓ f.stdin ∧
  ✓ f.stdout ∧
  ✓ f.stderr ∧
  ✓ f.fsEntries ∧
  ✓ f.vaSlots ∧
  ✓ f.sigActions ∧
  ✓ f.sigAltStack ∧
  ✓ f.sigMask ∧
  ✓ f.sigPending ∧
  ✓ f.oomMode ∧
  ✓ f.mappedPages

def coreVal (f : LinuxUR) : LinuxUR where
  anonMem     := Iris.ORA.core f.anonMem
  brk         := Iris.ORA.core f.brk
  physBudget  := Iris.ORA.core f.physBudget
  fds         := Iris.ORA.core f.fds
  fdCredit    := Iris.ORA.core f.fdCredit
  stdin       := Iris.ORA.core f.stdin
  stdout      := Iris.ORA.core f.stdout
  stderr      := Iris.ORA.core f.stderr
  fsEntries   := Iris.ORA.core f.fsEntries
  vaSlots     := Iris.ORA.core f.vaSlots
  sigActions  := Iris.ORA.core f.sigActions
  sigAltStack := Iris.ORA.core f.sigAltStack
  sigMask     := Iris.ORA.core f.sigMask
  sigPending  := Iris.ORA.core f.sigPending
  oomMode     := Iris.ORA.core f.oomMode
  mappedPages := Iris.ORA.core f.mappedPages

def opVal (a b : LinuxUR) : LinuxUR where
  anonMem     := a.anonMem • b.anonMem
  brk         := a.brk • b.brk
  physBudget  := a.physBudget • b.physBudget
  fds         := a.fds • b.fds
  fdCredit    := a.fdCredit • b.fdCredit
  stdin       := a.stdin • b.stdin
  stdout      := a.stdout • b.stdout
  stderr      := a.stderr • b.stderr
  fsEntries   := a.fsEntries • b.fsEntries
  vaSlots     := a.vaSlots • b.vaSlots
  sigActions  := a.sigActions • b.sigActions
  sigAltStack := a.sigAltStack • b.sigAltStack
  sigMask     := a.sigMask • b.sigMask
  sigPending  := a.sigPending • b.sigPending
  oomMode     := a.oomMode • b.oomMode
  mappedPages := a.mappedPages • b.mappedPages

instance : Iris.CMRA LinuxUR :=
  Iris.CMRA.ofDiscreteTotal
    coreVal opVal ValidProp
    (by intro x y z; apply LinuxUR.ext <;> exact Iris.ORA.assoc)
    (by intro x y; apply LinuxUR.ext <;> exact Iris.ORA.comm)
    (by intro x; apply LinuxUR.ext <;> exact Iris.ORA.core_op _)
    (fun x => LinuxUR.ext
      (Iris.ORA.core_idem x.anonMem)
      (Iris.ORA.core_idem x.brk)
      (Iris.ORA.core_idem x.physBudget)
      (Iris.ORA.core_idem x.fds)
      (Iris.ORA.core_idem x.fdCredit)
      (Iris.ORA.core_idem x.stdin)
      (Iris.ORA.core_idem x.stdout)
      (Iris.ORA.core_idem x.stderr)
      (Iris.ORA.core_idem x.fsEntries)
      (Iris.ORA.core_idem x.vaSlots)
      (Iris.ORA.core_idem x.sigActions)
      (Iris.ORA.core_idem x.sigAltStack)
      (Iris.ORA.core_idem x.sigMask)
      (Iris.ORA.core_idem x.sigPending)
      (Iris.ORA.core_idem x.oomMode)
      (Iris.ORA.core_idem x.mappedPages))
    (fun _ _ hv =>
      ⟨Iris.ORA.valid_op_left hv.1,
       Iris.ORA.valid_op_left hv.2.1,
       Iris.ORA.valid_op_left hv.2.2.1,
       Iris.ORA.valid_op_left hv.2.2.2.1,
       Iris.ORA.valid_op_left hv.2.2.2.2.1,
       Iris.ORA.valid_op_left hv.2.2.2.2.2.1,
       Iris.ORA.valid_op_left hv.2.2.2.2.2.2.1,
       Iris.ORA.valid_op_left hv.2.2.2.2.2.2.2.1,
       Iris.ORA.valid_op_left hv.2.2.2.2.2.2.2.2.1,
       Iris.ORA.valid_op_left hv.2.2.2.2.2.2.2.2.2.1,
       Iris.ORA.valid_op_left hv.2.2.2.2.2.2.2.2.2.2.1,
       Iris.ORA.valid_op_left hv.2.2.2.2.2.2.2.2.2.2.2.1,
       Iris.ORA.valid_op_left hv.2.2.2.2.2.2.2.2.2.2.2.2.1,
       Iris.ORA.valid_op_left hv.2.2.2.2.2.2.2.2.2.2.2.2.2.1,
       Iris.ORA.valid_op_left hv.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1,
       Iris.ORA.valid_op_left hv.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2⟩)
    (by
      intro x y
      obtain ⟨z1, hz1⟩ := core_mono_total_linux (x := x.anonMem) (y := (opVal x y).anonMem) ⟨y.anonMem, rfl⟩
      obtain ⟨z2, hz2⟩ := core_mono_total_linux (x := x.brk) (y := (opVal x y).brk) ⟨y.brk, rfl⟩
      obtain ⟨z3, hz3⟩ := core_mono_total_linux (x := x.physBudget) (y := (opVal x y).physBudget) ⟨y.physBudget, rfl⟩
      obtain ⟨z4, hz4⟩ := core_mono_total_linux (x := x.fds) (y := (opVal x y).fds) ⟨y.fds, rfl⟩
      obtain ⟨z5, hz5⟩ := core_mono_total_linux (x := x.fdCredit) (y := (opVal x y).fdCredit) ⟨y.fdCredit, rfl⟩
      obtain ⟨z6, hz6⟩ := core_mono_total_linux (x := x.stdin) (y := (opVal x y).stdin) ⟨y.stdin, rfl⟩
      obtain ⟨z7, hz7⟩ := core_mono_total_linux (x := x.stdout) (y := (opVal x y).stdout) ⟨y.stdout, rfl⟩
      obtain ⟨z8, hz8⟩ := core_mono_total_linux (x := x.stderr) (y := (opVal x y).stderr) ⟨y.stderr, rfl⟩
      obtain ⟨z9, hz9⟩ := core_mono_total_linux (x := x.fsEntries) (y := (opVal x y).fsEntries) ⟨y.fsEntries, rfl⟩
      obtain ⟨z10, hz10⟩ := core_mono_total_linux (x := x.vaSlots) (y := (opVal x y).vaSlots) ⟨y.vaSlots, rfl⟩
      obtain ⟨z11, hz11⟩ := core_mono_total_linux (x := x.sigActions) (y := (opVal x y).sigActions) ⟨y.sigActions, rfl⟩
      obtain ⟨z12, hz12⟩ := core_mono_total_linux (x := x.sigAltStack) (y := (opVal x y).sigAltStack) ⟨y.sigAltStack, rfl⟩
      obtain ⟨z13, hz13⟩ := core_mono_total_linux (x := x.sigMask) (y := (opVal x y).sigMask) ⟨y.sigMask, rfl⟩
      obtain ⟨z14, hz14⟩ := core_mono_total_linux (x := x.sigPending) (y := (opVal x y).sigPending) ⟨y.sigPending, rfl⟩
      obtain ⟨z15, hz15⟩ := core_mono_total_linux (x := x.oomMode) (y := (opVal x y).oomMode) ⟨y.oomMode, rfl⟩
      obtain ⟨z16, hz16⟩ := core_mono_total_linux (x := x.mappedPages) (y := (opVal x y).mappedPages) ⟨y.mappedPages, rfl⟩
      exact ⟨⟨z1, z2, z3, z4, z5, z6, z7, z8, z9, z10, z11, z12, z13, z14, z15, z16⟩,
        LinuxUR.ext hz1 hz2 hz3 hz4 hz5 hz6 hz7 hz8 hz9 hz10 hz11 hz12 hz13 hz14 hz15 hz16⟩)

instance : Iris.ORA.Discrete LinuxUR where
  discrete_valid h := h

instance : Iris.UCMRA LinuxUR := Iris.UORA.ofUCMRAData {
  unit := {}
  unit_valid :=
    ⟨Iris.UORA.unit_valid, Iris.UORA.unit_valid, Iris.UORA.unit_valid, Iris.UORA.unit_valid,
     Iris.UORA.unit_valid, Iris.UORA.unit_valid, Iris.UORA.unit_valid, Iris.UORA.unit_valid,
     Iris.UORA.unit_valid, Iris.UORA.unit_valid, Iris.UORA.unit_valid, Iris.UORA.unit_valid,
     Iris.UORA.unit_valid, Iris.UORA.unit_valid, Iris.UORA.unit_valid, Iris.UORA.unit_valid⟩
  unit_left_id {x} :=
    LinuxUR.ext
      (Iris.UORA.unit_left_id (x := x.anonMem))
      (Iris.UORA.unit_left_id (x := x.brk))
      (Iris.UORA.unit_left_id (x := x.physBudget))
      (Iris.UORA.unit_left_id (x := x.fds))
      (Iris.UORA.unit_left_id (x := x.fdCredit))
      (Iris.UORA.unit_left_id (x := x.stdin))
      (Iris.UORA.unit_left_id (x := x.stdout))
      (Iris.UORA.unit_left_id (x := x.stderr))
      (Iris.UORA.unit_left_id (x := x.fsEntries))
      (Iris.UORA.unit_left_id (x := x.vaSlots))
      (Iris.UORA.unit_left_id (x := x.sigActions))
      (Iris.UORA.unit_left_id (x := x.sigAltStack))
      (Iris.UORA.unit_left_id (x := x.sigMask))
      (Iris.UORA.unit_left_id (x := x.sigPending))
      (Iris.UORA.unit_left_id (x := x.oomMode))
      (Iris.UORA.unit_left_id (x := x.mappedPages))
  pcore_unit := congrArg some (LinuxUR.ext rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl)
}

@[simp] theorem unit_eq : (Iris.UORA.unit : LinuxUR) = {} := rfl
@[simp] theorem empty_op (x : LinuxUR) : ({} : LinuxUR) • x = x := Iris.UORA.unit_left_id
@[simp] theorem op_empty (x : LinuxUR) : x • ({} : LinuxUR) = x :=
  Iris.ORA.comm.trans Iris.UORA.unit_left_id
@[simp] theorem op_anonMem (a b : LinuxUR) : (a • b).anonMem = a.anonMem • b.anonMem := rfl
@[simp] theorem op_brk (a b : LinuxUR) : (a • b).brk = a.brk • b.brk := rfl
@[simp] theorem op_physBudget (a b : LinuxUR) : (a • b).physBudget = a.physBudget • b.physBudget := rfl
@[simp] theorem op_fds (a b : LinuxUR) : (a • b).fds = a.fds • b.fds := rfl
@[simp] theorem op_fdCredit (a b : LinuxUR) : (a • b).fdCredit = a.fdCredit • b.fdCredit := rfl
@[simp] theorem op_stdin (a b : LinuxUR) : (a • b).stdin = a.stdin • b.stdin := rfl
@[simp] theorem op_stdout (a b : LinuxUR) : (a • b).stdout = a.stdout • b.stdout := rfl
@[simp] theorem op_stderr (a b : LinuxUR) : (a • b).stderr = a.stderr • b.stderr := rfl
@[simp] theorem op_fsEntries (a b : LinuxUR) : (a • b).fsEntries = a.fsEntries • b.fsEntries := rfl
@[simp] theorem op_vaSlots (a b : LinuxUR) : (a • b).vaSlots = a.vaSlots • b.vaSlots := rfl
@[simp] theorem op_sigActions (a b : LinuxUR) : (a • b).sigActions = a.sigActions • b.sigActions := rfl
@[simp] theorem op_sigAltStack (a b : LinuxUR) : (a • b).sigAltStack = a.sigAltStack • b.sigAltStack := rfl
@[simp] theorem op_sigMask (a b : LinuxUR) : (a • b).sigMask = a.sigMask • b.sigMask := rfl
@[simp] theorem op_sigPending (a b : LinuxUR) : (a • b).sigPending = a.sigPending • b.sigPending := rfl
@[simp] theorem op_oomMode (a b : LinuxUR) : (a • b).oomMode = a.oomMode • b.oomMode := rfl
@[simp] theorem op_mappedPages (a b : LinuxUR) : (a • b).mappedPages = a.mappedPages • b.mappedPages := rfl

end LinuxUR

/-- Architecture-neutral fragment carrying byte-granular data/code memory plus `LinuxUR` OS state.
    Concrete ISA backends (such as AArch64 `MachineFrag`) embed `LinuxMemFrag` via a UCMRA
    projection/injection pair so every generic `AsmCore.Syscalls` transition is proved once. -/
@[ext]
structure LinuxMemFrag where
  dataMem : BitVec 64 → Option DataCellUR := fun _ => none
  codeMem : BitVec 64 → Option CodeCellUR := fun _ => none
  os      : LinuxUR := {}

namespace LinuxMemFrag

instance : Inhabited LinuxMemFrag := ⟨{}⟩
instance : Iris.COFE LinuxMemFrag := Iris.COFE.ofDiscrete LinuxMemFrag
instance : Iris.OFE.Discrete LinuxMemFrag := ⟨fun h => h⟩
instance (x : LinuxMemFrag) : Iris.OFE.DiscreteE x := ⟨fun h => h⟩

def ValidProp (f : LinuxMemFrag) : Prop :=
  ✓ f.dataMem ∧ ✓ f.codeMem ∧ ✓ f.os

def coreVal (f : LinuxMemFrag) : LinuxMemFrag where
  dataMem := Iris.ORA.core f.dataMem
  codeMem := Iris.ORA.core f.codeMem
  os      := Iris.ORA.core f.os

def opVal (a b : LinuxMemFrag) : LinuxMemFrag where
  dataMem := a.dataMem • b.dataMem
  codeMem := a.codeMem • b.codeMem
  os      := a.os • b.os

instance : Iris.CMRA LinuxMemFrag :=
  Iris.CMRA.ofDiscreteTotal
    coreVal opVal ValidProp
    (by intro x y z; apply LinuxMemFrag.ext <;> exact Iris.ORA.assoc)
    (by intro x y; apply LinuxMemFrag.ext <;> exact Iris.ORA.comm)
    (by intro x; apply LinuxMemFrag.ext <;> exact Iris.ORA.core_op _)
    (fun x => LinuxMemFrag.ext
      (Iris.ORA.core_idem x.dataMem)
      (Iris.ORA.core_idem x.codeMem)
      (Iris.ORA.core_idem x.os))
    (fun _ _ hv =>
      ⟨Iris.ORA.valid_op_left hv.1,
       Iris.ORA.valid_op_left hv.2.1,
       Iris.ORA.valid_op_left hv.2.2⟩)
    (by
      intro x y
      obtain ⟨z1, hz1⟩ := core_mono_total_linux (x := x.dataMem) (y := (opVal x y).dataMem) ⟨y.dataMem, rfl⟩
      obtain ⟨z2, hz2⟩ := core_mono_total_linux (x := x.codeMem) (y := (opVal x y).codeMem) ⟨y.codeMem, rfl⟩
      obtain ⟨z3, hz3⟩ := core_mono_total_linux (x := x.os) (y := (opVal x y).os) ⟨y.os, rfl⟩
      exact ⟨⟨z1, z2, z3⟩, LinuxMemFrag.ext hz1 hz2 hz3⟩)

instance : Iris.ORA.Discrete LinuxMemFrag where
  discrete_valid h := h

instance : Iris.UCMRA LinuxMemFrag := Iris.UORA.ofUCMRAData {
  unit := {}
  unit_valid := ⟨Iris.UORA.unit_valid, Iris.UORA.unit_valid, Iris.UORA.unit_valid⟩
  unit_left_id {x} :=
    LinuxMemFrag.ext
      (Iris.UORA.unit_left_id (x := x.dataMem))
      (Iris.UORA.unit_left_id (x := x.codeMem))
      (Iris.UORA.unit_left_id (x := x.os))
  pcore_unit := congrArg some (LinuxMemFrag.ext rfl rfl rfl)
}

@[simp] theorem unit_eq : (Iris.UORA.unit : LinuxMemFrag) = {} := rfl
@[simp] theorem empty_op (x : LinuxMemFrag) : ({} : LinuxMemFrag) • x = x := Iris.UORA.unit_left_id
@[simp] theorem op_empty (x : LinuxMemFrag) : x • ({} : LinuxMemFrag) = x :=
  Iris.ORA.comm.trans Iris.UORA.unit_left_id
@[simp] theorem op_dataMem (a b : LinuxMemFrag) : (a • b).dataMem = a.dataMem • b.dataMem := rfl
@[simp] theorem op_codeMem (a b : LinuxMemFrag) : (a • b).codeMem = a.codeMem • b.codeMem := rfl
@[simp] theorem op_os (a b : LinuxMemFrag) : (a • b).os = a.os • b.os := rfl

end LinuxMemFrag

/-! ## 4. Shared Fragment Constructors on `LinuxMemFrag` -/

def badAgreeAnon : Iris.Agree (DiscreteVal Bool) :=
  (Iris.toAgree (DiscreteVal.mk false) : Iris.Agree (DiscreteVal Bool)) •
  (Iris.toAgree (DiscreteVal.mk true) : Iris.Agree (DiscreteVal Bool))

/-- Invalid `CoreId` element of `Iris.Agree (DiscreteVal FdEntry)`, used when `fdOwn` is invoked on
    `fd = 0#64` (since `fd = 0` belongs exclusively to `stdinStream`). -/
def badAgreeFd : Iris.Agree (DiscreteVal FdEntry) :=
  Iris.toAgree (DiscreteVal.mk (stdioStdinFd 0)) • Iris.toAgree (DiscreteVal.mk stdioOutFd)

theorem badAgreeFd_not_validN : ¬ ✓{0} badAgreeFd := by
  intro hv
  have heq :
      Iris.OFE.Dist 0
        (Iris.toAgree (DiscreteVal.mk (stdioStdinFd 0)) : Iris.Agree (DiscreteVal FdEntry))
        (Iris.toAgree (DiscreteVal.mk stdioOutFd)) :=
    Iris.Agree.op_invN hv
  have hval : (⟨stdioStdinFd 0⟩ : DiscreteVal FdEntry) = ⟨stdioOutFd⟩ := Iris.toAgree.inj heq
  cases hval

namespace LinuxMemFrag

def fragPtsTo (addr : BitVec 64) (dq : Iris.DFrac) (bs : List (BitVec 8)) : LinuxMemFrag :=
  { dataMem := fun a =>
      if bs.length ≤ 2 ^ 64 then
        if hIdx : (a - addr).toNat < bs.length then
          some (.inr (dq, Iris.toAgree ⟨bs[(a - addr).toNat]'hIdx⟩))
        else
          none
      else
        if a == 0#64 then some (.inr (.discard, badAgreeByte)) else none }

def fragPtsToUninit (addr : BitVec 64) (len : Nat) : LinuxMemFrag :=
  { dataMem := fun a =>
      if len ≤ 2 ^ 64 then
        if (a - addr).toNat < len then
          some (.inl (.excl ⟨.uninit⟩))
        else
          none
      else
        if a == 0#64 then some .invalid else none }

def fragProtNone (addr : BitVec 64) (len : Nat) : LinuxMemFrag :=
  { dataMem := fun a =>
      if len ≤ 2 ^ 64 then
        if (a - addr).toNat < len then
          some (.inl (.excl ⟨.protNone⟩))
        else
          none
      else
        if a == 0#64 then some .invalid else none }

def fragProtNoneZero (addr : BitVec 64) (len : Nat) : LinuxMemFrag :=
  { dataMem := fun a =>
      if len ≤ 2 ^ 64 then
        if (a - addr).toNat < len then
          some (.inl (.excl ⟨.protNoneZero⟩))
        else
          none
      else
        if a == 0#64 then some .invalid else none }

theorem fragProtNoneZero_zero (addr : BitVec 64) :
    fragProtNoneZero addr 0 = {} := by
  apply LinuxMemFrag.ext
  · funext a; simp [fragProtNoneZero]
  · rfl
  · rfl

theorem fragProtNoneZero_add (addr : BitVec 64) {n m : Nat} (hsum : n + m ≤ 2 ^ 64) :
    fragProtNoneZero addr (n + m) =
      fragProtNoneZero addr n • fragProtNoneZero (addr + BitVec.ofNat 64 n) m := by
  apply LinuxMemFrag.ext
  · funext a
    have hiff : (a - (addr + BitVec.ofNat 64 n)).toNat < m ↔
        n ≤ (a - addr).toNat ∧ (a - addr).toNat < n + m := by
      have hsub : a - (addr + BitVec.ofNat 64 n) = (a - addr) - BitVec.ofNat 64 n := by
        bv_omega
      rw [hsub, BitVec.toNat_sub, BitVec.toNat_ofNat]
      have ha_lt : (a - addr).toNat < 2 ^ 64 := (a - addr).isLt
      have hn_lt : n ≤ 2 ^ 64 := by omega
      by_cases hne : n = 2 ^ 64
      · subst hne
        have hm0 : m = 0 := by omega
        subst hm0
        omega
      · have hn_mod : n % 2 ^ 64 = n := Nat.mod_eq_of_lt (by omega)
        rw [hn_mod]
        by_cases hge : n ≤ (a - addr).toNat
        · have hmod : (2 ^ 64 - n + (a - addr).toNat) % 2 ^ 64 = (a - addr).toNat - n := by
            have h1 : 2 ^ 64 - n + (a - addr).toNat = 2 ^ 64 + ((a - addr).toNat - n) := by omega
            rw [h1, Nat.add_mod_left, Nat.mod_eq_of_lt (by omega)]
          rw [hmod]; omega
        · have hmod : (2 ^ 64 - n + (a - addr).toNat) % 2 ^ 64 = 2 ^ 64 - n + (a - addr).toNat :=
            Nat.mod_eq_of_lt (by omega)
          rw [hmod]; omega
    change (fragProtNoneZero addr (n + m)).dataMem a =
      (fragProtNoneZero addr n).dataMem a •
        (fragProtNoneZero (addr + BitVec.ofNat 64 n) m).dataMem a
    by_cases h1 : (a - addr).toNat < n
    · have h2 : ¬ (a - (addr + BitVec.ofNat 64 n)).toNat < m := by rw [hiff]; omega
      have h12 : (a - addr).toNat < n + m := by omega
      simp only [fragProtNoneZero, hsum, show n ≤ 2 ^ 64 by omega,
        show m ≤ 2 ^ 64 by omega, h1, h2, h12, ↓reduceIte]
      rfl
    · by_cases h2 : (a - (addr + BitVec.ofNat 64 n)).toNat < m
      · have h12 : (a - addr).toNat < n + m := by rw [hiff] at h2; omega
        simp only [fragProtNoneZero, hsum, show n ≤ 2 ^ 64 by omega,
          show m ≤ 2 ^ 64 by omega, h1, h2, h12, ↓reduceIte]
        rfl
      · have h12 : ¬ (a - addr).toNat < n + m := by rw [hiff] at h2; omega
        simp only [fragProtNoneZero, hsum, show n ≤ 2 ^ 64 by omega,
          show m ≤ 2 ^ 64 by omega, h1, h2, h12, ↓reduceIte]
        rfl
  · rfl
  · rfl

def fragLazyFree (addr : BitVec 64) (len : Nat) : LinuxMemFrag :=
  { dataMem := fun a =>
      if len ≤ 2 ^ 64 then
        if (a - addr).toNat < len then
          some (.inl (.excl ⟨.lazyFree⟩))
        else
          none
      else
        if a == 0#64 then some .invalid else none }

def fragCodeAt (addr : BitVec 64) (bs : List (BitVec 8)) : LinuxMemFrag :=
  { codeMem := fun a =>
      if bs.length ≤ 2 ^ 64 then
        if hIdx : (a - addr).toNat < bs.length then
          some (Iris.toAgree ⟨bs[(a - addr).toNat]'hIdx⟩)
        else
          none
      else
        if a == 0#64 then some badAgreeByte else none }

def fragAnonRange (addr : BitVec 64) (len : Nat) : LinuxMemFrag :=
  { os := { anonMem := fun a =>
      if len ≤ 2 ^ 64 then
        if (a - addr).toNat < len then
          some (Iris.toAgree (DiscreteVal.mk true))
        else
          none
      else
        if a == 0#64 then some badAgreeAnon else none } }

def fragBrk (brkStart brk : BitVec 64) : LinuxMemFrag :=
  { os := { brk := some (.excl ⟨(brkStart, brk)⟩) } }

def fragBrkUnmapped (lo hi : Nat) : LinuxMemFrag :=
  { os := { vaSlots := { brkWin := some (.excl ⟨(lo, hi)⟩) } } }

def fragPhysMem (bytes : Nat) : LinuxMemFrag :=
  { os := { physBudget := ⟨bytes⟩ } }

def fragVaSlotsAt (g : VaGranularity) (k : Nat) : LinuxMemFrag :=
  { os := { vaSlots := VaAccount.ofPool g { val := k } } }

abbrev fragVaSlots (k : Nat) : LinuxMemFrag := fragVaSlotsAt .gib64 k

def fragVmaTokenAt (g : VaGranularity) (addr : BitVec 64) (size : Nat) : LinuxMemFrag :=
  let tok : VaPool :=
    { tokens := fun a sz => if (size != 0) && (a == addr && sz == size) then 1 else 0 }
  { os := { vaSlots := VaAccount.ofPool g tok } }

abbrev fragVmaToken (addr : BitVec 64) (size : Nat) : LinuxMemFrag := fragVmaTokenAt .gib64 addr size

def fragSigActions (acts : BitVec 32 → SigAction) : LinuxMemFrag :=
  { os := { sigActions := some (.excl ⟨acts⟩) } }

def fragSigAltStack (sas : SigAltStack) : LinuxMemFrag :=
  { os := { sigAltStack := some (.excl ⟨sas⟩) } }

def fragFdOwn (fd : BitVec 64) (dq : Iris.DFrac) (entry : FdEntry) : LinuxMemFrag :=
  { os := { fds := fun k =>
      if fd == 0#64 then
        if k == 0#64 then some (.discard, badAgreeFd) else none
      else
        if k == fd then some (dq, Iris.toAgree ⟨entry⟩) else none } }

def fragFdCredit (k : Nat) : LinuxMemFrag :=
  { os := { fdCredit := ⟨k⟩ } }

def fragStdin (bs : List (BitVec 8)) : LinuxMemFrag :=
  { os := { stdin := some (.excl ⟨.batch bs⟩) } }

def fragStdinInteractive (pos : Nat) (avail : List (BitVec 8)) (queue : List (List (BitVec 8)))
    (kIn kOut kErr : StdioKind) (closed : BitVec 3)
    (allBytes : Option (List (BitVec 8)) := none) : LinuxMemFrag :=
  { os := { stdin := some (.excl ⟨.interactive pos avail queue kIn kOut kErr closed allBytes⟩) } }

def fragStdout (bs : List (BitVec 8)) : LinuxMemFrag :=
  { os := { stdout := some (.excl ⟨.batch bs⟩) } }

def fragStderr (bs : List (BitVec 8)) : LinuxMemFrag :=
  { os := { stderr := some (.excl ⟨.batch bs⟩) } }

def fragChannelTrace (evs : List StdioChannelEvent) : LinuxMemFrag :=
  { os := { stdout := some (.excl ⟨.channel evs⟩), stderr := some (.excl ⟨.inChannel⟩) } }

def fragFsEntries (dq : Iris.DFrac) (entries : FsPath → Option FsEntry) : LinuxMemFrag :=
  { os := { fsEntries := some (dq, Iris.toAgree ⟨.plain entries⟩) } }

def fragFsTree (dq : Iris.DFrac) (tree : FsTree) : LinuxMemFrag :=
  { os := { fsEntries := some (dq, Iris.toAgree ⟨.tree tree⟩) } }

def fragSigMask (mask : BitVec 64) : LinuxMemFrag :=
  { os := { sigMask := some (.excl ⟨mask⟩) } }

def fragSigPending (pend : BitVec 64) : LinuxMemFrag :=
  { os := { sigPending := some (.excl ⟨pend⟩) } }

def fragOomAllowed : LinuxMemFrag :=
  { os := { oomMode := some (Iris.toAgree (DiscreteVal.mk true)) } }

/-- Exclusive VMA-unmap authority for 4 KiB virtual page `p` (`[p * 4096, p * 4096 + 4096)`). -/
def fragMappedPageTok (p : Nat) : LinuxMemFrag :=
  { os := { mappedPages := fun q => if q == p then some (.excl ()) else none } }

/-- Exclusive VMA-unmap authority for contiguous 4 KiB virtual pages `[basePage, basePage + count)`. -/
def fragMappedPageRange (basePage count : Nat) : LinuxMemFrag :=
  { os := { mappedPages := fun q =>
      if basePage ≤ q ∧ q < basePage + count then some (.excl ()) else none } }

theorem fragMappedPageRange_zero (basePage : Nat) :
    fragMappedPageRange basePage 0 = {} := by
  apply LinuxMemFrag.ext <;> first | rfl | (apply LinuxUR.ext <;> first | rfl | (funext q; simp [fragMappedPageRange]))

theorem fragMappedPageRange_one (basePage : Nat) :
    fragMappedPageRange basePage 1 = fragMappedPageTok basePage := by
  apply LinuxMemFrag.ext <;> try rfl
  apply LinuxUR.ext <;> try rfl
  funext q
  simp only [fragMappedPageRange, fragMappedPageTok]
  by_cases hq : q = basePage
  · subst hq; simp
  · have hbeq : (q == basePage) = false := beq_eq_false_iff_ne.mpr hq
    have hnot : ¬ (basePage ≤ q ∧ q < basePage + 1) := by omega
    simp [hbeq, hnot]

theorem fragMappedPageRange_add (basePage a b : Nat) :
    fragMappedPageRange basePage (a + b) =
      fragMappedPageRange basePage a • fragMappedPageRange (basePage + a) b := by
  apply LinuxMemFrag.ext <;> try rfl
  apply LinuxUR.ext <;> try rfl
  funext q
  change (fragMappedPageRange basePage (a + b)).os.mappedPages q =
    (fragMappedPageRange basePage a).os.mappedPages q •
      (fragMappedPageRange (basePage + a) b).os.mappedPages q
  simp only [fragMappedPageRange]
  split <;> split <;> split <;> first | rfl | omega

theorem fragMappedPageRange_succ (basePage count : Nat) :
    fragMappedPageRange basePage (count + 1) =
      fragMappedPageTok basePage • fragMappedPageRange (basePage + 1) count := by
  rw [Nat.add_comm count 1, fragMappedPageRange_add, fragMappedPageRange_one]

theorem fragMappedPageTok_op_self_not_valid (p : Nat) :
    ¬ ✓ (fragMappedPageTok p • fragMappedPageTok p) := by
  intro hv
  have hp := hv.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2 p
  change ✓ ((fragMappedPageTok p).os.mappedPages p • (fragMappedPageTok p).os.mappedPages p) at hp
  simp only [fragMappedPageTok, beq_self_eq_true, ↓reduceIte] at hp
  exact hp

end LinuxMemFrag

/-! ## 4b. Three-Layer Open File Description Well-Formedness (`FsOfdInv`, `FdsRel`) -/

/-- Well-formedness invariant for the three-layer `FsState` (`proc.fds → kernel.ofds`) inside
    separation-logic proofs:
    1. Every open `fd` slot points to an allocated kernel OFD `< kernel.nextOfd`;
    2. Distinct descriptors sharing an `OfdId` can only be readable `.stdio` (`stdin`) duplicates
       (non-`.stdio` descriptors owned via `fdOwn` have unaliased OFDs);
    3. Standard output (`fd 1`) does not alias reserved `stderr` OFD `2`, and `fd 2` does not
       alias reserved `stdout` OFD `1`. -/
def FsOfdInv (fs : FsState) : Prop :=
  (∀ fd slot, fs.proc.fds fd = some slot →
    slot.ofd < fs.kernel.nextOfd ∧ (fs.kernel.ofds slot.ofd).isSome) ∧
  (∀ fd1 fd2 slot1 slot2 ofd,
    fs.proc.fds fd1 = some slot1 → fs.proc.fds fd2 = some slot2 →
    slot1.ofd = slot2.ofd → fs.kernel.ofds slot1.ofd = some ofd →
    fd1 ≠ fd2 → ofd.kind = .stdio ∧ ofd.accMode.canRead = true) ∧
  (∀ slot, fs.proc.fds 1#64 = some slot → slot.ofd ≠ 2) ∧
  (∀ slot, fs.proc.fds 2#64 = some slot → slot.ofd ≠ 1)

/-- Entry agreement between `os.fs.fds fd` and a separation-logic `FdEntry`: exact for all
    non-`.stdio` descriptors, and up to `offset` for `.stdio` (whose canonical shared offset is
    `fs.stdinPos`). -/
def FdsEntryRel (fs : FsState) (fd : BitVec 64) (entry : FdEntry) : Prop :=
  match entry.kind with
  | .stdio => ∃ off', fs.fds fd = some { entry with offset := off' }
  | _ => fs.fds fd = some entry

/-- True when `f : LinuxUR` owns at least one file-descriptor or file-system resource. -/
def LinuxUR.hasFsRes (f : LinuxUR) : Prop :=
  0 < f.fdCredit.val ∨ f.stdin.isSome ∨ f.stdout.isSome ∨ f.stderr.isSome ∨
    f.fsEntries.isSome ∨ ∃ fd, (f.fds fd).isSome

/-- Combined descriptor-table view relation for `LinuxMemRelOom` and `MachineRelPropOomCore`. -/
def FdsRel (fs : FsState) (f : LinuxUR) : Prop :=
  (f.hasFsRes → FsOfdInv fs) ∧
  ∀ fd x, f.fds fd = some x →
    (fd ≠ 0#64 ∧ fd.toNat < FsState.maxOpenFds) ∧ ✓ x.1 ∧
      ∃ entry : FdEntry, x.2 = Iris.toAgree ⟨entry⟩ ∧ FdsEntryRel fs fd entry

theorem fdsEntryRel_eq_of_ne_stdio {fs : FsState} {fd : BitVec 64} {entry : FdEntry}
    (hne : entry.kind ≠ .stdio) (h : FdsEntryRel fs fd entry) :
    fs.fds fd = some entry := by
  unfold FdsEntryRel at h
  cases hk : entry.kind <;> simp [hk] at h hne ⊢ <;> exact h

theorem fdsEntryRel_of_eq {fs : FsState} {fd : BitVec 64} {entry : FdEntry}
    (h : fs.fds fd = some entry) : FdsEntryRel fs fd entry := by
  unfold FdsEntryRel
  cases hk : entry.kind with
  | stdio =>
    refine ⟨entry.offset, ?_⟩
    cases entry; simp_all
  | _ => exact h

theorem linuxUR_hasFsRes_unit : ¬ ({} : LinuxUR).hasFsRes := by
  unfold LinuxUR.hasFsRes
  rintro (h | h | h | h | h | ⟨_, h⟩) <;> simp at h

theorem linuxUR_hasFsRes_op_left {f1 f2 : LinuxUR} (h : f1.hasFsRes) :
    (f1 • f2).hasFsRes := by
  unfold LinuxUR.hasFsRes at h ⊢
  rcases h with h | h | h | h | h | ⟨fd, h⟩
  · exact Or.inl (by change 0 < f1.fdCredit.val + f2.fdCredit.val; omega)
  · refine Or.inr (Or.inl ?_)
    cases h1 : f1.stdin with
    | none => simp [h1] at h
    | some a => cases h2 : f2.stdin <;> simp [Iris.ORA.op, LinuxUR.opVal, h1, h2]
  · refine Or.inr (Or.inr (Or.inl ?_))
    cases h1 : f1.stdout with
    | none => simp [h1] at h
    | some a => cases h2 : f2.stdout <;> simp [Iris.ORA.op, LinuxUR.opVal, h1, h2]
  · refine Or.inr (Or.inr (Or.inr (Or.inl ?_)))
    cases h1 : f1.stderr with
    | none => simp [h1] at h
    | some a => cases h2 : f2.stderr <;> simp [Iris.ORA.op, LinuxUR.opVal, h1, h2]
  · refine Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ?_))))
    cases h1 : f1.fsEntries with
    | none => simp [h1] at h
    | some a => cases h2 : f2.fsEntries <;> simp [Iris.ORA.op, LinuxUR.opVal, h1, h2]
  · refine Or.inr (Or.inr (Or.inr (Or.inr (Or.inr ⟨fd, ?_⟩))))
    cases h1 : f1.fds fd with
    | none => simp [h1] at h
    | some a => cases h2 : f2.fds fd <;> simp [Iris.ORA.op, LinuxUR.opVal, h1, h2]

theorem fdsRel_unit (fs : FsState) : FdsRel fs {} :=
  ⟨fun h => False.elim (linuxUR_hasFsRes_unit h), fun _ _ h => by cases h⟩

theorem fdsRel_mono_left {fs : FsState} {f1 f2 : LinuxUR} (h : FdsRel fs (f1 • f2)) :
    FdsRel fs f1 := by
  refine ⟨fun h1 => h.1 (linuxUR_hasFsRes_op_left h1), fun fd x hx1 => ?_⟩
  cases hx2 : f2.fds fd with
  | none =>
    exact h.2 fd x (by change f1.fds fd • f2.fds fd = some x; rw [hx1, hx2]; rfl)
  | some x2 =>
    obtain ⟨hne, hdq, entry, hag, hget⟩ :=
      h.2 fd (x • x2) (by change f1.fds fd • f2.fds fd = some (x • x2); rw [hx1, hx2]; rfl)
    exact ⟨hne, Iris.ORA.valid_op_left hdq, entry, agree_eq_of_op_eq_toAgree hag, hget⟩

theorem fsOfdInv_empty : FsOfdInv ({} : FsState) :=
  ⟨fun _ _ h => (by cases h), fun _ _ _ _ _ h => (by cases h),
   fun _ h => (by cases h), fun _ h => (by cases h)⟩

theorem fsOfdInv_ofTree (t : FsTree) : FsOfdInv (FsState.ofTree t) :=
  ⟨fun _ _ h => (by cases h), fun _ _ _ _ _ h => (by cases h),
   fun _ h => (by cases h), fun _ h => (by cases h)⟩

theorem fsOfdInv_setTree {fs : FsState} (h : FsOfdInv fs) (t : FsTree) :
    FsOfdInv (fs.setTree t) := h

theorem fsOfdInv_setUmask {fs : FsState} (h : FsOfdInv fs) (m : BitVec 16) :
    FsOfdInv (fs.setUmask m) := h

theorem fsOfdInv_setCwd {fs : FsState} (h : FsOfdInv fs) (ino : InodeId) :
    FsOfdInv (fs.setCwd ino) := h

theorem fsOfdInv_setStdioClosed {fs : FsState} (h : FsOfdInv fs) (m : BitVec 3) :
    FsOfdInv (fs.setStdioClosed m) := h

theorem fsOfdInv_closeStdio {fs : FsState} (h : FsOfdInv fs) (fd : BitVec 64) :
    FsOfdInv (fs.closeStdio fd) := by
  unfold FsState.closeStdio ProcFsState.closeStdio
  split <;> exact h

theorem fsOfdInv_setStdinState {fs : FsState} (h : FsOfdInv fs) (s : List (BitVec 8))
    (q : List (List (BitVec 8))) (p : Nat) :
    FsOfdInv (fs.setStdinState s q p) := h

theorem fsOfdInv_setStdinPos {fs : FsState} (h : FsOfdInv fs) (p : Nat) :
    FsOfdInv (fs.setStdinPos p) := h

theorem fsOfdInv_setStdinQueue {fs : FsState} (h : FsOfdInv fs) (q : List (List (BitVec 8))) :
    FsOfdInv (fs.setStdinQueue q) := h

theorem fsOfdInv_setStdin {fs : FsState} (h : FsOfdInv fs) (s : List (BitVec 8)) :
    FsOfdInv (fs.setStdin s) := h

theorem fsOfdInv_invalidateDirSnapshots {fs : FsState} (h : FsOfdInv fs) (dirIno : InodeId) :
    FsOfdInv (fs.invalidateDirSnapshots dirIno) := by
  rcases h with ⟨hb, hun, h1, h2⟩
  refine ⟨fun fd slot hs => ?_, fun fd1 fd2 s1 s2 ofd hs1 hs2 heq hofd hne => ?_, h1, h2⟩
  · obtain ⟨hlt, hsome⟩ := hb fd slot hs
    refine ⟨hlt, ?_⟩
    dsimp only [FsState.invalidateDirSnapshots]
    cases ho : fs.kernel.ofds slot.ofd with
    | none => simp [ho] at hsome
    | some o => simp; split <;> rfl
  · dsimp only [FsState.invalidateDirSnapshots] at hofd
    cases ho : fs.kernel.ofds s1.ofd with
    | none => simp [ho] at hofd
    | some o =>
      simp only [ho] at hofd
      split at hofd
      · injection hofd with hofd'; subst hofd'
        exact hun fd1 fd2 s1 s2 o hs1 hs2 heq ho hne
      · injection hofd with hofd'; subst hofd'
        exact hun fd1 fd2 s1 s2 o hs1 hs2 heq ho hne

theorem fsOfdInv_removeEpollTarget {fs : FsState} (h : FsOfdInv fs) (targetFd : BitVec 64) :
    FsOfdInv (fs.removeEpollTarget targetFd) := by
  rcases h with ⟨hb, hun, h1, h2⟩
  refine ⟨fun fd slot hs => ?_, fun fd1 fd2 s1 s2 ofd hs1 hs2 heq hofd hne => ?_, h1, h2⟩
  · obtain ⟨hlt, hsome⟩ := hb fd slot hs
    refine ⟨hlt, ?_⟩
    dsimp only [FsState.removeEpollTarget]
    cases ho : fs.kernel.ofds slot.ofd with
    | none => simp [ho] at hsome
    | some o => simp; cases o.kind <;> rfl
  · dsimp only [FsState.removeEpollTarget] at hofd
    cases ho : fs.kernel.ofds s1.ofd with
    | none => simp [ho] at hofd
    | some o =>
      simp only [ho] at hofd
      cases hk : o.kind with
      | epoll ep =>
        simp [hk] at hofd
        have hst := hun fd1 fd2 s1 s2 o hs1 hs2 heq ho hne
        rw [hk] at hst; cases hst.1
      | _ =>
        simp [hk] at hofd
        subst hofd
        exact hun fd1 fd2 s1 s2 o hs1 hs2 heq ho hne

theorem fs_fds_eq_none_iff {fs : FsState} (h : FsOfdInv fs) (fd : BitVec 64) :
    fs.fds fd = none ↔ fs.proc.fds fd = none := by
  unfold FsState.fds
  cases hs : fs.proc.fds fd with
  | none => simp
  | some slot =>
    obtain ⟨_, hsome⟩ := h.1 fd slot hs
    cases ho : fs.kernel.ofds slot.ofd with
    | none => simp [ho] at hsome
    | some ofd => simp [ho]

@[simp] theorem fs_fds_setFd_self (fs : FsState) (fd : BitVec 64) (e : Option FdEntry) :
    (fs.setFd fd e).fds fd = e := by
  cases e with
  | none => simp [FsState.setFd, FsState.closeFd, FsState.fds, ProcFsState.setSlot]
  | some d =>
    unfold FsState.setFd
    cases hs : fs.proc.fds fd with
    | none =>
      simp [FsState.openNewFd, KernelFsState.allocOfd, FsState.fds, ProcFsState.setSlot,
        FdEntry.ofSlotOfd, FdEntry.toOfd]
    | some slot =>
      simp [KernelFsState.setOfd, FsState.fds, ProcFsState.setSlot,
        FdEntry.ofSlotOfd, FdEntry.toOfd]

theorem fs_fds_setFd_none_ne (fs : FsState) {fd k : BitVec 64} (hne : k ≠ fd) :
    (fs.setFd fd none).fds k = fs.fds k := by
  simp only [FsState.setFd, FsState.closeFd, FsState.fds, ProcFsState.setSlot,
    beq_eq_false_iff_ne.mpr hne, Bool.false_eq_true, ↓reduceIte]

theorem fs_fds_setFd_of_none_ne {fs : FsState} (h : FsOfdInv fs) {fd k : BitVec 64}
    (hnone : fs.fds fd = none) (hne : k ≠ fd) (d : FdEntry) :
    (fs.setFd fd (some d)).fds k = fs.fds k := by
  have hpnone : fs.proc.fds fd = none := (fs_fds_eq_none_iff h fd).mp hnone
  simp only [FsState.setFd, hpnone, FsState.openNewFd, KernelFsState.allocOfd, FsState.fds,
    ProcFsState.setSlot, beq_eq_false_iff_ne.mpr hne, Bool.false_eq_true, ↓reduceIte]
  cases hk : fs.proc.fds k with
  | none => rfl
  | some slot =>
    have hlt : slot.ofd < fs.kernel.nextOfd := (h.1 k slot hk).1
    have hneId : (slot.ofd == fs.kernel.nextOfd) = false :=
      beq_eq_false_iff_ne.mpr (Nat.ne_of_lt hlt)
    simp only [Option.bind_some, hneId, Bool.false_eq_true, ↓reduceIte]

theorem fs_fds_setFd_ne_of_unaliased {fs : FsState} (h : FsOfdInv fs) {fd k : BitVec 64}
    (hne : k ≠ fd) (d : FdEntry)
    (hun : fs.fds fd = none ∨
      (∃ e, fs.fds fd = some e ∧ ¬ (e.kind = .stdio ∧ e.accMode.canRead = true)) ∨
      (∃ ek, fs.fds k = some ek ∧ ¬ (ek.kind = .stdio ∧ ek.accMode.canRead = true))) :
    (fs.setFd fd (some d)).fds k = fs.fds k := by
  rcases hun with hnone | ⟨e, hfd, hns⟩ | ⟨ek, hk_eq, hns⟩
  · exact fs_fds_setFd_of_none_ne h hnone hne d
  · cases hs : fs.proc.fds fd with
    | none => exact fs_fds_setFd_of_none_ne h (by simp [FsState.fds, hs]) hne d
    | some slot =>
      simp only [FsState.setFd, hs, KernelFsState.setOfd, FsState.fds, ProcFsState.setSlot,
        beq_eq_false_iff_ne.mpr hne, Bool.false_eq_true, ↓reduceIte]
      cases hsk : fs.proc.fds k with
      | none => rfl
      | some slotk =>
        by_cases hoid : slotk.ofd = slot.ofd
        · unfold FsState.fds at hfd; rw [hs] at hfd
          cases ho : fs.kernel.ofds slot.ofd with
          | none => simp [ho] at hfd
          | some ofd =>
            simp only [ho, Option.bind_some, Option.map_some, Option.some.injEq] at hfd
            have hst := h.2.1 fd k slot slotk ofd hs hsk hoid.symm ho hne.symm
            exact False.elim (hns (by rw [← hfd]; exact hst))
        · simp only [Option.bind_some, beq_eq_false_iff_ne.mpr hoid, Bool.false_eq_true, ↓reduceIte]
  · cases hs : fs.proc.fds fd with
    | none => exact fs_fds_setFd_of_none_ne h (by simp [FsState.fds, hs]) hne d
    | some slot =>
      simp only [FsState.setFd, hs, KernelFsState.setOfd, FsState.fds, ProcFsState.setSlot,
        beq_eq_false_iff_ne.mpr hne, Bool.false_eq_true, ↓reduceIte]
      cases hsk : fs.proc.fds k with
      | none => rfl
      | some slotk =>
        by_cases hoid : slotk.ofd = slot.ofd
        · unfold FsState.fds at hk_eq; rw [hsk] at hk_eq
          cases ho : fs.kernel.ofds slotk.ofd with
          | none => simp [ho] at hk_eq
          | some ofd =>
            simp only [ho, Option.bind_some, Option.map_some, Option.some.injEq] at hk_eq
            have hst := h.2.1 k fd slotk slot ofd hsk hs hoid ho hne
            exact False.elim (hns (by rw [← hk_eq]; exact hst))
        · simp only [Option.bind_some, beq_eq_false_iff_ne.mpr hoid, Bool.false_eq_true, ↓reduceIte]

theorem fs_fds_setFd_stdio_read_entryRel {fs : FsState} (h : FsOfdInv fs) {fd k : BitVec 64}
    {e d ek : FdEntry} (hne : k ≠ fd) (hfd : fs.fds fd = some e)
    (hd_eq : d = { e with offset := d.offset, cloexec := d.cloexec })
    (hk_rel : FdsEntryRel fs k ek) :
    FdsEntryRel (fs.setFd fd (some d)) k ek := by
  by_cases hks : ek.kind = .stdio
  · unfold FdsEntryRel at hk_rel ⊢
    rw [hks] at hk_rel ⊢
    obtain ⟨off', hk_eq⟩ := hk_rel
    cases hs : fs.proc.fds fd with
    | none => simp [FsState.fds, hs] at hfd
    | some slot =>
      unfold FsState.fds at hk_eq hfd
      rw [hs] at hfd
      cases hsk : fs.proc.fds k with
      | none => simp [hsk] at hk_eq
      | some slotk =>
        rw [hsk] at hk_eq
        cases ho : fs.kernel.ofds slot.ofd with
        | none => simp [ho] at hfd
        | some ofd =>
          simp only [ho, Option.bind_some, Option.map_some, Option.some.injEq] at hfd
          by_cases hoid : slotk.ofd = slot.ofd
          · simp only [hoid, ho, Option.bind_some, Option.map_some, Option.some.injEq] at hk_eq
            refine ⟨d.offset, ?_⟩
            simp only [FsState.setFd, hs, KernelFsState.setOfd, FsState.fds, ProcFsState.setSlot,
              beq_eq_false_iff_ne.mpr hne, Bool.false_eq_true, ↓reduceIte, hsk, hoid,
              beq_self_eq_true, Option.bind_some, Option.map_some, Option.some.injEq]
            cases ek; cases e; cases d; cases ofd; cases slot; cases slotk
            simp_all [FdEntry.ofSlotOfd, FdEntry.toOfd]
          · refine ⟨off', ?_⟩
            simp only [FsState.setFd, hs, KernelFsState.setOfd, FsState.fds, ProcFsState.setSlot,
              beq_eq_false_iff_ne.mpr hne, Bool.false_eq_true, ↓reduceIte, hsk,
              Option.bind_some, beq_eq_false_iff_ne.mpr hoid]
            simpa only [Option.bind_some] using hk_eq
  · have hk_eq := fdsEntryRel_eq_of_ne_stdio hks hk_rel
    have heq := fs_fds_setFd_ne_of_unaliased h hne d (Or.inr (Or.inr ⟨ek, hk_eq, fun hc => hks hc.1⟩))
    exact fdsEntryRel_of_eq (heq.trans hk_eq)

theorem fsOfdInv_setFd_none {fs : FsState} (h : FsOfdInv fs) (fd : BitVec 64) :
    FsOfdInv (fs.setFd fd none) := by
  rcases h with ⟨hb, hun, h1, h2⟩
  refine ⟨fun k s hs => ?_, fun f1 f2 s1 s2 o hs1 hs2 heq ho hne => ?_, fun s hs => ?_, fun s hs => ?_⟩
  · simp only [FsState.setFd, FsState.closeFd, ProcFsState.setSlot] at hs
    split at hs
    · cases hs
    · exact hb k s hs
  · simp only [FsState.setFd, FsState.closeFd, ProcFsState.setSlot] at hs1 hs2
    split at hs1
    · cases hs1
    · split at hs2
      · cases hs2
      · exact hun f1 f2 s1 s2 o hs1 hs2 heq ho hne
  · simp only [FsState.setFd, FsState.closeFd, ProcFsState.setSlot] at hs
    split at hs
    · cases hs
    · exact h1 s hs
  · simp only [FsState.setFd, FsState.closeFd, ProcFsState.setSlot] at hs
    split at hs
    · cases hs
    · exact h2 s hs

theorem fsOfdInv_setFd_of_none {fs : FsState} (h : FsOfdInv fs) {fd : BitVec 64}
    (hnone : fs.fds fd = none) (d : FdEntry)
    (h1_ok : fd = 1#64 → fs.kernel.nextOfd ≠ 2)
    (h2_ok : fd = 2#64 → fs.kernel.nextOfd ≠ 1) :
    FsOfdInv (fs.setFd fd (some d)) := by
  have hpnone : fs.proc.fds fd = none := (fs_fds_eq_none_iff h fd).mp hnone
  rcases h with ⟨hb, hun, h1, h2⟩
  simp only [FsState.setFd, hpnone, FsState.openNewFd, KernelFsState.allocOfd, ProcFsState.setSlot]
  refine ⟨fun k s hs => ?_, fun f1 f2 s1 s2 o hs1 hs2 heq ho hne => ?_, fun s hs => ?_, fun s hs => ?_⟩
  · dsimp only at hs ⊢
    by_cases hkf : k = fd
    · subst hkf; simp at hs; cases hs; exact ⟨Nat.lt_succ_self _, by simp⟩
    · simp [beq_eq_false_iff_ne.mpr hkf] at hs
      obtain ⟨hlt, hsome⟩ := hb k s hs
      refine ⟨Nat.lt_succ_of_lt hlt, ?_⟩
      simp [beq_eq_false_iff_ne.mpr (Nat.ne_of_lt hlt), hsome]
  · dsimp only at hs1 hs2 ho
    by_cases hf1 : f1 = fd
    · subst hf1; simp at hs1; cases hs1
      have hf2 : f2 ≠ f1 := hne.symm
      simp [beq_eq_false_iff_ne.mpr hf2] at hs2
      have hlt := (hb f2 s2 hs2).1
      exact False.elim (Nat.ne_of_lt hlt heq.symm)
    · simp [beq_eq_false_iff_ne.mpr hf1] at hs1
      by_cases hf2 : f2 = fd
      · subst hf2; simp at hs2; cases hs2
        have hlt := (hb f1 s1 hs1).1
        exact False.elim (Nat.ne_of_lt hlt heq)
      · simp [beq_eq_false_iff_ne.mpr hf2] at hs2
        have hlt := (hb f1 s1 hs1).1
        simp [beq_eq_false_iff_ne.mpr (Nat.ne_of_lt hlt)] at ho
        exact hun f1 f2 s1 s2 o hs1 hs2 heq ho hne
  · dsimp only at hs
    by_cases hf1 : 1#64 = fd
    · simp [hf1] at hs; cases hs; exact h1_ok hf1.symm
    · simp [beq_eq_false_iff_ne.mpr hf1] at hs; exact h1 s hs
  · dsimp only at hs
    by_cases hf2 : 2#64 = fd
    · simp [hf2] at hs; cases hs; exact h2_ok hf2.symm
    · simp [beq_eq_false_iff_ne.mpr hf2] at hs; exact h2 s hs

theorem fsOfdInv_setFd_existing {fs : FsState} (h : FsOfdInv fs) {fd : BitVec 64}
    {e : FdEntry} (hfd : fs.fds fd = some e) (d : FdEntry)
    (hkeep : (e.kind = .stdio ∧ e.accMode.canRead = true) →
      d.kind = .stdio ∧ d.accMode.canRead = true) :
    FsOfdInv (fs.setFd fd (some d)) := by
  cases hs : fs.proc.fds fd with
  | none => simp [FsState.fds, hs] at hfd
  | some slot =>
    rcases h with ⟨hb, hun, h1, h2⟩
    have hslot_lt := (hb fd slot hs).1
    unfold FsState.fds at hfd; rw [hs] at hfd
    cases ho0 : fs.kernel.ofds slot.ofd with
    | none => simp [ho0] at hfd
    | some ofd0 =>
      simp [ho0, FdEntry.ofSlotOfd] at hfd
      simp only [FsState.setFd, hs, KernelFsState.setOfd, ProcFsState.setSlot]
      refine ⟨fun k s hsk => ?_, fun f1 f2 s1 s2 o hs1 hs2 heq ho hne => ?_, fun s hsk => ?_, fun s hsk => ?_⟩
      · dsimp only at hsk ⊢
        by_cases hkf : k = fd
        · subst hkf; simp at hsk; cases hsk; exact ⟨hslot_lt, by simp⟩
        · simp [beq_eq_false_iff_ne.mpr hkf] at hsk
          obtain ⟨hlt, hsome⟩ := hb k s hsk
          refine ⟨hlt, ?_⟩
          by_cases hoid : s.ofd = slot.ofd
          · simp [hoid]
          · simp [beq_eq_false_iff_ne.mpr hoid, hsome]
      · dsimp only at hs1 hs2 ho
        have getOrig : ∀ k s, (if k == fd then some { slot with cloexec := d.cloexec } else fs.proc.fds k) = some s →
            ∃ s0, fs.proc.fds k = some s0 ∧ s0.ofd = s.ofd := by
          intro k s hks
          by_cases hkf : k = fd
          · subst hkf; simp at hks; cases hks; exact ⟨slot, hs, rfl⟩
          · simp [beq_eq_false_iff_ne.mpr hkf] at hks; exact ⟨s, hks, rfl⟩
        obtain ⟨s1', hs1', heq1⟩ := getOrig f1 s1 hs1
        obtain ⟨s2', hs2', heq2⟩ := getOrig f2 s2 hs2
        by_cases hoid : s1.ofd = slot.ofd
        · simp [hoid] at ho; cases ho
          have hst := hun f1 f2 s1' s2' ofd0 hs1' hs2' (by rw [heq1, heq2]; exact heq) (by rw [heq1, hoid]; exact ho0) hne
          have he_st : e.kind = .stdio ∧ e.accMode.canRead = true := by rw [← hfd]; exact hst
          exact hkeep he_st
        · simp [beq_eq_false_iff_ne.mpr hoid] at ho
          exact hun f1 f2 s1' s2' o hs1' hs2' (by rw [heq1, heq2]; exact heq) (by rw [heq1]; exact ho) hne
      · dsimp only at hsk
        by_cases hf1 : 1#64 = fd
        · simp [hf1] at hsk; cases hsk; exact h1 slot (hf1 ▸ hs)
        · simp [beq_eq_false_iff_ne.mpr hf1] at hsk; exact h1 s hsk
      · dsimp only at hsk
        by_cases hf2 : 2#64 = fd
        · simp [hf2] at hsk; cases hsk; exact h2 slot (hf2 ▸ hs)
        · simp [beq_eq_false_iff_ne.mpr hf2] at hsk; exact h2 s hsk

theorem fsOfdInv_setFdCloexec {fs : FsState} (h : FsOfdInv fs) (fd : BitVec 64) (c : Bool) :
    FsOfdInv (fs.setFdCloexec fd c) := by
  unfold FsState.setFdCloexec
  cases hs : fs.proc.fds fd with
  | none => exact h
  | some slot =>
    rcases h with ⟨hb, hun, h1, h2⟩
    have getOrig : ∀ k s, (fs.proc.setSlot fd (some { slot with cloexec := c })).fds k = some s →
        ∃ s0, fs.proc.fds k = some s0 ∧ s0.ofd = s.ofd := by
      intro k s hks
      simp only [ProcFsState.setSlot] at hks
      by_cases hkf : k = fd
      · subst hkf; simp at hks; cases hks; exact ⟨slot, hs, rfl⟩
      · simp [beq_eq_false_iff_ne.mpr hkf] at hks; exact ⟨s, hks, rfl⟩
    refine ⟨fun k s hks => ?_, fun f1 f2 s1 s2 o hs1 hs2 heq ho hne => ?_, fun s hks => ?_, fun s hks => ?_⟩
    · obtain ⟨s0, hs0, heq⟩ := getOrig k s hks
      rw [← heq]; exact hb k s0 hs0
    · obtain ⟨s1', hs1', heq1⟩ := getOrig f1 s1 hs1
      obtain ⟨s2', hs2', heq2⟩ := getOrig f2 s2 hs2
      exact hun f1 f2 s1' s2' o hs1' hs2' (by rw [heq1, heq2]; exact heq) (by rw [heq1]; exact ho) hne
    · obtain ⟨s0, hs0, heq⟩ := getOrig 1#64 s hks
      rw [← heq]; exact h1 s0 hs0
    · obtain ⟨s0, hs0, heq⟩ := getOrig 2#64 s hks
      rw [← heq]; exact h2 s0 hs0

theorem fs_fds_setFdCloexec (fs : FsState) (fd k : BitVec 64) (c : Bool) :
    (fs.setFdCloexec fd c).fds k =
      if k == fd then (fs.fds fd).map (fun e => { e with cloexec := c }) else fs.fds k := by
  unfold FsState.setFdCloexec
  cases hs : fs.proc.fds fd with
  | none =>
    by_cases hkf : k = fd
    · subst hkf; simp [FsState.fds, hs]
    · simp [beq_eq_false_iff_ne.mpr hkf]
  | some slot =>
    by_cases hkf : k = fd
    · subst hkf
      simp only [beq_self_eq_true, ↓reduceIte, FsState.fds, ProcFsState.setSlot, hs,
        Option.bind_some]
      cases fs.kernel.ofds slot.ofd with
      | none => rfl
      | some o => rfl
    · simp only [FsState.fds, ProcFsState.setSlot, beq_eq_false_iff_ne.mpr hkf,
        Bool.false_eq_true, ↓reduceIte]

theorem fsOfdInv_dupSlot_stdio_read {fs : FsState} (h : FsOfdInv fs) {srcFd newFd : BitVec 64}
    {slot : FdSlot} {ofd : OpenFileDesc} (hsrc : fs.proc.fds srcFd = some slot)
    (hofd : fs.kernel.ofds slot.ofd = some ofd) (hkind : ofd.kind = .stdio)
    (hrd : ofd.accMode.canRead = true) (hne1 : newFd ≠ 1#64) (hne2 : newFd ≠ 2#64) (c : Bool) :
    FsOfdInv (fs.dupSlot newFd slot.ofd c) := by
  rcases h with ⟨hb, hun, h1, h2⟩
  refine ⟨fun k s hks => ?_, fun f1 f2 s1 s2 o hs1 hs2 heq ho hne => ?_, fun s hks => ?_, fun s hks => ?_⟩
  · simp only [FsState.dupSlot, ProcFsState.setSlot] at hks
    by_cases hkn : k = newFd
    · subst hkn; simp at hks; cases hks; exact hb srcFd slot hsrc
    · simp [beq_eq_false_iff_ne.mpr hkn] at hks; exact hb k s hks
  · simp only [FsState.dupSlot, ProcFsState.setSlot] at hs1 hs2
    by_cases hf1 : f1 = newFd
    · subst hf1; simp at hs1; cases hs1
      change fs.kernel.ofds slot.ofd = some o at ho
      rw [hofd] at ho; cases ho; exact ⟨hkind, hrd⟩
    · simp [beq_eq_false_iff_ne.mpr hf1] at hs1
      by_cases hf2 : f2 = newFd
      · subst hf2; simp at hs2; cases hs2
        change fs.kernel.ofds s1.ofd = some o at ho
        rw [heq, hofd] at ho; cases ho; exact ⟨hkind, hrd⟩
      · simp [beq_eq_false_iff_ne.mpr hf2] at hs2
        exact hun f1 f2 s1 s2 o hs1 hs2 heq ho hne
  · simp only [FsState.dupSlot, ProcFsState.setSlot, beq_eq_false_iff_ne.mpr hne1.symm,
      Bool.false_eq_true, ↓reduceIte] at hks
    exact h1 s hks
  · simp only [FsState.dupSlot, ProcFsState.setSlot, beq_eq_false_iff_ne.mpr hne2.symm,
      Bool.false_eq_true, ↓reduceIte] at hks
    exact h2 s hks

theorem fs_fds_dupSlot {fs : FsState} {newFd k : BitVec 64} {ofdId : OfdId} {ofd : OpenFileDesc}
    (hofd : fs.kernel.ofds ofdId = some ofd) (c : Bool) :
    (fs.dupSlot newFd ofdId c).fds k =
      if k == newFd then some (FdEntry.ofSlotOfd { ofd := ofdId, cloexec := c } ofd)
      else fs.fds k := by
  by_cases hkn : k = newFd
  · subst hkn
    simp [FsState.dupSlot, FsState.fds, ProcFsState.setSlot, hofd]
  · simp only [FsState.dupSlot, FsState.fds, ProcFsState.setSlot, beq_eq_false_iff_ne.mpr hkn,
      Bool.false_eq_true, ↓reduceIte]

theorem fs_lookupFdSlot_eq_ok_of_fds {fs : FsState} {rawFd : BitVec 32} {desc : FdEntry}
    (hslt : rawFd.slt 0#32 = false) (hfds : fs.fds (rawFd.zeroExtend 64) = some desc) :
    ∃ slot ofd, fs.lookupFdSlot rawFd = .ok (rawFd.zeroExtend 64, slot, ofd) ∧
      fs.proc.fds (rawFd.zeroExtend 64) = some slot ∧
      fs.kernel.ofds slot.ofd = some ofd ∧
      FdEntry.ofSlotOfd slot ofd = desc := by
  unfold FsState.fds at hfds
  cases hs : fs.proc.fds (rawFd.zeroExtend 64) with
  | none => simp [hs] at hfds
  | some slot =>
    rw [hs] at hfds
    cases ho : fs.kernel.ofds slot.ofd with
    | none => simp [ho] at hfds
    | some ofd =>
      simp only [ho, Option.bind_some, Option.map_some, Option.some.injEq] at hfds
      exact ⟨slot, ofd, by simp [FsState.lookupFdSlot, hslt, hs, ho], rfl, ho, hfds⟩

theorem fs_stdioOutputStream_one {fs : FsState} (h : FsOfdInv fs) {slot : FdSlot}
    (hcl : fs.isStdioClosed 1#64 = false) (hs : fs.proc.fds 1#64 = some slot) :
    fs.stdioOutputStream? 1#64 slot = some .stdout := by
  unfold FsState.stdioOutputStream?
  by_cases h1 : slot.ofd = 1
  · simp [h1]
  · have hne2 : slot.ofd ≠ 2 := h.2.2.1 slot hs
    simp [beq_eq_false_iff_ne.mpr h1, beq_eq_false_iff_ne.mpr hne2, hcl, OutputStream.ofFd]

theorem fs_stdioOutputStream_two {fs : FsState} (h : FsOfdInv fs) {slot : FdSlot}
    (hcl : fs.isStdioClosed 2#64 = false) (hs : fs.proc.fds 2#64 = some slot) :
    fs.stdioOutputStream? 2#64 slot = some .stderr := by
  unfold FsState.stdioOutputStream?
  have hne1 : slot.ofd ≠ 1 := h.2.2.2 slot hs
  by_cases h2 : slot.ofd = 2
  · simp [h2]
  · simp [beq_eq_false_iff_ne.mpr hne1, beq_eq_false_iff_ne.mpr h2, hcl, OutputStream.ofFd]

/-! ## 5. Architecture-Neutral View Relation (`LinuxMemRel`) -/

/-- View predicate for `LinuxUR.stdin`, enforcing mutual exclusion between `.batch` `stdin` and
    `.channel` `stdout`. -/
def StdinViewRel (os : LinuxOsState) (stdoutSlot : Option (Iris.Excl (DiscreteVal StdoutView))) :
    StdinView → Prop
  | .batch rem =>
    (∀ evs, stdoutSlot ≠ some (.excl ⟨.channel evs⟩)) ∧
    os.fs.stdioClosed = 0#3 ∧
    ∃ pos : Nat,
      os.fs.fds 0#64 = some (stdioStdinFd pos) ∧
      os.fs.stdinPos = pos ∧
      os.fs.stdinQueue = [] ∧
      os.fs.stdin.drop pos = rem
  | .interactive pos avail queue kIn kOut kErr closed allBytes =>
    os.fs.stdinKind = kIn ∧
    os.fs.stdoutKind = kOut ∧
    os.fs.stderrKind = kErr ∧
    os.fs.stdioClosed = closed ∧
    (os.fs.isStdioClosed 0#64 = false →
      ∃ off0 : Nat, off0 ≤ allBytes.elim pos List.length ∧ os.fs.fds 0#64 = some (stdioStdinFd off0)) ∧
    (os.fs.isStdioClosed 0#64 = true → os.fs.fds 0#64 = none) ∧
    (os.fs.isStdioClosed 1#64 = false →
      ∃ d : FdEntry, os.fs.fds 1#64 = some d ∧ d.kind = .stdio ∧ d.accMode.canWrite = true) ∧
    (os.fs.isStdioClosed 1#64 = true → os.fs.fds 1#64 = none) ∧
    (os.fs.isStdioClosed 2#64 = false →
      ∃ d : FdEntry, os.fs.fds 2#64 = some d ∧ d.kind = .stdio ∧ d.accMode.canWrite = true) ∧
    (os.fs.isStdioClosed 2#64 = true → os.fs.fds 2#64 = none) ∧
    os.fs.stdinPos = pos ∧
    pos ≤ os.fs.stdin.length ∧
    os.fs.stdin.drop pos = avail ∧
    os.fs.stdinQueue = queue ∧
    (∀ bs, allBytes = some bs → os.fs.allStdin = bs)

/-- View predicate for `LinuxUR.stdout`, enforcing mutual exclusion between `.channel` `stdout` and
    `.batch` `stderr`. -/
def StdoutViewRel (os : LinuxOsState) (stderrSlot : Option (Iris.Excl (DiscreteVal StderrView))) :
    StdoutView → Prop
  | .batch bs =>
    os.fs.isStdioClosed 1#64 = false ∧
    (∃ d : FdEntry, os.fs.fds 1#64 = some d ∧ d.kind = .stdio ∧ d.accMode.canWrite = true) ∧
    AsmCore.Process.ProcessOutcome.traceStreamBytes .stdout os.trace = bs
  | .channel evs =>
    (∀ bs, stderrSlot ≠ some (.excl ⟨.batch bs⟩)) ∧
    stdioChannelTrace os.trace = evs

/-- View predicate for `LinuxUR.stderr`. -/
def StderrViewRel (os : LinuxOsState) : StderrView → Prop
  | .batch bs =>
    os.fs.isStdioClosed 2#64 = false ∧
    (∃ d : FdEntry, os.fs.fds 2#64 = some d ∧ d.kind = .stdio ∧ d.accMode.canWrite = true) ∧
    AsmCore.Process.ProcessOutcome.traceStreamBytes .stderr os.trace = bs
  | .inChannel => True

/-- View predicate for `LinuxUR.fsEntries` (`FsView`), also pinning default process `fs_struct`
    working directory and umask (`cwd = rootInodeId`, `umask = 0o022`). -/
def FsViewRel (os : LinuxOsState) : FsView → Prop
  | .plain entries =>
    os.fs.entries = entries ∧
    os.fs.cwd = rootInodeId ∧ os.fs.umask = 0o022#16
  | .tree t =>
    os.fs.tree = t ∧
    os.fs.cwd = rootInodeId ∧ os.fs.umask = 0o022#16

/-- Optional discardable-fraction + agreement slot predicate over an arbitrary relation `P`. -/
def DfracAgreePredOptRel {α : Type} (P : α → Prop)
    (o : Option (Iris.DFrac × Iris.Agree (DiscreteVal α))) : Prop :=
  match o with
  | none => True
  | some (dq, ag) => ✓ dq ∧ ∃ v : α, ag = Iris.toAgree ⟨v⟩ ∧ P v

/-- Per-4KiB-page VMA-unmap authority relation: owning `some (.excl ())` at page index `p`
    guarantees `[p * 4096, p * 4096 + 4096) ⊆ [0, 2 ^ 64)` is currently mapped in `m`. -/
def MappedPageOptRel (m : Memory) (p : Nat) (o : Option (Iris.Excl Unit)) : Prop :=
  match o with
  | none => True
  | some .invalid => False
  | some (.excl ()) =>
    p * 4096 + 4096 ≤ 2 ^ 64 ∧
    ∀ i < 4096, (m.perm (BitVec.ofNat 64 (p * 4096 + i))).mapped = true

theorem mappedPageOptRel_valid {m : Memory} {p : Nat} {o : Option (Iris.Excl Unit)}
    (h : MappedPageOptRel m p o) : ✓ o := by
  cases o with
  | none => trivial
  | some e => cases e with
    | excl _ => trivial
    | invalid => exact False.elim h

theorem mappedPageOptRel_mono_left {m : Memory} {p : Nat} {o1 o2 : Option (Iris.Excl Unit)}
    (h : MappedPageOptRel m p (o1 • o2)) : MappedPageOptRel m p o1 := by
  cases o1 with
  | none => trivial
  | some e1 =>
    cases o2 with
    | none => exact h
    | some e2 => exact False.elim h

theorem mappedPageOptRel_mono_mapped {m m' : Memory} {p : Nat} {o : Option (Iris.Excl Unit)}
    (hmp : ∀ a : BitVec 64, (m.perm a).mapped = true → (m'.perm a).mapped = true)
    (h : MappedPageOptRel m p o) : MappedPageOptRel m' p o := by
  cases o with
  | none => trivial
  | some e => cases e with
    | invalid => exact False.elim h
    | excl u => exact ⟨h.1, fun i hi => hmp _ (h.2 i hi)⟩

theorem mappedPageOptRel_op_excl_frame_none {m : Memory} {p : Nat} {fo : Option (Iris.Excl Unit)}
    (h : MappedPageOptRel m p (some (Iris.Excl.excl ()) • fo)) :
    fo = none ∧
    p * 4096 + 4096 ≤ 2 ^ 64 ∧
    ∀ i < 4096, (m.perm (BitVec.ofNat 64 (p * 4096 + i))).mapped = true := by
  cases fo with
  | none => exact ⟨rfl, h⟩
  | some _ => exact False.elim h

theorem mappedPageOptRel_none_of_unmapped {m : Memory} {p : Nat} {fo : Option (Iris.Excl Unit)}
    (h : MappedPageOptRel m p fo)
    (hunmap : ∃ i < 4096, (m.perm (BitVec.ofNat 64 (p * 4096 + i))).mapped = false) :
    fo = none := by
  cases fo with
  | none => rfl
  | some e => cases e with
    | invalid => exact False.elim h
    | excl u =>
      obtain ⟨i, hi, hfalse⟩ := hunmap
      have htrue := h.2 i hi
      rw [htrue] at hfalse
      cases hfalse

/-- OOM-mode-parameterized authoritative-fragment relation tying concrete `(Memory, LinuxOsState)`
    to `LinuxMemFrag` under `VaSlotConfig` and `allowOom : Bool`:
    - when `allowOom = false` (`LinuxMemRel`), enforces exact `physBudget ≤ os.physMemAvail` and
      strict `VaSlotsRelCore cfg m f.os.vaSlots`;
    - when `allowOom = true`, relaxes `physBudget` to `True` and `.gib64` VA-slot accounting via
      `VaSlotsRelOomCore`, since physical or virtual memory exhaustion transitions to
      `ExecStatus.OutOfMemory`. -/
def LinuxMemRelOom (cfg : VaSlotConfig) (allowOom : Bool) (m : Memory) (os : LinuxOsState)
    (f : LinuxMemFrag) : Prop :=
  (∀ a c, f.dataMem a = some c → DataCellRel m a c) ∧
  (∀ a ag, f.codeMem a = some ag →
    ∃ b : BitVec 8,
      ag = Iris.toAgree ⟨b⟩ ∧
      m.perm a = some Perm.rx ∧
      m.isLazyFree a = false ∧
      m.read8 a = b) ∧
  (∀ a ag, f.os.anonMem a = some ag →
    ag = Iris.toAgree ⟨true⟩ ∧
      ((m.perm a).mapped = true → m.isAnon a = true) ∧ os.isStackByte a = false) ∧
  ExclOptRel (fun p => os.brkStart = p.1 ∧ os.brk = p.2) f.os.brk ∧
  (if allowOom then True else f.os.physBudget.val ≤ os.physMemAvail) ∧
  FdsRel os.fs f.os ∧
  (f.os.fdCredit.val ≤ freeDynamicFds os.fs) ∧
  ExclOptRel (StdinViewRel os f.os.stdout) f.os.stdin ∧
  ExclOptRel (StdoutViewRel os f.os.stderr) f.os.stdout ∧
  ExclOptRel (StderrViewRel os) f.os.stderr ∧
  DfracAgreePredOptRel (FsViewRel os) f.os.fsEntries ∧
  (if allowOom then VaSlotsRelOomCore cfg m f.os.vaSlots else VaSlotsRelCore cfg m f.os.vaSlots) ∧
  ExclOptRel (fun acts => os.sigActions = acts) f.os.sigActions ∧
  ExclOptRel (fun sas => os.sigAltStack = sas) f.os.sigAltStack ∧
  ExclOptRel (fun mask => os.sigMask = mask) f.os.sigMask ∧
  ExclOptRel (fun pend => os.sigPending = pend) f.os.sigPending ∧
  (∀ ag, f.os.oomMode = some ag → ag = Iris.toAgree (DiscreteVal.mk allowOom)) ∧
  (∀ p : Nat, MappedPageOptRel m p (f.os.mappedPages p))

/-- Strict (`allowOom = false`) authoritative-fragment relation tying concrete
    `(Memory, LinuxOsState)` to `LinuxMemFrag` under `VaSlotConfig`. -/
abbrev LinuxMemRel (cfg : VaSlotConfig) (m : Memory) (os : LinuxOsState) (f : LinuxMemFrag) : Prop :=
  LinuxMemRelOom cfg false m os f

theorem exclOptRel_valid {α : Type} {P : α → Prop} {o : Option (Iris.Excl (DiscreteVal α))}
    (h : ExclOptRel P o) : ✓ o := by
  cases o with
  | none => trivial
  | some e => cases e with
    | excl _ => trivial
    | invalid => exact False.elim h

theorem exclOptRel_mono_left {α : Type} {P : α → Prop} {o1 o2 : Option (Iris.Excl (DiscreteVal α))}
    (h : ExclOptRel P (o1 • o2)) : ExclOptRel P o1 := by
  cases o1 with
  | none => trivial
  | some e1 =>
    cases o2 with
    | none => exact h
    | some e2 => exact False.elim h

theorem dfracAgreeOptRel_valid {α : Type} {target : α}
    {o : Option (Iris.DFrac × Iris.Agree (DiscreteVal α))}
    (h : DfracAgreeOptRel target o) : ✓ o := by
  cases o with
  | none => trivial
  | some x =>
    obtain ⟨hdq, hag⟩ := h
    exact ⟨hdq, hag ▸ Iris.Agree.toAgree_valid⟩

theorem dfracAgreeOptRel_mono_left {α : Type} {target : α}
    {o1 o2 : Option (Iris.DFrac × Iris.Agree (DiscreteVal α))}
    (h : DfracAgreeOptRel target (o1 • o2)) : DfracAgreeOptRel target o1 := by
  cases o1 with
  | none => trivial
  | some x1 =>
    cases o2 with
    | none => exact h
    | some x2 =>
      obtain ⟨hdq, hag⟩ := h
      exact ⟨Iris.ORA.valid_op_left hdq, agree_eq_of_op_eq_toAgree hag⟩

theorem dfracAgreePredOptRel_valid {α : Type} {P : α → Prop}
    {o : Option (Iris.DFrac × Iris.Agree (DiscreteVal α))}
    (h : DfracAgreePredOptRel P o) : ✓ o := by
  cases o with
  | none => trivial
  | some x =>
    obtain ⟨hdq, _, hag, _⟩ := h
    exact ⟨hdq, hag ▸ Iris.Agree.toAgree_valid⟩

theorem dfracAgreePredOptRel_mono_left {α : Type} {P : α → Prop}
    {o1 o2 : Option (Iris.DFrac × Iris.Agree (DiscreteVal α))}
    (h : DfracAgreePredOptRel P (o1 • o2)) : DfracAgreePredOptRel P o1 := by
  cases o1 with
  | none => trivial
  | some x1 =>
    cases o2 with
    | none => exact h
    | some x2 =>
      obtain ⟨hdq, v, hag, hp⟩ := h
      exact ⟨Iris.ORA.valid_op_left hdq, v, agree_eq_of_op_eq_toAgree hag, hp⟩

theorem dfracAgreePredOptRel_op_own_one_frame_none {α : Type} {P : α → Prop} {v : α}
    {fo : Option (Iris.DFrac × Iris.Agree (DiscreteVal α))}
    (h : DfracAgreePredOptRel P (Iris.ORA.op (some (Iris.DFrac.own 1, Iris.toAgree (DiscreteVal.mk v))) fo)) :
    fo = none ∧ P v := by
  cases fo with
  | none =>
    obtain ⟨_, v', hag, hrel⟩ := h
    have heq : (⟨v⟩ : DiscreteVal α) = ⟨v'⟩ :=
      Iris.toAgree.inj (Iris.OFE.Dist.of_eq (n := 0) hag)
    cases heq
    exact ⟨rfl, hrel⟩
  | some p =>
    exact False.elim (Iris.DFrac.own_whole_exclusive.exclusive0_l p.1 h.1.validN)

theorem dfracAgreePredOptRel_op_persist {α : Type} {P : α → Prop} {dq : Iris.DFrac} {v : α}
    {fo : Option (Iris.DFrac × Iris.Agree (DiscreteVal α))}
    (h : DfracAgreePredOptRel P (Iris.ORA.op (some (dq, Iris.toAgree (DiscreteVal.mk v))) fo)) :
    P v ∧
      DfracAgreePredOptRel P (Iris.ORA.op (some (Iris.DFrac.discard, Iris.toAgree (DiscreteVal.mk v))) fo) := by
  cases fo with
  | none =>
    obtain ⟨_, v', hag, hrel⟩ := h
    have heq : (⟨v⟩ : DiscreteVal α) = ⟨v'⟩ :=
      Iris.toAgree.inj (Iris.OFE.Dist.of_eq (n := 0) hag)
    cases heq
    exact ⟨hrel, Iris.DFrac.valid_discard, v, rfl, hrel⟩
  | some p =>
    rcases p with ⟨dq2, ag2⟩
    obtain ⟨hdq, v', hag, hrel⟩ := h
    have hag1 : Iris.toAgree (DiscreteVal.mk v) = Iris.toAgree (DiscreteVal.mk v') :=
      agree_eq_of_op_eq_toAgree hag
    have heq : (⟨v⟩ : DiscreteVal α) = ⟨v'⟩ :=
      Iris.toAgree.inj (Iris.OFE.Dist.of_eq (n := 0) hag1)
    cases heq
    have hdq' : ✓ (Iris.DFrac.discard • dq2) :=
      Iris.ORA.Discrete.discrete_valid (Iris.DFrac.update_discard 0 (some dq2) hdq.validN)
    exact ⟨hrel, hdq', v, hag, hrel⟩

theorem linuxMemRelOom_unit (cfg : VaSlotConfig) (allowOom : Bool) (m : Memory) (os : LinuxOsState) :
    LinuxMemRelOom cfg allowOom m os {} := by
  cases allowOom with
  | false =>
    exact ⟨(fun _ _ h => by cases h), (fun _ _ h => by cases h), (fun _ _ h => by cases h),
      trivial, Nat.zero_le _, fdsRel_unit os.fs, Nat.zero_le _,
      trivial, trivial, trivial, trivial, vaSlotsRelCore_unit cfg m,
      trivial, trivial, trivial, trivial, (fun _ h => by cases h), fun _ => trivial⟩
  | true =>
    exact ⟨(fun _ _ h => by cases h), (fun _ _ h => by cases h), (fun _ _ h => by cases h),
      trivial, trivial, fdsRel_unit os.fs, Nat.zero_le _,
      trivial, trivial, trivial, trivial, vaSlotsRelOomCore_unit cfg m,
      trivial, trivial, trivial, trivial, (fun _ h => by cases h), fun _ => trivial⟩

theorem linuxMemRel_unit (cfg : VaSlotConfig) (m : Memory) (os : LinuxOsState) :
    LinuxMemRel cfg m os {} :=
  linuxMemRelOom_unit cfg false m os

theorem linuxMemRelOom_valid {cfg : VaSlotConfig} {allowOom : Bool} {m : Memory}
    {os : LinuxOsState} {f : LinuxMemFrag} (h : LinuxMemRelOom cfg allowOom m os f) : ✓ f := by
  rcases h with ⟨hdata, hcode, hanon, hbrk, _, hfds, _, hstdin, hstdout, hstderr, hfs, hva,
    hsigA, hsigAlt, hsigM, hsigP, hoom, hmp⟩
  refine ⟨fun a => ?_, fun a => ?_,
    fun a => ?_, ?_, trivial, fun fd => ?_, trivial,
    ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, fun p => mappedPageOptRel_valid (hmp p)⟩
  · cases hd : f.dataMem a with
    | none => trivial
    | some c => exact dataCellRel_valid (hdata a c hd)
  · cases hc : f.codeMem a with
    | none => trivial
    | some ag =>
      obtain ⟨b, rfl, _⟩ := hcode a ag hc
      exact Iris.Agree.toAgree_valid
  · cases ha : f.os.anonMem a with
    | none => trivial
    | some ag =>
      obtain ⟨rfl, _⟩ := hanon a ag ha
      exact Iris.Agree.toAgree_valid
  · exact exclOptRel_valid hbrk
  · cases hfd : f.os.fds fd with
    | none => trivial
    | some x =>
      obtain ⟨_, hdq, entry, hag, _⟩ := hfds.2 fd x hfd
      exact ⟨hdq, hag ▸ Iris.Agree.toAgree_valid⟩
  · exact exclOptRel_valid hstdin
  · exact exclOptRel_valid hstdout
  · exact exclOptRel_valid hstderr
  · exact dfracAgreePredOptRel_valid hfs
  · cases allowOom with
    | false => exact vaSlotsRelCore_valid hva
    | true => exact vaSlotsRelOomCore_valid hva
  · exact exclOptRel_valid hsigA
  · exact exclOptRel_valid hsigAlt
  · exact exclOptRel_valid hsigM
  · exact exclOptRel_valid hsigP
  · cases ho : f.os.oomMode with
    | none => trivial
    | some ag =>
      have heq := hoom ag ho
      rw [heq]
      exact Iris.Agree.toAgree_valid

theorem linuxMemRel_valid {cfg : VaSlotConfig} {m : Memory} {os : LinuxOsState} {f : LinuxMemFrag}
    (h : LinuxMemRel cfg m os f) : ✓ f :=
  linuxMemRelOom_valid h

theorem linuxMemRelOom_mono_left {cfg : VaSlotConfig} {allowOom : Bool} {m : Memory}
    {os : LinuxOsState} {f1 f2 : LinuxMemFrag}
    (h : LinuxMemRelOom cfg allowOom m os (f1 • f2)) :
    LinuxMemRelOom cfg allowOom m os f1 := by
  rcases h with ⟨hdata, hcode, hanon, hbrk, hphys, hfds, hfdC, hstdin, hstdout, hstderr, hfs, hva,
    hsigA, hsigAlt, hsigM, hsigP, hoom, hmp⟩
  refine ⟨fun a c hc1 => ?_, fun a ag hag1 => ?_, fun a ag hag1 => ?_,
    exclOptRel_mono_left hbrk, ?_,
    fdsRel_mono_left hfds, Nat.le_trans (Nat.le_add_right _ _) hfdC,
    ?_, ?_, exclOptRel_mono_left hstderr,
    dfracAgreePredOptRel_mono_left hfs, ?_,
    exclOptRel_mono_left hsigA, exclOptRel_mono_left hsigAlt,
    exclOptRel_mono_left hsigM, exclOptRel_mono_left hsigP, fun ag hag1 => ?_,
    fun p => mappedPageOptRel_mono_left (hmp p)⟩
  · cases hc2 : f2.dataMem a with
    | none =>
      exact hdata a c (by change f1.dataMem a • f2.dataMem a = some c; rw [hc1, hc2]; rfl)
    | some c2 =>
      exact dataCellRel_mono_left
        (hdata a (c • c2) (by change f1.dataMem a • f2.dataMem a = some (c • c2); rw [hc1, hc2]; rfl))
  · cases hag2 : f2.codeMem a with
    | none =>
      exact hcode a ag (by change f1.codeMem a • f2.codeMem a = some ag; rw [hag1, hag2]; rfl)
    | some ag2 =>
      obtain ⟨b, heq, hp, hlf, hr⟩ :=
        hcode a (ag • ag2) (by change f1.codeMem a • f2.codeMem a = some (ag • ag2); rw [hag1, hag2]; rfl)
      exact ⟨b, agree_eq_of_op_eq_toAgree heq, hp, hlf, hr⟩
  · cases hag2 : f2.os.anonMem a with
    | none =>
      exact hanon a ag (by change f1.os.anonMem a • f2.os.anonMem a = some ag; rw [hag1, hag2]; rfl)
    | some ag2 =>
      obtain ⟨heq, ha⟩ :=
        hanon a (ag • ag2) (by change f1.os.anonMem a • f2.os.anonMem a = some (ag • ag2); rw [hag1, hag2]; rfl)
      exact ⟨agree_eq_of_op_eq_toAgree heq, ha⟩
  · cases allowOom with
    | false => exact Nat.le_trans (Nat.le_add_right _ _) hphys
    | true => trivial
  · have hsi1 := exclOptRel_mono_left hstdin
    cases h1 : f1.os.stdin with
    | none => trivial
    | some e =>
      rw [h1] at hsi1
      cases e with
      | invalid => exact False.elim hsi1
      | excl v =>
        rcases v with ⟨v⟩
        cases v with
        | interactive _ _ _ _ _ _ => exact hsi1
        | batch rem =>
          refine ⟨fun evs hch => ?_, hsi1.2⟩
          have hvOut := exclOptRel_valid hstdout
          cases h2 : f2.os.stdout with
          | none => exact hsi1.1 evs (by change f1.os.stdout • f2.os.stdout = _; rw [hch, h2]; rfl)
          | some e2 =>
            change ✓ (f1.os.stdout • f2.os.stdout) at hvOut
            rw [hch, h2] at hvOut
            exact hvOut
  · have hso1 := exclOptRel_mono_left hstdout
    cases h1 : f1.os.stdout with
    | none => trivial
    | some e =>
      rw [h1] at hso1
      cases e with
      | invalid => exact False.elim hso1
      | excl v =>
        rcases v with ⟨v⟩
        cases v with
        | batch bs => exact hso1
        | channel evs =>
          refine ⟨fun bs hb => ?_, hso1.2⟩
          have hvErr := exclOptRel_valid hstderr
          cases h2 : f2.os.stderr with
          | none => exact hso1.1 bs (by change f1.os.stderr • f2.os.stderr = _; rw [hb, h2]; rfl)
          | some e2 =>
            change ✓ (f1.os.stderr • f2.os.stderr) at hvErr
            rw [hb, h2] at hvErr
            exact hvErr
  · cases allowOom with
    | false => exact vaSlotsRelCore_mono_left hva
    | true => exact vaSlotsRelOomCore_mono_left hva
  · cases hag2 : f2.os.oomMode with
    | none =>
      exact hoom ag (by change f1.os.oomMode • f2.os.oomMode = some ag; rw [hag1, hag2]; rfl)
    | some ag2 =>
      exact agree_eq_of_op_eq_toAgree
        (hoom (ag • ag2) (by change f1.os.oomMode • f2.os.oomMode = some (ag • ag2); rw [hag1, hag2]; rfl))

theorem linuxMemRel_mono_left {cfg : VaSlotConfig} {m : Memory} {os : LinuxOsState}
    {f1 f2 : LinuxMemFrag} (h : LinuxMemRel cfg m os (f1 • f2)) :
    LinuxMemRel cfg m os f1 :=
  linuxMemRelOom_mono_left h

/-- Frame-preserving ghost update downgrading exclusive `fragFsTree (.own 1) tree` ownership to
    exclusive `fragFsEntries (.own 1) tree.entries` view ownership. -/
theorem linuxMemRelOom_fsTree_to_fsEntries {cfg : VaSlotConfig} {allowOom : Bool}
    {m : Memory} {os : LinuxOsState} {tree : FsTree} {frame : LinuxMemFrag}
    (hrel : LinuxMemRelOom cfg allowOom m os (LinuxMemFrag.fragFsTree (.own 1) tree • frame)) :
    LinuxMemRelOom cfg allowOom m os (LinuxMemFrag.fragFsEntries (.own 1) tree.entries • frame) := by
  rcases hrel with ⟨hd, hc, ha, hbrk, hphys, hfds, hfdc, hsi, hso, hse, hfs, hva, hsa, hsas, hsm, hsp, hoom, hmp⟩
  obtain ⟨hfrNone, htree, hcwd, humask⟩ := dfracAgreePredOptRel_op_own_one_frame_none hfs
  have hent : os.fs.entries = tree.entries := by
    funext p; unfold FsState.entries; change os.fs.tree.entries p = _; rw [htree]
  have hfds' : FdsRel os.fs (LinuxMemFrag.fragFsEntries (.own 1) tree.entries • frame).os :=
    ⟨fun _ => hfds.1 (linuxUR_hasFsRes_op_left (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl)))))),
     hfds.2⟩
  refine ⟨hd, hc, ha, hbrk, hphys, hfds', hfdc, hsi, hso, hse, ?_, hva, hsa, hsas, hsm, hsp, hoom, hmp⟩
  show DfracAgreePredOptRel (FsViewRel os)
    ((LinuxMemFrag.fragFsEntries (.own 1) tree.entries).os.fsEntries • frame.os.fsEntries)
  rw [hfrNone]
  exact ⟨Iris.DFrac.valid_own_one, .plain tree.entries, rfl, hent, hcwd, humask⟩

theorem linuxMemRel_fsTree_to_fsEntries {cfg : VaSlotConfig}
    {m : Memory} {os : LinuxOsState} {tree : FsTree} {frame : LinuxMemFrag}
    (hrel : LinuxMemRel cfg m os (LinuxMemFrag.fragFsTree (.own 1) tree • frame)) :
    LinuxMemRel cfg m os (LinuxMemFrag.fragFsEntries (.own 1) tree.entries • frame) :=
  linuxMemRelOom_fsTree_to_fsEntries hrel

/-- Frame-preserving update of the full inode-backed `FsTree` under exclusive `fragFsTree (.own 1)`. -/
theorem linuxMemRelOom_upd_fsTree {cfg : VaSlotConfig} {allowOom : Bool}
    {m : Memory} {os : LinuxOsState} {tree tree' : FsTree} {frame : LinuxMemFrag}
    (hrel : LinuxMemRelOom cfg allowOom m os (LinuxMemFrag.fragFsTree (.own 1) tree • frame)) :
    LinuxMemRelOom cfg allowOom m (os.setFs (os.fs.setTree tree'))
      (LinuxMemFrag.fragFsTree (.own 1) tree' • frame) := by
  rcases hrel with ⟨hd, hc, ha, hbrk, hphys, hfds, hfdc, hsi, hso, hse, hfs, hva, hsa, hsas, hsm, hsp, hoom, hmp⟩
  obtain ⟨hfrNone, _, hcwd, humask⟩ := dfracAgreePredOptRel_op_own_one_frame_none hfs
  have hfds' : FdsRel (os.fs.setTree tree') (LinuxMemFrag.fragFsTree (.own 1) tree' • frame).os :=
    ⟨fun _ => fsOfdInv_setTree (hfds.1 (linuxUR_hasFsRes_op_left (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl))))))) tree',
     hfds.2⟩
  refine ⟨hd, hc, ha, hbrk, hphys, hfds', hfdc, hsi, hso, hse, ?_, hva, hsa, hsas, hsm, hsp, hoom, hmp⟩
  show DfracAgreePredOptRel (FsViewRel (os.setFs (os.fs.setTree tree')))
    ((LinuxMemFrag.fragFsTree (.own 1) tree').os.fsEntries • frame.os.fsEntries)
  rw [hfrNone]
  exact ⟨Iris.DFrac.valid_own_one, .tree tree', rfl, rfl, hcwd, humask⟩

theorem linuxMemRel_upd_fsTree {cfg : VaSlotConfig}
    {m : Memory} {os : LinuxOsState} {tree tree' : FsTree} {frame : LinuxMemFrag}
    (hrel : LinuxMemRel cfg m os (LinuxMemFrag.fragFsTree (.own 1) tree • frame)) :
    LinuxMemRel cfg m (os.setFs (os.fs.setTree tree'))
      (LinuxMemFrag.fragFsTree (.own 1) tree' • frame) :=
  linuxMemRelOom_upd_fsTree hrel

/-- Lift any strict `LinuxMemRel` (with `oomMode = none`) to `LinuxMemRelOom cfg true`. -/
theorem linuxMemRel_to_oom {cfg : VaSlotConfig} {m : Memory} {os : LinuxOsState}
    {f : LinuxMemFrag} (h : LinuxMemRel cfg m os f) (hoom : f.os.oomMode = none) :
    LinuxMemRelOom cfg true m os f := by
  rcases h with ⟨hdata, hcode, hanon, hbrk, _, hfds, hfdC, hstdin, hstdout, hstderr, hfs, hva,
    hsigA, hsigAlt, hsigM, hsigP, _, hmp⟩
  exact ⟨hdata, hcode, hanon, hbrk, trivial, hfds, hfdC, hstdin, hstdout, hstderr, hfs,
    vaSlotsRelCore_to_oom hva, hsigA, hsigAlt, hsigM, hsigP, (fun _ h => by rw [hoom] at h; cases h), hmp⟩

/-- Erase `physBudget`, `vaSlots`, and `oomMode` from a `LinuxMemFrag` so OOM-mode relations can
    reuse strict `LinuxMemRel` frame-preserving updates on non-VM transitions. -/
def LinuxMemFrag.stripOom (f : LinuxMemFrag) : LinuxMemFrag :=
  { f with os := { f.os with physBudget := ⟨0⟩, vaSlots := {}, oomMode := none } }

theorem linuxMemRelOom_stripOom {cfg : VaSlotConfig} {allowOom : Bool} {m : Memory}
    {os : LinuxOsState} {f : LinuxMemFrag} (h : LinuxMemRelOom cfg allowOom m os f) :
    LinuxMemRel cfg m os f.stripOom := by
  rcases h with ⟨hdata, hcode, hanon, hbrk, _, hfds, hfdC, hstdin, hstdout, hstderr, hfs, _,
    hsigA, hsigAlt, hsigM, hsigP, _, hmp⟩
  exact ⟨hdata, hcode, hanon, hbrk, Nat.zero_le _, hfds, hfdC, hstdin, hstdout, hstderr, hfs,
    vaSlotsRelCore_unit cfg m, hsigA, hsigAlt, hsigM, hsigP, (fun _ h => by cases h), hmp⟩

/-- Lift a strict `LinuxMemRel` frame-preserving update whose pre/post fragments carry no
    `physBudget`, `vaSlots`, or `oomMode` (and whose memory transition preserves unmapped cells)
    to `LinuxMemRelOom cfg allowOom`. -/
theorem linuxMemRelOom_of_strict_upd {cfg : VaSlotConfig} {allowOom : Bool}
    {m m' : Memory} {os os' : LinuxOsState} {fPre fPost : LinuxMemFrag}
    (hpre_phys : fPre.os.physBudget = ⟨0⟩) (hpre_va : fPre.os.vaSlots = {})
    (hpre_oom : fPre.os.oomMode = none)
    (hpost_va : fPost.os.vaSlots = {}) (hpost_oom : fPost.os.oomMode = none)
    (hperm : ∀ a, m.perm a = none → m'.perm a = none)
    (hupd : ∀ lbf, LinuxMemRel cfg m os (fPre • lbf) → LinuxMemRel cfg m' os' (fPost • lbf))
    {frame : LinuxMemFrag} (hrel : LinuxMemRelOom cfg allowOom m os (fPre • frame)) :
    LinuxMemRelOom cfg allowOom m' os' (fPost • frame) := by
  cases allowOom with
  | false => exact hupd frame hrel
  | true =>
    have hpre_strip : (fPre • frame).stripOom = fPre • frame.stripOom := by
      apply LinuxMemFrag.ext <;> first | rfl | (apply LinuxUR.ext <;> first | rfl |
        (simp only [LinuxMemFrag.stripOom, LinuxMemFrag.op_os, LinuxUR.op_physBudget,
          LinuxUR.op_vaSlots, LinuxUR.op_oomMode, hpre_phys, hpre_va, hpre_oom]; rfl))
    have hstrict_in : LinuxMemRel cfg m os (fPre • frame.stripOom) := by
      rw [← hpre_strip]; exact linuxMemRelOom_stripOom hrel
    have hstrict_out := hupd frame.stripOom hstrict_in
    have hva_in : VaSlotsRelOomCore cfg m frame.os.vaSlots := by
      have h := hrel.2.2.2.2.2.2.2.2.2.2.2.1
      change VaSlotsRelOomCore cfg m (fPre.os.vaSlots • frame.os.vaSlots) at h
      rw [hpre_va] at h
      rwa [show ({} : VaAccount) • frame.os.vaSlots = frame.os.vaSlots from Iris.UORA.unit_left_id] at h
    have hoom_in : ∀ ag, frame.os.oomMode = some ag → ag = Iris.toAgree (DiscreteVal.mk true) := by
      intro ag hag
      exact hrel.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 ag
        (by change fPre.os.oomMode • frame.os.oomMode = some ag; rw [hpre_oom, hag]; rfl)
    rcases hstrict_out with ⟨hdata, hcode, hanon, hbrk, _, hfds, hfdC, hstdin, hstdout, hstderr,
      hfs, _, hsigA, hsigAlt, hsigM, hsigP, _, hmp⟩
    refine ⟨hdata, hcode, hanon, hbrk, trivial, hfds, hfdC, hstdin, hstdout, hstderr, hfs, ?_,
      hsigA, hsigAlt, hsigM, hsigP, fun ag hag => ?_, hmp⟩
    · change VaSlotsRelOomCore cfg m' (fPost.os.vaSlots • frame.os.vaSlots)
      rw [hpost_va, show ({} : VaAccount) • frame.os.vaSlots = frame.os.vaSlots from Iris.UORA.unit_left_id]
      exact vaSlotsRelOomCore_mono_perm hva_in hperm
    · change fPost.os.oomMode • frame.os.oomMode = some ag at hag
      rw [hpost_oom] at hag
      exact hoom_in ag hag

/-- In OOM mode (`allowOom = true`), `fragOomAllowed` can frame-preservingly mint arbitrary
    `fragPhysMem n`. -/
theorem linuxMemRelOom_true_mint_physMem {cfg : VaSlotConfig} {m : Memory} {os : LinuxOsState}
    (n : Nat) {frame : LinuxMemFrag}
    (hrel : LinuxMemRelOom cfg true m os (LinuxMemFrag.fragOomAllowed • frame)) :
    LinuxMemRelOom cfg true m os ((LinuxMemFrag.fragOomAllowed • LinuxMemFrag.fragPhysMem n) • frame) := by
  rcases hrel with ⟨hdata, hcode, hanon, hbrk, _, hfds, hfdC, hstdin, hstdout, hstderr, hfs, hva,
    hsigA, hsigAlt, hsigM, hsigP, hoom, hmp⟩
  exact ⟨hdata, hcode, hanon, hbrk, trivial, hfds, hfdC, hstdin, hstdout, hstderr, hfs, hva,
    hsigA, hsigAlt, hsigM, hsigP, hoom, hmp⟩

/-- In OOM mode (`allowOom = true`), `fragOomAllowed • fragVaSlots k` (`0 < k`) can
    frame-preservingly mint arbitrary additional `.gib64` VA slots `fragVaSlots (k + n)`. -/
theorem linuxMemRelOom_true_mint_vaSlots {cfg : VaSlotConfig} {m : Memory} {os : LinuxOsState}
    {k : Nat} (hk : 0 < k) (n : Nat) {frame : LinuxMemFrag}
    (hrel : LinuxMemRelOom cfg true m os
      ((LinuxMemFrag.fragOomAllowed • LinuxMemFrag.fragVaSlots k) • frame)) :
    LinuxMemRelOom cfg true m os
      ((LinuxMemFrag.fragOomAllowed • LinuxMemFrag.fragVaSlots (k + n)) • frame) := by
  rcases hrel with ⟨hdata, hcode, hanon, hbrk, _, hfds, hfdC, hstdin, hstdout, hstderr, hfs, hva,
    hsigA, hsigAlt, hsigM, hsigP, hoom, hmp⟩
  refine ⟨hdata, hcode, hanon, hbrk, trivial, hfds, hfdC, hstdin, hstdout, hstderr, hfs, ?_,
    hsigA, hsigAlt, hsigM, hsigP, hoom, hmp⟩
  have hva' : VaSlotsRelOomCore cfg m (VaAccount.ofPool .gib64 { val := k } • frame.os.vaSlots) := by
    change VaSlotsRelOomCore cfg m
      ((({} : VaAccount) • VaAccount.ofPool .gib64 { val := k }) • frame.os.vaSlots) at hva
    rwa [show ({} : VaAccount) • VaAccount.ofPool .gib64 { val := k } =
      VaAccount.ofPool .gib64 { val := k } from Iris.UORA.unit_left_id] at hva
  have hva_out := vaSlotsRelOomCore_add_gib64 cfg hk (n := n) hva'
  change VaSlotsRelOomCore cfg m
    ((({} : VaAccount) • VaAccount.ofPool .gib64 { val := k + n }) • frame.os.vaSlots)
  rwa [show ({} : VaAccount) • VaAccount.ofPool .gib64 { val := k + n } =
    VaAccount.ofPool .gib64 { val := k + n } from Iris.UORA.unit_left_id]

/-- In either mode (`allowOom : Bool`), holding `fragOomAllowed` forces `allowOom = true`. -/
theorem linuxMemRelOom_oomAllowed_eq_true {cfg : VaSlotConfig} {allowOom : Bool}
    {m : Memory} {os : LinuxOsState} {frame : LinuxMemFrag}
    (hrel : LinuxMemRelOom cfg allowOom m os (LinuxMemFrag.fragOomAllowed • frame)) :
    allowOom = true := by
  have h1 := linuxMemRelOom_mono_left hrel
  have hag := h1.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 (Iris.toAgree (DiscreteVal.mk true)) rfl
  have hval : (⟨true⟩ : DiscreteVal Bool) = ⟨allowOom⟩ :=
    Iris.toAgree.inj (n := 0) (Iris.OFE.Dist.of_eq hag)
  exact (congrArg DiscreteVal.val hval).symm

/-- For any `g ≠ .gib64`, `LinuxMemRelOom` enforces `k ≤ g.numSlots` in both strict and OOM modes. -/
theorem linuxMemRelOom_vaSlotsAt_le_numSlots {cfg : VaSlotConfig} {allowOom : Bool}
    {m : Memory} {os : LinuxOsState} (g : VaGranularity) (hg : g ≠ .gib64) (k : Nat)
    (hrel : LinuxMemRelOom cfg allowOom m os (LinuxMemFrag.fragVaSlotsAt g k)) :
    k ≤ g.numSlots := by
  cases allowOom with
  | false => exact vaSlotsRelCore_le_numSlots cfg g hrel.2.2.2.2.2.2.2.2.2.2.2.1
  | true => exact vaSlotsRelOomCore_le_numSlots cfg g hg hrel.2.2.2.2.2.2.2.2.2.2.2.1

/-- For any `g1 ≠ g2`, `LinuxMemRelOom` forbids simultaneously holding positive slots at both
    granularities in both strict and OOM modes. -/
theorem linuxMemRelOom_vaSlotsAt_disjoint {cfg : VaSlotConfig} {allowOom : Bool}
    {m : Memory} {os : LinuxOsState} {g1 g2 : VaGranularity} {k1 k2 : Nat}
    (hne : g1 ≠ g2) (h1 : 0 < k1) (h2 : 0 < k2)
    (hrel : LinuxMemRelOom cfg allowOom m os
      (LinuxMemFrag.fragVaSlotsAt g1 k1 • LinuxMemFrag.fragVaSlotsAt g2 k2)) :
    False := by
  cases allowOom with
  | false => exact vaSlotsRelCore_disjoint_granularity cfg hne h1 h2 hrel.2.2.2.2.2.2.2.2.2.2.2.1
  | true => exact vaSlotsRelOomCore_disjoint_granularity cfg hne h1 h2 hrel.2.2.2.2.2.2.2.2.2.2.2.1

end AtomSep
