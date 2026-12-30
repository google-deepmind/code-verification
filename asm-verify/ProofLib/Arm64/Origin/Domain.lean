/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import Arm64.Trusted.ISA.Eval

/-!
# Certified Read-Only Base-Origin Domain & Memory Footprint (`ProofLib.Arm64.Origin.Domain`)

- **Layer / Role**: Untrusted AArch64 ISA-level metatheory (`prooflib-arm64`, `Role::Proof`, `0 TCB`).
- **Purpose**: Defines the abstract base-origin domain (`OriginId`, `CursorInfo`, `AbsVal`,
  `AbsState`), writable-region policies (`WriteRegion`, `WritePolicy`), concrete memory
  preservation predicates (`MemCellsAgreeOutside`, `MemPermsAgree`, `PolicyUntagged`), and the
  concrete-to-abstract soundness relation (`OriginStateRel`) together with lattice monotonicity
  and byte/word/SIMD memory-write preservation lemmas.
-/

set_option autoImplicit false

public section

namespace ProofLib.Arm64.Origin

open _root_.Arm64

/-! ## 1. Base Origins & Writable Policies -/

/-- Symbolic pointer base origin anchored at subroutine entry. -/
inductive OriginId where
  /-- Initial stack pointer `s0.sp`. -/
  | sp
  /-- Initial general-purpose register `s0.readReg64 (.gpr idx)` (`idx.toNat < 31`). -/
  | reg (idx : BitVec 5)
  /-- PC-relative code / `.rodata` origin (never writable by default). -/
  | pcRel
  deriving DecidableEq, Repr, Inhabited

instance : BEq OriginId where
  beq
    | .sp, .sp => true
    | .reg a, .reg b => a == b
    | .pcRel, .pcRel => true
    | _, _ => false

instance : LawfulBEq OriginId where
  eq_of_beq {a b} h := by
    cases a <;> cases b <;> simp [BEq.beq] at h ⊢
    exact h
  rfl {a} := by
    cases a <;> simp [BEq.beq]

/-- Resolve an `OriginId` to its concrete 64-bit base address at subroutine entry `(s0, codeBase)`. -/
@[inline, expose] def originBase {OsExt VmExt : Type} (s0 : CpuState OsExt VmExt)
    (codeBase : BitVec 64) : OriginId → BitVec 64
  | .sp      => s0.sp
  | .reg idx => s0.readReg64 (.gpr idx)
  | .pcRel   => codeBase

/-- Untag a 64-bit virtual address under `TCR_EL1.TBI0` (mirrors `CpuState.untagDataAddr`). -/
@[inline, expose] def untagAddr (tbi0 : Bool) (addr : BitVec 64) : BitVec 64 :=
  if tbi0 && !addr.getLsbD 55 then addr &&& 0x00ffffffffffffff#64 else addr

@[simp] theorem untagDataAddr_eq_untagAddr {OsExt VmExt : Type}
    (s : CpuState OsExt VmExt) (addr : BitVec 64) :
    s.untagDataAddr addr = untagAddr s.tbi0 addr := rfl

theorem untagAddr_of_lt_2pow55 (tbi0 : Bool) {a : BitVec 64} (hlt : a.toNat < 2 ^ 55) :
    untagAddr tbi0 a = a := by
  unfold untagAddr
  split
  · apply BitVec.eq_of_toNat_eq
    rw [BitVec.toNat_and, (by decide : (0x00ffffffffffffff#64 : BitVec 64).toNat = 2 ^ 56 - 1),
      Nat.and_two_pow_sub_one_eq_mod]
    exact Nat.mod_eq_of_lt (by omega)
  · rfl

/-- Declarative writable byte region relative to entry base origins. -/
inductive WriteRegion where
  /-- Signed byte interval `[lo, hi)` relative to `originBase s0 codeBase orig`. -/
  | fixed (orig : OriginId) (lo hi : Int)
  /-- Dynamic unsigned byte interval `[0, s0[lenReg].toNat * stride)` relative to `orig`. -/
  | dyn (orig : OriginId) (lenReg : BitVec 5) (stride : Nat)
  deriving DecidableEq, Repr, BEq, Inhabited

/-- A write policy is a finite union of `WriteRegion`s that stores are permitted to mutate. -/
abbrev WritePolicy := List WriteRegion

/-- Concrete membership of byte address `a` in a `WriteRegion`. -/
@[expose] def WriteRegion.mem {OsExt VmExt : Type} (s0 : CpuState OsExt VmExt)
    (codeBase : BitVec 64) (r : WriteRegion) (a : BitVec 64) : Prop :=
  match r with
  | .fixed orig lo hi =>
      ∃ d : Int, lo ≤ d ∧ d < hi ∧ a = originBase s0 codeBase orig + BitVec.ofInt 64 d
  | .dyn orig lenReg stride =>
      ∃ d : Nat, d < (s0.readReg64 (.gpr lenReg)).toNat * stride ∧
        a = originBase s0 codeBase orig + BitVec.ofNat 64 d

/-- Concrete membership of byte address `a` in a `WritePolicy`. -/
@[expose] def inWritePolicy {OsExt VmExt : Type} (policy : WritePolicy)
    (s0 : CpuState OsExt VmExt) (codeBase : BitVec 64) (a : BitVec 64) : Prop :=
  ∃ r ∈ policy, r.mem s0 codeBase a

/-- Every byte inside `policy` is unaffected by `tbi0` untagging (holds automatically whenever
    `s0.tbi0 = false` or every byte in `policy` lies below `2^55`, e.g. `< USER_VA_LIMIT = 2^48`). -/
@[expose] def PolicyUntagged {OsExt VmExt : Type} (policy : WritePolicy)
    (s0 : CpuState OsExt VmExt) (codeBase : BitVec 64) : Prop :=
  ∀ a : BitVec 64, inWritePolicy policy s0 codeBase a → untagAddr s0.tbi0 a = a

theorem policyUntagged_of_tbi0_false {OsExt VmExt : Type} (policy : WritePolicy)
    (s0 : CpuState OsExt VmExt) (codeBase : BitVec 64) (h : s0.tbi0 = false) :
    PolicyUntagged policy s0 codeBase := fun _ _ => by simp [untagAddr, h]

theorem policyUntagged_of_lt_2pow55 {OsExt VmExt : Type} {policy : WritePolicy}
    {s0 : CpuState OsExt VmExt} {codeBase : BitVec 64}
    (h : ∀ a, inWritePolicy policy s0 codeBase a → a.toNat < 2 ^ 55) :
    PolicyUntagged policy s0 codeBase :=
  fun a ha => untagAddr_of_lt_2pow55 s0.tbi0 (h a ha)

/-! ## 2. Memory Cell & Permission Preservation Outside a Write Footprint -/

/-- Two memories agree cell-for-cell (`read8`, `perm`, `vmMeta`, `isLazyFree`) at every address
    outside `W`. -/
@[expose] def MemCellsAgreeOutside {VmExt : Type} (W : BitVec 64 → Prop)
    (m0 m1 : Mem VmExt) : Prop :=
  ∀ a : BitVec 64, ¬ W a → m1.cells a = m0.cells a

/-- Apply `VmMeta.onWrite` `k` times to `v`. -/
@[expose] def iterOnWrite {VmExt : Type} [VmMeta VmExt] : Nat → VmExt → VmExt
  | 0, v => v
  | k + 1, v => VmMeta.onWrite (iterOnWrite k v)

/-- `m1` preserves every permission of `m0` everywhere, and any VM metadata changes only by
    iterated `VmMeta.onWrite` (which preserves readability on both `Unit` and `LinuxVmMeta`). -/
@[expose] def MemPermsAgree {VmExt : Type} [VmMeta VmExt] (m0 m1 : Mem VmExt) : Prop :=
  ∀ a : BitVec 64, m1.perm a = m0.perm a ∧
    (∀ v, m0.vmMeta a = some v → ∃ k : Nat, m1.vmMeta a = some (iterOnWrite k v))

private theorem iterOnWrite_add {VmExt : Type} [VmMeta VmExt] (m n : Nat) (v : VmExt) :
    iterOnWrite (m + n) v = iterOnWrite m (iterOnWrite n v) := by
  induction m with
  | zero => simp [iterOnWrite]
  | succ m ih => rw [Nat.succ_add]; simp only [iterOnWrite, ih]

theorem memCellsAgreeOutside_refl {VmExt : Type} (W : BitVec 64 → Prop) (m : Mem VmExt) :
    MemCellsAgreeOutside W m m := fun _ _ => rfl

theorem memCellsAgreeOutside_trans {VmExt : Type} {W : BitVec 64 → Prop} {m0 m1 m2 : Mem VmExt}
    (h01 : MemCellsAgreeOutside W m0 m1) (h12 : MemCellsAgreeOutside W m1 m2) :
    MemCellsAgreeOutside W m0 m2 :=
  fun a ha => (h12 a ha).trans (h01 a ha)

theorem memPermsAgree_refl {VmExt : Type} [VmMeta VmExt] (m : Mem VmExt) :
    MemPermsAgree m m := fun _ => ⟨rfl, fun _ hv => ⟨0, hv⟩⟩

theorem memPermsAgree_trans {VmExt : Type} [VmMeta VmExt] {m0 m1 m2 : Mem VmExt}
    (h01 : MemPermsAgree m0 m1) (h12 : MemPermsAgree m1 m2) :
    MemPermsAgree m0 m2 := fun a =>
  ⟨(h12 a).1.trans (h01 a).1, fun v hv0 => by
    obtain ⟨k1, hv1⟩ := (h01 a).2 v hv0
    obtain ⟨k2, hv2⟩ := (h12 a).2 _ hv1
    exact ⟨k2 + k1, by rwa [iterOnWrite_add]⟩⟩

theorem memCellsAgreeOutside_read8 {VmExt : Type} {W : BitVec 64 → Prop} {m0 m1 : Mem VmExt}
    (h : MemCellsAgreeOutside W m0 m1) {a : BitVec 64} (ha : ¬ W a) :
    m1.read8 a = m0.read8 a := by
  simp only [Mem.read8, h a ha]

theorem memCellsAgreeOutside_perm {VmExt : Type} {W : BitVec 64 → Prop} {m0 m1 : Mem VmExt}
    (h : MemCellsAgreeOutside W m0 m1) {a : BitVec 64} (ha : ¬ W a) :
    m1.perm a = m0.perm a := by
  simp only [Mem.perm, h a ha]

theorem memCellsAgreeOutside_vmMeta {VmExt : Type} {W : BitVec 64 → Prop} {m0 m1 : Mem VmExt}
    (h : MemCellsAgreeOutside W m0 m1) {a : BitVec 64} (ha : ¬ W a) :
    m1.vmMeta a = m0.vmMeta a := by
  simp only [Mem.vmMeta, h a ha]

theorem mem_write8_cells_outside {VmExt : Type} [VmMeta VmExt] {W : BitVec 64 → Prop}
    (m : Mem VmExt) {addr : BitVec 64} (val : BitVec 8) (hW : W addr) :
    MemCellsAgreeOutside W m (m.write8 addr val) := by
  intro a ha
  have hne : a ≠ addr := fun heq => ha (heq ▸ hW)
  simp [Mem.write8, hne]

theorem mem_write8_permsAgree {VmExt : Type} [VmMeta VmExt] (m : Mem VmExt)
    (addr : BitVec 64) (val : BitVec 8) :
    MemPermsAgree m (m.write8 addr val) := by
  intro a
  by_cases h : a = addr
  · subst h
    simp only [Mem.perm, Mem.vmMeta, Mem.write8, ↓reduceIte]
    cases hc : m.cells a with
    | none => exact ⟨rfl, fun _ hv => by cases hv⟩
    | some c =>
        rcases c with ⟨pv, _⟩
        cases pv with
        | none => exact ⟨rfl, fun _ hv => by cases hv⟩
        | some pm =>
            rcases pm with ⟨p, v0⟩
            refine ⟨rfl, fun v hv => ?_⟩
            simp only [Option.some.injEq] at hv
            subst hv
            exact ⟨1, rfl⟩
  · exact ⟨by simp [Mem.perm, Mem.write8, h], fun v hv => ⟨0, by simpa [iterOnWrite, Mem.vmMeta, Mem.write8, h] using hv⟩⟩

theorem mem_write16_cells_outside {VmExt : Type} [VmMeta VmExt] {W : BitVec 64 → Prop}
    (m : Mem VmExt) {addr : BitVec 64} (val : BitVec 16)
    (hW : ∀ k : Nat, k < 2 → W (addr + BitVec.ofNat 64 k)) :
    MemCellsAgreeOutside W m (m.write16 addr val) := by
  unfold Mem.write16
  exact memCellsAgreeOutside_trans
    (mem_write8_cells_outside m _ (hW 0 (by omega)))
    (mem_write8_cells_outside _ _ (hW 1 (by omega)))

theorem mem_write16_permsAgree {VmExt : Type} [VmMeta VmExt] (m : Mem VmExt)
    (addr : BitVec 64) (val : BitVec 16) :
    MemPermsAgree m (m.write16 addr val) := by
  unfold Mem.write16
  exact memPermsAgree_trans (mem_write8_permsAgree _ _ _) (mem_write8_permsAgree _ _ _)

theorem mem_write32_cells_outside {VmExt : Type} [VmMeta VmExt] {W : BitVec 64 → Prop}
    (m : Mem VmExt) {addr : BitVec 64} (val : BitVec 32)
    (hW : ∀ k : Nat, k < 4 → W (addr + BitVec.ofNat 64 k)) :
    MemCellsAgreeOutside W m (m.write32 addr val) := by
  unfold Mem.write32
  exact memCellsAgreeOutside_trans (mem_write8_cells_outside _ _ (hW 0 (by omega))) <|
    memCellsAgreeOutside_trans (mem_write8_cells_outside _ _ (hW 1 (by omega))) <|
    memCellsAgreeOutside_trans (mem_write8_cells_outside _ _ (hW 2 (by omega)))
      (mem_write8_cells_outside _ _ (hW 3 (by omega)))

theorem mem_write32_permsAgree {VmExt : Type} [VmMeta VmExt] (m : Mem VmExt)
    (addr : BitVec 64) (val : BitVec 32) :
    MemPermsAgree m (m.write32 addr val) := by
  unfold Mem.write32
  exact memPermsAgree_trans (mem_write8_permsAgree _ _ _) <|
    memPermsAgree_trans (mem_write8_permsAgree _ _ _) <|
    memPermsAgree_trans (mem_write8_permsAgree _ _ _) (mem_write8_permsAgree _ _ _)

theorem mem_write64_cells_outside {VmExt : Type} [VmMeta VmExt] {W : BitVec 64 → Prop}
    (m : Mem VmExt) {addr : BitVec 64} (val : BitVec 64)
    (hW : ∀ k : Nat, k < 8 → W (addr + BitVec.ofNat 64 k)) :
    MemCellsAgreeOutside W m (m.write64 addr val) := by
  unfold Mem.write64
  exact memCellsAgreeOutside_trans (mem_write8_cells_outside _ _ (hW 0 (by omega))) <|
    memCellsAgreeOutside_trans (mem_write8_cells_outside _ _ (hW 1 (by omega))) <|
    memCellsAgreeOutside_trans (mem_write8_cells_outside _ _ (hW 2 (by omega))) <|
    memCellsAgreeOutside_trans (mem_write8_cells_outside _ _ (hW 3 (by omega))) <|
    memCellsAgreeOutside_trans (mem_write8_cells_outside _ _ (hW 4 (by omega))) <|
    memCellsAgreeOutside_trans (mem_write8_cells_outside _ _ (hW 5 (by omega))) <|
    memCellsAgreeOutside_trans (mem_write8_cells_outside _ _ (hW 6 (by omega)))
      (mem_write8_cells_outside _ _ (hW 7 (by omega)))

theorem mem_write64_permsAgree {VmExt : Type} [VmMeta VmExt] (m : Mem VmExt)
    (addr : BitVec 64) (val : BitVec 64) :
    MemPermsAgree m (m.write64 addr val) := by
  unfold Mem.write64
  exact memPermsAgree_trans (mem_write8_permsAgree _ _ _) <|
    memPermsAgree_trans (mem_write8_permsAgree _ _ _) <|
    memPermsAgree_trans (mem_write8_permsAgree _ _ _) <|
    memPermsAgree_trans (mem_write8_permsAgree _ _ _) <|
    memPermsAgree_trans (mem_write8_permsAgree _ _ _) <|
    memPermsAgree_trans (mem_write8_permsAgree _ _ _) <|
    memPermsAgree_trans (mem_write8_permsAgree _ _ _) (mem_write8_permsAgree _ _ _)

theorem mem_write128_cells_outside {VmExt : Type} [VmMeta VmExt] {W : BitVec 64 → Prop}
    (m : Mem VmExt) {addr : BitVec 64} (val : BitVec 128)
    (hW : ∀ k : Nat, k < 16 → W (addr + BitVec.ofNat 64 k)) :
    MemCellsAgreeOutside W m (m.write128 addr val) := by
  unfold Mem.write128
  exact memCellsAgreeOutside_trans
    (mem_write64_cells_outside _ _ (fun k hk => hW k (by omega)))
    (mem_write64_cells_outside _ _ (fun k hk => by
      have hk8 := hW (8 + k) (by omega)
      rwa [BitVec.add_assoc, show (8#64 : BitVec 64) + BitVec.ofNat 64 k = BitVec.ofNat 64 (8 + k) by
        rw [show (8#64 : BitVec 64) = BitVec.ofNat 64 8 from rfl, ← BitVec.ofNat_add]]))

theorem mem_write128_permsAgree {VmExt : Type} [VmMeta VmExt] (m : Mem VmExt)
    (addr : BitVec 64) (val : BitVec 128) :
    MemPermsAgree m (m.write128 addr val) := by
  unfold Mem.write128
  exact memPermsAgree_trans (mem_write64_permsAgree _ _ _) (mem_write64_permsAgree _ _ _)

theorem mem_writeSized_cells_outside {VmExt : Type} [VmMeta VmExt] {W : BitVec 64 → Prop}
    (m : Mem VmExt) (sz : MemWidth) {addr : BitVec 64} (val : BitVec 64)
    (hW : ∀ k : Nat, k < sz.bytes → W (addr + BitVec.ofNat 64 k)) :
    MemCellsAgreeOutside W m (m.writeSized sz addr val) := by
  cases sz with
  | B8 => exact mem_write8_cells_outside m _ (by simpa [BitVec.add_zero] using hW 0 (by decide))
  | H16 => exact mem_write16_cells_outside m _ hW
  | W32 => exact mem_write32_cells_outside m _ hW
  | X64 => exact mem_write64_cells_outside m _ hW

theorem mem_writeSized_permsAgree {VmExt : Type} [VmMeta VmExt] (m : Mem VmExt)
    (sz : MemWidth) (addr : BitVec 64) (val : BitVec 64) :
    MemPermsAgree m (m.writeSized sz addr val) := by
  cases sz with
  | B8 => exact mem_write8_permsAgree m _ _
  | H16 => exact mem_write16_permsAgree m _ _
  | W32 => exact mem_write32_permsAgree m _ _
  | X64 => exact mem_write64_permsAgree m _ _

theorem mem_writeSimdSized_cells_outside {VmExt : Type} [VmMeta VmExt] {W : BitVec 64 → Prop}
    (m : Mem VmExt) (sz : SimdMemSize) {addr : BitVec 64} (val : BitVec 128)
    (hW : ∀ k : Nat, k < sz.bytes → W (addr + BitVec.ofNat 64 k)) :
    MemCellsAgreeOutside W m (m.writeSimdSized sz addr val) := by
  cases sz with
  | B8 => exact mem_write8_cells_outside m _ (by simpa [BitVec.add_zero] using hW 0 (by decide))
  | H16 => exact mem_write16_cells_outside m _ hW
  | S32 => exact mem_write32_cells_outside m _ hW
  | D64 => exact mem_write64_cells_outside m _ hW
  | Q128 => exact mem_write128_cells_outside m _ hW

theorem mem_writeSimdSized_permsAgree {VmExt : Type} [VmMeta VmExt] (m : Mem VmExt)
    (sz : SimdMemSize) (addr : BitVec 64) (val : BitVec 128) :
    MemPermsAgree m (m.writeSimdSized sz addr val) := by
  cases sz with
  | B8 => exact mem_write8_permsAgree m _ _
  | H16 => exact mem_write16_permsAgree m _ _
  | S32 => exact mem_write32_permsAgree m _ _
  | D64 => exact mem_write64_permsAgree m _ _
  | Q128 => exact mem_write128_permsAgree m _ _

/-! ## 3. Abstract Provenance Domain (`CursorInfo`, `AbsVal`, `AbsState`) -/

/-- Linear countdown loop cursor tracked by the static origin analyzer.
    Represents `ptr = originBase(orig) + k * stride` coupled to a countdown register `remReg`
    initialized from `lenReg`:
    - `shift = 0`: synchronized (`k + rem = len0`, with `0 < rem` if `nz = true`)
    - `shift = -1`: `rem` decremented by 1 before pointer advance (`k + rem + 1 = len0`, hence `k < len0`)
    - `shift = 1`: pointer advanced by 1 before `rem` decrement (`0 < k` and `k - 1 + rem = len0`). -/
structure CursorInfo where
  orig   : OriginId
  lenReg : BitVec 5
  remReg : BitVec 5
  stride : Nat
  shift  : Int
  nz     : Bool
  deriving DecidableEq, Repr, BEq, Inhabited

/-- Abstract provenance value of a 64-bit register or spilled stack slot. -/
inductive AbsVal where
  /-- Pointer derived from `orig` at signed byte offset `δ ∈ [lo, hi]`. -/
  | ptr (orig : OriginId) (lo hi : Int)
  /-- Countdown-bounded loop cursor derived from `c.orig`. -/
  | cursor (c : CursorInfo)
  /-- Unsigned loop index bounded by `s0[lenReg].toNat` (strictly `<` when `ltBound = true`). -/
  | idx (lenReg : BitVec 5) (ltBound : Bool)
  /-- Known bounded signed/unsigned integer constant `n ∈ [lo, hi]`. -/
  | constInt (lo hi : Int)
  /-- Unconstrained value (cannot be used as a store base). -/
  | top
  deriving DecidableEq, Repr, Inhabited

namespace AbsVal

/-- Information-order partial order (`a.le b` means every concrete value described by `a` is
    also described by `b`). -/
@[expose] def le (a b : AbsVal) : Bool :=
  match a, b with
  | _, .top => true
  | .ptr o1 l1 h1, .ptr o2 l2 h2 => o1 == o2 && decide (l2 ≤ l1 && h1 ≤ h2)
  | .cursor c1, .cursor c2 =>
      c1.orig == c2.orig && c1.lenReg == c2.lenReg && c1.remReg == c2.remReg &&
      c1.stride == c2.stride && c1.shift == c2.shift && (!c2.nz || c1.nz)
  | .idx r1 lt1, .idx r2 lt2 => r1 == r2 && (!lt2 || lt1)
  | .constInt l1 h1, .constInt l2 h2 => decide (l2 ≤ l1 && h1 ≤ h2)
  | _, _ => false

/-- Widening span limit for interval joins (guarantees fast finite-height convergence in Kildall). -/
@[expose] def widenSpan : Int := 16384

/-- Sound lattice join with widening on intervals. -/
@[expose] def join (a b : AbsVal) : AbsVal :=
  match a, b with
  | .ptr o1 l1 h1, .ptr o2 l2 h2 =>
      if o1 == o2 then
        let lo := min l1 l2
        let hi := max h1 h2
        if hi - lo ≤ widenSpan then .ptr o1 lo hi else .top
      else .top
  | .cursor c1, .cursor c2 =>
      if c1.orig == c2.orig && c1.lenReg == c2.lenReg && c1.remReg == c2.remReg &&
         c1.stride == c2.stride && c1.shift == c2.shift then
        .cursor { c1 with nz := c1.nz && c2.nz }
      else .top
  | .idx r1 lt1, .idx r2 lt2 =>
      if r1 == r2 then .idx r1 (lt1 && lt2) else .top
  | .constInt l1 h1, .constInt l2 h2 =>
      let lo := min l1 l2
      let hi := max h1 h2
      if hi - lo ≤ widenSpan then .constInt lo hi else .top
  | _, _ => .top

theorem le_refl (a : AbsVal) : a.le a = true := by
  cases a with
  | ptr o l h => simp [le]
  | cursor c => cases c.nz <;> simp [le]
  | idx r lt => cases lt <;> simp [le]
  | constInt l h => simp [le]
  | top => rfl

end AbsVal

/-- Compact sparse abstract state for ISA-level read-only base-origin analysis. -/
structure AbsState where
  /-- Non-`.top` tracked register provenance entries (`Reg.xzr` is implicitly `.constInt 0 0`). -/
  regs     : List (Reg × AbsVal)
  /-- Tracked 64-bit stack spill slots `(spOff, val)` representing `[sp0 + spOff, sp0 + spOff + 8)`. -/
  spills   : List (Int × AbsVal) := []
  /-- If `some r`, `PSTATE.Z = (s.readReg64 (.gpr r) == 0#64)` (set by `SUBS r, r, #1` / `CMP r, #0`). -/
  flagsZ   : Option (BitVec 5) := none
  /-- If `some (i, n)`, `PSTATE.C = decide ((s0.readReg64 (.gpr n)).toNat ≤ (s.readReg64 (.gpr i)).toNat)`. -/
  flagsCmp : Option (BitVec 5 × BitVec 5) := none
  deriving DecidableEq, Repr, BEq, Inhabited

namespace AbsState

/-- True iff `r` is the architectural zero register (`.xzr` or `.gpr 31#5`). -/
@[inline, expose] def isZeroReg : Reg → Bool
  | .xzr => true
  | .gpr idx => idx == 31#5
  | .sp => false

/-- Look up the abstract value of register `r` (`XZR` / `.gpr 31#5` is always `.constInt 0 0`). -/
@[expose] def getReg (abs : AbsState) (r : Reg) : AbsVal :=
  if isZeroReg r then .constInt 0 0
  else
    match abs.regs.find? (fun p => p.1 == r) with
    | some (_, v) => v
    | none => .top

/-- Remove register `r` from a sparse association list. -/
@[expose] def eraseReg (rs : List (Reg × AbsVal)) (r : Reg) : List (Reg × AbsVal) :=
  rs.filter (fun p => p.1 != r)

/-- Set register `r` to `v` in `abs` (drops `.top` entries and ignores zero register). -/
@[expose] def setReg (abs : AbsState) (r : Reg) (v : AbsVal) : AbsState :=
  if isZeroReg r then abs
  else
    let rs' := eraseReg abs.regs r
    let regs' := match v with | .top => rs' | _ => (r, v) :: rs'
    let fz' := match abs.flagsZ, r with
      | some fr, .gpr idx => if fr == idx then none else abs.flagsZ
      | fz, _ => fz
    let fc' := match abs.flagsCmp, r with
      | some (i, _), .gpr idx => if i == idx then none else abs.flagsCmp
      | fc, _ => fc
    { abs with regs := regs', flagsZ := fz', flagsCmp := fc' }

/-- Drop any cursors coupled to `remIdx` (called when `remIdx` is overwritten arbitrarily). -/
@[expose] def dropCursorsForRem (abs : AbsState) (remIdx : BitVec 5) : AbsState :=
  let keepVal : AbsVal → Bool
    | .cursor c => c.remReg != remIdx
    | _ => true
  { abs with
    regs := abs.regs.filter (fun p => keepVal p.2)
    spills := abs.spills.filter (fun p => keepVal p.2) }

/-- Clear all tracked flag relations (called on flag-clobbering instructions). -/
@[inline, expose] def clearFlags (abs : AbsState) : AbsState :=
  { abs with flagsZ := none, flagsCmp := none }

/-- Look up a tracked 64-bit stack spill slot at exact offset `off` from `sp0`. -/
@[expose] def getSpill (abs : AbsState) (off : Int) : AbsVal :=
  match abs.spills.find? (fun p => p.1 == off) with
  | some (_, v) => v
  | none => .top

/-- Maximum tracked stack-spill offset magnitude (prevents 64-bit wraparound aliasing). -/
@[expose] def maxSpillOff : Int := 65536

/-- Drop any stack spill slots whose 8-byte range `[slotOff, slotOff + 8)` may overlap `[lo, hi)`. -/
@[expose] def invalidateSpills (abs : AbsState) (lo hi : Int) : AbsState :=
  if -maxSpillOff ≤ lo && hi ≤ maxSpillOff then
    { abs with spills := abs.spills.filter (fun p => decide (p.1 + 8 ≤ lo || hi ≤ p.1)) }
  else { abs with spills := [] }

/-- Record a 64-bit stack spill `(off, val)` at exact offset `off` from `sp0`. -/
@[expose] def setSpill (abs : AbsState) (off : Int) (v : AbsVal) : AbsState :=
  let abs1 := abs.invalidateSpills off (off + 8)
  if -maxSpillOff ≤ off && off + 8 ≤ maxSpillOff then
    match v with
    | .top => abs1
    | _ => { abs1 with spills := (off, v) :: abs1.spills }
  else abs1

/-- Clear all tracked stack spill slots (conservative fallback on non-stack writes). -/
@[inline, expose] def clearSpills (abs : AbsState) : AbsState :=
  { abs with spills := [] }

/-- Construct an entry `AbsState`:
    - `SP ↦ .ptr .sp 0 0`
    - each `i ∈ trackedGprs` (`i < 31`) maps `X_i ↦ .ptr (.reg i) 0 0`
    - each `(ptrIdx, lenIdx, stride) ∈ cursors` maps `X_ptrIdx ↦ .cursor { orig := .reg ptrIdx, lenReg := lenIdx, remReg := lenIdx, stride, shift := 0, nz := false }`. -/
@[expose] def mkEntry (trackedGprs : List Nat)
    (cursors : List (Nat × Nat × Nat) := []) : AbsState :=
  let s0 : AbsState := { regs := [(.sp, .ptr .sp 0 0)] }
  let s1 := trackedGprs.foldl (fun acc i =>
    if i < 31 then acc.setReg (.gpr (BitVec.ofNat 5 i)) (.ptr (.reg (BitVec.ofNat 5 i)) 0 0)
    else acc) s0
  cursors.foldl (fun acc (pIdx, lIdx, stride) =>
    if pIdx < 31 && lIdx < 31 then
      let p := BitVec.ofNat 5 pIdx
      let l := BitVec.ofNat 5 lIdx
      acc.setReg (.gpr p) (.cursor { orig := .reg p, lenReg := l, remReg := l, stride := stride, shift := 0, nz := false })
    else acc) s1

/-- Partial order on `AbsState`: `a.le b` iff every invariant asserted by `b` is implied by `a`. -/
@[expose] def le (a b : AbsState) : Bool :=
  b.regs.all (fun p => (a.getReg p.1).le p.2) &&
  b.spills.all (fun p =>
    match a.spills.find? (fun q => q.1 == p.1) with
    | some (_, va) => va.le p.2
    | none => false) &&
  (match b.flagsZ with | none => true | some r => a.flagsZ == some r) &&
  (match b.flagsCmp with | none => true | some p => a.flagsCmp == some p)

/-- Sound lattice join on `AbsState`. -/
@[expose] def join (a b : AbsState) : AbsState :=
  let regs' := a.regs.filterMap fun (r, va) =>
    let vb := b.getReg r
    match va.join vb with
    | .top => none
    | vj => some (r, vj)
  let spills' := a.spills.filterMap fun (off, va) =>
    let vb := b.getSpill off
    match va.join vb with
    | .top => none
    | vj => some (off, vj)
  let fz' := if a.flagsZ == b.flagsZ then a.flagsZ else none
  let fc' := if a.flagsCmp == b.flagsCmp then a.flagsCmp else none
  { regs := regs', spills := spills', flagsZ := fz', flagsCmp := fc' }

end AbsState

/-! ## 4. Concrete-to-Abstract Soundness Relation (`OriginStateRel`) -/

/-- Concrete meaning of `CursorInfo` for 64-bit value `val` in state `s` relative to entry `s0`. -/
@[expose] def CursorHolds {OsExt VmExt : Type} (s0 : CpuState OsExt VmExt) (codeBase : BitVec 64)
    (s : CpuState OsExt VmExt) (val : BitVec 64) (c : CursorInfo) : Prop :=
  ∃ k : Nat,
    let len0 := (s0.readReg64 (.gpr c.lenReg)).toNat
    let rem  := (s.readReg64 (.gpr c.remReg)).toNat
    val = originBase s0 codeBase c.orig + BitVec.ofNat 64 (k * c.stride) ∧
    (c.shift = 0 → k + rem = len0 ∧ (c.nz = true → 0 < rem)) ∧
    (c.shift = -1 → k + rem + 1 = len0) ∧
    (c.shift = 1 → 0 < k ∧ 0 < rem ∧ k - 1 + rem = len0) ∧
    (c.shift = 0 ∨ c.shift = -1 ∨ c.shift = 1)

/-- Concrete meaning of `AbsVal` for 64-bit value `val` in state `s` relative to entry `(s0, codeBase)`. -/
@[expose] def ValMatches {OsExt VmExt : Type} (s0 : CpuState OsExt VmExt) (codeBase : BitVec 64)
    (s : CpuState OsExt VmExt) (val : BitVec 64) : AbsVal → Prop
  | .ptr orig lo hi =>
      ∃ d : Int, lo ≤ d ∧ d ≤ hi ∧ val = originBase s0 codeBase orig + BitVec.ofInt 64 d
  | .cursor c => CursorHolds s0 codeBase s val c
  | .idx lenReg ltBound =>
      val.toNat + (if ltBound then 1 else 0) ≤ (s0.readReg64 (.gpr lenReg)).toNat
  | .constInt lo hi =>
      ∃ n : Int, lo ≤ n ∧ n ≤ hi ∧ val = BitVec.ofInt 64 n
  | .top => True

theorem valMatches_weaken {OsExt VmExt : Type} {s0 s : CpuState OsExt VmExt} {codeBase val : BitVec 64}
    {a b : AbsVal} (hle : a.le b = true) (hm : ValMatches s0 codeBase s val a) :
    ValMatches s0 codeBase s val b := by
  cases a with
  | top =>
    cases b with
    | top => trivial
    | ptr _ _ _ | cursor _ | idx _ _ | constInt _ _ => simp [AbsVal.le] at hle
  | ptr o1 l1 h1 =>
    cases b with
    | top => trivial
    | ptr o2 l2 h2 =>
      simp only [AbsVal.le, Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at hle
      rcases hle with ⟨rfl, hl, hh⟩
      rcases hm with ⟨d, hd1, hd2, heq⟩
      exact ⟨d, Int.le_trans hl hd1, Int.le_trans hd2 hh, heq⟩
    | cursor _ | idx _ _ | constInt _ _ => simp [AbsVal.le] at hle
  | cursor c1 =>
    cases b with
    | top => trivial
    | cursor c2 =>
      simp only [AbsVal.le, Bool.and_eq_true, beq_iff_eq] at hle
      rcases hle with ⟨⟨⟨⟨⟨ho, hl⟩, hr⟩, hs⟩, hsh⟩, hnz⟩
      rcases hm with ⟨k, hval, h0, hm1, hp1, hdisj⟩
      refine ⟨k, ?_, ?_, ?_, ?_, ?_⟩
      · simpa [ho, hs] using hval
      · intro hsh2
        have hsh1 : c1.shift = 0 := hsh.trans hsh2
        obtain ⟨hsum, hpos⟩ := h0 hsh1
        refine ⟨by simpa [hl, hr] using hsum, fun hnz2 => ?_⟩
        rw [hnz2] at hnz
        have hnz1 : c1.nz = true := by simpa using hnz
        simpa [hr] using hpos hnz1
      · intro hsh2; simpa [hl, hr] using hm1 (hsh.trans hsh2)
      · intro hsh2; simpa [hl, hr] using hp1 (hsh.trans hsh2)
      · simpa [hsh] using hdisj
    | ptr _ _ _ | idx _ _ | constInt _ _ => simp [AbsVal.le] at hle
  | idx r1 lt1 =>
    cases b with
    | top => trivial
    | idx r2 lt2 =>
      simp only [AbsVal.le, Bool.and_eq_true, beq_iff_eq] at hle
      rcases hle with ⟨rfl, hlt⟩
      dsimp only [ValMatches] at hm ⊢
      cases lt1 <;> cases lt2 <;> simp at hlt hm ⊢ <;> omega
    | ptr _ _ _ | cursor _ | constInt _ _ => simp [AbsVal.le] at hle
  | constInt l1 h1 =>
    cases b with
    | top => trivial
    | constInt l2 h2 =>
      simp only [AbsVal.le, Bool.and_eq_true, decide_eq_true_eq] at hle
      rcases hm with ⟨n, hn1, hn2, heq⟩
      exact ⟨n, Int.le_trans hle.1 hn1, Int.le_trans hn2 hle.2, heq⟩
    | ptr _ _ _ | cursor _ | idx _ _ => simp [AbsVal.le] at hle

/-- Full concrete-to-abstract invariant relating current state `s` to entry `(s0, codeBase)`
    under `abs : AbsState`. -/
structure OriginStateRel {OsExt VmExt : Type} [VmMeta VmExt] (s0 : CpuState OsExt VmExt)
    (codeBase : BitVec 64) (abs : AbsState) (s : CpuState OsExt VmExt) : Prop where
  tbi0_eq   : s.tbi0 = s0.tbi0
  regs_ok   : ∀ p ∈ abs.regs, ValMatches s0 codeBase s (s.readReg64 p.1) p.2
  spills_ok : ∀ p ∈ abs.spills,
      -AbsState.maxSpillOff ≤ p.1 ∧ p.1 + 8 ≤ AbsState.maxSpillOff ∧
      (∀ k : Nat, k < 8 →
        untagAddr s0.tbi0 (s0.sp + BitVec.ofInt 64 p.1 + BitVec.ofNat 64 k) =
          s0.sp + BitVec.ofInt 64 p.1 + BitVec.ofNat 64 k) ∧
      (s.mem.canRead (s0.sp + BitVec.ofInt 64 p.1) 8 = true →
        ValMatches s0 codeBase s (s.mem.read64 (s0.sp + BitVec.ofInt 64 p.1)) p.2)
  flagsZ_ok : ∀ r : BitVec 5, abs.flagsZ = some r →
      s.pstate.z = (s.readReg64 (.gpr r) == 0#64)
  flagsCmp_ok : ∀ i n : BitVec 5, abs.flagsCmp = some (i, n) →
      s.pstate.c = decide ((s0.readReg64 (.gpr n)).toNat ≤ (s.readReg64 (.gpr i)).toNat)

theorem reg_beq_eq_true_iff (a b : Reg) : (a == b) = true ↔ a = b := by
  cases a <;> cases b
  · rename_i i j
    constructor
    · intro h; exact congrArg Reg.gpr (beq_iff_eq.mp (show (i == j) = true from h))
    · intro h; cases h; exact beq_self_eq_true i
  · exact ⟨(fun h => nomatch h), (fun h => nomatch h)⟩
  · exact ⟨(fun h => nomatch h), (fun h => nomatch h)⟩
  · exact ⟨(fun h => nomatch h), (fun h => nomatch h)⟩
  · exact ⟨fun _ => rfl, fun _ => rfl⟩
  · exact ⟨(fun h => nomatch h), (fun h => nomatch h)⟩
  · exact ⟨(fun h => nomatch h), (fun h => nomatch h)⟩
  · exact ⟨(fun h => nomatch h), (fun h => nomatch h)⟩
  · exact ⟨fun _ => rfl, fun _ => rfl⟩

theorem getReg_matches {OsExt VmExt : Type} [VmMeta VmExt] {s0 s : CpuState OsExt VmExt}
    {codeBase : BitVec 64} {abs : AbsState} (hrel : OriginStateRel s0 codeBase abs s) (r : Reg) :
    ValMatches s0 codeBase s (s.readReg64 r) (abs.getReg r) := by
  unfold AbsState.getReg
  by_cases hz : AbsState.isZeroReg r = true
  · simp only [hz, ↓reduceIte, ValMatches]
    cases r with
    | xzr => exact ⟨0, Int.le_refl _, Int.le_refl _, rfl⟩
    | sp => simp [AbsState.isZeroReg] at hz
    | gpr idx =>
        have h31 : idx = 31#5 := beq_iff_eq.mp hz
        subst h31; exact ⟨0, Int.le_refl _, Int.le_refl _, by simp [CpuState.readReg64]⟩
  · have hzf : AbsState.isZeroReg r = false := by cases h' : AbsState.isZeroReg r <;> simp_all
    simp only [hzf, Bool.false_eq_true, ↓reduceIte]
    cases hfind : abs.regs.find? (fun p => p.1 == r) with
    | none => trivial
    | some p =>
        have hmem := List.mem_of_find?_eq_some hfind
        have hpredB : (p.1 == r) = true := List.find?_some (p := fun q : Reg × AbsVal => q.1 == r) hfind
        have hpred : p.1 = r := (reg_beq_eq_true_iff _ _).mp hpredB
        simpa [hpred] using hrel.regs_ok p hmem

theorem getSpill_matches {OsExt VmExt : Type} [VmMeta VmExt] {s0 s : CpuState OsExt VmExt}
    {codeBase : BitVec 64} {abs : AbsState} (hrel : OriginStateRel s0 codeBase abs s)
    (off : Int) :
    s.mem.canRead (untagAddr s0.tbi0 (s0.sp + BitVec.ofInt 64 off)) 8 = true →
    ValMatches s0 codeBase s (s.mem.read64 (untagAddr s0.tbi0 (s0.sp + BitVec.ofInt 64 off))) (abs.getSpill off) := by
  intro hcr
  unfold AbsState.getSpill
  cases hfind : abs.spills.find? (fun p => p.1 == off) with
  | none => trivial
  | some p =>
      have hmem := List.mem_of_find?_eq_some hfind
      have hpred : (p.1 == off) = true := List.find?_some (p := fun q : Int × AbsVal => q.1 == off) hfind
      have hoff : p.1 = off := beq_iff_eq.mp hpred
      obtain ⟨_, _, hunt, hval⟩ := hrel.spills_ok p hmem
      have hu0 : untagAddr s0.tbi0 (s0.sp + BitVec.ofInt 64 off) = s0.sp + BitVec.ofInt 64 off := by
        have h0 := hunt 0 (by omega)
        simpa [hoff, BitVec.add_zero] using h0
      rw [hu0] at hcr ⊢
      rw [← hoff] at hcr ⊢
      exact hval hcr

theorem OriginStateRel.weaken {OsExt VmExt : Type} [VmMeta VmExt] {s0 s : CpuState OsExt VmExt}
    {codeBase : BitVec 64} {a b : AbsState}
    (hle : a.le b = true) (hrel : OriginStateRel s0 codeBase a s) :
    OriginStateRel s0 codeBase b s := by
  simp only [AbsState.le, Bool.and_eq_true, List.all_eq_true] at hle
  rcases hle with ⟨⟨⟨hregs, hspills⟩, hfz⟩, hfc⟩
  refine ⟨hrel.tbi0_eq, ?_, ?_, ?_, ?_⟩
  · intro p hp
    exact valMatches_weaken (hregs p hp) (getReg_matches hrel p.1)
  · intro p hp
    have hleP := hspills p hp
    cases hfind : a.spills.find? (fun q => q.1 == p.1) with
    | none => rw [hfind] at hleP; cases hleP
    | some q =>
      rw [hfind] at hleP
      have hqmem := List.mem_of_find?_eq_some hfind
      have hqpred : (q.1 == p.1) = true := List.find?_some (p := fun x : Int × AbsVal => x.1 == p.1) hfind
      have hqeq : q.1 = p.1 := beq_iff_eq.mp hqpred
      obtain ⟨hb1, hb2, hunt, hval⟩ := hrel.spills_ok q hqmem
      rw [hqeq] at hb1 hb2 hunt hval
      exact ⟨hb1, hb2, hunt, fun hcr => valMatches_weaken hleP (hval hcr)⟩
  · intro r hr
    rw [hr] at hfz
    exact hrel.flagsZ_ok r (beq_iff_eq.mp hfz)
  · intro i n hcn
    rw [hcn] at hfc
    exact hrel.flagsCmp_ok i n (beq_iff_eq.mp hfc)

theorem OriginStateRel.of_mkEntry {OsExt VmExt : Type} [VmMeta VmExt] (s0 : CpuState OsExt VmExt)
    (codeBase : BitVec 64) (trackedGprs : List Nat)
    (cursors : List (Nat × Nat × Nat) := []) :
    OriginStateRel s0 codeBase (AbsState.mkEntry trackedGprs cursors) s0 := by
  have hBase : OriginStateRel s0 codeBase { regs := [(.sp, .ptr .sp 0 0)] } s0 := by
    refine ⟨rfl, ?_, (fun _ h => nomatch h), (fun _ h => nomatch h), (fun _ _ h => nomatch h)⟩
    intro p hp
    simp only [List.mem_singleton] at hp
    subst hp
    exact ⟨0, Int.le_refl _, Int.le_refl _, by simp [originBase, CpuState.readReg64]⟩
  have hStepReg : ∀ (acc : AbsState) (r : Reg) (v : AbsVal),
      AbsState.isZeroReg r = false →
      OriginStateRel s0 codeBase acc s0 →
      ValMatches s0 codeBase s0 (s0.readReg64 r) v →
      OriginStateRel s0 codeBase (acc.setReg r v) s0 := by
    intro acc r v hr hacc hv
    refine ⟨hacc.tbi0_eq, ?_, ?_, ?_, ?_⟩
    · intro p hp
      simp only [AbsState.setReg, hr, Bool.false_eq_true, ↓reduceIte] at hp
      cases v with
      | top =>
        simp only [AbsState.eraseReg, List.mem_filter] at hp
        exact hacc.regs_ok p hp.1
      | ptr _ _ _ | cursor _ | idx _ _ | constInt _ _ =>
        simp only [List.mem_cons, AbsState.eraseReg, List.mem_filter] at hp
        rcases hp with rfl | ⟨hmem, _⟩
        · exact hv
        · exact hacc.regs_ok p hmem
    · intro p hp; exact hacc.spills_ok p (by simpa [AbsState.setReg, hr] using hp)
    · intro fr hfr
      simp only [AbsState.setReg, hr, Bool.false_eq_true, ↓reduceIte] at hfr
      cases haccZ : acc.flagsZ with
      | none => rw [haccZ] at hfr; cases r <;> simp at hfr
      | some z =>
        rw [haccZ] at hfr
        cases r with
        | xzr => simp [AbsState.isZeroReg] at hr
        | sp => simp only [Option.some.injEq] at hfr; exact hacc.flagsZ_ok fr (haccZ.trans (congrArg some hfr))
        | gpr idx =>
          dsimp only at hfr
          split at hfr
          · cases hfr
          · exact hacc.flagsZ_ok fr (by rw [haccZ, hfr])
    · intro fi fn hfc
      simp only [AbsState.setReg, hr, Bool.false_eq_true, ↓reduceIte] at hfc
      cases haccC : acc.flagsCmp with
      | none => rw [haccC] at hfc; cases r <;> simp at hfc
      | some cn =>
        rw [haccC] at hfc
        cases r with
        | xzr => simp [AbsState.isZeroReg] at hr
        | sp => simp only [Option.some.injEq] at hfc; exact hacc.flagsCmp_ok fi fn (haccC.trans (congrArg some hfc))
        | gpr idx =>
          dsimp only at hfc
          split at hfc
          · cases hfc
          · exact hacc.flagsCmp_ok fi fn (by rw [haccC, hfc])
  have hFold1 : ∀ (xs : List Nat) (acc : AbsState),
      OriginStateRel s0 codeBase acc s0 →
      OriginStateRel s0 codeBase
        (xs.foldl (fun acc i =>
          if i < 31 then acc.setReg (.gpr (BitVec.ofNat 5 i)) (.ptr (.reg (BitVec.ofNat 5 i)) 0 0)
          else acc) acc) s0 := by
    intro xs
    induction xs with
    | nil => intro acc h; exact h
    | cons x rest ih =>
      intro acc hacc
      simp only [List.foldl_cons]
      apply ih
      split
      · rename_i hlt
        have hnz : AbsState.isZeroReg (.gpr (BitVec.ofNat 5 x)) = false := by
          simp only [AbsState.isZeroReg, beq_eq_false_iff_ne]
          intro h; have := congrArg BitVec.toNat h; simp [Nat.mod_eq_of_lt (by omega : x < 32)] at this; omega
        exact hStepReg acc _ _ hnz hacc ⟨0, Int.le_refl _, Int.le_refl _, by simp [originBase]⟩
      · exact hacc
  have hFold2 : ∀ (cs : List (Nat × Nat × Nat)) (acc : AbsState),
      OriginStateRel s0 codeBase acc s0 →
      OriginStateRel s0 codeBase
        (cs.foldl (fun acc (pIdx, lIdx, stride) =>
          if pIdx < 31 && lIdx < 31 then
            let p := BitVec.ofNat 5 pIdx
            let l := BitVec.ofNat 5 lIdx
            acc.setReg (.gpr p)
              (.cursor { orig := .reg p, lenReg := l, remReg := l, stride := stride, shift := 0, nz := false })
          else acc) acc) s0 := by
    intro cs
    induction cs with
    | nil => intro acc h; exact h
    | cons c rest ih =>
      rcases c with ⟨pIdx, lIdx, stride⟩
      intro acc hacc
      simp only [List.foldl_cons]
      apply ih
      split
      · rename_i hlt
        simp only [Bool.and_eq_true, decide_eq_true_eq] at hlt
        have hnz : AbsState.isZeroReg (.gpr (BitVec.ofNat 5 pIdx)) = false := by
          simp only [AbsState.isZeroReg, beq_eq_false_iff_ne]
          intro h; have := congrArg BitVec.toNat h; simp [Nat.mod_eq_of_lt (by omega : pIdx < 32)] at this; omega
        exact hStepReg acc _ _ hnz hacc
          ⟨0, by simp [originBase], (fun _ => ⟨Nat.zero_add _, (fun h => by cases h)⟩),
            (fun h => by cases h), (fun h => by cases h), Or.inl rfl⟩
      · exact hacc
  exact hFold2 cursors _ (hFold1 trackedGprs _ hBase)

end ProofLib.Arm64.Origin
