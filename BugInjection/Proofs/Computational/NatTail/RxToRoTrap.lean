/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import ProofLib
public import ProofLib.Process.StaticCarve

/-!
# `Perm.rx → Perm.ro` Non-Execution Trap & `SampleNTT` Exclusion (`NatTail.RxToRoTrap`)

Image-free semantic transfer proving that if an ELF image `img` is modified only by
marking a page-aligned `.text` sub-range `[lo, hi)` (not containing `img.entry`) as
`Perm.ro` instead of `Perm.rx` (`maskElfRo lo hi img`), then any total-correctness
proof `ProcessRunsTo Program.pureMem s0_ro onExit (fun _ => False)` on the masked
image transfers **both**:
1. `ProcessRunsTo Program.pureMem s0 onExit (fun _ => False)` on the original image, and
2. `∀ u, Steps Program.pureMem s0 u → u.status = .Running → ¬ (lo ≤ u.pc.toNat ∧ u.pc.toNat < hi)`.

This lets unmatched-panic disproofs (such as `Natural/Bug37`) exclude all 5
`libcrux_ml_kem` `SampleNTT` entry points (`¬ CliReachesSampleNttStuck elf i`) with
zero custom `ProofLib` internals and zero re-verification of `Wire` or `Protocol`.
-/

set_option autoImplicit false

public section

namespace BugInjection.Proofs.Computational.NatTail.RxToRoTrap

open Arm64
open Arm64.Process (
  ElfImage ProcessInputs ProcessOutcome ProcessRunsTo ProcessTerminatedOutcome
  STACK_BASE_MIN regionAlignedValid regionsDisjointAndAligned
)
open AtomSep (SepProp addrRangeDom codeAt memPool ptsTo sepConj)
open AtomSep.Process (staticRangeDom)

/-! ## 1. `MemRxToRo`, `StateRxToRo`, and `Aligned4Pred` -/

/-- Memory `m_ro` equals `m` everywhere outside `S`, and on every byte of `S` has
`Perm.ro` where `m` has `Perm.rx` (with identical VM metadata and byte value). -/
@[expose] def MemRxToRo (S : BitVec 64 → Bool) (m_ro m : Memory) : Prop :=
  ∀ a : BitVec 64,
    (S a = false → m_ro.cells a = m.cells a) ∧
    (S a = true → ∃ vm b,
      m_ro.cells a = some (some (Perm.ro, vm), b) ∧
      m.cells a = some (some (Perm.rx, vm), b))

/-- Two machine states are identical on every non-memory field and related by
`MemRxToRo S` on `.mem`. -/
@[expose] def StateRxToRo (S : BitVec 64 → Bool) (s_ro s : State) : Prop :=
  ∃ m, s = { s_ro with mem := m } ∧ MemRxToRo S s_ro.mem m

/-- A byte-address predicate `S` is constant across every 4-byte aligned instruction
word `[pc, pc + 4)`. -/
@[expose] def Aligned4Pred (S : BitVec 64 → Bool) : Prop :=
  ∀ pc : BitVec 64, pc.toNat % 4 = 0 → ∀ k < 4, S (pc + BitVec.ofNat 64 k) = S pc

/-- Half-open address mask `[lo, hi)` matching `staticRangeDom lo hi`. -/
@[expose] def rangeMask (lo hi : Nat) : BitVec 64 → Bool :=
  fun a => decide (lo ≤ a.toNat ∧ a.toNat < hi)

theorem aligned4Pred_rangeMask {lo hi : Nat} (hlo : lo % 4 = 0) (hhi : hi % 4 = 0) :
    Aligned4Pred (rangeMask lo hi) := by
  intro pc hpc k hk
  have hlt : pc.toNat + k < 2 ^ 64 := by
    have hpc_lt := pc.isLt
    omega
  have hadd : (pc + BitVec.ofNat 64 k).toNat = pc.toNat + k := by
    rw [BitVec.toNat_add, BitVec.toNat_ofNat,
      Nat.mod_eq_of_lt (by omega : k < 2 ^ 64), Nat.mod_eq_of_lt hlt]
  unfold rangeMask
  rw [hadd]
  apply Bool.eq_iff_iff.mpr
  simp only [decide_eq_true_eq]
  omega

/-! ## 2. `MemRxToRo` Read, Permission, and Mutator Lemmas -/

namespace MemRxToRo

theorem read8_eq {S : BitVec 64 → Bool} {m_ro m : Memory}
    (hm : MemRxToRo S m_ro m) (a : BitVec 64) : m_ro.read8 a = m.read8 a := by
  cases hs : S a with
  | false => simp [Mem.read8, (hm a).1 hs]
  | true =>
    obtain ⟨vm, b, h1, h2⟩ := (hm a).2 hs
    simp [Mem.read8, h1, h2]

theorem read16_eq {S : BitVec 64 → Bool} {m_ro m : Memory}
    (hm : MemRxToRo S m_ro m) (a : BitVec 64) : m_ro.read16 a = m.read16 a := by
  simp [Mem.read16, hm.read8_eq]

theorem read32_eq {S : BitVec 64 → Bool} {m_ro m : Memory}
    (hm : MemRxToRo S m_ro m) (a : BitVec 64) : m_ro.read32 a = m.read32 a := by
  simp [Mem.read32, hm.read8_eq]

theorem read64_eq {S : BitVec 64 → Bool} {m_ro m : Memory}
    (hm : MemRxToRo S m_ro m) (a : BitVec 64) : m_ro.read64 a = m.read64 a := by
  simp [Mem.read64, hm.read8_eq]

theorem read128_eq {S : BitVec 64 → Bool} {m_ro m : Memory}
    (hm : MemRxToRo S m_ro m) (a : BitVec 64) : m_ro.read128 a = m.read128 a := by
  simp [Mem.read128, hm.read64_eq]

theorem readSized_eq {S : BitVec 64 → Bool} {m_ro m : Memory}
    (hm : MemRxToRo S m_ro m) (sz : MemWidth) (signed : Bool) (a : BitVec 64) :
    m_ro.readSized sz signed a = m.readSized sz signed a := by
  cases sz <;> simp [Mem.readSized, hm.read8_eq, hm.read16_eq, hm.read32_eq, hm.read64_eq]

theorem readSimdSized_eq {S : BitVec 64 → Bool} {m_ro m : Memory}
    (hm : MemRxToRo S m_ro m) (sz : SimdMemSize) (a : BitVec 64) :
    m_ro.readSimdSized sz a = m.readSimdSized sz a := by
  cases sz <;>
    simp [Mem.readSimdSized, hm.read8_eq, hm.read16_eq, hm.read32_eq, hm.read64_eq, hm.read128_eq]

theorem readBytes_eq {S : BitVec 64 → Bool} {m_ro m : Memory}
    (hm : MemRxToRo S m_ro m) : ∀ (a : BitVec 64) (n : Nat),
      m_ro.readBytes a n = m.readBytes a n
  | _, 0 => rfl
  | a, n + 1 => by simp [Mem.readBytes, hm.read8_eq, hm.readBytes_eq (a + 1#64) n]

theorem metaReadable_eq {S : BitVec 64 → Bool} {m_ro m : Memory}
    (hm : MemRxToRo S m_ro m) (a : BitVec 64) :
    m_ro.metaReadable a = m.metaReadable a := by
  cases hs : S a with
  | false => simp [Mem.metaReadable, (hm a).1 hs]
  | true =>
    obtain ⟨vm, b, h1, h2⟩ := (hm a).2 hs
    simp [Mem.metaReadable, h1, h2]

theorem isLazyFree_eq {S : BitVec 64 → Bool} {m_ro m : Memory}
    (hm : MemRxToRo S m_ro m) (a : BitVec 64) :
    m_ro.isLazyFree a = m.isLazyFree a := by
  cases hs : S a with
  | false => simp [Mem.isLazyFree, (hm a).1 hs]
  | true =>
    obtain ⟨vm, b, h1, h2⟩ := (hm a).2 hs
    simp [Mem.isLazyFree, h1, h2]

theorem isAnon_eq {S : BitVec 64 → Bool} {m_ro m : Memory}
    (hm : MemRxToRo S m_ro m) (a : BitVec 64) :
    m_ro.isAnon a = m.isAnon a := by
  cases hs : S a with
  | false => simp [Mem.isAnon, (hm a).1 hs]
  | true =>
    obtain ⟨vm, b, h1, h2⟩ := (hm a).2 hs
    simp [Mem.isAnon, h1, h2]

theorem perm_pred_eq {S : BitVec 64 → Bool} {m_ro m : Memory}
    (hm : MemRxToRo S m_ro m) {p : Option Perm → Bool}
    (hro : p (some Perm.ro) = p (some Perm.rx)) (a : BitVec 64) :
    p (m_ro.perm a) = p (m.perm a) := by
  cases hs : S a with
  | false => simp [Mem.perm, (hm a).1 hs]
  | true =>
    obtain ⟨vm, b, h1, h2⟩ := (hm a).2 hs
    simp [Mem.perm, h1, h2, hro]

theorem allPerm_eq {S : BitVec 64 → Bool} {m_ro m : Memory}
    (hm : MemRxToRo S m_ro m) {p : Option Perm → Bool}
    (hro : p (some Perm.ro) = p (some Perm.rx)) :
    ∀ (a : BitVec 64) (n : Nat), m_ro.allPerm p a n = m.allPerm p a n
  | _, 0 => rfl
  | a, n + 1 => by
    simp [Mem.allPerm, hm.perm_pred_eq hro a, hm.allPerm_eq hro (a + 1#64) n]

theorem countPerm_eq {S : BitVec 64 → Bool} {m_ro m : Memory}
    (hm : MemRxToRo S m_ro m) {p : Option Perm → Bool}
    (hro : p (some Perm.ro) = p (some Perm.rx)) :
    ∀ (a : BitVec 64) (n : Nat), m_ro.countPerm p a n = m.countPerm p a n
  | _, 0 => rfl
  | a, n + 1 => by
    simp [Mem.countPerm, hm.perm_pred_eq hro a, hm.countPerm_eq hro (a + 1#64) n]

theorem allMetaReadable_eq {S : BitVec 64 → Bool} {m_ro m : Memory}
    (hm : MemRxToRo S m_ro m) :
    ∀ (a : BitVec 64) (n : Nat), m_ro.allMetaReadable a n = m.allMetaReadable a n
  | _, 0 => rfl
  | a, n + 1 => by
    simp [Mem.allMetaReadable, hm.metaReadable_eq a, hm.allMetaReadable_eq (a + 1#64) n]

theorem allAnon_eq {S : BitVec 64 → Bool} {m_ro m : Memory}
    (hm : MemRxToRo S m_ro m) :
    ∀ (a : BitVec 64) (n : Nat), m_ro.allAnon a n = m.allAnon a n
  | _, 0 => rfl
  | a, n + 1 => by
    simp [Mem.allAnon, hm.isAnon_eq a, hm.allAnon_eq (a + 1#64) n]

theorem canRead_eq {S : BitVec 64 → Bool} {m_ro m : Memory}
    (hm : MemRxToRo S m_ro m) (a : BitVec 64) (n : Nat) :
    m_ro.canRead a n = m.canRead a n := by
  simp [Mem.canRead, hm.allPerm_eq (p := (·.r)) rfl, hm.allMetaReadable_eq]

theorem canWrite_eq {S : BitVec 64 → Bool} {m_ro m : Memory}
    (hm : MemRxToRo S m_ro m) (a : BitVec 64) (n : Nat) :
    m_ro.canWrite a n = m.canWrite a n :=
  hm.allPerm_eq (p := fun p => p.w && !p.x) rfl a n

theorem canMap_eq {S : BitVec 64 → Bool} {m_ro m : Memory}
    (hm : MemRxToRo S m_ro m) (a : BitVec 64) (n : Nat) :
    m_ro.canMap a n = m.canMap a n :=
  hm.allPerm_eq (p := fun p => !p.mapped) rfl a n

theorem countRw_eq {S : BitVec 64 → Bool} {m_ro m : Memory}
    (hm : MemRxToRo S m_ro m) (a : BitVec 64) (n : Nat) :
    m_ro.countRw a n = m.countRw a n :=
  hm.countPerm_eq (p := (· == some Perm.rw)) rfl a n

theorem perm_r_eq {S : BitVec 64 → Bool} {m_ro m : Memory}
    (hm : MemRxToRo S m_ro m) (a : BitVec 64) : (m_ro.perm a).r = (m.perm a).r :=
  hm.perm_pred_eq (p := (·.r)) rfl a

theorem perm_mapped_eq {S : BitVec 64 → Bool} {m_ro m : Memory}
    (hm : MemRxToRo S m_ro m) (a : BitVec 64) :
    (m_ro.perm a).mapped = (m.perm a).mapped :=
  hm.perm_pred_eq (p := (·.mapped)) rfl a

theorem perm_frozen_eq {S : BitVec 64 → Bool} {m_ro m : Memory}
    (hm : MemRxToRo S m_ro m) (a : BitVec 64) :
    (m_ro.perm a).frozen = (m.perm a).frozen :=
  hm.perm_pred_eq (p := (·.frozen)) rfl a

theorem validMmapAddr_iff {S : BitVec 64 → Bool} {m_ro m : Memory}
    (hm : MemRxToRo S m_ro m) (base : BitVec 64) (size : Nat) :
    ValidMmapAddr m_ro base size ↔ ValidMmapAddr m base size := by
  simp [ValidMmapAddr, hm.canMap_eq]

theorem write8 {S : BitVec 64 → Bool} {m_ro m : Memory}
    (hm : MemRxToRo S m_ro m) (addr : BitVec 64) (val : BitVec 8) :
    MemRxToRo S (m_ro.write8 addr val) (m.write8 addr val) := by
  intro a
  by_cases ha : a = addr
  · subst ha
    constructor
    · intro hs; simp [Mem.write8, (hm a).1 hs]
    · intro hs
      obtain ⟨vm, b, h1, h2⟩ := (hm a).2 hs
      exact ⟨VmMeta.onWrite vm, val, by simp [Mem.write8, h1], by simp [Mem.write8, h2]⟩
  · constructor
    · intro hs; simp [Mem.write8, ha, (hm a).1 hs]
    · intro hs
      obtain ⟨vm, b, h1, h2⟩ := (hm a).2 hs
      exact ⟨vm, b, by simp [Mem.write8, ha, h1], by simp [Mem.write8, ha, h2]⟩

theorem write16 {S : BitVec 64 → Bool} {m_ro m : Memory}
    (hm : MemRxToRo S m_ro m) (addr : BitVec 64) (val : BitVec 16) :
    MemRxToRo S (m_ro.write16 addr val) (m.write16 addr val) :=
  (hm.write8 _ _).write8 _ _

theorem write32 {S : BitVec 64 → Bool} {m_ro m : Memory}
    (hm : MemRxToRo S m_ro m) (addr : BitVec 64) (val : BitVec 32) :
    MemRxToRo S (m_ro.write32 addr val) (m.write32 addr val) :=
  (((hm.write8 _ _).write8 _ _).write8 _ _).write8 _ _

theorem write64 {S : BitVec 64 → Bool} {m_ro m : Memory}
    (hm : MemRxToRo S m_ro m) (addr : BitVec 64) (val : BitVec 64) :
    MemRxToRo S (m_ro.write64 addr val) (m.write64 addr val) :=
  (((((((hm.write8 _ _).write8 _ _).write8 _ _).write8 _ _).write8 _ _).write8 _ _).write8
    _ _).write8 _ _

theorem write128 {S : BitVec 64 → Bool} {m_ro m : Memory}
    (hm : MemRxToRo S m_ro m) (addr : BitVec 64) (val : BitVec 128) :
    MemRxToRo S (m_ro.write128 addr val) (m.write128 addr val) :=
  (hm.write64 _ _).write64 _ _

theorem writeSized {S : BitVec 64 → Bool} {m_ro m : Memory}
    (hm : MemRxToRo S m_ro m) (sz : MemWidth) (addr : BitVec 64) (val : BitVec 64) :
    MemRxToRo S (m_ro.writeSized sz addr val) (m.writeSized sz addr val) := by
  cases sz
  · exact hm.write8 _ _
  · exact hm.write16 _ _
  · exact hm.write32 _ _
  · exact hm.write64 _ _

theorem writeSimdSized {S : BitVec 64 → Bool} {m_ro m : Memory}
    (hm : MemRxToRo S m_ro m) (sz : SimdMemSize) (addr : BitVec 64) (val : BitVec 128) :
    MemRxToRo S (m_ro.writeSimdSized sz addr val) (m.writeSimdSized sz addr val) := by
  cases sz
  · exact hm.write8 _ _
  · exact hm.write16 _ _
  · exact hm.write32 _ _
  · exact hm.write64 _ _
  · exact hm.write128 _ _

theorem writeBytes {S : BitVec 64 → Bool} {m_ro m : Memory}
    (hm : MemRxToRo S m_ro m) (addr : BitVec 64) (bs : List (BitVec 8)) :
    MemRxToRo S (m_ro.writeBytes addr bs) (m.writeBytes addr bs) := by
  induction bs generalizing m_ro m addr with
  | nil => exact hm
  | cons b rest ih => exact ih (hm.write8 addr b) (addr + 1#64)

theorem simdStoreRegs {S : BitVec 64 → Bool}
    (sz : SimdMemSize) (readV : BitVec 5 → BitVec 128) :
    ∀ (k : Nat) (vt : BitVec 5) (ea : BitVec 64) {m_ro m : Memory},
      MemRxToRo S m_ro m →
      MemRxToRo S (Arm64.simdStoreRegs sz readV k vt ea m_ro)
        (Arm64.simdStoreRegs sz readV k vt ea m)
  | 0, _, _, _, _, hm => hm
  | k + 1, vt, ea, _, _, hm =>
    simdStoreRegs sz readV k (vt + 1#5) (ea + BitVec.ofNat 64 sz.bytes)
      (hm.writeSimdSized sz ea (readV vt))

theorem mapZero {S : BitVec 64 → Bool} {m_ro m : Memory}
    (hm : MemRxToRo S m_ro m) (base : BitVec 64) (len : Nat) :
    MemRxToRo S (m_ro.mapZero base len) (m.mapZero base len) := by
  intro a
  constructor
  · intro hs
    have hp : m_ro.perm a = m.perm a := by simp [Mem.perm, (hm a).1 hs]
    simp only [Mem.mapZero, hp, (hm a).1 hs]
  · intro hs
    obtain ⟨vm, b, h1, h2⟩ := (hm a).2 hs
    have hp1 : m_ro.perm a = some Perm.ro := by simp [Mem.perm, h1]
    have hp2 : m.perm a = some Perm.rx := by simp [Mem.perm, h2]
    exact ⟨vm, b, by simp [Mem.mapZero, hp1, h1], by simp [Mem.mapZero, hp2, h2]⟩

theorem unmapNonFrozen {S : BitVec 64 → Bool} {m_ro m : Memory}
    (hm : MemRxToRo S m_ro m) (base : BitVec 64) (len : Nat) :
    MemRxToRo S (m_ro.unmapNonFrozen base len) (m.unmapNonFrozen base len) := by
  intro a
  constructor
  · intro hs
    simp only [Mem.unmapNonFrozen, hm.perm_frozen_eq a, (hm a).1 hs]
  · intro hs
    obtain ⟨vm, b, h1, h2⟩ := (hm a).2 hs
    have hf1 : (m_ro.perm a).frozen = true := by simp [Mem.perm, h1]; decide
    have hf2 : (m.perm a).frozen = true := by simp [Mem.perm, h2]; decide
    exact ⟨vm, b, by simp [Mem.unmapNonFrozen, hf1, h1],
      by simp [Mem.unmapNonFrozen, hf2, h2]⟩

theorem setPermNonFrozen {S : BitVec 64 → Bool} {m_ro m : Memory}
    (hm : MemRxToRo S m_ro m) (base : BitVec 64) (len : Nat) (p : Perm) :
    MemRxToRo S (m_ro.setPermNonFrozen base len p) (m.setPermNonFrozen base len p) := by
  intro a
  constructor
  · intro hs
    simp only [Mem.setPermNonFrozen, hm.perm_mapped_eq a, hm.perm_frozen_eq a,
      hm.isLazyFree_eq a, hm.isAnon_eq a, hm.read8_eq a, (hm a).1 hs]
  · intro hs
    obtain ⟨vm, b, h1, h2⟩ := (hm a).2 hs
    have hf1 : (m_ro.perm a).frozen = true := by simp [Mem.perm, h1]; decide
    have hf2 : (m.perm a).frozen = true := by simp [Mem.perm, h2]; decide
    exact ⟨vm, b, by simp [Mem.setPermNonFrozen, hf1, h1],
      by simp [Mem.setPermNonFrozen, hf2, h2]⟩

theorem zeroNonFrozen {S : BitVec 64 → Bool} {m_ro m : Memory}
    (hm : MemRxToRo S m_ro m) (base : BitVec 64) (len : Nat) :
    MemRxToRo S (m_ro.zeroNonFrozen base len) (m.zeroNonFrozen base len) := by
  intro a
  constructor
  · intro hs
    have hp : m_ro.perm a = m.perm a := by simp [Mem.perm, (hm a).1 hs]
    simp only [Mem.zeroNonFrozen, hp, hm.isAnon_eq a, (hm a).1 hs]
  · intro hs
    obtain ⟨vm, b, h1, h2⟩ := (hm a).2 hs
    have hf1 : (m_ro.perm a).frozen = true := by simp [Mem.perm, h1]; decide
    have hf2 : (m.perm a).frozen = true := by simp [Mem.perm, h2]; decide
    exact ⟨vm, b, by simp [Mem.zeroNonFrozen, hf1, h1],
      by simp [Mem.zeroNonFrozen, hf2, h2]⟩

theorem madvFreeNonFrozen {S : BitVec 64 → Bool} {m_ro m : Memory}
    (hm : MemRxToRo S m_ro m) (base : BitVec 64) (len : Nat) :
    MemRxToRo S (m_ro.madvFreeNonFrozen base len) (m.madvFreeNonFrozen base len) := by
  intro a
  constructor
  · intro hs
    have hp : m_ro.perm a = m.perm a := by simp [Mem.perm, (hm a).1 hs]
    simp only [Mem.madvFreeNonFrozen, hp, hm.isAnon_eq a, hm.read8_eq a, (hm a).1 hs]
  · intro hs
    obtain ⟨vm, b, h1, h2⟩ := (hm a).2 hs
    have hf1 : (m_ro.perm a).frozen = true := by simp [Mem.perm, h1]; decide
    have hf2 : (m.perm a).frozen = true := by simp [Mem.perm, h2]; decide
    exact ⟨vm, b, by simp [Mem.madvFreeNonFrozen, hf1, h1],
      by simp [Mem.madvFreeNonFrozen, hf2, h2]⟩

theorem remapRw {S : BitVec 64 → Bool} {m_ro m : Memory}
    (hm : MemRxToRo S m_ro m) (oldBase : BitVec 64) (oldSize : Nat)
    (newBase : BitVec 64) (newSize : Nat) :
    MemRxToRo S (m_ro.remapRw oldBase oldSize newBase newSize)
      (m.remapRw oldBase oldSize newBase newSize) := by
  intro a
  constructor
  · intro hs
    simp only [Mem.remapRw, hm.perm_frozen_eq a, hm.read8_eq, hm.isLazyFree_eq,
      hm.isAnon_eq, (hm a).1 hs]
  · intro hs
    obtain ⟨vm, b, h1, h2⟩ := (hm a).2 hs
    have hf1 : (m_ro.perm a).frozen = true := by simp [Mem.perm, h1]; decide
    have hf2 : (m.perm a).frozen = true := by simp [Mem.perm, h2]; decide
    exact ⟨vm, b, by simp [Mem.remapRw, hf1, h1], by simp [Mem.remapRw, hf2, h2]⟩

theorem fetchMem_eq_of_not_S {S : BitVec 64 → Bool} {m_ro m : Memory}
    (hS4 : Aligned4Pred S) (hm : MemRxToRo S m_ro m) {pc : BitVec 64}
    (hnot : S pc = false) :
    Program.pureMem.fetchMem m_ro pc = Program.pureMem.fetchMem m pc := by
  unfold CpuProgram.fetchMem
  by_cases hal : pc.toNat % 4 ≠ 0
  · simp [hal]
  · simp only [hal, ↓reduceIte]
    have hal0 : pc.toNat % 4 = 0 := Classical.not_not.mp hal
    have hc : ∀ k < 4, m_ro.cells (pc + BitVec.ofNat 64 k) = m.cells (pc + BitVec.ofNat 64 k) :=
      fun k hk => (hm _).1 (by rw [hS4 pc hal0 k hk, hnot])
    have hp : ∀ k < 4, m_ro.perm (pc + BitVec.ofNat 64 k) = m.perm (pc + BitVec.ofNat 64 k) :=
      fun k hk => by simp [Mem.perm, hc k hk]
    have hexec : m_ro.canExec pc 4 = m.canExec pc 4 := by
      have hp0 := hp 0 (by decide)
      have hp1 := hp 1 (by decide)
      have hp2 := hp 2 (by decide)
      have hp3 := hp 3 (by decide)
      simp only [BitVec.add_zero] at hp0
      have h2 : pc + 1#64 + 1#64 = pc + 2#64 := by bv_omega
      have h3 : pc + 2#64 + 1#64 = pc + 3#64 := by bv_omega
      simp only [Mem.canExec, Mem.allPerm, h2, h3, hp0, hp1, hp2, hp3]
    rw [hexec, hm.read32_eq]

theorem fetchMem_none_of_S {S : BitVec 64 → Bool} {m_ro m : Memory}
    (hm : MemRxToRo S m_ro m) {pc : BitVec 64} (hs : S pc = true) :
    Program.pureMem.fetchMem m_ro pc = none := by
  obtain ⟨vm, b, h1, _⟩ := (hm pc).2 hs
  have hx : (m_ro.perm pc).x = false := by simp [Mem.perm, h1]; decide
  have hcan : m_ro.canExec pc 4 = false := by simp [Mem.canExec, Mem.allPerm, hx]
  unfold CpuProgram.fetchMem
  split
  · rfl
  · simp [hcan]

end MemRxToRo

/-! ## 3. Instruction Execution (`execInstPure`) Preserves `StateRxToRo` -/

private theorem stateRxToRo_ite {S : BitVec 64 → Bool} {c : Prop} [Decidable c]
    {a1 a2 b1 b2 : State} (ha : StateRxToRo S a1 a2) (hb : StateRxToRo S b1 b2) :
    StateRxToRo S (if c then a1 else b1) (if c then a2 else b2) := by
  by_cases h : c <;> simp [h, ha, hb]

private theorem stateRxToRo_setMem {S : BitVec 64 → Bool} {s_ro s : State}
    {m1 m2 : Memory} (hrel : StateRxToRo S s_ro s) (hm : MemRxToRo S m1 m2) :
    StateRxToRo S (s_ro.setMem m1) (s.setMem m2) := by
  rcases hrel with ⟨_, rfl, _⟩
  exact ⟨m2, rfl, hm⟩

private theorem stateRxToRo_writeReg {S : BitVec 64 → Bool} {s_ro s : State}
    (w : Width) (rd : Reg) (val : BitVec 64) (hrel : StateRxToRo S s_ro s) :
    StateRxToRo S (s_ro.writeReg w rd val) (s.writeReg w rd val) := by
  rcases hrel with ⟨m, rfl, hm⟩
  cases w <;> cases rd <;> exact ⟨m, rfl, hm⟩

private theorem stateRxToRo_writeReg64 {S : BitVec 64 → Bool} {s_ro s : State}
    (rd : Reg) (val : BitVec 64) (hrel : StateRxToRo S s_ro s) :
    StateRxToRo S (s_ro.writeReg64 rd val) (s.writeReg64 rd val) := by
  rcases hrel with ⟨m, rfl, hm⟩
  cases rd <;> exact ⟨m, rfl, hm⟩

private theorem stateRxToRo_writeReg32 {S : BitVec 64 → Bool} {s_ro s : State}
    (rd : Reg) (val : BitVec 32) (hrel : StateRxToRo S s_ro s) :
    StateRxToRo S (s_ro.writeReg32 rd val) (s.writeReg32 rd val) := by
  rcases hrel with ⟨m, rfl, hm⟩
  cases rd <;> exact ⟨m, rfl, hm⟩

private theorem stateRxToRo_writeVReg128 {S : BitVec 64 → Bool} {s_ro s : State}
    (rd : VReg) (val : BitVec 128) (hrel : StateRxToRo S s_ro s) :
    StateRxToRo S (s_ro.writeVReg128 rd val) (s.writeVReg128 rd val) := by
  rcases hrel with ⟨m, rfl, hm⟩; exact ⟨m, rfl, hm⟩

private theorem stateRxToRo_advancePC {S : BitVec 64 → Bool} {s_ro s : State}
    (hrel : StateRxToRo S s_ro s) : StateRxToRo S s_ro.advancePC s.advancePC := by
  rcases hrel with ⟨m, rfl, hm⟩; exact ⟨m, rfl, hm⟩

private theorem stateRxToRo_setStatus {S : BitVec 64 → Bool} {s_ro s : State}
    (st : ExecStatus) (hrel : StateRxToRo S s_ro s) :
    StateRxToRo S (s_ro.setStatus st) (s.setStatus st) := by
  rcases hrel with ⟨m, rfl, hm⟩; exact ⟨m, rfl, hm⟩

private theorem stateRxToRo_stepExclOracle {S : BitVec 64 → Bool} {s_ro s : State}
    (hrel : StateRxToRo S s_ro s) :
    StateRxToRo S s_ro.stepExclOracle s.stepExclOracle := by
  rcases hrel with ⟨m, rfl, hm⟩; exact ⟨m, rfl, hm⟩

private theorem simdLoadRegs_rxToRo {S : BitVec 64 → Bool}
    (sz : SimdMemSize) {m_ro m : Memory} (hm : MemRxToRo S m_ro m) :
    ∀ (k : Nat) (vt : VReg) (ea : BitVec 64) {s_ro s : State},
      StateRxToRo S s_ro s →
      StateRxToRo S (Arm64.simdLoadRegs sz m_ro k vt ea s_ro)
        (Arm64.simdLoadRegs sz m k vt ea s)
  | 0, _, _, _, _, hrel => hrel
  | k + 1, vt, ea, _, _, hrel => by
    unfold Arm64.simdLoadRegs
    rw [hm.readSimdSized_eq sz ea]
    exact simdLoadRegs_rxToRo sz hm k (vt + 1#5) (ea + BitVec.ofNat 64 sz.bytes)
      (stateRxToRo_writeVReg128 vt _ hrel)

private theorem writeback_rxToRo {S : BitVec 64 → Bool}
    (wb : Option (Reg × BitVec 64)) {s_ro s : State} (hrel : StateRxToRo S s_ro s) :
    StateRxToRo S
      (match wb with | some (rn, newBase) => s_ro.writeReg64 rn newBase | none => s_ro)
      (match wb with | some (rn, newBase) => s.writeReg64 rn newBase | none => s) := by
  cases wb with
  | none => exact hrel
  | some p => exact stateRxToRo_writeReg64 p.1 p.2 hrel

private theorem execLdr_rxToRo {S : BitVec 64 → Bool} (w : Width) (sz : MemWidth)
    (signed : Bool) (rt : Reg) (addr : AddrMode) {s_ro s : State}
    (hrel : StateRxToRo S s_ro s) :
    StateRxToRo S (execLdr w sz signed rt addr s_ro) (execLdr w sz signed rt addr s) := by
  have hrel0 := hrel
  rcases hrel with ⟨m, rfl, hm⟩
  have hsp : checkAddrSPAligned { s_ro with mem := m } addr = checkAddrSPAligned s_ro addr := by
    cases addr <;> rfl
  have haddr : evalAddrMode { s_ro with mem := m } addr = evalAddrMode s_ro addr := by
    cases addr <;> rfl
  unfold execLdr
  rw [hsp, haddr]
  apply stateRxToRo_ite
  · exact stateRxToRo_setStatus _ hrel0
  · rcases evalAddrMode s_ro addr with ⟨ea, wb⟩
    dsimp only
    rw [hm.canRead_eq, hm.readSized_eq]
    apply stateRxToRo_ite
    · exact stateRxToRo_setStatus _ hrel0
    · exact stateRxToRo_advancePC (stateRxToRo_writeReg _ _ _ (writeback_rxToRo wb hrel0))

private theorem execStr_rxToRo {S : BitVec 64 → Bool} (sz : MemWidth)
    (rt : Reg) (addr : AddrMode) {s_ro s : State}
    (hrel : StateRxToRo S s_ro s) :
    StateRxToRo S (execStr sz rt addr s_ro) (execStr sz rt addr s) := by
  have hrel0 := hrel
  rcases hrel with ⟨m, rfl, hm⟩
  have hsp : checkAddrSPAligned { s_ro with mem := m } addr = checkAddrSPAligned s_ro addr := by
    cases addr <;> rfl
  have haddr : evalAddrMode { s_ro with mem := m } addr = evalAddrMode s_ro addr := by
    cases addr <;> rfl
  unfold execStr
  rw [hsp, haddr]
  apply stateRxToRo_ite
  · exact stateRxToRo_setStatus _ hrel0
  · rcases evalAddrMode s_ro addr with ⟨ea, wb⟩
    dsimp only
    rw [hm.canWrite_eq]
    apply stateRxToRo_ite
    · exact stateRxToRo_setStatus _ hrel0
    · exact stateRxToRo_advancePC
        (writeback_rxToRo wb (stateRxToRo_setMem hrel0 (hm.writeSized _ _ _)))

private theorem execLdp_rxToRo {S : BitVec 64 → Bool} (w : Width) (signed : Bool)
    (rt1 rt2 : Reg) (addr : AddrMode) {s_ro s : State}
    (hrel : StateRxToRo S s_ro s) :
    StateRxToRo S (execLdp w signed rt1 rt2 addr s_ro) (execLdp w signed rt1 rt2 addr s) := by
  have hrel0 := hrel
  rcases hrel with ⟨m, rfl, hm⟩
  have hsp : checkAddrSPAligned { s_ro with mem := m } addr = checkAddrSPAligned s_ro addr := by
    cases addr <;> rfl
  have haddr : evalAddrMode { s_ro with mem := m } addr = evalAddrMode s_ro addr := by
    cases addr <;> rfl
  unfold execLdp
  rw [hsp, haddr]
  apply stateRxToRo_ite
  · exact stateRxToRo_setStatus _ hrel0
  · rcases evalAddrMode s_ro addr with ⟨ea, wb⟩
    dsimp only
    rw [hm.canRead_eq, hm.canRead_eq, hm.readSized_eq, hm.readSized_eq]
    apply stateRxToRo_ite
    · exact stateRxToRo_setStatus _ hrel0
    · exact stateRxToRo_advancePC
        (stateRxToRo_writeReg _ _ _ (stateRxToRo_writeReg _ _ _ (writeback_rxToRo wb hrel0)))

private theorem execStp_rxToRo {S : BitVec 64 → Bool} (w : Width)
    (rt1 rt2 : Reg) (addr : AddrMode) {s_ro s : State}
    (hrel : StateRxToRo S s_ro s) :
    StateRxToRo S (execStp w rt1 rt2 addr s_ro) (execStp w rt1 rt2 addr s) := by
  have hrel0 := hrel
  rcases hrel with ⟨m, rfl, hm⟩
  have hsp : checkAddrSPAligned { s_ro with mem := m } addr = checkAddrSPAligned s_ro addr := by
    cases addr <;> rfl
  have haddr : evalAddrMode { s_ro with mem := m } addr = evalAddrMode s_ro addr := by
    cases addr <;> rfl
  unfold execStp
  rw [hsp, haddr]
  apply stateRxToRo_ite
  · exact stateRxToRo_setStatus _ hrel0
  · rcases evalAddrMode s_ro addr with ⟨ea, wb⟩
    dsimp only
    rw [hm.canWrite_eq, hm.canWrite_eq]
    apply stateRxToRo_ite
    · exact stateRxToRo_setStatus _ hrel0
    · exact stateRxToRo_advancePC
        (writeback_rxToRo wb (stateRxToRo_setMem hrel0
          ((hm.writeSized _ _ _).writeSized _ _ _)))

private def withMem (s : State) (m : Memory) : State := { s with mem := m }

private theorem withMem_pc (s : State) (m : Memory) : (withMem s m).pc = s.pc := rfl
private theorem withMem_sp (s : State) (m : Memory) : (withMem s m).sp = s.sp := rfl
private theorem withMem_pstate (s : State) (m : Memory) : (withMem s m).pstate = s.pstate := rfl
private theorem withMem_tpidrEl0 (s : State) (m : Memory) : (withMem s m).tpidrEl0 = s.tpidrEl0 := rfl
private theorem withMem_fpsr (s : State) (m : Memory) : (withMem s m).fpsr = s.fpsr := rfl
private theorem withMem_dit (s : State) (m : Memory) : (withMem s m).dit = s.dit := rfl
private theorem withMem_status (s : State) (m : Memory) : (withMem s m).status = s.status := rfl
private theorem withMem_regs (s : State) (m : Memory) : (withMem s m).regs = s.regs := rfl
private theorem withMem_vregs (s : State) (m : Memory) : (withMem s m).vregs = s.vregs := rfl
private theorem withMem_os (s : State) (m : Memory) : (withMem s m).os = s.os := rfl
private theorem withMem_exclFails (s : State) (m : Memory) : (withMem s m).exclFails = s.exclFails := rfl
private theorem withMem_upd_status (s : State) (m : Memory) (st : ExecStatus) :
    { withMem s m with status := st } = withMem { s with status := st } m := rfl
private theorem withMem_upd_dit (s : State) (m : Memory) (d : Bool) :
    { withMem s m with dit := d } = withMem { s with dit := d } m := rfl
private theorem withMem_upd_pstate (s : State) (m : Memory) (p : PState) :
    { withMem s m with pstate := p } = withMem { s with pstate := p } m := rfl
private theorem withMem_upd_fpsr (s : State) (m : Memory) (f : BitVec 32) :
    { withMem s m with fpsr := f } = withMem { s with fpsr := f } m := rfl
private theorem withMem_upd_tpidr (s : State) (m : Memory) (t : BitVec 64) :
    { withMem s m with tpidrEl0 := t } = withMem { s with tpidrEl0 := t } m := rfl

private theorem withMem_readReg (s : State) (m : Memory) (w : Width) (r : Reg) :
    (withMem s m).readReg w r = s.readReg w r := rfl
private theorem withMem_readReg64 (s : State) (m : Memory) (r : Reg) :
    (withMem s m).readReg64 r = s.readReg64 r := rfl
private theorem withMem_readReg32 (s : State) (m : Memory) (r : Reg) :
    (withMem s m).readReg32 r = s.readReg32 r := rfl
private theorem withMem_readVReg128 (s : State) (m : Memory) (v : VReg) :
    (withMem s m).readVReg128 v = s.readVReg128 v := rfl
private theorem withMem_readVReg64 (s : State) (m : Memory) (v : VReg) :
    (withMem s m).readVReg64 v = s.readVReg64 v := rfl
private theorem withMem_readVReg32 (s : State) (m : Memory) (v : VReg) :
    (withMem s m).readVReg32 v = s.readVReg32 v := rfl
private theorem withMem_writeReg (s : State) (m : Memory) (w : RegWidth) (r : Reg) (v : BitVec 64) :
    (withMem s m).writeReg w r v = withMem (s.writeReg w r v) m := by
  unfold CpuState.writeReg withMem; split <;> rfl
private theorem withMem_advancePC (s : State) (m : Memory) :
    (withMem s m).advancePC = withMem s.advancePC m := rfl
private theorem withMem_setPState (s : State) (m : Memory) (p : PState) :
    (withMem s m).setPState p = withMem (s.setPState p) m := rfl

private theorem withMem_ite_congr {c1 c2 : Prop} {d1 : Decidable c1} {d2 : Decidable c2}
    {a1 a2 b1 b2 : State} {m : Memory}
    (hc : c1 = c2) (ha : a1 = withMem a2 m) (hb : b1 = withMem b2 m) :
    @ite State c1 d1 a1 b1 = withMem (@ite State c2 d2 a2 b2) m := by
  subst hc; by_cases h : c1 <;> simp [h, ha, hb]

private theorem withMem_advancePC_congr {s1 s2 : State} {m : Memory} (h : s1 = withMem s2 m) :
    s1.advancePC = withMem s2.advancePC m := by subst h; rfl
private theorem withMem_setPC_congr {s1 s2 : State} {m : Memory} {pc1 pc2 : BitVec 64}
    (hp : pc1 = pc2) (h : s1 = withMem s2 m) :
    s1.setPC pc1 = withMem (s2.setPC pc2) m := by subst h; subst hp; rfl
private theorem withMem_setPState_congr {s1 s2 : State} {m : Memory} {p1 p2 : PState}
    (hp : p1 = p2) (h : s1 = withMem s2 m) :
    s1.setPState p1 = withMem (s2.setPState p2) m := by subst h; subst hp; rfl
private theorem withMem_setFpsr_congr {s1 s2 : State} {m : Memory} {f1 f2 : BitVec 32}
    (hf : f1 = f2) (h : s1 = withMem s2 m) :
    s1.setFpsr f1 = withMem (s2.setFpsr f2) m := by subst h; subst hf; rfl
private theorem withMem_orFpsr_congr {s1 s2 : State} {m : Memory} {f1 f2 : BitVec 32}
    (hf : f1 = f2) (h : s1 = withMem s2 m) :
    s1.orFpsr f1 = withMem (s2.orFpsr f2) m := by subst h; subst hf; rfl
private theorem withMem_setDit_congr {s1 s2 : State} {m : Memory} {d1 d2 : Bool}
    (hd : d1 = d2) (h : s1 = withMem s2 m) :
    s1.setDit d1 = withMem (s2.setDit d2) m := by subst h; subst hd; rfl
private theorem withMem_setStatus_congr {s1 s2 : State} {m : Memory} {st1 st2 : ExecStatus}
    (hst : st1 = st2) (h : s1 = withMem s2 m) :
    s1.setStatus st1 = withMem (s2.setStatus st2) m := by subst h; subst hst; rfl
private theorem withMem_writeReg_congr {s1 s2 : State} {m : Memory} {w : RegWidth} {r : Reg}
    {v1 v2 : BitVec 64} (hv : v1 = v2) (h : s1 = withMem s2 m) :
    s1.writeReg w r v1 = withMem (s2.writeReg w r v2) m := by
  subst h; subst hv; unfold CpuState.writeReg withMem; split <;> rfl
private theorem withMem_writeReg64_congr {s1 s2 : State} {m : Memory} {r : Reg}
    {v1 v2 : BitVec 64} (hv : v1 = v2) (h : s1 = withMem s2 m) :
    s1.writeReg64 r v1 = withMem (s2.writeReg64 r v2) m := by
  subst h; subst hv; unfold CpuState.writeReg64 withMem; split <;> rfl
private theorem withMem_writeReg32_congr {s1 s2 : State} {m : Memory} {r : Reg}
    {v1 v2 : BitVec 32} (hv : v1 = v2) (h : s1 = withMem s2 m) :
    s1.writeReg32 r v1 = withMem (s2.writeReg32 r v2) m := by
  subst hv; exact withMem_writeReg64_congr rfl h
private theorem withMem_writeVReg128_congr {s1 s2 : State} {m : Memory} {v : VReg}
    {x1 x2 : BitVec 128} (hx : x1 = x2) (h : s1 = withMem s2 m) :
    s1.writeVReg128 v x1 = withMem (s2.writeVReg128 v x2) m := by subst h; subst hx; rfl
private theorem withMem_writeVReg64_congr {s1 s2 : State} {m : Memory} {v : VReg}
    {x1 x2 : BitVec 64} (hx : x1 = x2) (h : s1 = withMem s2 m) :
    s1.writeVReg64 v x1 = withMem (s2.writeVReg64 v x2) m := by subst h; subst hx; rfl
private theorem withMem_writeVReg32_congr {s1 s2 : State} {m : Memory} {v : VReg}
    {x1 x2 : BitVec 32} (hx : x1 = x2) (h : s1 = withMem s2 m) :
    s1.writeVReg32 v x1 = withMem (s2.writeVReg32 v x2) m := by subst h; subst hx; rfl
private theorem withMem_applySimdResult_congr {s1 s2 : State} {m : Memory} {rd : VReg}
    {r1 r2 : Except String (BitVec 128)} (hr : r1 = r2) (h : s1 = withMem s2 m) :
    applySimdResult s1 rd r1 = withMem (applySimdResult s2 rd r2) m := by
  subst h; subst hr; cases r1 <;> rfl
private theorem withMem_applySimdSatResult_congr {s1 s2 : State} {m : Memory} {rd : VReg}
    {r1 r2 : Except String (BitVec 128)} {sat1 sat2 : Option (BitVec 32)}
    (hr : r1 = r2) (hs : sat1 = sat2) (h : s1 = withMem s2 m) :
    applySimdSatResult s1 rd r1 sat1 = withMem (applySimdSatResult s2 rd r2 sat2) m := by
  subst h; subst hr; subst hs; cases r1 <;> cases sat1 <;> rfl
private theorem withMem_execAddSubImm (w op rd rn imm12 shift12) (s : State) (m : Memory) :
    execAddSubImm w op rd rn imm12 shift12 (withMem s m) =
      withMem (execAddSubImm w op rd rn imm12 shift12 s) m := by
  unfold execAddSubImm
  simp only [withMem_readReg, withMem_writeReg, withMem_setPState]; split <;> rfl
private theorem withMem_execLogicalImm (w op rd rn mask) (s : State) (m : Memory) :
    execLogicalImm w op rd rn mask (withMem s m) =
      withMem (execLogicalImm w op rd rn mask s) m := by
  unfold execLogicalImm
  simp only [withMem_readReg, withMem_pstate, withMem_writeReg, withMem_setPState]; split <;> rfl
private theorem withMem_execMoveWide (w op rd imm16 hw) (s : State) (m : Memory) :
    execMoveWide w op rd imm16 hw (withMem s m) =
      withMem (execMoveWide w op rd imm16 hw s) m := by
  unfold execMoveWide
  simp only [withMem_readReg, withMem_writeReg, withMem_advancePC]
private theorem withMem_execBitfield (w op rd rn immr imms) (s : State) (m : Memory) :
    execBitfield w op rd rn immr imms (withMem s m) =
      withMem (execBitfield w op rd rn immr imms s) m := by
  unfold execBitfield; simp only [withMem_writeReg, withMem_advancePC, withMem_readReg]
private theorem withMem_execLogicalShift (w op rd rn rm shift amount) (s : State) (m : Memory) :
    execLogicalShift w op rd rn rm shift amount (withMem s m) =
      withMem (execLogicalShift w op rd rn rm shift amount s) m := by
  unfold execLogicalShift
  simp only [withMem_readReg, withMem_pstate, withMem_writeReg, withMem_setPState]; split <;> rfl
private theorem withMem_execAddSubShift (w op rd rn rm shift amount) (s : State) (m : Memory) :
    execAddSubShift w op rd rn rm shift amount (withMem s m) =
      withMem (execAddSubShift w op rd rn rm shift amount s) m := by
  unfold execAddSubShift
  simp only [withMem_readReg, withMem_writeReg, withMem_setPState]; split <;> rfl
private theorem withMem_execAddSubExt (w op rd rn rm ext amount) (s : State) (m : Memory) :
    execAddSubExt w op rd rn rm ext amount (withMem s m) =
      withMem (execAddSubExt w op rd rn rm ext amount s) m := by
  unfold execAddSubExt
  simp only [withMem_readReg, withMem_readReg64, withMem_writeReg, withMem_setPState]; split <;> rfl
private theorem withMem_execAddSubCarry (w op rd rn rm) (s : State) (m : Memory) :
    execAddSubCarry w op rd rn rm (withMem s m) =
      withMem (execAddSubCarry w op rd rn rm s) m := by
  unfold execAddSubCarry
  simp only [withMem_readReg, withMem_pstate, withMem_writeReg, withMem_setPState]; split <;> rfl
private theorem withMem_execCondCompare (w isSub isImm rn rhs rm nzcv cond) (s : State) (m : Memory) :
    execCondCompare w isSub isImm rn rhs rm nzcv cond (withMem s m) =
      withMem (execCondCompare w isSub isImm rn rhs rm nzcv cond s) m := by
  unfold execCondCompare
  simp only [withMem_readReg, withMem_pstate, withMem_setPState, withMem_advancePC]
  by_cases hc : ConditionHolds cond s.pstate = true
  · simp only [hc, ↓reduceIte]
    cases (evalAddSub w (if isSub = true then AddSubOp.SUBS else AddSubOp.ADDS)
        (CpuState.readReg s w rn) (if isImm = true then rhs else CpuState.readReg s w rm)).2 <;>
      simp only [withMem_advancePC]
  · simp only [hc, Bool.false_eq_true, ↓reduceIte]
private theorem withMem_execCondSelect (w op rd rn rm cond) (s : State) (m : Memory) :
    execCondSelect w op rd rn rm cond (withMem s m) =
      withMem (execCondSelect w op rd rn rm cond s) m := by
  unfold execCondSelect
  simp only [withMem_readReg, withMem_pstate, withMem_writeReg, withMem_advancePC]; rfl
private theorem withMem_execDataProc1 (w op rd rn) (s : State) (m : Memory) :
    execDataProc1 w op rd rn (withMem s m) =
      withMem (execDataProc1 w op rd rn s) m := by
  unfold execDataProc1; simp only [withMem_writeReg, withMem_advancePC, withMem_readReg]
private theorem withMem_execDataProc2 (w op rd rn rm) (s : State) (m : Memory) :
    execDataProc2 w op rd rn rm (withMem s m) =
      withMem (execDataProc2 w op rd rn rm s) m := by
  unfold execDataProc2; simp only [withMem_writeReg, withMem_advancePC, withMem_readReg]; rfl
private theorem withMem_execDataProc3 (w op rd rn rm ra) (s : State) (m : Memory) :
    execDataProc3 w op rd rn rm ra (withMem s m) =
      withMem (execDataProc3 w op rd rn rm ra s) m := by
  unfold execDataProc3; simp only [withMem_writeReg, withMem_advancePC]; rfl

private def isMemInstr : Instr → Bool
  | .ldr .. | .ldrLit .. | .str .. | .ldp .. | .stp ..
  | .ldarStlr .. | .ldxr .. | .stxr ..
  | .ldpSimd .. | .stpSimd .. | .ldrSimd .. | .strSimd .. | .st1SinglePost ..
  | .ldxp .. | .stxp .. | .cas .. | .casp .. | .atomicRmw .. | .ldapr .. | .ldapurStlur ..
  | .ldrSimdLit .. | .ldnp .. | .stnp .. | .ldnpSimd .. | .stnpSimd ..
  | .simdLdSt1Single .. | .simdLdStSingle .. | .simdLdSt1Multi .. | .simdLdStMulti ..
  | .simdLd1r .. | .simdLd2r .. | .simdLd3r .. | .simdLd4r .. | .dcZva .. => true
  | _ => false

local syntax "close_reads" : tactic
local macro_rules
  | `(tactic| close_reads) =>
    `(tactic| (
      try simp (config := { zeta := false, decide := false, iota := false, proj := false }) only
        [withMem_pc, withMem_sp, withMem_pstate, withMem_tpidrEl0, withMem_fpsr,
         withMem_dit, withMem_status, withMem_regs, withMem_vregs, withMem_os, withMem_exclFails,
         withMem_readReg, withMem_readReg64, withMem_readReg32,
         withMem_readVReg128, withMem_readVReg64, withMem_readVReg32]
      try rfl
      done
    ))

local syntax "solve_withMem" : tactic
local macro_rules
  | `(tactic| solve_withMem) =>
    `(tactic| (
      try dsimp only [execInstPure]
      repeat' (first
        | (with_reducible apply withMem_ite_congr; focus close_reads)
        | with_reducible apply withMem_advancePC_congr
        | (with_reducible apply withMem_writeReg64_congr; focus close_reads)
        | (with_reducible apply withMem_writeReg32_congr; focus close_reads)
        | (with_reducible apply withMem_writeReg_congr; focus close_reads)
        | (with_reducible apply withMem_writeVReg128_congr; focus close_reads)
        | (with_reducible apply withMem_writeVReg64_congr; focus close_reads)
        | (with_reducible apply withMem_writeVReg32_congr; focus close_reads)
        | (with_reducible apply withMem_setPC_congr; focus close_reads)
        | (with_reducible apply withMem_setPState_congr; focus close_reads)
        | (with_reducible apply withMem_setFpsr_congr; focus close_reads)
        | (with_reducible apply withMem_orFpsr_congr; focus close_reads)
        | (with_reducible apply withMem_setDit_congr; focus close_reads)
        | (with_reducible apply withMem_setStatus_congr; focus close_reads)
        | (with_reducible apply withMem_applySimdResult_congr; focus close_reads)
        | (with_reducible apply withMem_applySimdSatResult_congr <;> close_reads)
        | close_reads)
    ))

private theorem withMem_fmovGprVec (a b c d e f) (s : State) (m : Memory) :
    execInstPure (.fmovGprVec a b c d e f) (withMem s m) =
      withMem (execInstPure (.fmovGprVec a b c d e f) s) m := by solve_withMem
private theorem withMem_simdImmShift (a b c d e f g) (s : State) (m : Memory) :
    execInstPure (.simdImmShift a b c d e f g) (withMem s m) =
      withMem (execInstPure (.simdImmShift a b c d e f g) s) m := by solve_withMem
private theorem withMem_simdInsDup (a b c d e f) (s : State) (m : Memory) :
    execInstPure (.simdInsDup a b c d e f) (withMem s m) =
      withMem (execInstPure (.simdInsDup a b c d e f) s) m := by solve_withMem
private theorem withMem_simdThreeSame (a b c d e f g) (s : State) (m : Memory) :
    execInstPure (.simdThreeSame a b c d e f g) (withMem s m) =
      withMem (execInstPure (.simdThreeSame a b c d e f g) s) m := by
  solve_withMem; split <;> solve_withMem
private theorem withMem_simdTwoRegMisc (a b c d e f) (s : State) (m : Memory) :
    execInstPure (.simdTwoRegMisc a b c d e f) (withMem s m) =
      withMem (execInstPure (.simdTwoRegMisc a b c d e f) s) m := by solve_withMem
private theorem withMem_simdAcrossLanes (a b c d e f) (s : State) (m : Memory) :
    execInstPure (.simdAcrossLanes a b c d e f) (withMem s m) =
      withMem (execInstPure (.simdAcrossLanes a b c d e f) s) m := by solve_withMem
private theorem withMem_simdPermute (a b c d e f) (s : State) (m : Memory) :
    execInstPure (.simdPermute a b c d e f) (withMem s m) =
      withMem (execInstPure (.simdPermute a b c d e f) s) m := by solve_withMem
private theorem withMem_fpDataProc1 (a b c d) (s : State) (m : Memory) :
    execInstPure (.fpDataProc1 a b c d) (withMem s m) =
      withMem (execInstPure (.fpDataProc1 a b c d) s) m := by solve_withMem
private theorem withMem_fpFixedConv (a b c d e f g) (s : State) (m : Memory) :
    execInstPure (.fpFixedConv a b c d e f g) (withMem s m) =
      withMem (execInstPure (.fpFixedConv a b c d e f g) s) m := by solve_withMem

private theorem withMem_execInstPure_nonMem (inst : Instr) (hnm : isMemInstr inst = false)
    (s : State) (m : Memory) :
    execInstPure inst (withMem s m) = withMem (execInstPure inst s) m := by
  match inst with
  | .ldr .. | .ldrLit .. | .str .. | .ldp .. | .stp ..
  | .ldarStlr .. | .ldxr .. | .stxr ..
  | .ldpSimd .. | .stpSimd .. | .ldrSimd .. | .strSimd .. | .st1SinglePost ..
  | .ldxp .. | .stxp .. | .cas .. | .casp .. | .atomicRmw .. | .ldapr .. | .ldapurStlur ..
  | .ldrSimdLit .. | .ldnp .. | .stnp .. | .ldnpSimd .. | .stnpSimd ..
  | .simdLdSt1Single .. | .simdLdStSingle .. | .simdLdSt1Multi .. | .simdLdStMulti ..
  | .simdLd1r .. | .simdLd2r .. | .simdLd3r .. | .simdLd4r .. | .dcZva .. =>
    cases hnm
  | .simdElem op =>
    unfold execInstPure; rcases op.regs with ⟨_, _, _⟩
    exact withMem_applySimdSatResult_congr rfl rfl rfl
  | .simdScalar op =>
    unfold execInstPure; rcases op.regs with ⟨_, _, _⟩
    exact withMem_applySimdSatResult_congr rfl rfl rfl
  | .fmovGprVec .. => exact withMem_fmovGprVec ..
  | .simdImmShift .. => exact withMem_simdImmShift ..
  | .simdInsDup .. => exact withMem_simdInsDup ..
  | .simdThreeSame .. => exact withMem_simdThreeSame ..
  | .simdTwoRegMisc .. => exact withMem_simdTwoRegMisc ..
  | .simdAcrossLanes .. => exact withMem_simdAcrossLanes ..
  | .simdPermute .. => exact withMem_simdPermute ..
  | .fpDataProc1 .. => exact withMem_fpDataProc1 ..
  | .fpFixedConv .. => exact withMem_fpFixedConv ..
  | .addSubImm .. => exact withMem_execAddSubImm ..
  | .logicalImm .. => exact withMem_execLogicalImm ..
  | .moveWide .. => exact withMem_execMoveWide ..
  | .bitfield .. => exact withMem_execBitfield ..
  | .logicalShift .. => exact withMem_execLogicalShift ..
  | .addSubShift .. => exact withMem_execAddSubShift ..
  | .addSubExt .. => exact withMem_execAddSubExt ..
  | .addSubCarry .. => exact withMem_execAddSubCarry ..
  | .condCompareReg .. => exact withMem_execCondCompare ..
  | .condCompareImm .. => exact withMem_execCondCompare ..
  | .condSelect .. => exact withMem_execCondSelect ..
  | .dataProc1 .. => exact withMem_execDataProc1 ..
  | .dataProc2 .. => exact withMem_execDataProc2 ..
  | .dataProc3 .. => exact withMem_execDataProc3 ..
  | .extr w .. => cases w <;> solve_withMem
  | .adr .. | .b .. | .bl .. | .bCond .. | .br .. | .blr .. | .ret ..
  | .cbz .. | .tbz .. | .nop | .system .. | .sysReg .. | .msrDitImm ..
  | .barrier .. | .aes .. | .simdExt .. | .fpDataProc2 .. | .fpCompare ..
  | .fpImm .. | .fpCondCompare .. | .fpCondSelect .. | .fpDataProc3 ..
  | .hint .. | .prfm .. | .prfmLit .. | .crc32 .. | .simdTbl ..
  | .simdAddpScalar .. | .simdDupScalar .. | .simdShlScalar .. | .udf ..
  | .simdPmull .. | .simdThreeDiff .. | .cryptoSha2Reg .. | .cryptoSha3Reg ..
  | .cryptoSha512Reg2 .. | .cryptoSha512Reg3 .. | .cryptoSha3FourReg ..
  | .cryptoXar .. | .simdFabdScalar .. | .simdIntToFpScalar ..
  | .simdFpToIntScalar .. | .simdFmulElem2s .. | .simdFaddpScalar .. =>
    solve_withMem

private theorem stateRxToRo_of_mem_indep {S : BitVec 64 → Bool} {f : State → State}
    {s_ro s : State} (hf : ∀ m' : Memory, f (withMem s_ro m') = withMem (f s_ro) m')
    (hrel : StateRxToRo S s_ro s) :
    StateRxToRo S (f s_ro) (f s) := by
  rcases hrel with ⟨m, rfl, hm⟩
  refine ⟨m, by simpa [withMem] using hf m, ?_⟩
  have hmem : (f s_ro).mem = s_ro.mem := by
    have h0 : withMem s_ro s_ro.mem = s_ro := by cases s_ro; rfl
    have h1 := congrArg CpuState.mem (hf s_ro.mem)
    simpa [withMem, h0] using h1
  rw [hmem]; exact hm

set_option maxHeartbeats 800000 in
private theorem execInstPure_rxToRo_mem {S : BitVec 64 → Bool} (inst : Instr)
    (hmem : isMemInstr inst = true)
    {s_ro s : State} (hrel : StateRxToRo S s_ro s) :
    StateRxToRo S (execInstPure inst s_ro) (execInstPure inst s) := by
  have hrel0 := hrel
  rcases hrel with ⟨m, rfl, hm⟩
  cases inst with
  | ldr w sz signed rt addr => exact execLdr_rxToRo w sz signed rt addr hrel0
  | str sz rt addr => exact execStr_rxToRo sz rt addr hrel0
  | ldp w signed rt1 rt2 addr => exact execLdp_rxToRo w signed rt1 rt2 addr hrel0
  | stp w rt1 rt2 addr => exact execStp_rxToRo w rt1 rt2 addr hrel0
  | ldnp sz rn rt rt2 offset =>
    dsimp only [execInstPure]
    exact execLdp_rxToRo _ false rt rt2 (.Offset rn offset) hrel0
  | stnp sz rn rt rt2 offset =>
    dsimp only [execInstPure]
    exact execStp_rxToRo _ rt rt2 (.Offset rn offset) hrel0
  | ldrLit w signed rt offset =>
    dsimp only [execInstPure, execLdrLit]
    rw [hm.canRead_eq, hm.readSized_eq]
    apply stateRxToRo_ite
    · exact stateRxToRo_setStatus _ hrel0
    · exact stateRxToRo_advancePC (stateRxToRo_writeReg _ _ _ hrel0)
  | ldrSimdLit sz vt offset =>
    dsimp only [execInstPure]
    rw [hm.canRead_eq, hm.readSimdSized_eq]
    apply stateRxToRo_ite
    · exact stateRxToRo_setStatus _ hrel0
    · exact stateRxToRo_advancePC (stateRxToRo_writeVReg128 _ _ hrel0)
  | ldarStlr sz isLoad rn rt =>
    dsimp only [execInstPure]
    apply stateRxToRo_ite
    · exact stateRxToRo_setStatus _ hrel0
    · apply stateRxToRo_ite
      · exact stateRxToRo_setStatus _ hrel0
      · cases isLoad
        · simp only [Bool.false_eq_true, ↓reduceIte]
          rw [hm.canWrite_eq]
          apply stateRxToRo_ite
          · exact stateRxToRo_setStatus _ hrel0
          · exact stateRxToRo_advancePC (stateRxToRo_setMem hrel0 (hm.writeSized _ _ _))
        · simp only [↓reduceIte]
          rw [hm.canRead_eq, hm.readSized_eq]
          apply stateRxToRo_ite
          · exact stateRxToRo_setStatus _ hrel0
          · exact stateRxToRo_advancePC (stateRxToRo_writeReg _ _ _ hrel0)
  | ldxr sz _ rn rt =>
    dsimp only [execInstPure]
    rw [hm.canRead_eq, hm.readSized_eq]
    apply stateRxToRo_ite
    · exact stateRxToRo_setStatus _ hrel0
    · apply stateRxToRo_ite
      · exact stateRxToRo_setStatus _ hrel0
      · apply stateRxToRo_ite
        · exact stateRxToRo_setStatus _ hrel0
        · exact stateRxToRo_advancePC (stateRxToRo_writeReg _ _ _ hrel0)
  | stxr sz _ rs rn rt =>
    dsimp only [execInstPure]
    rw [hm.canWrite_eq]
    apply stateRxToRo_ite
    · exact stateRxToRo_setStatus _ hrel0
    · apply stateRxToRo_ite
      · exact stateRxToRo_setStatus _ hrel0
      · apply stateRxToRo_ite
        · exact stateRxToRo_setStatus _ hrel0
        · apply stateRxToRo_ite
          · exact stateRxToRo_advancePC
              (stateRxToRo_writeReg _ _ _ (stateRxToRo_stepExclOracle hrel0))
          · exact stateRxToRo_advancePC (stateRxToRo_writeReg _ _ _
              (stateRxToRo_setMem (stateRxToRo_stepExclOracle hrel0) (hm.writeSized _ _ _)))
  | ldxp sz _ rn rt rt2 =>
    dsimp only [execInstPure]
    rw [hm.canRead_eq, hm.readSized_eq, hm.readSized_eq]
    apply stateRxToRo_ite
    · exact stateRxToRo_setStatus _ hrel0
    · apply stateRxToRo_ite
      · exact stateRxToRo_setStatus _ hrel0
      · apply stateRxToRo_ite
        · exact stateRxToRo_setStatus _ hrel0
        · exact stateRxToRo_advancePC
            (stateRxToRo_writeReg _ _ _ (stateRxToRo_writeReg _ _ _ hrel0))
  | stxp sz _ rs rn rt rt2 =>
    dsimp only [execInstPure]
    rw [hm.canWrite_eq]
    apply stateRxToRo_ite
    · exact stateRxToRo_setStatus _ hrel0
    · apply stateRxToRo_ite
      · exact stateRxToRo_setStatus _ hrel0
      · apply stateRxToRo_ite
        · exact stateRxToRo_setStatus _ hrel0
        · apply stateRxToRo_ite
          · exact stateRxToRo_advancePC
              (stateRxToRo_writeReg _ _ _ (stateRxToRo_stepExclOracle hrel0))
          · exact stateRxToRo_advancePC (stateRxToRo_writeReg _ _ _
              (stateRxToRo_setMem (stateRxToRo_stepExclOracle hrel0)
                ((hm.writeSized _ _ _).writeSized _ _ _)))
  | cas sz _ _ rs rn rt =>
    dsimp only [execInstPure]
    rw [hm.canRead_eq, hm.canWrite_eq, hm.readSized_eq]
    apply stateRxToRo_ite
    · exact stateRxToRo_setStatus _ hrel0
    · apply stateRxToRo_ite
      · exact stateRxToRo_setStatus _ hrel0
      · apply stateRxToRo_ite
        · exact stateRxToRo_setStatus _ hrel0
        · apply stateRxToRo_advancePC
          apply stateRxToRo_writeReg
          apply stateRxToRo_ite
          · exact stateRxToRo_setMem hrel0 (hm.writeSized _ _ _)
          · exact hrel0
  | casp sz _ _ rs rs2 rn rt rt2 =>
    dsimp only [execInstPure]
    rw [hm.canRead_eq, hm.canWrite_eq, hm.readSized_eq, hm.readSized_eq]
    apply stateRxToRo_ite
    · exact stateRxToRo_setStatus _ hrel0
    · apply stateRxToRo_ite
      · exact stateRxToRo_setStatus _ hrel0
      · apply stateRxToRo_ite
        · exact stateRxToRo_setStatus _ hrel0
        · apply stateRxToRo_advancePC
          apply stateRxToRo_writeReg
          apply stateRxToRo_writeReg
          apply stateRxToRo_ite
          · exact stateRxToRo_setMem hrel0 ((hm.writeSized _ _ _).writeSized _ _ _)
          · exact hrel0
  | atomicRmw op sz _ _ rs rn rt =>
    dsimp only [execInstPure]
    rw [hm.canRead_eq, hm.canWrite_eq, hm.readSized_eq]
    apply stateRxToRo_ite
    · exact stateRxToRo_setStatus _ hrel0
    · apply stateRxToRo_ite
      · exact stateRxToRo_setStatus _ hrel0
      · apply stateRxToRo_ite
        · exact stateRxToRo_setStatus _ hrel0
        · exact stateRxToRo_advancePC
            (stateRxToRo_writeReg _ _ _ (stateRxToRo_setMem hrel0 (hm.writeSized _ _ _)))
  | ldapr sz rn rt =>
    dsimp only [execInstPure]
    rw [hm.canRead_eq, hm.readSized_eq]
    apply stateRxToRo_ite
    · exact stateRxToRo_setStatus _ hrel0
    · apply stateRxToRo_ite
      · exact stateRxToRo_setStatus _ hrel0
      · apply stateRxToRo_ite
        · exact stateRxToRo_setStatus _ hrel0
        · exact stateRxToRo_advancePC (stateRxToRo_writeReg _ _ _ hrel0)
  | ldapurStlur sz opc rn rt offset =>
    dsimp only [execInstPure]
    rw [hm.canWrite_eq, hm.canRead_eq, hm.readSized_eq, hm.readSized_eq]
    apply stateRxToRo_ite
    · exact stateRxToRo_setStatus _ hrel0
    · apply stateRxToRo_ite
      · exact stateRxToRo_setStatus _ hrel0
      · apply stateRxToRo_ite
        · apply stateRxToRo_ite
          · exact stateRxToRo_setStatus _ hrel0
          · exact stateRxToRo_advancePC (stateRxToRo_setMem hrel0 (hm.writeSized _ _ _))
        · apply stateRxToRo_ite
          · exact stateRxToRo_setStatus _ hrel0
          · apply stateRxToRo_ite
            · exact stateRxToRo_advancePC (stateRxToRo_writeReg _ _ _ hrel0)
            · apply stateRxToRo_ite
              · exact stateRxToRo_advancePC (stateRxToRo_writeReg _ _ _ hrel0)
              · exact stateRxToRo_advancePC (stateRxToRo_writeReg _ _ _ hrel0)
  | ldpSimd sz vt1 vt2 addr =>
    have haddr : evalAddrMode { s_ro with mem := m } addr = evalAddrMode s_ro addr := by
      cases addr <;> rfl
    dsimp only [execInstPure]
    rw [haddr, hm.canRead_eq, hm.canRead_eq, hm.readSimdSized_eq, hm.readSimdSized_eq]
    apply stateRxToRo_ite
    · exact stateRxToRo_setStatus _ hrel0
    · apply stateRxToRo_ite
      · exact stateRxToRo_setStatus _ hrel0
      · exact stateRxToRo_advancePC
          (stateRxToRo_writeVReg128 _ _ (stateRxToRo_writeVReg128 _ _ (writeback_rxToRo _ hrel0)))
  | stpSimd sz vt1 vt2 addr =>
    have haddr : evalAddrMode { s_ro with mem := m } addr = evalAddrMode s_ro addr := by
      cases addr <;> rfl
    dsimp only [execInstPure]
    rw [haddr, hm.canWrite_eq, hm.canWrite_eq]
    apply stateRxToRo_ite
    · exact stateRxToRo_setStatus _ hrel0
    · apply stateRxToRo_ite
      · exact stateRxToRo_setStatus _ hrel0
      · exact stateRxToRo_advancePC
          (writeback_rxToRo _ (stateRxToRo_setMem hrel0
            ((hm.writeSimdSized _ _ _).writeSimdSized _ _ _)))
  | ldnpSimd sz vt1 vt2 rn offset =>
    dsimp only [execInstPure]
    rw [hm.canRead_eq, hm.canRead_eq, hm.readSimdSized_eq, hm.readSimdSized_eq]
    apply stateRxToRo_ite
    · exact stateRxToRo_setStatus _ hrel0
    · apply stateRxToRo_ite
      · exact stateRxToRo_setStatus _ hrel0
      · exact stateRxToRo_advancePC
          (stateRxToRo_writeVReg128 _ _ (stateRxToRo_writeVReg128 _ _ hrel0))
  | stnpSimd sz vt1 vt2 rn offset =>
    dsimp only [execInstPure]
    rw [hm.canWrite_eq, hm.canWrite_eq]
    apply stateRxToRo_ite
    · exact stateRxToRo_setStatus _ hrel0
    · apply stateRxToRo_ite
      · exact stateRxToRo_setStatus _ hrel0
      · exact stateRxToRo_advancePC
          (stateRxToRo_setMem hrel0 ((hm.writeSimdSized _ _ _).writeSimdSized _ _ _))
  | ldrSimd sz vt addr =>
    have haddr : evalAddrMode { s_ro with mem := m } addr = evalAddrMode s_ro addr := by
      cases addr <;> rfl
    dsimp only [execInstPure]
    rw [haddr, hm.canRead_eq, hm.readSimdSized_eq]
    apply stateRxToRo_ite
    · exact stateRxToRo_setStatus _ hrel0
    · apply stateRxToRo_ite
      · exact stateRxToRo_setStatus _ hrel0
      · exact stateRxToRo_advancePC (stateRxToRo_writeVReg128 _ _ (writeback_rxToRo _ hrel0))
  | strSimd sz vt addr =>
    have haddr : evalAddrMode { s_ro with mem := m } addr = evalAddrMode s_ro addr := by
      cases addr <;> rfl
    dsimp only [execInstPure]
    rw [haddr, hm.canWrite_eq]
    apply stateRxToRo_ite
    · exact stateRxToRo_setStatus _ hrel0
    · apply stateRxToRo_ite
      · exact stateRxToRo_setStatus _ hrel0
      · exact stateRxToRo_advancePC
          (writeback_rxToRo _ (stateRxToRo_setMem hrel0 (hm.writeSimdSized _ _ _)))
  | st1SinglePost q rm opcode sBit size rn vt =>
    dsimp only [execInstPure]
    rw [hm.canWrite_eq]
    apply stateRxToRo_ite
    · exact ⟨m, rfl, hm⟩
    · apply stateRxToRo_ite
      · exact stateRxToRo_setStatus _ hrel0
      · apply stateRxToRo_ite
        · exact stateRxToRo_setStatus _ hrel0
        · by_cases h0 : (opcode.extractLsb' 1 2 == 0#2) = true
          · simp only [h0, ↓reduceIte]
            exact stateRxToRo_advancePC (stateRxToRo_writeReg64 _ _ (stateRxToRo_setMem hrel0 (hm.write8 _ _)))
          · simp only [h0]
            by_cases h1 : (opcode.extractLsb' 1 2 == 1#2) = true
            · simp only [h1, ↓reduceIte]
              exact stateRxToRo_advancePC (stateRxToRo_writeReg64 _ _ (stateRxToRo_setMem hrel0 (hm.write16 _ _)))
            · simp only [h1]
              by_cases h2 : (size.extractLsb' 0 1 == 0#1) = true
              · simp only [h2, ↓reduceIte]
                exact stateRxToRo_advancePC (stateRxToRo_writeReg64 _ _ (stateRxToRo_setMem hrel0 (hm.write32 _ _)))
              · simp only [h2]
                exact stateRxToRo_advancePC (stateRxToRo_writeReg64 _ _ (stateRxToRo_setMem hrel0 (hm.write64 _ _)))
  | simdLdSt1Single isLoad q postIdx rm opcode sBit size rn vt =>
    dsimp only [execInstPure]
    apply stateRxToRo_ite
    · exact ⟨m, rfl, hm⟩
    · apply stateRxToRo_ite
      · exact stateRxToRo_setStatus _ hrel0
      · cases isLoad
        · simp only [Bool.false_eq_true, ↓reduceIte]
          rw [hm.canWrite_eq]
          apply stateRxToRo_ite
          · exact stateRxToRo_setStatus _ hrel0
          · cases postIdx
            · exact stateRxToRo_advancePC (stateRxToRo_setMem hrel0 (hm.writeSized _ _ _))
            · exact stateRxToRo_advancePC (stateRxToRo_writeReg64 _ _
                (stateRxToRo_setMem hrel0 (hm.writeSized _ _ _)))
        · simp only [↓reduceIte]
          rw [hm.canRead_eq, hm.readSized_eq]
          apply stateRxToRo_ite
          · exact stateRxToRo_setStatus _ hrel0
          · cases postIdx
            · exact stateRxToRo_advancePC (stateRxToRo_writeVReg128 _ _ hrel0)
            · exact stateRxToRo_advancePC (stateRxToRo_writeReg64 _ _
                (stateRxToRo_writeVReg128 _ _ hrel0))
  | simdLdSt1Multi isLoad q _ nregs rn postIdx rm vt =>
    dsimp only [execInstPure]
    apply stateRxToRo_ite
    · exact stateRxToRo_setStatus _ hrel0
    · cases isLoad
      · simp only [Bool.false_eq_true, ↓reduceIte]
        rw [hm.canWrite_eq]
        apply stateRxToRo_ite
        · exact stateRxToRo_setStatus _ hrel0
        · cases postIdx
          · exact stateRxToRo_advancePC
              (stateRxToRo_setMem hrel0 (MemRxToRo.simdStoreRegs _ _ _ _ _ hm))
          · exact stateRxToRo_advancePC (stateRxToRo_writeReg64 _ _
              (stateRxToRo_setMem hrel0 (MemRxToRo.simdStoreRegs _ _ _ _ _ hm)))
      · simp only [↓reduceIte]
        rw [hm.canRead_eq]
        apply stateRxToRo_ite
        · exact stateRxToRo_setStatus _ hrel0
        · cases postIdx
          · exact stateRxToRo_advancePC (simdLoadRegs_rxToRo _ hm _ _ _ hrel0)
          · exact stateRxToRo_advancePC
              (stateRxToRo_writeReg64 _ _ (simdLoadRegs_rxToRo _ hm _ _ _ hrel0))
  | simdLdStSingle isLoad q postIdx selem rm scale sBit size rn vt =>
    dsimp only [execInstPure]
    apply stateRxToRo_ite
    · exact ⟨m, rfl, hm⟩
    · apply stateRxToRo_ite
      · exact stateRxToRo_setStatus _ hrel0
      · cases isLoad
        · simp only [Bool.false_eq_true, ↓reduceIte]
          rw [hm.canWrite_eq]
          apply stateRxToRo_ite
          · exact stateRxToRo_setStatus _ hrel0
          · by_cases h3 : selem >= 3 <;> simp only [h3, ↓reduceIte] <;>
              by_cases h4 : selem >= 4 <;> simp only [h4, ↓reduceIte] <;>
              cases postIdx <;>
              exact stateRxToRo_advancePC (by
                repeat
                  first
                  | apply stateRxToRo_writeReg64
                  | apply stateRxToRo_setMem hrel0
                  | exact hm.writeSized _ _ _
                  | exact (hm.writeSized _ _ _).writeSized _ _ _
                  | exact ((hm.writeSized _ _ _).writeSized _ _ _).writeSized _ _ _
                  | exact (((hm.writeSized _ _ _).writeSized _ _ _).writeSized _ _ _).writeSized _ _ _)
        · simp only [↓reduceIte]
          rw [hm.canRead_eq, hm.readSized_eq, hm.readSized_eq, hm.readSized_eq, hm.readSized_eq]
          apply stateRxToRo_ite
          · exact stateRxToRo_setStatus _ hrel0
          · by_cases h3 : selem >= 3 <;> simp only [h3, ↓reduceIte] <;>
              by_cases h4 : selem >= 4 <;> simp only [h4, ↓reduceIte] <;>
              cases postIdx <;>
              exact stateRxToRo_advancePC (by
                repeat
                  first
                  | apply stateRxToRo_writeReg64
                  | apply stateRxToRo_writeVReg128
                  | exact hrel0)
  | simdLdStMulti isLoad q size selem rn postIdx rm vt =>
    dsimp only [execInstPure]
    apply stateRxToRo_ite
    · exact ⟨m, rfl, hm⟩
    · apply stateRxToRo_ite
      · exact stateRxToRo_setStatus _ hrel0
      · cases isLoad
        · simp only [Bool.false_eq_true, ↓reduceIte]
          rw [hm.canWrite_eq]
          apply stateRxToRo_ite
          · exact stateRxToRo_setStatus _ hrel0
          · cases postIdx
            · exact stateRxToRo_advancePC
                (stateRxToRo_setMem hrel0 (MemRxToRo.simdStoreRegs _ _ _ _ _ hm))
            · exact stateRxToRo_advancePC (stateRxToRo_writeReg64 _ _
                (stateRxToRo_setMem hrel0 (MemRxToRo.simdStoreRegs _ _ _ _ _ hm)))
        · simp only [↓reduceIte]
          rw [hm.canRead_eq, hm.readSimdSized_eq, hm.readSimdSized_eq,
            hm.readSimdSized_eq, hm.readSimdSized_eq]
          apply stateRxToRo_ite
          · exact stateRxToRo_setStatus _ hrel0
          · cases postIdx <;>
              exact stateRxToRo_advancePC (by
                repeat
                  first
                  | apply stateRxToRo_writeReg64
                  | apply stateRxToRo_writeVReg128
                  | apply stateRxToRo_ite
                  | exact hrel0)
  | simdLd1r q size rn postIdx rm vt =>
    dsimp only [execInstPure]
    apply stateRxToRo_ite
    · exact stateRxToRo_setStatus _ hrel0
    · rw [hm.canRead_eq, hm.readSized_eq]
      apply stateRxToRo_ite
      · exact stateRxToRo_setStatus _ hrel0
      · cases postIdx
        · exact stateRxToRo_advancePC (stateRxToRo_writeVReg128 _ _ hrel0)
        · exact stateRxToRo_advancePC (stateRxToRo_writeReg64 _ _ (stateRxToRo_writeVReg128 _ _ hrel0))
  | simdLd2r q size rn postIdx rm vt =>
    dsimp only [execInstPure]
    apply stateRxToRo_ite
    · exact stateRxToRo_setStatus _ hrel0
    · rw [hm.canRead_eq, hm.readSized_eq, hm.readSized_eq]
      apply stateRxToRo_ite
      · exact stateRxToRo_setStatus _ hrel0
      · cases postIdx
        · exact stateRxToRo_advancePC (stateRxToRo_writeVReg128 _ _
            (stateRxToRo_writeVReg128 _ _ hrel0))
        · exact stateRxToRo_advancePC (stateRxToRo_writeReg64 _ _
            (stateRxToRo_writeVReg128 _ _ (stateRxToRo_writeVReg128 _ _ hrel0)))
  | simdLd3r q size rn postIdx rm vt =>
    dsimp only [execInstPure]
    apply stateRxToRo_ite
    · exact stateRxToRo_setStatus _ hrel0
    · rw [hm.canRead_eq, hm.readSized_eq, hm.readSized_eq, hm.readSized_eq]
      apply stateRxToRo_ite
      · exact stateRxToRo_setStatus _ hrel0
      · cases postIdx
        · exact stateRxToRo_advancePC (stateRxToRo_writeVReg128 _ _
            (stateRxToRo_writeVReg128 _ _ (stateRxToRo_writeVReg128 _ _ hrel0)))
        · exact stateRxToRo_advancePC (stateRxToRo_writeReg64 _ _
            (stateRxToRo_writeVReg128 _ _ (stateRxToRo_writeVReg128 _ _
              (stateRxToRo_writeVReg128 _ _ hrel0))))
  | simdLd4r q size rn postIdx rm vt =>
    dsimp only [execInstPure]
    apply stateRxToRo_ite
    · exact stateRxToRo_setStatus _ hrel0
    · rw [hm.canRead_eq, hm.readSized_eq, hm.readSized_eq, hm.readSized_eq, hm.readSized_eq]
      apply stateRxToRo_ite
      · exact stateRxToRo_setStatus _ hrel0
      · cases postIdx
        · exact stateRxToRo_advancePC (stateRxToRo_writeVReg128 _ _
            (stateRxToRo_writeVReg128 _ _ (stateRxToRo_writeVReg128 _ _
              (stateRxToRo_writeVReg128 _ _ hrel0))))
        · exact stateRxToRo_advancePC (stateRxToRo_writeReg64 _ _
            (stateRxToRo_writeVReg128 _ _ (stateRxToRo_writeVReg128 _ _
              (stateRxToRo_writeVReg128 _ _ (stateRxToRo_writeVReg128 _ _ hrel0)))))
  | dcZva rt =>
    dsimp only [execInstPure]
    rw [hm.canWrite_eq]
    apply stateRxToRo_ite
    · exact stateRxToRo_setStatus _ hrel0
    · exact stateRxToRo_advancePC
        (stateRxToRo_setMem hrel0 (MemRxToRo.simdStoreRegs _ _ _ _ _ hm))
  | _ => all_goals cases hmem

/-- Every non-`SVC #0` AArch64 instruction execution (`execInstPure`) preserves
`StateRxToRo S`. -/
theorem execInstPure_rxToRo {S : BitVec 64 → Bool} (inst : Instr)
    {s_ro s : State} (hrel : StateRxToRo S s_ro s) :
    StateRxToRo S (execInstPure inst s_ro) (execInstPure inst s) := by
  cases h : isMemInstr inst with
  | false => exact stateRxToRo_of_mem_indep (fun m' => withMem_execInstPure_nonMem inst h s_ro m') hrel
  | true => exact execInstPure_rxToRo_mem inst h hrel

/-! ## 4. Syscall Execution (`Syscall.standard`) Preserves `StateRxToRo` or Traps -/

private theorem stateRxToRo_option_match {S : BitVec 64 → Bool} {α : Type}
    (o : Option α) {f1 f2 : State} {g1 g2 : α → State}
    (hn : StateRxToRo S f1 f2) (hs : ∀ x, StateRxToRo S (g1 x) (g2 x)) :
    StateRxToRo S (match o with | none => f1 | some x => g1 x)
      (match o with | none => f2 | some x => g2 x) := by
  cases o with | none => exact hn | some x => exact hs x

private theorem execMprotect_ite {S : BitVec 64 → Bool} {c : Prop} [Decidable c]
    {a1 a2 b1 b2 : State}
    (ha : c → (StateRxToRo S a1 a2 ∨ ∃ msg, a1.status = .Exception msg))
    (hb : ¬ c → (StateRxToRo S b1 b2 ∨ ∃ msg, b1.status = .Exception msg)) :
    StateRxToRo S (if c then a1 else b1) (if c then a2 else b2) ∨
      ∃ msg, (if c then a1 else b1).status = .Exception msg := by
  by_cases hc : c
  · simp only [hc, ↓reduceIte]; exact ha hc
  · simp only [hc, ↓reduceIte]; exact hb hc

private theorem exists_ite_rel {c : Prop} [Decidable c]
    {P1 Q1 R : State → Prop} {P2 Q2 : Prop}
    (h : if c then P2 else Q2)
    (hp : c → P2 → ∃ r, P1 r ∧ R r)
    (hq : ¬ c → Q2 → ∃ r, Q1 r ∧ R r) :
    ∃ r, (if c then P1 r else Q1 r) ∧ R r := by
  by_cases hc : c
  · simp only [hc, ↓reduceIte] at h ⊢; exact hp hc h
  · simp only [hc, ↓reduceIte] at h ⊢; exact hq hc h

private theorem exists_or_rel {P1 Q1 R : State → Prop} {P2 Q2 : Prop}
    (h : P2 ∨ Q2)
    (hp : P2 → ∃ r, P1 r ∧ R r)
    (hq : Q2 → ∃ r, Q1 r ∧ R r) :
    ∃ r, (P1 r ∨ Q1 r) ∧ R r := by
  rcases h with h1 | h2
  · obtain ⟨r, hr, hrel⟩ := hp h1; exact ⟨r, Or.inl hr, hrel⟩
  · obtain ⟨r, hr, hrel⟩ := hq h2; exact ⟨r, Or.inr hr, hrel⟩

private theorem mem_upd_readReg64 (s : State) (m : Memory) (r : Reg) :
    ({ s with mem := m } : State).readReg64 r = s.readReg64 r := rfl
private theorem mem_upd_readReg32 (s : State) (m : Memory) (r : Reg) :
    ({ s with mem := m } : State).readReg32 r = s.readReg32 r := rfl
private theorem mem_upd_brkStart (s : State) (m : Memory) :
    ({ s with mem := m } : State).brkStart = s.brkStart := rfl
private theorem mem_upd_brk (s : State) (m : Memory) :
    ({ s with mem := m } : State).brk = s.brk := rfl
private theorem mem_upd_fs (s : State) (m : Memory) :
    ({ s with mem := m } : State).fs = s.fs := rfl
private theorem mem_upd_trace (s : State) (m : Memory) :
    ({ s with mem := m } : State).trace = s.trace := rfl
private theorem mem_upd_sigActions (s : State) (m : Memory) :
    ({ s with mem := m } : State).sigActions = s.sigActions := rfl
private theorem mem_upd_sigAltStack (s : State) (m : Memory) :
    ({ s with mem := m } : State).sigAltStack = s.sigAltStack := rfl
private theorem mem_upd_sigMask (s : State) (m : Memory) :
    ({ s with mem := m } : State).sigMask = s.sigMask := rfl
private theorem mem_upd_sigPending (s : State) (m : Memory) :
    ({ s with mem := m } : State).sigPending = s.sigPending := rfl
private theorem mem_upd_physMemAvail (s : State) (m : Memory) :
    ({ s with mem := m } : State).physMemAvail = s.physMemAvail := rfl
private theorem mem_upd_getSigAction (s : State) (m : Memory) (sig : BitVec 32) :
    ({ s with mem := m } : State).getSigAction sig = s.getSigAction sig := rfl

private theorem readCStringAux_eq {S : BitVec 64 → Bool} {m_ro m : Memory}
    (hm : MemRxToRo S m_ro m) :
    ∀ (ptr : BitVec 64) (fuel : Nat) (acc : List Char),
      readCStringAux m_ro ptr fuel acc = readCStringAux m ptr fuel acc
  | _, 0, _ => rfl
  | ptr, fuel + 1, acc => by
    unfold readCStringAux
    rw [hm.perm_r_eq ptr, hm.canRead_eq ptr 1, hm.read8_eq ptr]
    split
    · rfl
    · split
      · rfl
      · dsimp only
        split
        · rfl
        · exact readCStringAux_eq hm (ptr + 1#64) fuel _

private theorem readCString_eq {S : BitVec 64 → Bool} {m_ro m : Memory}
    (hm : MemRxToRo S m_ro m) (ptr : BitVec 64) :
    readCString m_ro ptr = readCString m ptr :=
  readCStringAux_eq hm ptr PATH_MAX []

private theorem readIovecs_rxToRo {S : BitVec 64 → Bool} {s_ro s : State}
    (hrel : StateRxToRo S s_ro s) :
    ∀ (vec : BitVec 64) (n : Nat),
      match readIovecs s_ro vec n, readIovecs s vec n with
      | .ok l1, .ok l2 => l1 = l2
      | .error e1, .error e2 => StateRxToRo S e1 e2
      | _, _ => False
  | _, 0 => rfl
  | vec, n + 1 => by
    have hrel0 := hrel
    rcases hrel with ⟨m, rfl, hm⟩
    unfold readIovecs
    rw [hm.allPerm_eq (p := (·.r)) rfl vec 16, hm.canRead_eq vec 16,
      hm.read64_eq vec, hm.read64_eq (vec + 8#64)]
    by_cases h1 : (!m.allPerm (·.r) vec 16) = true
    · simp only [h1, ↓reduceIte]; exact ⟨m, rfl, hm⟩
    · simp only [h1]
      by_cases h2 : (!m.canRead vec 16) = true
      · simp only [h2, ↓reduceIte]; exact ⟨m, rfl, hm⟩
      · simp only [h2]
        by_cases h3 : ((m.read64 (vec + 8#64)).slt 0#64) = true
        · simp only [h3, ↓reduceIte]; exact ⟨m, rfl, hm⟩
        · simp only [h3]
          have ih := readIovecs_rxToRo hrel0 (vec + 16#64) n
          cases r1 : readIovecs s_ro (vec + 16#64) n <;>
            cases r2 : readIovecs { s_ro with mem := m } (vec + 16#64) n <;>
            rw [r1, r2] at ih
          · exact ih
          · exact False.elim ih
          · exact False.elim ih
          · simp [Except.map, ih]

private theorem evalPpollEntries_rxToRo {S : BitVec 64 → Bool} (fs : FsState)
    (ufds : BitVec 64) :
    ∀ (rem idx count : Nat) {m_ro m : Memory},
      MemRxToRo S m_ro m →
      match evalPpollEntries fs m_ro ufds rem idx count,
            evalPpollEntries fs m ufds rem idx count with
      | none, none => True
      | some (m1, c1), some (m2, c2) => MemRxToRo S m1 m2 ∧ c1 = c2
      | _, _ => False
  | 0, _, _, _, _, hm => ⟨hm, rfl⟩
  | rem + 1, idx, count, m_ro, m, hm => by
    unfold evalPpollEntries
    dsimp only
    simp only [hm.read32_eq, hm.read16_eq]
    by_cases hbad : ((m.read32 (ufds + BitVec.ofNat 64 (idx * 8)) != 0#32 &&
        m.read32 (ufds + BitVec.ofNat 64 (idx * 8)) != 1#32 &&
        m.read32 (ufds + BitVec.ofNat 64 (idx * 8)) != 2#32) ||
        m.read16 (ufds + BitVec.ofNat 64 (idx * 8) + 4#64) != 0#16) = true
    · simp only [hbad, ↓reduceIte]
    · simp only [hbad]
      cases fs.fds ((m.read32 (ufds + BitVec.ofNat 64 (idx * 8))).zeroExtend 64) with
      | none =>
        exact evalPpollEntries_rxToRo fs ufds rem (idx + 1) (count + 1) (hm.write16 _ _)
      | some desc =>
        dsimp only
        by_cases hk : (desc.kind == .stdio || desc.kind == .localFile) = true
        · simp only [hk, ↓reduceIte]
          exact evalPpollEntries_rxToRo fs ufds rem (idx + 1) count (hm.write16 _ _)
        · simp only [hk]; trivial

private theorem allPpollReventsWritable_eq {S : BitVec 64 → Bool} {m_ro m : Memory}
    (hm : MemRxToRo S m_ro m) (ufds : BitVec 64) (n : Nat) :
    allPpollReventsWritable m_ro ufds n = allPpollReventsWritable m ufds n := by
  unfold allPpollReventsWritable
  congr 1; funext i; exact hm.canWrite_eq _ 2

private theorem anyPpollReventsWritable_eq {S : BitVec 64 → Bool} {m_ro m : Memory}
    (hm : MemRxToRo S m_ro m) (ufds : BitVec 64) (n : Nat) :
    anyPpollReventsWritable m_ro ufds n = anyPpollReventsWritable m ufds n := by
  unfold anyPpollReventsWritable
  congr 1; funext i; exact hm.canWrite_eq _ 1

private theorem execIovLoop_rxToRo {S : BitVec 64 → Bool} {step : State → State}
    (hstep : ∀ s1 s2, StateRxToRo S s1 s2 → StateRxToRo S (step s1) (step s2))
    {s0_ro s0 : State} (h0 : StateRxToRo S s0_ro s0) :
    ∀ (segs : List (BitVec 64 × BitVec 64)) (acc : Nat) {s_ro s : State},
      StateRxToRo S s_ro s →
      StateRxToRo S (execIovLoop step s0_ro s_ro acc segs) (execIovLoop step s0 s acc segs)
  | [], acc, s_ro, s, hrel => by
    rcases h0 with ⟨_, rfl, _⟩; rcases hrel with ⟨m, rfl, hm⟩
    exact ⟨m, rfl, hm⟩
  | (base, len) :: rest, acc, s_ro, s, hrel => by
    have h0' := h0
    rcases h0 with ⟨_, rfl, _⟩; rcases hrel with ⟨m, rfl, hm⟩
    unfold execIovLoop
    have hbase : StateRxToRo S { s_ro with regs := s0_ro.regs, pc := s0_ro.pc }
        { { s_ro with mem := m } with regs := s0_ro.regs, pc := s0_ro.pc } :=
      ⟨m, rfl, hm⟩
    have hs' := hstep _ _ (stateRxToRo_writeReg64 Reg.x2 len
      (stateRxToRo_writeReg64 Reg.x1 base hbase))
    rcases hs' with ⟨m', hm'_eq, hm'⟩
    dsimp only
    rw [hm'_eq]
    generalize step (({ s_ro with regs := s0_ro.regs, pc := s0_ro.pc }.writeReg64 Reg.x1 base).writeReg64 Reg.x2 len) = s1' at hm' ⊢
    rcases s1' with ⟨r1, v1, sp1, pc1, ps1, mem1, tp1, fp1, dit1, ef1, st1, os1⟩
    cases st1 with
    | Running =>
      dsimp only
      apply stateRxToRo_ite
      · apply stateRxToRo_ite
        · exact ⟨m', rfl, hm'⟩
        · exact ⟨m', rfl, hm'⟩
      · apply stateRxToRo_ite
        · exact ⟨m', rfl, hm'⟩
        · exact execIovLoop_rxToRo hstep h0' rest _ ⟨m', rfl, hm'⟩
    | _ => dsimp only; exact ⟨m', rfl, hm'⟩

private theorem execRwvCommon_rxToRo {S : BitVec 64 → Bool} {step : State → State}
    (hstep : ∀ s1 s2, StateRxToRo S s1 s2 → StateRxToRo S (step s1) (step s2))
    (isRead : Bool) {s_ro s : State} (hrel : StateRxToRo S s_ro s) :
    StateRxToRo S (execRwvCommon step isRead s_ro) (execRwvCommon step isRead s) := by
  have hrel0 := hrel
  rcases hrel with ⟨m, rfl, hm⟩
  unfold execRwvCommon
  have hpr := hstep _ _ (stateRxToRo_writeReg64 Reg.x2 0#64
    (stateRxToRo_writeReg64 Reg.x1 0#64 hrel0))
  rcases hpr with ⟨mp, hmp_eq, _⟩
  dsimp only
  rw [hmp_eq]
  cases (step ((s_ro.writeReg64 Reg.x1 0#64).writeReg64 Reg.x2 0#64)).status with
  | Running =>
    dsimp only
    simp only [mem_upd_readReg64, mem_upd_readReg32]
    apply stateRxToRo_ite; · exact ⟨m, rfl, hm⟩
    apply stateRxToRo_ite; · exact ⟨m, rfl, hm⟩
    apply stateRxToRo_ite; · exact ⟨m, rfl, hm⟩
    apply stateRxToRo_ite; · exact ⟨m, rfl, hm⟩
    have hiov := readIovecs_rxToRo hrel0 (s_ro.readReg64 Reg.x1) (s_ro.readReg32 Reg.x2).toNat
    cases r1 : readIovecs s_ro (s_ro.readReg64 Reg.x1) (s_ro.readReg32 Reg.x2).toNat <;>
      cases r2 : readIovecs { s_ro with mem := m } (s_ro.readReg64 Reg.x1) (s_ro.readReg32 Reg.x2).toNat <;>
      rw [r1, r2] at hiov
    · exact hiov
    · exact False.elim hiov
    · exact False.elim hiov
    · subst hiov; dsimp only
      apply stateRxToRo_ite; · exact ⟨m, rfl, hm⟩
      apply stateRxToRo_ite; · exact ⟨m, rfl, hm⟩
      apply stateRxToRo_ite; · exact ⟨m, rfl, hm⟩
      apply stateRxToRo_ite; · exact ⟨m, rfl, hm⟩
      exact execIovLoop_rxToRo hstep hrel0 _ 0 hrel0
  | _ => exact ⟨m, rfl, hm⟩

private theorem execMmapAt_rxToRo {S : BitVec 64 → Bool} {s_ro s : State}
    (base : BitVec 64) (size : Nat) (prot : BitVec 64)
    {bm_ro bm : Memory} (reclaimed : Nat)
    (hrel : StateRxToRo S s_ro s) (hbm : MemRxToRo S bm_ro bm) :
    StateRxToRo S (execMmapAt s_ro base size prot bm_ro reclaimed)
      (execMmapAt s base size prot bm reclaimed) := by
  have hrel0 := hrel
  rcases hrel with ⟨m, rfl, _⟩
  unfold execMmapAt
  dsimp only
  simp only [mem_upd_physMemAvail]
  apply stateRxToRo_ite
  · apply stateRxToRo_advancePC
    apply stateRxToRo_writeReg64
    apply stateRxToRo_ite
    · exact ⟨_, rfl, (hbm.mapZero _ _).setPermNonFrozen _ _ _⟩
    · exact ⟨_, rfl, (hbm.mapZero _ _).setPermNonFrozen _ _ _⟩
  · apply stateRxToRo_ite
    · exact stateRxToRo_setStatus _ hrel0
    · exact ⟨_, rfl, hbm.mapZero _ _⟩

private theorem execMprotect_rxToRo {S : BitVec 64 → Bool} {s_ro s : State}
    (hrel : StateRxToRo S s_ro s) :
    StateRxToRo S (execMprotect s_ro) (execMprotect s) ∨
      ∃ msg, (execMprotect s_ro).status = .Exception msg := by
  rcases hrel with ⟨m, rfl, hm⟩
  unfold execMprotect
  dsimp only
  simp only [mem_upd_readReg64, mem_upd_physMemAvail]
  refine execMprotect_ite (fun _ => Or.inl ⟨m, rfl, hm⟩) (fun _ => ?_)
  refine execMprotect_ite (fun _ => Or.inl ⟨m, rfl, hm⟩) (fun _ => ?_)
  refine execMprotect_ite (fun _ => Or.inl ⟨m, rfl, hm⟩) (fun hlen0 => ?_)
  refine execMprotect_ite (fun _ => Or.inl ⟨m, rfl, hm⟩) (fun _ => ?_)
  refine execMprotect_ite (fun _ => Or.inl ⟨m, rfl, hm⟩) (fun _ => ?_)
  refine execMprotect_ite (fun _ => ?_) (fun _ => ?_)
  · by_cases hrx1 : s_ro.mem.allPerm (· == some Perm.rx)
          (untaggedAddr (s_ro.readReg64 Reg.x0))
          (pageAlignUp (s_ro.readReg64 Reg.x1).toNat) = true
    · have hrx2 : m.allPerm (· == some Perm.rx)
          (untaggedAddr (s_ro.readReg64 Reg.x0))
          (pageAlignUp (s_ro.readReg64 Reg.x1).toNat) = true := by
        generalize untaggedAddr (s_ro.readReg64 Reg.x0) = addr at hrx1 ⊢
        generalize pageAlignUp (s_ro.readReg64 Reg.x1).toNat = n at hrx1 ⊢
        induction n generalizing addr with
        | zero => rfl
        | succ k ih =>
          simp only [Mem.allPerm, Bool.and_eq_true, beq_iff_eq] at hrx1 ⊢
          refine ⟨?_, ih (addr + 1#64) hrx1.2⟩
          cases hs : S addr with
          | false =>
            have hpeq : m.perm addr = s_ro.mem.perm addr := by
              simp [Mem.perm, (hm addr).1 hs]
            rw [hpeq, hrx1.1]
          | true =>
            obtain ⟨vm, b, h1', _⟩ := (hm addr).2 hs
            have : s_ro.mem.perm addr = some Perm.ro := by simp [Mem.perm, h1']
            rw [this] at hrx1; cases hrx1.1
      simp only [hrx1, hrx2, ↓reduceIte]
      exact Or.inl ⟨m, rfl, hm⟩
    · simp only [hrx1, hm.canMap_eq, hm.allPerm_eq (p := (·.mapped)) rfl]
      by_cases hcm : m.canMap (untaggedAddr (s_ro.readReg64 Reg.x0))
          (pageAlignUp (s_ro.readReg64 Reg.x1).toNat) = true
      · have hrx2_f : m.allPerm (· == some Perm.rx)
            (untaggedAddr (s_ro.readReg64 Reg.x0))
            (pageAlignUp (s_ro.readReg64 Reg.x1).toNat) = false := by
          have hlen_pos : 0 < (s_ro.readReg64 Reg.x1).toNat := by
            cases h : (s_ro.readReg64 Reg.x1).toNat with
            | zero => simp [h] at hlen0
            | succ _ => omega
          have hsz_pos : 0 < pageAlignUp (s_ro.readReg64 Reg.x1).toNat := by
            unfold pageAlignUp PAGE_SIZE; omega
          cases hsz : pageAlignUp (s_ro.readReg64 Reg.x1).toNat with
          | zero => omega
          | succ k =>
            rw [hsz] at hcm
            simp only [Mem.canMap, Mem.allPerm, Bool.and_eq_true,
              Bool.not_eq_true'] at hcm
            cases hp : m.perm (untaggedAddr (s_ro.readReg64 Reg.x0)) with
            | none => simp [Mem.allPerm, hp]
            | some q => simp [hp] at hcm
        simp only [hcm, hrx2_f, Bool.false_eq_true, ↓reduceIte]
        exact Or.inl ⟨m, rfl, hm⟩
      · simp only [hcm]
        by_cases hmp : (!m.allPerm (·.mapped) (untaggedAddr (s_ro.readReg64 Reg.x0))
            (pageAlignUp (s_ro.readReg64 Reg.x1).toNat)) = true
        · simp only [hmp, ↓reduceIte]; exact Or.inr ⟨_, rfl⟩
        · simp only [hmp]; exact Or.inr ⟨_, rfl⟩
  · simp only [hm.allPerm_eq (p := fun p => !p.frozen) rfl,
      hm.allPerm_eq (p := (·.mapped)) rfl, hm.canMap_eq, hm.countRw_eq]
    refine Or.inl ?_
    repeat (first | apply stateRxToRo_ite | exact ⟨m, rfl, hm⟩ | exact ⟨_, rfl, hm.setPermNonFrozen _ _ _⟩)

private theorem wrapSvcState_rxToRo {S : BitVec 64 → Bool}
    {s_ro s sRaw_ro sRaw : State}
    (hrel : StateRxToRo S s_ro s) (hraw : StateRxToRo S sRaw_ro sRaw) :
    StateRxToRo S (wrapSvcState s_ro sRaw_ro) (wrapSvcState s sRaw) := by
  rcases hrel with ⟨m, rfl, hm⟩
  rcases hraw with ⟨mRaw, rfl, hmRaw⟩
  refine ⟨_, rfl, ?_⟩
  intro a
  constructor
  · intro hs
    simp only [wrapSvcState, hm.perm_frozen_eq a, (hm a).1 hs, (hmRaw a).1 hs]
  · intro hs
    obtain ⟨vm, b, h1, h2⟩ := (hm a).2 hs
    have hf1 : (s_ro.mem.perm a).frozen = true := by simp [Mem.perm, h1]; decide
    have hf2 : (m.perm a).frozen = true := by simp [Mem.perm, h2]; decide
    exact ⟨vm, b, by simp [wrapSvcState, hf1, h1], by simp [hf2, h2]⟩

private theorem svc_ofFn_rxToRo {S : BitVec 64 → Bool} {f : State → State}
    (hf : ∀ s_ro s, StateRxToRo S s_ro s → StateRxToRo S (f s_ro) (f s))
    {s_ro s sRaw : State} (hrel : StateRxToRo S s_ro s) (h : SvcRel.ofFn f s sRaw) :
    ∃ sRaw_ro, SvcRel.ofFn f s_ro sRaw_ro ∧ StateRxToRo S sRaw_ro sRaw := by
  change sRaw = f s at h
  subst h
  exact ⟨f s_ro, rfl, hf s_ro s hrel⟩

private theorem dispatch_rxToRo {S : BitVec 64 → Bool}
    (tbl : List (BitVec 64 × Syscall.SyscallRel))
    (htbl : ∀ p ∈ tbl, ∀ s_ro s sRaw,
      StateRxToRo S s_ro s → p.2 s sRaw →
      (∃ sRaw_ro, p.2 s_ro sRaw_ro ∧ StateRxToRo S sRaw_ro sRaw) ∨
      (∃ sRaw_ro msg, p.2 s_ro sRaw_ro ∧ sRaw_ro.status = .Exception msg))
    {s_ro s sRaw : State} (hrel : StateRxToRo S s_ro s)
    (h : Syscall.dispatch tbl s sRaw) :
    (∃ sRaw_ro, Syscall.dispatch tbl s_ro sRaw_ro ∧ StateRxToRo S sRaw_ro sRaw) ∨
    (∃ sRaw_ro msg, Syscall.dispatch tbl s_ro sRaw_ro ∧ sRaw_ro.status = .Exception msg) := by
  have hrel0 := hrel
  rcases hrel with ⟨m, rfl, hm⟩
  unfold Syscall.dispatch at h ⊢
  simp only [mem_upd_readReg64] at h ⊢
  cases hf : tbl.find? (fun x => x.fst == s_ro.readReg64 Reg.x8) with
  | none =>
    rw [hf] at h
    subst h
    exact Or.inl ⟨_, rfl, ⟨m, rfl, hm⟩⟩
  | some p =>
    rw [hf] at h
    exact htbl p (List.mem_of_find?_eq_some hf) s_ro { s_ro with mem := m } sRaw hrel0 h

private theorem execRead_rxToRo {S : BitVec 64 → Bool} {s_ro s : State}
    (hrel : StateRxToRo S s_ro s) : StateRxToRo S (execRead s_ro) (execRead s) := by
  rcases hrel with ⟨m, rfl, hm⟩
  unfold execRead execReadCommon
  dsimp only
  simp only [mem_upd_readReg64, mem_upd_readReg32, mem_upd_fs, hm.canWrite_eq]
  cases s_ro.fs.fds ((s_ro.readReg32 Reg.x0).zeroExtend 64) <;>
    repeat (first | apply stateRxToRo_ite | exact ⟨m, rfl, hm⟩ | exact ⟨_, rfl, hm.writeBytes _ _⟩)

private theorem execWrite_rxToRo {S : BitVec 64 → Bool} {s_ro s : State}
    (hrel : StateRxToRo S s_ro s) : StateRxToRo S (execWrite s_ro) (execWrite s) := by
  rcases hrel with ⟨m, rfl, hm⟩
  unfold execWrite
  dsimp only
  simp only [mem_upd_readReg64, mem_upd_readReg32, mem_upd_fs,
    hm.canRead_eq, hm.readBytes_eq, hm.allPerm_eq (p := (·.r)) rfl]
  cases s_ro.fs.fds ((s_ro.readReg32 Reg.x0).zeroExtend 64) <;>
    repeat (first | apply stateRxToRo_ite | exact ⟨m, rfl, hm⟩)

private theorem execPread64_rxToRo {S : BitVec 64 → Bool} {s_ro s : State}
    (hrel : StateRxToRo S s_ro s) : StateRxToRo S (execPread64 s_ro) (execPread64 s) := by
  rcases hrel with ⟨m, rfl, hm⟩
  unfold execPread64 execReadCommon
  dsimp only
  simp only [mem_upd_readReg64, mem_upd_readReg32, mem_upd_fs, hm.canWrite_eq]
  cases s_ro.fs.fds ((s_ro.readReg32 Reg.x0).zeroExtend 64) <;>
    repeat (first | apply stateRxToRo_ite | exact ⟨m, rfl, hm⟩ | exact ⟨_, rfl, hm.writeBytes _ _⟩)

private theorem execReadv_rxToRo {S : BitVec 64 → Bool} {s_ro s : State}
    (hrel : StateRxToRo S s_ro s) : StateRxToRo S (execReadv s_ro) (execReadv s) :=
  execRwvCommon_rxToRo (fun _ _ => execRead_rxToRo) true hrel

private theorem execWritev_rxToRo {S : BitVec 64 → Bool} {s_ro s : State}
    (hrel : StateRxToRo S s_ro s) : StateRxToRo S (execWritev s_ro) (execWritev s) :=
  execRwvCommon_rxToRo (fun _ _ => execWrite_rxToRo) false hrel

private theorem applyOpenVerdict_rxToRo {S : BitVec 64 → Bool} {s_ro s : State}
    (hrel : StateRxToRo S s_ro s) (v : OpenVerdict) :
    StateRxToRo S (applyOpenVerdict s_ro v) (applyOpenVerdict s v) := by
  rcases hrel with ⟨m, rfl, hm⟩
  cases v with
  | opened _ _ ch => cases ch <;> exact ⟨m, rfl, hm⟩
  | errno _ => exact ⟨m, rfl, hm⟩
  | trap _ => exact ⟨m, rfl, hm⟩

private theorem execOpenat_rxToRo {S : BitVec 64 → Bool} {s_ro s : State}
    (hrel : StateRxToRo S s_ro s) : StateRxToRo S (execOpenat s_ro) (execOpenat s) := by
  have hrel0 := hrel
  rcases hrel with ⟨m, rfl, hm⟩
  unfold execOpenat
  dsimp only
  simp only [mem_upd_readReg64, mem_upd_readReg32, mem_upd_fs, readCString_eq hm]
  cases checkOpenFlags (s_ro.readReg32 Reg.x2) with
  | some v => exact applyOpenVerdict_rxToRo hrel0 v
  | none =>
    dsimp only
    cases readCString m (s_ro.readReg64 Reg.x1) with
    | trap _ => exact ⟨m, rfl, hm⟩
    | errno _ =>
      dsimp only
      cases s_ro.fs.allocFd <;> exact ⟨m, rfl, hm⟩
    | ok rawPath =>
      exact applyOpenVerdict_rxToRo hrel0 (openatPure s_ro.fs (s_ro.readReg32 Reg.x0) rawPath
        (s_ro.readReg32 Reg.x2) (s_ro.readReg32 Reg.x3))

private theorem execPpoll_rxToRo {S : BitVec 64 → Bool} {s_ro s : State}
    (hrel : StateRxToRo S s_ro s) : StateRxToRo S (execPpoll s_ro) (execPpoll s) := by
  rcases hrel with ⟨m, rfl, hm⟩
  unfold execPpoll
  dsimp only
  simp only [mem_upd_readReg64, mem_upd_readReg32, mem_upd_fs,
    hm.allPerm_eq (p := (·.r)) rfl, hm.canRead_eq, hm.read64_eq,
    allPpollReventsWritable_eq hm, anyPpollReventsWritable_eq hm]
  apply stateRxToRo_ite; · exact ⟨m, rfl, hm⟩
  apply stateRxToRo_ite; · exact ⟨m, rfl, hm⟩
  apply stateRxToRo_ite; · exact ⟨m, rfl, hm⟩
  apply stateRxToRo_ite; · exact ⟨m, rfl, hm⟩
  apply stateRxToRo_ite; · exact ⟨m, rfl, hm⟩
  apply stateRxToRo_ite; · exact ⟨m, rfl, hm⟩
  apply stateRxToRo_ite; · exact ⟨m, rfl, hm⟩
  apply stateRxToRo_ite; · exact ⟨m, rfl, hm⟩
  apply stateRxToRo_ite; · apply stateRxToRo_ite <;> exact ⟨m, rfl, hm⟩
  apply stateRxToRo_ite; · exact ⟨m, rfl, hm⟩
  apply stateRxToRo_ite; · exact ⟨m, rfl, hm⟩
  have hev := evalPpollEntries_rxToRo s_ro.fs (s_ro.readReg64 Reg.x0)
    (s_ro.readReg32 Reg.x1).toNat 0 0 hm
  cases h1 : evalPpollEntries s_ro.fs s_ro.mem (s_ro.readReg64 Reg.x0)
      (s_ro.readReg32 Reg.x1).toNat 0 0 <;>
    cases h2 : evalPpollEntries s_ro.fs m (s_ro.readReg64 Reg.x0)
      (s_ro.readReg32 Reg.x1).toNat 0 0 <;>
    rw [h1, h2] at hev
  · exact ⟨m, rfl, hm⟩
  · exact False.elim hev
  · exact False.elim hev
  · rename_i p1 p2
    rcases p1 with ⟨m1, c1⟩; rcases p2 with ⟨m2, c2⟩
    rcases hev with ⟨hm', rfl⟩
    apply stateRxToRo_ite
    · apply stateRxToRo_ite <;> exact ⟨m, rfl, hm⟩
    · exact ⟨_, rfl, hm'⟩

private theorem execBrk_rxToRo {S : BitVec 64 → Bool} {s_ro s : State}
    (hrel : StateRxToRo S s_ro s) : StateRxToRo S (execBrk s_ro) (execBrk s) := by
  rcases hrel with ⟨m, rfl, hm⟩
  unfold execBrk
  dsimp only
  simp only [mem_upd_readReg64, mem_upd_brkStart, mem_upd_brk, mem_upd_physMemAvail,
    hm.canMap_eq, hm.allPerm_eq (p := fun p => !p.frozen) rfl, hm.countRw_eq]
  repeat (first | apply stateRxToRo_ite | exact ⟨m, rfl, hm⟩ | exact ⟨_, rfl, hm.unmapNonFrozen _ _⟩ | exact ⟨_, rfl, hm.mapZero _ _⟩)

private theorem execMunmap_rxToRo {S : BitVec 64 → Bool} {s_ro s : State}
    (hrel : StateRxToRo S s_ro s) : StateRxToRo S (execMunmap s_ro) (execMunmap s) := by
  rcases hrel with ⟨m, rfl, hm⟩
  unfold execMunmap
  dsimp only
  simp only [mem_upd_readReg64, mem_upd_physMemAvail,
    hm.allPerm_eq (p := fun p => !p.frozen) rfl, hm.countRw_eq]
  repeat (first | apply stateRxToRo_ite | exact ⟨m, rfl, hm⟩ | exact ⟨_, rfl, hm.unmapNonFrozen _ _⟩)

private theorem execMadvise_rxToRo {S : BitVec 64 → Bool} {s_ro s : State}
    (hrel : StateRxToRo S s_ro s) : StateRxToRo S (execMadvise s_ro) (execMadvise s) := by
  rcases hrel with ⟨m, rfl, hm⟩
  unfold execMadvise
  dsimp only
  simp only [mem_upd_readReg64, mem_upd_readReg32,
    hm.allPerm_eq (p := fun p => !p.frozen) rfl, hm.allPerm_eq (p := (·.mapped)) rfl,
    hm.canMap_eq, hm.allAnon_eq]
  repeat (first | apply stateRxToRo_ite | exact ⟨m, rfl, hm⟩ | exact ⟨_, rfl, hm.zeroNonFrozen _ _⟩ | exact ⟨_, rfl, hm.madvFreeNonFrozen _ _⟩)

private theorem execMmapRel_rxToRo {S : BitVec 64 → Bool} {s_ro s sRaw : State}
    (hrel : StateRxToRo S s_ro s) (h : execMmapRel s sRaw) :
    ∃ sRaw_ro, execMmapRel s_ro sRaw_ro ∧ StateRxToRo S sRaw_ro sRaw := by
  have hrel0 := hrel; rcases hrel with ⟨m, rfl, hm⟩
  unfold execMmapRel at h ⊢
  dsimp only at h ⊢
  simp only [mem_upd_readReg64,
    hm.allPerm_eq (p := fun p => !p.frozen) rfl, hm.countRw_eq] at h ⊢
  refine exists_ite_rel h (fun _ h => by subst h; exact ⟨_, rfl, ⟨m, rfl, hm⟩⟩) (fun _ h => ?_)
  refine exists_ite_rel h (fun _ h => by subst h; exact ⟨_, rfl, ⟨m, rfl, hm⟩⟩) (fun _ h => ?_)
  refine exists_ite_rel h (fun _ h => ?_) (fun _ h => ?_)
  · refine exists_ite_rel h (fun _ h => by subst h; exact ⟨_, rfl, ⟨m, rfl, hm⟩⟩) (fun _ h => ?_)
    refine exists_ite_rel h (fun _ h => by subst h; exact ⟨_, rfl, ⟨m, rfl, hm⟩⟩) (fun _ h => ?_)
    subst h
    exact ⟨_, rfl, execMmapAt_rxToRo _ _ _ _ hrel0 (hm.unmapNonFrozen _ _)⟩
  · rcases h with ⟨base, hv, rfl⟩ | ⟨hno, rfl⟩
    · refine ⟨execMmapAt s_ro base _ _ _ _, Or.inl ⟨base, (hm.validMmapAddr_iff _ _).mpr hv, rfl⟩,
        execMmapAt_rxToRo _ _ _ 0 hrel0 hm⟩
    · refine ⟨s_ro.setStatus .OutOfMemory, Or.inr ⟨?_, rfl⟩, ⟨m, rfl, hm⟩⟩
      rintro ⟨base, hv⟩; exact hno ⟨base, (hm.validMmapAddr_iff _ _).mp hv⟩

private theorem execMremapRel_rxToRo {S : BitVec 64 → Bool} {s_ro s sRaw : State}
    (hrel : StateRxToRo S s_ro s) (h : execMremapRel s sRaw) :
    ∃ sRaw_ro, execMremapRel s_ro sRaw_ro ∧ StateRxToRo S sRaw_ro sRaw := by
  rcases hrel with ⟨m, rfl, hm⟩
  unfold execMremapRel at h ⊢
  dsimp only at h ⊢
  simp only [mem_upd_readReg64, mem_upd_physMemAvail,
    hm.canMap_eq, hm.allPerm_eq (p := fun p => !p.frozen) rfl,
    hm.allPerm_eq (p := (· == some Perm.rw)) rfl, hm.allAnon_eq] at h ⊢
  refine exists_ite_rel h (fun _ h => by subst h; exact ⟨_, rfl, ⟨m, rfl, hm⟩⟩) (fun _ h => ?_)
  refine exists_ite_rel h (fun _ h => by subst h; exact ⟨_, rfl, ⟨m, rfl, hm⟩⟩) (fun _ h => ?_)
  refine exists_ite_rel h (fun _ h => by subst h; exact ⟨_, rfl, ⟨m, rfl, hm⟩⟩) (fun _ h => ?_)
  refine exists_or_rel h (fun h => by subst h; exact ⟨_, rfl, ⟨m, rfl, hm⟩⟩) (fun h => ?_)
  refine exists_ite_rel h (fun _ h => ?_) (fun _ h => ?_)
  · refine exists_ite_rel h (fun _ h => by subst h; exact ⟨_, rfl, ⟨m, rfl, hm⟩⟩) (fun _ h => ?_)
    refine exists_ite_rel h (fun _ h => by subst h; exact ⟨_, rfl, ⟨m, rfl, hm⟩⟩) (fun _ h => ?_)
    refine exists_ite_rel h (fun _ h => by subst h; exact ⟨_, rfl, ⟨m, rfl, hm⟩⟩)
      (fun _ h => by subst h; exact ⟨_, rfl, ⟨m, rfl, hm⟩⟩)
  · refine exists_ite_rel h (fun _ h => by subst h; exact ⟨_, rfl, ⟨m, rfl, hm⟩⟩) (fun _ h => ?_)
    refine exists_ite_rel h (fun _ h => by subst h; exact ⟨_, rfl, ⟨m, rfl, hm⟩⟩) (fun _ h => ?_)
    refine exists_ite_rel h (fun _ h => by subst h; exact ⟨_, rfl, ⟨m, rfl, hm⟩⟩) (fun _ h => ?_)
    refine exists_ite_rel h (fun _ h => by subst h; exact ⟨_, rfl, ⟨m, rfl, hm⟩⟩) (fun _ h => ?_)
    refine exists_or_rel h (fun h => by subst h; exact ⟨_, rfl, ⟨m, rfl, hm⟩⟩) (fun h => ?_)
    refine exists_ite_rel h (fun _ h => ?_) (fun _ h => ?_)
    · refine exists_ite_rel h (fun _ h => by subst h; exact ⟨_, rfl, ⟨_, rfl, hm.remapRw _ _ _ _⟩⟩) (fun _ h => ?_)
      refine exists_ite_rel h (fun _ h => by subst h; exact ⟨_, rfl, ⟨m, rfl, hm⟩⟩) (fun _ h => ?_)
      refine exists_ite_rel h (fun _ h => by subst h; exact ⟨_, rfl, ⟨m, rfl, hm⟩⟩)
        (fun _ h => by subst h; exact ⟨_, rfl, ⟨_, rfl, hm.remapRw _ _ _ _⟩⟩)
    · have hu := hm.unmapNonFrozen (untaggedAddr (s_ro.readReg64 Reg.x0))
        (pageAlignUp (s_ro.readReg64 Reg.x1).toNat)
      rcases h with ⟨nb, hv, rfl⟩ | ⟨hno, rfl⟩
      · refine ⟨_, Or.inl ⟨nb, (hu.validMmapAddr_iff _ _).mpr hv, rfl⟩, ?_⟩
        apply stateRxToRo_ite
        · exact ⟨m, rfl, hm⟩
        · exact ⟨_, rfl, hm.remapRw _ _ _ _⟩
      · refine ⟨_, Or.inr ⟨?_, rfl⟩, ⟨m, rfl, hm⟩⟩
        rintro ⟨nb, hv⟩; exact hno ⟨nb, (hu.validMmapAddr_iff _ _).mp hv⟩

private theorem deliverPending_rxToRo {S : BitVec 64 → Bool} {s2_ro s2 : State}
    (hrel : StateRxToRo S s2_ro s2) :
    StateRxToRo S
      (let deliverable := s2_ro.sigPending &&& ~~~s2_ro.sigMask
       if deliverable == 0#64 then s2_ro
       else if deliverable == SIGABRT_MASK then
         let s3 := s2_ro.setSigPending (s2_ro.sigPending &&& ~~~SIGABRT_MASK)
         let disp := (s3.getSigAction LINUX_SIGABRT).handler
         if disp == SIG_DFL then s3.setStatus (.Signaled 6#7)
         else if disp == SIG_IGN then s3
         else s3.setStatus (.Exception "unmodeled signal handler delivery")
       else s2_ro.setStatus (.Exception "unmodeled pending signal delivery"))
      (let deliverable := s2.sigPending &&& ~~~s2.sigMask
       if deliverable == 0#64 then s2
       else if deliverable == SIGABRT_MASK then
         let s3 := s2.setSigPending (s2.sigPending &&& ~~~SIGABRT_MASK)
         let disp := (s3.getSigAction LINUX_SIGABRT).handler
         if disp == SIG_DFL then s3.setStatus (.Signaled 6#7)
         else if disp == SIG_IGN then s3
         else s3.setStatus (.Exception "unmodeled signal handler delivery")
       else s2.setStatus (.Exception "unmodeled pending signal delivery")) := by
  rcases hrel with ⟨m, rfl, hm⟩
  dsimp only
  simp only [mem_upd_sigPending, mem_upd_sigMask, CpuState.setSigPending]
  repeat (first | apply stateRxToRo_ite | exact ⟨m, rfl, hm⟩)

private theorem writeOldBuf_rxToRo {S : BitVec 64 → Bool} {s1_ro s1 : State}
    (ptr : BitVec 64) (n : Nat) (oldBs : List (BitVec 8))
    (hrel : StateRxToRo S s1_ro s1) :
    StateRxToRo S
      (if ptr == 0#64 then (s1_ro.writeReg64 Reg.x0 0#64).advancePC
       else if !decide (ptr.toNat + n ≤ 2 ^ 64) || !s1_ro.mem.canWrite ptr n then
         (s1_ro.writeReg64 Reg.x0 EFAULT_RET).advancePC
       else ((s1_ro.setMem (s1_ro.mem.writeBytes ptr oldBs)).writeReg64 Reg.x0 0#64).advancePC)
      (if ptr == 0#64 then (s1.writeReg64 Reg.x0 0#64).advancePC
       else if !decide (ptr.toNat + n ≤ 2 ^ 64) || !s1.mem.canWrite ptr n then
         (s1.writeReg64 Reg.x0 EFAULT_RET).advancePC
       else ((s1.setMem (s1.mem.writeBytes ptr oldBs)).writeReg64 Reg.x0 0#64).advancePC) := by
  rcases hrel with ⟨m, rfl, hm⟩
  rw [hm.canWrite_eq]
  apply stateRxToRo_ite; · exact ⟨m, rfl, hm⟩
  apply stateRxToRo_ite; · exact ⟨m, rfl, hm⟩
  exact ⟨_, rfl, hm.writeBytes _ oldBs⟩

private theorem execRtSigprocmask_rxToRo {S : BitVec 64 → Bool} {s_ro s : State}
    (hrel : StateRxToRo S s_ro s) :
    StateRxToRo S (execRtSigprocmask s_ro) (execRtSigprocmask s) := by
  rcases hrel with ⟨m, rfl, hm⟩
  unfold execRtSigprocmask
  dsimp only
  rw [hm.allPerm_eq (p := (·.r)) rfl, hm.canRead_eq, hm.read64_eq]
  apply stateRxToRo_ite; · exact ⟨m, rfl, hm⟩
  apply stateRxToRo_ite; · exact ⟨m, rfl, hm⟩
  apply stateRxToRo_ite; · exact ⟨m, rfl, hm⟩
  apply stateRxToRo_ite; · exact ⟨m, rfl, hm⟩
  apply stateRxToRo_ite; · exact ⟨m, rfl, hm⟩
  apply deliverPending_rxToRo
  apply writeOldBuf_rxToRo
  apply stateRxToRo_ite
  · exact ⟨m, rfl, hm⟩
  · exact ⟨m, rfl, hm⟩

private theorem execSigaltstack_rxToRo {S : BitVec 64 → Bool} {s_ro s : State}
    (hrel : StateRxToRo S s_ro s) :
    StateRxToRo S (execSigaltstack s_ro) (execSigaltstack s) := by
  rcases hrel with ⟨m, rfl, hm⟩
  unfold execSigaltstack
  dsimp only
  rw [hm.read64_eq, hm.read32_eq, hm.read64_eq, hm.allPerm_eq (p := (·.r)) rfl, hm.canRead_eq]
  apply stateRxToRo_ite; · exact ⟨m, rfl, hm⟩
  apply stateRxToRo_ite; · exact ⟨m, rfl, hm⟩
  apply stateRxToRo_ite; · exact ⟨m, rfl, hm⟩
  apply stateRxToRo_ite; · exact ⟨m, rfl, hm⟩
  apply stateRxToRo_ite; · exact ⟨m, rfl, hm⟩
  apply writeOldBuf_rxToRo
  apply stateRxToRo_ite; · exact ⟨m, rfl, hm⟩
  apply stateRxToRo_ite <;> exact ⟨m, rfl, hm⟩

private theorem execRtSigaction_rxToRo {S : BitVec 64 → Bool} {s_ro s : State}
    (hrel : StateRxToRo S s_ro s) :
    StateRxToRo S (execRtSigaction s_ro) (execRtSigaction s) := by
  rcases hrel with ⟨m, rfl, hm⟩
  unfold execRtSigaction
  dsimp only
  rw [hm.allPerm_eq (p := (·.r)) rfl, hm.canRead_eq,
    hm.read64_eq (s_ro.readReg64 Reg.x1),
    hm.read64_eq (s_ro.readReg64 Reg.x1 + 8#64),
    hm.read64_eq (s_ro.readReg64 Reg.x1 + 16#64),
    hm.read64_eq (s_ro.readReg64 Reg.x1 + 24#64)]
  apply stateRxToRo_ite; · exact ⟨m, rfl, hm⟩
  apply stateRxToRo_ite; · exact ⟨m, rfl, hm⟩
  apply stateRxToRo_ite; · exact ⟨m, rfl, hm⟩
  apply stateRxToRo_ite; · exact ⟨m, rfl, hm⟩
  apply stateRxToRo_ite; · exact ⟨m, rfl, hm⟩
  apply stateRxToRo_ite; · exact ⟨m, rfl, hm⟩
  apply writeOldBuf_rxToRo
  apply stateRxToRo_ite; · exact ⟨m, rfl, hm⟩
  apply stateRxToRo_ite <;> exact ⟨m, rfl, hm⟩

private theorem execClockGettimeRel_rxToRo {S : BitVec 64 → Bool} {s_ro s sRaw : State}
    (hrel : StateRxToRo S s_ro s) (h : execClockGettimeRel s sRaw) :
    ∃ sRaw_ro, execClockGettimeRel s_ro sRaw_ro ∧ StateRxToRo S sRaw_ro sRaw := by
  rcases hrel with ⟨m, rfl, hm⟩
  unfold execClockGettimeRel at h ⊢
  dsimp only at h ⊢
  simp only [mem_upd_readReg64, mem_upd_readReg32, hm.canWrite_eq] at h ⊢
  refine exists_ite_rel h (fun _ h => by subst h; exact ⟨_, rfl, ⟨m, rfl, hm⟩⟩) (fun _ h => ?_)
  refine exists_ite_rel h (fun _ h => by subst h; exact ⟨_, rfl, ⟨m, rfl, hm⟩⟩) (fun _ h => ?_)
  rcases h with ⟨ts, rfl⟩
  refine ⟨_, ⟨ts, rfl⟩, ?_⟩
  generalize encodeTimespec ts = bs
  exact ⟨_, rfl, hm.writeBytes _ bs⟩

private theorem execGetrandomRel_rxToRo {S : BitVec 64 → Bool} {s_ro s sRaw : State}
    (hrel : StateRxToRo S s_ro s) (h : execGetrandomRel s sRaw) :
    ∃ sRaw_ro, execGetrandomRel s_ro sRaw_ro ∧ StateRxToRo S sRaw_ro sRaw := by
  rcases hrel with ⟨m, rfl, hm⟩
  unfold execGetrandomRel at h ⊢
  dsimp only at h ⊢
  simp only [mem_upd_readReg64, mem_upd_readReg32, hm.canWrite_eq] at h ⊢
  refine exists_ite_rel h (fun _ h => by subst h; exact ⟨_, rfl, ⟨m, rfl, hm⟩⟩) (fun _ h => ?_)
  refine exists_ite_rel h (fun _ h => by subst h; exact ⟨_, rfl, ⟨m, rfl, hm⟩⟩) (fun _ h => ?_)
  refine exists_ite_rel h (fun _ h => ?_) (fun _ h => ?_)
  · refine exists_ite_rel h (fun _ h => by subst h; exact ⟨_, rfl, ⟨m, rfl, hm⟩⟩)
      (fun _ h => by subst h; exact ⟨_, rfl, ⟨m, rfl, hm⟩⟩)
  · refine exists_ite_rel h (fun _ h => ?_) (fun _ h => ?_)
    · refine exists_ite_rel h (fun _ h => by subst h; exact ⟨_, rfl, ⟨m, rfl, hm⟩⟩)
        (fun _ h => by subst h; exact ⟨_, rfl, ⟨m, rfl, hm⟩⟩)
    · rcases h with ⟨bs, hlen, rfl⟩
      exact ⟨_, ⟨bs, hlen, rfl⟩, ⟨_, rfl, hm.writeBytes _ _⟩⟩

private theorem execSchedGetaffinityRel_rxToRo {S : BitVec 64 → Bool} {s_ro s sRaw : State}
    (hrel : StateRxToRo S s_ro s) (h : execSchedGetaffinityRel s sRaw) :
    ∃ sRaw_ro, execSchedGetaffinityRel s_ro sRaw_ro ∧ StateRxToRo S sRaw_ro sRaw := by
  rcases hrel with ⟨m, rfl, hm⟩
  unfold execSchedGetaffinityRel at h ⊢
  dsimp only at h ⊢
  simp only [mem_upd_readReg64, mem_upd_readReg32, hm.canWrite_eq] at h ⊢
  refine exists_ite_rel h (fun _ h => by subst h; exact ⟨_, rfl, ⟨m, rfl, hm⟩⟩) (fun _ h => ?_)
  rcases h with ⟨nr, h1, h2, hrest⟩
  have hinner : ∃ r,
      (if ((s_ro.readReg32 Reg.x1 * 8#32).toNat < nr) then
          r = (s_ro.writeReg64 Reg.x0 (-EINVAL)).advancePC
        else
          r = (s_ro.writeReg64 Reg.x0 (-ENOMEM)).advancePC ∨
          if (s_ro.readReg32 Reg.x0).slt 0#32 then
            r = (s_ro.writeReg64 Reg.x0 (-ESRCH)).advancePC
          else if s_ro.readReg32 Reg.x0 != 0#32 && s_ro.readReg32 Reg.x0 != 1#32 then
            r = s_ro.setStatus (.Exception "unmodeled sched_getaffinity pid")
          else
            r = (s_ro.writeReg64 Reg.x0 (-EPERM)).advancePC ∨
            let cpumaskSize := ((nr + 63) / 64) * 8
            let retlen := min (s_ro.readReg32 Reg.x1).toNat cpumaskSize
            if !decide ((s_ro.readReg64 Reg.x2).toNat + retlen ≤ USER_VA_LIMIT) || !m.canWrite (s_ro.readReg64 Reg.x2) retlen then
              if !decide ((s_ro.readReg64 Reg.x2).toNat + retlen ≤ USER_VA_LIMIT) || !m.canWrite (s_ro.readReg64 Reg.x2) 1 then
                r = (s_ro.writeReg64 Reg.x0 EFAULT_RET).advancePC
              else
                r = s_ro.setStatus (.Exception "unmodeled sched_getaffinity partial-fault copy_to_user")
            else
              ∃ words : List (BitVec 64),
                let outBytes := encodeSchedAffinityMask nr words (retlen / 8)
                r = ((s_ro.setMem (s_ro.mem.writeBytes (s_ro.readReg64 Reg.x2) outBytes)).writeReg64
                  Reg.x0 (BitVec.ofNat 64 retlen)).advancePC) ∧
      StateRxToRo S r sRaw := by
    refine exists_ite_rel hrest (fun _ h => by subst h; exact ⟨_, rfl, ⟨m, rfl, hm⟩⟩) (fun _ h => ?_)
    refine exists_or_rel h (fun h => by subst h; exact ⟨_, rfl, ⟨m, rfl, hm⟩⟩) (fun h => ?_)
    refine exists_ite_rel h (fun _ h => by subst h; exact ⟨_, rfl, ⟨m, rfl, hm⟩⟩) (fun _ h => ?_)
    refine exists_ite_rel h (fun _ h => by subst h; exact ⟨_, rfl, ⟨m, rfl, hm⟩⟩) (fun _ h => ?_)
    refine exists_or_rel h (fun h => by subst h; exact ⟨_, rfl, ⟨m, rfl, hm⟩⟩) (fun h => ?_)
    dsimp only at h ⊢
    refine exists_ite_rel h (fun _ h => ?_) (fun _ h => ?_)
    · refine exists_ite_rel h (fun _ h => by subst h; exact ⟨_, rfl, ⟨m, rfl, hm⟩⟩)
        (fun _ h => by subst h; exact ⟨_, rfl, ⟨m, rfl, hm⟩⟩)
    · rcases h with ⟨words, rfl⟩
      exact ⟨_, ⟨words, rfl⟩, ⟨_, rfl, hm.writeBytes _ _⟩⟩
  obtain ⟨r, hr, hrel_r⟩ := hinner
  exact ⟨r, ⟨nr, h1, h2, hr⟩, hrel_r⟩

private theorem execExit_rxToRo {S : BitVec 64 → Bool} {s1 s2 : State}
    (h : StateRxToRo S s1 s2) : StateRxToRo S (execExit s1) (execExit s2) := by
  rcases h with ⟨m, rfl, hm⟩; unfold execExit; simp only [mem_upd_readReg64]; exact ⟨m, rfl, hm⟩

private theorem execFcntl_rxToRo {S : BitVec 64 → Bool} {s1 s2 : State}
    (h : StateRxToRo S s1 s2) : StateRxToRo S (execFcntl s1) (execFcntl s2) := by
  rcases h with ⟨m, rfl, hm⟩; unfold execFcntl withOpenFd; dsimp only
  simp only [mem_upd_readReg64, mem_upd_readReg32, mem_upd_fs]
  cases s1.fs.fds ((s1.readReg32 Reg.x0).zeroExtend 64) <;>
    repeat (first | apply stateRxToRo_ite | exact ⟨m, rfl, hm⟩)

private theorem execIoctl_rxToRo {S : BitVec 64 → Bool} {s1 s2 : State}
    (h : StateRxToRo S s1 s2) : StateRxToRo S (execIoctl s1) (execIoctl s2) := by
  rcases h with ⟨m, rfl, hm⟩; unfold execIoctl withOpenFd; dsimp only
  simp only [mem_upd_readReg64, mem_upd_readReg32, mem_upd_fs, hm.canWrite_eq]
  cases s1.fs.fds ((s1.readReg32 Reg.x0).zeroExtend 64) <;>
    repeat (first | apply stateRxToRo_ite | exact ⟨m, rfl, hm⟩ | exact ⟨_, rfl, hm.writeBytes _ _⟩)

private theorem execClose_rxToRo {S : BitVec 64 → Bool} {s1 s2 : State}
    (h : StateRxToRo S s1 s2) : StateRxToRo S (execClose s1) (execClose s2) := by
  rcases h with ⟨m, rfl, hm⟩; unfold execClose withOpenFd; dsimp only
  simp only [mem_upd_readReg32, mem_upd_fs]
  cases s1.fs.fds ((s1.readReg32 Reg.x0).zeroExtend 64) <;>
    repeat (first | apply stateRxToRo_ite | exact ⟨m, rfl, hm⟩)

private theorem execLseek_rxToRo {S : BitVec 64 → Bool} {s1 s2 : State}
    (h : StateRxToRo S s1 s2) : StateRxToRo S (execLseek s1) (execLseek s2) := by
  rcases h with ⟨m, rfl, hm⟩; unfold execLseek withOpenFd; dsimp only
  simp only [mem_upd_readReg64, mem_upd_readReg32, mem_upd_fs]
  cases s1.fs.fds ((s1.readReg32 Reg.x0).zeroExtend 64) with
  | none => repeat (first | apply stateRxToRo_ite | exact ⟨m, rfl, hm⟩)
  | some desc =>
    apply stateRxToRo_ite; · exact ⟨m, rfl, hm⟩
    apply stateRxToRo_ite; · exact ⟨m, rfl, hm⟩
    apply stateRxToRo_ite; · repeat (first | apply stateRxToRo_ite | exact ⟨m, rfl, hm⟩)
    by_cases hw0 : (s1.readReg32 Reg.x2 == 0#32) = true
    · simp only [hw0, ↓reduceIte]; repeat (first | apply stateRxToRo_ite | exact ⟨m, rfl, hm⟩)
    · simp only [hw0]
      by_cases hw1 : (s1.readReg32 Reg.x2 == 1#32) = true
      · simp only [hw1, ↓reduceIte]; repeat (first | apply stateRxToRo_ite | exact ⟨m, rfl, hm⟩)
      · simp only [hw1]
        by_cases hw2 : (s1.readReg32 Reg.x2 == 2#32) = true
        · simp only [hw2, ↓reduceIte]; repeat (first | apply stateRxToRo_ite | exact ⟨m, rfl, hm⟩)
        · simp only [hw2]; exact ⟨m, rfl, hm⟩

private theorem execFstat_rxToRo {S : BitVec 64 → Bool} {s1 s2 : State}
    (h : StateRxToRo S s1 s2) : StateRxToRo S (execFstat s1) (execFstat s2) := by
  rcases h with ⟨m, rfl, hm⟩; unfold execFstat withOpenFd; dsimp only
  simp only [mem_upd_readReg64, mem_upd_readReg32, mem_upd_fs, hm.canWrite_eq]
  cases s1.fs.fds ((s1.readReg32 Reg.x0).zeroExtend 64) with
  | none => repeat (first | apply stateRxToRo_ite | exact ⟨m, rfl, hm⟩)
  | some desc =>
    apply stateRxToRo_ite; · exact ⟨m, rfl, hm⟩
    apply stateRxToRo_ite; · exact ⟨m, rfl, hm⟩
    apply stateRxToRo_ite; · exact ⟨m, rfl, hm⟩
    generalize encodeLinuxStat (if (desc.kind == .localDir) = true then .dir
      else (s1.fs.files desc.path).getD (.file [])) = bs
    exact ⟨_, rfl, hm.writeBytes _ bs⟩

private theorem execTkill_rxToRo {S : BitVec 64 → Bool} {s1 s2 : State}
    (h : StateRxToRo S s1 s2) : StateRxToRo S (execTkill s1) (execTkill s2) := by
  rcases h with ⟨m, rfl, hm⟩; unfold execTkill execSendSpecific; dsimp only
  simp only [mem_upd_readReg32, mem_upd_sigMask, mem_upd_sigPending, mem_upd_getSigAction]
  repeat (first | apply stateRxToRo_ite | exact ⟨m, rfl, hm⟩)

private theorem execTgkill_rxToRo {S : BitVec 64 → Bool} {s1 s2 : State}
    (h : StateRxToRo S s1 s2) : StateRxToRo S (execTgkill s1) (execTgkill s2) := by
  rcases h with ⟨m, rfl, hm⟩; unfold execTgkill execSendSpecific; dsimp only
  simp only [mem_upd_readReg32, mem_upd_sigMask, mem_upd_sigPending, mem_upd_getSigAction]
  repeat (first | apply stateRxToRo_ite | exact ⟨m, rfl, hm⟩)

private theorem execSetTidAddress_rxToRo {S : BitVec 64 → Bool} {s1 s2 : State}
    (h : StateRxToRo S s1 s2) : StateRxToRo S (execSetTidAddress s1) (execSetTidAddress s2) := by
  rcases h with ⟨m, rfl, hm⟩; unfold execSetTidAddress; exact ⟨m, rfl, hm⟩

private theorem execFutex_rxToRo {S : BitVec 64 → Bool} {s1 s2 : State}
    (h : StateRxToRo S s1 s2) : StateRxToRo S (execFutex s1) (execFutex s2) := by
  rcases h with ⟨m, rfl, hm⟩; unfold execFutex; dsimp only
  simp only [mem_upd_readReg64, mem_upd_readReg32, hm.canWrite_eq, hm.allPerm_eq (p := (·.r)) rfl]
  repeat (first | apply stateRxToRo_ite | exact ⟨m, rfl, hm⟩)

private theorem execGetpid_rxToRo {S : BitVec 64 → Bool} {s1 s2 : State}
    (h : StateRxToRo S s1 s2) : StateRxToRo S (execGetpid s1) (execGetpid s2) := by
  rcases h with ⟨m, rfl, hm⟩; unfold execGetpid; exact ⟨m, rfl, hm⟩

/-- Every `Syscall.standard` supervisor call either preserves `StateRxToRo S` or
drives `s_ro` into an `.Exception` (specifically `mprotect PROT_RX` touching `S`). -/
theorem evalSvcRel_standard_rxToRo {S : BitVec 64 → Bool} {s_ro s s' : State}
    (hrel : StateRxToRo S s_ro s) (hsvc : evalSvcRel Syscall.standard s s') :
    (∃ s'_ro, evalSvcRel Syscall.standard s_ro s'_ro ∧ StateRxToRo S s'_ro s') ∨
    (∃ s'_ro msg, evalSvcRel Syscall.standard s_ro s'_ro ∧ s'_ro.status = .Exception msg) := by
  rcases hsvc with ⟨sRaw, hstd, rfl⟩
  have hdisp :
      (∃ sRaw_ro, Syscall.standard s_ro sRaw_ro ∧ StateRxToRo S sRaw_ro sRaw) ∨
      (∃ sRaw_ro msg, Syscall.standard s_ro sRaw_ro ∧ sRaw_ro.status = .Exception msg) := by
    refine dispatch_rxToRo Syscall.standardTable (fun p hp s1 s2 sr h12 h2r => ?_) hrel hstd
    simp only [Syscall.standardTable, Syscall.stdioTable, Syscall.fileIoOnlyTable,
      Syscall.pollTable, Syscall.allocTable, Syscall.signalsTable, Syscall.timeTable,
      Syscall.randomTable, Syscall.miscTable, List.mem_append, List.mem_cons,
      List.not_mem_nil, or_false] at hp
    rcases hp with (((((((rfl | rfl | rfl | rfl | rfl | rfl) |
      (rfl | rfl | rfl | rfl | rfl | rfl | rfl)) | rfl) |
      (rfl | rfl | rfl | rfl | rfl | rfl)) |
      (rfl | rfl | rfl | rfl | rfl)) | rfl) | rfl) |
      (rfl | rfl | rfl | rfl | rfl)
    · exact Or.inl (svc_ofFn_rxToRo (fun _ _ => execRead_rxToRo) h12 h2r)
    · exact Or.inl (svc_ofFn_rxToRo (fun _ _ => execWrite_rxToRo) h12 h2r)
    · exact Or.inl (svc_ofFn_rxToRo (fun _ _ => execReadv_rxToRo) h12 h2r)
    · exact Or.inl (svc_ofFn_rxToRo (fun _ _ => execWritev_rxToRo) h12 h2r)
    · exact Or.inl (svc_ofFn_rxToRo (fun _ _ => execExit_rxToRo) h12 h2r)
    · exact Or.inl (svc_ofFn_rxToRo (fun _ _ => execExit_rxToRo) h12 h2r)
    · exact Or.inl (svc_ofFn_rxToRo (fun _ _ => execFcntl_rxToRo) h12 h2r)
    · exact Or.inl (svc_ofFn_rxToRo (fun _ _ => execIoctl_rxToRo) h12 h2r)
    · exact Or.inl (svc_ofFn_rxToRo (fun _ _ => execOpenat_rxToRo) h12 h2r)
    · exact Or.inl (svc_ofFn_rxToRo (fun _ _ => execClose_rxToRo) h12 h2r)
    · exact Or.inl (svc_ofFn_rxToRo (fun _ _ => execLseek_rxToRo) h12 h2r)
    · exact Or.inl (svc_ofFn_rxToRo (fun _ _ => execPread64_rxToRo) h12 h2r)
    · exact Or.inl (svc_ofFn_rxToRo (fun _ _ => execFstat_rxToRo) h12 h2r)
    · exact Or.inl (svc_ofFn_rxToRo (fun _ _ => execPpoll_rxToRo) h12 h2r)
    · exact Or.inl (svc_ofFn_rxToRo (fun _ _ => execBrk_rxToRo) h12 h2r)
    · exact Or.inl (svc_ofFn_rxToRo (fun _ _ => execMunmap_rxToRo) h12 h2r)
    · exact Or.inl (execMremapRel_rxToRo h12 h2r)
    · exact Or.inl (execMmapRel_rxToRo h12 h2r)
    · change sr = execMprotect s2 at h2r; subst h2r
      rcases execMprotect_rxToRo h12 with hok | ⟨msg, hmsg⟩
      · exact Or.inl ⟨execMprotect s1, rfl, hok⟩
      · exact Or.inr ⟨execMprotect s1, msg, rfl, hmsg⟩
    · exact Or.inl (svc_ofFn_rxToRo (fun _ _ => execMadvise_rxToRo) h12 h2r)
    · exact Or.inl (svc_ofFn_rxToRo (fun _ _ => execTkill_rxToRo) h12 h2r)
    · exact Or.inl (svc_ofFn_rxToRo (fun _ _ => execTgkill_rxToRo) h12 h2r)
    · exact Or.inl (svc_ofFn_rxToRo (fun _ _ => execSigaltstack_rxToRo) h12 h2r)
    · exact Or.inl (svc_ofFn_rxToRo (fun _ _ => execRtSigaction_rxToRo) h12 h2r)
    · exact Or.inl (svc_ofFn_rxToRo (fun _ _ => execRtSigprocmask_rxToRo) h12 h2r)
    · exact Or.inl (execClockGettimeRel_rxToRo h12 h2r)
    · exact Or.inl (execGetrandomRel_rxToRo h12 h2r)
    · exact Or.inl (svc_ofFn_rxToRo (fun _ _ => execSetTidAddress_rxToRo) h12 h2r)
    · exact Or.inl (svc_ofFn_rxToRo (fun _ _ => execFutex_rxToRo) h12 h2r)
    · exact Or.inl (execSchedGetaffinityRel_rxToRo h12 h2r)
    · exact Or.inl (svc_ofFn_rxToRo (fun _ _ => execGetpid_rxToRo) h12 h2r)
    · exact Or.inl (svc_ofFn_rxToRo (fun _ _ => execGetpid_rxToRo) h12 h2r)
  rcases hdisp with ⟨sRaw_ro, h1, h2⟩ | ⟨sRaw_ro, msg, h1, hmsg⟩
  · exact Or.inl ⟨wrapSvcState s_ro sRaw_ro, ⟨sRaw_ro, h1, rfl⟩,
      wrapSvcState_rxToRo hrel h2⟩
  · exact Or.inr ⟨wrapSvcState s_ro sRaw_ro, msg, ⟨sRaw_ro, h1, rfl⟩, by
      simpa [wrapSvcState] using hmsg⟩

/-! ## 5. Main `ProcessRunsTo` Transfer & Non-Execution Theorem -/

private theorem evalSvcRel_standard_exists (s : State) :
    ∃ s', evalSvcRel Syscall.standard s s' := by
  suffices h : ∃ sRaw, Syscall.standard s sRaw by
    obtain ⟨sRaw, hraw⟩ := h; exact ⟨wrapSvcState s sRaw, sRaw, hraw, rfl⟩
  unfold Syscall.standard Syscall.dispatch
  cases hf : Syscall.standardTable.find? (fun p => p.fst == s.readReg64 Reg.x8) with
  | none => exact ⟨_, rfl⟩
  | some p =>
    have hp := List.mem_of_find?_eq_some hf
    simp only [Syscall.standardTable, Syscall.stdioTable, Syscall.fileIoOnlyTable,
      Syscall.pollTable, Syscall.allocTable, Syscall.signalsTable, Syscall.timeTable,
      Syscall.randomTable, Syscall.miscTable, List.mem_append, List.mem_cons,
      List.not_mem_nil, or_false] at hp
    rcases hp with (((((((rfl | rfl | rfl | rfl | rfl | rfl) |
      (rfl | rfl | rfl | rfl | rfl | rfl | rfl)) | rfl) |
      (rfl | rfl | rfl | rfl | rfl | rfl)) |
      (rfl | rfl | rfl | rfl | rfl)) | rfl) | rfl) |
      (rfl | rfl | rfl | rfl | rfl)
    · exact ⟨_, rfl⟩
    · exact ⟨_, rfl⟩
    · exact ⟨_, rfl⟩
    · exact ⟨_, rfl⟩
    · exact ⟨_, rfl⟩
    · exact ⟨_, rfl⟩
    · exact ⟨_, rfl⟩
    · exact ⟨_, rfl⟩
    · exact ⟨_, rfl⟩
    · exact ⟨_, rfl⟩
    · exact ⟨_, rfl⟩
    · exact ⟨_, rfl⟩
    · exact ⟨_, rfl⟩
    · exact ⟨_, rfl⟩
    · exact ⟨_, rfl⟩
    · exact ⟨_, rfl⟩
    · dsimp only [execMremapRel]
      cases h1 : (s.readReg64 Reg.x3 != 0#64 && s.readReg64 Reg.x3 != MREMAP_MAYMOVE)
      · simp only [Bool.false_eq_true, ↓reduceIte]
        cases h2 : ((untaggedAddr (s.readReg64 Reg.x0)).toNat % PAGE_SIZE != 0 ||
            (s.readReg64 Reg.x2).toNat == 0 ||
            !decide ((s.readReg64 Reg.x2).toNat ≤ USER_VA_LIMIT))
        · simp only [Bool.false_eq_true, ↓reduceIte]
          cases h3 : ((s.readReg64 Reg.x1).toNat == 0 ||
              !decide ((s.readReg64 Reg.x1).toNat ≤ 2 ^ 64 - PAGE_SIZE))
          · simp only [Bool.false_eq_true, ↓reduceIte]; exact ⟨_, Or.inl rfl⟩
          · simp only [↓reduceIte]; exact ⟨_, rfl⟩
        · simp only [↓reduceIte]; exact ⟨_, rfl⟩
      · simp only [↓reduceIte]; exact ⟨_, rfl⟩
    · unfold execMmapRel; dsimp only
      split
      · exact ⟨_, rfl⟩
      split
      · exact ⟨_, rfl⟩
      split
      · split
        · exact ⟨_, rfl⟩
        split
        · exact ⟨_, rfl⟩
        exact ⟨_, rfl⟩
      · rcases Classical.em (∃ b, ValidMmapAddr s.mem b _) with ⟨b, hb⟩ | hno
        · exact ⟨_, Or.inl ⟨b, hb, rfl⟩⟩
        · exact ⟨_, Or.inr ⟨hno, rfl⟩⟩
    · exact ⟨_, rfl⟩
    · exact ⟨_, rfl⟩
    · exact ⟨_, rfl⟩
    · exact ⟨_, rfl⟩
    · exact ⟨_, rfl⟩
    · exact ⟨_, rfl⟩
    · exact ⟨_, rfl⟩
    · unfold execClockGettimeRel; dsimp only
      repeat' (first | split | exact ⟨_, rfl⟩ | exact ⟨_, ({} : Timespec), rfl⟩)
    · unfold execGetrandomRel; dsimp only
      repeat' (first | split | exact ⟨_, rfl⟩ |
        exact ⟨_, List.replicate (s.readReg64 Reg.x1).toNat 0#8, List.length_replicate, rfl⟩)
    · exact ⟨_, rfl⟩
    · exact ⟨_, rfl⟩
    · unfold execSchedGetaffinityRel; dsimp only
      split; · exact ⟨_, rfl⟩
      by_cases hlt : (s.readReg32 Reg.x1 * 8#32).toNat < 1
      · exact ⟨(s.writeReg64 Reg.x0 (-EINVAL)).advancePC, 1, by decide, by decide,
          by simp only [hlt, ↓reduceIte]⟩
      · exact ⟨(s.writeReg64 Reg.x0 (-ENOMEM)).advancePC, 1, by decide, by decide,
          by simp only [hlt, ↓reduceIte]; exact Or.inl trivial⟩
    · exact ⟨_, rfl⟩
    · exact ⟨_, rfl⟩

private theorem step_pureMem_exists_of_running {s : State} (hrun : s.status = .Running) :
    ∃ s', Step Program.pureMem s s' := by
  cases hf : Program.pureMem.fetchMem s.mem s.pc with
  | none => exact ⟨{ s with status := .Halted }, Step.halt_unmapped hrun hf⟩
  | some inst =>
    by_cases hsvc : inst = .system false 0#16
    · subst hsvc
      obtain ⟨s', hs'⟩ := evalSvcRel_standard_exists s
      exact ⟨s', Step.exec_svc hrun hf hs'⟩
    · exact ⟨execInstPure inst s, Step.exec hrun hf hsvc⟩

private theorem not_stepReachesTrace_of_bad_status {onExit : ProcessOutcome → Prop}
    {s : State} {tr : List Effect}
    (hbad : s.status = .Halted ∨ ∃ msg, s.status = .Exception msg)
    (h : StepReachesTrace Program.pureMem
      (fun sf _ => (∃ out, ProcessTerminatedOutcome sf out ∧ onExit out ∧ True) ∨
        (sf.status = .OutOfMemory ∧ False)) s tr) : False := by
  cases h with
  | here hdone =>
    rcases hdone with ⟨_, hterm, _, _⟩ | ⟨_, hf⟩
    · rcases hterm with ⟨_, hst, _⟩ | ⟨_, hst, _⟩ <;>
        (rcases hbad with hb | ⟨_, hb⟩ <;> rw [hb] at hst <;> cases hst)
    · exact hf
  | step hrun _ _ =>
    rcases hbad with hb | ⟨_, hb⟩ <;> rw [hb] at hrun <;> cases hrun

private theorem stepReachesTrace_ro_transfer {S : BitVec 64 → Bool}
    {onExit : ProcessOutcome → Prop} (hS4 : Aligned4Pred S)
    {s_ro : State} {tr0 : List Effect}
    (hpr : StepReachesTrace Program.pureMem
      (fun sf _ => (∃ out, ProcessTerminatedOutcome sf out ∧ onExit out ∧ True) ∨
        (sf.status = .OutOfMemory ∧ False)) s_ro tr0) :
    ∀ {s : State}, StateRxToRo S s_ro s →
      (∀ tr, StepReachesTrace Program.pureMem
        (fun sf _ => (∃ out, ProcessTerminatedOutcome sf out ∧ onExit out ∧ True) ∨
          (sf.status = .OutOfMemory ∧ False)) s tr) ∧
      (∀ u, Steps Program.pureMem s u → u.status = .Running → S u.pc = false) := by
  induction hpr with
  | @here s_ro tr0 hdone =>
    intro s hrel
    rcases hdone with ⟨out, hterm, hout, _⟩ | ⟨_, hf⟩
    · have hterm_s : ProcessTerminatedOutcome s out := by
        rcases hrel with ⟨_, rfl, _⟩
        rcases hterm with ⟨c, hst, rfl⟩ | ⟨sig, hst, rfl⟩
        · exact Or.inl ⟨c, hst, rfl⟩
        · exact Or.inr ⟨sig, hst, rfl⟩
      refine ⟨fun tr => .here (Or.inl ⟨out, hterm_s, hout, trivial⟩), fun u hsteps hur => ?_⟩
      cases hsteps with
      | refl =>
        rcases hterm_s with ⟨_, hst, _⟩ | ⟨_, hst, _⟩ <;> rw [hur] at hst <;> cases hst
      | step h1 _ =>
        have hr : s.status = .Running := by cases h1 <;> assumption
        rcases hterm_s with ⟨_, hst, _⟩ | ⟨_, hst, _⟩ <;> rw [hr] at hst <;> cases hst
    · exact False.elim hf
  | @step s_ro tr0 hrun_ro hprog_ro hnext_ro ih =>
    intro s hrel
    have hrun : s.status = .Running := by rcases hrel with ⟨_, rfl, _⟩; exact hrun_ro
    have hpc_eq : s.pc = s_ro.pc := by rcases hrel with ⟨_, rfl, _⟩; rfl
    have hm : MemRxToRo S s_ro.mem s.mem := by rcases hrel with ⟨_, rfl, hm⟩; exact hm
    have hnotS : S s.pc = false := by
      cases hs : S s.pc with
      | false => rfl
      | true =>
        rw [hpc_eq] at hs
        have hnone := hm.fetchMem_none_of_S hs
        have hst : Step Program.pureMem s_ro { s_ro with status := .Halted } :=
          Step.halt_unmapped hrun_ro hnone
        exact False.elim (not_stepReachesTrace_of_bad_status (Or.inl rfl) (hnext_ro _ hst))
    have hfetch_eq : Program.pureMem.fetchMem s_ro.mem s_ro.pc =
        Program.pureMem.fetchMem s.mem s.pc := by
      rw [← hpc_eq]
      exact hm.fetchMem_eq_of_not_S hS4 hnotS
    have hlift : ∀ s', Step Program.pureMem s s' →
        ∃ s'_ro, Step Program.pureMem s_ro s'_ro ∧ StateRxToRo S s'_ro s' := by
      intro s' hstep
      cases hstep with
      | exec _ hfetch hnsvc =>
        rw [← hfetch_eq] at hfetch
        exact ⟨execInstPure _ s_ro, Step.exec hrun_ro hfetch hnsvc, execInstPure_rxToRo _ hrel⟩
      | exec_svc _ hfetch hsvc =>
        rw [← hfetch_eq] at hfetch
        rcases evalSvcRel_standard_rxToRo hrel hsvc with
          ⟨s'_ro, hsvc_ro, hrel'⟩ | ⟨s'_ro, msg, hsvc_ro, hmsg⟩
        · exact ⟨s'_ro, Step.exec_svc hrun_ro hfetch hsvc_ro, hrel'⟩
        · exact False.elim (not_stepReachesTrace_of_bad_status (Or.inr ⟨msg, hmsg⟩)
            (hnext_ro _ (Step.exec_svc hrun_ro hfetch hsvc_ro)))
      | halt_unmapped _ hfetch =>
        rw [← hfetch_eq] at hfetch
        exact False.elim (not_stepReachesTrace_of_bad_status (Or.inl rfl)
          (hnext_ro _ (Step.halt_unmapped hrun_ro hfetch)))
    refine ⟨fun tr => .step hrun (step_pureMem_exists_of_running hrun) fun s' hstep => ?_,
      fun u hsteps hur => ?_⟩
    · obtain ⟨s'_ro, hstep_ro, hrel'⟩ := hlift s' hstep
      exact (ih s'_ro hstep_ro hrel').1 _
    · cases hsteps with
      | refl => exact hnotS
      | step h1 h2 =>
        obtain ⟨s'_ro, hstep_ro, hrel'⟩ := hlift _ h1
        exact (ih s'_ro hstep_ro hrel').2 u h2 hur

/-- Transfer `ProcessRunsTo Program.pureMem s0_ro onExit (fun _ => False)` from the
`.ro`-masked state `s0_ro` back to the unmasked state `s0`, simultaneously proving
that `s0` never reaches any running state with `S u.pc = true`. -/
theorem processRunsTo_ro_transfer {S : BitVec 64 → Bool} {onExit : ProcessOutcome → Prop}
    (hS4 : Aligned4Pred S) {s0_ro s0 : State}
    (hrel : StateRxToRo S s0_ro s0)
    (hpr : ProcessRunsTo Program.pureMem s0_ro onExit (fun _ => False)) :
    ProcessRunsTo Program.pureMem s0 onExit (fun _ => False) ∧
      (∀ u, Steps Program.pureMem s0 u → u.status = .Running → S u.pc = false) :=
  let h := stepReachesTrace_ro_transfer hS4 hpr hrel
  ⟨h.1 [], h.2⟩

/-! ## 6. Frozen Cell Preservation & Frozen Thunk Stepping -/

private theorem write8_preserves_frozen_cell {m : Memory} {addr : BitVec 64} {val : BitVec 8}
    (hw : (m.perm addr).w = true) {a : BitVec 64} (hf : (m.perm a).frozen = true) :
    (m.write8 addr val).cells a = m.cells a := by
  have hne : a ≠ addr := by
    rintro rfl
    cases hp : m.perm a with
    | none => simp [hp] at hf
    | some p =>
      simp only [hp, Option.w, Option.frozen, Perm.frozen, Bool.and_eq_true,
        Bool.not_eq_true'] at hw hf
      rw [hw] at hf; cases hf.2
  simp [Mem.write8, hne]

private theorem canWrite_perm_w {m : Memory} {ea : BitVec 64} :
    ∀ {n k : Nat}, m.canWrite ea n = true → k < n → (m.perm (ea + BitVec.ofNat 64 k)).w = true
  | 0, _, _, hk => absurd hk (Nat.not_lt_zero _)
  | n + 1, 0, hcw, _ => by
    simp only [Mem.canWrite, Mem.allPerm, Bool.and_eq_true] at hcw
    simpa [BitVec.add_zero] using hcw.1.1
  | n + 1, k + 1, hcw, hk => by
    simp only [Mem.canWrite, Mem.allPerm, Bool.and_eq_true] at hcw
    have ih := canWrite_perm_w (ea := ea + 1#64) (n := n) (k := k) hcw.2 (by omega)
    have heq : ea + 1#64 + BitVec.ofNat 64 k = ea + BitVec.ofNat 64 (k + 1) := by
      have : (1#64 : BitVec 64) + BitVec.ofNat 64 k = BitVec.ofNat 64 (k + 1) := by
        apply BitVec.eq_of_toNat_eq; simp; omega
      rw [BitVec.add_assoc, this]
    rwa [heq] at ih

private theorem write8_canWrite_frozen {m : Memory} {ea : BitVec 64} {v : BitVec 8}
    (hcw : m.canWrite ea 1 = true) {a : BitVec 64} (hf : (m.perm a).frozen = true) :
    (m.write8 ea v).cells a = m.cells a :=
  write8_preserves_frozen_cell (by simpa using canWrite_perm_w hcw (by decide : 0 < 1)) hf

private theorem write8_preserves_perm {m : Memory} (ea : BitVec 64) (v : BitVec 8) (a : BitVec 64) :
    (m.write8 ea v).perm a = m.perm a := by
  by_cases ha : a = ea
  · subst ha; cases hc : m.cells a with
    | none => simp [Mem.perm, Mem.write8, hc]
    | some p =>
      rcases p with ⟨pv, b⟩; cases pv with
      | none => simp [Mem.perm, Mem.write8, hc]
      | some pv' => simp [Mem.perm, Mem.write8, hc]
  · simp [Mem.perm, Mem.write8, ha]

private theorem write8_preserves_canWrite {m : Memory} (ea : BitVec 64) (v : BitVec 8)
    (b : BitVec 64) (n : Nat) :
    (m.write8 ea v).canWrite b n = m.canWrite b n := by
  induction n generalizing b with
  | zero => rfl
  | succ k ih =>
    simp only [Mem.canWrite] at ih ⊢
    simp [Mem.allPerm, write8_preserves_perm, ih (b + 1#64)]

private theorem write16_canWrite_frozen {m : Memory} {ea : BitVec 64} {v : BitVec 16}
    (hcw : m.canWrite ea 2 = true) {a : BitVec 64} (hf : (m.perm a).frozen = true) :
    (m.write16 ea v).cells a = m.cells a := by
  have hw0 : (m.perm (ea + 0#64)).w = true := canWrite_perm_w hcw (by decide : 0 < 2)
  have hw1 : ((m.write8 (ea + 0#64) (v.extractLsb' 0 8)).perm (ea + 1#64)).w = true := by
    rw [write8_preserves_perm]; exact canWrite_perm_w hcw (by decide : 1 < 2)
  have hf1 : ((m.write8 (ea + 0#64) (v.extractLsb' 0 8)).perm a).frozen = true := by
    rw [write8_preserves_perm]; exact hf
  unfold Mem.write16
  dsimp only
  rw [write8_preserves_frozen_cell hw1 hf1, write8_preserves_frozen_cell hw0 hf]

private theorem write32_canWrite_frozen {m : Memory} {ea : BitVec 64} {v : BitVec 32}
    (hcw : m.canWrite ea 4 = true) {a : BitVec 64} (hf : (m.perm a).frozen = true) :
    (m.write32 ea v).cells a = m.cells a := by
  have hstep : ∀ (m' : Memory) (k : Nat) (b : BitVec 8),
      (∀ x, m'.perm x = m.perm x) → k < 4 →
      (m'.write8 (ea + BitVec.ofNat 64 k) b).cells a = m'.cells a := by
    intro m' k b hp hk
    exact write8_preserves_frozen_cell (by rw [hp]; exact canWrite_perm_w hcw hk) (by rw [hp]; exact hf)
  unfold Mem.write32
  rw [hstep _ 3 _ (fun x => by simp [write8_preserves_perm]) (by decide),
    hstep _ 2 _ (fun x => by simp [write8_preserves_perm]) (by decide),
    hstep _ 1 _ (fun x => by simp [write8_preserves_perm]) (by decide),
    hstep _ 0 _ (fun _ => rfl) (by decide)]

private theorem write64_canWrite_frozen {m : Memory} {ea : BitVec 64} {v : BitVec 64}
    (hcw : m.canWrite ea 8 = true) {a : BitVec 64} (hf : (m.perm a).frozen = true) :
    (m.write64 ea v).cells a = m.cells a := by
  have hstep : ∀ (m' : Memory) (k : Nat) (b : BitVec 8),
      (∀ x, m'.perm x = m.perm x) → k < 8 →
      (m'.write8 (ea + BitVec.ofNat 64 k) b).cells a = m'.cells a := by
    intro m' k b hp hk
    exact write8_preserves_frozen_cell (by rw [hp]; exact canWrite_perm_w hcw hk) (by rw [hp]; exact hf)
  unfold Mem.write64
  rw [hstep _ 7 _ (fun x => by simp [write8_preserves_perm]) (by decide),
    hstep _ 6 _ (fun x => by simp [write8_preserves_perm]) (by decide),
    hstep _ 5 _ (fun x => by simp [write8_preserves_perm]) (by decide),
    hstep _ 4 _ (fun x => by simp [write8_preserves_perm]) (by decide),
    hstep _ 3 _ (fun x => by simp [write8_preserves_perm]) (by decide),
    hstep _ 2 _ (fun x => by simp [write8_preserves_perm]) (by decide),
    hstep _ 1 _ (fun x => by simp [write8_preserves_perm]) (by decide),
    hstep _ 0 _ (fun _ => rfl) (by decide)]

private theorem canWrite_split {m : Memory} {ea : BitVec 64} {n1 n2 : Nat}
    (hcw : m.canWrite ea (n1 + n2) = true) :
    m.canWrite ea n1 = true ∧ m.canWrite (ea + BitVec.ofNat 64 n1) n2 = true := by
  induction n1 generalizing ea with
  | zero => simpa [Mem.canWrite, Mem.allPerm] using hcw
  | succ k ih =>
    rw [Nat.succ_add] at hcw
    simp only [Mem.canWrite, Mem.allPerm, Bool.and_eq_true] at hcw
    obtain ⟨h1, h2⟩ := ih (ea := ea + 1#64) hcw.2
    simp only [Mem.canWrite] at h1
    refine ⟨by simp [Mem.canWrite, Mem.allPerm, hcw.1, h1], ?_⟩
    have heq : ea + 1#64 + BitVec.ofNat 64 k = ea + BitVec.ofNat 64 (k + 1) := by
      have : (1#64 : BitVec 64) + BitVec.ofNat 64 k = BitVec.ofNat 64 (k + 1) := by
        apply BitVec.eq_of_toNat_eq; simp; omega
      rw [BitVec.add_assoc, this]
    rwa [← heq]

private theorem writeSized_preserves_perm {m : Memory} (sz : MemWidth) (ea val : BitVec 64) (a : BitVec 64) :
    (m.writeSized sz ea val).perm a = m.perm a := by
  cases sz <;> simp [Mem.writeSized, Mem.write16, Mem.write32, Mem.write64, write8_preserves_perm]

private theorem writeSimdSized_preserves_perm {m : Memory} (sz : SimdMemSize) (ea : BitVec 64)
    (val : BitVec 128) (a : BitVec 64) :
    (m.writeSimdSized sz ea val).perm a = m.perm a := by
  cases sz <;>
    simp [Mem.writeSimdSized, Mem.write16, Mem.write32, Mem.write64, Mem.write128, write8_preserves_perm]

private theorem writeSized_canWrite_frozen {m : Memory} {sz : MemWidth} {ea val : BitVec 64}
    (hcw : m.canWrite ea sz.bytes = true) {a : BitVec 64} (hf : (m.perm a).frozen = true) :
    (m.writeSized sz ea val).cells a = m.cells a := by
  cases sz
  · exact write8_canWrite_frozen hcw hf
  · exact write16_canWrite_frozen hcw hf
  · exact write32_canWrite_frozen hcw hf
  · exact write64_canWrite_frozen hcw hf

private theorem writeSimdSized_canWrite_frozen {m : Memory} {sz : SimdMemSize} {ea : BitVec 64}
    {val : BitVec 128} (hcw : m.canWrite ea sz.bytes = true)
    {a : BitVec 64} (hf : (m.perm a).frozen = true) :
    (m.writeSimdSized sz ea val).cells a = m.cells a := by
  cases sz
  · exact write8_canWrite_frozen hcw hf
  · exact write16_canWrite_frozen hcw hf
  · exact write32_canWrite_frozen hcw hf
  · exact write64_canWrite_frozen hcw hf
  · obtain ⟨h1, h2⟩ := canWrite_split (n1 := 8) (n2 := 8) hcw
    unfold Mem.writeSimdSized Mem.write128
    have hcw2 : (m.write64 ea (val.extractLsb' 0 64)).canWrite (ea + 8#64) 8 = true := by
      simpa [Mem.write64, write8_preserves_canWrite] using h2
    have hf2 : ((m.write64 ea (val.extractLsb' 0 64)).perm a).frozen = true := by
      simpa [Mem.write64, write8_preserves_perm] using hf
    rw [write64_canWrite_frozen hcw2 hf2, write64_canWrite_frozen h1 hf]

private theorem simdStoreRegs_canWrite_frozen (sz : SimdMemSize) (readV : VReg → BitVec 128) :
    ∀ (k : Nat) (vt : VReg) (ea : BitVec 64) {m : Memory},
      m.canWrite ea (k * sz.bytes) = true →
      ∀ a, (m.perm a).frozen = true →
        (Arm64.simdStoreRegs sz readV k vt ea m).cells a = m.cells a
  | 0, _, _, _, _, _, _ => rfl
  | k + 1, vt, ea, m, hcw, a, hf => by
    have hmul : (k + 1) * sz.bytes = sz.bytes + k * sz.bytes := by
      rw [Nat.add_mul, Nat.one_mul, Nat.add_comm]
    rw [hmul] at hcw
    obtain ⟨h1, h2⟩ := canWrite_split hcw
    have hcw2 : (m.writeSimdSized sz ea (readV vt)).canWrite
        (ea + BitVec.ofNat 64 sz.bytes) (k * sz.bytes) = true := by
      have hp : ∀ b n, (m.writeSimdSized sz ea (readV vt)).canWrite b n = m.canWrite b n := by
        intro b n; induction n generalizing b with
        | zero => rfl
        | succ j ih =>
          simp only [Mem.canWrite] at ih ⊢
          simp [Mem.allPerm, writeSimdSized_preserves_perm, ih]
      rwa [hp]
    have hf2 : ((m.writeSimdSized sz ea (readV vt)).perm a).frozen = true := by
      rw [writeSimdSized_preserves_perm]; exact hf
    unfold Arm64.simdStoreRegs
    rw [simdStoreRegs_canWrite_frozen sz readV k (vt + 1#5) (ea + BitVec.ofNat 64 sz.bytes) hcw2 a hf2,
      writeSimdSized_canWrite_frozen h1 hf]

private theorem writeback_mem_eq (wb : Option (Reg × BitVec 64)) (s : State) :
    (match wb with | some (rn, newBase) => s.writeReg64 rn newBase | none => s).mem = s.mem := by
  cases wb with
  | none => rfl
  | some p => cases p.1 <;> rfl

private theorem writeReg_mem_eq (s : State) (w : RegWidth) (r : Reg) (v : BitVec 64) :
    (s.writeReg w r v).mem = s.mem := by
  unfold CpuState.writeReg; split <;> rfl

private theorem writeReg64_mem_eq (s : State) (r : Reg) (v : BitVec 64) :
    (s.writeReg64 r v).mem = s.mem := by
  unfold CpuState.writeReg64; split <;> rfl

private theorem execLdp_frozen_cell (w : RegWidth) (signed : Bool) (rt1 rt2 : Reg)
    (addr : AddrMode) (s : State) (a : BitVec 64) :
    (execLdp w signed rt1 rt2 addr s).mem.cells a = s.mem.cells a := by
  dsimp only [execLdp]; split; · rfl
  rcases evalAddrMode s addr with ⟨ea, wb⟩; dsimp only
  cases signed <;> (try cases w) <;>
    (simp only [Bool.false_eq_true, ↓reduceIte]; split; · rfl) <;>
    (cases wb with | none => simp [CpuState.advancePC, writeReg_mem_eq] | some p => rcases p with ⟨_, _⟩; simp [CpuState.advancePC, writeReg_mem_eq, writeReg64_mem_eq])

private theorem execStp_frozen_cell (w : RegWidth) (rt1 rt2 : Reg)
    (addr : AddrMode) (s : State) (a : BitVec 64) (hf : (s.mem.perm a).frozen = true) :
    (execStp w rt1 rt2 addr s).mem.cells a = s.mem.cells a := by
  dsimp only [execStp]
  split
  · rfl
  rcases evalAddrMode s addr with ⟨ea, wb⟩; dsimp only
  have hp : ∀ (sz : MemWidth) (v b : BitVec 64) (n : Nat),
      (s.mem.writeSized sz ea v).canWrite b n = s.mem.canWrite b n := by
    intro sz v b n; induction n generalizing b with
    | zero => rfl
    | succ j ih =>
      simp only [Mem.canWrite] at ih ⊢
      simp [Mem.allPerm, writeSized_preserves_perm, ih]
  have hcw2 : ∀ (sz : MemWidth) (v b : BitVec 64) (n : Nat),
      s.mem.canWrite b n = true → (s.mem.writeSized sz ea v).canWrite b n = true :=
    fun sz v b n h => (hp sz v b n).trans h
  cases w <;> (dsimp only; split; · rfl) <;> (
    rename_i hcw
    simp only [Bool.not_eq_true', Bool.and_eq_false_iff, not_or, Bool.not_eq_false] at hcw
    have hf2 : ∀ (sz : MemWidth) (v : BitVec 64),
        ((s.mem.writeSized sz ea v).perm a).frozen = true := by
      intro sz v; rw [writeSized_preserves_perm]; exact hf
    cases wb with
    | none =>
      simp only [CpuState.advancePC, CpuState.setMem]
      rw [writeSized_canWrite_frozen (hcw2 _ _ _ _ hcw.2) (hf2 _ _), writeSized_canWrite_frozen hcw.1 hf]
    | some p =>
      rcases p with ⟨_, _⟩
      simp only [CpuState.advancePC, writeReg64_mem_eq, CpuState.setMem]
      rw [writeSized_canWrite_frozen (hcw2 _ _ _ _ hcw.2) (hf2 _ _), writeSized_canWrite_frozen hcw.1 hf])

set_option maxHeartbeats 800000 in
private theorem execInstPure_frozen_cell_mem (inst : Instr) (hmem : isMemInstr inst = true)
    (s : State) (a : BitVec 64)
    (hf : (s.mem.perm a).frozen = true) :
    (execInstPure inst s).mem.cells a = s.mem.cells a := by
  cases inst with
  | ldr w sz signed rt addr =>
    dsimp only [execInstPure, execLdr]
    split
    · rfl
    rcases evalAddrMode s addr with ⟨ea, wb⟩; dsimp only
    split
    · rfl
    cases wb with
    | none => simp [CpuState.advancePC, writeReg_mem_eq]
    | some p => rcases p with ⟨_, _⟩; simp [CpuState.advancePC, writeReg_mem_eq, writeReg64_mem_eq]
  | ldrLit w signed rt offset =>
    dsimp only [execInstPure, execLdrLit]
    cases signed <;> (try cases w) <;> (
      simp only [Bool.false_eq_true, ↓reduceIte]
      split
      · rfl
      simp [CpuState.advancePC, writeReg_mem_eq])
  | ldp w signed rt1 rt2 addr =>
    dsimp only [execInstPure]; exact execLdp_frozen_cell w signed rt1 rt2 addr s a
  | ldnp sz rn rt rt2 offset =>
    dsimp only [execInstPure]
    exact execLdp_frozen_cell _ false rt rt2 (.Offset rn offset) s a
  | ldxr sz _ rn rt =>
    dsimp only [execInstPure]
    split; · rfl
    split; · rfl
    split; · rfl
    simp [CpuState.advancePC, writeReg_mem_eq]
  | ldxp sz _ rn rt rt2 =>
    dsimp only [execInstPure]
    split; · rfl
    split; · rfl
    split; · rfl
    simp [CpuState.advancePC, writeReg_mem_eq]
  | ldapr sz rn rt =>
    dsimp only [execInstPure]
    split; · rfl
    split; · rfl
    split; · rfl
    simp [CpuState.advancePC, writeReg_mem_eq]
  | ldrSimd sz vt addr =>
    dsimp only [execInstPure]
    split; · rfl
    rcases evalAddrMode s addr with ⟨ea, wb⟩; dsimp only
    split; · rfl
    cases wb with
    | none => simp [CpuState.advancePC, CpuState.writeVReg128]
    | some p => rcases p with ⟨_, _⟩; simp [CpuState.advancePC, CpuState.writeVReg128, writeReg64_mem_eq]
  | ldrSimdLit sz vt offset =>
    dsimp only [execInstPure]; split <;> rfl
  | ldpSimd sz vt1 vt2 addr =>
    dsimp only [execInstPure]
    split; · rfl
    rcases evalAddrMode s addr with ⟨ea, wb⟩; dsimp only
    cases sz <;> (dsimp only; split; · rfl) <;> (
      cases wb with
      | none => simp [CpuState.advancePC, CpuState.writeVReg128]
      | some p => rcases p with ⟨_, _⟩; simp [CpuState.advancePC, CpuState.writeVReg128, writeReg64_mem_eq])
  | ldnpSimd sz vt1 vt2 rn offset =>
    dsimp only [execInstPure]
    split; · rfl
    split <;> rfl
  | simdLd1r q size rn postIdx rm vt =>
    dsimp only [execInstPure]
    split; · rfl
    split; · rfl
    cases postIdx <;> simp [CpuState.advancePC, CpuState.writeVReg128, writeReg64_mem_eq]
  | simdLd2r q size rn postIdx rm vt =>
    dsimp only [execInstPure]
    split; · rfl
    split; · rfl
    cases postIdx <;> simp [CpuState.advancePC, CpuState.writeVReg128, writeReg64_mem_eq]
  | simdLd3r q size rn postIdx rm vt =>
    dsimp only [execInstPure]
    split; · rfl
    split; · rfl
    cases postIdx <;> simp [CpuState.advancePC, CpuState.writeVReg128, writeReg64_mem_eq]
  | simdLd4r q size rn postIdx rm vt =>
    dsimp only [execInstPure]
    split; · rfl
    split; · rfl
    cases postIdx <;> simp [CpuState.advancePC, CpuState.writeVReg128, writeReg64_mem_eq]
  | str sz rt addr =>
    dsimp only [execInstPure, execStr]
    split; · rfl
    rcases evalAddrMode s addr with ⟨ea, wb⟩; dsimp only
    split; · rfl
    rename_i hcw
    cases wb with
    | none =>
      simp only [CpuState.advancePC, CpuState.setMem]
      exact writeSized_canWrite_frozen (by simpa using hcw) hf
    | some p =>
      rcases p with ⟨_, _⟩
      simp only [CpuState.advancePC, writeReg64_mem_eq, CpuState.setMem]
      exact writeSized_canWrite_frozen (by simpa using hcw) hf
  | stp w rt1 rt2 addr =>
    dsimp only [execInstPure]; exact execStp_frozen_cell w rt1 rt2 addr s a hf
  | stnp sz rn rt rt2 offset =>
    dsimp only [execInstPure]
    exact execStp_frozen_cell _ rt rt2 (.Offset rn offset) s a hf
  | ldarStlr sz isLoad rn rt =>
    dsimp only [execInstPure]
    split; · rfl
    split; · rfl
    cases isLoad
    · simp only [Bool.false_eq_true, ↓reduceIte]
      split; · rfl
      rename_i hcw; exact writeSized_canWrite_frozen (by simpa using hcw) hf
    · simp only [↓reduceIte]
      split; · rfl
      simp [CpuState.advancePC, writeReg_mem_eq]
  | stxr sz _ rs rn rt =>
    dsimp only [execInstPure]
    split; · rfl
    split; · rfl
    split; · rfl
    rename_i hcw
    split
    · simp [CpuState.advancePC, writeReg_mem_eq, CpuState.stepExclOracle]
    · simp only [CpuState.advancePC, writeReg_mem_eq, CpuState.setMem, CpuState.stepExclOracle]
      exact writeSized_canWrite_frozen (by simpa using hcw) hf
  | stxp sz _ rs rn rt rt2 =>
    dsimp only [execInstPure]
    split; · rfl
    split; · rfl
    split; · rfl
    rename_i hcw
    split
    · simp [CpuState.advancePC, writeReg_mem_eq, CpuState.stepExclOracle]
    · have hcw' : s.mem.canWrite (s.readReg64 rn) (sz.bytes + sz.bytes) = true := by
        simpa [Nat.two_mul] using hcw
      obtain ⟨h1, h2⟩ := canWrite_split hcw'
      have hcw2 : (s.mem.writeSized sz (s.readReg64 rn) (s.readReg64 rt)).canWrite
          (s.readReg64 rn + BitVec.ofNat 64 sz.bytes) sz.bytes = true := by
        have hp : ∀ b n, (s.mem.writeSized sz (s.readReg64 rn) (s.readReg64 rt)).canWrite b n =
            s.mem.canWrite b n := by
          intro b n; induction n generalizing b with
          | zero => rfl
          | succ j ih =>
            simp only [Mem.canWrite] at ih ⊢
            simp [Mem.allPerm, writeSized_preserves_perm, ih]
        rw [hp]; exact h2
      have hf2 : ((s.mem.writeSized sz (s.readReg64 rn) (s.readReg64 rt)).perm a).frozen = true := by
        rw [writeSized_preserves_perm]; exact hf
      simp only [CpuState.advancePC, writeReg_mem_eq, CpuState.setMem, CpuState.stepExclOracle]
      exact (writeSized_canWrite_frozen hcw2 hf2).trans (writeSized_canWrite_frozen h1 hf)
  | cas sz _ _ rs rn rt =>
    dsimp only [execInstPure]
    split; · rfl
    split; · rfl
    split; · rfl
    rename_i hcw
    simp only [Bool.not_eq_true', Bool.and_eq_false_iff, not_or, Bool.not_eq_false] at hcw
    simp only [CpuState.advancePC, writeReg_mem_eq]
    have hite : ∀ (c : Bool) (m' : Memory), m'.cells a = s.mem.cells a →
        (if c = true then s.setMem m' else s).mem.cells a = s.mem.cells a := by
      intro c m' hm; cases c <;> simp [CpuState.setMem, hm]
    exact hite _ _ (writeSized_canWrite_frozen hcw.2 hf)
  | casp sz _ _ rs rs2 rn rt rt2 =>
    dsimp only [execInstPure]
    split; · rfl
    split; · rfl
    split; · rfl
    rename_i hcw
    simp only [Bool.not_eq_true', Bool.and_eq_false_iff, not_or, Bool.not_eq_false] at hcw
    have hcw' : s.mem.canWrite (s.readReg64 rn) (sz.bytes + sz.bytes) = true := by
      simpa [Nat.two_mul] using hcw.2
    obtain ⟨h1, h2⟩ := canWrite_split hcw'
    have hcw2 : (s.mem.writeSized sz (s.readReg64 rn) (s.readReg64 rt)).canWrite
        (s.readReg64 rn + BitVec.ofNat 64 sz.bytes) sz.bytes = true := by
      have hp : ∀ b n, (s.mem.writeSized sz (s.readReg64 rn) (s.readReg64 rt)).canWrite b n =
          s.mem.canWrite b n := by
        intro b n; induction n generalizing b with
        | zero => rfl
        | succ j ih =>
          simp only [Mem.canWrite] at ih ⊢
          simp [Mem.allPerm, writeSized_preserves_perm, ih]
      rw [hp]; exact h2
    have hf2 : ((s.mem.writeSized sz (s.readReg64 rn) (s.readReg64 rt)).perm a).frozen = true := by
      rw [writeSized_preserves_perm]; exact hf
    simp only [CpuState.advancePC, writeReg_mem_eq]
    have hite : ∀ (c : Bool) (m' : Memory), m'.cells a = s.mem.cells a →
        (if c = true then s.setMem m' else s).mem.cells a = s.mem.cells a := by
      intro c m' hm; cases c <;> simp [CpuState.setMem, hm]
    exact hite _ _ ((writeSized_canWrite_frozen hcw2 hf2).trans (writeSized_canWrite_frozen h1 hf))
  | atomicRmw op sz _ _ rs rn rt =>
    dsimp only [execInstPure]
    split; · rfl
    split; · rfl
    split; · rfl
    rename_i hcw
    simp only [Bool.not_eq_true', Bool.and_eq_false_iff, not_or, Bool.not_eq_false] at hcw
    simp only [CpuState.advancePC, writeReg_mem_eq, CpuState.setMem]
    exact writeSized_canWrite_frozen hcw.2 hf
  | ldapurStlur sz opc rn rt offset =>
    dsimp only [execInstPure]
    split; · rfl
    split; · rfl
    split
    · split; · rfl
      rename_i hcw; exact writeSized_canWrite_frozen (by simpa using hcw) hf
    · split; · rfl
      split
      · simp [CpuState.advancePC, writeReg_mem_eq]
      · split <;> simp [CpuState.advancePC, writeReg_mem_eq]
  | stpSimd sz vt1 vt2 addr =>
    dsimp only [execInstPure]
    split; · rfl
    rcases evalAddrMode s addr with ⟨ea, wb⟩; dsimp only
    have hp : ∀ (ssz : SimdMemSize) (v : BitVec 128) (b : BitVec 64) (n : Nat),
        (s.mem.writeSimdSized ssz ea v).canWrite b n = s.mem.canWrite b n := by
      intro ssz v b n; induction n generalizing b with
      | zero => rfl
      | succ j ih =>
        simp only [Mem.canWrite] at ih ⊢
        simp [Mem.allPerm, writeSimdSized_preserves_perm, ih]
    have hcw2 : ∀ (ssz : SimdMemSize) (v : BitVec 128) (b : BitVec 64) (n : Nat),
        s.mem.canWrite b n = true → (s.mem.writeSimdSized ssz ea v).canWrite b n = true :=
      fun ssz v b n h => (hp ssz v b n).trans h
    cases sz <;> (dsimp only; split; · rfl) <;> (
      rename_i hcw
      simp only [Bool.not_eq_true', Bool.and_eq_false_iff, not_or, Bool.not_eq_false] at hcw
      have hf2 : ∀ (ssz : SimdMemSize) (v : BitVec 128),
          ((s.mem.writeSimdSized ssz ea v).perm a).frozen = true := by
        intro ssz v; rw [writeSimdSized_preserves_perm]; exact hf
      cases wb with
      | none =>
        simp only [CpuState.advancePC, CpuState.setMem]
        rw [writeSimdSized_canWrite_frozen (hcw2 _ _ _ _ hcw.2) (hf2 _ _),
            writeSimdSized_canWrite_frozen hcw.1 hf]
      | some p =>
        rcases p with ⟨_, _⟩
        simp only [CpuState.advancePC, writeReg64_mem_eq, CpuState.setMem]
        rw [writeSimdSized_canWrite_frozen (hcw2 _ _ _ _ hcw.2) (hf2 _ _),
            writeSimdSized_canWrite_frozen hcw.1 hf])
  | stnpSimd sz vt1 vt2 rn offset =>
    dsimp only [execInstPure]
    split; · rfl
    split; · rfl
    rename_i hcw
    simp only [Bool.not_eq_true', Bool.and_eq_false_iff, not_or, Bool.not_eq_false] at hcw
    have hp : ∀ (v : BitVec 128) (ea b : BitVec 64) (n : Nat),
        (s.mem.writeSimdSized sz ea v).canWrite b n = s.mem.canWrite b n := by
      intro v ea b n; induction n generalizing b with
      | zero => rfl
      | succ j ih =>
        simp only [Mem.canWrite] at ih ⊢
        simp [Mem.allPerm, writeSimdSized_preserves_perm, ih]
    have hcw2 : ∀ (v : BitVec 128) (ea : BitVec 64),
        (s.mem.writeSimdSized sz ea v).canWrite
          (CpuState.readReg64 s rn + offset + BitVec.ofNat 64 sz.bytes) sz.bytes = true :=
      fun v ea => (hp v ea _ _).trans hcw.2
    have hf2 : ∀ (v : BitVec 128) (ea : BitVec 64),
        ((s.mem.writeSimdSized sz ea v).perm a).frozen = true := by
      intro v ea; rw [writeSimdSized_preserves_perm]; exact hf
    exact (writeSimdSized_canWrite_frozen (hcw2 _ _) (hf2 _ _)).trans
      (writeSimdSized_canWrite_frozen hcw.1 hf)
  | strSimd sz vt addr =>
    dsimp only [execInstPure]
    split; · rfl
    rcases evalAddrMode s addr with ⟨ea, wb⟩; dsimp only
    split; · rfl
    rename_i hcw
    cases wb with
    | none =>
      simp only [CpuState.advancePC, CpuState.setMem]
      exact writeSimdSized_canWrite_frozen (by simpa using hcw) hf
    | some p =>
      rcases p with ⟨_, _⟩
      simp only [CpuState.advancePC, writeReg64_mem_eq, CpuState.setMem]
      exact writeSimdSized_canWrite_frozen (by simpa using hcw) hf
  | st1SinglePost q rm opcode sBit size rn vt =>
    dsimp only [execInstPure]
    split; · rfl
    split; · rfl
    cases h0 : (opcode.extractLsb' 1 2 == 0#2)
    · simp only [Bool.false_eq_true, ↓reduceIte]
      cases h1 : (opcode.extractLsb' 1 2 == 1#2)
      · simp only [Bool.false_eq_true, ↓reduceIte]
        cases h2 : (size.extractLsb' 0 1 == 0#1)
        · simp only [Bool.false_eq_true, ↓reduceIte]
          by_cases hcw : (!s.mem.canWrite (s.readReg64 rn) 8) = true
          · simp only [hcw, ↓reduceIte]; rfl
          · simp only [hcw, CpuState.advancePC, writeReg64_mem_eq, CpuState.setMem]
            exact write64_canWrite_frozen (by simpa using hcw) hf
        · simp only [↓reduceIte]
          by_cases hcw : (!s.mem.canWrite (s.readReg64 rn) 4) = true
          · simp only [hcw, ↓reduceIte]; rfl
          · simp only [hcw, CpuState.advancePC, writeReg64_mem_eq, CpuState.setMem]
            exact write32_canWrite_frozen (by simpa using hcw) hf
      · simp only [↓reduceIte]
        by_cases hcw : (!s.mem.canWrite (s.readReg64 rn) 2) = true
        · simp only [hcw, ↓reduceIte]; rfl
        · simp only [hcw, CpuState.advancePC, writeReg64_mem_eq, CpuState.setMem]
          exact write16_canWrite_frozen (by simpa using hcw) hf
    · simp only [↓reduceIte]
      by_cases hcw : (!s.mem.canWrite (s.readReg64 rn) 1) = true
      · simp only [hcw, ↓reduceIte]; rfl
      · simp only [hcw, CpuState.advancePC, writeReg64_mem_eq, CpuState.setMem]
        exact write8_canWrite_frozen (by simpa using hcw) hf
  | simdLdSt1Single isLoad q postIdx rm opcode sBit size rn vt =>
    dsimp only [execInstPure]
    split; · rfl
    split; · rfl
    generalize (if (opcode.extractLsb' 1 2 == 0#2) = true then MemWidth.B8
      else if (opcode.extractLsb' 1 2 == 1#2) = true then MemWidth.H16
      else if (size.extractLsb' 0 1 == 0#1) = true then MemWidth.W32
      else MemWidth.X64) = msz
    cases isLoad
    · simp only [Bool.false_eq_true, ↓reduceIte]
      split; · rfl
      rename_i hcw
      cases postIdx <;> simp only [CpuState.advancePC, writeReg64_mem_eq, CpuState.setMem] <;>
        exact writeSized_canWrite_frozen (by simpa using hcw) hf
    · simp only [↓reduceIte]
      split; · rfl
      cases postIdx <;> simp [CpuState.advancePC, CpuState.writeVReg128, writeReg64_mem_eq]
  | simdLdSt1Multi isLoad q _ nregs rn postIdx rm vt =>
    dsimp only [execInstPure]
    split; · rfl
    cases isLoad
    · simp only [Bool.false_eq_true, ↓reduceIte]
      split; · rfl
      rename_i hcw
      cases postIdx <;> simp only [CpuState.advancePC, writeReg64_mem_eq, CpuState.setMem] <;>
        exact simdStoreRegs_canWrite_frozen _ _ _ _ _ (by simpa using hcw) a hf
    · simp only [↓reduceIte]
      split; · rfl
      have hld : ∀ (sz : SimdMemSize) (k : Nat) (v : VReg) (ea : BitVec 64) (st : State),
          (Arm64.simdLoadRegs sz st.mem k v ea st).mem = st.mem := by
        intro sz k; induction k with
        | zero => intro _ _ _; rfl
        | succ j ih => intro v ea st; exact ih (v + 1#5) _ (st.writeVReg128 v _)
      cases postIdx <;> simp [CpuState.advancePC, writeReg64_mem_eq, hld]
  | simdLdStSingle isLoad q postIdx selem rm scale sBit size rn vt =>
    dsimp only [execInstPure]
    split; · rfl
    rename_i hval
    split; · rfl
    cases isLoad
    · simp only [Bool.false_eq_true, ↓reduceIte]
      split; · rfl
      rename_i hcw
      have hsel : (selem = 2 ∨ selem = 3) ∨ selem = 4 := by
        simp only [Bool.or_eq_true, Bool.not_eq_true', not_or,
          Bool.not_eq_false, beq_iff_eq] at hval
        exact hval.2
      have hcw' : s.mem.canWrite (s.readReg64 rn) (selem * (simdLdStSingleWidth scale size).bytes) = true := by
        simpa using hcw
      have hp1 : ∀ (m0 : Memory) (msz : MemWidth) (ea v : BitVec 64) (b : BitVec 64) (n : Nat),
          (m0.writeSized msz ea v).canWrite b n = m0.canWrite b n := by
        intro m0 msz ea v b n; induction n generalizing b with
        | zero => rfl
        | succ j ih =>
          simp only [Mem.canWrite] at ih ⊢
          simp [Mem.allPerm, writeSized_preserves_perm, ih]
      have h2w : ∀ (m0 : Memory) (ea v0 v1 : BitVec 64) (msz : MemWidth),
          m0.canWrite ea (msz.bytes + msz.bytes) = true → (m0.perm a).frozen = true →
          ((m0.writeSized msz ea v0).writeSized msz (ea + BitVec.ofNat 64 msz.bytes) v1).cells a = m0.cells a := by
        intro m0 ea v0 v1 msz hc hf0
        obtain ⟨c1, c2⟩ := canWrite_split hc
        rw [writeSized_canWrite_frozen (by rwa [hp1]) (by rw [writeSized_preserves_perm]; exact hf0),
          writeSized_canWrite_frozen c1 hf0]
      have h3w : ∀ (m0 : Memory) (ea v0 v1 v2 : BitVec 64) (msz : MemWidth),
          m0.canWrite ea ((msz.bytes + msz.bytes) + msz.bytes) = true → (m0.perm a).frozen = true →
          (((m0.writeSized msz ea v0).writeSized msz (ea + BitVec.ofNat 64 msz.bytes) v1).writeSized msz
            (ea + BitVec.ofNat 64 msz.bytes + BitVec.ofNat 64 msz.bytes) v2).cells a = m0.cells a := by
        intro m0 ea v0 v1 v2 msz hc hf0
        obtain ⟨c12, c3⟩ := canWrite_split hc
        have hf2 : (((m0.writeSized msz ea v0).writeSized msz (ea + BitVec.ofNat 64 msz.bytes) v1).perm a).frozen = true := by
          simp [writeSized_preserves_perm, hf0]
        have hc3' : ((m0.writeSized msz ea v0).writeSized msz (ea + BitVec.ofNat 64 msz.bytes) v1).canWrite
            (ea + BitVec.ofNat 64 msz.bytes + BitVec.ofNat 64 msz.bytes) msz.bytes = true := by
          rw [hp1, hp1]; simpa [BitVec.add_assoc, BitVec.ofNat_add] using c3
        exact (writeSized_canWrite_frozen hc3' hf2).trans (h2w m0 ea v0 v1 msz c12 hf0)
      have h4w : ∀ (m0 : Memory) (ea v0 v1 v2 v3 : BitVec 64) (msz : MemWidth),
          m0.canWrite ea (((msz.bytes + msz.bytes) + msz.bytes) + msz.bytes) = true → (m0.perm a).frozen = true →
          ((((m0.writeSized msz ea v0).writeSized msz (ea + BitVec.ofNat 64 msz.bytes) v1).writeSized msz
            (ea + BitVec.ofNat 64 msz.bytes + BitVec.ofNat 64 msz.bytes) v2).writeSized msz
            (ea + BitVec.ofNat 64 msz.bytes + BitVec.ofNat 64 msz.bytes + BitVec.ofNat 64 msz.bytes) v3).cells a = m0.cells a := by
        intro m0 ea v0 v1 v2 v3 msz hc hf0
        obtain ⟨c123, c4⟩ := canWrite_split hc
        have hf3 : ((((m0.writeSized msz ea v0).writeSized msz (ea + BitVec.ofNat 64 msz.bytes) v1).writeSized msz
            (ea + BitVec.ofNat 64 msz.bytes + BitVec.ofNat 64 msz.bytes) v2).perm a).frozen = true := by
          simp [writeSized_preserves_perm, hf0]
        have hc4' : (((m0.writeSized msz ea v0).writeSized msz (ea + BitVec.ofNat 64 msz.bytes) v1).writeSized msz
            (ea + BitVec.ofNat 64 msz.bytes + BitVec.ofNat 64 msz.bytes) v2).canWrite
            (ea + BitVec.ofNat 64 msz.bytes + BitVec.ofNat 64 msz.bytes + BitVec.ofNat 64 msz.bytes) msz.bytes = true := by
          rw [hp1, hp1, hp1]; simpa [BitVec.add_assoc, BitVec.ofNat_add] using c4
        exact (writeSized_canWrite_frozen hc4' hf3).trans (h3w m0 ea v0 v1 v2 msz c123 hf0)
      let msz := simdLdStSingleWidth scale size
      rcases hsel with (rfl | rfl) | rfl
      · simp only [show ¬ ((2 : Nat) >= 3) by decide, show ¬ ((2 : Nat) >= 4) by decide, ↓reduceIte]
        have hc2 : s.mem.canWrite (s.readReg64 rn) (msz.bytes + msz.bytes) = true := by
          simpa [msz, Nat.two_mul] using hcw'
        cases postIdx <;> simp only [CpuState.advancePC, writeReg64_mem_eq, CpuState.setMem] <;>
          exact h2w s.mem (s.readReg64 rn) _ _ msz hc2 hf
      · simp only [show ((3 : Nat) >= 3) by decide, show ¬ ((3 : Nat) >= 4) by decide, ↓reduceIte]
        have hc3 : s.mem.canWrite (s.readReg64 rn) ((msz.bytes + msz.bytes) + msz.bytes) = true := by
          simpa [msz, Nat.succ_mul, Nat.two_mul] using hcw'
        cases postIdx <;> simp only [CpuState.advancePC, writeReg64_mem_eq, CpuState.setMem] <;>
          exact h3w s.mem (s.readReg64 rn) _ _ _ msz hc3 hf
      · simp only [show ((4 : Nat) >= 3) by decide, show ((4 : Nat) >= 4) by decide, ↓reduceIte]
        have hc4 : s.mem.canWrite (s.readReg64 rn) (((msz.bytes + msz.bytes) + msz.bytes) + msz.bytes) = true := by
          simpa [msz, Nat.succ_mul, Nat.two_mul] using hcw'
        cases postIdx <;> simp only [CpuState.advancePC, writeReg64_mem_eq, CpuState.setMem] <;>
          exact h4w s.mem (s.readReg64 rn) _ _ _ _ msz hc4 hf
    · simp only [↓reduceIte]
      split; · rfl
      by_cases h3 : selem >= 3 <;> simp only [h3, ↓reduceIte] <;>
        by_cases h4 : selem >= 4 <;> simp only [h4, ↓reduceIte] <;>
        cases postIdx <;> simp [CpuState.advancePC, CpuState.writeVReg128, writeReg64_mem_eq]
  | simdLdStMulti isLoad q size selem rn postIdx rm vt =>
    dsimp only [execInstPure]
    split; · rfl
    split; · rfl
    cases isLoad
    · simp only [Bool.false_eq_true, ↓reduceIte]
      split; · rfl
      rename_i hcw
      cases postIdx <;> simp only [CpuState.advancePC, writeReg64_mem_eq, CpuState.setMem] <;>
        exact simdStoreRegs_canWrite_frozen _ _ _ _ _ (by simpa using hcw) a hf
    · simp only [↓reduceIte]
      split; · rfl
      by_cases h3 : selem >= 3 <;> simp only [h3, ↓reduceIte] <;>
        by_cases h4 : selem >= 4 <;> simp only [h4, ↓reduceIte] <;>
        cases postIdx <;> simp [CpuState.advancePC, CpuState.writeVReg128, writeReg64_mem_eq]
  | dcZva rt =>
    dsimp only [execInstPure]
    split; · rfl
    rename_i hcw
    have hcw' : s.mem.canWrite (s.readReg64 rt &&& ~~~63#64) (4 * SimdMemSize.Q128.bytes) = true := by
      rw [show 4 * SimdMemSize.Q128.bytes = 64 from rfl]
      simpa only [Bool.not_eq_true', Bool.not_eq_false] using hcw
    simp only [CpuState.advancePC, CpuState.setMem]
    generalize hk : (4 : Nat) = k
    rw [hk] at hcw'
    exact simdStoreRegs_canWrite_frozen .Q128 (fun _ => 0#128) k 0#5
      (s.readReg64 rt &&& ~~~63#64) hcw' a hf
  | _ => all_goals cases hmem

/-- Every non-`SVC #0` `execInstPure` step leaves every frozen cell unchanged. -/
private theorem execInstPure_frozen_cell (inst : Instr) (s : State) (a : BitVec 64)
    (hf : (s.mem.perm a).frozen = true) :
    (execInstPure inst s).mem.cells a = s.mem.cells a := by
  cases h : isMemInstr inst with
  | false =>
    have hmem : (execInstPure inst s).mem = s.mem := by
      have h0 : withMem s s.mem = s := by cases s; rfl
      have h1 := congrArg CpuState.mem (withMem_execInstPure_nonMem inst h s s.mem)
      simpa [withMem, h0] using h1
    rw [hmem]
  | true => exact execInstPure_frozen_cell_mem inst h s a hf

/-- Every `Step Program.pureMem` preserves frozen memory cells verbatim. -/
theorem step_pureMem_frozen_cell {s s' : State} (hstep : Step Program.pureMem s s')
    {a : BitVec 64} (hf : (s.mem.perm a).frozen = true) :
    s'.mem.cells a = s.mem.cells a := by
  cases hstep with
  | exec _ _ _ => exact execInstPure_frozen_cell _ s a hf
  | exec_svc _ _ hsvc =>
    rcases hsvc with ⟨sRaw, _, rfl⟩
    simp [wrapSvcState, hf]
  | halt_unmapped _ _ => rfl

theorem steps_pureMem_frozen_cell {s0 u : State} (hsteps : Steps Program.pureMem s0 u)
    {a : BitVec 64} (hf : (s0.mem.perm a).frozen = true) :
    u.mem.cells a = s0.mem.cells a := by
  induction hsteps with
  | refl => rfl
  | @step s1 s2 s3 h1 _ ih =>
    have hc1 := step_pureMem_frozen_cell h1 hf
    have hf2 : (s2.mem.perm a).frozen = true := by
      unfold Mem.perm at hf ⊢; rw [hc1]; exact hf
    exact (ih hf2).trans hc1

private theorem read32_leBytes32_eq (w : BitVec 32) :
    (leBytes32 w)[3]! ++ (leBytes32 w)[2]! ++ (leBytes32 w)[1]! ++ (leBytes32 w)[0]! = w := by
  apply BitVec.eq_of_getLsbD_eq
  intro i hi
  simp only [leBytes32, List.getElem!_eq_getElem?_getD, List.getElem?_cons_zero,
    List.getElem?_cons_succ, Option.getD_some, BitVec.getLsbD_append, BitVec.getLsbD_extractLsb']
  by_cases h8 : i < 8
  · simp [h8]
  · by_cases h16 : i < 16
    · have : i - 8 < 8 ∧ 8 + (i - 8) = i := by omega
      simp [h8, this.1, this.2]
    · by_cases h24 : i < 24
      · have : ¬ (i - 8 < 8) ∧ i - 8 - 8 < 8 ∧ 16 + (i - 8 - 8) = i := by omega
        simp [h8, this.1, this.2.1, this.2.2]
      · have : ¬ (i - 8 < 8) ∧ ¬ (i - 8 - 8 < 8) ∧ i - 8 - 8 - 8 < 8 ∧ 24 + (i - 8 - 8 - 8) = i := by omega
        simp [h8, this.1, this.2.1, this.2.2.1, this.2.2.2]

/-- If `s0.mem` has a frozen `.rx` 4-byte instruction word `w` at `pc` decoding to
non-SVC instruction `inst`, then any `u` reachable from `s0` with `u.status = .Running`
and `u.pc = pc` takes a valid `Step Program.pureMem u (execInstPure inst u)`. -/
theorem step_of_frozen_word {s0 u : State} {pc : BitVec 64} {w : BitVec 32} {inst : Instr}
    (hsteps : Steps Program.pureMem s0 u) (hrun : u.status = .Running) (hpc : u.pc = pc)
    (hal : pc.toNat % 4 = 0)
    (hbytes : ∀ k < 4,
      s0.mem.perm (pc + BitVec.ofNat 64 k) = some Perm.rx ∧
      s0.mem.read8 (pc + BitVec.ofNat 64 k) = (leBytes32 w)[k]!)
    (hdec : decode w = some inst) (hnsvc : inst ≠ .system false 0#16) :
    Step Program.pureMem u (execInstPure inst u) := by
  have hu_b : ∀ k < 4,
      u.mem.perm (pc + BitVec.ofNat 64 k) = some Perm.rx ∧
      u.mem.read8 (pc + BitVec.ofNat 64 k) = (leBytes32 w)[k]! := by
    intro k hk
    obtain ⟨hp, hr⟩ := hbytes k hk
    have hf : (s0.mem.perm (pc + BitVec.ofNat 64 k)).frozen = true := by rw [hp]; decide
    have hc := steps_pureMem_frozen_cell hsteps hf
    exact ⟨by unfold Mem.perm at hp ⊢; rw [hc]; exact hp,
      by unfold Mem.read8 at hr ⊢; rw [hc]; exact hr⟩
  have hfetch : Program.pureMem.fetchMem u.mem u.pc = some inst := by
    rw [hpc]
    unfold CpuProgram.fetchMem
    have hmod : ¬ (pc.toNat % 4 ≠ 0) := fun h => h hal
    simp only [hmod, ↓reduceIte]
    have h0 := hu_b 0 (by decide)
    have h1 := hu_b 1 (by decide)
    have h2 := hu_b 2 (by decide)
    have h3 := hu_b 3 (by decide)
    simp only [BitVec.add_zero] at h0
    have ha2 : pc + 1#64 + 1#64 = pc + 2#64 := by bv_omega
    have hrx_x : (some Perm.rx).x = true := by decide
    have hexec : u.mem.canExec pc 4 = true := by
      simp [Mem.canExec, Mem.allPerm, ha2, h0.1, h1.1, h2.1, h3.1, hrx_x]
    have hr32 : u.mem.read32 pc = w := by
      unfold Mem.read32
      have hb0 : u.mem.read8 (pc + 0#64) = (leBytes32 w)[0]! := by simpa using h0.2
      rw [hb0, h1.2, h2.2, h3.2]
      exact read32_leBytes32_eq w
    simp [hexec, hr32, hdec]
  exact Step.exec hrun hfetch hnsvc

private theorem steps_snoc {prog : Program} {s0 u u' : State}
    (h1 : Steps prog s0 u) (h2 : Step prog u u') : Steps prog s0 u' := by
  induction h1 with
  | refl => exact Steps.step h2 (Steps.refl u')
  | step ha _ ih => exact Steps.step ha (ih h2)

/-- Step reachability across a frozen 64-bit register `mov rd, rm` (`orr rd, xzr, rm`)
word, advancing `pc` by `4` while keeping `.status = .Running`. -/
theorem steps_of_frozen_mov {s0 u : State} {pc : BitVec 64} {w : BitVec 32} {rd rm : Reg}
    (hsteps : Steps Program.pureMem s0 u) (hrun : u.status = .Running) (hpc : u.pc = pc)
    (hal : pc.toNat % 4 = 0)
    (hbytes : ∀ k < 4,
      s0.mem.perm (pc + BitVec.ofNat 64 k) = some Perm.rx ∧
      s0.mem.read8 (pc + BitVec.ofNat 64 k) = (leBytes32 w)[k]!)
    (hdec : decode w = some (.logicalShift .W64 .ORR rd .xzr rm .LSL 0)) :
    ∃ u', Steps Program.pureMem s0 u' ∧ u'.status = .Running ∧ u'.pc = pc + 4#64 := by
  have hst := step_of_frozen_word hsteps hrun hpc hal hbytes hdec (by intro h; cases h)
  have hst_w : ∀ (st : State) (r : Reg) (v : BitVec 64), (st.writeReg64 r v).status = st.status :=
    fun _ r _ => by cases r <;> rfl
  have hpc_w : ∀ (st : State) (r : Reg) (v : BitVec 64), (st.writeReg64 r v).pc = st.pc :=
    fun _ r _ => by cases r <;> rfl
  refine ⟨execInstPure (.logicalShift .W64 .ORR rd .xzr rm .LSL 0) u,
    steps_snoc hsteps hst, ?_, ?_⟩
  · dsimp only [execInstPure, execLogicalShift, CpuState.advancePC, CpuState.writeReg]
    split <;> simp [CpuState.setPState, hst_w, hrun]
  · dsimp only [execInstPure, execLogicalShift, CpuState.advancePC, CpuState.writeReg]
    split <;> simp [CpuState.setPState, hpc_w, hpc]

/-- Step reachability across a frozen unconditional branch `b off` word, jumping to
`pc + off` while keeping `.status = .Running`. -/
theorem steps_of_frozen_branch {s0 u : State} {pc off : BitVec 64} {w : BitVec 32}
    (hsteps : Steps Program.pureMem s0 u) (hrun : u.status = .Running) (hpc : u.pc = pc)
    (hal : pc.toNat % 4 = 0)
    (hbytes : ∀ k < 4,
      s0.mem.perm (pc + BitVec.ofNat 64 k) = some Perm.rx ∧
      s0.mem.read8 (pc + BitVec.ofNat 64 k) = (leBytes32 w)[k]!)
    (hdec : decode w = some (.b off)) :
    ∃ u', Steps Program.pureMem s0 u' ∧ u'.status = .Running ∧ u'.pc = pc + off := by
  have hst := step_of_frozen_word hsteps hrun hpc hal hbytes hdec (by intro h; cases h)
  refine ⟨execInstPure (.b off) u, steps_snoc hsteps hst, hrun, ?_⟩
  simp [execInstPure, CpuState.setPC, hpc]

/-! ## 7. `ElfImage` Segment Splitter `maskElfRo` & `memPool` Range Equality -/

/-- Split an executable `Snapshot.Region` strictly containing `[lo, hi)` into three
contiguous regions (`[start, lo)` `.rx`, `[lo, hi)` `.ro`, `[hi, end)` `.rx`); leave
all other regions untouched. -/
@[expose] def splitRegionRo (lo hi : Nat) (r : Snapshot.Region) : List Snapshot.Region :=
  if r.perm == Perm.rx && decide (r.start.toNat < lo) && decide (lo < hi) &&
      decide (hi < r.start.toNat + r.bytes.length) then
    let cut1 := lo - r.start.toNat
    let cut2 := hi - r.start.toNat
    [ { start := r.start
        perm := Perm.rx
        bytes := r.bytes.take cut1
        nonAnonLen := Nat.min r.nonAnonLen cut1 },
      { start := BitVec.ofNat 64 lo
        perm := Perm.ro
        bytes := (r.bytes.drop cut1).take (hi - lo)
        nonAnonLen := Nat.min (r.nonAnonLen - cut1) (hi - lo) },
      { start := BitVec.ofNat 64 hi
        perm := Perm.rx
        bytes := r.bytes.drop cut2
        nonAnonLen := r.nonAnonLen - cut2 } ]
  else
    [r]

/-- Replace the `.text` sub-range `[lo, hi)` of `img` with `Perm.ro` while keeping
every other field (`entry`, `phdrVaddr`, `phent`, `phnum`, `brkStart`, `symbols`)
identical. -/
@[expose] def maskElfRo (lo hi : Nat) (img : ElfImage) : ElfImage :=
  { img with segments := img.segments.flatMap (splitRegionRo lo hi) }

private theorem loadCellAt_splitRegionRo_eq {lo hi : Nat} (r : Snapshot.Region)
    (hr_bnd : r.start.toNat + r.bytes.length ≤ 2 ^ 64) (a : BitVec 64) :
    let orig := Snapshot.loadCellAt [r] a
    let sp := Snapshot.loadCellAt (splitRegionRo lo hi r) a
    (rangeMask lo hi a = false → sp = orig) ∧
    (rangeMask lo hi a = true →
      if r.perm == Perm.rx && decide (r.start.toNat < lo) && decide (lo < hi) &&
          decide (hi < r.start.toNat + r.bytes.length) then
        ∃ vm b, sp = some (some (Perm.ro, vm), b) ∧ orig = some (some (Perm.rx, vm), b)
      else sp = orig) := by
  dsimp only [splitRegionRo]
  by_cases hcond : (r.perm == Perm.rx && decide (r.start.toNat < lo) && decide (lo < hi) &&
      decide (hi < r.start.toNat + r.bytes.length)) = true
  · simp only [hcond, ↓reduceIte]
    simp only [Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at hcond
    rcases hcond with ⟨⟨⟨hperm, h1⟩, h2⟩, h3⟩
    have hlo_lt : lo < 2 ^ 64 := by omega
    have hhi_lt : hi < 2 ^ 64 := by omega
    have hlo_nat : (BitVec.ofNat 64 lo).toNat = lo := by
      rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt hlo_lt]
    have hhi_nat : (BitVec.ofNat 64 hi).toNat = hi := by
      rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt hhi_lt]
    have hlen1 : (r.bytes.take (lo - r.start.toNat)).length = lo - r.start.toNat := by
      rw [List.length_take]; omega
    have hlen2 : ((r.bytes.drop (lo - r.start.toNat)).take (hi - lo)).length = hi - lo := by
      rw [List.length_take, List.length_drop]; omega
    have hlen3 : (r.bytes.drop (hi - r.start.toNat)).length =
        r.start.toNat + r.bytes.length - hi := by
      rw [List.length_drop]; omega
    have hsub : ∀ base : BitVec 64, ∀ len : Nat, base.toNat + len ≤ 2 ^ 64 →
        ((a - base).toNat < len ↔ base.toNat ≤ a.toNat ∧ a.toNat < base.toNat + len) := by
      intro base len hbl
      have ha := a.isLt; have hb := base.isLt
      rw [BitVec.toNat_sub]; omega
    have hs0 := hsub r.start r.bytes.length hr_bnd
    have hs1 := hsub r.start (lo - r.start.toNat) (by omega)
    have hs2 := hsub (BitVec.ofNat 64 lo) (hi - lo) (by omega)
    have hs3 := hsub (BitVec.ofNat 64 hi) (r.start.toNat + r.bytes.length - hi) (by omega)
    rw [hlo_nat] at hs2; rw [hhi_nat] at hs3
    have hind : ∀ base : BitVec 64, base.toNat ≤ a.toNat → (a - base).toNat = a.toNat - base.toNat := by
      intro base hba; have ha := a.isLt; rw [BitVec.toNat_sub]; omega
    constructor
    · intro hnot
      have hna : ¬ (lo ≤ a.toNat ∧ a.toNat < hi) := by
        simpa [rangeMask] using hnot
      unfold Snapshot.loadCellAt
      simp only [List.findSome?_cons, List.findSome?_nil, hlen1, hlen2, hlen3]
      by_cases ha1 : (a - r.start).toNat < lo - r.start.toNat
      · have ha0 : (a - r.start).toNat < r.bytes.length := by omega
        have hidx : ((a - r.start).toNat < r.nonAnonLen) ↔
            ((a - r.start).toNat < Nat.min r.nonAnonLen (lo - r.start.toNat)) := by
          simp only [Nat.lt_min]; exact ⟨fun h => ⟨h, ha1⟩, fun h => h.1⟩
        simp only [ha1, ha0, hperm, hidx, List.getElem_take, ↓reduceDIte]
      · have ha2 : ¬ (a - BitVec.ofNat 64 lo).toNat < hi - lo := by
          intro h; exact hna (by have := hs2.mp h; omega)
        by_cases ha3 : (a - BitVec.ofNat 64 hi).toNat < r.start.toNat + r.bytes.length - hi
        · have hge := hs3.mp ha3
          have ha0 : (a - r.start).toNat < r.bytes.length := hs0.mpr (by omega)
          have hi0 : (a - r.start).toNat = a.toNat - r.start.toNat := hind r.start (by omega)
          have hi3 : (a - BitVec.ofNat 64 hi).toNat = a.toNat - hi := by
            rw [hind (BitVec.ofNat 64 hi) (by omega), hhi_nat]
          have hget : (r.bytes.drop (hi - r.start.toNat))[(a - BitVec.ofNat 64 hi).toNat]'(by omega) =
              r.bytes[(a - r.start).toNat]'ha0 := by
            rw [List.getElem_drop]; congr 1; omega
          have hna_iff : ((a - BitVec.ofNat 64 hi).toNat < r.nonAnonLen - (hi - r.start.toNat)) ↔
              ((a - r.start).toNat < r.nonAnonLen) := by omega
          simp only [ha1, ha2, ha3, ha0, hperm, hget, hna_iff, ↓reduceDIte]
        · have ha0 : ¬ (a - r.start).toNat < r.bytes.length := by
            intro h; have hb := hs0.mp h
            by_cases hlt : a.toNat < lo
            · exact ha1 (hs1.mpr ⟨hb.1, by omega⟩)
            · by_cases hlt2 : a.toNat < hi
              · exact hna ⟨by omega, hlt2⟩
              · exact ha3 (hs3.mpr ⟨by omega, by omega⟩)
          simp only [ha1, ha2, ha3, ha0, ↓reduceDIte]
    · intro hin
      have hia : lo ≤ a.toNat ∧ a.toNat < hi := by simpa [rangeMask] using hin
      have ha1 : ¬ (a - r.start).toNat < lo - r.start.toNat := by
        intro h; have := hs1.mp h; omega
      have ha2 : (a - BitVec.ofNat 64 lo).toNat < hi - lo := hs2.mpr (by omega)
      have ha0 : (a - r.start).toNat < r.bytes.length := hs0.mpr (by omega)
      have hi0 : (a - r.start).toNat = a.toNat - r.start.toNat := hind r.start (by omega)
      have hi2 : (a - BitVec.ofNat 64 lo).toNat = a.toNat - lo := by
        rw [hind (BitVec.ofNat 64 lo) (by omega), hlo_nat]
      have hget : ((r.bytes.drop (lo - r.start.toNat)).take (hi - lo))[(a - BitVec.ofNat 64 lo).toNat]'(by omega) =
          r.bytes[(a - r.start).toNat]'ha0 := by
        rw [List.getElem_take, List.getElem_drop]; congr 1; omega
      have hna_iff : ((a - BitVec.ofNat 64 lo).toNat < Nat.min (r.nonAnonLen - (lo - r.start.toNat)) (hi - lo)) ↔
          ((a - r.start).toNat < r.nonAnonLen) := by
        simp only [Nat.lt_min]; constructor
        · intro h; omega
        · intro h; exact ⟨by omega, ha2⟩
      refine ⟨{ lazyFree := false, anon := if (a - r.start).toNat < r.nonAnonLen then false else true },
        r.bytes[(a - r.start).toNat]'ha0, ?_, ?_⟩
      · unfold Snapshot.loadCellAt
        simp only [List.findSome?_cons, hlen1, hlen2, ha1, ha2, hget, hna_iff, ↓reduceDIte]
      · unfold Snapshot.loadCellAt
        simp only [List.findSome?_cons, ha0, hperm, ↓reduceDIte]
  · simp only [hcond]
    exact ⟨fun _ => rfl, fun _ => rfl⟩

private theorem regionsDisjointAndAligned_bounds :
    ∀ rs : List Snapshot.Region, regionsDisjointAndAligned rs = true →
      ∀ r ∈ rs, r.start.toNat + r.bytes.length ≤ 2 ^ 64
  | [], _, _, h => nomatch h
  | [r], hok, q, hq => by
    simp only [List.mem_singleton] at hq; subst hq
    simp only [regionsDisjointAndAligned, regionAlignedValid, Bool.and_eq_true,
      decide_eq_true_eq] at hok
    omega
  | r1 :: r2 :: rest, hok, q, hq => by
    simp only [regionsDisjointAndAligned, Bool.and_eq_true, decide_eq_true_eq] at hok
    rcases List.mem_cons.mp hq with rfl | hmem
    · simp only [regionAlignedValid, Bool.and_eq_true, decide_eq_true_eq] at hok
      omega
    · exact regionsDisjointAndAligned_bounds (r2 :: rest) hok.2 q hmem

private theorem loadCellAt_flatMap_splitRegionRo {lo hi : Nat}
    {rs : List Snapshot.Region}
    (hbnds : ∀ r ∈ rs, r.start.toNat + r.bytes.length ≤ 2 ^ 64)
    (hdisj : ∀ r ∈ rs, ∀ q ∈ rs, r ≠ q →
      ∀ a, Snapshot.loadCellAt [r] a ≠ none → Snapshot.loadCellAt [q] a = none)
    (hcover : ∃ r ∈ rs, r.perm = Perm.rx ∧ r.start.toNat < lo ∧ lo < hi ∧
      hi < r.start.toNat + r.bytes.length) :
    MemRxToRo (rangeMask lo hi)
      ⟨Snapshot.loadCellAt (rs.flatMap (splitRegionRo lo hi))⟩
      ⟨Snapshot.loadCellAt rs⟩ := by
  have hfind_app : ∀ (l1 l2 : List Snapshot.Region) (a : BitVec 64),
      Snapshot.loadCellAt (l1 ++ l2) a =
        (Snapshot.loadCellAt l1 a).or (Snapshot.loadCellAt l2 a) := by
    intro l1 l2 a
    induction l1 with
    | nil => simp [Snapshot.loadCellAt]
    | cons x xs ih =>
      unfold Snapshot.loadCellAt at ih ⊢
      simp only [List.cons_append, List.findSome?_cons]
      cases (if hlt : (a - x.start).toNat < x.bytes.length then
          some (some (x.perm, ({ lazyFree := false, anon := if (a - x.start).toNat < x.nonAnonLen then false else true } : LinuxVmMeta)), x.bytes[(a - x.start).toNat]'hlt)
          else none) with
      | some v => simp
      | none => exact ih
  have hmem_ro : ∀ (l : List Snapshot.Region) (a : BitVec 64),
      (∀ r ∈ l, r.start.toNat + r.bytes.length ≤ 2 ^ 64) →
      (rangeMask lo hi a = false →
        Snapshot.loadCellAt (l.flatMap (splitRegionRo lo hi)) a = Snapshot.loadCellAt l a) ∧
      (rangeMask lo hi a = true →
        (∃ r ∈ l, r.perm = Perm.rx ∧ r.start.toNat < lo ∧ lo < hi ∧
          hi < r.start.toNat + r.bytes.length ∧
          (∀ q ∈ l, q ≠ r → Snapshot.loadCellAt [q] a = none)) →
        ∃ vm b,
          Snapshot.loadCellAt (l.flatMap (splitRegionRo lo hi)) a = some (some (Perm.ro, vm), b) ∧
          Snapshot.loadCellAt l a = some (some (Perm.rx, vm), b)) := by
    intro l a hbl
    induction l with
    | nil =>
      refine ⟨fun _ => rfl, fun _ ⟨_, hm, _⟩ => nomatch hm⟩
    | cons x xs ih =>
      have hbx : x.start.toNat + x.bytes.length ≤ 2 ^ 64 := hbl x (List.mem_cons_self ..)
      have hbxs : ∀ r ∈ xs, r.start.toNat + r.bytes.length ≤ 2 ^ 64 :=
        fun r hr => hbl r (List.mem_cons_of_mem _ hr)
      have hx := loadCellAt_splitRegionRo_eq (lo := lo) (hi := hi) x hbx a
      have hih := ih hbxs
      have hflat : Snapshot.loadCellAt ((x :: xs).flatMap (splitRegionRo lo hi)) a =
          (Snapshot.loadCellAt (splitRegionRo lo hi x) a).or
            (Snapshot.loadCellAt (xs.flatMap (splitRegionRo lo hi)) a) := by
        rw [List.flatMap_cons, hfind_app]
      have hcons : Snapshot.loadCellAt (x :: xs) a =
          (Snapshot.loadCellAt [x] a).or (Snapshot.loadCellAt xs a) := by
        simpa using hfind_app [x] xs a
      constructor
      · intro hnot
        rw [hflat, hcons, hx.1 hnot, hih.1 hnot]
      · intro hin ⟨r, hrmem, hperm, h1, h2, h3, hqnone⟩
        rw [hflat, hcons]
        rcases List.mem_cons.mp hrmem with rfl | htail
        · have hcond : (r.perm == Perm.rx && decide (r.start.toNat < lo) && decide (lo < hi) &&
              decide (hi < r.start.toNat + r.bytes.length)) = true := by
            rw [hperm]; simp [h1, h2, h3]
          have hro := hx.2 hin
          rw [hcond] at hro; simp only [↓reduceIte] at hro
          obtain ⟨vm, b, hsp, hor⟩ := hro
          exact ⟨vm, b, by simp [hsp], by simp [hor]⟩
        · by_cases hrx : x = r
          · subst hrx
            have hcond : (x.perm == Perm.rx && decide (x.start.toNat < lo) && decide (lo < hi) &&
                decide (hi < x.start.toNat + x.bytes.length)) = true := by
              rw [hperm]; simp [h1, h2, h3]
            have hro := hx.2 hin
            rw [hcond] at hro; simp only [↓reduceIte] at hro
            obtain ⟨vm, b, hsp, hor⟩ := hro
            exact ⟨vm, b, by simp [hsp], by simp [hor]⟩
          · have hx_none : Snapshot.loadCellAt [x] a = none :=
              hqnone x (List.mem_cons_self ..) hrx
            have hxsp_none : Snapshot.loadCellAt (splitRegionRo lo hi x) a = none := by
              have h2' := hx.2 hin
              split at h2'
              · obtain ⟨_, _, _, hor⟩ := h2'
                rw [hx_none] at hor; cases hor
              · exact h2'.trans hx_none
            obtain ⟨vm, b, hsp, hor⟩ := hih.2 hin
              ⟨r, htail, hperm, h1, h2, h3, fun q hq hne => hqnone q (List.mem_cons_of_mem _ hq) hne⟩
            exact ⟨vm, b, by simp [hxsp_none, hsp], by simp [hx_none, hor]⟩
  intro a
  have h := hmem_ro rs a hbnds
  refine ⟨h.1, fun hin => ?_⟩
  obtain ⟨r, hr_mem, hperm, h1, h2, h3⟩ := hcover
  have hrbnd := hbnds r hr_mem
  have hr_some : Snapshot.loadCellAt [r] a ≠ none := by
    have hia : lo ≤ a.toNat ∧ a.toNat < hi := by simpa [rangeMask] using hin
    have ha : (a - r.start).toNat < r.bytes.length := by
      have := a.isLt; have := r.start.isLt; rw [BitVec.toNat_sub]; omega
    simp only [Snapshot.loadCellAt, List.findSome?_cons, ha, ↓reduceDIte]
    intro hcontra; cases hcontra
  exact h.2 hin ⟨r, hr_mem, hperm, h1, h2, h3, fun q hq hne => hdisj r hr_mem q hq hne.symm a hr_some⟩

private theorem regions_pairwise_disjoint_loadCellAt :
    ∀ rs : List Snapshot.Region, regionsDisjointAndAligned rs = true →
      ∀ r ∈ rs, ∀ q ∈ rs, r ≠ q →
        ∀ a, Snapshot.loadCellAt [r] a ≠ none → Snapshot.loadCellAt [q] a = none := by
  have hlt_all : ∀ (x : Snapshot.Region) (xs : List Snapshot.Region),
      regionsDisjointAndAligned (x :: xs) = true →
      ∀ q ∈ xs, x.start.toNat + x.bytes.length ≤ q.start.toNat ∧
        q.start.toNat + q.bytes.length ≤ 2 ^ 64 := by
    intro x xs
    induction xs generalizing x with
    | nil => intro _ _ h; cases h
    | cons y ys ih =>
      intro hok q hq
      simp only [regionsDisjointAndAligned, Bool.and_eq_true, decide_eq_true_eq] at hok
      have hyl := regionsDisjointAndAligned_bounds (y :: ys) hok.2 y (List.mem_cons_self ..)
      rcases List.mem_cons.mp hq with rfl | hm
      · exact ⟨hok.1.2, hyl⟩
      · have hrest := ih y hok.2 q hm
        have hy_pos : y.start.toNat ≤ y.start.toNat + y.bytes.length := Nat.le_add_right _ _
        exact ⟨by omega, hrest.2⟩
  intro rs hok
  induction rs with
  | nil => intro _ h; cases h
  | cons x xs ih =>
    have hxs_ok : regionsDisjointAndAligned xs = true := by
      cases xs with
      | nil => rfl
      | cons y ys =>
        simp only [regionsDisjointAndAligned, Bool.and_eq_true] at hok; exact hok.2
    have hdisj_pair : ∀ r q : Snapshot.Region,
        r.start.toNat + r.bytes.length ≤ q.start.toNat →
        q.start.toNat + q.bytes.length ≤ 2 ^ 64 →
        ∀ a, Snapshot.loadCellAt [r] a ≠ none → Snapshot.loadCellAt [q] a = none := by
      intro r q hle hqb a hr
      have hlt : (a - r.start).toNat < r.bytes.length :=
        Classical.byContradiction fun h => by
          simp only [Snapshot.loadCellAt, List.findSome?_cons, List.findSome?_nil, h, ↓reduceDIte] at hr
          exact hr rfl
      have ha_lt := a.isLt; have hr_lt := r.start.isLt; have hq_lt := q.start.isLt
      rw [BitVec.toNat_sub] at hlt
      have hnq : ¬ (a - q.start).toNat < q.bytes.length := by
        rw [BitVec.toNat_sub]; omega
      simp only [Snapshot.loadCellAt, List.findSome?_cons, List.findSome?_nil, hnq, ↓reduceDIte]
    intro r hr q hq hne a hra
    rcases List.mem_cons.mp hr with rfl | hr'
    · rcases List.mem_cons.mp hq with rfl | hq'
      · exact False.elim (hne rfl)
      · have hle := hlt_all r xs hok q hq'
        exact hdisj_pair r q hle.1 hle.2 a hra
    · rcases List.mem_cons.mp hq with rfl | hq'
      · have hle := hlt_all q xs hok r hr'
        have hlt : (a - r.start).toNat < r.bytes.length :=
          Classical.byContradiction fun h => by
            simp only [Snapshot.loadCellAt, List.findSome?_cons, List.findSome?_nil, h, ↓reduceDIte] at hra
            exact hra rfl
        have ha_lt := a.isLt; have hr_lt := r.start.isLt; have hq_lt := q.start.isLt
        rw [BitVec.toNat_sub] at hlt
        have hnq : ¬ (a - q.start).toNat < q.bytes.length := by
          rw [BitVec.toNat_sub]; omega
        simp only [Snapshot.loadCellAt, List.findSome?_cons, List.findSome?_nil, hnq, ↓reduceDIte]
      · exact ih hxs_ok r hr' q hq' hne a hra

private theorem splitRegionRo_props {lo hi : Nat} (hlo : lo % Obj.pageSize = 0)
    (hhi : hi % Obj.pageSize = 0) (r : Snapshot.Region) (hval : regionAlignedValid r = true) :
    let sp := splitRegionRo lo hi r
    sp ≠ [] ∧
    regionsDisjointAndAligned sp = true ∧
    (∀ q, sp.head? = some q → q.start.toNat = r.start.toNat) ∧
    (∀ q, sp.getLast? = some q → q.start.toNat + q.bytes.length = r.start.toNat + r.bytes.length) ∧
    (∀ q ∈ sp, q.start.toNat + q.bytes.length ≤ r.start.toNat + r.bytes.length) := by
  dsimp only [splitRegionRo]
  by_cases hc : (r.perm == Perm.rx && decide (r.start.toNat < lo) && decide (lo < hi) &&
      decide (hi < r.start.toNat + r.bytes.length)) = true
  · simp only [hc, ↓reduceIte]
    simp only [Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at hc
    rcases hc with ⟨⟨⟨_, h1⟩, h2⟩, h3⟩
    simp only [regionAlignedValid, Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at hval
    have hps : Obj.pageSize = 4096 := rfl
    rw [hps] at hlo hhi hval
    have hlo_lt : lo < 2 ^ 64 := by omega
    have hhi_lt : hi < 2 ^ 64 := by omega
    have hlo_nat : (BitVec.ofNat 64 lo).toNat = lo := by
      rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt hlo_lt]
    have hhi_nat : (BitVec.ofNat 64 hi).toNat = hi := by
      rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt hhi_lt]
    have hl1 : (r.bytes.take (lo - r.start.toNat)).length = lo - r.start.toNat := by
      rw [List.length_take]; omega
    have hl2 : ((r.bytes.drop (lo - r.start.toNat)).take (hi - lo)).length = hi - lo := by
      rw [List.length_take, List.length_drop]; omega
    have hl3 : (r.bytes.drop (hi - r.start.toNat)).length = r.start.toNat + r.bytes.length - hi := by
      rw [List.length_drop]; omega
    refine ⟨by simp, ?_, ?_, ?_, ?_⟩
    · simp only [regionsDisjointAndAligned, regionAlignedValid, Bool.and_eq_true, beq_iff_eq,
        decide_eq_true_eq, hlo_nat, hhi_nat, hl1, hl2, hl3, hps]
      refine ⟨⟨⟨⟨⟨⟨⟨⟨?_, ?_⟩, ?_⟩, ?_⟩, ?_⟩, ?_⟩, ?_⟩, ?_⟩,
        ⟨⟨⟨⟨⟨⟨⟨⟨?_, ?_⟩, ?_⟩, ?_⟩, ?_⟩, ?_⟩, ?_⟩, ?_⟩,
        ⟨⟨⟨⟨⟨⟨?_, ?_⟩, ?_⟩, ?_⟩, ?_⟩, ?_⟩, ?_⟩⟩⟩
      all_goals first | decide | omega
    · intro q hq; simp only [List.head?_cons, Option.some.injEq] at hq; subst hq; rfl
    · intro q hq
      simp only [List.getLast?_cons_cons, List.getLast?_singleton, Option.some.injEq] at hq
      subst hq; dsimp only; rw [hhi_nat, hl3]; omega
    · intro q hq
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl <;> dsimp only
      · rw [hl1]; omega
      · rw [hlo_nat, hl2]; omega
      · rw [hhi_nat, hl3]; omega
  · simp only [hc, Bool.false_eq_true, ↓reduceIte]
    refine ⟨by simp, by simpa [regionsDisjointAndAligned] using hval, ?_, ?_, ?_⟩
    · intro q hq; simp only [List.head?_cons, Option.some.injEq] at hq; subst hq; rfl
    · intro q hq; simp only [List.getLast?_singleton, Option.some.injEq] at hq; subst hq; rfl
    · intro q hq; simp only [List.mem_singleton] at hq; subst hq; exact Nat.le_refl _

private theorem regionsDisjointAndAligned_append :
    ∀ (l1 l2 : List Snapshot.Region),
      regionsDisjointAndAligned l1 = true →
      regionsDisjointAndAligned l2 = true →
      (∀ r1 r2, l1.getLast? = some r1 → l2.head? = some r2 →
        r1.start.toNat + r1.bytes.length ≤ r2.start.toNat) →
      regionsDisjointAndAligned (l1 ++ l2) = true
  | [], _, _, h2, _ => h2
  | [a], [], h1, _, _ => h1
  | [a], b :: bs, h1, h2, hlink => by
    simp only [List.singleton_append, regionsDisjointAndAligned, Bool.and_eq_true, decide_eq_true_eq]
    refine ⟨⟨by simpa [regionsDisjointAndAligned] using h1, ?_⟩, h2⟩
    exact hlink a b rfl rfl
  | a :: b :: rest, l2, h1, h2, hlink => by
    simp only [List.cons_append, regionsDisjointAndAligned, Bool.and_eq_true, decide_eq_true_eq] at h1 ⊢
    refine ⟨h1.1, regionsDisjointAndAligned_append (b :: rest) l2 h1.2 h2 fun r1 r2 hr1 hr2 => ?_⟩
    exact hlink r1 r2 (by simpa [List.getLast?_cons_cons] using hr1) hr2

/-- `maskElfRo lo hi img` preserves `ElfImage.WellFormed` whenever `lo` and `hi` are
page-aligned and `[lo, hi)` does not intersect the 4-byte entry instruction `[entry, entry + 4)`. -/
theorem maskElfRo_wellFormed {lo hi : Nat} {img : ElfImage}
    (hwf : img.WellFormed = true)
    (hlo : lo % Obj.pageSize = 0) (hhi : hi % Obj.pageSize = 0)
    (hentry_out : img.entry.toNat + 4 ≤ lo ∨ hi ≤ img.entry.toNat) :
    (maskElfRo lo hi img).WellFormed = true := by
  unfold ElfImage.WellFormed at hwf ⊢
  simp only [maskElfRo, Bool.and_eq_true, Bool.not_eq_true', beq_iff_eq] at hwf ⊢
  rcases hwf with ⟨⟨⟨⟨⟨hne, hphent⟩, hdisj⟩, hentry⟩, hbrk_al⟩, hall_brk⟩
  have hflat_props : ∀ rs : List Snapshot.Region,
      regionsDisjointAndAligned rs = true →
      regionsDisjointAndAligned (rs.flatMap (splitRegionRo lo hi)) = true ∧
      (∀ q, rs.head? = some q → ∀ q', (rs.flatMap (splitRegionRo lo hi)).head? = some q' →
        q'.start.toNat = q.start.toNat) := by
    intro rs
    induction rs with
    | nil => intro _; exact ⟨rfl, fun _ h => nomatch h⟩
    | cons x xs ih =>
      intro hok
      have hx_val : regionAlignedValid x = true := by
        cases xs with
        | nil => exact hok
        | cons y ys =>
          simp only [regionsDisjointAndAligned, Bool.and_eq_true] at hok; exact hok.1.1
      have hxs_ok : regionsDisjointAndAligned xs = true := by
        cases xs with
        | nil => rfl
        | cons y ys =>
          simp only [regionsDisjointAndAligned, Bool.and_eq_true] at hok; exact hok.2
      obtain ⟨hx_ne, hx_disj, hx_hd, hx_last, _⟩ := splitRegionRo_props hlo hhi x hx_val
      obtain ⟨hxs_disj, hxs_hd⟩ := ih hxs_ok
      rw [List.flatMap_cons]
      have hhd_app : ∀ q', (splitRegionRo lo hi x ++ xs.flatMap (splitRegionRo lo hi)).head? = some q' →
          (splitRegionRo lo hi x).head? = some q' := by
        cases hsp : splitRegionRo lo hi x with
        | nil => exact False.elim (hx_ne hsp)
        | cons a _ => intro q' h; simpa using h
      refine ⟨regionsDisjointAndAligned_append _ _ hx_disj hxs_disj fun r1 r2 hr1 hr2 => ?_,
        fun q hq q' hq' => ?_⟩
      · cases xs with
        | nil => simp at hr2
        | cons y ys =>
          simp only [regionsDisjointAndAligned, Bool.and_eq_true, decide_eq_true_eq] at hok
          rw [hx_last r1 hr1, hxs_hd y rfl r2 hr2]
          exact hok.1.2
      · simp only [List.head?_cons, Option.some.injEq] at hq; subst hq
        exact hx_hd q' (hhd_app q' hq')
  refine ⟨⟨⟨⟨⟨?_, hphent⟩, (hflat_props img.segments hdisj).1⟩, ?_⟩, hbrk_al⟩, ?_⟩
  · cases hs : img.segments with
    | nil => rw [hs] at hne; simp at hne
    | cons x xs =>
      have hx_val : regionAlignedValid x = true := by
        rw [hs] at hdisj
        cases xs with
        | nil => exact hdisj
        | cons _ _ => simp only [regionsDisjointAndAligned, Bool.and_eq_true] at hdisj; exact hdisj.1.1
      obtain ⟨hx_ne, _, _, _, _⟩ := splitRegionRo_props hlo hhi x hx_val
      rw [List.flatMap_cons]
      cases hsp : splitRegionRo lo hi x with
      | nil => exact False.elim (hx_ne hsp)
      | cons _ _ => rfl
  · unfold Arm64.Process.entryInExecRegion at hentry ⊢
    simp only [Bool.and_eq_true, beq_iff_eq, List.any_eq_true, decide_eq_true_eq] at hentry ⊢
    obtain ⟨hal, r, hr_mem, ⟨⟨hrx, hr_lo⟩, hr_hi⟩⟩ := hentry
    refine ⟨hal, ?_⟩
    by_cases hc : (r.perm == Perm.rx && decide (r.start.toNat < lo) && decide (lo < hi) &&
        decide (hi < r.start.toNat + r.bytes.length)) = true
    · simp only [Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at hc
      rcases hc with ⟨⟨⟨hperm, h1⟩, h2⟩, h3⟩
      have hrbnd := regionsDisjointAndAligned_bounds img.segments hdisj r hr_mem
      have hhi_nat : (BitVec.ofNat 64 hi).toNat = hi := by
        rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
      have hl1 : (r.bytes.take (lo - r.start.toNat)).length = lo - r.start.toNat := by
        rw [List.length_take]; omega
      have hl3 : (r.bytes.drop (hi - r.start.toNat)).length = r.start.toNat + r.bytes.length - hi := by
        rw [List.length_drop]; omega
      have hsp : splitRegionRo lo hi r =
          [ { start := r.start, perm := Perm.rx, bytes := r.bytes.take (lo - r.start.toNat),
              nonAnonLen := Nat.min r.nonAnonLen (lo - r.start.toNat) },
            { start := BitVec.ofNat 64 lo, perm := Perm.ro,
              bytes := (r.bytes.drop (lo - r.start.toNat)).take (hi - lo),
              nonAnonLen := Nat.min (r.nonAnonLen - (lo - r.start.toNat)) (hi - lo) },
            { start := BitVec.ofNat 64 hi, perm := Perm.rx, bytes := r.bytes.drop (hi - r.start.toNat),
              nonAnonLen := r.nonAnonLen - (hi - r.start.toNat) } ] := by
        unfold splitRegionRo
        have hc' : (r.perm == Perm.rx && decide (r.start.toNat < lo) && decide (lo < hi) &&
            decide (hi < r.start.toNat + r.bytes.length)) = true := by
          rw [hperm]; simp [h1, h2, h3]
        simp [hc']
      rcases hentry_out with hle | hge
      · refine ⟨Snapshot.Region.mk r.start Perm.rx (r.bytes.take (lo - r.start.toNat))
            (Nat.min r.nonAnonLen (lo - r.start.toNat)),
          List.mem_flatMap.mpr ⟨r, hr_mem, by rw [hsp]; simp⟩, ⟨⟨rfl, hr_lo⟩, ?_⟩⟩
        dsimp only; rw [hl1]; omega
      · refine ⟨Snapshot.Region.mk (BitVec.ofNat 64 hi) Perm.rx
            (r.bytes.drop (hi - r.start.toNat)) (r.nonAnonLen - (hi - r.start.toNat)),
          List.mem_flatMap.mpr ⟨r, hr_mem, by rw [hsp]; simp⟩, ⟨⟨rfl, ?_⟩, ?_⟩⟩
        · dsimp only; rw [hhi_nat]; omega
        · dsimp only; rw [hhi_nat, hl3]; omega
    · refine ⟨r, List.mem_flatMap.mpr ⟨r, hr_mem, by unfold splitRegionRo; simp [hc]⟩,
        ⟨⟨hrx, hr_lo⟩, hr_hi⟩⟩
  · simp only [List.all_eq_true, decide_eq_true_eq] at hall_brk ⊢
    intro q hq
    obtain ⟨r, hr_mem, hq_sp⟩ := List.mem_flatMap.mp hq
    have hr_val : regionAlignedValid r = true := by
      have : ∀ rs : List Snapshot.Region, regionsDisjointAndAligned rs = true →
          ∀ x ∈ rs, regionAlignedValid x = true := by
        intro rs; induction rs with
        | nil => intro _ _ h; cases h
        | cons a tail iha =>
          intro hok x hx
          rcases List.mem_cons.mp hx with rfl | hx'
          · cases tail with
            | nil => exact hok
            | cons _ _ => simp only [regionsDisjointAndAligned, Bool.and_eq_true] at hok; exact hok.1.1
          · cases tail with
            | nil => cases hx'
            | cons _ _ =>
              simp only [regionsDisjointAndAligned, Bool.and_eq_true] at hok
              exact iha hok.2 x hx'
      exact this img.segments hdisj r hr_mem
    have hq_le := (splitRegionRo_props hlo hhi r hr_val).2.2.2.2 q hq_sp
    exact decide_eq_true_eq.mpr (Nat.le_trans hq_le (hall_brk r hr_mem))

/-- `maskElfRo lo hi img` loads to a state `s0_ro` related to `s0` by
`StateRxToRo (rangeMask lo hi) s0_ro s0`. -/
theorem maskElfRo_loadState {lo hi : Nat} {img : ElfImage} {inputs : ProcessInputs}
    {s0 : State} (hload : img.loadState inputs = .ok s0)
    (hwf_ro : (maskElfRo lo hi img).WellFormed = true)
    (hcover : ∃ r ∈ img.segments, r.perm = Perm.rx ∧ r.start.toNat < lo ∧ lo < hi ∧
      hi < r.start.toNat + r.bytes.length) :
    ∃ s0_ro, (maskElfRo lo hi img).loadState inputs = .ok s0_ro ∧
      StateRxToRo (rangeMask lo hi) s0_ro s0 := by
  have hwf : img.WellFormed = true := by
    unfold ElfImage.loadState at hload; dsimp only at hload
    split at hload
    · cases hload
    · rename_i h; simpa using h
  have hdisj_ok : regionsDisjointAndAligned img.segments = true := by
    unfold ElfImage.WellFormed at hwf
    simp only [Bool.and_eq_true] at hwf
    exact hwf.1.1.1.2
  have hbld_eq : Arm64.Process.buildInitialStack (maskElfRo lo hi img) inputs =
      Arm64.Process.buildInitialStack img inputs := rfl
  unfold ElfImage.loadState at hload ⊢
  dsimp only at hload ⊢
  simp only [hwf, hwf_ro, Bool.not_true, Bool.false_eq_true, ↓reduceIte, hbld_eq] at hload ⊢
  cases hdirs : inputs.dirs.any (fun d => hasLeadingSlash d || hasDotDot d)
  · simp only [hdirs, Bool.false_eq_true, ↓reduceIte] at hload ⊢
    cases hfiles : inputs.files.any (fun (p, bs) => hasLeadingSlash p || hasDotDot p || !decide (bs.length ≤ MAX_LFS_FILESIZE))
    · simp only [hfiles, Bool.false_eq_true, ↓reduceIte] at hload ⊢
      cases hb : Arm64.Process.buildInitialStack img inputs with
      | error e => rw [hb] at hload; cases hload
      | ok pair =>
        rcases pair with ⟨sp, stackReg⟩
        rw [hb] at hload
        dsimp only [Bind.bind, Except.bind, Pure.pure, Except.pure, maskElfRo] at hload ⊢
        injection hload with hs0; subst hs0
        refine ⟨_, rfl, ?_⟩
        refine ⟨_, rfl, ?_⟩
        have hseg := loadCellAt_flatMap_splitRegionRo
          (regionsDisjointAndAligned_bounds img.segments hdisj_ok)
          (regions_pairwise_disjoint_loadCellAt img.segments hdisj_ok)
          hcover
        have happ : ∀ (l1 l2 : List Snapshot.Region) (a : BitVec 64),
            Snapshot.loadCellAt (l1 ++ l2) a =
              (Snapshot.loadCellAt l1 a).or (Snapshot.loadCellAt l2 a) := by
          intro l1 l2 a
          induction l1 with
          | nil => simp [Snapshot.loadCellAt]
          | cons x xs ih =>
            unfold Snapshot.loadCellAt at ih ⊢
            simp only [List.cons_append, List.findSome?_cons]
            cases (if hlt : (a - x.start).toNat < x.bytes.length then
              some (some (x.perm, ({ lazyFree := false, anon := if (a - x.start).toNat < x.nonAnonLen then false else true } : LinuxVmMeta)), x.bytes[(a - x.start).toNat]'hlt)
              else none) with
            | some v => simp
            | none => exact ih
        have hbase : MemRxToRo (rangeMask lo hi)
            ⟨Snapshot.loadCellAt ((maskElfRo lo hi img).segments ++ [stackReg])⟩
            ⟨Snapshot.loadCellAt (img.segments ++ [stackReg])⟩ := by
          intro a
          dsimp only [maskElfRo]
          rw [happ, happ]
          constructor
          · intro hnot
            have h1 : Snapshot.loadCellAt (img.segments.flatMap (splitRegionRo lo hi)) a =
                Snapshot.loadCellAt img.segments a := (hseg a).1 hnot
            rw [h1]
          · intro hin
            obtain ⟨vm, b, h1, h2⟩ := (hseg a).2 hin
            dsimp only at h1 h2
            exact ⟨vm, b, by rw [h1]; rfl, by rw [h2]; rfl⟩
        exact hbase.mapZero _ _
    · simp only [hfiles, ↓reduceIte] at hload; cases hload
  · simp only [hdirs, ↓reduceIte] at hload; cases hload

/-! ## 8. Segment-Range `memPool` Equality Across `MemRxToRo` -/

private theorem staticRangeDom_eq_addrRangeDom (addr : BitVec 64) (len : Nat)
    (hbnd : addr.toNat + len ≤ 2 ^ 64) :
    staticRangeDom addr.toNat (addr.toNat + len) = addrRangeDom addr len := by
  funext a
  apply Bool.eq_iff_iff.mpr
  simp only [staticRangeDom, addrRangeDom, decide_eq_true_eq, BitVec.toNat_sub]
  have := a.isLt; have := addr.isLt; omega

/-- If `MemRxToRo S m_ro m` and `[addr, addr + bs.length)` lies outside `S` and is
uniformly `Perm.rx` (non-lazy-free, reading `bs`) in `m`, then `memPool m_ro` and
`memPool m` are literally equal on `staticRangeDom addr.toNat (addr.toNat + bs.length)`. -/
theorem memPool_staticRange_eq_rx {S : BitVec 64 → Bool} {m_ro m : Memory}
    (hm : MemRxToRo S m_ro m) (addr : BitVec 64) (bs : List (BitVec 8))
    (hbnd : addr.toNat + bs.length ≤ 2 ^ 64)
    (hdisj : ∀ i < bs.length, S (addr + BitVec.ofNat 64 i) = false)
    (hrx : ∀ i (hi : i < bs.length),
      m.perm (addr + BitVec.ofNat 64 i) = some Perm.rx ∧
      m.isLazyFree (addr + BitVec.ofNat 64 i) = false ∧
      m.read8 (addr + BitVec.ofNat 64 i) = bs[i]'hi) :
    memPool m_ro (staticRangeDom addr.toNat (addr.toNat + bs.length)) =
      memPool m (staticRangeDom addr.toNat (addr.toNat + bs.length)) := by
  rw [staticRangeDom_eq_addrRangeDom addr bs.length hbnd]
  have h1 := AtomSep.memPool_range_rx m_ro addr bs (by omega) fun i hi => by
    have hc := (hm (addr + BitVec.ofNat 64 i)).1 (hdisj i hi)
    obtain ⟨hp, hlf, hr⟩ := hrx i hi
    exact ⟨by simpa [Mem.perm, hc] using hp,
      by simpa [Mem.isLazyFree, hc] using hlf,
      by simpa [Mem.read8, hc] using hr⟩
  have h2 := AtomSep.memPool_range_rx m addr bs (by omega) hrx
  exact h1.trans h2.symm

/-- `Perm.ro` analogue of `memPool_staticRange_eq_rx`. -/
theorem memPool_staticRange_eq_ro {S : BitVec 64 → Bool} {m_ro m : Memory}
    (hm : MemRxToRo S m_ro m) (addr : BitVec 64) (bs : List (BitVec 8))
    (hbnd : addr.toNat + bs.length ≤ 2 ^ 64)
    (hdisj : ∀ i < bs.length, S (addr + BitVec.ofNat 64 i) = false)
    (hro : ∀ i (hi : i < bs.length),
      m.perm (addr + BitVec.ofNat 64 i) = some Perm.ro ∧
      m.isLazyFree (addr + BitVec.ofNat 64 i) = false ∧
      m.read8 (addr + BitVec.ofNat 64 i) = bs[i]'hi) :
    memPool m_ro (staticRangeDom addr.toNat (addr.toNat + bs.length)) =
      memPool m (staticRangeDom addr.toNat (addr.toNat + bs.length)) := by
  rw [staticRangeDom_eq_addrRangeDom addr bs.length hbnd]
  have h1 := AtomSep.memPool_range_ro m_ro addr bs (by omega) fun i hi => by
    have hc := (hm (addr + BitVec.ofNat 64 i)).1 (hdisj i hi)
    obtain ⟨hp, hlf, hr⟩ := hro i hi
    exact ⟨by simpa [Mem.perm, hc] using hp,
      by simpa [Mem.isLazyFree, hc] using hlf,
      by simpa [Mem.read8, hc] using hr⟩
  have h2 := AtomSep.memPool_range_ro m addr bs (by omega) hro
  exact h1.trans h2.symm

/-- `Perm.rw` analogue of `memPool_staticRange_eq_rx`. -/
theorem memPool_staticRange_eq_rw {S : BitVec 64 → Bool} {m_ro m : Memory}
    (hm : MemRxToRo S m_ro m) (addr : BitVec 64) (bs : List (BitVec 8))
    (hbnd : addr.toNat + bs.length ≤ 2 ^ 64)
    (hdisj : ∀ i < bs.length, S (addr + BitVec.ofNat 64 i) = false)
    (hrw : ∀ i (hi : i < bs.length),
      m.perm (addr + BitVec.ofNat 64 i) = some Perm.rw ∧
      m.isLazyFree (addr + BitVec.ofNat 64 i) = false ∧
      m.read8 (addr + BitVec.ofNat 64 i) = bs[i]'hi) :
    memPool m_ro (staticRangeDom addr.toNat (addr.toNat + bs.length)) =
      memPool m (staticRangeDom addr.toNat (addr.toNat + bs.length)) := by
  rw [staticRangeDom_eq_addrRangeDom addr bs.length hbnd]
  have h1 := AtomSep.memPool_range_rw m_ro addr bs (by omega) fun i hi => by
    have hc := (hm (addr + BitVec.ofNat 64 i)).1 (hdisj i hi)
    obtain ⟨hp, hlf, hr⟩ := hrw i hi
    exact ⟨by simpa [Mem.perm, hc] using hp,
      by simpa [Mem.isLazyFree, hc] using hlf,
      by simpa [Mem.read8, hc] using hr⟩
  have h2 := AtomSep.memPool_range_rw m addr bs (by omega) hrw
  exact h1.trans h2.symm

end BugInjection.Proofs.Computational.NatTail.RxToRoTrap
