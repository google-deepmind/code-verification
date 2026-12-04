/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import ProofLib
public import ProofLib.Process

/-!
# Spatial Disjointness & Multi-Slot `.gib2` `SYS_mmap` Regression Tests (`ProofLib.Testing.VmGib2DisjointTests`)

- **Layer / Role**: Regression test suite (`ProofLib:Testing`).
- **Purpose**: Positive and negative (`#guard_msgs`) regression tests for:
  1. Spatial range disjointness (`protNoneRange_disjoint`, `ptsToUninit_disjoint_protNone`,
     `ptsTo_disjoint_protNone`, `ptsToUninit_disjoint_uninit`).
  2. Multi-slot `.gib2` (`≤ 6 GiB = 3 * VaGranularity.gib2.slotBytes`) anonymous `SYS_mmap`
     under the `87,380`-slot pigeonhole reserve (`Reaches.step_sys_mmap_anon_rw_gib2_triple`,
     `Reaches.step_sys_mmap_anon_rw_zero_gib2_triple`, and `*_in_ctx` combinators).
-/

set_option autoImplicit false

public section

namespace Carbon.Testing

open Arm64 Arm64.Process Carbon

/-! ## 1. Positive Spatial Disjointness & `6 GiB` `.gib2` `SYS_mmap` Tests -/

theorem test_protNoneRange_overlap_false (addr : BitVec 64)
    (hlim : addr.toNat + 4096 ≤ 2 ^ 64) :
    (protNoneRange addr 4096 ∗ protNoneRange (addr + 16#64) 4096) ⊢ ⌜False⌝ := by
  have had : (addr + 16#64).toNat = addr.toNat + 16 := by
    rw [BitVec.toNat_add, BitVec.toNat_ofNat]; omega
  exact Entails.trans protNoneRange_disjoint (pure_elim fun h => pure_intro (by omega))

theorem test_ptsToUninit_protNone_overlap_false (addr : BitVec 64) :
    (ptsToUninit addr 4096 ∗ protNoneRange addr 4096) ⊢ ⌜False⌝ :=
  Entails.trans ptsToUninit_disjoint_protNone (pure_elim fun h => pure_intro (by omega))

theorem test_ptsTo_discarded_protNone_overlap_false (addr : BitVec 64) (b : BitVec 8) :
    (ptsTo addr .discarded [b] ∗ protNoneRange addr 4096) ⊢ ⌜False⌝ :=
  Entails.trans ptsTo_disjoint_protNone
    (pure_elim fun h => pure_intro (by simp at h; omega))

theorem test_ptsToUninit_overlap_false (addr : BitVec 64)
    (hlim : addr.toNat + 4096 ≤ 2 ^ 64) :
    (ptsToUninit addr 4096 ∗ ptsToUninit (addr + 8#64) 4096) ⊢ ⌜False⌝ := by
  have had : (addr + 8#64).toNat = addr.toNat + 8 := by
    rw [BitVec.toNat_add, BitVec.toNat_ofNat]; omega
  exact Entails.trans ptsToUninit_disjoint_uninit (pure_elim fun h => pure_intro (by omega))

theorem test_gib2_triple_6gib_mmap_zero_in_ctx
    (onExit : ProcessOutcome → Prop) (pc : BitVec 64) (ctx R : SepProp) [SepPersistent ctx]
    (rb : MachineRegs) (post : BitVec 64 → SepProp)
    (hcode : ctx ⊢ codeAt pc (Arm64.leBytes32 svc0InstrWord))
    (halign : pc.toNat % 4 = 0)
    (hnr : rb.x8 = SYS_MMAP)
    (hlen : rb.x1 = 0x180000000#64)
    (hprot : rb.x2 = MMAP_PROT_RW)
    (hflags : rb.x3 = MMAP_FLAGS_PRIVATE_ANON)
    (hoff0 : rb.x5 = 0#64)
    (hcont : ∀ base : BitVec 64,
      MMAP_MIN_ADDR ≤ base.toNat →
      base.toNat % PAGE_SIZE = 0 →
      base.toNat + 0x180000000 ≤ USER_VA_LIMIT →
      Reaches onExit (pc + 4#64)
        (ctx ∗ regsOwn { rb with x0 := base } ∗
         ptsTo base .full (List.replicate 0x180000000 0#8) ∗
         anonRange base 0x180000000 ∗
         vaSlotsAt .gib2 87380 ∗ R) post) :
    Reaches onExit pc
      (ctx ∗ regsOwn rb ∗ physMem 0x180000000 ∗ vaSlotsAt .gib2 (87380 + 4) ∗ R) post := by
  have hpg6g : Arm64.pageAlignUp rb.x1.toNat = 0x180000000 := by rw [hlen]; decide
  have hsize : Arm64.pageAlignUp rb.x1.toNat ≤ 3 * VaGranularity.gib2.slotBytes := by
    rw [hpg6g]; decide
  rw [← hpg6g]
  refine Reaches.step_sys_mmap_anon_rw_zero_gib2_triple_in_ctx hcode halign hnr
    (by rw [hlen]; decide) hsize hprot (Or.inl hflags) hoff0 ?_
  intro base hmin hpg hlim
  rw [hpg6g] at hlim ⊢
  exact hcont base hmin hpg hlim

/-! ## 2. Negative Sealing, Exclusivity, & Pigeonhole Threshold Tests (`#guard_msgs`) -/

-- Below the `87,380` pigeonhole threshold (`87375 + 4 = 87379 < 87380`), `hk` rejects the call.
/--
error: could not synthesize default value for parameter 'hk' using tactics
---
error: omega could not prove the goal:
No usable constraints found. You may need to unfold definitions so `omega` can see linear arithmetic facts about `Nat` and `Int`, which may also involve multiplication, division, and modular remainder by constants.
-/
#guard_msgs in
example (onExit : ProcessOutcome → Prop) (rb : MachineRegs)
    (hnr : rb.x8 = SYS_MMAP) (hlen : rb.x1 = 4096#64) (hprot : rb.x2 = MMAP_PROT_RW)
    (hflags : rb.x3 = MMAP_FLAGS_PRIVATE_ANON) (hoff0 : rb.x5 = 0#64) :
    let size := Arm64.pageAlignUp rb.x1.toNat
    Reaches onExit 0x1000#64
      (codeAt 0x1000#64 (leBytes32 svc0InstrWord) ∗
        (regsOwn rb ∗ physMem size ∗ vaSlotsAt .gib2 (87375 + 4)))
      (fun pc' => ⌜pc' = 0x1000#64 + 4#64⌝ ∗
        (∃ₛ base : BitVec 64,
          ⌜MMAP_MIN_ADDR ≤ base.toNat ∧ base.toNat % PAGE_SIZE = 0 ∧
           base.toNat + size ≤ USER_VA_LIMIT⌝ ∗
          regsOwn { rb with x0 := base } ∗
          ptsTo base .full (List.replicate size 0#8) ∗
          anonRange base size ∗
          vaSlotsAt .gib2 87375)) :=
  Reaches.step_sys_mmap_anon_rw_zero_gib2_triple (k := 87375) (by decide) hnr
    (by rw [hlen]; decide) (by rw [hlen]; decide) hprot (Or.inl hflags) hoff0

-- Requests exceeding `3 * VaGranularity.gib2.slotBytes` (`6 GiB + 4 KiB`) cannot satisfy `hsize`.
/--
error: Tactic `decide` proved that the proposition
  Arm64.pageAlignUp (6442455040#64).toNat ≤ 3 * VaGranularity.gib2.slotBytes
is false
-/
#guard_msgs in
example : Arm64.pageAlignUp (0x180001000#64).toNat ≤ 3 * VaGranularity.gib2.slotBytes := by
  decide

-- `protNoneRange` is module-sealed.
/--
error: Tactic `unfold` failed to unfold `protNoneRange` in
  protNoneRange addr len = protNoneRange addr len
-/
#guard_msgs in
example (addr : BitVec 64) (len : Nat) :
    protNoneRange addr len = protNoneRange addr len := by
  unfold protNoneRange

-- `vaSlotsAt` is module-sealed.
/--
error: Tactic `unfold` failed to unfold `vaSlotsAt` in
  vaSlotsAt g k = vaSlotsAt g k
-/
#guard_msgs in
example (g : VaGranularity) (k : Nat) :
    vaSlotsAt g k = vaSlotsAt g k := by
  unfold vaSlotsAt

-- `protNoneRange` is exclusive and cannot be duplicated by `sep_cancel`.
/--
error: unsolved goals
addr : BitVec 64
len : Nat
P : SepProp
⊢ emp ⊢ protNoneRange addr len
-/
#guard_msgs in
example (addr : BitVec 64) (len : Nat) (P : SepProp) :
    (protNoneRange addr len ∗ P) ⊢ (protNoneRange addr len ∗ protNoneRange addr len ∗ P) := by
  sep_cancel

-- `protNoneRange` cannot be matched against `ptsToUninit`.
/--
error: unsolved goals
addr : BitVec 64
⊢ protNoneRange addr 8 ⊢ ptsToUninit addr 8
-/
#guard_msgs in
example (addr : BitVec 64) :
    protNoneRange addr 8 ⊢ ptsToUninit addr 8 := by
  sep_cancel

/-! ## 3. `.mib256` `maxVmaBytes` (`256 MiB + 128 KiB`) Positive & Negative Tests -/

/-- Positive test: `step_sys_mmap_anon_rw_zero_vma_max_at_in_ctx .mib256` maps a `256 MiB + 4 KiB`
    (`0x10001000` B) anonymous region using only `vaSlotsAt .mib256 2`. -/
theorem test_mib256_max_vma_256mib_plus_page
    (onExit : ProcessOutcome → Prop) (pc : BitVec 64) (ctx R : SepProp) [SepPersistent ctx]
    (rb : MachineRegs) (post : BitVec 64 → SepProp)
    (hcode : ctx ⊢ codeAt pc (leBytes32 svc0InstrWord))
    (halign : pc.toNat % 4 = 0)
    (hnr : rb.x8 = SYS_MMAP)
    (hlen : rb.x1 = 0x10000014#64)
    (hprot : rb.x2 = MMAP_PROT_RW)
    (hflags : rb.x3 = MMAP_FLAGS_PRIVATE_ANON)
    (hoff0 : rb.x5 = 0#64)
    (hcont : ∀ base : BitVec 64,
      MMAP_MIN_ADDR ≤ base.toNat →
      base.toNat % PAGE_SIZE = 0 →
      base.toNat + 0x10001000 ≤ USER_VA_LIMIT →
      Reaches onExit (pc + 4#64)
        (ctx ∗ regsOwn { rb with x0 := base } ∗
         ptsTo base .full (List.replicate 0x10001000 0#8) ∗
         anonRange base 0x10001000 ∗
         vmaTokenAt .mib256 base 0x10001000 ∗ R) post) :
    Reaches onExit pc
      (ctx ∗ regsOwn rb ∗ physMem 0x10001000 ∗ vaSlotsAt .mib256 2 ∗ R) post := by
  have hpg : Arm64.pageAlignUp rb.x1.toNat = 0x10001000 := by rw [hlen]; decide
  have hsize : Arm64.pageAlignUp rb.x1.toNat ≤ VaGranularity.mib256.maxVmaBytes := by
    rw [hpg]; decide
  rw [← hpg]
  exact Reaches.step_sys_mmap_anon_rw_zero_vma_max_at_in_ctx .mib256 hcode halign hnr
    (by rw [hlen]; decide) hsize hprot (Or.inl hflags) hoff0 fun base hmin hpgl hlim => by
      rw [hpg] at hlim ⊢
      exact hcont base hmin hpgl hlim

-- Negative test: requests exceeding `VaGranularity.mib256.maxVmaBytes` (`256 MiB + 132 KiB`) are rejected.
/--
error: Tactic `decide` proved that the proposition
  Arm64.pageAlignUp (268570624#64).toNat ≤ VaGranularity.mib256.maxVmaBytes
is false
-/
#guard_msgs in
example : Arm64.pageAlignUp (0x10021000#64).toNat ≤ VaGranularity.mib256.maxVmaBytes := by
  decide

/-! ## 4. `.gib1` `maxVmaBytes` (`1 GiB + 128 KiB`) Positive & Negative Tests -/

/-- Positive test: `step_sys_mmap_anon_rw_zero_vma_max_at_in_ctx .gib1` maps a `1 GiB + 4 KiB`
    (`0x40001000` B) anonymous region using only `vaSlotsAt .gib1 2`. -/
theorem test_gib1_max_vma_1gib_plus_page
    (onExit : ProcessOutcome → Prop) (pc : BitVec 64) (ctx R : SepProp) [SepPersistent ctx]
    (rb : MachineRegs) (post : BitVec 64 → SepProp)
    (hcode : ctx ⊢ codeAt pc (leBytes32 svc0InstrWord))
    (halign : pc.toNat % 4 = 0)
    (hnr : rb.x8 = SYS_MMAP)
    (hlen : rb.x1 = 0x40000014#64)
    (hprot : rb.x2 = MMAP_PROT_RW)
    (hflags : rb.x3 = MMAP_FLAGS_PRIVATE_ANON)
    (hoff0 : rb.x5 = 0#64)
    (hcont : ∀ base : BitVec 64,
      MMAP_MIN_ADDR ≤ base.toNat →
      base.toNat % PAGE_SIZE = 0 →
      base.toNat + 0x40001000 ≤ USER_VA_LIMIT →
      Reaches onExit (pc + 4#64)
        (ctx ∗ regsOwn { rb with x0 := base } ∗
         ptsTo base .full (List.replicate 0x40001000 0#8) ∗
         anonRange base 0x40001000 ∗
         vmaTokenAt .gib1 base 0x40001000 ∗ R) post) :
    Reaches onExit pc
      (ctx ∗ regsOwn rb ∗ physMem 0x40001000 ∗ vaSlotsAt .gib1 2 ∗ R) post := by
  have hpg : Arm64.pageAlignUp rb.x1.toNat = 0x40001000 := by rw [hlen]; decide
  have hsize : Arm64.pageAlignUp rb.x1.toNat ≤ VaGranularity.gib1.maxVmaBytes := by
    rw [hpg]; decide
  rw [← hpg]
  exact Reaches.step_sys_mmap_anon_rw_zero_vma_max_at_in_ctx .gib1 hcode halign hnr
    (by rw [hlen]; decide) hsize hprot (Or.inl hflags) hoff0 fun base hmin hpgl hlim => by
      rw [hpg] at hlim ⊢
      exact hcont base hmin hpgl hlim

-- Negative test: requests exceeding `VaGranularity.gib1.maxVmaBytes` (`1 GiB + 132 KiB`) are rejected.
/--
error: Tactic `decide` proved that the proposition
  Arm64.pageAlignUp (1073876992#64).toNat ≤ VaGranularity.gib1.maxVmaBytes
is false
-/
#guard_msgs in
example : Arm64.pageAlignUp (0x40021000#64).toNat ≤ VaGranularity.gib1.maxVmaBytes := by
  decide

end Carbon.Testing
