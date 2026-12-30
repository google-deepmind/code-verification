/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import ProofLib.X86.ABI.Contract
public import ProofLib.X86.Object.ObjUnit
public import ProofLib.X86.Lowering.Placement
public import ProofLib.X86.SymExec.StepShapes
public import VerifiedLibraries.CxxAbiX86.Proofs.StepHelpers
import ProofLib.X86.Sep.Tactics

set_option autoImplicit false

/-!
# Shared x86-64 Stepping, Memory, Atomic-RMW, & Relocation Helpers (`VerifiedLibraries.LibcxxX86.Proofs.StepHelpers`)

Reusable single-step `X86.Reaches` rules layered directly on `ProofLib.X86.Logic.Hoare`,
`ProofLib.X86.SymExec.StepShapes`, and `VerifiedLibraries.CxxAbiX86.Helpers`:
1. Memory read/write/RMW helpers (`read64_of_leBytes`, `write64_mem_props`, `write32_mem_props`,
   `write8_mem_props`).
2. Register ALU/logic/branch/move/setcc/cmov/lea rules.
3. Memory load/store/compare rules (8-bit, 32-bit, 64-bit, initialized and uninitialized).
4. Atomic `LOCK` RMW rules (`lock addq`, `lock addl`, `lock xaddq`, `lock cmpxchgq`).
5. Indirect virtual call/tail-jump rules (`callq *disp(%reg)`, `jmpq *disp(%reg)`),
   `ud2` fault rule, and `R_X86_64_32` / `R_X86_64_32S` relocation extractors.
6. Condition-code flag-evaluation lemmas (`evalCond_*`).
-/

public section

namespace VerifiedLibraries.LibcxxX86.Helpers

open AtomSep (Dfrac)
open X86 X86.ObjLink ProofLib.V4 ProofLib.X86.V4 ProofLib.X86.ABI ProofLib.X86.Lowering
open VerifiedLibraries.CxxAbiX86.Helpers
open scoped X86.SepNotation

/-! ## 1. Little-Endian Memory Read/Write Lemmas -/

private theorem bv64_and_mask64 (x : BitVec 64) : x &&& 0xffffffffffffffff#64 = x := by
  change x &&& BitVec.allOnes 64 = x; exact BitVec.and_allOnes

private theorem bv64_and_mask32 (x : BitVec 64) :
    x &&& 0xffffffff#64 = (x.truncate 32).zeroExtend 64 := by
  apply BitVec.eq_of_getLsbD_eq; intro i hi
  have hm : (0xffffffff#64 : BitVec 64) = BitVec.setWidth 64 (BitVec.allOnes 32) := rfl
  rw [hm, BitVec.getLsbD_and, BitVec.getLsbD_setWidth, BitVec.getLsbD_allOnes]
  simp only [hi, decide_true, Bool.true_and, BitVec.zeroExtend, BitVec.truncate,
    BitVec.getLsbD_setWidth]
  by_cases h32 : i < 32 <;> simp [h32]

private theorem bv8_zeroExtend_and_mask8 (b : BitVec 8) :
    b.zeroExtend 64 &&& 0xff#64 = b.zeroExtend 64 := by
  apply BitVec.eq_of_getLsbD_eq; intro i hi
  have hm : (0xff#64 : BitVec 64) = BitVec.setWidth 64 (BitVec.allOnes 8) := rfl
  rw [hm, BitVec.getLsbD_and]
  simp only [BitVec.zeroExtend, BitVec.getLsbD_setWidth, BitVec.getLsbD_allOnes, hi, decide_true,
    Bool.true_and]
  by_cases h8 : i < 8
  · simp [h8]
  · simp [h8, BitVec.getLsbD_of_ge b i (by omega)]

private theorem bv32_zeroExtend_truncate32 (v : BitVec 32) :
    (v.zeroExtend 64).truncate 32 = v := by
  apply BitVec.eq_of_getLsbD_eq; intro i hi
  change (BitVec.setWidth 32 (BitVec.setWidth 64 v)).getLsbD i = v.getLsbD i
  simp [hi]

theorem read32_of_leBytes {m : X86.Memory} {addr : BitVec 64} {v : BitVec 32}
    (h : ∀ (i : Nat) (hi : i < (AsmCore.leBytes32 v).length),
      m.read8 (addr + BitVec.ofNat 64 i) = (AsmCore.leBytes32 v)[i]'hi) :
    m.read32 addr = v := by
  have hlen : (AsmCore.leBytes32 v).length = 4 := rfl
  have h0 := h 0 (by rw [hlen]; omega); have h1 := h 1 (by rw [hlen]; omega)
  have h2 := h 2 (by rw [hlen]; omega); have h3 := h 3 (by rw [hlen]; omega)
  simp only [AsmCore.leBytes32, List.getElem_cons_zero, List.getElem_cons_succ] at h0 h1 h2 h3
  unfold AsmCore.Mem.read32; rw [h0, h1, h2, h3]
  apply BitVec.eq_of_getLsbD_eq; intro i hi
  simp only [BitVec.getLsbD_append, BitVec.getLsbD_extractLsb']
  by_cases c0 : i < 8
  · simp [c0]
  · by_cases c1 : i < 16
    · simp [c0, show i - 8 < 8 by omega, show 8 + (i - 8) = i by omega]
    · by_cases c2 : i < 24
      · simp [c0, show ¬ i - 8 < 8 by omega, show i - 8 - 8 < 8 by omega,
              show 16 + (i - 8 - 8) = i by omega]
      · simp [c0, show ¬ i - 8 < 8 by omega, show ¬ i - 8 - 8 < 8 by omega,
              show i - 8 - 8 - 8 < 8 by omega, show 24 + (i - 8 - 8 - 8) = i by omega]

theorem read64_of_leBytes {m : X86.Memory} {addr : BitVec 64} {v : BitVec 64}
    (h : ∀ (i : Nat) (hi : i < (AsmCore.leBytes64 v).length),
      m.read8 (addr + BitVec.ofNat 64 i) = (AsmCore.leBytes64 v)[i]'hi) :
    m.read64 addr = v := by
  have hlen : (AsmCore.leBytes64 v).length = 8 := rfl
  have h0 := h 0 (by rw [hlen]; omega); have h1 := h 1 (by rw [hlen]; omega)
  have h2 := h 2 (by rw [hlen]; omega); have h3 := h 3 (by rw [hlen]; omega)
  have h4 := h 4 (by rw [hlen]; omega); have h5 := h 5 (by rw [hlen]; omega)
  have h6 := h 6 (by rw [hlen]; omega); have h7 := h 7 (by rw [hlen]; omega)
  simp only [AsmCore.leBytes64, List.getElem_cons_zero, List.getElem_cons_succ] at h0 h1 h2 h3 h4 h5 h6 h7
  unfold AsmCore.Mem.read64; rw [h0, h1, h2, h3, h4, h5, h6, h7]
  apply BitVec.eq_of_getLsbD_eq; intro i hi
  simp only [BitVec.getLsbD_append, BitVec.getLsbD_extractLsb']
  by_cases c0 : i < 8
  · simp [c0]
  · by_cases c1 : i < 16
    · simp [c0, show i - 8 < 8 by omega, show 8 + (i - 8) = i by omega]
    · by_cases c2 : i < 24
      · simp [c0, show ¬ i - 8 < 8 by omega, show i - 8 - 8 < 8 by omega,
              show 16 + (i - 8 - 8) = i by omega]
      · by_cases c3 : i < 32
        · simp [c0, show ¬ i - 8 < 8 by omega, show ¬ i - 8 - 8 < 8 by omega,
                show i - 8 - 8 - 8 < 8 by omega, show 24 + (i - 8 - 8 - 8) = i by omega]
        · by_cases c4 : i < 40
          · simp [c0, show ¬ i - 8 < 8 by omega, show ¬ i - 8 - 8 < 8 by omega,
                  show ¬ i - 8 - 8 - 8 < 8 by omega, show i - 8 - 8 - 8 - 8 < 8 by omega,
                  show 32 + (i - 8 - 8 - 8 - 8) = i by omega]
          · by_cases c5 : i < 48
            · simp [c0, show ¬ i - 8 < 8 by omega, show ¬ i - 8 - 8 < 8 by omega,
                    show ¬ i - 8 - 8 - 8 < 8 by omega, show ¬ i - 8 - 8 - 8 - 8 < 8 by omega,
                    show i - 8 - 8 - 8 - 8 - 8 < 8 by omega,
                    show 40 + (i - 8 - 8 - 8 - 8 - 8) = i by omega]
            · by_cases c6 : i < 56
              · simp [c0, show ¬ i - 8 < 8 by omega, show ¬ i - 8 - 8 < 8 by omega,
                      show ¬ i - 8 - 8 - 8 < 8 by omega, show ¬ i - 8 - 8 - 8 - 8 < 8 by omega,
                      show ¬ i - 8 - 8 - 8 - 8 - 8 < 8 by omega,
                      show i - 8 - 8 - 8 - 8 - 8 - 8 < 8 by omega,
                      show 48 + (i - 8 - 8 - 8 - 8 - 8 - 8) = i by omega]
              · simp [c0, show ¬ i - 8 < 8 by omega, show ¬ i - 8 - 8 < 8 by omega,
                      show ¬ i - 8 - 8 - 8 < 8 by omega, show ¬ i - 8 - 8 - 8 - 8 < 8 by omega,
                      show ¬ i - 8 - 8 - 8 - 8 - 8 < 8 by omega,
                      show ¬ i - 8 - 8 - 8 - 8 - 8 - 8 < 8 by omega,
                      show i - 8 - 8 - 8 - 8 - 8 - 8 - 8 < 8 by omega,
                      show 56 + (i - 8 - 8 - 8 - 8 - 8 - 8 - 8) = i by omega]

private theorem write8_perm (m : X86.Memory) (a b : BitVec 64) (v : BitVec 8) :
    (m.write8 a v).perm b = m.perm b := by
  simp only [AsmCore.Mem.write8, AsmCore.Mem.perm]
  by_cases h : b = a
  · subst h; simp only [↓reduceIte]; cases m.cells b with
    | none => rfl | some c => rcases c with ⟨md, _⟩; cases md <;> rfl
  · simp [h]

private theorem write8_isAnon (m : X86.Memory) (a b : BitVec 64) (v : BitVec 8) :
    (m.write8 a v).isAnon b = m.isAnon b := by
  simp only [AsmCore.Mem.write8, AsmCore.Mem.isAnon]
  by_cases h : b = a
  · subst h; simp only [↓reduceIte]; cases m.cells b with
    | none => rfl | some c => rcases c with ⟨md, _⟩; cases md with | none => rfl | some pv => rcases pv with ⟨_, _⟩; rfl
  · simp [h]

private theorem write8_read8_eq (m : X86.Memory) (a : BitVec 64) (v : BitVec 8) :
    (m.write8 a v).read8 a = v := by
  simp [AsmCore.Mem.write8, AsmCore.Mem.read8]

private theorem write8_isLazyFree_eq (m : X86.Memory) (a : BitVec 64) (v : BitVec 8) :
    (m.write8 a v).isLazyFree a = false := by
  simp only [AsmCore.Mem.write8, AsmCore.Mem.isLazyFree, ↓reduceIte]
  cases m.cells a with
  | none => rfl | some c => rcases c with ⟨md, _⟩; cases md with | none => rfl | some pv => rcases pv with ⟨_, _⟩; rfl

private theorem write8_cells_ne (m : X86.Memory) {a b : BitVec 64} (hne : b ≠ a) (v : BitVec 8) :
    (m.write8 a v).cells b = m.cells b := by
  simp [AsmCore.Mem.write8, hne]

private theorem write8_read8_ne (m : X86.Memory) {a b : BitVec 64} (hne : b ≠ a) (v : BitVec 8) :
    (m.write8 a v).read8 b = m.read8 b := by
  simp [AsmCore.Mem.read8, write8_cells_ne m hne]

private theorem write8_isLazyFree_ne (m : X86.Memory) {a b : BitVec 64} (hne : b ≠ a) (v : BitVec 8) :
    (m.write8 a v).isLazyFree b = m.isLazyFree b := by
  simp [AsmCore.Mem.isLazyFree, write8_cells_ne m hne]

theorem write8_mem_props (m : X86.Memory) (addr : BitVec 64) (v : BitVec 8) :
    (∀ a, (m.write8 addr v).perm a = m.perm a) ∧
    (∀ a, (m.write8 addr v).isAnon a = m.isAnon a) ∧
    (∀ (i : Nat) (hi : i < ([v] : List (BitVec 8)).length),
      (m.write8 addr v).isLazyFree (addr + BitVec.ofNat 64 i) = false ∧
      (m.write8 addr v).read8 (addr + BitVec.ofNat 64 i) = ([v] : List (BitVec 8))[i]'hi) ∧
    (∀ a, ¬ (a - addr).toNat < ([v] : List (BitVec 8)).length → (m.write8 addr v).cells a = m.cells a) := by
  refine ⟨fun a => write8_perm m addr a v, fun a => write8_isAnon m addr a v, fun i hi => ?_, fun a ha => ?_⟩
  · have hi0 : i = 0 := by simp at hi; omega
    subst hi0; simp [write8_isLazyFree_eq, write8_read8_eq]
  · have hne : a ≠ addr := fun h => by subst h; simp at ha
    exact write8_cells_ne m hne v

private theorem bv64_add_ne_of_lt {a : BitVec 64} {i j : Nat} (hi : i < 8) (hj : j < 8) (hne : i ≠ j) :
    a + BitVec.ofNat 64 i ≠ a + BitVec.ofNat 64 j := by
  intro h; apply hne
  have h1 : BitVec.ofNat 64 i = BitVec.ofNat 64 j := by bv_omega
  have h2 := congrArg BitVec.toNat h1
  simp only [BitVec.toNat_ofNat] at h2; omega

theorem write32_mem_props (m : X86.Memory) (addr : BitVec 64) (v : BitVec 32) :
    (∀ a, (m.write32 addr v).perm a = m.perm a) ∧
    (∀ a, (m.write32 addr v).isAnon a = m.isAnon a) ∧
    (∀ (i : Nat) (hi : i < (AsmCore.leBytes32 v).length),
      (m.write32 addr v).isLazyFree (addr + BitVec.ofNat 64 i) = false ∧
      (m.write32 addr v).read8 (addr + BitVec.ofNat 64 i) = (AsmCore.leBytes32 v)[i]'hi) ∧
    (∀ a, ¬ (a - addr).toNat < (AsmCore.leBytes32 v).length →
      (m.write32 addr v).cells a = m.cells a) := by
  refine ⟨fun a => ?_, fun a => ?_, fun i hi => ?_, fun a ha => ?_⟩
  · unfold AsmCore.Mem.write32; simp only [write8_perm]
  · unfold AsmCore.Mem.write32; simp only [write8_isAnon]
  · have hlt : i < 4 := by simp [AsmCore.leBytes32] at hi; exact hi
    unfold AsmCore.Mem.write32
    match i with
    | 0 => simp [AsmCore.leBytes32, write8_read8_ne, write8_isLazyFree_ne, write8_read8_eq, write8_isLazyFree_eq,
                 show addr ≠ addr + 1#64 by bv_omega, show addr ≠ addr + 2#64 by bv_omega, show addr ≠ addr + 3#64 by bv_omega]
    | 1 => simp [AsmCore.leBytes32, write8_read8_ne, write8_isLazyFree_ne, write8_read8_eq, write8_isLazyFree_eq,
                 show addr + 1#64 ≠ addr + 2#64 by bv_omega, show addr + 1#64 ≠ addr + 3#64 by bv_omega]
    | 2 => simp [AsmCore.leBytes32, write8_read8_ne, write8_isLazyFree_ne, write8_read8_eq, write8_isLazyFree_eq,
                 show addr + 2#64 ≠ addr + 3#64 by bv_omega]
    | 3 => simp [AsmCore.leBytes32, write8_read8_eq, write8_isLazyFree_eq]
    | _ + 4 => omega
  · have hge : ¬ (a - addr).toNat < 4 := by simpa [AsmCore.leBytes32] using ha
    have h0 : a ≠ addr := fun h => by subst h; simp at hge
    have h1 : a ≠ addr + 1#64 := fun h => by subst h; have h1' : (addr + 1#64 - addr).toNat = 1 := by bv_omega
                                             omega
    have h2 : a ≠ addr + 2#64 := fun h => by subst h; have h2' : (addr + 2#64 - addr).toNat = 2 := by bv_omega
                                             omega
    have h3 : a ≠ addr + 3#64 := fun h => by subst h; have h3' : (addr + 3#64 - addr).toNat = 3 := by bv_omega
                                             omega
    unfold AsmCore.Mem.write32
    rw [write8_cells_ne _ h3, write8_cells_ne _ h2, write8_cells_ne _ h1, BitVec.add_zero, write8_cells_ne _ h0]

theorem write64_mem_props (m : X86.Memory) (addr : BitVec 64) (v : BitVec 64) :
    (∀ a, (m.write64 addr v).perm a = m.perm a) ∧
    (∀ a, (m.write64 addr v).isAnon a = m.isAnon a) ∧
    (∀ (i : Nat) (hi : i < (AsmCore.leBytes64 v).length),
      (m.write64 addr v).isLazyFree (addr + BitVec.ofNat 64 i) = false ∧
      (m.write64 addr v).read8 (addr + BitVec.ofNat 64 i) = (AsmCore.leBytes64 v)[i]'hi) ∧
    (∀ a, ¬ (a - addr).toNat < (AsmCore.leBytes64 v).length →
      (m.write64 addr v).cells a = m.cells a) := by
  refine ⟨fun a => ?_, fun a => ?_, fun i hi => ?_, fun a ha => ?_⟩
  · unfold AsmCore.Mem.write64; simp only [write8_perm]
  · unfold AsmCore.Mem.write64; simp only [write8_isAnon]
  · have hlt : i < 8 := by simp [AsmCore.leBytes64] at hi; exact hi
    unfold AsmCore.Mem.write64
    match i with
    | 0 => simp [AsmCore.leBytes64, write8_read8_ne, write8_isLazyFree_ne, write8_read8_eq, write8_isLazyFree_eq,
                 show addr ≠ addr + 1#64 by bv_omega, show addr ≠ addr + 2#64 by bv_omega, show addr ≠ addr + 3#64 by bv_omega,
                 show addr ≠ addr + 4#64 by bv_omega, show addr ≠ addr + 5#64 by bv_omega, show addr ≠ addr + 6#64 by bv_omega,
                 show addr ≠ addr + 7#64 by bv_omega]
    | 1 => simp [AsmCore.leBytes64, write8_read8_ne, write8_isLazyFree_ne, write8_read8_eq, write8_isLazyFree_eq,
                 show addr + 1#64 ≠ addr + 2#64 by bv_omega, show addr + 1#64 ≠ addr + 3#64 by bv_omega,
                 show addr + 1#64 ≠ addr + 4#64 by bv_omega, show addr + 1#64 ≠ addr + 5#64 by bv_omega,
                 show addr + 1#64 ≠ addr + 6#64 by bv_omega, show addr + 1#64 ≠ addr + 7#64 by bv_omega]
    | 2 => simp [AsmCore.leBytes64, write8_read8_ne, write8_isLazyFree_ne, write8_read8_eq, write8_isLazyFree_eq,
                 show addr + 2#64 ≠ addr + 3#64 by bv_omega, show addr + 2#64 ≠ addr + 4#64 by bv_omega,
                 show addr + 2#64 ≠ addr + 5#64 by bv_omega, show addr + 2#64 ≠ addr + 6#64 by bv_omega,
                 show addr + 2#64 ≠ addr + 7#64 by bv_omega]
    | 3 => simp [AsmCore.leBytes64, write8_read8_ne, write8_isLazyFree_ne, write8_read8_eq, write8_isLazyFree_eq,
                 show addr + 3#64 ≠ addr + 4#64 by bv_omega, show addr + 3#64 ≠ addr + 5#64 by bv_omega,
                 show addr + 3#64 ≠ addr + 6#64 by bv_omega, show addr + 3#64 ≠ addr + 7#64 by bv_omega]
    | 4 => simp [AsmCore.leBytes64, write8_read8_ne, write8_isLazyFree_ne, write8_read8_eq, write8_isLazyFree_eq,
                 show addr + 4#64 ≠ addr + 5#64 by bv_omega, show addr + 4#64 ≠ addr + 6#64 by bv_omega,
                 show addr + 4#64 ≠ addr + 7#64 by bv_omega]
    | 5 => simp [AsmCore.leBytes64, write8_read8_ne, write8_isLazyFree_ne, write8_read8_eq, write8_isLazyFree_eq,
                 show addr + 5#64 ≠ addr + 6#64 by bv_omega, show addr + 5#64 ≠ addr + 7#64 by bv_omega]
    | 6 => simp [AsmCore.leBytes64, write8_read8_ne, write8_isLazyFree_ne, write8_read8_eq, write8_isLazyFree_eq,
                 show addr + 6#64 ≠ addr + 7#64 by bv_omega]
    | 7 => simp [AsmCore.leBytes64, write8_read8_eq, write8_isLazyFree_eq]
    | _ + 8 => omega
  · have hge : ¬ (a - addr).toNat < 8 := by simpa [AsmCore.leBytes64] using ha
    have hneOf : ∀ n : Nat, n < 8 → a ≠ addr + BitVec.ofNat 64 n := fun n hn h => by
      subst h
      have hsub : addr + BitVec.ofNat 64 n - addr = BitVec.ofNat 64 n := by bv_omega
      rw [hsub, BitVec.toNat_ofNat] at hge
      omega
    have h0 : a ≠ addr := by simpa using hneOf 0 (by omega)
    have h1 : a ≠ addr + 1#64 := hneOf 1 (by omega)
    have h2 : a ≠ addr + 2#64 := hneOf 2 (by omega)
    have h3 : a ≠ addr + 3#64 := hneOf 3 (by omega)
    have h4 : a ≠ addr + 4#64 := hneOf 4 (by omega)
    have h5 : a ≠ addr + 5#64 := hneOf 5 (by omega)
    have h6 : a ≠ addr + 6#64 := hneOf 6 (by omega)
    have h7 : a ≠ addr + 7#64 := hneOf 7 (by omega)
    unfold AsmCore.Mem.write64
    rw [write8_cells_ne _ h7, write8_cells_ne _ h6, write8_cells_ne _ h5, write8_cells_ne _ h4,
        write8_cells_ne _ h3, write8_cells_ne _ h2, write8_cells_ne _ h1, BitVec.add_zero, write8_cells_ne _ h0]

/-! ## 2. Stack & Calling-Convention Utilities -/

theorem split_stackBytes_k {rsp : BitVec 64} {cap k : Nat} (hk : k ≤ cap) (h264 : cap ≤ 2 ^ 64) :
    X86.stackBytes rsp cap =
      (X86.stackBytes (rsp - BitVec.ofNat 64 k) (cap - k) ∗
        X86.ptsToUninit (rsp - BitVec.ofNat 64 k) k) := by
  unfold X86.stackBytes
  have h1 : (cap - k) + k = cap := Nat.sub_add_cancel hk
  have hcapEq : BitVec.ofNat 64 cap = BitVec.ofNat 64 (cap - k) + BitVec.ofNat 64 k := by
    rw [← BitVec.ofNat_add, h1]
  have h2 : (rsp - BitVec.ofNat 64 cap) + BitVec.ofNat 64 (cap - k) = rsp - BitVec.ofNat 64 k := by
    rw [hcapEq]; apply BitVec.eq_of_toNat_eq
    simp only [BitVec.toNat_add, BitVec.toNat_sub, BitVec.toNat_ofNat]
    have := rsp.isLt; omega
  have h3 : (rsp - BitVec.ofNat 64 k) - BitVec.ofNat 64 (cap - k) = rsp - BitVec.ofNat 64 cap := by
    rw [hcapEq]; apply BitVec.eq_of_toNat_eq
    simp only [BitVec.toNat_add, BitVec.toNat_sub, BitVec.toNat_ofNat]
    have := rsp.isLt; omega
  rw [h3, ← h2, ← X86.ptsToUninit_add (by omega), h1]

theorem reclaim_uninit_slot {rsp : BitVec 64} {cap k : Nat} (hk : k ≤ cap) (h264 : cap ≤ 2 ^ 64) :
    (X86.stackBytes (rsp - BitVec.ofNat 64 k) (cap - k) ∗
      X86.ptsToUninit (rsp - BitVec.ofNat 64 k) k) ⊢ X86.stackBytes rsp cap := by
  rw [← split_stackBytes_k hk h264]; exact X86.Entails.rfl

theorem ptsToU64_to_uninit (addr v : BitVec 64) :
    X86.ptsToU64 addr .full v ⊢ |==> X86.ptsToUninit addr 8 := by
  unfold X86.ptsToU64
  simpa [AsmCore.leBytes64] using X86.ptsTo_to_uninit addr (AsmCore.leBytes64 v)

theorem sysvPreserved_callee_regs {rb rb' : X86Regs} (h : SysvPreserved sysv6Cc rb rb') :
    rb'.rflags.df = rb.rflags.df ∧
    rb'.readReg64 .rbx = rb.readReg64 .rbx ∧ rb'.readReg64 .rbp = rb.readReg64 .rbp ∧
    rb'.readReg64 .r12 = rb.readReg64 .r12 ∧ rb'.readReg64 .r13 = rb.readReg64 .r13 ∧
    rb'.readReg64 .r14 = rb.readReg64 .r14 ∧ rb'.readReg64 .r15 = rb.readReg64 .r15 := by
  have hc := h.2.2
  refine ⟨h.2.1, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · simpa [x86LocEnv] using hc (.gpr .rbx) (by simp [sysv6Cc, mkX86Cc, x86PreservedLocs])
  · simpa [x86LocEnv] using hc (.gpr .rbp) (by simp [sysv6Cc, mkX86Cc, x86PreservedLocs])
  · simpa [x86LocEnv] using hc (.gpr .r12) (by simp [sysv6Cc, mkX86Cc, x86PreservedLocs])
  · simpa [x86LocEnv] using hc (.gpr .r13) (by simp [sysv6Cc, mkX86Cc, x86PreservedLocs])
  · simpa [x86LocEnv] using hc (.gpr .r14) (by simp [sysv6Cc, mkX86Cc, x86PreservedLocs])
  · simpa [x86LocEnv] using hc (.gpr .r15) (by simp [sysv6Cc, mkX86Cc, x86PreservedLocs])

theorem agreeExcept_af_all {rb rb' : X86Regs}
    (h : X86Regs.agreeExcept 0#16 { af := true } rb rb') :
    rb'.regs = rb.regs ∧ rb'.xmms = rb.xmms ∧ rb'.mxcsr = rb.mxcsr ∧
    rb'.rflags.df = rb.rflags.df ∧ rb'.rflags.zf = rb.rflags.zf ∧
    rb'.rflags.cf = rb.rflags.cf ∧ rb'.rflags.sf = rb.rflags.sf ∧
    rb'.rflags.of = rb.rflags.of := by
  rcases h with ⟨hregs, hxmms, ⟨hcf, _, _, hzf, hsf, hof, hdf⟩, hmx, _⟩
  refine ⟨?_, hxmms, hmx, hdf.symm, (hzf rfl).symm, (hcf rfl).symm, (hsf rfl).symm, (hof rfl).symm⟩
  apply RegFile.ext
  all_goals first
    | exact (hregs .rax rfl).symm | exact (hregs .rcx rfl).symm | exact (hregs .rdx rfl).symm
    | exact (hregs .rbx rfl).symm | exact (hregs .rsp rfl).symm | exact (hregs .rbp rfl).symm
    | exact (hregs .rsi rfl).symm | exact (hregs .rdi rfl).symm | exact (hregs .r8 rfl).symm
    | exact (hregs .r9 rfl).symm | exact (hregs .r10 rfl).symm | exact (hregs .r11 rfl).symm
    | exact (hregs .r12 rfl).symm | exact (hregs .r13 rfl).symm | exact (hregs .r14 rfl).symm
    | exact (hregs .r15 rfl).symm

/-! ## 3. Register-Only & Control-Flow Single-Step Rules -/

theorem step_nop {cfg : RunCfg} {pc : BitVec 64} {bs : List (BitVec 8)} {rb : X86Regs}
    (hext : cfg.prog.externAt? pc = none) (hpos : 1 ≤ bs.length) (hle15 : bs.length ≤ 15)
    (hdec : X86.decode bs = some (.nop, bs.length)) :
    X86.Reaches cfg pc (X86.codeAt pc bs ∗ X86.regsOwn rb)
      (fun pc' => ⌜pc' = pc + BitVec.ofNat 64 bs.length⌝ ∗ X86.regsOwn rb) :=
  X86.Reaches.step_pure_det hext hpos hle15 hdec fun _ hst hrip hrb => by
    subst hrip; subst hrb; exact ⟨hst, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

theorem step_ud2_fault {cfg : RunCfg} {pc : BitVec 64} {rb : X86Regs} {post : BitVec 64 → X86.SepProp}
    (hext : cfg.prog.externAt? pc = none)
    (hfault : cfg.onFault "#UD: undefined instruction (ud2)") :
    X86.Reaches cfg pc (X86.codeAt pc [0x0f#8, 0x0b#8] ∗ X86.regsOwn rb) post :=
  X86.Reaches.step_fault hext (by decide) (by decide) (inst := .ud2) (by decide)
    (by decide) (fun _ _ _ _ => rfl) hfault

theorem step_mov_reg32_reg32 {cfg : RunCfg} {pc : BitVec 64} {bs : List (BitVec 8)}
    {dst src : Reg64} {rb : X86Regs}
    (hext : cfg.prog.externAt? pc = none) (hpos : 1 ≤ bs.length) (hle15 : bs.length ≤ 15)
    (hdec : X86.decode bs = some (.mov .D32 (.reg dst) (.reg src), bs.length)) :
    X86.Reaches cfg pc (X86.codeAt pc bs ∗ X86.regsOwn rb)
      (fun pc' => ⌜pc' = pc + BitVec.ofNat 64 bs.length⌝ ∗
        X86.regsOwn (rb.writeReg32 dst (rb.readReg32 src))) :=
  X86.Reaches.step_pure_det hext hpos hle15 hdec fun _ hst hrip hrb => by
    subst hrip; subst hrb; refine ⟨hst, rfl, ?_, rfl, rfl, rfl, rfl, rfl, rfl⟩
    simp [execInstPure, execInstWithSvc, EvalResult.pure, readOperand, writeRmOperand,
      CpuState.writeRegSize, CpuState.readRegSize, X86Regs.ofState, X86Regs.writeReg32,
      X86Regs.readReg32, CpuState.readReg32, CpuState.writeReg32, CpuState.setRip,
      ]

theorem step_mov_reg64_imm {cfg : RunCfg} {pc imm : BitVec 64} {bs : List (BitVec 8)}
    {dst : Reg64} {rb : X86Regs}
    (hext : cfg.prog.externAt? pc = none) (hpos : 1 ≤ bs.length) (hle15 : bs.length ≤ 15)
    (hdec : X86.decode bs = some (.mov .Q64 (.reg dst) (.imm imm), bs.length)) :
    X86.Reaches cfg pc (X86.codeAt pc bs ∗ X86.regsOwn rb)
      (fun pc' => ⌜pc' = pc + BitVec.ofNat 64 bs.length⌝ ∗ X86.regsOwn (rb.writeReg64 dst imm)) :=
  X86.Reaches.step_pure_det hext hpos hle15 hdec fun _ hst hrip hrb => by
    subst hrip; subst hrb; refine ⟨hst, rfl, ?_, rfl, rfl, rfl, rfl, rfl, rfl⟩
    simp [execInstPure, execInstWithSvc, EvalResult.pure, readOperand, writeRmOperand,
      CpuState.writeRegSize, X86Regs.ofState, X86Regs.writeReg64, CpuState.writeReg64,
      CpuState.setRip, opSizeMask, bv64_and_mask64]

theorem step_mov_reg32_imm {cfg : RunCfg} {pc imm : BitVec 64} {bs : List (BitVec 8)}
    {dst : Reg64} {rb : X86Regs}
    (hext : cfg.prog.externAt? pc = none) (hpos : 1 ≤ bs.length) (hle15 : bs.length ≤ 15)
    (hdec : X86.decode bs = some (.mov .D32 (.reg dst) (.imm imm), bs.length)) :
    X86.Reaches cfg pc (X86.codeAt pc bs ∗ X86.regsOwn rb)
      (fun pc' => ⌜pc' = pc + BitVec.ofNat 64 bs.length⌝ ∗
        X86.regsOwn (rb.writeReg32 dst (imm.truncate 32))) :=
  X86.Reaches.step_pure_det hext hpos hle15 hdec fun _ hst hrip hrb => by
    subst hrip; subst hrb; refine ⟨hst, rfl, ?_, rfl, rfl, rfl, rfl, rfl, rfl⟩
    simp [execInstPure, execInstWithSvc, EvalResult.pure, readOperand, writeRmOperand,
      CpuState.writeRegSize, X86Regs.ofState, X86Regs.writeReg32, CpuState.writeReg32,
      CpuState.setRip, opSizeMask, bv64_and_mask32]

theorem step_xor_reg32_self {cfg : RunCfg} {pc : BitVec 64} {bs : List (BitVec 8)}
    {r : Reg64} {rb : X86Regs}
    (hext : cfg.prog.externAt? pc = none) (hpos : 1 ≤ bs.length) (hle15 : bs.length ≤ 15)
    (hdec : X86.decode bs = some (.alu .xor .D32 (.reg r) (.reg r), bs.length)) :
    let rb' := { rb.writeReg64 r 0#64 with rflags := (computeLogicFlags .D32 0#64 rb.rflags.df).1 }
    X86.Reaches cfg pc (X86.codeAt pc bs ∗ X86.regsOwn rb)
      (fun pc' => ⌜pc' = pc + BitVec.ofNat 64 bs.length⌝ ∗
        ∃ₛ rbFinal : X86Regs, ⌜X86Regs.agreeExcept 0#16 { af := true } rb' rbFinal⌝ ∗ X86.regsOwn rbFinal) := by
  intro rb'
  refine X86.Reaches.step_pure hext hpos hle15 hdec fun _ hst hrip hrb => ?_
  subst hrip; subst hrb; refine ⟨hst, rfl, ?_, rfl, rfl, rfl, rfl, rfl, rfl⟩
  simp [rb', execInstPure, execInstWithSvc, evalAlu, readOperand, readRmOperand, writeRmOperand,
    CpuState.readRegSize, CpuState.writeRegSize, CpuState.writeReg32, CpuState.setRFlags,
    CpuState.setRip, opSizeMask, X86Regs.ofState, X86Regs.writeReg64]

theorem step_add_reg64_imm {cfg : RunCfg} {pc imm : BitVec 64} {bs : List (BitVec 8)}
    {r : Reg64} {rb : X86Regs}
    (hext : cfg.prog.externAt? pc = none) (hpos : 1 ≤ bs.length) (hle15 : bs.length ≤ 15)
    (hdec : X86.decode bs = some (.alu .add .Q64 (.reg r) (.imm imm), bs.length)) :
    let pair := computeAdd .Q64 (rb.readReg64 r) imm false rb.rflags.df
    let rb' := { rb.writeReg64 r pair.1 with rflags := pair.2 }
    X86.Reaches cfg pc (X86.codeAt pc bs ∗ X86.regsOwn rb)
      (fun pc' => ⌜pc' = pc + BitVec.ofNat 64 bs.length⌝ ∗ X86.regsOwn rb') := by
  intro pair rb'
  refine X86.Reaches.step_pure_det hext hpos hle15 hdec fun _ hst hrip hrb => ?_
  subst hrip; subst hrb; refine ⟨hst, rfl, ?_, rfl, rfl, rfl, rfl, rfl, rfl⟩
  simp [rb', pair, execInstPure, execInstWithSvc, evalAlu, readOperand, readRmOperand,
    writeRmOperand, CpuState.readRegSize, CpuState.writeRegSize, CpuState.readReg64,
    CpuState.writeReg64, CpuState.setRFlags, CpuState.setRip, opSizeMask, bv64_and_mask64,
    X86Regs.ofState, X86Regs.readReg64, X86Regs.writeReg64]

theorem step_sub_reg64_imm {cfg : RunCfg} {pc imm : BitVec 64} {bs : List (BitVec 8)}
    {r : Reg64} {rb : X86Regs}
    (hext : cfg.prog.externAt? pc = none) (hpos : 1 ≤ bs.length) (hle15 : bs.length ≤ 15)
    (hdec : X86.decode bs = some (.alu .sub .Q64 (.reg r) (.imm imm), bs.length)) :
    let pair := computeSub .Q64 (rb.readReg64 r) imm false rb.rflags.df
    let rb' := { rb.writeReg64 r pair.1 with rflags := pair.2 }
    X86.Reaches cfg pc (X86.codeAt pc bs ∗ X86.regsOwn rb)
      (fun pc' => ⌜pc' = pc + BitVec.ofNat 64 bs.length⌝ ∗ X86.regsOwn rb') := by
  intro pair rb'
  refine X86.Reaches.step_pure_det hext hpos hle15 hdec fun _ hst hrip hrb => ?_
  subst hrip; subst hrb; refine ⟨hst, rfl, ?_, rfl, rfl, rfl, rfl, rfl, rfl⟩
  simp [rb', pair, execInstPure, execInstWithSvc, evalAlu, readOperand, readRmOperand,
    writeRmOperand, CpuState.readRegSize, CpuState.writeRegSize, CpuState.readReg64,
    CpuState.writeReg64, CpuState.setRFlags, CpuState.setRip, opSizeMask, bv64_and_mask64,
    X86Regs.ofState, X86Regs.readReg64, X86Regs.writeReg64]

theorem step_sub_reg64_reg64 {cfg : RunCfg} {pc : BitVec 64} {bs : List (BitVec 8)}
    {dst src : Reg64} {rb : X86Regs}
    (hext : cfg.prog.externAt? pc = none) (hpos : 1 ≤ bs.length) (hle15 : bs.length ≤ 15)
    (hdec : X86.decode bs = some (.alu .sub .Q64 (.reg dst) (.reg src), bs.length)) :
    let pair := computeSub .Q64 (rb.readReg64 dst) (rb.readReg64 src) false rb.rflags.df
    let rb' := { rb.writeReg64 dst pair.1 with rflags := pair.2 }
    X86.Reaches cfg pc (X86.codeAt pc bs ∗ X86.regsOwn rb)
      (fun pc' => ⌜pc' = pc + BitVec.ofNat 64 bs.length⌝ ∗ X86.regsOwn rb') := by
  intro pair rb'
  refine X86.Reaches.step_pure_det hext hpos hle15 hdec fun _ hst hrip hrb => ?_
  subst hrip; subst hrb; refine ⟨hst, rfl, ?_, rfl, rfl, rfl, rfl, rfl, rfl⟩
  simp [rb', pair, execInstPure, execInstWithSvc, evalAlu, readOperand, readRmOperand,
    writeRmOperand, CpuState.readRegSize, CpuState.writeRegSize, CpuState.readReg64,
    CpuState.writeReg64, CpuState.setRFlags, CpuState.setRip, 
    X86Regs.ofState, X86Regs.readReg64, X86Regs.writeReg64]

theorem step_neg_reg64 {cfg : RunCfg} {pc : BitVec 64} {bs : List (BitVec 8)}
    {r : Reg64} {rb : X86Regs}
    (hext : cfg.prog.externAt? pc = none) (hpos : 1 ≤ bs.length) (hle15 : bs.length ≤ 15)
    (hdec : X86.decode bs = some (.unary .neg .Q64 (.reg r), bs.length)) :
    let pair := computeSub .Q64 0#64 (rb.readReg64 r) false rb.rflags.df
    let rb' := { rb.writeReg64 r pair.1 with rflags := pair.2 }
    X86.Reaches cfg pc (X86.codeAt pc bs ∗ X86.regsOwn rb)
      (fun pc' => ⌜pc' = pc + BitVec.ofNat 64 bs.length⌝ ∗ X86.regsOwn rb') := by
  intro pair rb'
  refine X86.Reaches.step_pure_det hext hpos hle15 hdec fun _ hst hrip hrb => ?_
  subst hrip; subst hrb; refine ⟨hst, rfl, ?_, rfl, rfl, rfl, rfl, rfl, rfl⟩
  simp [rb', pair, execInstPure, execInstWithSvc, evalUnary, EvalResult.pure, readRmOperand, writeRmOperand,
    CpuState.readRegSize, CpuState.writeRegSize, CpuState.readReg64, CpuState.writeReg64,
    CpuState.setRFlags, CpuState.setRip, X86Regs.ofState, X86Regs.readReg64, X86Regs.writeReg64]

theorem step_and_reg64_reg64 {cfg : RunCfg} {pc : BitVec 64} {bs : List (BitVec 8)}
    {dst src : Reg64} {rb : X86Regs}
    (hext : cfg.prog.externAt? pc = none) (hpos : 1 ≤ bs.length) (hle15 : bs.length ≤ 15)
    (hdec : X86.decode bs = some (.alu .and .Q64 (.reg dst) (.reg src), bs.length)) :
    let v := rb.readReg64 dst &&& rb.readReg64 src
    let rb' := { rb.writeReg64 dst v with rflags := (computeLogicFlags .Q64 v rb.rflags.df).1 }
    X86.Reaches cfg pc (X86.codeAt pc bs ∗ X86.regsOwn rb)
      (fun pc' => ⌜pc' = pc + BitVec.ofNat 64 bs.length⌝ ∗
        ∃ₛ rbFinal : X86Regs, ⌜X86Regs.agreeExcept 0#16 { af := true } rb' rbFinal⌝ ∗ X86.regsOwn rbFinal) := by
  intro v rb'
  refine X86.Reaches.step_pure hext hpos hle15 hdec fun _ hst hrip hrb => ?_
  subst hrip; subst hrb; refine ⟨hst, rfl, ?_, rfl, rfl, rfl, rfl, rfl, rfl⟩
  simp [rb', v, execInstPure, execInstWithSvc, evalAlu, readOperand, readRmOperand, writeRmOperand,
    CpuState.readRegSize, CpuState.writeRegSize, CpuState.readReg64, CpuState.writeReg64,
    CpuState.setRFlags, CpuState.setRip, opSizeMask, bv64_and_mask64,
    X86Regs.ofState, X86Regs.readReg64, X86Regs.writeReg64]

theorem step_lea_baseDisp {cfg : RunCfg} {pc disp : BitVec 64} {bs : List (BitVec 8)}
    {dst base : Reg64} {rb : X86Regs}
    (hext : cfg.prog.externAt? pc = none) (hpos : 1 ≤ bs.length) (hle15 : bs.length ≤ 15)
    (hdec : X86.decode bs = some (.lea .Q64 dst { base := some base, disp := disp }, bs.length)) :
    X86.Reaches cfg pc (X86.codeAt pc bs ∗ X86.regsOwn rb)
      (fun pc' => ⌜pc' = pc + BitVec.ofNat 64 bs.length⌝ ∗
        X86.regsOwn (rb.writeReg64 dst (rb.readReg64 base + disp))) :=
  X86.Reaches.step_pure_det hext hpos hle15 hdec fun _ hst hrip hrb => by
    subst hrip; subst hrb; refine ⟨hst, rfl, ?_, rfl, rfl, rfl, rfl, rfl, rfl⟩
    simp [execInstPure, execInstWithSvc, EvalResult.pure, evalEffectiveOffset,
      CpuState.writeRegSize, CpuState.readReg64, CpuState.writeReg64, CpuState.setRip,
      X86Regs.ofState, X86Regs.readReg64, X86Regs.writeReg64]

theorem step_lea_sib1 {cfg : RunCfg} {pc disp : BitVec 64} {bs : List (BitVec 8)}
    {dst base idx : Reg64} {rb : X86Regs}
    (hext : cfg.prog.externAt? pc = none) (hpos : 1 ≤ bs.length) (hle15 : bs.length ≤ 15)
    (hdec : X86.decode bs = some (.lea .Q64 dst { base := some base, index := some (idx, .s1), disp := disp }, bs.length)) :
    X86.Reaches cfg pc (X86.codeAt pc bs ∗ X86.regsOwn rb)
      (fun pc' => ⌜pc' = pc + BitVec.ofNat 64 bs.length⌝ ∗
        X86.regsOwn (rb.writeReg64 dst (rb.readReg64 base + rb.readReg64 idx + disp))) :=
  X86.Reaches.step_pure_det hext hpos hle15 hdec fun _ hst hrip hrb => by
    subst hrip; subst hrb; refine ⟨hst, rfl, ?_, rfl, rfl, rfl, rfl, rfl, rfl⟩
    simp [execInstPure, execInstWithSvc, EvalResult.pure, evalEffectiveOffset, Scale.shift,
      CpuState.writeRegSize, CpuState.readReg64, CpuState.writeReg64, CpuState.setRip,
      X86Regs.ofState, X86Regs.readReg64, X86Regs.writeReg64]

theorem step_cmp_reg64_reg64 {cfg : RunCfg} {pc : BitVec 64} {bs : List (BitVec 8)}
    {a b : Reg64} {rb : X86Regs}
    (hext : cfg.prog.externAt? pc = none) (hpos : 1 ≤ bs.length) (hle15 : bs.length ≤ 15)
    (hdec : X86.decode bs = some (.alu .cmp .Q64 (.reg a) (.reg b), bs.length)) :
    let rb' := { rb with rflags := (computeSub .Q64 (rb.readReg64 a) (rb.readReg64 b) false rb.rflags.df).2 }
    X86.Reaches cfg pc (X86.codeAt pc bs ∗ X86.regsOwn rb)
      (fun pc' => ⌜pc' = pc + BitVec.ofNat 64 bs.length⌝ ∗ X86.regsOwn rb') := by
  intro rb'
  refine X86.Reaches.step_pure_det hext hpos hle15 hdec fun _ hst hrip hrb => ?_
  subst hrip; subst hrb; refine ⟨hst, rfl, ?_, rfl, rfl, rfl, rfl, rfl, rfl⟩
  simp [rb', execInstPure, execInstWithSvc, evalAlu, readOperand, readRmOperand,
    CpuState.readRegSize, CpuState.readReg64, CpuState.setRFlags, CpuState.setRip,
    X86Regs.ofState, X86Regs.readReg64]

theorem step_cmp_reg64_imm {cfg : RunCfg} {pc imm : BitVec 64} {bs : List (BitVec 8)}
    {r : Reg64} {rb : X86Regs}
    (hext : cfg.prog.externAt? pc = none) (hpos : 1 ≤ bs.length) (hle15 : bs.length ≤ 15)
    (hdec : X86.decode bs = some (.alu .cmp .Q64 (.reg r) (.imm imm), bs.length)) :
    let rb' := { rb with rflags := (computeSub .Q64 (rb.readReg64 r) imm false rb.rflags.df).2 }
    X86.Reaches cfg pc (X86.codeAt pc bs ∗ X86.regsOwn rb)
      (fun pc' => ⌜pc' = pc + BitVec.ofNat 64 bs.length⌝ ∗ X86.regsOwn rb') := by
  intro rb'
  refine X86.Reaches.step_pure_det hext hpos hle15 hdec fun _ hst hrip hrb => ?_
  subst hrip; subst hrb; refine ⟨hst, rfl, ?_, rfl, rfl, rfl, rfl, rfl, rfl⟩
  simp [rb', execInstPure, execInstWithSvc, evalAlu, readOperand, readRmOperand,
    CpuState.readRegSize, CpuState.readReg64, CpuState.setRFlags, CpuState.setRip,
    opSizeMask, bv64_and_mask64, X86Regs.ofState, X86Regs.readReg64]

theorem step_cmovcc_reg64_reg64 {cfg : RunCfg} {pc : BitVec 64} {bs : List (BitVec 8)}
    {cc : CondCode} {dst src : Reg64} {rb : X86Regs}
    (hext : cfg.prog.externAt? pc = none) (hpos : 1 ≤ bs.length) (hle15 : bs.length ≤ 15)
    (hdec : X86.decode bs = some (.cmovcc cc .Q64 dst (.reg src), bs.length)) :
    let rb' := if evalCond cc rb.rflags then rb.writeReg64 dst (rb.readReg64 src) else rb
    X86.Reaches cfg pc (X86.codeAt pc bs ∗ X86.regsOwn rb)
      (fun pc' => ⌜pc' = pc + BitVec.ofNat 64 bs.length⌝ ∗ X86.regsOwn rb') := by
  intro rb'
  refine X86.Reaches.step_pure_det hext hpos hle15 hdec fun s hst hrip hrb => ?_
  subst hrip; subst hrb
  cases hc : evalCond cc s.rflags <;>
    simp [rb', hc, hst, execInstPure, execInstWithSvc, EvalResult.pure, readRmOperand,
      CpuState.readRegSize, CpuState.writeRegSize, CpuState.readReg64, CpuState.writeReg64,
      CpuState.setRip, X86Regs.ofState, X86Regs.readReg64, X86Regs.writeReg64,
      show (OpSize.Q64 == OpSize.D32) = false from rfl]

/-! ## 4. Memory Load, Store, & Atomic `LOCK` RMW Rules -/

theorem step_mov_reg64_mem64 {cfg : RunCfg} {pc disp v : BitVec 64} {bs : List (BitVec 8)}
    {dst base : Reg64} {rb : X86Regs} {q : Dfrac}
    (hext : cfg.prog.externAt? pc = none) (hpos : 1 ≤ bs.length) (hle15 : bs.length ≤ 15)
    (hdec : X86.decode bs = some (.mov .Q64 (.reg dst) (.mem { base := some base, disp := disp }), bs.length)) :
    X86.Reaches cfg pc
      (X86.codeAt pc bs ∗ X86.regsOwn rb ∗ X86.ptsToU64 (rb.readReg64 base + disp) q v)
      (fun pc' => ⌜pc' = pc + BitVec.ofNat 64 bs.length⌝ ∗
        X86.regsOwn (rb.writeReg64 dst v) ∗ X86.ptsToU64 (rb.readReg64 base + disp) q v) := by
  refine X86.Reaches.conseq (by sep_perm) (fun _ => ?_)
    (X86.Reaches.step_mem_read (cfg := cfg) (pc := pc) (nextPc := pc + BitVec.ofNat 64 bs.length)
      (addr := rb.readReg64 base + disp) (bs := bs)
      (inst := .mov .Q64 (.reg dst) (.mem { base := some base, disp := disp }))
      (rb := rb) (rb' := rb.writeReg64 dst v) (q := q) (memBs := AsmCore.leBytes64 v)
      (ug := 0#16) (uf := RFlagsMask.none) hext hpos hle15 hdec fun s hst hrip hrb hcan hmem => ?_)
  · refine X86.sepConj_mono_right _ ?_
    rw [X86.sepExists_sepConj_left]; refine X86.sepExists_elim fun rbFinal => ?_
    rw [X86.sepConj_assoc]; refine X86.pure_sepConj_elim_left fun hag => ?_
    rw [X86Regs.agreeExcept_zero_iff.mp hag]; exact X86.Entails.rfl
  · subst hrip; subst hrb
    have haddr : evalAddr s { base := some base, disp := disp } bs.length = s.readReg64 base + disp := by
      simp [evalAddr, evalEffectiveOffset, CpuState.readReg64]
    have hcan8 : s.mem.canRead (s.readReg64 base + disp) 8 = true := hcan
    have hread : readOpSize s.mem .Q64 (s.readReg64 base + disp) = some v := by
      simp [readOpSize, OpSize.bytes, hcan8, read64_of_leBytes (addr := s.readReg64 base + disp) hmem]
    have hev : X86.execInstPure (.mov .Q64 (.reg dst) (.mem { base := some base, disp := disp })) bs.length s =
        EvalResult.pure ((s.writeReg64 dst v).setRip (s.rip + BitVec.ofNat 64 bs.length)) := by
      simp [execInstPure, execInstWithSvc, readOperand, writeRmOperand,
        CpuState.writeRegSize, haddr, hread]
    rw [hev]; refine ⟨hst, rfl, ?_, rfl, rfl, rfl, rfl, rfl, rfl⟩
    simp [EvalResult.pure, CpuState.writeReg64, CpuState.setRip, X86Regs.ofState, X86Regs.writeReg64]

theorem step_mov_mem64_reg64 {cfg : RunCfg} {pc disp vOld : BitVec 64} {bs : List (BitVec 8)}
    {base src : Reg64} {rb : X86Regs}
    (hext : cfg.prog.externAt? pc = none) (hpos : 1 ≤ bs.length) (hle15 : bs.length ≤ 15)
    (hdec : X86.decode bs = some (.mov .Q64 (.mem { base := some base, disp := disp }) (.reg src), bs.length)) :
    X86.Reaches cfg pc
      (X86.codeAt pc bs ∗ X86.regsOwn rb ∗ X86.ptsToU64 (rb.readReg64 base + disp) .full vOld)
      (fun pc' => ⌜pc' = pc + BitVec.ofNat 64 bs.length⌝ ∗
        X86.regsOwn rb ∗ X86.ptsToU64 (rb.readReg64 base + disp) .full (rb.readReg64 src)) := by
  refine X86.Reaches.conseq (by sep_perm) (fun _ => ?_)
    (X86.Reaches.step_mem_write_ptsTo (cfg := cfg) (pc := pc) (nextPc := pc + BitVec.ofNat 64 bs.length)
      (addr := rb.readReg64 base + disp) (bs := bs)
      (inst := .mov .Q64 (.mem { base := some base, disp := disp }) (.reg src))
      (rb := rb) (rb' := rb) (bsOld := AsmCore.leBytes64 vOld) (bsNew := AsmCore.leBytes64 (rb.readReg64 src))
      (ug := 0#16) (uf := RFlagsMask.none) hext hpos hle15 hdec rfl fun s hst hrip hrb hcan _ _ => ?_)
  · refine X86.sepConj_mono_right _ ?_
    rw [X86.sepExists_sepConj_left]; refine X86.sepExists_elim fun rbFinal => ?_
    rw [X86.sepConj_assoc]; refine X86.pure_sepConj_elim_left fun hag => ?_
    rw [X86Regs.agreeExcept_zero_iff.mp hag]; exact X86.Entails.rfl
  · subst hrip; subst hrb
    have haddr : evalAddr s { base := some base, disp := disp } bs.length = s.readReg64 base + disp := by
      simp [evalAddr, evalEffectiveOffset, CpuState.readReg64]
    have hcan8 : s.mem.canWrite (s.readReg64 base + disp) 8 = true := hcan
    have hwr : writeOpSize s.mem .Q64 (s.readReg64 base + disp) (s.readReg64 src) =
        some (s.mem.write64 (s.readReg64 base + disp) (s.readReg64 src)) := by
      simp [writeOpSize, OpSize.bytes, hcan8]
    have hev : X86.execInstPure (.mov .Q64 (.mem { base := some base, disp := disp }) (.reg src)) bs.length s =
        EvalResult.pure ((s.setMem (s.mem.write64 (s.readReg64 base + disp) (s.readReg64 src))).setRip
          (s.rip + BitVec.ofNat 64 bs.length)) := by
      simp [execInstPure, execInstWithSvc, readOperand, writeRmOperand, CpuState.readRegSize, haddr, hwr]
    rw [hev]
    obtain ⟨hp, ha, hr, hc⟩ := write64_mem_props s.mem (s.readReg64 base + disp) (s.readReg64 src)
    exact ⟨hst, rfl, rfl, hp, ha, hr, hc, rfl, rfl, rfl, rfl, rfl⟩

theorem step_mov_mem64_imm {cfg : RunCfg} {pc disp vOld imm : BitVec 64} {bs : List (BitVec 8)}
    {base : Reg64} {rb : X86Regs}
    (hext : cfg.prog.externAt? pc = none) (hpos : 1 ≤ bs.length) (hle15 : bs.length ≤ 15)
    (hdec : X86.decode bs = some (.mov .Q64 (.mem { base := some base, disp := disp }) (.imm imm), bs.length)) :
    X86.Reaches cfg pc
      (X86.codeAt pc bs ∗ X86.regsOwn rb ∗ X86.ptsToU64 (rb.readReg64 base + disp) .full vOld)
      (fun pc' => ⌜pc' = pc + BitVec.ofNat 64 bs.length⌝ ∗
        X86.regsOwn rb ∗ X86.ptsToU64 (rb.readReg64 base + disp) .full imm) := by
  refine X86.Reaches.conseq (by sep_perm) (fun _ => ?_)
    (X86.Reaches.step_mem_write_ptsTo (cfg := cfg) (pc := pc) (nextPc := pc + BitVec.ofNat 64 bs.length)
      (addr := rb.readReg64 base + disp) (bs := bs)
      (inst := .mov .Q64 (.mem { base := some base, disp := disp }) (.imm imm))
      (rb := rb) (rb' := rb) (bsOld := AsmCore.leBytes64 vOld) (bsNew := AsmCore.leBytes64 imm)
      (ug := 0#16) (uf := RFlagsMask.none) hext hpos hle15 hdec rfl fun s hst hrip hrb hcan _ _ => ?_)
  · refine X86.sepConj_mono_right _ ?_
    rw [X86.sepExists_sepConj_left]; refine X86.sepExists_elim fun rbFinal => ?_
    rw [X86.sepConj_assoc]; refine X86.pure_sepConj_elim_left fun hag => ?_
    rw [X86Regs.agreeExcept_zero_iff.mp hag]; exact X86.Entails.rfl
  · subst hrip; subst hrb
    have haddr : evalAddr s { base := some base, disp := disp } bs.length = s.readReg64 base + disp := by
      simp [evalAddr, evalEffectiveOffset, CpuState.readReg64]
    have hcan8 : s.mem.canWrite (s.readReg64 base + disp) 8 = true := hcan
    have hwr : writeOpSize s.mem .Q64 (s.readReg64 base + disp) (imm &&& opSizeMask .Q64) =
        some (s.mem.write64 (s.readReg64 base + disp) imm) := by
      simp [writeOpSize, OpSize.bytes, opSizeMask, bv64_and_mask64, hcan8]
    have hev : X86.execInstPure (.mov .Q64 (.mem { base := some base, disp := disp }) (.imm imm)) bs.length s =
        EvalResult.pure ((s.setMem (s.mem.write64 (s.readReg64 base + disp) imm)).setRip
          (s.rip + BitVec.ofNat 64 bs.length)) := by
      simp [execInstPure, execInstWithSvc, readOperand, writeRmOperand, haddr, hwr]
    rw [hev]
    obtain ⟨hp, ha, hr, hc⟩ := write64_mem_props s.mem (s.readReg64 base + disp) imm
    exact ⟨hst, rfl, rfl, hp, ha, hr, hc, rfl, rfl, rfl, rfl, rfl⟩

theorem step_mov_mem64_reg64_uninit {cfg : RunCfg} {pc disp : BitVec 64} {bs : List (BitVec 8)}
    {base src : Reg64} {rb : X86Regs}
    (hext : cfg.prog.externAt? pc = none) (hpos : 1 ≤ bs.length) (hle15 : bs.length ≤ 15)
    (hdec : X86.decode bs = some (.mov .Q64 (.mem { base := some base, disp := disp }) (.reg src), bs.length)) :
    X86.Reaches cfg pc
      (X86.codeAt pc bs ∗ X86.regsOwn rb ∗ X86.ptsToUninit (rb.readReg64 base + disp) 8)
      (fun pc' => ⌜pc' = pc + BitVec.ofNat 64 bs.length⌝ ∗
        X86.regsOwn rb ∗ X86.ptsToU64 (rb.readReg64 base + disp) .full (rb.readReg64 src)) := by
  refine X86.Reaches.conseq (by sep_perm) (fun _ => ?_)
    (X86.Reaches.step_mem_write_uninit (cfg := cfg) (pc := pc) (nextPc := pc + BitVec.ofNat 64 bs.length)
      (addr := rb.readReg64 base + disp) (bs := bs)
      (inst := .mov .Q64 (.mem { base := some base, disp := disp }) (.reg src))
      (rb := rb) (rb' := rb) (bsNew := AsmCore.leBytes64 (rb.readReg64 src))
      (ug := 0#16) (uf := RFlagsMask.none) hext hpos hle15 hdec fun s hst hrip hrb hcan => ?_)
  · refine X86.sepConj_mono_right _ ?_
    rw [X86.sepExists_sepConj_left]; refine X86.sepExists_elim fun rbFinal => ?_
    rw [X86.sepConj_assoc]; refine X86.pure_sepConj_elim_left fun hag => ?_
    rw [X86Regs.agreeExcept_zero_iff.mp hag]; exact X86.Entails.rfl
  · subst hrip; subst hrb
    have haddr : evalAddr s { base := some base, disp := disp } bs.length = s.readReg64 base + disp := by
      simp [evalAddr, evalEffectiveOffset, CpuState.readReg64]
    have hcan8 : s.mem.canWrite (s.readReg64 base + disp) 8 = true := hcan
    have hwr : writeOpSize s.mem .Q64 (s.readReg64 base + disp) (s.readReg64 src) =
        some (s.mem.write64 (s.readReg64 base + disp) (s.readReg64 src)) := by
      simp [writeOpSize, OpSize.bytes, hcan8]
    have hev : X86.execInstPure (.mov .Q64 (.mem { base := some base, disp := disp }) (.reg src)) bs.length s =
        EvalResult.pure ((s.setMem (s.mem.write64 (s.readReg64 base + disp) (s.readReg64 src))).setRip
          (s.rip + BitVec.ofNat 64 bs.length)) := by
      simp [execInstPure, execInstWithSvc, readOperand, writeRmOperand, CpuState.readRegSize, haddr, hwr]
    rw [hev]
    obtain ⟨hp, ha, hr, hc⟩ := write64_mem_props s.mem (s.readReg64 base + disp) (s.readReg64 src)
    exact ⟨hst, rfl, rfl, hp, ha, hr, hc, rfl, rfl, rfl, rfl, rfl⟩

theorem step_mov_mem64_imm_uninit {cfg : RunCfg} {pc disp imm : BitVec 64} {bs : List (BitVec 8)}
    {base : Reg64} {rb : X86Regs}
    (hext : cfg.prog.externAt? pc = none) (hpos : 1 ≤ bs.length) (hle15 : bs.length ≤ 15)
    (hdec : X86.decode bs = some (.mov .Q64 (.mem { base := some base, disp := disp }) (.imm imm), bs.length)) :
    X86.Reaches cfg pc
      (X86.codeAt pc bs ∗ X86.regsOwn rb ∗ X86.ptsToUninit (rb.readReg64 base + disp) 8)
      (fun pc' => ⌜pc' = pc + BitVec.ofNat 64 bs.length⌝ ∗
        X86.regsOwn rb ∗ X86.ptsToU64 (rb.readReg64 base + disp) .full imm) := by
  refine X86.Reaches.conseq (by sep_perm) (fun _ => ?_)
    (X86.Reaches.step_mem_write_uninit (cfg := cfg) (pc := pc) (nextPc := pc + BitVec.ofNat 64 bs.length)
      (addr := rb.readReg64 base + disp) (bs := bs)
      (inst := .mov .Q64 (.mem { base := some base, disp := disp }) (.imm imm))
      (rb := rb) (rb' := rb) (bsNew := AsmCore.leBytes64 imm)
      (ug := 0#16) (uf := RFlagsMask.none) hext hpos hle15 hdec fun s hst hrip hrb hcan => ?_)
  · refine X86.sepConj_mono_right _ ?_
    rw [X86.sepExists_sepConj_left]; refine X86.sepExists_elim fun rbFinal => ?_
    rw [X86.sepConj_assoc]; refine X86.pure_sepConj_elim_left fun hag => ?_
    rw [X86Regs.agreeExcept_zero_iff.mp hag]; exact X86.Entails.rfl
  · subst hrip; subst hrb
    have haddr : evalAddr s { base := some base, disp := disp } bs.length = s.readReg64 base + disp := by
      simp [evalAddr, evalEffectiveOffset, CpuState.readReg64]
    have hcan8 : s.mem.canWrite (s.readReg64 base + disp) 8 = true := hcan
    have hwr : writeOpSize s.mem .Q64 (s.readReg64 base + disp) (imm &&& opSizeMask .Q64) =
        some (s.mem.write64 (s.readReg64 base + disp) imm) := by
      simp [writeOpSize, OpSize.bytes, opSizeMask, bv64_and_mask64, hcan8]
    have hev : X86.execInstPure (.mov .Q64 (.mem { base := some base, disp := disp }) (.imm imm)) bs.length s =
        EvalResult.pure ((s.setMem (s.mem.write64 (s.readReg64 base + disp) imm)).setRip
          (s.rip + BitVec.ofNat 64 bs.length)) := by
      simp [execInstPure, execInstWithSvc, readOperand, writeRmOperand, haddr, hwr]
    rw [hev]
    obtain ⟨hp, ha, hr, hc⟩ := write64_mem_props s.mem (s.readReg64 base + disp) imm
    exact ⟨hst, rfl, rfl, hp, ha, hr, hc, rfl, rfl, rfl, rfl, rfl⟩

theorem step_mov_mem8_imm {cfg : RunCfg} {pc disp imm : BitVec 64} {bs : List (BitVec 8)}
    {base : Reg64} {rb : X86Regs} {bOld : BitVec 8}
    (hext : cfg.prog.externAt? pc = none) (hpos : 1 ≤ bs.length) (hle15 : bs.length ≤ 15)
    (hdec : X86.decode bs = some (.mov .B8 (.mem { base := some base, disp := disp }) (.imm imm), bs.length)) :
    X86.Reaches cfg pc
      (X86.codeAt pc bs ∗ X86.regsOwn rb ∗ X86.ptsToU8 (rb.readReg64 base + disp) .full bOld)
      (fun pc' => ⌜pc' = pc + BitVec.ofNat 64 bs.length⌝ ∗
        X86.regsOwn rb ∗ X86.ptsToU8 (rb.readReg64 base + disp) .full (imm.truncate 8)) := by
  refine X86.Reaches.conseq (by sep_perm) (fun _ => ?_)
    (X86.Reaches.step_mem_write_ptsTo (cfg := cfg) (pc := pc) (nextPc := pc + BitVec.ofNat 64 bs.length)
      (addr := rb.readReg64 base + disp) (bs := bs)
      (inst := .mov .B8 (.mem { base := some base, disp := disp }) (.imm imm))
      (rb := rb) (rb' := rb) (bsOld := [bOld]) (bsNew := [imm.truncate 8])
      (ug := 0#16) (uf := RFlagsMask.none) hext hpos hle15 hdec rfl fun s hst hrip hrb hcan _ _ => ?_)
  · refine X86.sepConj_mono_right _ ?_
    rw [X86.sepExists_sepConj_left]; refine X86.sepExists_elim fun rbFinal => ?_
    rw [X86.sepConj_assoc]; refine X86.pure_sepConj_elim_left fun hag => ?_
    rw [X86Regs.agreeExcept_zero_iff.mp hag]; exact X86.Entails.rfl
  · subst hrip; subst hrb
    have haddr : evalAddr s { base := some base, disp := disp } bs.length = s.readReg64 base + disp := by
      simp [evalAddr, evalEffectiveOffset, CpuState.readReg64]
    have htr : (imm &&& opSizeMask .B8).truncate 8 = imm.truncate 8 := by
      apply BitVec.eq_of_getLsbD_eq; intro i hi
      simp only [BitVec.truncate, BitVec.getLsbD_setWidth, BitVec.getLsbD_and, hi, decide_true,
        Bool.true_and, opSizeMask]
      have hm : (0xff#64 : BitVec 64).getLsbD i = true := by
        rw [BitVec.getLsbD_ofNat]; simp only [show i < 64 by omega, decide_true, Bool.true_and]
        have h2 : (0xff : Nat) = 2 ^ 8 - 1 := by decide
        rw [h2, Nat.testBit_two_pow_sub_one]; exact decide_eq_true hi
      rw [hm, Bool.and_true]
    have hcan1 : s.mem.canWrite (s.readReg64 base + disp) 1 = true := hcan
    have hwr : writeOpSize s.mem .B8 (s.readReg64 base + disp) (imm &&& opSizeMask .B8) =
        some (s.mem.write8 (s.readReg64 base + disp) (imm.truncate 8)) := by
      simp [writeOpSize, OpSize.bytes, htr, hcan1]
    have hev : X86.execInstPure (.mov .B8 (.mem { base := some base, disp := disp }) (.imm imm)) bs.length s =
        EvalResult.pure ((s.setMem (s.mem.write8 (s.readReg64 base + disp) (imm.truncate 8))).setRip
          (s.rip + BitVec.ofNat 64 bs.length)) := by
      simp [execInstPure, execInstWithSvc, readOperand, writeRmOperand, haddr, hwr]
    rw [hev]
    obtain ⟨hp, ha, hr, hc⟩ := write8_mem_props s.mem (s.readReg64 base + disp) (imm.truncate 8)
    exact ⟨hst, rfl, rfl, hp, ha, hr, hc, rfl, rfl, rfl, rfl, rfl⟩

theorem step_setcc_mem8 {cfg : RunCfg} {pc disp : BitVec 64} {bs : List (BitVec 8)}
    {cc : CondCode} {base : Reg64} {rb : X86Regs} {bOld : BitVec 8}
    (hext : cfg.prog.externAt? pc = none) (hpos : 1 ≤ bs.length) (hle15 : bs.length ≤ 15)
    (hdec : X86.decode bs = some (.setcc cc (.mem { base := some base, disp := disp }), bs.length)) :
    let bNew : BitVec 8 := if evalCond cc rb.rflags then 1#8 else 0#8
    X86.Reaches cfg pc
      (X86.codeAt pc bs ∗ X86.regsOwn rb ∗ X86.ptsToU8 (rb.readReg64 base + disp) .full bOld)
      (fun pc' => ⌜pc' = pc + BitVec.ofNat 64 bs.length⌝ ∗
        X86.regsOwn rb ∗ X86.ptsToU8 (rb.readReg64 base + disp) .full bNew) := by
  intro bNew
  refine X86.Reaches.conseq (by sep_perm) (fun _ => ?_)
    (X86.Reaches.step_mem_write_ptsTo (cfg := cfg) (pc := pc) (nextPc := pc + BitVec.ofNat 64 bs.length)
      (addr := rb.readReg64 base + disp) (bs := bs)
      (inst := .setcc cc (.mem { base := some base, disp := disp }))
      (rb := rb) (rb' := rb) (bsOld := [bOld]) (bsNew := [bNew])
      (ug := 0#16) (uf := RFlagsMask.none) hext hpos hle15 hdec rfl fun s hst hrip hrb hcan _ _ => ?_)
  · refine X86.sepConj_mono_right _ ?_
    rw [X86.sepExists_sepConj_left]; refine X86.sepExists_elim fun rbFinal => ?_
    rw [X86.sepConj_assoc]; refine X86.pure_sepConj_elim_left fun hag => ?_
    rw [X86Regs.agreeExcept_zero_iff.mp hag]; exact X86.Entails.rfl
  · subst hrip; subst hrb
    have haddr : evalAddr s { base := some base, disp := disp } bs.length = s.readReg64 base + disp := by
      simp [evalAddr, evalEffectiveOffset, CpuState.readReg64]
    have hcan1 : s.mem.canWrite (s.readReg64 base + disp) 1 = true := hcan
    have hwr : writeOpSize s.mem .B8 (s.readReg64 base + disp) (if evalCond cc s.rflags then 1#64 else 0#64) =
        some (s.mem.write8 (s.readReg64 base + disp) (if evalCond cc s.rflags then 1#8 else 0#8)) := by
      cases hc : evalCond cc s.rflags <;> simp [writeOpSize, hcan1]
    have hev : X86.execInstPure (.setcc cc (.mem { base := some base, disp := disp })) bs.length s =
        EvalResult.pure ((s.setMem (s.mem.write8 (s.readReg64 base + disp)
          (if evalCond cc s.rflags then 1#8 else 0#8))).setRip (s.rip + BitVec.ofNat 64 bs.length)) := by
      simp [execInstPure, execInstWithSvc, writeRmOperand, haddr, hwr]
    rw [hev]
    obtain ⟨hp, ha, hr, hc⟩ := write8_mem_props s.mem (s.readReg64 base + disp)
      (if evalCond cc s.rflags then 1#8 else 0#8)
    exact ⟨hst, rfl, rfl, hp, ha, hr, hc, rfl, rfl, rfl, rfl, rfl⟩

theorem step_cmp_mem8_imm {cfg : RunCfg} {pc disp imm : BitVec 64} {bs : List (BitVec 8)}
    {base : Reg64} {rb : X86Regs} {q : Dfrac} {b : BitVec 8}
    (hext : cfg.prog.externAt? pc = none) (hpos : 1 ≤ bs.length) (hle15 : bs.length ≤ 15)
    (hdec : X86.decode bs = some (.alu .cmp .B8 (.mem { base := some base, disp := disp }) (.imm imm), bs.length)) :
    let rb' := { rb with rflags := (computeSub .B8 (b.zeroExtend 64) (imm &&& 0xff#64) false rb.rflags.df).2 }
    X86.Reaches cfg pc
      (X86.codeAt pc bs ∗ X86.regsOwn rb ∗ X86.ptsToU8 (rb.readReg64 base + disp) q b)
      (fun pc' => ⌜pc' = pc + BitVec.ofNat 64 bs.length⌝ ∗
        X86.regsOwn rb' ∗ X86.ptsToU8 (rb.readReg64 base + disp) q b) := by
  intro rb'
  refine X86.Reaches.conseq (by sep_perm) (fun _ => ?_)
    (X86.Reaches.step_mem_read (cfg := cfg) (pc := pc) (nextPc := pc + BitVec.ofNat 64 bs.length)
      (addr := rb.readReg64 base + disp) (bs := bs)
      (inst := .alu .cmp .B8 (.mem { base := some base, disp := disp }) (.imm imm))
      (rb := rb) (rb' := rb') (q := q) (memBs := [b]) (ug := 0#16) (uf := RFlagsMask.none)
      hext hpos hle15 hdec fun s hst hrip hrb hcan hmem => ?_)
  · refine X86.sepConj_mono_right _ ?_
    rw [X86.sepExists_sepConj_left]; refine X86.sepExists_elim fun rbFinal => ?_
    rw [X86.sepConj_assoc]; refine X86.pure_sepConj_elim_left fun hag => ?_
    rw [X86Regs.agreeExcept_zero_iff.mp hag]; exact X86.Entails.rfl
  · subst hrip; subst hrb
    have haddr : evalAddr s { base := some base, disp := disp } bs.length = s.readReg64 base + disp := by
      simp [evalAddr, evalEffectiveOffset, CpuState.readReg64]
    have hb0 : s.mem.read8 (s.readReg64 base + disp) = b := by
      simpa [X86Regs.ofState, X86Regs.readReg64, CpuState.readReg64] using hmem 0 (by simp)
    have hread : readOpSize s.mem .B8 (s.readReg64 base + disp) = some (b.zeroExtend 64) := by
      have hcan1 : s.mem.canRead (s.readReg64 base + disp) 1 = true := hcan
      simp [readOpSize, hcan1, hb0]
    have hev : X86.execInstPure (.alu .cmp .B8 (.mem { base := some base, disp := disp }) (.imm imm)) bs.length s =
        EvalResult.pure ((s.setRFlags (computeSub .B8 (b.zeroExtend 64) (imm &&& 0xff#64) false s.rflags.df).2).setRip
          (s.rip + BitVec.ofNat 64 bs.length)) := by
      simp [execInstPure, execInstWithSvc, evalAlu, EvalResult.pure, readOperand, readRmOperand,
        haddr, hread, opSizeMask]
    rw [hev]; exact ⟨hst, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

theorem step_test_mem8_imm {cfg : RunCfg} {pc disp imm : BitVec 64} {bs : List (BitVec 8)}
    {base : Reg64} {rb : X86Regs} {q : Dfrac} {b : BitVec 8}
    (hext : cfg.prog.externAt? pc = none) (hpos : 1 ≤ bs.length) (hle15 : bs.length ≤ 15)
    (hdec : X86.decode bs = some (.test .B8 (.mem { base := some base, disp := disp }) (.imm imm), bs.length)) :
    let v := b.zeroExtend 64 &&& (imm &&& 0xff#64)
    let rb' := { rb with rflags := (computeLogicFlags .B8 v rb.rflags.df).1 }
    X86.Reaches cfg pc
      (X86.codeAt pc bs ∗ X86.regsOwn rb ∗ X86.ptsToU8 (rb.readReg64 base + disp) q b)
      (fun pc' => ⌜pc' = pc + BitVec.ofNat 64 bs.length⌝ ∗
        (∃ₛ rbFinal : X86Regs, ⌜X86Regs.agreeExcept 0#16 { af := true } rb' rbFinal⌝ ∗ X86.regsOwn rbFinal) ∗
        X86.ptsToU8 (rb.readReg64 base + disp) q b) := by
  intro v rb'
  refine X86.Reaches.conseq (by sep_perm) (fun _ => by sep_perm)
    (X86.Reaches.step_mem_read (cfg := cfg) (pc := pc) (nextPc := pc + BitVec.ofNat 64 bs.length)
      (addr := rb.readReg64 base + disp) (bs := bs)
      (inst := .test .B8 (.mem { base := some base, disp := disp }) (.imm imm))
      (rb := rb) (rb' := rb') (q := q) (memBs := [b]) (ug := 0#16) (uf := { af := true })
      hext hpos hle15 hdec fun s hst hrip hrb hcan hmem => ?_)
  subst hrip; subst hrb
  have haddr : evalAddr s { base := some base, disp := disp } bs.length = s.readReg64 base + disp := by
    simp [evalAddr, evalEffectiveOffset, CpuState.readReg64]
  have hb0 : s.mem.read8 (s.readReg64 base + disp) = b := by
    simpa [X86Regs.ofState, X86Regs.readReg64, CpuState.readReg64] using hmem 0 (by simp)
  have hread : readOpSize s.mem .B8 (s.readReg64 base + disp) = some (b.zeroExtend 64) := by
    have hcan1 : s.mem.canRead (s.readReg64 base + disp) 1 = true := hcan
    simp [readOpSize, hcan1, hb0]
  have hev : X86.execInstPure (.test .B8 (.mem { base := some base, disp := disp }) (.imm imm)) bs.length s =
      { state := (s.setRFlags (computeLogicFlags .B8 (b.zeroExtend 64 &&& (imm &&& 0xff#64)) s.rflags.df).1).setRip
          (s.rip + BitVec.ofNat 64 bs.length)
        undefGpr := 0#16
        undefFlags := { af := true } } := by
    unfold execInstPure execInstWithSvc evalTest
    simp only [readOperand, readRmOperand, haddr, hread, opSizeMask, BitVec.and_assoc]
    have hm : (255#64 : BitVec 64) &&& 255#64 = 255#64 := by decide
    simp [hm, computeLogicFlags]
  rw [hev]; exact ⟨hst, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

/-! ### Atomic `LOCK` RMW Rules -/

theorem step_lock_add_mem64_imm {cfg : RunCfg} {pc disp v imm : BitVec 64} {bs : List (BitVec 8)}
    {base : Reg64} {rb : X86Regs}
    (hext : cfg.prog.externAt? pc = none) (hpos : 1 ≤ bs.length) (hle15 : bs.length ≤ 15)
    (hdec : X86.decode bs = some (.lockAlu .add .Q64 { base := some base, disp := disp } (.imm imm), bs.length)) :
    let pair := computeAdd .Q64 v imm false rb.rflags.df
    let rb' := { rb with rflags := pair.2 }
    X86.Reaches cfg pc
      (X86.codeAt pc bs ∗ X86.regsOwn rb ∗ X86.ptsToU64 (rb.readReg64 base + disp) .full v)
      (fun pc' => ⌜pc' = pc + BitVec.ofNat 64 bs.length⌝ ∗
        X86.regsOwn rb' ∗ X86.ptsToU64 (rb.readReg64 base + disp) .full pair.1) := by
  intro pair rb'
  refine X86.Reaches.conseq (by sep_perm) (fun _ => ?_)
    (X86.Reaches.step_mem_write_ptsTo (cfg := cfg) (pc := pc) (nextPc := pc + BitVec.ofNat 64 bs.length)
      (addr := rb.readReg64 base + disp) (bs := bs)
      (inst := .lockAlu .add .Q64 { base := some base, disp := disp } (.imm imm))
      (rb := rb) (rb' := rb') (bsOld := AsmCore.leBytes64 v) (bsNew := AsmCore.leBytes64 pair.1)
      (ug := 0#16) (uf := RFlagsMask.none) hext hpos hle15 hdec rfl fun s hst hrip hrb hcanW hcanR hmem => ?_)
  · refine X86.sepConj_mono_right _ ?_
    rw [X86.sepExists_sepConj_left]; refine X86.sepExists_elim fun rbFinal => ?_
    rw [X86.sepConj_assoc]; refine X86.pure_sepConj_elim_left fun hag => ?_
    rw [X86Regs.agreeExcept_zero_iff.mp hag]; exact X86.Entails.rfl
  · subst hrip; subst hrb
    have haddr : evalAddr s { base := some base, disp := disp } bs.length = s.readReg64 base + disp := by
      simp [evalAddr, evalEffectiveOffset, CpuState.readReg64]
    have hcanR8 : s.mem.canRead (s.readReg64 base + disp) 8 = true := hcanR
    have hcanW8 : s.mem.canWrite (s.readReg64 base + disp) 8 = true := hcanW
    have hread : readOpSize s.mem .Q64 (s.readReg64 base + disp) = some v := by
      simp [readOpSize, OpSize.bytes, hcanR8, read64_of_leBytes (addr := s.readReg64 base + disp) hmem]
    have hwr : writeOpSize s.mem .Q64 (s.readReg64 base + disp) (computeAdd .Q64 v imm false s.rflags.df).1 =
        some (s.mem.write64 (s.readReg64 base + disp) (computeAdd .Q64 v imm false s.rflags.df).1) := by
      simp [writeOpSize, OpSize.bytes, hcanW8]
    have hev : X86.execInstPure (.lockAlu .add .Q64 { base := some base, disp := disp } (.imm imm)) bs.length s =
        EvalResult.pure (((s.setMem (s.mem.write64 (s.readReg64 base + disp)
          (computeAdd .Q64 v imm false s.rflags.df).1)).setRFlags
          (computeAdd .Q64 v imm false s.rflags.df).2).setRip (s.rip + BitVec.ofNat 64 bs.length)) := by
      unfold execInstPure execInstWithSvc evalAlu
      simp [readOperand, readRmOperand, writeRmOperand, haddr, hread, opSizeMask, bv64_and_mask64,
        hwr, EvalResult.pure]
    rw [hev]
    obtain ⟨hp, ha, hr, hc⟩ := write64_mem_props s.mem (s.readReg64 base + disp)
      (computeAdd .Q64 v imm false s.rflags.df).1
    exact ⟨hst, rfl, rfl, hp, ha, hr, hc, rfl, rfl, rfl, rfl, rfl⟩

theorem step_lock_add_mem32_imm {cfg : RunCfg} {pc disp imm : BitVec 64} {v : BitVec 32}
    {bs : List (BitVec 8)} {base : Reg64} {rb : X86Regs}
    (hext : cfg.prog.externAt? pc = none) (hpos : 1 ≤ bs.length) (hle15 : bs.length ≤ 15)
    (hdec : X86.decode bs = some (.lockAlu .add .D32 { base := some base, disp := disp } (.imm imm), bs.length)) :
    let pair := computeAdd .D32 (v.zeroExtend 64) (imm &&& 0xffffffff#64) false rb.rflags.df
    let rb' := { rb with rflags := pair.2 }
    X86.Reaches cfg pc
      (X86.codeAt pc bs ∗ X86.regsOwn rb ∗ X86.ptsToU32 (rb.readReg64 base + disp) .full v)
      (fun pc' => ⌜pc' = pc + BitVec.ofNat 64 bs.length⌝ ∗
        X86.regsOwn rb' ∗ X86.ptsToU32 (rb.readReg64 base + disp) .full (pair.1.truncate 32)) := by
  intro pair rb'
  refine X86.Reaches.conseq (by sep_perm) (fun _ => ?_)
    (X86.Reaches.step_mem_write_ptsTo (cfg := cfg) (pc := pc) (nextPc := pc + BitVec.ofNat 64 bs.length)
      (addr := rb.readReg64 base + disp) (bs := bs)
      (inst := .lockAlu .add .D32 { base := some base, disp := disp } (.imm imm))
      (rb := rb) (rb' := rb') (bsOld := AsmCore.leBytes32 v) (bsNew := AsmCore.leBytes32 (pair.1.truncate 32))
      (ug := 0#16) (uf := RFlagsMask.none) hext hpos hle15 hdec rfl fun s hst hrip hrb hcanW hcanR hmem => ?_)
  · refine X86.sepConj_mono_right _ ?_
    rw [X86.sepExists_sepConj_left]; refine X86.sepExists_elim fun rbFinal => ?_
    rw [X86.sepConj_assoc]; refine X86.pure_sepConj_elim_left fun hag => ?_
    rw [X86Regs.agreeExcept_zero_iff.mp hag]; exact X86.Entails.rfl
  · subst hrip; subst hrb
    have haddr : evalAddr s { base := some base, disp := disp } bs.length = s.readReg64 base + disp := by
      simp [evalAddr, evalEffectiveOffset, CpuState.readReg64]
    have hcanR4 : s.mem.canRead (s.readReg64 base + disp) 4 = true := hcanR
    have hcanW4 : s.mem.canWrite (s.readReg64 base + disp) 4 = true := hcanW
    have hread : readOpSize s.mem .D32 (s.readReg64 base + disp) = some (v.zeroExtend 64) := by
      simp [readOpSize, OpSize.bytes, hcanR4, read32_of_leBytes (addr := s.readReg64 base + disp) hmem]
    have hwr : writeOpSize s.mem .D32 (s.readReg64 base + disp)
          (computeAdd .D32 (v.zeroExtend 64) (imm &&& 0xffffffff#64) false s.rflags.df).1 =
        some (s.mem.write32 (s.readReg64 base + disp)
          ((computeAdd .D32 (v.zeroExtend 64) (imm &&& 0xffffffff#64) false s.rflags.df).1.truncate 32)) := by
      simp [writeOpSize, OpSize.bytes, hcanW4]
    have hev : X86.execInstPure (.lockAlu .add .D32 { base := some base, disp := disp } (.imm imm)) bs.length s =
        EvalResult.pure (((s.setMem (s.mem.write32 (s.readReg64 base + disp)
          ((computeAdd .D32 (v.zeroExtend 64) (imm &&& 0xffffffff#64) false s.rflags.df).1.truncate 32))).setRFlags
          (computeAdd .D32 (v.zeroExtend 64) (imm &&& 0xffffffff#64) false s.rflags.df).2).setRip
          (s.rip + BitVec.ofNat 64 bs.length)) := by
      unfold execInstPure execInstWithSvc evalAlu
      simp [readOperand, readRmOperand, writeRmOperand, haddr, hread, opSizeMask, hwr, EvalResult.pure]
    rw [hev]
    obtain ⟨hp, ha, hr, hc⟩ := write32_mem_props s.mem (s.readReg64 base + disp)
      ((computeAdd .D32 (v.zeroExtend 64) (imm &&& 0xffffffff#64) false s.rflags.df).1.truncate 32)
    exact ⟨hst, rfl, rfl, hp, ha, hr, hc, rfl, rfl, rfl, rfl, rfl⟩

theorem step_lock_xadd_mem64_reg64 {cfg : RunCfg} {pc disp v : BitVec 64} {bs : List (BitVec 8)}
    {base src : Reg64} {rb : X86Regs}
    (hext : cfg.prog.externAt? pc = none) (hpos : 1 ≤ bs.length) (hle15 : bs.length ≤ 15)
    (hdec : X86.decode bs = some (.lockXadd .Q64 { base := some base, disp := disp } (.reg src), bs.length)) :
    let pair := computeAdd .Q64 v (rb.readReg64 src) false rb.rflags.df
    let rb' := { rb.writeReg64 src v with rflags := pair.2 }
    X86.Reaches cfg pc
      (X86.codeAt pc bs ∗ X86.regsOwn rb ∗ X86.ptsToU64 (rb.readReg64 base + disp) .full v)
      (fun pc' => ⌜pc' = pc + BitVec.ofNat 64 bs.length⌝ ∗
        X86.regsOwn rb' ∗ X86.ptsToU64 (rb.readReg64 base + disp) .full pair.1) := by
  intro pair rb'
  refine X86.Reaches.conseq (by sep_perm) (fun _ => ?_)
    (X86.Reaches.step_mem_write_ptsTo (cfg := cfg) (pc := pc) (nextPc := pc + BitVec.ofNat 64 bs.length)
      (addr := rb.readReg64 base + disp) (bs := bs)
      (inst := .lockXadd .Q64 { base := some base, disp := disp } (.reg src))
      (rb := rb) (rb' := rb') (bsOld := AsmCore.leBytes64 v) (bsNew := AsmCore.leBytes64 pair.1)
      (ug := 0#16) (uf := RFlagsMask.none) hext hpos hle15 hdec rfl fun s hst hrip hrb hcanW hcanR hmem => ?_)
  · refine X86.sepConj_mono_right _ ?_
    rw [X86.sepExists_sepConj_left]; refine X86.sepExists_elim fun rbFinal => ?_
    rw [X86.sepConj_assoc]; refine X86.pure_sepConj_elim_left fun hag => ?_
    rw [X86Regs.agreeExcept_zero_iff.mp hag]; exact X86.Entails.rfl
  · subst hrip; subst hrb
    have haddr : evalAddr s { base := some base, disp := disp } bs.length = s.readReg64 base + disp := by
      simp [evalAddr, evalEffectiveOffset, CpuState.readReg64]
    have hcanR8 : s.mem.canRead (s.readReg64 base + disp) 8 = true := hcanR
    have hcanW8 : s.mem.canWrite (s.readReg64 base + disp) 8 = true := hcanW
    have hread : readOpSize s.mem .Q64 (s.readReg64 base + disp) = some v := by
      simp [readOpSize, OpSize.bytes, hcanR8, read64_of_leBytes (addr := s.readReg64 base + disp) hmem]
    have hwr : writeOpSize s.mem .Q64 (s.readReg64 base + disp) (computeAdd .Q64 v (s.readReg64 src) false s.rflags.df).1 =
        some (s.mem.write64 (s.readReg64 base + disp) (computeAdd .Q64 v (s.readReg64 src) false s.rflags.df).1) := by
      simp [writeOpSize, OpSize.bytes, hcanW8]
    have hev : X86.execInstPure (.lockXadd .Q64 { base := some base, disp := disp } (.reg src)) bs.length s =
        EvalResult.pure ((((s.setMem (s.mem.write64 (s.readReg64 base + disp)
          (computeAdd .Q64 v (s.readReg64 src) false s.rflags.df).1)).writeReg64 src v).setRFlags
          (computeAdd .Q64 v (s.readReg64 src) false s.rflags.df).2).setRip (s.rip + BitVec.ofNat 64 bs.length)) := by
      simp [execInstPure, execInstWithSvc, evalXadd, readRmOperand, writeRmOperand,
        CpuState.readRegSize, CpuState.writeRegSize, haddr, hread, hwr]
    rw [hev]
    obtain ⟨hp, ha, hr, hc⟩ := write64_mem_props s.mem (s.readReg64 base + disp)
      (computeAdd .Q64 v (s.readReg64 src) false s.rflags.df).1
    refine ⟨hst, rfl, ?_, hp, ha, hr, hc, rfl, rfl, rfl, rfl, rfl⟩
    simp [rb', pair, EvalResult.pure, CpuState.setMem, CpuState.writeReg64, CpuState.setRFlags,
      CpuState.setRip, X86Regs.ofState, X86Regs.writeReg64, X86Regs.readReg64, CpuState.readReg64]

theorem step_lock_cmpxchg_mem64_reg64_eq {cfg : RunCfg} {pc disp v : BitVec 64} {bs : List (BitVec 8)}
    {base src : Reg64} {rb : X86Regs}
    (hext : cfg.prog.externAt? pc = none) (hpos : 1 ≤ bs.length) (hle15 : bs.length ≤ 15)
    (hdec : X86.decode bs = some (.lockCmpxchg .Q64 { base := some base, disp := disp } (.reg src), bs.length))
    (hacc : rb.readReg64 .rax = v) :
    let flags := (computeSub .Q64 v v false rb.rflags.df).2
    let rb' := { rb with rflags := flags }
    X86.Reaches cfg pc
      (X86.codeAt pc bs ∗ X86.regsOwn rb ∗ X86.ptsToU64 (rb.readReg64 base + disp) .full v)
      (fun pc' => ⌜pc' = pc + BitVec.ofNat 64 bs.length⌝ ∗
        X86.regsOwn rb' ∗ X86.ptsToU64 (rb.readReg64 base + disp) .full (rb.readReg64 src)) := by
  intro flags rb'
  refine X86.Reaches.conseq (by sep_perm) (fun _ => ?_)
    (X86.Reaches.step_mem_write_ptsTo (cfg := cfg) (pc := pc) (nextPc := pc + BitVec.ofNat 64 bs.length)
      (addr := rb.readReg64 base + disp) (bs := bs)
      (inst := .lockCmpxchg .Q64 { base := some base, disp := disp } (.reg src))
      (rb := rb) (rb' := rb') (bsOld := AsmCore.leBytes64 v) (bsNew := AsmCore.leBytes64 (rb.readReg64 src))
      (ug := 0#16) (uf := RFlagsMask.none) hext hpos hle15 hdec rfl fun s hst hrip hrb hcanW hcanR hmem => ?_)
  · refine X86.sepConj_mono_right _ ?_
    rw [X86.sepExists_sepConj_left]; refine X86.sepExists_elim fun rbFinal => ?_
    rw [X86.sepConj_assoc]; refine X86.pure_sepConj_elim_left fun hag => ?_
    rw [X86Regs.agreeExcept_zero_iff.mp hag]; exact X86.Entails.rfl
  · subst hrip; subst hrb
    have haddr : evalAddr s { base := some base, disp := disp } bs.length = s.readReg64 base + disp := by
      simp [evalAddr, evalEffectiveOffset, CpuState.readReg64]
    have hcanR8 : s.mem.canRead (s.readReg64 base + disp) 8 = true := hcanR
    have hcanW8 : s.mem.canWrite (s.readReg64 base + disp) 8 = true := hcanW
    have hread : readOpSize s.mem .Q64 (s.readReg64 base + disp) = some v := by
      simp [readOpSize, OpSize.bytes, hcanR8, read64_of_leBytes (addr := s.readReg64 base + disp) hmem]
    have hwr : writeOpSize s.mem .Q64 (s.readReg64 base + disp) (s.readReg64 src) =
        some (s.mem.write64 (s.readReg64 base + disp) (s.readReg64 src)) := by
      simp [writeOpSize, OpSize.bytes, hcanW8]
    have hzf : (computeSub .Q64 v v false s.rflags.df).2.zf = true := by
      simp [computeSub, opSizeMask]
    have hsrax : s.readReg64 .rax = v := hacc
    have hev : X86.execInstPure (.lockCmpxchg .Q64 { base := some base, disp := disp } (.reg src)) bs.length s =
        EvalResult.pure (((s.setMem (s.mem.write64 (s.readReg64 base + disp) (s.readReg64 src))).setRFlags
          (computeSub .Q64 v v false s.rflags.df).2).setRip (s.rip + BitVec.ofNat 64 bs.length)) := by
      simp [execInstPure, execInstWithSvc, evalCmpxchg, readRmOperand, writeRmOperand,
        CpuState.readRegSize, haddr, hread, hsrax, hzf, hwr]
    rw [hev]
    obtain ⟨hp, ha, hr, hc⟩ := write64_mem_props s.mem (s.readReg64 base + disp) (s.readReg64 src)
    exact ⟨hst, rfl, rfl, hp, ha, hr, hc, rfl, rfl, rfl, rfl, rfl⟩

/-! ## 5. Indirect Virtual Call/Jump Rules (`callq *disp(%base)`, `jmpq *disp(%base)`) -/

theorem step_callInd_mem64 {cfg : RunCfg} {pc disp tgt : BitVec 64} {bs : List (BitVec 8)}
    {base : Reg64} {rb : X86Regs} {q : Dfrac}
    (hext : cfg.prog.externAt? pc = none) (hpos : 1 ≤ bs.length) (hle15 : bs.length ≤ 15)
    (hdec : X86.decode bs = some (.callInd (.mem { base := some base, disp := disp }), bs.length)) :
    let nextPc := pc + BitVec.ofNat 64 bs.length
    let newRsp := rb.readReg64 .rsp - 8#64
    X86.Reaches cfg pc
      (X86.codeAt pc bs ∗ X86.regsOwn rb ∗ X86.ptsToU64 (rb.readReg64 base + disp) q tgt ∗
        X86.ptsToUninit newRsp 8)
      (fun pc' => ⌜pc' = tgt⌝ ∗ X86.regsOwn (rb.writeReg64 .rsp newRsp) ∗
        X86.ptsToU64 (rb.readReg64 base + disp) q tgt ∗ X86.ptsToU64 newRsp .full nextPc) := by
  intro nextPc newRsp
  refine X86.Reaches.conseq (by sep_perm) (fun _ => ?_)
    (X86.Reaches.step_mem_read_write_uninit (cfg := cfg) (pc := pc) (nextPc := tgt)
      (readAddr := rb.readReg64 base + disp) (writeAddr := newRsp) (bs := bs)
      (inst := .callInd (.mem { base := some base, disp := disp }))
      (rb := rb) (rb' := rb.writeReg64 .rsp newRsp) (q := q)
      (readBs := AsmCore.leBytes64 tgt) (bsNew := AsmCore.leBytes64 nextPc)
      (ug := 0#16) (uf := RFlagsMask.none) hext hpos hle15 hdec fun s hst hrip hrb hcanR hmem hcanW => ?_)
  · refine X86.sepConj_mono_right _ ?_
    rw [X86.sepExists_sepConj_left]; refine X86.sepExists_elim fun rbFinal => ?_
    rw [X86.sepConj_assoc]; refine X86.pure_sepConj_elim_left fun hag => ?_
    rw [X86Regs.agreeExcept_zero_iff.mp hag]; exact X86.Entails.rfl
  · subst hrip; subst hrb
    have haddr : evalAddr s { base := some base, disp := disp } bs.length = s.readReg64 base + disp := by
      simp [evalAddr, evalEffectiveOffset, CpuState.readReg64]
    have hcanR8 : s.mem.canRead (s.readReg64 base + disp) 8 = true := hcanR
    have hcanW8 : s.mem.canWrite (s.readReg64 .rsp - 8#64) 8 = true := hcanW
    have hread : readOpSize s.mem .Q64 (s.readReg64 base + disp) = some tgt := by
      simp [readOpSize, OpSize.bytes, hcanR8, read64_of_leBytes (addr := s.readReg64 base + disp) hmem]
    have hwr : writeOpSize s.mem .Q64 (s.readReg64 .rsp - 8#64) (s.rip + BitVec.ofNat 64 bs.length) =
        some (s.mem.write64 (s.readReg64 .rsp - 8#64) (s.rip + BitVec.ofNat 64 bs.length)) := by
      simp [writeOpSize, OpSize.bytes, hcanW8]
    have hev : X86.execInstPure (.callInd (.mem { base := some base, disp := disp })) bs.length s =
        EvalResult.pure (((s.setMem (s.mem.write64 (s.readReg64 .rsp - 8#64)
          (s.rip + BitVec.ofNat 64 bs.length))).writeReg64 .rsp (s.readReg64 .rsp - 8#64)).setRip tgt) := by
      simp [execInstPure, execInstWithSvc, readRmOperand, haddr, hread, hwr]
    rw [hev]
    obtain ⟨hp, ha, hr, hc⟩ := write64_mem_props s.mem (s.readReg64 .rsp - 8#64)
      (s.rip + BitVec.ofNat 64 bs.length)
    refine ⟨hst, rfl, ?_, hp, ha, hr, hc, rfl, rfl, rfl, rfl, rfl⟩
    simp [EvalResult.pure, CpuState.setMem, CpuState.writeReg64, CpuState.setRip,
      X86Regs.ofState, X86Regs.writeReg64, X86Regs.readReg64, CpuState.readReg64, newRsp]

theorem step_jmpInd_mem64 {cfg : RunCfg} {pc disp tgt : BitVec 64} {bs : List (BitVec 8)}
    {base : Reg64} {rb : X86Regs} {q : Dfrac}
    (hext : cfg.prog.externAt? pc = none) (hpos : 1 ≤ bs.length) (hle15 : bs.length ≤ 15)
    (hdec : X86.decode bs = some (.jmpInd (.mem { base := some base, disp := disp }), bs.length)) :
    X86.Reaches cfg pc
      (X86.codeAt pc bs ∗ X86.regsOwn rb ∗ X86.ptsToU64 (rb.readReg64 base + disp) q tgt)
      (fun pc' => ⌜pc' = tgt⌝ ∗ X86.regsOwn rb ∗ X86.ptsToU64 (rb.readReg64 base + disp) q tgt) := by
  refine X86.Reaches.conseq (by sep_perm) (fun _ => ?_)
    (X86.Reaches.step_mem_read (cfg := cfg) (pc := pc) (nextPc := tgt)
      (addr := rb.readReg64 base + disp) (bs := bs)
      (inst := .jmpInd (.mem { base := some base, disp := disp }))
      (rb := rb) (rb' := rb) (q := q) (memBs := AsmCore.leBytes64 tgt)
      (ug := 0#16) (uf := RFlagsMask.none) hext hpos hle15 hdec fun s hst hrip hrb hcan hmem => ?_)
  · refine X86.sepConj_mono_right _ ?_
    rw [X86.sepExists_sepConj_left]; refine X86.sepExists_elim fun rbFinal => ?_
    rw [X86.sepConj_assoc]; refine X86.pure_sepConj_elim_left fun hag => ?_
    rw [X86Regs.agreeExcept_zero_iff.mp hag]; exact X86.Entails.rfl
  · subst hrip; subst hrb
    have haddr : evalAddr s { base := some base, disp := disp } bs.length = s.readReg64 base + disp := by
      simp [evalAddr, evalEffectiveOffset, CpuState.readReg64]
    have hcan8 : s.mem.canRead (s.readReg64 base + disp) 8 = true := hcan
    have hread : readOpSize s.mem .Q64 (s.readReg64 base + disp) = some tgt := by
      simp [readOpSize, OpSize.bytes, hcan8, read64_of_leBytes (addr := s.readReg64 base + disp) hmem]
    have hev : X86.execInstPure (.jmpInd (.mem { base := some base, disp := disp })) bs.length s =
        EvalResult.pure (s.setRip tgt) := by
      simp [execInstPure, execInstWithSvc, readRmOperand, haddr, hread]
    rw [hev]; exact ⟨hst, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

/-! ## 6. Flag-Evaluation Lemmas (`evalCond_*`) -/

theorem evalCond_e_logic64 (v : BitVec 64) (df : Bool) :
    evalCond .e (computeLogicFlags .Q64 v df).1 = (v == 0#64) := by
  simp [evalCond, computeLogicFlags, opSizeMask, bv64_and_mask64]

theorem evalCond_ne_logic64 (v : BitVec 64) (df : Bool) :
    evalCond .ne (computeLogicFlags .Q64 v df).1 = (v != 0#64) := by
  simp [evalCond, bne, computeLogicFlags, opSizeMask, bv64_and_mask64]

theorem evalCond_e_logic8 (v : BitVec 8) (df : Bool) :
    evalCond .e (computeLogicFlags .B8 (v.zeroExtend 64) df).1 = (v == 0#8) := by
  simp only [evalCond, computeLogicFlags, opSizeMask, bv8_zeroExtend_and_mask8]
  by_cases hv : v = 0#8
  · subst hv; decide
  · have hne : v.zeroExtend 64 ≠ 0#64 := fun h => hv (by
      have := congrArg (BitVec.truncate 8) h; simpa using this)
    rw [beq_false_of_ne hne, beq_false_of_ne hv]

theorem evalCond_ne_logic8 (v : BitVec 8) (df : Bool) :
    evalCond .ne (computeLogicFlags .B8 (v.zeroExtend 64) df).1 = (v != 0#8) := by
  have h := evalCond_e_logic8 v df
  simp only [evalCond, bne] at h ⊢; rw [h]

theorem evalCond_e_sub64 (a b : BitVec 64) (df : Bool) :
    evalCond .e (computeSub .Q64 a b false df).2 = (a == b) := by
  simp only [evalCond, computeSub, opSizeMask, bv64_and_mask64, Bool.false_eq_true, ↓reduceIte]
  by_cases h : a = b
  · subst h; simp
  · have hne : a - b - 0#64 ≠ 0#64 := by bv_omega
    rw [beq_false_of_ne hne, beq_false_of_ne h]

theorem evalCond_ne_sub64 (a b : BitVec 64) (df : Bool) :
    evalCond .ne (computeSub .Q64 a b false df).2 = (a != b) := by
  have h := evalCond_e_sub64 a b df
  simp only [evalCond, bne] at h ⊢; rw [h]

theorem evalCond_ae_sub64 (a b : BitVec 64) (df : Bool) :
    evalCond .ae (computeSub .Q64 a b false df).2 = decide (b.toNat ≤ a.toNat) := by
  simp only [evalCond, computeSub, opSizeMask, bv64_and_mask64, Bool.false_eq_true, ↓reduceIte,
    Nat.add_zero]
  by_cases h : b.toNat ≤ a.toNat <;> simp [h] <;> omega

theorem evalCond_b_sub64 (a b : BitVec 64) (df : Bool) :
    evalCond .b (computeSub .Q64 a b false df).2 = decide (a.toNat < b.toNat) := by
  simp only [evalCond, computeSub, opSizeMask, bv64_and_mask64, Bool.false_eq_true, ↓reduceIte,
    Nat.add_zero]

theorem evalCond_be_sub64 (a b : BitVec 64) (df : Bool) :
    evalCond .be (computeSub .Q64 a b false df).2 = decide (a.toNat ≤ b.toNat) := by
  have hcf := evalCond_b_sub64 a b df
  have hzf := evalCond_e_sub64 a b df
  simp only [evalCond] at hcf hzf ⊢
  rw [hcf, hzf]
  by_cases hlt : a.toNat < b.toNat
  · simp [hlt, Nat.le_of_lt hlt]
  · by_cases heq : a = b
    · subst heq; simp
    · have hne : a.toNat ≠ b.toNat := fun h => heq (BitVec.eq_of_toNat_eq h)
      simp [hlt, heq, show ¬ a.toNat ≤ b.toNat by omega]

theorem evalCond_e_sub8 (a b : BitVec 8) (df : Bool) :
    evalCond .e (computeSub .B8 (a.zeroExtend 64) (b.zeroExtend 64) false df).2 = (a == b) := by
  simp only [evalCond, computeSub, opSizeMask, bv8_zeroExtend_and_mask8, Bool.false_eq_true, ↓reduceIte]
  by_cases h : a = b
  · subst h; simp
  · have hne : (a.zeroExtend 64 - b.zeroExtend 64 - 0#64) &&& 0xff#64 ≠ 0#64 := by
      intro h0
      apply h
      have h1 : ((a.zeroExtend 64 - b.zeroExtend 64 - 0#64) &&& 0xff#64).toNat = 0 := by
        rw [h0]; rfl
      have hmod : (a.zeroExtend 64 - b.zeroExtend 64 - 0#64).toNat % 256 = 0 := by
        have hm : (0xff#64 : BitVec 64) = BitVec.ofNat 64 (2 ^ 8 - 1) := rfl
        rw [hm, BitVec.toNat_and, BitVec.toNat_ofNat] at h1
        have h255 : (2 ^ 8 - 1) % 2 ^ 64 = 2 ^ 8 - 1 := by decide
        rw [h255, Nat.and_two_pow_sub_one_eq_mod] at h1; exact h1
      have h864 : 2 ^ 8 < 2 ^ 64 := by decide
      have ha : (a.zeroExtend 64).toNat = a.toNat := by
        simp [BitVec.zeroExtend, BitVec.toNat_setWidth, Nat.mod_eq_of_lt (Nat.lt_trans a.isLt h864)]
      have hb : (b.zeroExtend 64).toNat = b.toNat := by
        simp [BitVec.zeroExtend, BitVec.toNat_setWidth, Nat.mod_eq_of_lt (Nat.lt_trans b.isLt h864)]
      rw [BitVec.sub_zero, BitVec.toNat_sub, ha, hb] at hmod
      have haLt := a.isLt; have hbLt := b.isLt
      exact BitVec.eq_of_toNat_eq (by omega)
    rw [beq_false_of_ne hne, beq_false_of_ne h]

theorem evalCond_ne_sub8 (a b : BitVec 8) (df : Bool) :
    evalCond .ne (computeSub .B8 (a.zeroExtend 64) (b.zeroExtend 64) false df).2 = (a != b) := by
  have h := evalCond_e_sub8 a b df
  simp only [evalCond, bne] at h ⊢; rw [h]

theorem evalCond_e_add64 (a b : BitVec 64) (df : Bool) :
    evalCond .e (computeAdd .Q64 a b false df).2 = (a + b == 0#64) := by
  simp only [evalCond, computeAdd, opSizeMask, bv64_and_mask64, Bool.false_eq_true, ↓reduceIte,
    Nat.add_zero]
  rw [show BitVec.ofNat 64 (a.toNat + b.toNat) = a + b from
    BitVec.eq_of_toNat_eq (by simp [BitVec.toNat_add])]

theorem evalCond_ne_add64 (a b : BitVec 64) (df : Bool) :
    evalCond .ne (computeAdd .Q64 a b false df).2 = (a + b != 0#64) := by
  have h := evalCond_e_add64 a b df
  simp only [evalCond, bne] at h ⊢; rw [h]

/-! ## 7. `R_X86_64_32` / `R_X86_64_32S` Relocation Extractors -/

private theorem matchVerbatimGap_drop {n : Nat} {a s a' s' : List (BitVec 8)}
    (h : matchVerbatimGap n a s = some (a', s')) :
    a' = a.drop n ∧ s' = s.drop n := by
  induction n generalizing a s with
  | zero => simp [matchVerbatimGap] at h; exact ⟨h.1.symm, h.2.symm⟩
  | succ k ih =>
    cases a with
    | nil => simp [matchVerbatimGap] at h
    | cons _ _ =>
      cases s with
      | nil => simp [matchVerbatimGap] at h
      | cons _ _ =>
        simp only [matchVerbatimGap] at h
        split at h
        · exact ih h
        · cases h

private theorem zeroExtend64_relocWord32_abs32 {pc target : BitVec 64} {addend : Int}
    (hrange : X86.Obj.relocInRange .abs32 pc target addend = true) :
    (X86.Obj.relocWord32 .abs32 pc target addend).zeroExtend 64 =
      target + BitVec.ofInt 64 addend := by
  simp only [X86.Obj.relocInRange, X86.Obj.inUnsigned32Range, Bool.and_eq_true,
    decide_eq_true_eq] at hrange
  obtain ⟨hlo, hhi⟩ := hrange
  have ht := target.isLt
  have hlt : (target.toNat + (addend % (2 ^ 64 : Int)).toNat) % 2 ^ 64 < 2 ^ 32 := by omega
  apply BitVec.eq_of_toNat_eq
  simp only [X86.Obj.relocWord32, BitVec.zeroExtend, BitVec.toNat_setWidth,
    BitVec.toNat_add, BitVec.toNat_ofInt]
  omega

private theorem codeAtomRealizesBytes_abs32_kind {pl : LinkPlacement} {base : BitVec 64}
    {pos : Nat} {a s : List (BitVec 8)} {rs : List RelocSite} {k : X86.Obj.RelocKind}
    (hk : k = .abs32 ∨ k = .abs32s)
    (h : codeAtomRealizesBytes pl base pos a s rs = true)
    (hsimple : ∀ r' ∈ rs, r'.kind.isGotPcRel = false ∧ r'.kind ≠ .tlsgd ∧ r'.kind ≠ .tlsld)
    {r : RelocSite} (hr : r ∈ rs) (hkind : r.kind = k) :
    pos ≤ r.offset ∧
    X86.Obj.relocInRange k (base + BitVec.ofNat 64 r.offset)
      (pl.codeTargetBase r.target) r.addend = true ∧
    (s.drop (r.offset - pos)).take 4 =
      X86.Obj.leBytes32 (X86.Obj.relocWord32 k (base + BitVec.ofNat 64 r.offset)
        (pl.codeTargetBase r.target) r.addend) := by
  induction rs generalizing pos a s with
  | nil => cases hr
  | cons r0 rs ih =>
    have hs0 := hsimple r0 (List.mem_cons_self ..)
    have hnotg : r0.kind.isGotPcRel = false := hs0.1
    have hnotgd : (r0.kind == .tlsgd) = false := beq_false_of_ne hs0.2.1
    have hnotld : (r0.kind == .tlsld) = false := beq_false_of_ne hs0.2.2
    unfold codeAtomRealizesBytes at h
    simp only [hnotg, hnotgd, hnotld, Bool.false_eq_true, ↓reduceIte] at h
    split at h
    · rename_i hpos
      have hposLe : pos ≤ r0.offset := of_decide_eq_true hpos
      cases hgap : matchVerbatimGap (r0.offset - pos) a s with
      | none => simp [hgap] at h
      | some p =>
        rcases p with ⟨a1, s1⟩
        have hdrop := matchVerbatimGap_drop hgap
        simp only [hgap] at h
        split at h
        · simp only [Bool.and_eq_true] at h
          rcases h with ⟨⟨hrange, hmatch⟩, hrest⟩
          rcases List.mem_cons.mp hr with rfl | hmem
          · refine ⟨hposLe, ?_, ?_⟩
            · rw [← hkind]; exact hrange
            · rw [← hdrop.2]
              have hpatch := beq_iff_eq.mp hmatch
              rcases hk with rfl | rfl <;>
                simpa [hkind, relocWidth, patchCodeRelocBytes, X86.Obj.RelocKind.patchBytes,
                  X86.Obj.relocPatchBytes] using hpatch
          · have hih := ih hrest (fun r' hr' => hsimple r' (List.mem_cons_of_mem _ hr')) hmem
            have hpos' : pos ≤ r.offset := by omega
            have hsub : r.offset - pos = (r0.offset - pos) + relocWidth r0.kind +
                (r.offset - (r0.offset + relocWidth r0.kind)) := by omega
            refine ⟨hpos', hih.2.1, ?_⟩
            rw [hsub, ← List.drop_drop, ← List.drop_drop, ← hdrop.2]
            exact hih.2.2
        · exact absurd h (by decide)
    · exact absurd h (by decide)

theorem extract_abs32_5 {atom : CodeAtom} {pl : LinkPlacement} {slice : List (BitVec 8)}
    (hreal : codeAtomRealizesSlice atom pl slice = true)
    (hsimple : ∀ r' ∈ atom.relocs, r'.kind.isGotPcRel = false ∧ r'.kind ≠ .tlsgd ∧ r'.kind ≠ .tlsld)
    {off : Nat} {op : BitVec 8} {r : RelocSite}
    (hnoOp : sliceHasNoReloc atom.relocs off 1 = true) (hbyteOp : (atom.bytes.drop off).take 1 = [op])
    (hoff : off + 5 ≤ atom.bytes.length)
    (hr : r ∈ atom.relocs) (hroff : r.offset = off + 1) (hrkind : r.kind = .abs32) :
    ∃ b0 b1 b2 b3 : BitVec 8,
      (X86.codeAt (pl.atomAddr atom.id) slice ⊢
        X86.codeAt (pl.atomAddr atom.id + BitVec.ofNat 64 off) [op, b0, b1, b2, b3]) ∧
      (X86.Obj.word32OfBytesLE [b0, b1, b2, b3] 0).zeroExtend 64 =
        pl.codeTargetBase r.target + BitVec.ofInt 64 r.addend := by
  have hb := codeAtomRealizesSlice_bounds hreal
  have hlen : slice.length = atom.bytes.length := hb.1
  have h264 : slice.length ≤ 2 ^ 64 := by have := hb.2.2; omega
  have hOpSlice : (slice.drop off).take 1 = [op] := by
    rw [codeAtomRealizesSlice_slice_eq hreal (sliceHasNoReloc_sound hnoOp), hbyteOp]
  unfold codeAtomRealizesSlice at hreal; simp only [Bool.and_eq_true] at hreal
  obtain ⟨_, hrange, htake4⟩ := codeAtomRealizesBytes_abs32_kind (Or.inl rfl) hreal.2
    (fun r' hr' => hsimple r' ((ProofLib.X86.Lowering.mem_sortRelocsByOffset_iff atom.relocs r').mp hr'))
    ((ProofLib.X86.Lowering.mem_sortRelocsByOffset_iff atom.relocs _).mpr hr) hrkind
  rw [hroff] at hrange htake4; simp only [Nat.sub_zero] at htake4
  have hlen4 : ((slice.drop (off + 1)).take 4).length = 4 := by rw [htake4]; rfl
  rcases ht : (slice.drop (off + 1)).take 4 with _ | ⟨b0, _ | ⟨b1, _ | ⟨b2, _ | ⟨b3, rest⟩⟩⟩⟩
  · simp [ht] at hlen4
  · simp [ht] at hlen4
  · simp [ht] at hlen4
  · simp [ht] at hlen4
  · cases rest with
    | cons _ _ => simp [ht] at hlen4
    | nil =>
      have hw : X86.Obj.word32OfBytesLE [b0, b1, b2, b3] 0 =
          X86.Obj.relocWord32 .abs32 (pl.atomAddr atom.id + BitVec.ofNat 64 (off + 1))
            (pl.codeTargetBase r.target) r.addend := by
        rw [← ht, htake4]; exact ProofLib.X86.Lowering.word32OfBytesLE_leBytes32 _
      have htake5 : (slice.drop off).take 5 = [op, b0, b1, b2, b3] := by
        rw [show (5 : Nat) = 1 + 4 from rfl, List.take_add, List.drop_drop, hOpSlice, ht]; rfl
      refine ⟨b0, b1, b2, b3, codeAt_subslice_eq (by omega) h264 htake5, ?_⟩
      rw [hw]; exact zeroExtend64_relocWord32_abs32 hrange

theorem extract_abs32s_mov_mem64_rdi {atom : CodeAtom} {pl : LinkPlacement} {slice : List (BitVec 8)}
    (hreal : codeAtomRealizesSlice atom pl slice = true)
    (hsimple : ∀ r' ∈ atom.relocs, r'.kind.isGotPcRel = false ∧ r'.kind ≠ .tlsgd ∧ r'.kind ≠ .tlsld)
    {off : Nat} {r : RelocSite}
    (hnoPfx : sliceHasNoReloc atom.relocs off 3 = true)
    (hbytePfx : (atom.bytes.drop off).take 3 = [0x48#8, 0xc7#8, 0x07#8])
    (hoff : off + 7 ≤ atom.bytes.length)
    (hr : r ∈ atom.relocs) (hroff : r.offset = off + 3) (hrkind : r.kind = .abs32s) :
    ∃ b0 b1 b2 b3 : BitVec 8,
      (X86.codeAt (pl.atomAddr atom.id) slice ⊢
        X86.codeAt (pl.atomAddr atom.id + BitVec.ofNat 64 off) [0x48#8, 0xc7#8, 0x07#8, b0, b1, b2, b3]) ∧
      (X86.Obj.word32OfBytesLE [b0, b1, b2, b3] 0).signExtend 64 =
        pl.codeTargetBase r.target + BitVec.ofInt 64 r.addend := by
  have hb := codeAtomRealizesSlice_bounds hreal
  have hlen : slice.length = atom.bytes.length := hb.1
  have h264 : slice.length ≤ 2 ^ 64 := by have := hb.2.2; omega
  have hPfxSlice : (slice.drop off).take 3 = [0x48#8, 0xc7#8, 0x07#8] := by
    rw [codeAtomRealizesSlice_slice_eq hreal (sliceHasNoReloc_sound hnoPfx), hbytePfx]
  unfold codeAtomRealizesSlice at hreal; simp only [Bool.and_eq_true] at hreal
  obtain ⟨_, hrange, htake4⟩ := codeAtomRealizesBytes_abs32_kind (Or.inr rfl) hreal.2
    (fun r' hr' => hsimple r' ((ProofLib.X86.Lowering.mem_sortRelocsByOffset_iff atom.relocs r').mp hr'))
    ((ProofLib.X86.Lowering.mem_sortRelocsByOffset_iff atom.relocs _).mpr hr) hrkind
  rw [hroff] at hrange htake4; simp only [Nat.sub_zero] at htake4
  have hlen4 : ((slice.drop (off + 3)).take 4).length = 4 := by rw [htake4]; rfl
  rcases ht : (slice.drop (off + 3)).take 4 with _ | ⟨b0, _ | ⟨b1, _ | ⟨b2, _ | ⟨b3, rest⟩⟩⟩⟩
  · simp [ht] at hlen4
  · simp [ht] at hlen4
  · simp [ht] at hlen4
  · simp [ht] at hlen4
  · cases rest with
    | cons _ _ => simp [ht] at hlen4
    | nil =>
      have hw : X86.Obj.word32OfBytesLE [b0, b1, b2, b3] 0 =
          X86.Obj.relocWord32 .abs32s (pl.atomAddr atom.id + BitVec.ofNat 64 (off + 3))
            (pl.codeTargetBase r.target) r.addend := by
        rw [← ht, htake4]; exact ProofLib.X86.Lowering.word32OfBytesLE_leBytes32 _
      have htake7 : (slice.drop off).take 7 = [0x48#8, 0xc7#8, 0x07#8, b0, b1, b2, b3] := by
        rw [show (7 : Nat) = 3 + 4 from rfl, List.take_add, List.drop_drop, hPfxSlice, ht]; rfl
      refine ⟨b0, b1, b2, b3, codeAt_subslice_eq (by omega) h264 htake7, ?_⟩
      rw [hw]; exact signExtend64_relocWord32_abs32s hrange

theorem decode_mov_mem64_rdi_imm32s (b0 b1 b2 b3 : BitVec 8) :
    X86.decode [0x48#8, 0xc7#8, 0x07#8, b0, b1, b2, b3] =
      some (.mov .Q64 (.mem { base := some .rdi, disp := 0#64 })
        (.imm ((X86.Obj.word32OfBytesLE [b0, b1, b2, b3] 0).signExtend 64)), 7) := by
  have hw : b3 ++ b2 ++ b1 ++ b0 = X86.Obj.word32OfBytesLE [b0, b1, b2, b3] 0 := by
    unfold X86.Obj.word32OfBytesLE
    simp only [List.getD, List.getElem?_cons_zero, List.getElem?_cons_succ, Option.getD_some]
  rw [← hw]; rfl

theorem decode_mov_edi_imm32 (b0 b1 b2 b3 : BitVec 8) :
    X86.decode [0xbf#8, b0, b1, b2, b3] =
      some (.mov .D32 (.reg .rdi) (.imm ((X86.Obj.word32OfBytesLE [b0, b1, b2, b3] 0).zeroExtend 64)), 5) := by
  have hw : b3 ++ b2 ++ b1 ++ b0 = X86.Obj.word32OfBytesLE [b0, b1, b2, b3] 0 := by
    unfold X86.Obj.word32OfBytesLE
    simp only [List.getD, List.getElem?_cons_zero, List.getElem?_cons_succ, Option.getD_some]
  rw [← hw]; rfl

end VerifiedLibraries.LibcxxX86.Helpers

end
