/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import Specs.Dsl.Ct
public import ProofLib.Arm64.Effects.Hoare
public import ProofLib.Arm64.Effects.ABI
public import ProofLib.Arm64.Logic.DslBridge
public import ProofLib.Arm64.Logic.DslSymbolLookup
public import ProofLib.Core.SyscallArch
import ProofLib.Arm64.Sep.Tactics
import ProofLib.Core.LinuxMemHelpers
import ProofLib.Arm64.Core.Model

/-!
# Strict Constant-Time Subroutine Adequacy Bridge (`ProofLib.Effects.SubroutineCt`)

- **Layer / Role**: Opt-in untrusted verification infrastructure (`ProofLib:Effects`, `Role::Proof`).
- **Purpose**: Bridges `ProofLib.Effects` (`ReachesEff` / `ReachesEffAt` / `FnSpecEffAt`)
  and `ProofLib.Logic.DslBridge` into `Specs.Dsl.Ct` (`subroutine_ct_with`, `ComputesCT`,
  `FnEncoding.TotalOnSecrets`, and `ElfLib.{uniqueSubroutineCt,computesCt,rustComputesCt}`) across
  all three `LeakageModel`s (`.armFeatDit`, `.armFeatDitPlusFmov`, `.classicCt`),
  `EnvModel.ofProgram prog` (including `EnvModel.noSyscalls`), `EnvModel.linuxAlloc`, and
  `EnvModel.linuxAllocRand`:
  1. **Architectural preservation & `ExitEnv` helpers**: `isStxrInstr`, `isMsrDitInstr`,
     `isFpsrWriteInstr`, `step_exclFails_eq`, `exclFails_of_noStxr_trace`, `step_dit_eq`,
     `step_fpsr_eq`, `fpsr_of_noFpsr_trace`, `step_pureMem_keepsFrozen`,
     `tpidr_preserved_via_frame`, non-DIT / arbitrary-DIT `ProofLib.Effects` steppers, and
     `step_sys_mmap_zero_einval_ct`.
  2. **Exact trace homomorphisms & `EnvModel` lifters**: `noSvcEffects`, `allocOnlySvcEffects`,
     `stripNonDitAfter`, `PureMemEnvRefines` (`pureMemEnvRefines_ofProgram`,
     `pureMemEnvRefines_linuxAlloc_noSvc`, `pureMemEnvRefines_linuxAllocRand_noSvc`),
     `stepReachesTrace_pureMem_to_modelStepReaches_ofProgram`, and
     `stepReachesTrace_pureMem_to_modelStepReaches_linuxAlloc`.
  3. **Top-level adequacy bridges**: `CtReachesStep`, `subroutine_ct_with_of_reachesEff_{dit,fmov,classicCt}`,
     `subroutine_ct_with_of_reachesEff_dit_linuxAlloc`, `subroutine_ct_with_of_fnSpecEffAt_dit`,
     `computesCt_of_reachesEff_{dit,fmov,classicCt}`, `computesCt_of_reachesEff_dit_linuxAlloc`,
     and `ElfLib` wrappers combining fast symbol lookup and `entryInRx_of_fastHasRxSegment`.
  4. **`FnEncoding.TotalOnSecrets` automation**: metadata-preserving `patchRwBytesOnly` /
     `patchRwBytesOnlyList` (preserving `LinuxVmPub` identically), pigeonhole
     `exists_validMmapAddr_avoiding_ranges`, and `totalOnSecrets_of_patchRw`.

- **Scope & Assumptions**:
  - `EnvModel.linuxAlloc` via `ReachesEff` covers **deterministic allocator syscall outcomes**
    (non-allocating runs, `SYS_brk` queries and deterministic same-page / exclusive-growth paths,
    `MAP_FIXED` `SYS_mmap`, and zero-length / `-EINVAL` error paths over `Syscall.alloc`).
    Because `ReachesEff` quantifies universally over `Step Program.pureMem`, non-`MAP_FIXED`
    anonymous `SYS_mmap` (and moving `SYS_mremap`) records the nondeterministically chosen address
    in `.svcObs` and uses `ProofLib.Effects.SubroutineCtAlloc`.
  - `ExitEnv` `exclFails` and `fpsr` preservation across the bridge require no `STXR`/`STLXR`
    (`isStxrInstr inst = false`) and no `FPSR`-modifying instructions
    (`isFpsrWriteInstr inst = false`) along the executed trace.
-/

set_option autoImplicit false

namespace AtomSep.Effects

open Arm64 Arm64.Process AtomSep AtomSep.DslBridge Specs.Dsl
open scoped Specs.Dsl

/-! ## 1. Architectural Preservation, `ExitEnv` Helpers, & Non-DIT Steppers -/

public section

/-- True when `inst` is a store-exclusive instruction (`STXR*` / `STLXR*` / `STXP*` / `STLXP*`),
    the only AArch64 instructions that consume from `State.exclFails`. -/
@[expose] def isStxrInstr : Instr → Bool
  | .stxr .. | .stxp .. => true
  | _ => false

/-- True when an `SveInstr` may modify `State.fpsr` (Group F FP arithmetic, conversions,
    comparisons, and horizontal reductions). -/
@[expose] def isFpsrWriteSveInstr : SveInstr → Bool
  | .fpBinUnpred .. | .fpBinPred .. | .fpBinImmPred .. | .fpUnaryPred ..
  | .fpMlaPred .. | .fpMlaIdx .. | .fpCmpVec .. | .fpCmpZero .. | .fpReduce .. => true
  | _ => false

/-- True when a `SimdElemInstr` may modify `State.fpsr` (FP by-element or saturating integer
    by-element instructions). -/
@[expose] def isFpsrWriteSimdElemInstr : SimdElemInstr → Bool
  | .fp .. => true
  | .dot .. => false
  | .int _ _ .mul .. | .int _ _ .mla .. | .int _ _ .mls ..
  | .int _ _ (.mlal _) .. | .int _ _ (.mlsl _) .. | .int _ _ (.mull _) .. => false
  | .int _ _ .sqdmulh .. | .int _ _ .sqrdmulh .. | .int _ _ .sqrdmlah ..
  | .int _ _ .sqrdmlsh .. | .int _ _ .sqdmull .. | .int _ _ .sqdmlal ..
  | .int _ _ .sqdmlsl .. => true

/-- True when a `SimdScalarInstr` may modify `State.fpsr` (scalar FP or saturating integer
    AdvSIMD instructions). -/
@[expose] def isFpsrWriteSimdScalarInstr : SimdScalarInstr → Bool
  | .shiftImm u _ _ opcode _ _ =>
    (u && opcode == 0b01100#5) || opcode == 0b01110#5 ||
    (u && (opcode == 0b10000#5 || opcode == 0b10001#5)) ||
    opcode == 0b10010#5 || opcode == 0b10011#5 ||
    opcode == 0b11100#5 || opcode == 0b11111#5
  | .threeSame u _ _ opcode _ _ =>
    opcode == 0b00001#5 || opcode == 0b00101#5 || opcode == 0b01001#5 ||
    opcode == 0b01011#5 || opcode == 0b10110#5 ||
    (!u && (opcode == 0b11011#5 || opcode == 0b11100#5 || opcode == 0b11111#5)) ||
    (u && (opcode == 0b11100#5 || opcode == 0b11101#5))
  | .threeDiff .. => true
  | .twoRegMisc u _ opcode _ _ =>
    opcode == 0b00011#5 || opcode == 0b00111#5 || (u && opcode == 0b10010#5) ||
    opcode == 0b10100#5 || (u && opcode == 0b10110#5) ||
    opcode == 0b11010#5 || opcode == 0b11011#5 || opcode == 0b11100#5 || opcode == 0b11101#5 ||
    opcode == 0b01100#5 || opcode == 0b01101#5 ||
    (!u && (opcode == 0b01110#5 || opcode == 0b11111#5))
  | .pairwise .. => true

/-- True when `inst` may modify `State.fpsr` (`MSR FPSR`, FP arithmetic/comparison/conversion
    instructions, or saturating AdvSIMD instructions). Returns `false` for integer, memory,
    branch, bitwise `FMOV (general)`, non-saturating AdvSIMD, crypto, and non-FP SVE
    instructions. -/
@[expose] def isFpsrWriteInstr : Instr → Bool
  | .sysReg false 0x5a21#15 _ => true
  | .fmovGprVec _ _ _ opcode _ _ => opcode != 0b110#3 && opcode != 0b111#3
  | .simdImmShift _ op immh _ opc _ _ =>
    immh != 0#4 &&
    ((op && opc == 0b01100#5) || opc == 0b01110#5 ||
     (op && (opc == 0b10000#5 || opc == 0b10001#5)) ||
     opc == 0b10010#5 || opc == 0b10011#5)
  | .simdThreeSame _ _ _ _ opcode _ _ =>
    opcode == 0b00001#5 || opcode == 0b00101#5 || opcode == 0b01001#5 ||
    opcode == 0b01011#5 || opcode == 0b10110#5
  | .simdTwoRegMisc _ u _ opcode _ _ =>
    opcode == 0b00011#5 || opcode == 0b00111#5 || (u && opcode == 0b10010#5) || opcode == 0b10100#5
  | .fpDataProc1 .. | .fpDataProc2 .. | .fpCompare .. | .fpCondCompare ..
  | .fpDataProc3 .. | .fpFixedConv ..
  | .simdFabdScalar .. | .simdIntToFpScalar .. | .simdFpToIntScalar ..
  | .simdFmulElem2s .. | .simdFaddpScalar .. => true
  | .simdElem op => isFpsrWriteSimdElemInstr op
  | .simdScalar op => isFpsrWriteSimdScalarInstr op
  | .sve op => isFpsrWriteSveInstr op
  | _ => false

/-- True when `inst` may modify `PSTATE.DIT` (`MSR DIT, #imm4` or `MSR DIT, Xt`). -/
@[expose] def isMsrDitInstr : Instr → Bool
  | .msrDitImm _ => true
  | .sysReg false 0x5a15#15 _ => true
  | _ => false

/-- True when memory `m` has all 4 bytes of `[pc, pc + 4)` mapped `Perm.rx` (frozen executable). -/
@[expose] def isRxWord (m : Memory) (pc : BitVec 64) : Bool :=
  m.allPerm (· == some Perm.rx) pc 4

/-- Static instruction fetch from `m` at `pc` (matching `CpuProgram.fetchMem`, which ignores the
    program hook). -/
@[expose] def fetchMemStatic (m : Memory) (pc : BitVec 64) : Option Instr :=
  Program.pureMem.fetchMem m pc

/-- True when `inst` is one of the six bitwise GPR↔SIMD `FMOV (general)` encodings (not an
    FP↔integer conversion). -/
@[expose] def isBitwiseFmovInstr : Instr → Bool
  | .fmovGprVec sf ftype rmode opcode _ _ => fmovGprVecIsBitwise sf ftype rmode opcode
  | _ => false

/-- True when the instruction decoded statically from `m` at `pc` is one of the six bitwise
    GPR↔SIMD `FMOV (general)` encodings (independent of `icache`). -/
@[expose] def isBitwiseFmovStatic (m : Memory) (pc : BitVec 64) : Bool :=
  (fetchMemStatic m pc).elim false isBitwiseFmovInstr

end

private theorem allPerm_imp {m : Memory} {p q : Option Perm → Bool} {addr : BitVec 64}
    (himp : ∀ o, p o = true → q o = true) :
    ∀ n, m.allPerm p addr n = true → m.allPerm q addr n = true
  | 0, _ => rfl
  | n + 1, h => by
    simp only [Mem.allPerm, Bool.and_eq_true] at h ⊢
    exact ⟨himp _ h.1, allPerm_imp himp n h.2⟩

private theorem allPerm_at {m : Memory} {p : Option Perm → Bool} {addr : BitVec 64} :
    ∀ n i, i < n → m.allPerm p addr n = true → p (m.perm (addr + BitVec.ofNat 64 i)) = true
  | 0, _, hi, _ => absurd hi (Nat.not_lt_zero _)
  | n + 1, 0, _, h => by
    simp only [Mem.allPerm, Bool.and_eq_true] at h
    simpa using h.1
  | n + 1, i + 1, hi, h => by
    simp only [Mem.allPerm, Bool.and_eq_true] at h
    have ih := allPerm_at n i (by omega) h.2
    have hadd : (addr + 1#64) + BitVec.ofNat 64 i = addr + BitVec.ofNat 64 (i + 1) := by
      rw [BitVec.add_assoc]; congr 1
      rw [BitVec.add_comm]; exact (BitVec.ofNat_add i 1).symm
    rwa [hadd] at ih

private theorem eq_true_of_not_bang {b : Bool} (h : ¬(!b) = true) : b = true := by
  cases b <;> simp at h ⊢

private theorem canWrite_split {m : Memory} {addr : BitVec 64} (n1 n2 : Nat) :
    m.canWrite addr (n1 + n2) = (m.canWrite addr n1 && m.canWrite (addr + BitVec.ofNat 64 n1) n2) := by
  induction n1 generalizing addr with
  | zero => simp [Mem.canWrite, Mem.allPerm]
  | succ n1 ih =>
    rw [Nat.succ_add]
    have hL : m.canWrite addr (n1 + n2).succ =
        (((m.perm addr).w && !(m.perm addr).x) && m.canWrite (addr + 1#64) (n1 + n2)) := rfl
    have hR : m.canWrite addr (n1 + 1) =
        (((m.perm addr).w && !(m.perm addr).x) && m.canWrite (addr + 1#64) n1) := rfl
    rw [hL, hR, ih (addr := addr + 1#64), ← Bool.and_assoc]
    congr 2
    rw [BitVec.add_assoc]; congr 1
    rw [BitVec.add_comm]; exact (BitVec.ofNat_add n1 1).symm

private theorem write8_keepsFrozen_of_canWrite1 {m : Memory} {addr : BitVec 64} (v : BitVec 8)
    (hcw : m.canWrite addr 1 = true) : KeepsFrozen m (m.write8 addr v) := by
  have hp : (m.perm addr).w = true ∧ (m.perm addr).x = false := by
    simp only [Mem.canWrite, Mem.allPerm, Bool.and_true, Bool.and_eq_true, Bool.not_eq_true'] at hcw
    exact hcw
  have hnf : (m.perm addr).frozen = false := by
    cases h : m.perm addr with
    | none => rfl
    | some q =>
      rw [h] at hp
      simp [Option.frozen, Perm.frozen, hp.1]
  exact AtomSep.LinuxMem.write8_keepsFrozen v hnf

private theorem write8_perm_eq (m : Memory) (addr : BitVec 64) (v : BitVec 8) (a : BitVec 64) :
    (m.write8 addr v).perm a = m.perm a :=
  AtomSep.LinuxMem.write8_perm m addr v a

private theorem canWrite_congr_perm {m1 m2 : Memory} (hp : ∀ a, m1.perm a = m2.perm a)
    (addr : BitVec 64) : ∀ n, m1.canWrite addr n = m2.canWrite addr n
  | 0 => rfl
  | n + 1 => by
    simp only [Mem.canWrite, Mem.allPerm, hp addr]
    congr 1
    exact canWrite_congr_perm hp (addr + 1#64) n

private theorem write16_perm_eq (m : Memory) (addr : BitVec 64) (v : BitVec 16) (a : BitVec 64) :
    (m.write16 addr v).perm a = m.perm a := by
  simp [Mem.write16]

private theorem write32_perm_eq (m : Memory) (addr : BitVec 64) (v : BitVec 32) (a : BitVec 64) :
    (m.write32 addr v).perm a = m.perm a := by
  simp [Mem.write32]

private theorem write64_perm_eq (m : Memory) (addr : BitVec 64) (v : BitVec 64) (a : BitVec 64) :
    (m.write64 addr v).perm a = m.perm a := by
  simp [Mem.write64]

private theorem write128_perm_eq (m : Memory) (addr : BitVec 64) (v : BitVec 128) (a : BitVec 64) :
    (m.write128 addr v).perm a = m.perm a := by
  simp [Mem.write128, write64_perm_eq]

private theorem writeSized_perm_eq (m : Memory) (sz : MemWidth) (addr : BitVec 64) (v : BitVec 64)
    (a : BitVec 64) : (m.writeSized sz addr v).perm a = m.perm a := by
  cases sz <;> simp [Mem.writeSized, write16_perm_eq, write32_perm_eq, write64_perm_eq]

private theorem writeSimdSized_perm_eq (m : Memory) (sz : SimdMemSize) (addr : BitVec 64)
    (v : BitVec 128) (a : BitVec 64) : (m.writeSimdSized sz addr v).perm a = m.perm a := by
  cases sz <;>
    simp [Mem.writeSimdSized, write16_perm_eq, write32_perm_eq, write64_perm_eq,
      write128_perm_eq]

private theorem write8_keepsFrozen_step {m mPrev : Memory} {a : BitVec 64} (v : BitVec 8)
    (hk : KeepsFrozen m mPrev) (hperm : ∀ x, mPrev.perm x = m.perm x)
    (hcw : m.canWrite a 1 = true) :
    KeepsFrozen m (mPrev.write8 a v) := by
  refine keepsFrozen_trans hk (write8_keepsFrozen_of_canWrite1 v ?_)
  rwa [canWrite_congr_perm hperm]

private theorem write16_keepsFrozen {m : Memory} {addr : BitVec 64} (v : BitVec 16)
    (hcw : m.canWrite addr 2 = true) : KeepsFrozen m (m.write16 addr v) := by
  have h1 : m.canWrite (addr + 0#64) 1 = true := by
    have := allPerm_at (m := m) (addr := addr) 2 0 (by omega) hcw
    simpa [Mem.canWrite, Mem.allPerm] using this
  have h2 : m.canWrite (addr + 1#64) 1 = true := by
    have := allPerm_at (m := m) (addr := addr) 2 1 (by omega) hcw
    simpa [Mem.canWrite, Mem.allPerm] using this
  unfold Mem.write16
  exact write8_keepsFrozen_step _ (write8_keepsFrozen_of_canWrite1 _ h1) (write8_perm_eq _ _ _) h2

private theorem write32_keepsFrozen {m : Memory} {addr : BitVec 64} (v : BitVec 32)
    (hcw : m.canWrite addr 4 = true) : KeepsFrozen m (m.write32 addr v) := by
  have hat : ∀ i, i < 4 → m.canWrite (addr + BitVec.ofNat 64 i) 1 = true := fun i hi => by
    have := allPerm_at (m := m) (addr := addr) 4 i hi hcw
    simpa [Mem.canWrite, Mem.allPerm] using this
  unfold Mem.write32
  have hk0 := write8_keepsFrozen_of_canWrite1 (v.extractLsb' 0 8) (hat 0 (by omega))
  have hk1 := write8_keepsFrozen_step (v.extractLsb' 8 8) hk0 (by intro x; simp []) (hat 1 (by omega))
  have hk2 := write8_keepsFrozen_step (v.extractLsb' 16 8) hk1 (by intro x; simp []) (hat 2 (by omega))
  exact write8_keepsFrozen_step (v.extractLsb' 24 8) hk2 (by intro x; simp []) (hat 3 (by omega))

private theorem write64_keepsFrozen {m : Memory} {addr : BitVec 64} (v : BitVec 64)
    (hcw : m.canWrite addr 8 = true) : KeepsFrozen m (m.write64 addr v) := by
  have hat : ∀ i, i < 8 → m.canWrite (addr + BitVec.ofNat 64 i) 1 = true := fun i hi => by
    have := allPerm_at (m := m) (addr := addr) 8 i hi hcw
    simpa [Mem.canWrite, Mem.allPerm] using this
  unfold Mem.write64
  have hk0 := write8_keepsFrozen_of_canWrite1 (v.extractLsb' 0 8) (hat 0 (by omega))
  have hk1 := write8_keepsFrozen_step (v.extractLsb' 8 8) hk0 (by intro x; simp []) (hat 1 (by omega))
  have hk2 := write8_keepsFrozen_step (v.extractLsb' 16 8) hk1 (by intro x; simp []) (hat 2 (by omega))
  have hk3 := write8_keepsFrozen_step (v.extractLsb' 24 8) hk2 (by intro x; simp []) (hat 3 (by omega))
  have hk4 := write8_keepsFrozen_step (v.extractLsb' 32 8) hk3 (by intro x; simp []) (hat 4 (by omega))
  have hk5 := write8_keepsFrozen_step (v.extractLsb' 40 8) hk4 (by intro x; simp []) (hat 5 (by omega))
  have hk6 := write8_keepsFrozen_step (v.extractLsb' 48 8) hk5 (by intro x; simp []) (hat 6 (by omega))
  exact write8_keepsFrozen_step (v.extractLsb' 56 8) hk6 (by intro x; simp []) (hat 7 (by omega))

private theorem write128_keepsFrozen {m : Memory} {addr : BitVec 64} (v : BitVec 128)
    (hcw : m.canWrite addr 16 = true) : KeepsFrozen m (m.write128 addr v) := by
  have hs := canWrite_split (m := m) (addr := addr) 8 8
  rw [show (8 + 8 : Nat) = 16 by rfl, hcw] at hs
  have ⟨h1, h2⟩ : m.canWrite addr 8 = true ∧ m.canWrite (addr + 8#64) 8 = true := by
    simpa [Bool.and_eq_true] using hs.symm
  unfold Mem.write128
  refine keepsFrozen_trans (write64_keepsFrozen _ h1) (write64_keepsFrozen _ ?_)
  rwa [canWrite_congr_perm (write64_perm_eq m addr _)]

private theorem writeSized_keepsFrozen {m : Memory} {sz : MemWidth} {addr : BitVec 64}
    (v : BitVec 64) (hcw : m.canWrite addr sz.bytes = true) :
    KeepsFrozen m (m.writeSized sz addr v) := by
  cases sz with
  | B8 => exact write8_keepsFrozen_of_canWrite1 _ hcw
  | H16 => exact write16_keepsFrozen _ hcw
  | W32 => exact write32_keepsFrozen _ hcw
  | X64 => exact write64_keepsFrozen _ hcw

private theorem writeSimdSized_keepsFrozen {m : Memory} {sz : SimdMemSize} {addr : BitVec 64}
    (v : BitVec 128) (hcw : m.canWrite addr sz.bytes = true) :
    KeepsFrozen m (m.writeSimdSized sz addr v) := by
  cases sz with
  | B8 => exact write8_keepsFrozen_of_canWrite1 _ hcw
  | H16 => exact write16_keepsFrozen _ hcw
  | S32 => exact write32_keepsFrozen _ hcw
  | D64 => exact write64_keepsFrozen _ hcw
  | Q128 => exact write128_keepsFrozen _ hcw

private theorem writeMemElem_keepsFrozen {m : Memory} {msz : SveElemSize} {addr : BitVec 64}
    (v : BitVec 64) (hcw : m.canWrite addr msz.bytes = true) :
    KeepsFrozen m (Sve.writeMemElem m msz addr v) := by
  cases msz with
  | B8 => exact write8_keepsFrozen_of_canWrite1 _ hcw
  | H16 => exact write16_keepsFrozen _ hcw
  | S32 => exact write32_keepsFrozen _ hcw
  | D64 => exact write64_keepsFrozen _ hcw

private theorem simdStoreRegs_keepsFrozen (sz : SimdMemSize) (rd : BitVec 5 → BitVec 128) :
    ∀ (n : Nat) (v : BitVec 5) (ea : BitVec 64) (m : Memory),
      m.canWrite ea (n * sz.bytes) = true →
      KeepsFrozen m (simdStoreRegs sz rd n v ea m)
  | 0, _, _, m, _ => keepsFrozen_refl m
  | n + 1, v, ea, m, hcw => by
    have hsplit : (n + 1) * sz.bytes = sz.bytes + n * sz.bytes := by
      rw [Nat.succ_mul, Nat.add_comm]
    rw [hsplit, canWrite_split, Bool.and_eq_true] at hcw
    unfold simdStoreRegs
    have hk1 := writeSimdSized_keepsFrozen (rd v) hcw.1
    have hcw2 : (m.writeSimdSized sz ea (rd v)).canWrite (ea + BitVec.ofNat 64 sz.bytes) (n * sz.bytes) = true := by
      rw [canWrite_congr_perm (writeSimdSized_perm_eq m sz ea (rd v))]
      exact hcw.2
    exact keepsFrozen_trans hk1 (simdStoreRegs_keepsFrozen sz rd n (v + 1#5) _ _ hcw2)

private theorem simdStoreRegsUntag_keepsFrozen (s : State) (sz : SimdMemSize)
    (rd : BitVec 5 → BitVec 128) :
    ∀ (n : Nat) (v : BitVec 5) (rawEa : BitVec 64) (m : Memory),
      (∀ a, m.perm a = s.mem.perm a) →
      simdCanWriteElems s rawEa sz.bytes n = true →
      KeepsFrozen m (simdStoreRegsUntag s.untagDataAddr sz rd n v rawEa m)
  | 0, _, _, m, _, _ => keepsFrozen_refl m
  | n + 1, v, rawEa, m, hperm, hcw => by
    simp only [simdCanWriteElems, Bool.and_eq_true] at hcw
    have hcw1 : m.canWrite (s.untagDataAddr rawEa) sz.bytes = true := by
      rw [canWrite_congr_perm hperm]; exact hcw.1
    have hk1 := writeSimdSized_keepsFrozen (rd v) hcw1
    have hperm' : ∀ a, (m.writeSimdSized sz (s.untagDataAddr rawEa) (rd v)).perm a = s.mem.perm a :=
      fun a => (writeSimdSized_perm_eq m sz (s.untagDataAddr rawEa) (rd v) a).trans (hperm a)
    exact keepsFrozen_trans hk1
      (simdStoreRegsUntag_keepsFrozen s sz rd n (v + 1#5) (rawEa + BitVec.ofNat 64 sz.bytes) _ hperm' hcw.2)

private theorem writeMemZ_go_keepsFrozen {m : Memory} (val : BitVec 2048) :
    ∀ (rem i : Nat) (curAddr : BitVec 64) (cur : Memory),
      (∀ x, cur.perm x = m.perm x) →
      m.canWrite curAddr rem = true →
      KeepsFrozen cur (Sve.writeMemZ.go val rem i curAddr cur)
  | 0, _, _, cur, _, _ => keepsFrozen_refl cur
  | k + 1, i, curAddr, cur, hperm, hcw => by
    unfold Sve.writeMemZ.go
    have hcw1 : m.canWrite curAddr 1 = true := by
      have := allPerm_at (m := m) (addr := curAddr) (k + 1) 0 (by omega) hcw
      simpa [Mem.canWrite, Mem.allPerm] using this
    have hcw_rest : m.canWrite (curAddr + 1#64) k = true := by
      simp only [Mem.canWrite, Mem.allPerm, Bool.and_eq_true] at hcw
      exact hcw.2
    have hk1 : KeepsFrozen cur (cur.write8 curAddr (val.extractLsb' (i * 8) 8)) := by
      refine write8_keepsFrozen_of_canWrite1 _ ?_
      rwa [canWrite_congr_perm hperm]
    have hperm' : ∀ x, (cur.write8 curAddr (val.extractLsb' (i * 8) 8)).perm x = m.perm x :=
      fun x => by rw [write8_perm_eq, hperm]
    exact keepsFrozen_trans hk1 (writeMemZ_go_keepsFrozen val k (i + 1) (curAddr + 1#64) _ hperm' hcw_rest)

private theorem writeMemP_go_keepsFrozen {m : Memory} (val : BitVec 256) :
    ∀ (rem i : Nat) (curAddr : BitVec 64) (cur : Memory),
      (∀ x, cur.perm x = m.perm x) →
      m.canWrite curAddr rem = true →
      KeepsFrozen cur (Sve.writeMemP.go val rem i curAddr cur)
  | 0, _, _, cur, _, _ => keepsFrozen_refl cur
  | k + 1, i, curAddr, cur, hperm, hcw => by
    unfold Sve.writeMemP.go
    have hcw1 : m.canWrite curAddr 1 = true := by
      have := allPerm_at (m := m) (addr := curAddr) (k + 1) 0 (by omega) hcw
      simpa [Mem.canWrite, Mem.allPerm] using this
    have hcw_rest : m.canWrite (curAddr + 1#64) k = true := by
      simp only [Mem.canWrite, Mem.allPerm, Bool.and_eq_true] at hcw
      exact hcw.2
    have hk1 : KeepsFrozen cur (cur.write8 curAddr (val.extractLsb' (i * 8) 8)) := by
      refine write8_keepsFrozen_of_canWrite1 _ ?_
      rwa [canWrite_congr_perm hperm]
    have hperm' : ∀ x, (cur.write8 curAddr (val.extractLsb' (i * 8) 8)).perm x = m.perm x :=
      fun x => by rw [write8_perm_eq, hperm]
    exact keepsFrozen_trans hk1 (writeMemP_go_keepsFrozen val k (i + 1) (curAddr + 1#64) _ hperm' hcw_rest)

private theorem sve_execSt1_go_keepsFrozen (es msz : SveElemSize) (s : State) (pgVal : BitVec 256)
    (srcVal : BitVec 2048) (step : BitVec 64) :
    ∀ (rem e : Nat) (curAddr : BitVec 64) (cur m' : Memory),
      Sve.execSt1.go es msz s pgVal srcVal step rem e curAddr cur = some m' →
      KeepsFrozen cur m'
  | 0, _, _, cur, m', h => by unfold Sve.execSt1.go at h; cases h; exact keepsFrozen_refl cur
  | k + 1, e, curAddr, cur, m', h => by
    unfold Sve.execSt1.go at h
    split at h
    · cases hcw : cur.canWrite (s.untagDataAddr curAddr) msz.bytes with
      | false => simp [hcw] at h
      | true =>
        simp only [hcw, Bool.not_true, Bool.false_eq_true, ↓reduceIte] at h
        exact keepsFrozen_trans (writeMemElem_keepsFrozen _ hcw)
          (sve_execSt1_go_keepsFrozen es msz s pgVal srcVal step k (e + 1) _ _ m' h)
    · exact sve_execSt1_go_keepsFrozen es msz s pgVal srcVal step k (e + 1) _ _ m' h

private theorem sve_execStN_goReg_keepsFrozen (es : SveElemSize) (zt : BitVec 5) (s : State)
    (pgVal : BitVec 256) (step : BitVec 64) :
    ∀ (rem r e : Nat) (curAddr : BitVec 64) (cur m' : Memory) (nextAddr : BitVec 64),
      Sve.execStN.goReg es zt s pgVal step rem r e curAddr cur = some (m', nextAddr) →
      KeepsFrozen cur m'
  | 0, _, _, _, cur, m', _, h => by unfold Sve.execStN.goReg at h; cases h; exact keepsFrozen_refl cur
  | k + 1, r, e, curAddr, cur, m', nextAddr, h => by
    unfold Sve.execStN.goReg at h
    split at h
    · cases hcw : cur.canWrite (s.untagDataAddr curAddr) es.bytes with
      | false => simp [hcw] at h
      | true =>
        simp only [hcw, Bool.not_true, Bool.false_eq_true, ↓reduceIte] at h
        exact keepsFrozen_trans (writeMemElem_keepsFrozen _ hcw)
          (sve_execStN_goReg_keepsFrozen es zt s pgVal step k (r + 1) e _ _ m' nextAddr h)
    · exact sve_execStN_goReg_keepsFrozen es zt s pgVal step k (r + 1) e _ _ m' nextAddr h

private theorem sve_execStN_goLane_keepsFrozen (nreg : Nat) (es : SveElemSize) (zt : BitVec 5)
    (s : State) (pgVal : BitVec 256) (step : BitVec 64) :
    ∀ (remE e : Nat) (curAddr : BitVec 64) (cur m' : Memory),
      Sve.execStN.goLane nreg es zt s pgVal step remE e curAddr cur = some m' →
      KeepsFrozen cur m'
  | 0, _, _, cur, m', h => by unfold Sve.execStN.goLane at h; cases h; exact keepsFrozen_refl cur
  | k + 1, e, curAddr, cur, m', h => by
    unfold Sve.execStN.goLane at h
    cases hr : Sve.execStN.goReg es zt s pgVal step nreg 0 e curAddr cur with
    | none => rw [hr] at h; cases h
    | some pair =>
      rcases pair with ⟨m1, nextAddr⟩
      rw [hr] at h
      exact keepsFrozen_trans
        (sve_execStN_goReg_keepsFrozen es zt s pgVal step nreg 0 e curAddr cur m1 nextAddr hr)
        (sve_execStN_goLane_keepsFrozen nreg es zt s pgVal step k (e + 1) nextAddr m1 m' h)

private theorem sve_goScatterSV_keepsFrozen (s : State) (msz : SveElemSize) (offSigned offIs64 : Bool)
    (es : SveElemSize) (pgVal : BitVec 256) (base : BitVec 64)
    (zmVal ztVal : BitVec 2048) (scale : Nat) :
    ∀ (rem e : Nat) (cur m' : Memory),
      Sve.execMemOrCtrl?.goScatterSV s msz offSigned offIs64 es pgVal base zmVal ztVal scale rem e cur =
        .ok m' →
      KeepsFrozen cur m'
  | 0, _, cur, m', h => by
    unfold Sve.execMemOrCtrl?.goScatterSV at h; cases h; exact keepsFrozen_refl cur
  | k + 1, e, cur, m', h => by
    dsimp only [Sve.execMemOrCtrl?.goScatterSV] at h
    split at h
    · let addr : BitVec 64 := s.untagDataAddr (base +
        ((if offIs64 then Sve.getZLane64 zmVal e es.bits
          else if offSigned then ((Sve.getZLane64 zmVal e es.bits).truncate 32).signExtend 64
          else ((Sve.getZLane64 zmVal e es.bits).truncate 32).zeroExtend 64) <<< scale))
      change (if !cur.canWrite addr msz.bytes then .error "permission fault"
        else Sve.execMemOrCtrl?.goScatterSV s msz offSigned offIs64 es pgVal base zmVal ztVal scale k (e + 1)
          (Sve.writeMemElem cur msz addr (Sve.getZLane64 ztVal e es.bits))) = .ok m' at h
      cases hcw : cur.canWrite addr msz.bytes with
      | false => simp [hcw] at h
      | true =>
        simp only [hcw, Bool.not_true, Bool.false_eq_true, ↓reduceIte] at h
        exact keepsFrozen_trans (writeMemElem_keepsFrozen _ hcw)
          (sve_goScatterSV_keepsFrozen s msz offSigned offIs64 es pgVal base zmVal ztVal scale k (e + 1) _ m' h)
    · exact sve_goScatterSV_keepsFrozen s msz offSigned offIs64 es pgVal base zmVal ztVal scale k (e + 1) cur m' h

private theorem sve_goScatterVI_keepsFrozen (s : State) (is64 : Bool) (msz es : SveElemSize)
    (pgVal : BitVec 256) (znVal ztVal : BitVec 2048) (immOff : BitVec 64) :
    ∀ (rem e : Nat) (cur m' : Memory),
      Sve.execMemOrCtrl?.goScatterVI s is64 msz es pgVal znVal ztVal immOff rem e cur = .ok m' →
      KeepsFrozen cur m'
  | 0, _, cur, m', h => by
    unfold Sve.execMemOrCtrl?.goScatterVI at h; cases h; exact keepsFrozen_refl cur
  | k + 1, e, cur, m', h => by
    dsimp only [Sve.execMemOrCtrl?.goScatterVI] at h
    split at h
    · let addr : BitVec 64 := s.untagDataAddr (
        (if is64 then Sve.getZLane64 znVal e 64
         else ((Sve.getZLane64 znVal e 32).truncate 32).zeroExtend 64) + immOff)
      change (if !cur.canWrite addr msz.bytes then .error "permission fault"
        else Sve.execMemOrCtrl?.goScatterVI s is64 msz es pgVal znVal ztVal immOff k (e + 1)
          (Sve.writeMemElem cur msz addr (Sve.getZLane64 ztVal e es.bits))) = .ok m' at h
      cases hcw : cur.canWrite addr msz.bytes with
      | false => simp [hcw] at h
      | true =>
        simp only [hcw, Bool.not_true, Bool.false_eq_true, ↓reduceIte] at h
        exact keepsFrozen_trans (writeMemElem_keepsFrozen _ hcw)
          (sve_goScatterVI_keepsFrozen s is64 msz es pgVal znVal ztVal immOff k (e + 1) _ m' h)
    · exact sve_goScatterVI_keepsFrozen s is64 msz es pgVal znVal ztVal immOff k (e + 1) cur m' h

private theorem sve_execLdN_goRegs_pres (zt : BitVec 5) (loadOne : Nat → Option (BitVec 2048)) :
    ∀ rem r (cur s' : State), Sve.execLdN.goRegs zt loadOne rem r cur = some s' →
      s'.exclFails = cur.exclFails ∧ s'.dit = cur.dit ∧ s'.mem = cur.mem
  | 0, _, cur, s', h => by unfold Sve.execLdN.goRegs at h; cases h; exact ⟨rfl, rfl, rfl⟩
  | k + 1, r, cur, s', h => by
    unfold Sve.execLdN.goRegs at h
    cases hl : loadOne r with
    | none => simp [hl] at h
    | some z =>
      simp only [hl] at h
      exact sve_execLdN_goRegs_pres zt loadOne k (r + 1) (cur.writeZReg (zt + BitVec.ofNat 5 r) z) s' h

private theorem writeReg64_exclFails (s : State) (r : Reg) (v : BitVec 64) :
    (s.writeReg64 r v).exclFails = s.exclFails := by cases r <;> rfl
private theorem writeReg64_dit' (s : State) (r : Reg) (v : BitVec 64) :
    (s.writeReg64 r v).dit = s.dit := by cases r <;> rfl
private theorem writeReg64_mem' (s : State) (r : Reg) (v : BitVec 64) :
    (s.writeReg64 r v).mem = s.mem := by cases r <;> rfl
private theorem writeReg32_exclFails (s : State) (r : Reg) (v : BitVec 32) :
    (s.writeReg32 r v).exclFails = s.exclFails := by cases r <;> rfl
private theorem writeReg32_dit (s : State) (r : Reg) (v : BitVec 32) :
    (s.writeReg32 r v).dit = s.dit := by cases r <;> rfl
private theorem writeReg32_mem (s : State) (r : Reg) (v : BitVec 32) :
    (s.writeReg32 r v).mem = s.mem := by cases r <;> rfl
private theorem writeReg_exclFails (s : State) (w : RegWidth) (r : Reg) (v : BitVec 64) :
    (s.writeReg w r v).exclFails = s.exclFails := by cases w <;> cases r <;> rfl
private theorem writeReg_dit' (s : State) (w : RegWidth) (r : Reg) (v : BitVec 64) :
    (s.writeReg w r v).dit = s.dit := by cases w <;> cases r <;> rfl
private theorem writeReg_mem' (s : State) (w : RegWidth) (r : Reg) (v : BitVec 64) :
    (s.writeReg w r v).mem = s.mem := by cases w <;> cases r <;> rfl

private theorem advancePC_exclFails (s : State) : s.advancePC.exclFails = s.exclFails := rfl
private theorem advancePC_dit (s : State) : s.advancePC.dit = s.dit := rfl
private theorem advancePC_mem (s : State) : s.advancePC.mem = s.mem := rfl
private theorem setStatus_exclFails (s : State) (st : ExecStatus) : (s.setStatus st).exclFails = s.exclFails := rfl
private theorem setStatus_dit (s : State) (st : ExecStatus) : (s.setStatus st).dit = s.dit := rfl
private theorem setStatus_mem (s : State) (st : ExecStatus) : (s.setStatus st).mem = s.mem := rfl
private theorem setPState_exclFails (s : State) (ps : PState) : (s.setPState ps).exclFails = s.exclFails := rfl
private theorem setPState_dit (s : State) (ps : PState) : (s.setPState ps).dit = s.dit := rfl
private theorem setPState_mem (s : State) (ps : PState) : (s.setPState ps).mem = s.mem := rfl
private theorem writeVReg128_exclFails (s : State) (r : VReg) (v : BitVec 128) : (s.writeVReg128 r v).exclFails = s.exclFails := rfl
private theorem writeVReg128_dit (s : State) (r : VReg) (v : BitVec 128) : (s.writeVReg128 r v).dit = s.dit := rfl
private theorem writeVReg128_mem (s : State) (r : VReg) (v : BitVec 128) : (s.writeVReg128 r v).mem = s.mem := rfl
private theorem writeZReg_exclFails (s : State) (r : BitVec 5) (v : BitVec 2048) : (s.writeZReg r v).exclFails = s.exclFails := rfl
private theorem writeZReg_dit (s : State) (r : BitVec 5) (v : BitVec 2048) : (s.writeZReg r v).dit = s.dit := rfl
private theorem writeZReg_mem (s : State) (r : BitVec 5) (v : BitVec 2048) : (s.writeZReg r v).mem = s.mem := rfl
private theorem writePReg_exclFails (s : State) (r : BitVec 4) (v : BitVec 256) : (s.writePReg r v).exclFails = s.exclFails := rfl
private theorem writePReg_dit (s : State) (r : BitVec 4) (v : BitVec 256) : (s.writePReg r v).dit = s.dit := rfl
private theorem writePReg_mem (s : State) (r : BitVec 4) (v : BitVec 256) : (s.writePReg r v).mem = s.mem := rfl
private theorem writeFfr_exclFails (s : State) (v : BitVec 256) : (s.writeFfr v).exclFails = s.exclFails := rfl
private theorem writeFfr_dit (s : State) (v : BitVec 256) : (s.writeFfr v).dit = s.dit := rfl
private theorem writeFfr_mem (s : State) (v : BitVec 256) : (s.writeFfr v).mem = s.mem := rfl
private theorem setMem_exclFails (s : State) (m : Memory) : (s.setMem m).exclFails = s.exclFails := rfl
private theorem setMem_dit (s : State) (m : Memory) : (s.setMem m).dit = s.dit := rfl
private theorem ite_exclFails (c : Prop) [Decidable c] (s1 s2 : State) :
    (if c then s1 else s2).exclFails = if c then s1.exclFails else s2.exclFails := apply_ite _ _ _ _
private theorem ite_dit (c : Prop) [Decidable c] (s1 s2 : State) :
    (if c then s1 else s2).dit = if c then s1.dit else s2.dit := apply_ite _ _ _ _
private theorem ite_mem (c : Prop) [Decidable c] (s1 s2 : State) :
    (if c then s1 else s2).mem = if c then s1.mem else s2.mem := apply_ite _ _ _ _
private theorem keepsFrozen_of_mem_eq {m1 m2 : Memory} (h : m2 = m1) : KeepsFrozen m1 m2 :=
  h ▸ keepsFrozen_refl _

private def Pres3 (s s' : State) : Prop :=
  s'.exclFails = s.exclFails ∧ s'.dit = s.dit ∧ s'.mem = s.mem

private theorem pres3_refl (s : State) : Pres3 s s := ⟨rfl, rfl, rfl⟩
private theorem pres3_advancePC {s s' : State} (h : Pres3 s s') : Pres3 s s'.advancePC := h
private theorem pres3_setPC {s s' : State} {pc : BitVec 64} (h : Pres3 s s') : Pres3 s (s'.setPC pc) := h
private theorem pres3_setStatus {s s' : State} {st : ExecStatus} (h : Pres3 s s') : Pres3 s (s'.setStatus st) := h
private theorem pres3_setPState {s s' : State} {ps : PState} (h : Pres3 s s') : Pres3 s (s'.setPState ps) := h
private theorem pres3_setFpsr {s s' : State} {f : BitVec 32} (h : Pres3 s s') : Pres3 s (s'.setFpsr f) := h
private theorem pres3_setFpcr {s s' : State} {f : BitVec 32} (h : Pres3 s s') : Pres3 s (s'.setFpcr f) := h
private theorem pres3_writeReg {s s' : State} {w : RegWidth} {r : Reg} {v : BitVec 64} (h : Pres3 s s') :
    Pres3 s (s'.writeReg w r v) :=
  ⟨(writeReg_exclFails s' w r v).trans h.1, (writeReg_dit' s' w r v).trans h.2.1,
    (writeReg_mem' s' w r v).trans h.2.2⟩
private theorem pres3_writeReg64 {s s' : State} {r : Reg} {v : BitVec 64} (h : Pres3 s s') :
    Pres3 s (s'.writeReg64 r v) :=
  ⟨(writeReg64_exclFails s' r v).trans h.1, (writeReg64_dit' s' r v).trans h.2.1,
    (writeReg64_mem' s' r v).trans h.2.2⟩
private theorem pres3_writeReg32 {s s' : State} {r : Reg} {v : BitVec 32} (h : Pres3 s s') :
    Pres3 s (s'.writeReg32 r v) :=
  ⟨(writeReg32_exclFails s' r v).trans h.1, (writeReg32_dit s' r v).trans h.2.1,
    (writeReg32_mem s' r v).trans h.2.2⟩
private theorem pres3_writeVReg128 {s s' : State} {r : VReg} {v : BitVec 128} (h : Pres3 s s') :
    Pres3 s (s'.writeVReg128 r v) := h
private theorem pres3_writeVReg64 {s s' : State} {r : VReg} {v : BitVec 64} (h : Pres3 s s') :
    Pres3 s (s'.writeVReg64 r v) := h
private theorem pres3_writeVReg32 {s s' : State} {r : VReg} {v : BitVec 32} (h : Pres3 s s') :
    Pres3 s (s'.writeVReg32 r v) := h
private theorem pres3_writeZReg {s s' : State} {r : BitVec 5} {v : BitVec 2048} (h : Pres3 s s') :
    Pres3 s (s'.writeZReg r v) := h
private theorem pres3_writePReg {s s' : State} {r : BitVec 4} {v : BitVec 256} (h : Pres3 s s') :
    Pres3 s (s'.writePReg r v) := h
private theorem pres3_writeFfr {s s' : State} {v : BitVec 256} (h : Pres3 s s') :
    Pres3 s (s'.writeFfr v) := h
private theorem pres3_orFpsr {s s' : State} {f : BitVec 32} (h : Pres3 s s') :
    Pres3 s (s'.orFpsr f) := h
private theorem pres3_ite {c : Prop} [Decidable c] {s s1 s2 : State}
    (h1 : Pres3 s s1) (h2 : Pres3 s s2) : Pres3 s (if c then s1 else s2) := by
  by_cases hc : c
  · simp only [hc, ↓reduceIte]; exact h1
  · simp only [hc, ↓reduceIte]; exact h2
private theorem pres3_cond {b : Bool} {s s1 s2 : State}
    (h1 : Pres3 s s1) (h2 : Pres3 s s2) : Pres3 s (cond b s1 s2) := by
  cases b <;> assumption
private theorem pres3_opt_ite {c : Prop} [Decidable c] {a b : Option State} {s s' : State}
    (h1 : a = some s' → Pres3 s s') (h2 : b = some s' → Pres3 s s')
    (h : (if c then a else b) = some s') : Pres3 s s' := by
  by_cases hc : c
  · simp only [hc, ↓reduceIte] at h; exact h1 h
  · simp only [hc, ↓reduceIte] at h; exact h2 h
private theorem pres3_opt_prod {α β : Type} {p : α × β} {f : α → β → Option State} {s s' : State}
    (hf : ∀ a b, f a b = some s' → Pres3 s s') (h : Prod.casesOn p f = some s') : Pres3 s s' := by
  cases p; exact hf _ _ h
private theorem pres3_opt_option {α : Type} {o : Option α} {d : Option State} {f : α → Option State}
    {s s' : State}
    (hn : d = some s' → Pres3 s s') (hs : ∀ a, f a = some s' → Pres3 s s')
    (h : Option.casesOn o d f = some s') : Pres3 s s' := by
  cases o with
  | none => exact hn h
  | some a => exact hs a h
private theorem pres3_opt_some {s s1 s' : State} (hp : Pres3 s s1) (h : some s1 = some s') :
    Pres3 s s' := by
  cases h; exact hp

private theorem sve_execArith?_pres (op : SveInstr) (s s' : State)
    (h : Sve.execArith? op s = some s') :
    s'.exclFails = s.exclFails ∧ s'.dit = s.dit ∧ s'.mem = s.mem := by
  show Pres3 s s'
  cases op with
  | sraImm es accOp zn zd sh =>
    delta Sve.execArith? at h; dsimp only [] at h
    cases accOp <;> (
      dsimp only [] at h
      first
      | exact pres3_opt_ite (fun h' => by cases h'; exact pres3_refl s)
          (fun h' => by cases h'; exact pres3_refl s) h
      | (cases h; exact pres3_refl s))
  | clastVec es isAfter pg zm zdn =>
    delta Sve.execArith? at h; dsimp only [] at h
    cases hlast : Sve.Arith.lastActiveLane (s.readPReg (pg.zeroExtend 4)) (es.lanes s.sve.vlBytes) es.bytes with
    | none => rw [hlast] at h; cases h; exact pres3_refl s
    | some _ => rw [hlast] at h; cases h; exact pres3_refl s
  | unpkVec _ _ _ _ | sve2Adalp _ _ _ _ _ | sve2ShiftNarrow _ _ _ _ _
  | sve2AddSubNarrow _ _ _ _ _ | sve2ExtractNarrow _ _ _ _ =>
    delta Sve.execArith? at h; dsimp only [] at h
    exact pres3_opt_ite (fun h' => by cases h'; exact pres3_refl s)
      (fun h' => by cases h'; exact pres3_refl s) h
  | _ =>
    delta Sve.execArith? at h; dsimp only [] at h
    cases h
    try (first
      | exact pres3_refl s
      | exact pres3_advancePC (pres3_writeReg64 (pres3_refl s)))

private theorem sve_execFp?_pres (op : SveInstr) (s s' : State)
    (h : Sve.execFp? op s = some s') :
    s'.exclFails = s.exclFails ∧ s'.dit = s.dit ∧ s'.mem = s.mem := by
  show Pres3 s s'
  delta Sve.execFp? at h
  refine pres3_opt_ite (pres3_opt_some (pres3_setStatus (pres3_refl s))) ?_ h
  intro h
  cases op with
  | fpUnaryPred es uop pg zn zd =>
    cases uop with
    | fabs | fneg | fsqrt =>
      cases es <;> (
        dsimp only [] at h
        try delta Sve.execFp?.match_1 at h
        first
        | exact pres3_opt_prod (fun _ _ h' => by cases h'; exact pres3_refl s) h
        | (cases h; exact pres3_refl s))
    | fcvt srcSz dstSz =>
      cases srcSz <;> cases dstSz <;> (
        dsimp only [] at h
        try delta Sve.execFp?.match_1 at h
        first
        | exact pres3_opt_prod (fun _ _ h' => by cases h'; exact pres3_refl s) h
        | (cases h; exact pres3_refl s))
    | intToFp _ intSz fpSz | fpToInt _ fpSz intSz =>
      cases intSz <;> cases fpSz <;> (
        dsimp only [] at h
        try delta Sve.execFp?.match_1 at h
        first
        | exact pres3_opt_prod (fun _ _ h' => by cases h'; exact pres3_refl s) h
        | (cases h; exact pres3_refl s))
  | fpBinUnpred es _ _ _ _ | fpBinPred es _ _ _ _ | fpBinImmPred es _ _ _ _
  | fpMlaPred es _ _ _ _ _ | fpMlaIdx es _ _ _ _ _
  | fpCmpVec es _ _ _ _ _ | fpCmpZero es _ _ _ _
  | fpDupImm es _ _ | fpCpyImm es _ _ _ | fpReduce es _ _ _ _ =>
    cases es <;> (
      dsimp only [] at h
      try delta Sve.execFp?.match_1 at h
      try delta Sve.execFp?.match_15 at h
      try delta Sve.execFp?.match_17 at h
      try delta Sve.execFp?.match_19 at h
      try delta Sve.execFp?.match_21 at h
      first
      | exact pres3_opt_prod (fun _ _ h' => by cases h'; exact pres3_refl s) h
      | (cases h; exact pres3_refl s))
  | _ => cases h

private theorem sve_execLd1_pres {kind : SveLoadKind} {es msz : SveElemSize} {signed : Bool}
    {pg : BitVec 3} {zt : BitVec 5} {addr : BitVec 64} {s : State} :
    (Sve.execLd1 kind es msz signed pg zt addr s).exclFails = s.exclFails ∧
    (Sve.execLd1 kind es msz signed pg zt addr s).dit = s.dit ∧
    (Sve.execLd1 kind es msz signed pg zt addr s).mem = s.mem := by
  cases kind <;> dsimp only [Sve.execLd1, Sve.execLd1Normal] <;>
    (try split) <;> exact ⟨rfl, rfl, rfl⟩

private theorem sve_execLd1rq_pres {es : SveElemSize} {pg : BitVec 3} {zt : BitVec 5}
    {addr : BitVec 64} {s : State} :
    (Sve.execLd1rq es pg zt addr s).exclFails = s.exclFails ∧
    (Sve.execLd1rq es pg zt addr s).dit = s.dit ∧
    (Sve.execLd1rq es pg zt addr s).mem = s.mem := by
  dsimp only [Sve.execLd1rq]; split <;> exact ⟨rfl, rfl, rfl⟩

private theorem sve_execSt1_pres (es msz : SveElemSize) (pg : BitVec 3) (zt : BitVec 5)
    (addr : BitVec 64) (s : State) :
    (Sve.execSt1 es msz pg zt addr s).exclFails = s.exclFails ∧
    (Sve.execSt1 es msz pg zt addr s).dit = s.dit ∧
    KeepsFrozen s.mem (Sve.execSt1 es msz pg zt addr s).mem := by
  delta Sve.execSt1; dsimp only []
  cases hgo : Sve.execSt1.go es msz s (s.readPReg (pg.zeroExtend 4)) (s.readZReg zt)
      (BitVec.ofNat 64 msz.bytes) (es.lanes s.sve.vlBytes) 0 addr s.mem with
  | none => exact ⟨rfl, rfl, keepsFrozen_refl _⟩
  | some m' => exact ⟨rfl, rfl, sve_execSt1_go_keepsFrozen es msz s _ _ _ _ 0 _ s.mem m' hgo⟩

private theorem sve_execStN_pres (nreg : Nat) (es : SveElemSize) (pg : BitVec 3) (zt : BitVec 5)
    (addr : BitVec 64) (s : State) :
    (Sve.execStN nreg es pg zt addr s).exclFails = s.exclFails ∧
    (Sve.execStN nreg es pg zt addr s).dit = s.dit ∧
    KeepsFrozen s.mem (Sve.execStN nreg es pg zt addr s).mem := by
  delta Sve.execStN; dsimp only []
  cases hgo : Sve.execStN.goLane nreg es zt s (s.readPReg (pg.zeroExtend 4))
      (BitVec.ofNat 64 es.bytes) (es.lanes s.sve.vlBytes) 0 addr s.mem with
  | none => exact ⟨rfl, rfl, keepsFrozen_refl _⟩
  | some m' => exact ⟨rfl, rfl, sve_execStN_goLane_keepsFrozen nreg es zt s _ _ _ 0 _ s.mem m' hgo⟩

private theorem sve_execLdN_pres (nreg : Nat) (es : SveElemSize) (pg : BitVec 3) (zt : BitVec 5)
    (addr : BitVec 64) (s : State) :
    (Sve.execLdN nreg es pg zt addr s).exclFails = s.exclFails ∧
    (Sve.execLdN nreg es pg zt addr s).dit = s.dit ∧
    KeepsFrozen s.mem (Sve.execLdN nreg es pg zt addr s).mem := by
  delta Sve.execLdN; dsimp only []
  cases hgo : Sve.execLdN.goRegs zt _ nreg 0 s with
  | none => exact ⟨rfl, rfl, keepsFrozen_refl _⟩
  | some st =>
    have hp := sve_execLdN_goRegs_pres _ _ _ 0 s st hgo
    exact ⟨hp.1, hp.2.1, hp.2.2 ▸ keepsFrozen_refl _⟩

private theorem sve_execMemOrCtrl?_pres (op : SveInstr) (s s' : State)
    (h : Sve.execMemOrCtrl? op s = some s') :
    s'.exclFails = s.exclFails ∧ s'.dit = s.dit ∧ KeepsFrozen s.mem s'.mem := by
  cases op
  case strZ zt rn imm9 =>
    delta Sve.execMemOrCtrl? at h; dsimp only [] at h
    split at h
    · cases h; exact ⟨rfl, rfl, keepsFrozen_refl _⟩
    · split at h
      · cases h; exact ⟨rfl, rfl, keepsFrozen_refl _⟩
      · rename_i hcw; cases h
        have hcw' : s.mem.canWrite
            (s.untagDataAddr (s.readReg64 (Reg.fromSPBits rn) + imm9.signExtend 64 * BitVec.ofNat 64 s.sve.vlBytes))
            s.sve.vlBytes = true := by simpa using hcw
        refine ⟨rfl, rfl, ?_⟩
        delta Sve.writeMemZ
        exact writeMemZ_go_keepsFrozen (m := s.mem) _ s.sve.vlBytes 0 _ s.mem (fun _ => rfl) hcw'
  case strP pt rn imm9 =>
    delta Sve.execMemOrCtrl? at h; dsimp only [] at h
    split at h
    · cases h; exact ⟨rfl, rfl, keepsFrozen_refl _⟩
    · split at h
      · cases h; exact ⟨rfl, rfl, keepsFrozen_refl _⟩
      · rename_i hcw; cases h
        have hcw' : s.mem.canWrite
            (s.untagDataAddr (s.readReg64 (Reg.fromSPBits rn) + imm9.signExtend 64 * BitVec.ofNat 64 s.sve.plBytes))
            s.sve.plBytes = true := by simpa using hcw
        refine ⟨rfl, rfl, ?_⟩
        delta Sve.writeMemP
        exact writeMemP_go_keepsFrozen (m := s.mem) _ s.sve.plBytes 0 _ s.mem (fun _ => rfl) hcw'
  case st1Imm _ es msz pg rn zt imm4 =>
    delta Sve.execMemOrCtrl? at h; dsimp only [] at h
    split at h
    · cases h; exact ⟨rfl, rfl, keepsFrozen_refl _⟩
    · cases h; exact sve_execSt1_pres es msz pg zt _ s
  case st1Reg _ es msz pg rn rm zt =>
    delta Sve.execMemOrCtrl? at h; dsimp only [] at h
    split at h
    · cases h; exact ⟨rfl, rfl, keepsFrozen_refl _⟩
    · cases h; exact sve_execSt1_pres es msz pg zt _ s
  case stNImm nreg es pg rn zt imm4 =>
    delta Sve.execMemOrCtrl? at h; dsimp only [] at h
    split at h
    · cases h; exact ⟨rfl, rfl, keepsFrozen_refl _⟩
    · cases h; exact sve_execStN_pres nreg es pg zt _ s
  case stNReg nreg es pg rn rm zt =>
    delta Sve.execMemOrCtrl? at h; dsimp only [] at h
    split at h
    · cases h; exact ⟨rfl, rfl, keepsFrozen_refl _⟩
    · cases h; exact sve_execStN_pres nreg es pg zt _ s
  case st1ScatterScalarVec is64 msz scaled offSigned offIs64 pg rn zm zt =>
    delta Sve.execMemOrCtrl? at h; dsimp only [] at h
    split at h
    · cases h; exact ⟨rfl, rfl, keepsFrozen_refl _⟩
    · split at h
      · cases h; exact ⟨rfl, rfl, keepsFrozen_refl _⟩
      · next m' hgo => cases h; exact ⟨rfl, rfl, sve_goScatterSV_keepsFrozen s msz offSigned offIs64 _ _ _ _ _ _ _ 0 s.mem m' hgo⟩
  case st1ScatterVecImm is64 msz pg zn zt imm5 =>
    delta Sve.execMemOrCtrl? at h; dsimp only [] at h
    split at h
    · cases h; exact ⟨rfl, rfl, keepsFrozen_refl _⟩
    · next m' hgo => cases h; exact ⟨rfl, rfl, sve_goScatterVI_keepsFrozen s is64 msz _ _ _ _ _ _ 0 s.mem m' hgo⟩
  case ldNImm nreg es pg rn zt imm4 =>
    delta Sve.execMemOrCtrl? at h; dsimp only [] at h
    split at h
    · cases h; exact ⟨rfl, rfl, keepsFrozen_refl _⟩
    · cases h; exact sve_execLdN_pres nreg es pg zt _ s
  case ldNReg nreg es pg rn rm zt =>
    delta Sve.execMemOrCtrl? at h; dsimp only [] at h
    split at h
    · cases h; exact ⟨rfl, rfl, keepsFrozen_refl _⟩
    · cases h; exact sve_execLdN_pres nreg es pg zt _ s
  case ld1Imm kind es msz signed pg rn zt imm4 =>
    cases kind <;> (delta Sve.execMemOrCtrl? at h; dsimp only [] at h)
    · split at h
      · cases h; exact ⟨rfl, rfl, keepsFrozen_refl _⟩
      · cases h; exact ⟨sve_execLd1_pres.1, sve_execLd1_pres.2.1, sve_execLd1_pres.2.2 ▸ keepsFrozen_refl _⟩
    · split at h
      · cases h; exact ⟨rfl, rfl, keepsFrozen_refl _⟩
      · cases h; exact ⟨sve_execLd1_pres.1, sve_execLd1_pres.2.1, sve_execLd1_pres.2.2 ▸ keepsFrozen_refl _⟩
    · cases h; exact ⟨rfl, rfl, keepsFrozen_refl _⟩
    · cases h; exact ⟨rfl, rfl, keepsFrozen_refl _⟩
  case ld1Reg kind es msz signed pg rn rm zt =>
    cases kind <;> (delta Sve.execMemOrCtrl? at h; dsimp only [] at h)
    · split at h
      · cases h; exact ⟨rfl, rfl, keepsFrozen_refl _⟩
      · cases h; exact ⟨sve_execLd1_pres.1, sve_execLd1_pres.2.1, sve_execLd1_pres.2.2 ▸ keepsFrozen_refl _⟩
    · split at h
      · cases h; exact ⟨rfl, rfl, keepsFrozen_refl _⟩
      · cases h; exact ⟨sve_execLd1_pres.1, sve_execLd1_pres.2.1, sve_execLd1_pres.2.2 ▸ keepsFrozen_refl _⟩
    · cases h; exact ⟨rfl, rfl, keepsFrozen_refl _⟩
    · cases h; exact ⟨rfl, rfl, keepsFrozen_refl _⟩
  case ld1rqImm es pg rn zt imm4 =>
    delta Sve.execMemOrCtrl? at h; dsimp only [] at h
    split at h
    · cases h; exact ⟨rfl, rfl, keepsFrozen_refl _⟩
    · cases h; exact ⟨sve_execLd1rq_pres.1, sve_execLd1rq_pres.2.1, sve_execLd1rq_pres.2.2 ▸ keepsFrozen_refl _⟩
  case ld1rqReg es pg rn rm zt =>
    delta Sve.execMemOrCtrl? at h; dsimp only [] at h
    split at h
    · cases h; exact ⟨rfl, rfl, keepsFrozen_refl _⟩
    · cases h; exact ⟨sve_execLd1rq_pres.1, sve_execLd1rq_pres.2.1, sve_execLd1rq_pres.2.2 ▸ keepsFrozen_refl _⟩
  all_goals
    delta Sve.execMemOrCtrl? at h; dsimp only [] at h
    repeat' (first | split at h | cases h)
    all_goals
      refine ⟨?_, ?_, keepsFrozen_of_mem_eq ?_⟩
      · simp only [advancePC_exclFails, setStatus_exclFails, setPState_exclFails,
          writeReg64_exclFails, writeZReg_exclFails, writePReg_exclFails, writeFfr_exclFails]
      · simp only [advancePC_dit, setStatus_dit, setPState_dit,
          writeReg64_dit', writeZReg_dit, writePReg_dit, writeFfr_dit]
      · simp only [advancePC_mem, setStatus_mem, setPState_mem,
          writeReg64_mem', writeZReg_mem, writePReg_mem, writeFfr_mem]

private theorem execSveInst_pres (op : SveInstr) (s : State) :
    (execSveInst op s).exclFails = s.exclFails ∧
    (execSveInst op s).dit = s.dit ∧
    KeepsFrozen s.mem (execSveInst op s).mem := by
  unfold execSveInst
  split
  · exact ⟨rfl, rfl, keepsFrozen_refl _⟩
  · split
    · exact ⟨rfl, rfl, keepsFrozen_refl _⟩
    · cases hmc : Sve.execMemOrCtrl? op s with
      | some s' => exact sve_execMemOrCtrl?_pres op s s' hmc
      | none =>
        cases ha : Sve.execArith? op s with
        | some s' =>
          have hp := sve_execArith?_pres op s s' ha
          exact ⟨hp.1, hp.2.1, hp.2.2 ▸ keepsFrozen_refl _⟩
        | none =>
          cases hf : Sve.execFp? op s with
          | some s' =>
            have hp := sve_execFp?_pres op s s' hf
            exact ⟨hp.1, hp.2.1, hp.2.2 ▸ keepsFrozen_refl _⟩
          | none => exact ⟨rfl, rfl, keepsFrozen_refl _⟩

private theorem execStr_pres (sz : MemWidth) (rt : Reg) (addr : AddrMode) (s : State) :
    (execStr sz rt addr s).exclFails = s.exclFails ∧
    (execStr sz rt addr s).dit = s.dit ∧
    KeepsFrozen s.mem (execStr sz rt addr s).mem := by
  dsimp only [execStr]
  cases hsp : checkAddrSPAligned s addr
  · exact ⟨rfl, rfl, keepsFrozen_refl _⟩
  · cases hcw : s.mem.canWrite (s.untagDataAddr (evalAddrMode s addr).1) sz.bytes
    · exact ⟨rfl, rfl, keepsFrozen_refl _⟩
    · simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte]
      have hk := writeSized_keepsFrozen (s.readReg64 rt) hcw
      cases (evalAddrMode s addr).2 <;> exact ⟨rfl, rfl, hk⟩

private theorem execStp_pres (w : Width) (rt1 rt2 : Reg) (addr : AddrMode) (s : State) :
    (execStp w rt1 rt2 addr s).exclFails = s.exclFails ∧
    (execStp w rt1 rt2 addr s).dit = s.dit ∧
    KeepsFrozen s.mem (execStp w rt1 rt2 addr s).mem := by
  dsimp only [execStp]
  cases hsp : checkAddrSPAligned s addr with
  | false => exact ⟨rfl, rfl, keepsFrozen_refl _⟩
  | true =>
    simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte]
    cases w with
    | W32 =>
      cases hcw1 : s.mem.canWrite (s.untagDataAddr (evalAddrMode s addr).1) 4 with
      | false => simp only [MemWidth.bytes, Bool.false_and, Bool.not_false, ↓reduceIte]; exact ⟨rfl, rfl, keepsFrozen_refl _⟩
      | true =>
        cases hcw2 : s.mem.canWrite (s.untagDataAddr ((evalAddrMode s addr).1 + 4#64)) 4 with
        | false => simp only [Bool.and_false, Bool.not_false, ↓reduceIte]; exact ⟨rfl, rfl, keepsFrozen_refl _⟩
        | true =>
          simp only [Bool.and_self, Bool.not_true, Bool.false_eq_true, ↓reduceIte]
          have hk1 := writeSized_keepsFrozen (sz := .W32) (s.readReg64 rt1) hcw1
          have hk2 := writeSized_keepsFrozen (sz := .W32)
            (m := s.mem.writeSized .W32 (s.untagDataAddr (evalAddrMode s addr).1) (s.readReg64 rt1))
            (s.readReg64 rt2)
            (by rw [canWrite_congr_perm (writeSized_perm_eq _ _ _ _)]; exact hcw2)
          have hk := keepsFrozen_trans hk1 hk2
          cases (evalAddrMode s addr).2 <;> exact ⟨rfl, rfl, hk⟩
    | W64 =>
      cases hcw1 : s.mem.canWrite (s.untagDataAddr (evalAddrMode s addr).1) 8 with
      | false => simp only [MemWidth.bytes, Bool.false_and, Bool.not_false, ↓reduceIte]; exact ⟨rfl, rfl, keepsFrozen_refl _⟩
      | true =>
        cases hcw2 : s.mem.canWrite (s.untagDataAddr ((evalAddrMode s addr).1 + 8#64)) 8 with
        | false => simp only [Bool.and_false, Bool.not_false, ↓reduceIte]; exact ⟨rfl, rfl, keepsFrozen_refl _⟩
        | true =>
          simp only [Bool.and_self, Bool.not_true, Bool.false_eq_true, ↓reduceIte]
          have hk1 := writeSized_keepsFrozen (sz := .X64) (s.readReg64 rt1) hcw1
          have hk2 := writeSized_keepsFrozen (sz := .X64)
            (m := s.mem.writeSized .X64 (s.untagDataAddr (evalAddrMode s addr).1) (s.readReg64 rt1))
            (s.readReg64 rt2)
            (by rw [canWrite_congr_perm (writeSized_perm_eq _ _ _ _)]; exact hcw2)
          have hk := keepsFrozen_trans hk1 hk2
          cases (evalAddrMode s addr).2 <;> exact ⟨rfl, rfl, hk⟩

private theorem execLdr_pres (w : Width) (sz : MemWidth) (signed : Bool) (rt : Reg) (addr : AddrMode) (s : State) :
    (execLdr w sz signed rt addr s).exclFails = s.exclFails ∧
    (execLdr w sz signed rt addr s).dit = s.dit ∧
    (execLdr w sz signed rt addr s).mem = s.mem := by
  show Pres3 s (execLdr w sz signed rt addr s)
  delta execLdr; dsimp only []
  refine pres3_ite (pres3_setStatus (pres3_refl s)) ?_
  refine pres3_ite (pres3_setStatus (pres3_refl s)) ?_
  cases (evalAddrMode s addr).2 with
  | none => exact pres3_advancePC (pres3_writeReg (pres3_refl s))
  | some p => exact pres3_advancePC (pres3_writeReg (pres3_writeReg64 (pres3_refl s)))

private theorem execLdrLit_pres (w : Width) (sz : MemWidth) (signed : Bool) (rt : Reg) (offset : BitVec 64) (s : State) :
    (execLdrLit w sz signed rt offset s).exclFails = s.exclFails ∧
    (execLdrLit w sz signed rt offset s).dit = s.dit ∧
    (execLdrLit w sz signed rt offset s).mem = s.mem := by
  show Pres3 s (execLdrLit w sz signed rt offset s)
  delta execLdrLit
  exact pres3_ite (pres3_setStatus (pres3_refl s)) (pres3_advancePC (pres3_writeReg (pres3_refl s)))

private theorem execCondCompare_pres (w : Width) (isSub isImm : Bool) (rn : Reg) (rhs : BitVec 64)
    (rm : Reg) (nzcv : BitVec 4) (cond : CondCode) (s : State) :
    (execCondCompare w isSub isImm rn rhs rm nzcv cond s).exclFails = s.exclFails ∧
    (execCondCompare w isSub isImm rn rhs rm nzcv cond s).dit = s.dit ∧
    (execCondCompare w isSub isImm rn rhs rm nzcv cond s).mem = s.mem := by
  dsimp only [execCondCompare]
  cases ConditionHolds cond s.pstate
  · exact ⟨rfl, rfl, rfl⟩
  · simp only [↓reduceIte]
    cases (evalAddSub w (if isSub = true then .SUBS else .ADDS) (s.readReg w rn)
        (if isImm = true then rhs else s.readReg w rm) none).2 <;>
      exact ⟨rfl, rfl, rfl⟩

private theorem execLdp_pres (w : Width) (signed : Bool) (rt1 rt2 : Reg) (addr : AddrMode) (s : State) :
    (execLdp w signed rt1 rt2 addr s).exclFails = s.exclFails ∧
    (execLdp w signed rt1 rt2 addr s).dit = s.dit ∧
    (execLdp w signed rt1 rt2 addr s).mem = s.mem := by
  show Pres3 s (execLdp w signed rt1 rt2 addr s)
  delta execLdp; dsimp only []
  refine pres3_ite (pres3_setStatus (pres3_refl s)) ?_
  refine pres3_ite (pres3_setStatus (pres3_refl s)) ?_
  cases (evalAddrMode s addr).2 with
  | none => exact pres3_advancePC (pres3_writeReg (pres3_writeReg (pres3_refl s)))
  | some p => exact pres3_advancePC (pres3_writeReg (pres3_writeReg (pres3_writeReg64 (pres3_refl s))))

private theorem simdLoadRegs_pres (sz : SimdMemSize) (m : Memory) :
    ∀ (n : Nat) (v : BitVec 5) (ea : BitVec 64) (s : State),
      (simdLoadRegs sz m n v ea s).exclFails = s.exclFails ∧
      (simdLoadRegs sz m n v ea s).dit = s.dit ∧
      (simdLoadRegs sz m n v ea s).mem = s.mem
  | 0, _, _, _ => ⟨rfl, rfl, rfl⟩
  | n + 1, v, ea, s => by
    unfold simdLoadRegs
    cases sz <;> exact simdLoadRegs_pres _ m n (v + 1#5) (ea + BitVec.ofNat 64 _) _

private theorem simdLoadRegsUntag_pres (untag : BitVec 64 → BitVec 64) (sz : SimdMemSize) (m : Memory) :
    ∀ (n : Nat) (v : BitVec 5) (ea : BitVec 64) (s : State),
      (simdLoadRegsUntag untag sz m n v ea s).exclFails = s.exclFails ∧
      (simdLoadRegsUntag untag sz m n v ea s).dit = s.dit ∧
      (simdLoadRegsUntag untag sz m n v ea s).mem = s.mem
  | 0, _, _, _ => ⟨rfl, rfl, rfl⟩
  | n + 1, v, ea, s => by
    unfold simdLoadRegsUntag
    cases sz <;> exact simdLoadRegsUntag_pres untag _ m n (v + 1#5) (ea + BitVec.ofNat 64 _) _

private theorem applySimdResult_exclFails (s : State) (rd : VReg) (res : Except String (BitVec 128)) :
    (applySimdResult s rd res).exclFails = s.exclFails := by cases res <;> rfl

private theorem applySimdResult_dit (s : State) (rd : VReg) (res : Except String (BitVec 128)) :
    (applySimdResult s rd res).dit = s.dit := by cases res <;> rfl

private theorem applySimdResult_mem (s : State) (rd : VReg) (res : Except String (BitVec 128)) :
    (applySimdResult s rd res).mem = s.mem := by cases res <;> rfl

private theorem pres3_mk {s s' : State} (h1 : s'.exclFails = s.exclFails)
    (h2 : s'.dit = s.dit) (h3 : s'.mem = s.mem) : Pres3 s s' :=
  ⟨h1, h2, h3⟩
private theorem pres3_applySimdResult {s s' : State} {r : VReg} {res : Except String (BitVec 128)}
    (h : Pres3 s s') : Pres3 s (applySimdResult s' r res) :=
  ⟨(applySimdResult_exclFails s' r res).trans h.1, (applySimdResult_dit s' r res).trans h.2.1,
    (applySimdResult_mem s' r res).trans h.2.2⟩
private theorem pres3_applySimdSatResult {s s' : State} {r : VReg}
    {res : Except String (BitVec 128)} {satFlags : Option (BitVec 32)}
    (h : Pres3 s s') : Pres3 s (applySimdSatResult s' r res satFlags) := by
  cases res <;> cases satFlags <;> exact h

private theorem pres3_to_body {inst : Instr} {s s' : State} (h : Pres3 s s') :
    (isStxrInstr inst = false → s'.exclFails = s.exclFails) ∧
    (isMsrDitInstr inst = false → s'.dit = s.dit) ∧
    KeepsFrozen s.mem s'.mem :=
  ⟨fun _ => h.1, fun _ => h.2.1, keepsFrozen_of_mem_eq h.2.2⟩

private theorem goal_ite {c : Prop} [Decidable c] {inst : Instr} {s s1 s2 : State}
    (h1 : c → (isStxrInstr inst = false → s1.exclFails = s.exclFails) ∧
              (isMsrDitInstr inst = false → s1.dit = s.dit) ∧ KeepsFrozen s.mem s1.mem)
    (h2 : ¬ c → (isStxrInstr inst = false → s2.exclFails = s.exclFails) ∧
                (isMsrDitInstr inst = false → s2.dit = s.dit) ∧ KeepsFrozen s.mem s2.mem) :
    (isStxrInstr inst = false → (if c then s1 else s2).exclFails = s.exclFails) ∧
    (isMsrDitInstr inst = false → (if c then s1 else s2).dit = s.dit) ∧
    KeepsFrozen s.mem (if c then s1 else s2).mem := by
  by_cases hc : c
  · simp only [hc, ↓reduceIte]; exact h1 hc
  · simp only [hc, ↓reduceIte]; exact h2 hc

private theorem pres3_to_goal {inst : Instr} {s : State} (h : Pres3 s (execInstPure inst s)) :
    (isStxrInstr inst = false → (execInstPure inst s).exclFails = s.exclFails) ∧
    (isMsrDitInstr inst = false → (execInstPure inst s).dit = s.dit) ∧
    KeepsFrozen s.mem (execInstPure inst s).mem :=
  pres3_to_body h

private theorem pres3_execAddSubImm (w : Width) (op : AddSubOp) (rd rn : Reg)
    (imm12 : BitVec 12) (shift12 : Bool) (s : State) :
    Pres3 s (execAddSubImm w op rd rn imm12 shift12 s) := by
  dsimp only [execAddSubImm]
  cases (evalAddSub w op (s.readReg w rn) _ none).2 <;>
    exact pres3_advancePC (by first | exact pres3_setPState (pres3_writeReg (pres3_refl s)) | exact pres3_writeReg (pres3_refl s))

private theorem pres3_execAddSubExt (w : Width) (op : AddSubOp) (rd rn rm : Reg)
    (ext : ExtendType) (amount : Nat) (s : State) :
    Pres3 s (execAddSubExt w op rd rn rm ext amount s) := by
  dsimp only [execAddSubExt]
  cases (evalAddSub w op (s.readReg w rn) _ none).2 <;>
    exact pres3_advancePC (by first | exact pres3_setPState (pres3_writeReg (pres3_refl s)) | exact pres3_writeReg (pres3_refl s))

private theorem pres3_execAddSubShift (w : Width) (op : AddSubOp) (rd rn rm : Reg)
    (shift : ShiftType) (amount : Nat) (s : State) :
    Pres3 s (execAddSubShift w op rd rn rm shift amount s) := by
  dsimp only [execAddSubShift]
  cases (evalAddSub w op (s.readReg w rn) _ none).2 <;>
    exact pres3_advancePC (by first | exact pres3_setPState (pres3_writeReg (pres3_refl s)) | exact pres3_writeReg (pres3_refl s))

private theorem pres3_execAddSubCarry (w : Width) (op : AddSubOp) (rd rn rm : Reg) (s : State) :
    Pres3 s (execAddSubCarry w op rd rn rm s) := by
  dsimp only [execAddSubCarry]
  cases (evalAddSub w op (s.readReg w rn) (s.readReg w rm) (some s.pstate.c)).2 <;>
    exact pres3_advancePC (by first | exact pres3_setPState (pres3_writeReg (pres3_refl s)) | exact pres3_writeReg (pres3_refl s))

private theorem pres3_execLogicalImm (w : Width) (op : LogicalOp) (rd rn : Reg)
    (mask : BitVec 64) (s : State) :
    Pres3 s (execLogicalImm w op rd rn mask s) := by
  dsimp only [execLogicalImm]
  cases (evalLogical w op (s.readReg w rn) mask s.pstate).2 <;>
    exact pres3_advancePC (by first | exact pres3_setPState (pres3_writeReg (pres3_refl s)) | exact pres3_writeReg (pres3_refl s))

private theorem pres3_execLogicalShift (w : Width) (op : LogicalOp) (rd rn rm : Reg)
    (shift : ShiftType) (amount : Nat) (s : State) :
    Pres3 s (execLogicalShift w op rd rn rm shift amount s) := by
  dsimp only [execLogicalShift]
  cases (evalLogical w op (s.readReg w rn) _ s.pstate).2 <;>
    exact pres3_advancePC (by first | exact pres3_setPState (pres3_writeReg (pres3_refl s)) | exact pres3_writeReg (pres3_refl s))

private theorem pres3_execMoveWide (w : Width) (op : MoveWideOp) (rd : Reg)
    (imm16 : BitVec 16) (hw : Nat) (s : State) :
    Pres3 s (execMoveWide w op rd imm16 hw s) :=
  pres3_advancePC (pres3_writeReg (pres3_refl s))

private theorem pres3_execBitfield (w : Width) (op : BitfieldOp) (rd rn : Reg)
    (immr imms : Nat) (s : State) :
    Pres3 s (execBitfield w op rd rn immr imms s) :=
  pres3_advancePC (pres3_writeReg (pres3_refl s))

private theorem pres3_execCondSelect (w : Width) (op : CondSelectOp) (rd rn rm : Reg)
    (cond : CondCode) (s : State) :
    Pres3 s (execCondSelect w op rd rn rm cond s) :=
  pres3_advancePC (pres3_writeReg (pres3_refl s))

private theorem pres3_execDataProc1 (w : Width) (op : DataProc1Op) (rd rn : Reg) (s : State) :
    Pres3 s (execDataProc1 w op rd rn s) :=
  pres3_advancePC (pres3_writeReg (pres3_refl s))

private theorem pres3_execDataProc2 (w : Width) (op : DataProc2Op) (rd rn rm : Reg) (s : State) :
    Pres3 s (execDataProc2 w op rd rn rm s) :=
  pres3_advancePC (pres3_writeReg (pres3_refl s))

private theorem pres3_execDataProc3 (w : Width) (op : DataProc3Op) (rd rn rm ra : Reg) (s : State) :
    Pres3 s (execDataProc3 w op rd rn rm ra s) :=
  pres3_advancePC (pres3_writeReg (pres3_refl s))

private def PresKF (s s' : State) : Prop :=
  s'.exclFails = s.exclFails ∧ s'.dit = s.dit ∧ KeepsFrozen s.mem s'.mem

private theorem presKF_refl (s : State) : PresKF s s := ⟨rfl, rfl, keepsFrozen_refl _⟩
private theorem presKF_setMem {s : State} {m : Memory} (h : KeepsFrozen s.mem m) :
    PresKF s (s.setMem m) := ⟨rfl, rfl, h⟩
private theorem presKF_advancePC {s s' : State} (h : PresKF s s') : PresKF s s'.advancePC := h
private theorem presKF_writeReg {s s' : State} {w : RegWidth} {r : Reg} {v : BitVec 64}
    (h : PresKF s s') : PresKF s (s'.writeReg w r v) :=
  ⟨(writeReg_exclFails s' w r v).trans h.1, (writeReg_dit' s' w r v).trans h.2.1,
    (writeReg_mem' s' w r v) ▸ h.2.2⟩
private theorem presKF_ite {c : Prop} [Decidable c] {s s1 s2 : State}
    (h1 : PresKF s s1) (h2 : PresKF s s2) : PresKF s (if c then s1 else s2) := by
  by_cases hc : c
  · simp only [hc, ↓reduceIte]; exact h1
  · simp only [hc, ↓reduceIte]; exact h2
private theorem keepsFrozen_fst_ite {c : Prop} [Decidable c] {m : Memory} {a b : Memory × BitVec 64}
    (h1 : c → KeepsFrozen m a.1) (h2 : ¬ c → KeepsFrozen m b.1) :
    KeepsFrozen m (if c then a else b).1 := by
  by_cases hc : c
  · simp only [hc, ↓reduceIte]; exact h1 hc
  · simp only [hc, ↓reduceIte]; exact h2 hc

private theorem presKF_to_body {inst : Instr} {s s' : State} (h : PresKF s s') :
    (isStxrInstr inst = false → s'.exclFails = s.exclFails) ∧
    (isMsrDitInstr inst = false → s'.dit = s.dit) ∧
    KeepsFrozen s.mem s'.mem :=
  ⟨fun _ => h.1, fun _ => h.2.1, h.2.2⟩

private theorem execInstPure_simdLdStSingle_pres
    (isLoad q postIdx : Bool) (selem : Nat) (rm : VReg) (scale : BitVec 2)
    (sBit : Bool) (size : BitVec 2) (rn : Reg) (vt : VReg) (s : State) :
    (isStxrInstr (.simdLdStSingle isLoad q postIdx selem rm scale sBit size rn vt) = false →
      (execInstPure (.simdLdStSingle isLoad q postIdx selem rm scale sBit size rn vt) s).exclFails = s.exclFails) ∧
    (isMsrDitInstr (.simdLdStSingle isLoad q postIdx selem rm scale sBit size rn vt) = false →
      (execInstPure (.simdLdStSingle isLoad q postIdx selem rm scale sBit size rn vt) s).dit = s.dit) ∧
    KeepsFrozen s.mem (execInstPure (.simdLdStSingle isLoad q postIdx selem rm scale sBit size rn vt) s).mem := by
  delta execInstPure; dsimp only []
  refine goal_ite (fun _ => ⟨fun _ => rfl, fun _ => rfl, keepsFrozen_refl _⟩) fun hval => ?_
  refine goal_ite (fun _ => ⟨fun _ => rfl, fun _ => rfl, keepsFrozen_refl _⟩) fun _ => ?_
  cases isLoad with
  | false =>
    simp only [Bool.false_eq_true, ↓reduceIte]
    refine goal_ite (fun _ => ⟨fun _ => rfl, fun _ => rfl, keepsFrozen_refl _⟩) fun hcw => ?_
    have hselem : selem = 2 ∨ selem = 3 ∨ selem = 4 := by
      have h1 : (selem == 2 || selem == 3 || selem == 4) = true := by
        cases h : (selem == 2 || selem == 3 || selem == 4)
        · simp [h] at hval
        · rfl
      simp only [Bool.or_eq_true, beq_iff_eq] at h1
      rcases h1 with (h1 | h1) | h1
      · exact Or.inl h1
      · exact Or.inr (Or.inl h1)
      · exact Or.inr (Or.inr h1)
    have hcw' : simdCanWriteElems s (s.readReg64 rn) (simdLdStSingleWidth scale size).bytes selem = true :=
      eq_true_of_not_bang hcw
    have hk_one : ∀ (m : Memory) (ea val : BitVec 64),
        (∀ a, m.perm a = s.mem.perm a) →
        s.mem.canWrite ea (simdLdStSingleWidth scale size).bytes = true →
        KeepsFrozen m (m.writeSized (simdLdStSingleWidth scale size) ea val) ∧
        (∀ a, (m.writeSized (simdLdStSingleWidth scale size) ea val).perm a = s.mem.perm a) := by
      intro m ea val hperm hc
      have hcm : m.canWrite ea (simdLdStSingleWidth scale size).bytes = true := by
        rw [canWrite_congr_perm hperm]; exact hc
      exact ⟨writeSized_keepsFrozen val hcm,
        fun a => (writeSized_perm_eq m _ ea val a).trans (hperm a)⟩
    rcases hselem with rfl | rfl | rfl
    · have hle3 : ¬ (2 ≥ 3) := by decide
      have hle4 : ¬ (2 ≥ 4) := by decide
      simp only [hle3, hle4, ↓reduceIte]
      simp only [simdCanWriteElems, Bool.and_true, Bool.and_eq_true] at hcw'
      obtain ⟨hc0, hc1⟩ := hcw'
      obtain ⟨hk1, hp1⟩ := hk_one s.mem _ _ (fun _ => rfl) hc0
      obtain ⟨hk2, _⟩ := hk_one _ _ _ hp1 hc1
      cases postIdx <;> simp only [Bool.false_eq_true, ↓reduceIte] <;>
        exact ⟨fun _ => rfl, fun _ => rfl, keepsFrozen_trans hk1 hk2⟩
    · have hge3 : (3 ≥ 3) := by decide
      have hle4 : ¬ (3 ≥ 4) := by decide
      simp only [hge3, hle4, ↓reduceIte]
      simp only [simdCanWriteElems, Bool.and_true, Bool.and_eq_true] at hcw'
      obtain ⟨hc0, hc1, hc2⟩ := hcw'
      obtain ⟨hk1, hp1⟩ := hk_one s.mem _ _ (fun _ => rfl) hc0
      obtain ⟨hk2, hp2⟩ := hk_one _ _ _ hp1 hc1
      obtain ⟨hk3, _⟩ := hk_one _ _ _ hp2 hc2
      cases postIdx <;> simp only [Bool.false_eq_true, ↓reduceIte] <;>
        exact ⟨fun _ => rfl, fun _ => rfl, keepsFrozen_trans (keepsFrozen_trans hk1 hk2) hk3⟩
    · have hge3 : (4 ≥ 3) := by decide
      have hge4 : (4 ≥ 4) := by decide
      simp only [hge3, hge4, ↓reduceIte]
      simp only [simdCanWriteElems, Bool.and_true, Bool.and_eq_true] at hcw'
      obtain ⟨hc0, hc1, hc2, hc3⟩ := hcw'
      obtain ⟨hk1, hp1⟩ := hk_one s.mem _ _ (fun _ => rfl) hc0
      obtain ⟨hk2, hp2⟩ := hk_one _ _ _ hp1 hc1
      obtain ⟨hk3, hp3⟩ := hk_one _ _ _ hp2 hc2
      obtain ⟨hk4, _⟩ := hk_one _ _ _ hp3 hc3
      cases postIdx <;> simp only [Bool.false_eq_true, ↓reduceIte] <;>
        exact ⟨fun _ => rfl, fun _ => rfl,
          keepsFrozen_trans (keepsFrozen_trans (keepsFrozen_trans hk1 hk2) hk3) hk4⟩
  | true =>
    simp only [↓reduceIte]
    refine pres3_to_body ?_
    repeat' (first
      | with_reducible exact pres3_refl s
      | with_reducible refine pres3_advancePC ?_
      | with_reducible refine pres3_setStatus ?_
      | with_reducible refine pres3_writeReg64 ?_
      | with_reducible refine pres3_writeVReg128 ?_
      | with_reducible refine pres3_ite ?_ ?_)

/-- Combined architectural preservation across all `Arm64.Instr` constructors:
    - non-`STXR`/`STXP` instructions preserve `exclFails`;
    - non-`MSR DIT` instructions preserve `dit`;
    - every instruction preserves all frozen (`Perm.rx` / `Perm.ro`) memory cells (`KeepsFrozen`). -/
private theorem execInstPure_exclFails_dit_keepsFrozen (inst : Instr) (s : State) :
    (isStxrInstr inst = false → (execInstPure inst s).exclFails = s.exclFails) ∧
    (isMsrDitInstr inst = false → (execInstPure inst s).dit = s.dit) ∧
    KeepsFrozen s.mem (execInstPure inst s).mem := by
  cases inst
  case addSubImm w op rd rn imm12 shift12 => exact pres3_to_goal (pres3_execAddSubImm w op rd rn imm12 shift12 s)
  case addSubExt w op rd rn rm ext amount => exact pres3_to_goal (pres3_execAddSubExt w op rd rn rm ext amount s)
  case addSubShift w op rd rn rm shift amount => exact pres3_to_goal (pres3_execAddSubShift w op rd rn rm shift amount s)
  case addSubCarry w op rd rn rm => exact pres3_to_goal (pres3_execAddSubCarry w op rd rn rm s)
  case logicalImm w op rd rn mask => exact pres3_to_goal (pres3_execLogicalImm w op rd rn mask s)
  case logicalShift w op rd rn rm shift amount => exact pres3_to_goal (pres3_execLogicalShift w op rd rn rm shift amount s)
  case moveWide w op rd imm16 hw => exact pres3_to_goal (pres3_execMoveWide w op rd imm16 hw s)
  case bitfield w op rd rn immr imms => exact pres3_to_goal (pres3_execBitfield w op rd rn immr imms s)
  case condSelect w op rd rn rm cond => exact pres3_to_goal (pres3_execCondSelect w op rd rn rm cond s)
  case dataProc1 w op rd rn => exact pres3_to_goal (pres3_execDataProc1 w op rd rn s)
  case dataProc2 w op rd rn rm => exact pres3_to_goal (pres3_execDataProc2 w op rd rn rm s)
  case dataProc3 w op rd rn rm ra => exact pres3_to_goal (pres3_execDataProc3 w op rd rn rm ra s)
  case condCompareReg w isSub rn rm nzcv cond =>
    have h := execCondCompare_pres w isSub false rn 0#64 rm nzcv cond s
    exact ⟨fun _ => h.1, fun _ => h.2.1, keepsFrozen_of_mem_eq h.2.2⟩
  case condCompareImm w isSub rn imm5 nzcv cond =>
    have h := execCondCompare_pres w isSub true rn (imm5.zeroExtend 64) .xzr nzcv cond s
    exact ⟨fun _ => h.1, fun _ => h.2.1, keepsFrozen_of_mem_eq h.2.2⟩
  case ldr w sz signed rt addr =>
    have h := execLdr_pres w sz signed rt addr s
    exact ⟨fun _ => h.1, fun _ => h.2.1, keepsFrozen_of_mem_eq h.2.2⟩
  case ldrLit w signed rt offset =>
    have h := execLdrLit_pres w (if signed then .W32 else (w : MemWidth)) signed rt offset s
    exact ⟨fun _ => h.1, fun _ => h.2.1, keepsFrozen_of_mem_eq h.2.2⟩
  case ldp w signed rt1 rt2 addr =>
    have h := execLdp_pres w signed rt1 rt2 addr s
    exact ⟨fun _ => h.1, fun _ => h.2.1, keepsFrozen_of_mem_eq h.2.2⟩
  case ldnp sz rn rt1 rt2 offset =>
    have h := execLdp_pres (match sz with | .X64 => .W64 | _ => .W32) false rt1 rt2 (.Offset rn offset) s
    exact ⟨fun _ => h.1, fun _ => h.2.1, keepsFrozen_of_mem_eq h.2.2⟩
  case str sz rt addr =>
    have h := execStr_pres sz rt addr s
    exact ⟨fun _ => h.1, fun _ => h.2.1, h.2.2⟩
  case stp w rt1 rt2 addr =>
    have h := execStp_pres w rt1 rt2 addr s
    exact ⟨fun _ => h.1, fun _ => h.2.1, h.2.2⟩
  case stnp sz rn rt1 rt2 offset =>
    have h := execStp_pres (match sz with | .X64 => .W64 | _ => .W32) rt1 rt2 (.Offset rn offset) s
    exact ⟨fun _ => h.1, fun _ => h.2.1, h.2.2⟩
  case ldarStlr sz isLoad rn rt =>
    delta execInstPure; dsimp only []
    cases checkRegSPAligned s rn
    · exact ⟨fun _ => rfl, fun _ => rfl, keepsFrozen_refl _⟩
    · cases sz.isAligned (s.untagDataAddr (s.readReg64 rn))
      · exact ⟨fun _ => rfl, fun _ => rfl, keepsFrozen_refl _⟩
      · cases isLoad
        · cases hcw : s.mem.canWrite (s.untagDataAddr (s.readReg64 rn)) sz.bytes
          · exact ⟨fun _ => rfl, fun _ => rfl, keepsFrozen_refl _⟩
          · simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte]
            exact ⟨fun _ => rfl, fun _ => rfl, writeSized_keepsFrozen _ hcw⟩
        · cases s.mem.canRead (s.untagDataAddr (s.readReg64 rn)) sz.bytes
          · exact ⟨fun _ => rfl, fun _ => rfl, keepsFrozen_refl _⟩
          · simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte]
            exact ⟨fun _ => by simp only [CpuState.advancePC, writeReg_exclFails],
              fun _ => by simp only [CpuState.advancePC, writeReg_dit'],
              by simp only [CpuState.advancePC, writeReg_mem']; exact keepsFrozen_refl _⟩
  case stxr sz rel rs rn rt =>
    delta execInstPure; dsimp only []
    refine ⟨(fun h => by cases h), ?_, ?_⟩
    · intro _
      repeat (first | split | exact writeReg_dit' .. | rfl)
    · cases checkRegSPAligned s rn
      · exact keepsFrozen_refl _
      · cases sz.isAligned (s.untagDataAddr (s.readReg64 rn))
        · exact keepsFrozen_refl _
        · cases hcw : s.mem.canWrite (s.untagDataAddr (s.readReg64 rn)) sz.bytes
          · exact keepsFrozen_refl _
          · simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte]
            split
            · simp only [CpuState.advancePC, CpuState.clearExclMon, writeReg_mem']
              exact keepsFrozen_refl _
            · split
              · exact keepsFrozen_refl _
              · split
                · simp only [CpuState.advancePC, CpuState.stepExclOracle,
                    CpuState.clearExclMon, writeReg_mem']
                  exact keepsFrozen_refl _
                · simp only [CpuState.advancePC, CpuState.stepExclOracle,
                    CpuState.storeMem, writeReg_mem']
                  exact writeSized_keepsFrozen _ hcw
  case stxp sz rel rs rn rt rt2 =>
    delta execInstPure; dsimp only []
    refine ⟨(fun h => by cases h), ?_, ?_⟩
    · intro _
      repeat (first | split | exact writeReg_dit' .. | rfl)
    · split
      · exact keepsFrozen_refl _
      · split
        · exact keepsFrozen_refl _
        · split
          · exact keepsFrozen_refl _
          · rename_i hcw
            have hcw' : s.mem.canWrite (s.untagDataAddr (s.readReg64 rn)) (sz.bytes + sz.bytes) = true := by
              simpa [Nat.two_mul] using eq_true_of_not_bang hcw
            rw [canWrite_split, Bool.and_eq_true] at hcw'
            split
            · simp only [CpuState.advancePC, CpuState.clearExclMon, writeReg_mem']
              exact keepsFrozen_refl _
            · split
              · exact keepsFrozen_refl _
              · split
                · simp only [CpuState.advancePC, CpuState.stepExclOracle,
                    CpuState.clearExclMon, writeReg_mem']
                  exact keepsFrozen_refl _
                · simp only [CpuState.advancePC, CpuState.stepExclOracle,
                    CpuState.storeMem, writeReg_mem']
                  have hk1 := writeSized_keepsFrozen (s.readReg64 rt) hcw'.1
                  have hk2 := writeSized_keepsFrozen (m := s.mem.writeSized sz (s.untagDataAddr (s.readReg64 rn)) (s.readReg64 rt))
                    (s.readReg64 rt2) (by rw [canWrite_congr_perm (writeSized_perm_eq _ _ _ _)]; exact hcw'.2)
                  exact keepsFrozen_trans hk1 hk2
  case cas sz acq rel rs rn rt =>
    delta execInstPure; dsimp only []
    refine goal_ite (fun _ => ⟨fun _ => rfl, fun _ => rfl, keepsFrozen_refl _⟩) fun _ => ?_
    refine goal_ite (fun _ => ⟨fun _ => rfl, fun _ => rfl, keepsFrozen_refl _⟩) fun _ => ?_
    refine goal_ite (fun _ => ⟨fun _ => rfl, fun _ => rfl, keepsFrozen_refl _⟩) fun _ => ?_
    refine goal_ite (fun _ => ⟨fun _ => rfl, fun _ => rfl, keepsFrozen_refl _⟩) fun hcrw => ?_
    have hcw : s.mem.canWrite (s.untagDataAddr (s.readReg64 rn)) sz.bytes = true :=
      (Bool.and_eq_true ..).mp (eq_true_of_not_bang hcrw) |>.2
    exact presKF_to_body (presKF_advancePC (presKF_writeReg
      (presKF_ite (presKF_setMem (writeSized_keepsFrozen _ hcw)) (presKF_refl s))))
  case casp sz acq rel rs rs2 rn rt rt2 =>
    delta execInstPure; dsimp only []
    refine goal_ite (fun _ => ⟨fun _ => rfl, fun _ => rfl, keepsFrozen_refl _⟩) fun _ => ?_
    refine goal_ite (fun _ => ⟨fun _ => rfl, fun _ => rfl, keepsFrozen_refl _⟩) fun _ => ?_
    refine goal_ite (fun _ => ⟨fun _ => rfl, fun _ => rfl, keepsFrozen_refl _⟩) fun _ => ?_
    refine goal_ite (fun _ => ⟨fun _ => rfl, fun _ => rfl, keepsFrozen_refl _⟩) fun hcrw => ?_
    have hcw' : s.mem.canWrite (s.untagDataAddr (s.readReg64 rn)) (sz.bytes + sz.bytes) = true := by
      have h2 := (Bool.and_eq_true ..).mp (eq_true_of_not_bang hcrw) |>.2
      simpa [Nat.two_mul] using h2
    rw [canWrite_split, Bool.and_eq_true] at hcw'
    have hk1 := writeSized_keepsFrozen (s.readReg64 rt) hcw'.1
    have hk2 := writeSized_keepsFrozen (m := s.mem.writeSized sz (s.untagDataAddr (s.readReg64 rn)) (s.readReg64 rt))
      (s.readReg64 rt2) (by rw [canWrite_congr_perm (writeSized_perm_eq _ _ _ _)]; exact hcw'.2)
    exact presKF_to_body (presKF_advancePC (presKF_writeReg (presKF_writeReg
      (presKF_ite (presKF_setMem (keepsFrozen_trans hk1 hk2)) (presKF_refl s)))))
  case atomicRmw op sz acq rel rs rn rt =>
    delta execInstPure; dsimp only []
    refine goal_ite (fun _ => ⟨fun _ => rfl, fun _ => rfl, keepsFrozen_refl _⟩) fun _ => ?_
    refine goal_ite (fun _ => ⟨fun _ => rfl, fun _ => rfl, keepsFrozen_refl _⟩) fun _ => ?_
    refine goal_ite (fun _ => ⟨fun _ => rfl, fun _ => rfl, keepsFrozen_refl _⟩) fun _ => ?_
    refine goal_ite (fun _ => ⟨fun _ => rfl, fun _ => rfl, keepsFrozen_refl _⟩) fun hcrw => ?_
    have hcw : s.mem.canWrite (s.untagDataAddr (s.readReg64 rn)) sz.bytes = true :=
      (Bool.and_eq_true ..).mp (eq_true_of_not_bang hcrw) |>.2
    exact presKF_to_body (presKF_advancePC (presKF_writeReg (presKF_setMem (writeSized_keepsFrozen _ hcw))))
  case ldapurStlur sz opc rn rt offset =>
    delta execInstPure; dsimp only []
    refine goal_ite (fun _ => ⟨fun _ => rfl, fun _ => rfl, keepsFrozen_refl _⟩) fun _ => ?_
    refine goal_ite (fun _ => ⟨fun _ => rfl, fun _ => rfl, keepsFrozen_refl _⟩) fun _ => ?_
    refine goal_ite (fun _ => ⟨fun _ => rfl, fun _ => rfl, keepsFrozen_refl _⟩) fun _ => ?_
    refine goal_ite (fun _ => ?_) (fun _ => ?_)
    · refine goal_ite (fun _ => ⟨fun _ => rfl, fun _ => rfl, keepsFrozen_refl _⟩) fun hcw => ?_
      exact ⟨fun _ => rfl, fun _ => rfl, writeSized_keepsFrozen _ (eq_true_of_not_bang hcw)⟩
    · refine pres3_to_body ?_
      repeat' (first
        | with_reducible refine pres3_ite ?_ ?_
        | with_reducible exact pres3_setStatus (pres3_refl s)
        | with_reducible exact pres3_advancePC (pres3_writeReg (pres3_refl s)))
  case ldrSimd sz vt addr =>
    refine pres3_to_goal ?_
    delta execInstPure; dsimp only []
    refine pres3_ite (pres3_setStatus (pres3_refl s)) ?_
    refine pres3_ite (pres3_setStatus (pres3_refl s)) ?_
    cases (evalAddrMode s addr).2 with
    | none => exact pres3_advancePC (pres3_writeVReg128 (pres3_refl s))
    | some _ => exact pres3_advancePC (pres3_writeVReg128 (pres3_writeReg64 (pres3_refl s)))
  case ldpSimd sz vt1 vt2 addr =>
    refine pres3_to_goal ?_
    delta execInstPure; dsimp only []
    refine pres3_ite (pres3_setStatus (pres3_refl s)) ?_
    refine pres3_ite (pres3_setStatus (pres3_refl s)) ?_
    cases (evalAddrMode s addr).2 with
    | none => exact pres3_advancePC (pres3_writeVReg128 (pres3_writeVReg128 (pres3_refl s)))
    | some _ => exact pres3_advancePC (pres3_writeVReg128 (pres3_writeVReg128 (pres3_writeReg64 (pres3_refl s))))
  case strSimd sz vt addr =>
    delta execInstPure; dsimp only []
    refine goal_ite (fun _ => ⟨fun _ => rfl, fun _ => rfl, keepsFrozen_refl _⟩) fun _ => ?_
    refine goal_ite (fun _ => ⟨fun _ => rfl, fun _ => rfl, keepsFrozen_refl _⟩) fun hcw => ?_
    have hk := writeSimdSized_keepsFrozen (s.readVReg128 vt) (eq_true_of_not_bang hcw)
    cases (evalAddrMode s addr).2 <;> exact ⟨fun _ => rfl, fun _ => rfl, hk⟩
  case stpSimd sz vt1 vt2 addr =>
    delta execInstPure; dsimp only []
    refine goal_ite (fun _ => ⟨fun _ => rfl, fun _ => rfl, keepsFrozen_refl _⟩) fun _ => ?_
    refine goal_ite (fun _ => ⟨fun _ => rfl, fun _ => rfl, keepsFrozen_refl _⟩) fun hcw => ?_
    have hcw' := (Bool.and_eq_true ..).mp (eq_true_of_not_bang hcw)
    have hk1 := writeSimdSized_keepsFrozen (s.readVReg128 vt1) hcw'.1
    have hk : KeepsFrozen s.mem _ :=
      keepsFrozen_trans hk1 (writeSimdSized_keepsFrozen (s.readVReg128 vt2)
        (by rw [canWrite_congr_perm (writeSimdSized_perm_eq _ _ _ _)]; exact hcw'.2))
    cases (evalAddrMode s addr).2 <;> exact ⟨fun _ => rfl, fun _ => rfl, hk⟩
  case stnpSimd sz vt1 vt2 rn offset =>
    delta execInstPure; dsimp only []
    refine goal_ite (fun _ => ⟨fun _ => rfl, fun _ => rfl, keepsFrozen_refl _⟩) fun _ => ?_
    refine goal_ite (fun _ => ⟨fun _ => rfl, fun _ => rfl, keepsFrozen_refl _⟩) fun hcw => ?_
    have hcw' := (Bool.and_eq_true ..).mp (eq_true_of_not_bang hcw)
    have hk1 := writeSimdSized_keepsFrozen (s.readVReg128 vt1) hcw'.1
    have hk2 := writeSimdSized_keepsFrozen (m := s.mem.writeSimdSized sz (s.untagDataAddr (s.readReg64 rn + offset)) (s.readVReg128 vt1))
      (s.readVReg128 vt2) (by rw [canWrite_congr_perm (writeSimdSized_perm_eq _ _ _ _)]; exact hcw'.2)
    exact ⟨fun _ => rfl, fun _ => rfl, keepsFrozen_trans hk1 hk2⟩
  case st1SinglePost q rm opcode sBit size rn vt =>
    delta execInstPure; dsimp only []
    refine goal_ite (fun _ => ⟨fun _ => rfl, fun _ => rfl, keepsFrozen_refl _⟩) fun _ => ?_
    refine goal_ite (fun _ => ⟨fun _ => rfl, fun _ => rfl, keepsFrozen_refl _⟩) fun _ => ?_
    refine goal_ite (fun _ => ⟨fun _ => rfl, fun _ => rfl, keepsFrozen_refl _⟩) fun hcw => ?_
    have hcw' := eq_true_of_not_bang hcw
    refine ⟨fun _ => rfl, fun _ => rfl, ?_⟩
    refine keepsFrozen_fst_ite (fun h0 => ?_) (fun h0 => ?_)
    · simp only [h0, ↓reduceIte] at hcw'
      exact write8_keepsFrozen_of_canWrite1 _ hcw'
    · refine keepsFrozen_fst_ite (fun h1 => ?_) (fun h1 => ?_)
      · simp only [h0, h1, ↓reduceIte] at hcw'
        exact write16_keepsFrozen _ hcw'
      · refine keepsFrozen_fst_ite (fun h2 => ?_) (fun h2 => ?_)
        · simp only [h0, h1, h2, ↓reduceIte] at hcw'
          exact write32_keepsFrozen _ hcw'
        · simp only [h0, h1, h2] at hcw'
          exact write64_keepsFrozen _ hcw'
  case simdLdSt1Single isLoad q postIdx rm opcode sBit size rn vt =>
    delta execInstPure; dsimp only []
    refine goal_ite (fun _ => ⟨fun _ => rfl, fun _ => rfl, keepsFrozen_refl _⟩) fun _ => ?_
    refine goal_ite (fun _ => ⟨fun _ => rfl, fun _ => rfl, keepsFrozen_refl _⟩) fun _ => ?_
    refine goal_ite (fun _ => ?_) (fun _ => ?_)
    · refine pres3_to_body ?_
      repeat' (first
        | with_reducible exact pres3_refl s
        | with_reducible refine pres3_advancePC ?_
        | with_reducible refine pres3_setStatus ?_
        | with_reducible refine pres3_writeReg64 ?_
        | with_reducible refine pres3_writeVReg128 ?_
        | with_reducible refine pres3_ite ?_ ?_)
    · refine goal_ite (fun _ => ⟨fun _ => rfl, fun _ => rfl, keepsFrozen_refl _⟩) fun hcw => ?_
      have hk : ∀ v, KeepsFrozen s.mem (s.mem.writeSized _ (s.untagDataAddr (s.readReg64 rn)) v) :=
        fun v => writeSized_keepsFrozen v (eq_true_of_not_bang hcw)
      exact goal_ite (fun _ => ⟨fun _ => rfl, fun _ => rfl, hk _⟩)
        (fun _ => ⟨fun _ => rfl, fun _ => rfl, hk _⟩)
  case simdLdStSingle isLoad q postIdx selem rm scale sBit size rn vt =>
    exact execInstPure_simdLdStSingle_pres isLoad q postIdx selem rm scale sBit size rn vt s
  case simdLdSt1Multi isLoad q _size nregs rn postIdx rm vt =>
    delta execInstPure; dsimp only []
    refine goal_ite (fun _ => ⟨fun _ => rfl, fun _ => rfl, keepsFrozen_refl _⟩) fun _ => ?_
    refine goal_ite (fun _ => ⟨fun _ => rfl, fun _ => rfl, keepsFrozen_refl _⟩) fun _ => ?_
    refine goal_ite (fun _ => ?_) (fun _ => ?_)
    · refine goal_ite (fun _ => ⟨fun _ => rfl, fun _ => rfl, keepsFrozen_refl _⟩) fun _ => ?_
      have hp : Pres3 s (simdLoadRegsUntag s.untagDataAddr (SimdMemSize.ofQ q) s.mem nregs vt (s.readReg64 rn) s) :=
        simdLoadRegsUntag_pres s.untagDataAddr (SimdMemSize.ofQ q) s.mem nregs vt (s.readReg64 rn) s
      exact goal_ite (fun _ => pres3_to_body (pres3_advancePC (pres3_writeReg64 hp)))
        (fun _ => pres3_to_body (pres3_advancePC hp))
    · refine goal_ite (fun _ => ⟨fun _ => rfl, fun _ => rfl, keepsFrozen_refl _⟩) fun hcw => ?_
      have hk := simdStoreRegsUntag_keepsFrozen s (SimdMemSize.ofQ q) s.readVReg128 nregs vt
        (s.readReg64 rn) s.mem (fun _ => rfl) (eq_true_of_not_bang hcw)
      exact goal_ite (fun _ => ⟨fun _ => rfl, fun _ => rfl, hk⟩)
        (fun _ => ⟨fun _ => rfl, fun _ => rfl, hk⟩)
  case simdLdStMulti isLoad q size selem rn postIdx rm vt =>
    delta execInstPure; dsimp only []
    refine goal_ite (fun _ => ⟨fun _ => rfl, fun _ => rfl, keepsFrozen_refl _⟩) fun _ => ?_
    refine goal_ite (fun _ => ⟨fun _ => rfl, fun _ => rfl, keepsFrozen_refl _⟩) fun _ => ?_
    refine goal_ite (fun _ => ?_) (fun _ => ?_)
    · refine pres3_to_body ?_
      repeat' (first
        | with_reducible exact pres3_refl s
        | with_reducible refine pres3_advancePC ?_
        | with_reducible refine pres3_setStatus ?_
        | with_reducible refine pres3_writeReg64 ?_
        | with_reducible refine pres3_writeVReg128 ?_
        | with_reducible refine pres3_ite ?_ ?_
        | with_reducible exact pres3_mk rfl rfl rfl)
    · refine goal_ite (fun _ => ⟨fun _ => rfl, fun _ => rfl, keepsFrozen_refl _⟩) fun hcw => ?_
      have hk := simdStoreRegsUntag_keepsFrozen s (SimdMemSize.ofQ q)
        (simdInterleaveChunk q size selem vt s.readVReg128) selem vt (s.readReg64 rn) s.mem
        (fun _ => rfl) (eq_true_of_not_bang hcw)
      refine goal_ite (fun _ => ?_) (fun _ => ⟨fun _ => rfl, fun _ => rfl, hk⟩)
      exact ⟨fun _ => by simp only [advancePC_exclFails, writeReg64_exclFails, CpuState.storeMem],
        fun _ => by simp only [advancePC_dit, writeReg64_dit', CpuState.storeMem],
        by rw [CpuState.advancePC, writeReg64_mem']; exact hk⟩
  case dcZva rt =>
    delta execInstPure; dsimp only []
    cases hcw : s.mem.canWrite (s.untagDataAddr (s.readReg64 rt) &&& s.zvaGranule.alignMask) s.zvaGranule.bytes
    · exact ⟨fun _ => rfl, fun _ => rfl, keepsFrozen_refl _⟩
    · simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte]
      have hcw' : s.mem.canWrite (s.untagDataAddr (s.readReg64 rt) &&& s.zvaGranule.alignMask)
          (s.zvaGranule.quads * SimdMemSize.Q128.bytes) = true := by
        cases hzg : s.zvaGranule <;>
          simpa [hzg, AsmCore.CacheLineSize.quads, AsmCore.CacheLineSize.bytes, SimdMemSize.bytes] using hcw
      have hk := simdStoreRegs_keepsFrozen .Q128 (fun _ => 0#128) s.zvaGranule.quads 0#5
        (s.untagDataAddr (s.readReg64 rt) &&& s.zvaGranule.alignMask) s.mem hcw'
      exact ⟨fun _ => rfl, fun _ => rfl, hk⟩
  case sysReg isRead sysreg rt =>
    by_cases h6 : sysreg = 0x5a15#15
    · subst h6
      cases isRead
      · delta execInstPure; dsimp only []
        simp only [show (0x5a15#15 == 0x5e82#15) = false by decide,
          show (0x5a15#15 == 0x5a10#15) = false by decide,
          show (0x5a15#15 == 0x5a20#15) = false by decide,
          show (0x5a15#15 == 0x5a21#15) = false by decide,
          show (0x5a15#15 == 0x5807#15) = false by decide,
          show (0x5a15#15 == 0x5801#15) = false by decide,
          beq_self_eq_true, Bool.false_eq_true, ↓reduceIte]
        exact goal_ite
          (fun _ => ⟨fun _ => rfl, (fun hnot => by cases hnot), keepsFrozen_refl _⟩)
          (fun _ => ⟨fun _ => rfl, (fun hnot => by cases hnot), keepsFrozen_refl _⟩)
      · refine pres3_to_goal ?_
        delta execInstPure; dsimp only []
        simp only [show (0x5a15#15 == 0x5e82#15) = false by decide,
          show (0x5a15#15 == 0x5a10#15) = false by decide,
          show (0x5a15#15 == 0x5a20#15) = false by decide,
          show (0x5a15#15 == 0x5a21#15) = false by decide,
          show (0x5a15#15 == 0x5807#15) = false by decide,
          show (0x5a15#15 == 0x5801#15) = false by decide,
          beq_self_eq_true, Bool.false_eq_true, ↓reduceIte]
        exact pres3_ite (pres3_setStatus (pres3_refl s)) (pres3_advancePC (pres3_writeReg64 (pres3_refl s)))
    · refine pres3_to_goal ?_
      delta execInstPure; dsimp only []
      have h6' : (sysreg == 0x5a15#15) = false := beq_false_of_ne h6
      simp only [h6', Bool.false_eq_true, ↓reduceIte]
      repeat' (first
        | with_reducible exact pres3_refl s
        | with_reducible refine pres3_advancePC ?_
        | with_reducible refine pres3_setPState ?_
        | with_reducible refine pres3_setFpsr ?_
        | with_reducible refine pres3_setFpcr ?_
        | with_reducible refine pres3_writeReg64 ?_
        | with_reducible refine pres3_ite ?_ ?_
        | exact ⟨rfl, rfl, rfl⟩)
  case msrDitImm imm4 =>
    delta execInstPure; dsimp only []
    exact goal_ite
      (fun _ => ⟨fun _ => rfl, (fun h => by cases h), keepsFrozen_refl _⟩)
      (fun _ => ⟨fun _ => rfl, (fun h => by cases h), keepsFrozen_refl _⟩)
  case sve op =>
    have h := execSveInst_pres op s
    exact ⟨fun _ => h.1, fun _ => h.2.1, h.2.2⟩
  case simdThreeSame q u size rm opcode rn rd =>
    refine pres3_to_goal ?_
    delta execInstPure; dsimp only []
    refine pres3_ite ?_ ?_
    · cases u
      · rcases size with ⟨⟨_ | _ | _ | _ | _, hlt⟩⟩
        · exact ⟨rfl, rfl, rfl⟩
        · exact ⟨rfl, rfl, rfl⟩
        · exact ⟨rfl, rfl, rfl⟩
        · exact ⟨rfl, rfl, rfl⟩
        · omega
      · rcases size with ⟨⟨_ | _ | _ | _ | _, hlt⟩⟩
        · exact ⟨rfl, rfl, rfl⟩
        · exact ⟨rfl, rfl, rfl⟩
        · exact pres3_applySimdSatResult (pres3_refl s)
        · exact pres3_applySimdSatResult (pres3_refl s)
        · omega
    · repeat' (first
        | with_reducible refine pres3_ite ?_ ?_
        | with_reducible refine pres3_applySimdSatResult (pres3_refl s)
        | with_reducible refine pres3_advancePC (pres3_writeVReg128 (pres3_refl s)))
  case simdElem op =>
    refine pres3_to_goal ?_
    delta execInstPure; dsimp only []
    split
    · exact pres3_setStatus (pres3_refl s)
    · exact pres3_ite (pres3_setStatus (pres3_refl s)) (pres3_applySimdSatResult (pres3_refl s))
  case simdScalar op =>
    refine pres3_to_goal ?_
    delta execInstPure; dsimp only []
    exact pres3_ite (pres3_setStatus (pres3_refl s)) (pres3_applySimdSatResult (pres3_refl s))
  all_goals
    refine pres3_to_goal ?_
    delta execInstPure; dsimp (config := { zeta := false }) only []
    repeat' (first
      | with_reducible exact pres3_refl s
      | with_reducible refine pres3_advancePC ?_
      | with_reducible refine pres3_setPC ?_
      | with_reducible refine pres3_setStatus ?_
      | with_reducible refine pres3_setPState ?_
      | with_reducible refine pres3_setFpsr ?_
      | with_reducible refine pres3_setFpcr ?_
      | with_reducible refine pres3_orFpsr ?_
      | with_reducible refine pres3_writeReg ?_
      | with_reducible refine pres3_writeReg64 ?_
      | with_reducible refine pres3_writeReg32 ?_
      | with_reducible refine pres3_writeVReg128 ?_
      | with_reducible refine pres3_writeVReg64 ?_
      | with_reducible refine pres3_writeVReg32 ?_
      | with_reducible refine pres3_applySimdResult ?_
      | with_reducible refine pres3_applySimdSatResult ?_
      | with_reducible refine pres3_ite ?_ ?_
      | with_reducible refine pres3_cond ?_ ?_
      | with_reducible exact pres3_mk rfl rfl rfl
      | split)

private theorem dispatch_of_all {table : List (BitVec 64 × Syscall.SyscallRel)}
    {P : State → State → Prop} {s sRaw : State}
    (hall : ∀ p ∈ table, ∀ s s', p.2 s s' → P s s')
    (hunmod : P s (s.setStatus (.Exception "unmodeled syscall (svc)")))
    (h : Syscall.dispatch table s sRaw) :
    P s sRaw := by
  unfold Syscall.dispatch at h
  cases hf : table.find? _ with
  | none => rw [hf] at h; exact h ▸ hunmod
  | some p =>
    rw [hf] at h
    exact hall p (List.mem_of_find?_eq_some hf) s sRaw h

private theorem exists_of_ite_prop {c : Prop} [Decidable c] {P Q R : Prop}
    (h1 : P → R) (h2 : Q → R) : (if c then P else Q) → R := by
  intro h; split at h
  · exact h1 h
  · exact h2 h

private theorem exists_of_or {P Q R : Prop} (h1 : P → R) (h2 : Q → R) : (P ∨ Q) → R :=
  fun h => Or.elim h h1 h2

private theorem exists_of_and_right {P Q R : Prop} (h2 : Q → R) : (P ∧ Q) → R :=
  fun h => h2 h.2

private theorem exists_of_exists {α : Type} {P : α → Prop} {R : Prop}
    (h1 : ∀ x, P x → R) : (∃ x, P x) → R := by
  intro h; obtain ⟨x, hx⟩ := h; exact h1 x hx

private theorem execMremapRel_exists (abi : AsmCore.SyscallAbi) (args : AsmCore.SyscallArgs)
    (mem : Memory) (os : LinuxOsState) (post : AsmCore.SyscallResult → Prop)
    (h : AsmCore.execMremapRel abi args mem os post) : ∃ r, post r := by
  delta AsmCore.execMremapRel at h; dsimp only [] at h
  revert h
  repeat' (first
    | refine exists_of_ite_prop ?_ ?_
    | refine exists_of_or ?_ ?_
    | refine exists_of_and_right ?_
    | refine exists_of_exists fun _ => ?_
    | exact fun h => ⟨_, h⟩)

private theorem execMmapRel_exists (abi : AsmCore.SyscallAbi) (args : AsmCore.SyscallArgs)
    (mem : Memory) (os : LinuxOsState) (post : AsmCore.SyscallResult → Prop)
    (h : AsmCore.execMmapRel abi args mem os post) : ∃ r, post r := by
  delta AsmCore.execMmapRel at h; dsimp only [] at h
  revert h
  repeat' (first
    | refine exists_of_ite_prop ?_ ?_
    | refine exists_of_or ?_ ?_
    | refine exists_of_and_right ?_
    | refine exists_of_exists fun _ => ?_
    | exact fun h => ⟨_, h⟩)

private theorem execClockGettimeRel_exists (abi : AsmCore.SyscallAbi) (args : AsmCore.SyscallArgs)
    (mem : Memory) (os : LinuxOsState) (post : AsmCore.SyscallResult → Prop)
    (h : AsmCore.execClockGettimeRel abi args mem os post) : ∃ r, post r := by
  delta AsmCore.execClockGettimeRel at h; dsimp only [] at h
  revert h
  repeat' (first
    | refine exists_of_ite_prop ?_ ?_
    | refine exists_of_or ?_ ?_
    | refine exists_of_and_right ?_
    | refine exists_of_exists fun _ => ?_
    | exact fun h => ⟨_, h⟩)

private theorem execGetrandomRel_exists (abi : AsmCore.SyscallAbi) (args : AsmCore.SyscallArgs)
    (mem : Memory) (os : LinuxOsState) (post : AsmCore.SyscallResult → Prop)
    (h : AsmCore.execGetrandomRel abi args mem os post) : ∃ r, post r := by
  delta AsmCore.execGetrandomRel at h; dsimp only [] at h
  revert h
  repeat' (first
    | refine exists_of_ite_prop ?_ ?_
    | refine exists_of_or ?_ ?_
    | refine exists_of_and_right ?_
    | refine exists_of_exists fun _ => ?_
    | exact fun h => ⟨_, h⟩)

private theorem execSchedGetaffinityRel_exists (abi : AsmCore.SyscallAbi) (args : AsmCore.SyscallArgs)
    (mem : Memory) (os : LinuxOsState) (post : AsmCore.SyscallResult → Prop)
    (h : AsmCore.execSchedGetaffinityRel abi args mem os post) : ∃ r, post r := by
  delta AsmCore.execSchedGetaffinityRel at h; dsimp only [] at h
  revert h
  repeat' (first
    | refine exists_of_ite_prop ?_ ?_
    | refine exists_of_or ?_ ?_
    | refine exists_of_and_right ?_
    | refine exists_of_exists fun _ => ?_
    | exact fun h => ⟨_, h⟩)

private theorem execReadRel_exists (abi : AsmCore.SyscallAbi) (args : AsmCore.SyscallArgs)
    (mem : Memory) (os : LinuxOsState) (post : AsmCore.SyscallResult → Prop)
    (h : AsmCore.execReadRel abi args mem os post) : ∃ r, post r := by
  delta AsmCore.execReadRel AsmCore.execDevUrandomReadRel at h; dsimp only [] at h
  revert h
  repeat' (first
    | refine exists_of_ite_prop ?_ ?_
    | refine exists_of_or ?_ ?_
    | refine exists_of_and_right ?_
    | refine exists_of_exists fun _ => ?_
    | exact fun h => ⟨_, h⟩
    | split)

private theorem execPread64Rel_exists (abi : AsmCore.SyscallAbi) (args : AsmCore.SyscallArgs)
    (mem : Memory) (os : LinuxOsState) (post : AsmCore.SyscallResult → Prop)
    (h : AsmCore.execPread64Rel abi args mem os post) : ∃ r, post r := by
  delta AsmCore.execPread64Rel AsmCore.execDevUrandomReadRel at h; dsimp only [] at h
  revert h
  repeat' (first
    | refine exists_of_ite_prop ?_ ?_
    | refine exists_of_or ?_ ?_
    | refine exists_of_and_right ?_
    | refine exists_of_exists fun _ => ?_
    | exact fun h => ⟨_, h⟩
    | split)

private theorem execGetdents64Rel_exists (abi : AsmCore.SyscallAbi) (args : AsmCore.SyscallArgs)
    (mem : Memory) (os : LinuxOsState) (post : AsmCore.SyscallResult → Prop)
    (h : AsmCore.execGetdents64Rel abi args mem os post) : ∃ r, post r := by
  delta AsmCore.execGetdents64Rel at h; dsimp only [] at h
  revert h
  repeat' (first
    | refine exists_of_ite_prop ?_ ?_
    | refine exists_of_or ?_ ?_
    | refine exists_of_and_right ?_
    | refine exists_of_exists fun _ => ?_
    | exact fun h => ⟨_, h⟩
    | split)

private theorem execReadlinkatRel_exists (abi : AsmCore.SyscallAbi) (args : AsmCore.SyscallArgs)
    (mem : Memory) (os : LinuxOsState) (post : AsmCore.SyscallResult → Prop)
    (h : AsmCore.execReadlinkatRel abi args mem os post) : ∃ r, post r := by
  delta AsmCore.execReadlinkatRel at h; dsimp only [] at h
  revert h
  repeat' (first
    | refine exists_of_ite_prop ?_ ?_
    | refine exists_of_or ?_ ?_
    | refine exists_of_and_right ?_
    | refine exists_of_exists fun _ => ?_
    | exact fun h => ⟨_, h⟩
    | split)

private theorem execPpollRel_exists (abi : AsmCore.SyscallAbi) (args : AsmCore.SyscallArgs)
    (mem : Memory) (os : LinuxOsState) (post : AsmCore.SyscallResult → Prop)
    (h : AsmCore.execPpollRel abi args mem os post) : ∃ r, post r := by
  delta AsmCore.execPpollRel at h; dsimp only [] at h
  revert h
  repeat' (first
    | refine exists_of_ite_prop ?_ ?_
    | refine exists_of_or ?_ ?_
    | refine exists_of_and_right ?_
    | refine exists_of_exists fun _ => ?_
    | exact fun h => ⟨_, h⟩
    | split)

private theorem execEpollPwaitRel_exists (abi : AsmCore.SyscallAbi) (args : AsmCore.SyscallArgs)
    (mem : Memory) (os : LinuxOsState) (post : AsmCore.SyscallResult → Prop)
    (h : AsmCore.execEpollPwaitRel abi args mem os post) : ∃ r, post r := by
  dsimp only [AsmCore.execEpollPwaitRel, AsmCore.ValidEpollDelivery] at h
  revert h
  repeat' (first
    | refine exists_of_ite_prop ?_ ?_
    | refine exists_of_or ?_ ?_
    | refine exists_of_and_right ?_
    | refine exists_of_exists fun _ => ?_
    | exact fun h => ⟨_, h⟩
    | split)

private theorem execConnectRel_exists (abi : AsmCore.SyscallAbi) (args : AsmCore.SyscallArgs)
    (mem : Memory) (os : LinuxOsState) (post : AsmCore.SyscallResult → Prop)
    (h : AsmCore.execConnectRel abi args mem os post) : ∃ r, post r := by
  delta AsmCore.execConnectRel at h; dsimp only [] at h
  revert h
  repeat' (first
    | refine exists_of_ite_prop ?_ ?_
    | refine exists_of_or ?_ ?_
    | refine exists_of_and_right ?_
    | refine exists_of_exists fun _ => ?_
    | exact fun h => ⟨_, h⟩
    | split)

private theorem execSendtoRel_exists (abi : AsmCore.SyscallAbi) (args : AsmCore.SyscallArgs)
    (mem : Memory) (os : LinuxOsState) (post : AsmCore.SyscallResult → Prop)
    (h : AsmCore.execSendtoRel abi args mem os post) : ∃ r, post r := by
  delta AsmCore.execSendtoRel at h; dsimp only [] at h
  revert h
  repeat' (first
    | refine exists_of_ite_prop ?_ ?_
    | refine exists_of_or ?_ ?_
    | refine exists_of_and_right ?_
    | refine exists_of_exists fun _ => ?_
    | exact fun h => ⟨_, h⟩
    | split)

private theorem execRecvfromRel_exists (abi : AsmCore.SyscallAbi) (args : AsmCore.SyscallArgs)
    (mem : Memory) (os : LinuxOsState) (post : AsmCore.SyscallResult → Prop)
    (h : AsmCore.execRecvfromRel abi args mem os post) : ∃ r, post r := by
  delta AsmCore.execRecvfromRel at h; dsimp only [] at h
  revert h
  repeat' (first
    | refine exists_of_ite_prop ?_ ?_
    | refine exists_of_or ?_ ?_
    | refine exists_of_and_right ?_
    | refine exists_of_exists fun _ => ?_
    | exact fun h => ⟨_, h⟩
    | split)

private theorem execGetsockoptRel_exists (abi : AsmCore.SyscallAbi) (args : AsmCore.SyscallArgs)
    (mem : Memory) (os : LinuxOsState) (post : AsmCore.SyscallResult → Prop)
    (h : AsmCore.execGetsockoptRel abi args mem os post) : ∃ r, post r := by
  delta AsmCore.execGetsockoptRel at h; dsimp only [] at h
  revert h
  repeat' (first
    | refine exists_of_ite_prop ?_ ?_
    | refine exists_of_or ?_ ?_
    | refine exists_of_and_right ?_
    | refine exists_of_exists fun _ => ?_
    | exact fun h => ⟨_, h⟩
    | split)

private theorem execShutdownRel_exists (abi : AsmCore.SyscallAbi) (args : AsmCore.SyscallArgs)
    (mem : Memory) (os : LinuxOsState) (post : AsmCore.SyscallResult → Prop)
    (h : AsmCore.execShutdownRel abi args mem os post) : ∃ r, post r := by
  delta AsmCore.execShutdownRel at h; dsimp only [] at h
  revert h
  repeat' (first
    | refine exists_of_ite_prop ?_ ?_
    | refine exists_of_or ?_ ?_
    | refine exists_of_and_right ?_
    | refine exists_of_exists fun _ => ?_
    | exact fun h => ⟨_, h⟩
    | split)

private theorem execMadviseRel_exists (abi : AsmCore.SyscallAbi) (args : AsmCore.SyscallArgs)
    (mem : Memory) (os : LinuxOsState) (post : AsmCore.SyscallResult → Prop)
    (h : AsmCore.execMadviseRel abi args mem os post) : ∃ r, post r := by
  delta AsmCore.execMadviseRel at h; dsimp only [] at h
  revert h
  repeat' (first
    | refine exists_of_ite_prop ?_ ?_
    | refine exists_of_or ?_ ?_
    | exact fun h => ⟨_, h⟩)

private theorem execPrctlRel_exists (abi : AsmCore.SyscallAbi) (args : AsmCore.SyscallArgs)
    (mem : Memory) (os : LinuxOsState) (post : AsmCore.SyscallResult → Prop)
    (h : AsmCore.execPrctlRel abi args mem os post) : ∃ r, post r := by
  delta AsmCore.execPrctlRel at h; dsimp only [] at h
  revert h
  repeat' (first
    | refine exists_of_ite_prop ?_ ?_
    | refine exists_of_or ?_ ?_
    | exact fun h => ⟨_, h⟩
    | split)

private theorem mem_liftTable_all {t : List (BitVec 64 × AsmCore.SyscallHandlerRel)}
    {P : State → State → Prop}
    (ht : ∀ q ∈ t, ∀ st st', liftRel q.2 st st' → P st st') :
    ∀ p ∈ liftTable t, ∀ st st', p.2 st st' → P st st' := by
  intro p hp
  simp only [liftTable, List.mem_map] at hp
  rcases hp with ⟨q, hq, rfl⟩
  exact ht q hq

private theorem mem_overrideEntry_all {nr : BitVec 64} {h : Syscall.SyscallRel}
    {t : List (BitVec 64 × Syscall.SyscallRel)} {P : State → State → Prop}
    (hh : ∀ st st', h st st' → P st st')
    (ht : ∀ p ∈ t, ∀ st st', p.2 st st' → P st st') :
    ∀ p ∈ AsmCore.Syscall.overrideEntry nr h t, ∀ st st', p.2 st st' → P st st' := by
  induction t with
  | nil => exact fun _ hp => nomatch hp
  | cons hd tl ih =>
    intro p hp
    cases hp with
    | head =>
      dsimp only []
      split
      · exact hh
      · exact ht hd (List.Mem.head tl)
    | tail _ hmem =>
      exact ih (fun q hq => ht q (List.Mem.tail hd hq)) p hmem

private theorem dispatch_standardTable_eq {s sRaw : State}
    (h : Syscall.standard s sRaw) :
    sRaw.exclFails = s.exclFails ∧ sRaw.dit = s.dit ∧ sRaw.fpsr = s.fpsr := by
  refine dispatch_of_all
    (P := fun st st' => st'.exclFails = st.exclFails ∧ st'.dit = st.dit ∧ st'.fpsr = st.fpsr)
    ?_ ⟨rfl, rfl, rfl⟩ h
  have hofEx : ∀ {st st' : State}, (∃ r, st' = applySyscallResult st r) →
      st'.exclFails = st.exclFails ∧ st'.dit = st.dit ∧ st'.fpsr = st.fpsr := by
    rintro st st' ⟨_, rfl⟩; exact ⟨rfl, rfl, rfl⟩
  intro p hp
  simp only [Syscall.standardTable, List.mem_append] at hp
  rcases hp with (((((((((h1 | h2) | h3) | h3b) | h4) | h5) | h6) | h7) | h8) | h9)
  · refine mem_liftTable_all (fun q hq st st' hrel => hofEx ?_) p h1
    simp only [AsmCore.Syscall.stdioTable, List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl | rfl | rfl
    · exact execReadRel_exists arm64Abi (arm64Args st) st.mem st.os _ hrel
    · exact ⟨_, hrel⟩
    · exact ⟨_, hrel⟩
    · exact ⟨_, hrel⟩
    · exact ⟨_, hrel⟩
    · exact ⟨_, hrel⟩
  · refine mem_liftTable_all (fun q hq st st' hrel => hofEx ?_) p h2
    simp only [AsmCore.Syscall.fileIoOnlyTable, List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
        rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
        rfl | rfl | rfl | rfl | rfl | rfl
    all_goals first
      | exact ⟨_, hrel⟩
      | exact execPread64Rel_exists arm64Abi (arm64Args st) st.mem st.os _ hrel
      | exact execGetdents64Rel_exists arm64Abi (arm64Args st) st.mem st.os _ hrel
      | exact execReadlinkatRel_exists arm64Abi (arm64Args st) st.mem st.os _ hrel
  · refine mem_liftTable_all (fun q hq st st' hrel => hofEx ?_) p h3
    simp only [AsmCore.Syscall.pollTable, List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl
    exact execPpollRel_exists arm64Abi (arm64Args st) st.mem st.os _ hrel
  · refine mem_liftTable_all (fun q hq st st' hrel => hofEx ?_) p h3b
    simp only [AsmCore.Syscall.eventpollTable, List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl
    · exact ⟨_, hrel⟩
    · exact ⟨_, hrel⟩
    · exact ⟨_, hrel⟩
    · exact execEpollPwaitRel_exists arm64Abi (arm64Args st) st.mem st.os _ hrel
  · refine mem_overrideEntry_all (fun st st' hrel => by
        change st' = execMprotect st at hrel
        rw [hrel]; unfold execMprotect; dsimp only; split <;> exact ⟨rfl, rfl, rfl⟩)
      (mem_liftTable_all (fun q hq st st' hrel => hofEx ?_)) p h4
    simp only [AsmCore.Syscall.allocTable, List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl | rfl | rfl
    · exact ⟨_, hrel⟩
    · exact ⟨_, hrel⟩
    · exact execMremapRel_exists arm64Abi (arm64Args st) st.mem st.os _ hrel
    · exact execMmapRel_exists arm64Abi (arm64Args st) st.mem st.os _ hrel
    · exact ⟨_, hrel⟩
    · exact execMadviseRel_exists arm64Abi (arm64Args st) st.mem st.os _ hrel
  · refine mem_liftTable_all (fun q hq st st' hrel => hofEx ?_) p h5
    simp only [AsmCore.Syscall.signalsTable, List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl | rfl <;> exact ⟨_, hrel⟩
  · refine mem_liftTable_all (fun q hq st st' hrel => hofEx ?_) p h6
    simp only [AsmCore.Syscall.timeTable, List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl
    exact execClockGettimeRel_exists arm64Abi (arm64Args st) st.mem st.os _ hrel
  · refine mem_liftTable_all (fun q hq st st' hrel => hofEx ?_) p h7
    simp only [AsmCore.Syscall.randomTable, List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl
    exact execGetrandomRel_exists arm64Abi (arm64Args st) st.mem st.os _ hrel
  · refine mem_liftTable_all (fun q hq st st' hrel => hofEx ?_) p h8
    simp only [AsmCore.Syscall.miscTable, List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact ⟨_, hrel⟩
    · exact ⟨_, hrel⟩
    · exact execSchedGetaffinityRel_exists arm64Abi (arm64Args st) st.mem st.os _ hrel
    · exact ⟨_, hrel⟩
    · exact execPrctlRel_exists arm64Abi (arm64Args st) st.mem st.os _ hrel
    · exact ⟨_, hrel⟩
    · exact ⟨_, hrel⟩
  · refine mem_liftTable_all (fun q hq st st' hrel => hofEx ?_) p h9
    simp only [AsmCore.Syscall.netTable, List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl
    all_goals first
      | exact ⟨_, hrel⟩
      | exact execConnectRel_exists arm64Abi (arm64Args st) st.mem st.os _ hrel
      | exact execSendtoRel_exists arm64Abi (arm64Args st) st.mem st.os _ hrel
      | exact execRecvfromRel_exists arm64Abi (arm64Args st) st.mem st.os _ hrel
      | exact execGetsockoptRel_exists arm64Abi (arm64Args st) st.mem st.os _ hrel
      | exact execShutdownRel_exists arm64Abi (arm64Args st) st.mem st.os _ hrel

private theorem writeReg64_fpsr (s : State) (r : Reg) (v : BitVec 64) :
    (s.writeReg64 r v).fpsr = s.fpsr := by cases r <;> rfl
private theorem writeReg32_fpsr (s : State) (r : Reg) (v : BitVec 32) :
    (s.writeReg32 r v).fpsr = s.fpsr := by cases r <;> rfl
private theorem writeReg_fpsr (s : State) (w : RegWidth) (r : Reg) (v : BitVec 64) :
    (s.writeReg w r v).fpsr = s.fpsr := by cases w <;> cases r <;> rfl
private theorem applySimdResult_fpsr (s : State) (rd : VReg) (res : Except String (BitVec 128)) :
    (applySimdResult s rd res).fpsr = s.fpsr := by cases res <;> rfl
private theorem applySimdSatResult_none_fpsr (s : State) (rd : VReg)
    (res : Except String (BitVec 128)) :
    (applySimdSatResult s rd res none).fpsr = s.fpsr := by cases res <;> rfl

private abbrev PresFpsr (s s' : State) : Prop := s'.fpsr = s.fpsr

private theorem presFpsr_refl (s : State) : PresFpsr s s := rfl
private theorem presFpsr_advancePC {s s' : State} (h : PresFpsr s s') : PresFpsr s s'.advancePC := h
private theorem presFpsr_setPC {s s' : State} {pc : BitVec 64} (h : PresFpsr s s') : PresFpsr s (s'.setPC pc) := h
private theorem presFpsr_setStatus {s s' : State} {st : ExecStatus} (h : PresFpsr s s') : PresFpsr s (s'.setStatus st) := h
private theorem presFpsr_setPState {s s' : State} {ps : PState} (h : PresFpsr s s') : PresFpsr s (s'.setPState ps) := h
private theorem presFpsr_setFpcr {s s' : State} {f : BitVec 32} (h : PresFpsr s s') : PresFpsr s (s'.setFpcr f) := h
private theorem presFpsr_setDit {s s' : State} {d : Bool} (h : PresFpsr s s') : PresFpsr s (s'.setDit d) := h
private theorem presFpsr_setMem {s s' : State} {m : Memory} (h : PresFpsr s s') : PresFpsr s (s'.setMem m) := h
private theorem presFpsr_storeMem {s s' : State} {m : Memory} (h : PresFpsr s s') : PresFpsr s (s'.storeMem m) := h
private theorem presFpsr_setExclMon {s s' : State} {mon : Option ExclMonitor} (h : PresFpsr s s') : PresFpsr s (s'.setExclMon mon) := h
private theorem presFpsr_clearExclMon {s s' : State} (h : PresFpsr s s') : PresFpsr s s'.clearExclMon := h
private theorem presFpsr_stepExclOracle {s s' : State} (h : PresFpsr s s') : PresFpsr s s'.stepExclOracle := by
  unfold CpuState.stepExclOracle; cases s'.exclFails <;> exact h
private theorem presFpsr_writeReg {s s' : State} {w : RegWidth} {r : Reg} {v : BitVec 64} (h : PresFpsr s s') :
    PresFpsr s (s'.writeReg w r v) := (writeReg_fpsr s' w r v).trans h
private theorem presFpsr_writeReg64 {s s' : State} {r : Reg} {v : BitVec 64} (h : PresFpsr s s') :
    PresFpsr s (s'.writeReg64 r v) := (writeReg64_fpsr s' r v).trans h
private theorem presFpsr_writeReg32 {s s' : State} {r : Reg} {v : BitVec 32} (h : PresFpsr s s') :
    PresFpsr s (s'.writeReg32 r v) := (writeReg32_fpsr s' r v).trans h
private theorem presFpsr_writeVReg128 {s s' : State} {r : VReg} {v : BitVec 128} (h : PresFpsr s s') :
    PresFpsr s (s'.writeVReg128 r v) := h
private theorem presFpsr_writeVReg64 {s s' : State} {r : VReg} {v : BitVec 64} (h : PresFpsr s s') :
    PresFpsr s (s'.writeVReg64 r v) := h
private theorem presFpsr_writeVReg32 {s s' : State} {r : VReg} {v : BitVec 32} (h : PresFpsr s s') :
    PresFpsr s (s'.writeVReg32 r v) := h
private theorem presFpsr_writeZReg {s s' : State} {r : BitVec 5} {v : BitVec 2048} (h : PresFpsr s s') :
    PresFpsr s (s'.writeZReg r v) := h
private theorem presFpsr_writePReg {s s' : State} {r : BitVec 4} {v : BitVec 256} (h : PresFpsr s s') :
    PresFpsr s (s'.writePReg r v) := h
private theorem presFpsr_writeFfr {s s' : State} {v : BitVec 256} (h : PresFpsr s s') :
    PresFpsr s (s'.writeFfr v) := h
private theorem presFpsr_applySimdResult {s s' : State} {r : VReg} {res : Except String (BitVec 128)}
    (h : PresFpsr s s') : PresFpsr s (applySimdResult s' r res) :=
  (applySimdResult_fpsr s' r res).trans h
private theorem presFpsr_ite {c : Prop} [Decidable c] {s s1 s2 : State}
    (h1 : PresFpsr s s1) (h2 : PresFpsr s s2) : PresFpsr s (if c then s1 else s2) := by
  by_cases hc : c
  · simp only [hc, ↓reduceIte]; exact h1
  · simp only [hc, ↓reduceIte]; exact h2
private theorem presFpsr_cond {b : Bool} {s s1 s2 : State}
    (h1 : PresFpsr s s1) (h2 : PresFpsr s s2) : PresFpsr s (cond b s1 s2) := by
  cases b <;> assumption
private theorem presFpsr_opt_ite {c : Prop} [Decidable c] {a b : Option State} {s s' : State}
    (h1 : a = some s' → PresFpsr s s') (h2 : b = some s' → PresFpsr s s')
    (h : (if c then a else b) = some s') : PresFpsr s s' := by
  by_cases hc : c
  · simp only [hc, ↓reduceIte] at h; exact h1 h
  · simp only [hc, ↓reduceIte] at h; exact h2 h

private theorem evalSimdImmShiftNonZeroExtSatFlags_eq_none
    (q op : Bool) (immh : BitVec 4) (immb : BitVec 3) (opc : BitVec 5) (vn : BitVec 128)
    (h : ((op && opc == 0b01100#5) || opc == 0b01110#5 ||
          (op && (opc == 0b10000#5 || opc == 0b10001#5)) ||
          opc == 0b10010#5 || opc == 0b10011#5) = false) :
    evalSimdImmShiftNonZeroExtSatFlags q op immh immb opc vn = none := by
  simp only [Bool.or_eq_false_iff] at h
  rcases h with ⟨⟨⟨⟨h1, h2⟩, h3⟩, h4⟩, h5⟩
  have h45 : (opc == 0b10010#5 || opc == 0b10011#5) = false := by simp [h4, h5]
  simp [evalSimdImmShiftNonZeroExtSatFlags, h1, h2, h3, h45]

private theorem evalSimdThreeSameExtSatFlags_eq_none
    (q u : Bool) (size : BitVec 2) (opcode : BitVec 5) (vn vm : BitVec 128)
    (h : (opcode == 0b00001#5 || opcode == 0b00101#5 || opcode == 0b01001#5 ||
          opcode == 0b01011#5 || opcode == 0b10110#5) = false) :
    evalSimdThreeSameExtSatFlags q u size opcode vn vm = none := by
  simp only [Bool.or_eq_false_iff] at h
  rcases h with ⟨⟨⟨⟨h1, h2⟩, h3⟩, h4⟩, h5⟩
  simp [evalSimdThreeSameExtSatFlags, h1, h2, h3, h4, h5]

private theorem evalSimdTwoRegMiscExtSatFlags_eq_none
    (q u : Bool) (size : BitVec 2) (opcode : BitVec 5) (vd vn : BitVec 128)
    (h : (opcode == 0b00011#5 || opcode == 0b00111#5 ||
          (u && opcode == 0b10010#5) || opcode == 0b10100#5) = false) :
    evalSimdTwoRegMiscExtSatFlags q u size opcode vd vn = none := by
  simp only [Bool.or_eq_false_iff] at h
  rcases h with ⟨⟨⟨h1, h2⟩, h3⟩, h4⟩
  have h3' : (opcode == 0b10010#5 && size != 0b11#2 && u) = false := by
    cases u <;> simp at h3 ⊢ <;> simp [h3]
  simp [evalSimdTwoRegMiscExtSatFlags, h1, h2, h3', h4]

private theorem evalSimdElem_flags_none (op : SimdElemInstr) (vd vn vm : BitVec 128)
    (h : isFpsrWriteSimdElemInstr op = false) :
    (evalSimdElem op vd vn vm).2 = none := by
  dsimp only [evalSimdElem]
  split
  · rfl
  · cases op with
    | fp => cases h
    | dot => rfl
    | int _ _ iop =>
      dsimp only []
      cases iop <;> first | rfl | cases h

private theorem bv5_eq_of_toNat {b : BitVec 5} {k : Nat} (hk : b.toNat = k) :
    b = BitVec.ofNat 5 k := by
  apply BitVec.eq_of_toNat_eq
  rw [hk, BitVec.toNat_ofNat]
  exact (Nat.mod_eq_of_lt (hk ▸ b.isLt)).symm

private theorem evalSimdScalar_flags_none (op : SimdScalarInstr) (vd vn vm : BitVec 128)
    (h : isFpsrWriteSimdScalarInstr op = false) :
    (evalSimdScalar op vd vn vm).2 = none := by
  dsimp only [evalSimdScalar]
  split
  · rfl
  · cases op with
    | threeDiff | pairwise => cases h
    | shiftImm u immh immb opcode _ _ =>
      cases u <;> (
        dsimp only [isFpsrWriteSimdScalarInstr] at h
        dsimp only [evalSimdScalarShiftImm]
        split
        all_goals first
          | contradiction
          | rfl
          | (rename_i heq; rw [bv5_eq_of_toNat heq] at h; exact absurd h (by decide))
          | (rename_i hu heq; cases hu))
    | threeSame u size _ opcode _ _ =>
      cases u <;> (
        dsimp only [isFpsrWriteSimdScalarInstr] at h
        dsimp only [evalSimdScalarThreeSame]
        split
        all_goals first
          | contradiction
          | rfl
          | (exact evalSimdThreeSameExtSatFlags_eq_none true _ size opcode _ _ (by
              simp only [Bool.or_eq_false_iff] at h ⊢
              exact h.1.1))
          | (rename_i heq; rw [bv5_eq_of_toNat heq] at h; exact absurd h (by decide))
          | (rename_i hu heq; cases hu))
    | twoRegMisc u size opcode _ _ =>
      cases u <;> (
        dsimp only [isFpsrWriteSimdScalarInstr] at h
        dsimp only [evalSimdScalarTwoRegMisc]
        split
        all_goals first
          | contradiction
          | rfl
          | (exact evalSimdTwoRegMiscExtSatFlags_eq_none true _ size opcode _ _ (by
              simp only [Bool.or_eq_false_iff] at h ⊢
              exact h.1.1.1.1.1.1.1.1))
          | (exact evalSimdTwoRegMiscExtSatFlags_eq_none false _ size opcode _ _ (by
              simp only [Bool.or_eq_false_iff] at h ⊢
              exact h.1.1.1.1.1.1.1.1))
          | (rename_i heq; rw [bv5_eq_of_toNat heq] at h; exact absurd h (by decide))
          | (rename_i hu heq; cases hu))

private theorem sve_execLdN_goRegs_fpsr (zt : BitVec 5) (loadOne : Nat → Option (BitVec 2048)) :
    ∀ rem r (cur s' : State), Sve.execLdN.goRegs zt loadOne rem r cur = some s' →
      s'.fpsr = cur.fpsr
  | 0, _, cur, s', h => by unfold Sve.execLdN.goRegs at h; cases h; rfl
  | k + 1, r, cur, s', h => by
    unfold Sve.execLdN.goRegs at h
    cases hl : loadOne r with
    | none => simp [hl] at h
    | some z =>
      simp only [hl] at h
      exact sve_execLdN_goRegs_fpsr zt loadOne k (r + 1) (cur.writeZReg (zt + BitVec.ofNat 5 r) z) s' h

private theorem sve_execArith?_fpsr (op : SveInstr) (s s' : State)
    (h : Sve.execArith? op s = some s') : PresFpsr s s' := by
  cases op with
  | sraImm es accOp zn zd sh =>
    delta Sve.execArith? at h; dsimp only [] at h
    cases accOp <;> (
      dsimp only [] at h
      first
      | exact presFpsr_opt_ite (fun h' => by cases h'; rfl) (fun h' => by cases h'; rfl) h
      | (cases h; rfl))
  | clastVec es isAfter pg zm zdn =>
    delta Sve.execArith? at h; dsimp only [] at h
    cases hlast : Sve.Arith.lastActiveLane (s.readPReg (pg.zeroExtend 4)) (es.lanes s.sve.vlBytes) es.bytes with
    | none => rw [hlast] at h; cases h; rfl
    | some _ => rw [hlast] at h; cases h; rfl
  | unpkVec _ _ _ _ | sve2Adalp _ _ _ _ _ | sve2ShiftNarrow _ _ _ _ _
  | sve2AddSubNarrow _ _ _ _ _ | sve2ExtractNarrow _ _ _ _ =>
    delta Sve.execArith? at h; dsimp only [] at h
    exact presFpsr_opt_ite (fun h' => by cases h'; rfl) (fun h' => by cases h'; rfl) h
  | _ =>
    delta Sve.execArith? at h; dsimp only [] at h
    cases h
    try (first | rfl | exact presFpsr_advancePC (presFpsr_writeReg64 rfl))

private theorem sve_execFp?_fpsr (op : SveInstr) (s s' : State)
    (hn : isFpsrWriteSveInstr op = false) (h : Sve.execFp? op s = some s') :
    PresFpsr s s' := by
  delta Sve.execFp? at h
  refine presFpsr_opt_ite (fun h' => by cases h'; rfl) ?_ h
  intro h
  cases op with
  | fpBinUnpred | fpBinPred | fpBinImmPred | fpUnaryPred
  | fpMlaPred | fpMlaIdx | fpCmpVec | fpCmpZero | fpReduce => cases hn
  | fpDupImm es _ _ | fpCpyImm es _ _ _ =>
    cases es <;> (dsimp only [Sve.fpFormat?] at h; cases h; rfl)
  | _ => cases h

private theorem sve_execSt1_fpsr (es msz : SveElemSize) (pg : BitVec 3) (zt : BitVec 5)
    (addr : BitVec 64) (s : State) : PresFpsr s (Sve.execSt1 es msz pg zt addr s) := by
  delta Sve.execSt1; dsimp only []
  cases Sve.execSt1.go es msz s (s.readPReg (pg.zeroExtend 4)) (s.readZReg zt)
      (BitVec.ofNat 64 msz.bytes) (es.lanes s.sve.vlBytes) 0 addr s.mem <;> rfl

private theorem sve_execStN_fpsr (nreg : Nat) (es : SveElemSize) (pg : BitVec 3) (zt : BitVec 5)
    (addr : BitVec 64) (s : State) : PresFpsr s (Sve.execStN nreg es pg zt addr s) := by
  delta Sve.execStN; dsimp only []
  cases Sve.execStN.goLane nreg es zt s (s.readPReg (pg.zeroExtend 4))
      (BitVec.ofNat 64 es.bytes) (es.lanes s.sve.vlBytes) 0 addr s.mem <;> rfl

private theorem sve_execLdN_fpsr (nreg : Nat) (es : SveElemSize) (pg : BitVec 3) (zt : BitVec 5)
    (addr : BitVec 64) (s : State) : PresFpsr s (Sve.execLdN nreg es pg zt addr s) := by
  delta Sve.execLdN; dsimp only []
  cases hgo : Sve.execLdN.goRegs zt _ nreg 0 s with
  | none => rfl
  | some st => exact sve_execLdN_goRegs_fpsr _ _ _ 0 s st hgo

private theorem sve_execMemOrCtrl?_fpsr (op : SveInstr) (s s' : State)
    (h : Sve.execMemOrCtrl? op s = some s') : PresFpsr s s' := by
  cases op with
  | st1Imm _ es msz pg _ zt _ | st1Reg _ es msz pg _ _ zt =>
    delta Sve.execMemOrCtrl? at h; dsimp only [] at h
    split at h
    · cases h; rfl
    · cases h; exact sve_execSt1_fpsr es msz pg zt _ s
  | stNImm nreg es pg _ zt _ | stNReg nreg es pg _ _ zt =>
    delta Sve.execMemOrCtrl? at h; dsimp only [] at h
    split at h
    · cases h; rfl
    · cases h; exact sve_execStN_fpsr nreg es pg zt _ s
  | ldNImm nreg es pg _ zt _ | ldNReg nreg es pg _ _ zt =>
    delta Sve.execMemOrCtrl? at h; dsimp only [] at h
    split at h
    · cases h; rfl
    · cases h; exact sve_execLdN_fpsr nreg es pg zt _ s
  | ld1Imm kind | ld1Reg kind =>
    cases kind <;> (delta Sve.execMemOrCtrl? at h; dsimp only [] at h)
    all_goals repeat' (first | split at h | cases h)
    all_goals try (dsimp only [Sve.execLd1, Sve.execLd1Normal]; try split)
    all_goals rfl
  | ld1rqImm | ld1rqReg =>
    delta Sve.execMemOrCtrl? at h; dsimp only [] at h
    split at h
    · cases h; rfl
    · cases h; dsimp only [Sve.execLd1rq]; split <;> rfl
  | _ =>
    delta Sve.execMemOrCtrl? at h; dsimp only [] at h
    repeat' (first | split at h | cases h)
    all_goals
      try (first | rfl | exact writeReg64_fpsr ..)

private theorem execSveInst_fpsr (op : SveInstr) (s : State)
    (hn : isFpsrWriteSveInstr op = false) : PresFpsr s (execSveInst op s) := by
  unfold execSveInst
  split
  · rfl
  · split
    · rfl
    · cases hmc : Sve.execMemOrCtrl? op s with
      | some s' => exact sve_execMemOrCtrl?_fpsr op s s' hmc
      | none =>
        cases ha : Sve.execArith? op s with
        | some s' => exact sve_execArith?_fpsr op s s' ha
        | none =>
          cases hf : Sve.execFp? op s with
          | some s' => exact sve_execFp?_fpsr op s s' hn hf
          | none => rfl

private theorem simdLoadRegsUntag_fpsr (untag : BitVec 64 → BitVec 64) (sz : SimdMemSize) (m : Memory) :
    ∀ (n : Nat) (v : BitVec 5) (ea : BitVec 64) (s : State),
      (simdLoadRegsUntag untag sz m n v ea s).fpsr = s.fpsr
  | 0, _, _, _ => rfl
  | n + 1, v, ea, s => by
    unfold simdLoadRegsUntag
    cases sz <;> exact simdLoadRegsUntag_fpsr untag _ m n (v + 1#5) (ea + BitVec.ofNat 64 _) _

private theorem execInstPure_fpsr_eq_aux (inst : Instr) (h : isFpsrWriteInstr inst = false) (s : State) :
    PresFpsr s (execInstPure inst s) := by
  cases inst
  case addSubImm w op rd rn imm12 shift12 =>
    delta execInstPure execAddSubImm; dsimp only []
    cases (evalAddSub w op (s.readReg w rn) _ none).2 <;>
      exact presFpsr_advancePC (by first | exact presFpsr_setPState (presFpsr_writeReg rfl) | exact presFpsr_writeReg rfl)
  case addSubExt w op rd rn rm ext amount =>
    delta execInstPure execAddSubExt; dsimp only []
    cases (evalAddSub w op (s.readReg w rn) _ none).2 <;>
      exact presFpsr_advancePC (by first | exact presFpsr_setPState (presFpsr_writeReg rfl) | exact presFpsr_writeReg rfl)
  case addSubShift w op rd rn rm shift amount =>
    delta execInstPure execAddSubShift; dsimp only []
    cases (evalAddSub w op (s.readReg w rn) _ none).2 <;>
      exact presFpsr_advancePC (by first | exact presFpsr_setPState (presFpsr_writeReg rfl) | exact presFpsr_writeReg rfl)
  case addSubCarry w op rd rn rm =>
    delta execInstPure execAddSubCarry; dsimp only []
    cases (evalAddSub w op (s.readReg w rn) (s.readReg w rm) (some s.pstate.c)).2 <;>
      exact presFpsr_advancePC (by first | exact presFpsr_setPState (presFpsr_writeReg rfl) | exact presFpsr_writeReg rfl)
  case logicalImm w op rd rn mask =>
    delta execInstPure execLogicalImm; dsimp only []
    cases (evalLogical w op (s.readReg w rn) mask s.pstate).2 <;>
      exact presFpsr_advancePC (by first | exact presFpsr_setPState (presFpsr_writeReg rfl) | exact presFpsr_writeReg rfl)
  case logicalShift w op rd rn rm shift amount =>
    delta execInstPure execLogicalShift; dsimp only []
    cases (evalLogical w op (s.readReg w rn) _ s.pstate).2 <;>
      exact presFpsr_advancePC (by first | exact presFpsr_setPState (presFpsr_writeReg rfl) | exact presFpsr_writeReg rfl)
  case moveWide => delta execInstPure execMoveWide; exact presFpsr_advancePC (presFpsr_writeReg rfl)
  case bitfield => delta execInstPure execBitfield; exact presFpsr_advancePC (presFpsr_writeReg rfl)
  case condSelect => delta execInstPure execCondSelect; exact presFpsr_advancePC (presFpsr_writeReg rfl)
  case dataProc1 => delta execInstPure execDataProc1; exact presFpsr_advancePC (presFpsr_writeReg rfl)
  case dataProc2 => delta execInstPure execDataProc2; exact presFpsr_advancePC (presFpsr_writeReg rfl)
  case dataProc3 => delta execInstPure execDataProc3; exact presFpsr_advancePC (presFpsr_writeReg rfl)
  case condCompareReg | condCompareImm =>
    delta execInstPure execCondCompare; dsimp only []
    cases ConditionHolds ..
    · rfl
    · simp only [↓reduceIte]; cases (evalAddSub ..).2 <;> rfl
  case ldr =>
    delta execInstPure execLdr; dsimp only []
    refine presFpsr_ite rfl (presFpsr_ite rfl ?_)
    cases (evalAddrMode ..).2 with
    | none => exact presFpsr_advancePC (presFpsr_writeReg rfl)
    | some _ => exact presFpsr_advancePC (presFpsr_writeReg (presFpsr_writeReg64 rfl))
  case ldrLit =>
    delta execInstPure execLdrLit
    exact presFpsr_ite rfl (presFpsr_advancePC (presFpsr_writeReg rfl))
  case ldp | ldnp =>
    delta execInstPure execLdp; dsimp only []
    refine presFpsr_ite rfl (presFpsr_ite rfl ?_)
    cases (evalAddrMode ..).2 with
    | none => exact presFpsr_advancePC (presFpsr_writeReg (presFpsr_writeReg rfl))
    | some _ => exact presFpsr_advancePC (presFpsr_writeReg (presFpsr_writeReg (presFpsr_writeReg64 rfl)))
  case str =>
    delta execInstPure execStr; dsimp only []
    refine presFpsr_ite rfl (presFpsr_ite rfl ?_)
    cases (evalAddrMode ..).2 with
    | none => rfl
    | some _ => exact presFpsr_advancePC (presFpsr_writeReg64 rfl)
  case stp w _ _ _ =>
    delta execInstPure execStp; dsimp only []
    refine presFpsr_ite rfl ?_
    cases w <;> refine presFpsr_ite rfl ?_ <;>
      cases (evalAddrMode ..).2 with
      | none => rfl
      | some _ => exact presFpsr_advancePC (presFpsr_writeReg64 rfl)
  case stnp sz _ _ _ _ =>
    delta execInstPure execStp; dsimp only []
    refine presFpsr_ite rfl ?_
    cases sz <;> refine presFpsr_ite rfl ?_ <;>
      cases (evalAddrMode ..).2 with
      | none => rfl
      | some _ => exact presFpsr_advancePC (presFpsr_writeReg64 rfl)
  case simdLdSt1Multi isLoad q _size nregs rn postIdx rm vt =>
    delta execInstPure; dsimp only []
    refine presFpsr_ite rfl (presFpsr_ite rfl (presFpsr_ite ?_ ?_))
    · refine presFpsr_ite rfl ?_
      have hp := simdLoadRegsUntag_fpsr s.untagDataAddr (SimdMemSize.ofQ q) s.mem nregs vt (s.readReg64 rn) s
      exact presFpsr_ite (presFpsr_advancePC (presFpsr_writeReg64 hp)) (presFpsr_advancePC hp)
    · exact presFpsr_ite rfl (presFpsr_ite (presFpsr_advancePC (presFpsr_writeReg64 rfl)) (presFpsr_advancePC rfl))
  case sysReg isRead sysreg rt =>
    delta execInstPure; dsimp only []
    by_cases hfpsr : sysreg = 0x5a21#15
    · subst hfpsr
      cases isRead
      · cases h
      · simp only [show (0x5a21#15 == 0x5e82#15) = false by decide,
          show (0x5a21#15 == 0x5a10#15) = false by decide,
          show (0x5a21#15 == 0x5a20#15) = false by decide,
          beq_self_eq_true, Bool.false_eq_true, ↓reduceIte]
        exact presFpsr_advancePC (presFpsr_writeReg64 rfl)
    · have hfpsr' : (sysreg == 0x5a21#15) = false := beq_false_of_ne hfpsr
      simp only [hfpsr', Bool.false_eq_true, ↓reduceIte]
      repeat' (first
        | with_reducible exact presFpsr_refl s
        | with_reducible refine presFpsr_advancePC ?_
        | with_reducible refine presFpsr_setStatus ?_
        | with_reducible refine presFpsr_setPState ?_
        | with_reducible refine presFpsr_setFpcr ?_
        | with_reducible refine presFpsr_setDit ?_
        | with_reducible refine presFpsr_writeReg64 ?_
        | with_reducible refine presFpsr_ite ?_ ?_
        | rfl)
  case fmovGprVec sf ftype rmode opcode rn rd =>
    dsimp only [isFpsrWriteInstr] at h
    have hop : opcode = 0b110#3 ∨ opcode = 0b111#3 := by
      by_cases h6 : opcode = 0b110#3
      · exact Or.inl h6
      · by_cases h7 : opcode = 0b111#3
        · exact Or.inr h7
        · simp [bne_iff_ne, h6, h7] at h
    delta execInstPure; dsimp only []
    rcases hop with rfl | rfl
    · simp only [beq_self_eq_true, ↓reduceIte]
      repeat' (first
        | with_reducible refine presFpsr_ite ?_ ?_
        | exact presFpsr_writeReg32 rfl
        | exact presFpsr_writeReg64 rfl
        | rfl)
    · simp only [show (0b111#3 == 0b110#3) = false by decide, beq_self_eq_true,
        Bool.false_eq_true, ↓reduceIte]
      repeat' (first
        | with_reducible refine presFpsr_ite ?_ ?_
        | rfl)
  case simdImmShift q op immh immb opc rn rd =>
    dsimp only [isFpsrWriteInstr] at h
    delta execInstPure; dsimp only []
    by_cases hz : immh = 0#4
    · subst hz
      simp only [beq_self_eq_true, ↓reduceIte]
      repeat' (first
        | with_reducible refine presFpsr_ite ?_ ?_
        | exact presFpsr_applySimdResult rfl
        | rfl)
    · have hne : (immh != 0#4) = true := bne_iff_ne.mpr hz
      rw [hne, Bool.true_and] at h
      have hsat := evalSimdImmShiftNonZeroExtSatFlags_eq_none q op immh immb opc (s.readVReg128 rn) h
      have hz' : (immh == 0#4) = false := beq_false_of_ne hz
      simp only [hz', Bool.false_eq_true, ↓reduceIte, hsat]
      repeat' (first
        | with_reducible refine presFpsr_ite ?_ ?_
        | exact applySimdSatResult_none_fpsr ..
        | rfl)
  case simdThreeSame q u size rm opcode rn rd =>
    dsimp only [isFpsrWriteInstr] at h
    have hsat := evalSimdThreeSameExtSatFlags_eq_none q u size opcode (s.readVReg128 rn) (s.readVReg128 rm) h
    delta execInstPure; dsimp only []
    simp only [hsat]
    refine presFpsr_ite ?_ ?_
    · cases u <;> (
        rcases size with ⟨⟨_ | _ | _ | _ | _, hlt⟩⟩
        · rfl
        · rfl
        · first | rfl | exact applySimdSatResult_none_fpsr ..
        · first | rfl | exact applySimdSatResult_none_fpsr ..
        · omega)
    · repeat' (first
        | with_reducible refine presFpsr_ite ?_ ?_
        | exact applySimdSatResult_none_fpsr ..
        | rfl)
  case simdTwoRegMisc q u size opcode rn rd =>
    dsimp only [isFpsrWriteInstr] at h
    have hsat := evalSimdTwoRegMiscExtSatFlags_eq_none q u size opcode (s.readVReg128 rd) (s.readVReg128 rn) h
    delta execInstPure; dsimp only []
    simp only [hsat]
    repeat' (first
      | with_reducible refine presFpsr_ite ?_ ?_
      | exact applySimdSatResult_none_fpsr ..
      | rfl)
  case fpDataProc1 | fpDataProc2 | fpCompare | fpCondCompare
     | fpDataProc3 | fpFixedConv
     | simdFabdScalar | simdIntToFpScalar | simdFpToIntScalar
     | simdFmulElem2s | simdFaddpScalar =>
    cases h
  case simdElem op =>
    dsimp only [isFpsrWriteInstr] at h
    delta execInstPure; dsimp only []
    split
    · rfl
    · refine presFpsr_ite rfl ?_
      have hf := evalSimdElem_flags_none op (s.readVReg128 op.regs.2.2)
        (s.readVReg128 op.regs.2.1) (s.readVReg128 op.regs.1) h
      rcases hp : evalSimdElem op (s.readVReg128 op.regs.2.2)
        (s.readVReg128 op.regs.2.1) (s.readVReg128 op.regs.1) with ⟨res, flags⟩
      rw [hp] at hf; dsimp only at hf; subst hf
      exact applySimdSatResult_none_fpsr ..
  case simdScalar op =>
    dsimp only [isFpsrWriteInstr] at h
    delta execInstPure; dsimp only []
    refine presFpsr_ite rfl ?_
    have hf := evalSimdScalar_flags_none op (s.readVReg128 op.regs.2.2)
      (s.readVReg128 op.regs.2.1) (s.readVReg128 op.regs.1) h
    rcases hp : evalSimdScalar op (s.readVReg128 op.regs.2.2)
      (s.readVReg128 op.regs.2.1) (s.readVReg128 op.regs.1) with ⟨res, flags⟩
    rw [hp] at hf; dsimp only at hf; subst hf
    exact applySimdSatResult_none_fpsr ..
  case sve op =>
    exact execSveInst_fpsr op s h
  all_goals
    delta execInstPure; dsimp (config := { zeta := false }) only []
    repeat' (first
      | with_reducible exact presFpsr_refl s
      | with_reducible refine presFpsr_advancePC ?_
      | with_reducible refine presFpsr_setPC ?_
      | with_reducible refine presFpsr_setStatus ?_
      | with_reducible refine presFpsr_setPState ?_
      | with_reducible refine presFpsr_setFpcr ?_
      | with_reducible refine presFpsr_setDit ?_
      | with_reducible refine presFpsr_setMem ?_
      | with_reducible refine presFpsr_storeMem ?_
      | with_reducible refine presFpsr_setExclMon ?_
      | with_reducible refine presFpsr_clearExclMon ?_
      | with_reducible refine presFpsr_stepExclOracle ?_
      | with_reducible refine presFpsr_writeReg ?_
      | with_reducible refine presFpsr_writeReg64 ?_
      | with_reducible refine presFpsr_writeReg32 ?_
      | with_reducible refine presFpsr_writeVReg128 ?_
      | with_reducible refine presFpsr_writeVReg64 ?_
      | with_reducible refine presFpsr_writeVReg32 ?_
      | with_reducible refine presFpsr_applySimdResult ?_
      | with_reducible refine presFpsr_ite ?_ ?_
      | with_reducible refine presFpsr_cond ?_ ?_
      | rfl
      | split)

public section

/-- Every non-`STXR`/`STXP` instruction preserves `State.exclFails`. -/
theorem execInstPure_exclFails_eq {inst : Instr} (h : isStxrInstr inst = false) (s : State) :
    (execInstPure inst s).exclFails = s.exclFails :=
  (execInstPure_exclFails_dit_keepsFrozen inst s).1 h

/-- Every non-`MSR DIT` instruction preserves `State.dit`. -/
theorem execInstPure_dit_eq {inst : Instr} (h : isMsrDitInstr inst = false) (s : State) :
    (execInstPure inst s).dit = s.dit :=
  (execInstPure_exclFails_dit_keepsFrozen inst s).2.1 h

/-- Every non-`FPSR`-writing instruction (`isFpsrWriteInstr inst = false`) preserves `State.fpsr`. -/
theorem execInstPure_fpsr_eq {inst : Instr} (h : isFpsrWriteInstr inst = false) (s : State) :
    (execInstPure inst s).fpsr = s.fpsr :=
  execInstPure_fpsr_eq_aux inst h s

/-- Every instruction preserves all frozen (`Perm.rx` / `Perm.ro`) memory cells. -/
theorem execInstPure_keepsFrozen (inst : Instr) (s : State) :
    KeepsFrozen s.mem (execInstPure inst s).mem :=
  (execInstPure_exclFails_dit_keepsFrozen inst s).2.2

private theorem fetchMem_of_fetchState_some {prog : Program} {s : State} {inst : Instr}
    (h : prog.fetchState s = some inst) : prog.fetchMem s.mem s.pc = some inst := by
  unfold CpuProgram.fetchState at h
  split at h
  · cases h
  · exact h

/-- Every Linux `Syscall.standard` transition preserves `exclFails` and `dit`. -/
theorem syscall_standard_exclFails_dit_eq {s sRaw : State} (h : Syscall.standard s sRaw) :
    sRaw.exclFails = s.exclFails ∧ sRaw.dit = s.dit :=
  let hp := dispatch_standardTable_eq h
  ⟨hp.1, hp.2.1⟩

/-- Every Linux `Syscall.standard` transition preserves `State.fpsr`. -/
theorem syscall_standard_fpsr_eq {s sRaw : State} (h : Syscall.standard s sRaw) :
    sRaw.fpsr = s.fpsr :=
  (dispatch_standardTable_eq h).2.2

/-- Every relational `Syscall.standard` supervisor-call transition preserves `State.fpsr`. -/
theorem evalSvcRel_standard_fpsr_eq {s s' : State}
    (hsvc : evalSvcRel Syscall.standard s s') : s'.fpsr = s.fpsr := by
  rcases hsvc with ⟨sRaw, sve', hstd, _, _, rfl⟩
  exact (syscall_standard_fpsr_eq hstd : sRaw.fpsr = s.fpsr)

/-- Every `execInstPure` preserves an already-synced instruction-cache address. -/
theorem execInstPure_icache_synced (inst : Instr) {s : State} {a : BitVec 64}
    (h : s.icache a = .synced) : (execInstPure inst s).icache a = .synced := by
  have hle := AtomSep.execInstPure_icache_rank_mono inst s a
  rw [h] at hle
  cases h' : (execInstPure inst s).icache a with
  | synced => rfl
  | dirty | dcCleaned | dsbAfterDc | icInvalidated | dsbAfterIc =>
    rw [h'] at hle; exact absurd hle (by decide)

private theorem execInstCore_rel_props {inst : Instr} {s s' : State}
    (hex : (execInstCore inst s).Rel s') :
    (isStxrInstr inst = false → s'.exclFails = s.exclFails) ∧
    (isMsrDitInstr inst = false → s'.dit = s.dit) ∧
    (∀ a, s.icache a = .synced → s'.icache a = .synced) ∧
    KeepsFrozen s.mem s'.mem ∧
    (isFpsrWriteInstr inst = false → s'.fpsr = s.fpsr) := by
  unfold execInstCore at hex
  split at hex
  · dsimp only [] at hex
    split at hex
    · simp only [ExecResult.Rel] at hex; subst hex
      exact ⟨fun _ => rfl, fun _ => rfl, fun _ h => h, keepsFrozen_refl _, fun _ => rfl⟩
    · split at hex
      · simp only [ExecResult.Rel] at hex; subst hex
        exact ⟨fun _ => rfl, fun _ => rfl, fun _ h => h, keepsFrozen_refl _, fun _ => rfl⟩
      · rcases hex with ⟨_, rfl⟩
        exact ⟨fun _ => rfl, fun _ => rfl, fun _ h => h, keepsFrozen_refl _, fun _ => rfl⟩
  · simp only [ExecResult.Rel] at hex; subst hex
    exact ⟨fun h => execInstPure_exclFails_eq h s, fun h => execInstPure_dit_eq h s,
      fun _ h => execInstPure_icache_synced inst h, execInstPure_keepsFrozen inst s,
      fun h => execInstPure_fpsr_eq h s⟩

private theorem execInst_rel_props {inst : Instr} {s s' : State}
    (hex : (execInst inst s).Rel s') :
    (isStxrInstr inst = false → s'.exclFails = s.exclFails) ∧
    (isMsrDitInstr inst = false → s'.dit = s.dit) ∧
    (∀ a, s.icache a = .synced → s'.icache a = .synced) ∧
    KeepsFrozen s.mem s'.mem ∧
    (isFpsrWriteInstr inst = false → s'.fpsr = s.fpsr) := by
  unfold execInst at hex
  cases hmp : s.sve.pendingMovprfx with
  | none =>
    rw [hmp] at hex; dsimp only [] at hex
    exact execInstCore_rel_props hex
  | some mp =>
    rw [hmp] at hex; dsimp only [] at hex
    split at hex
    · have h := execInstCore_rel_props hex
      exact ⟨h.1, h.2.1, h.2.2.1, h.2.2.2.1, h.2.2.2.2⟩
    · simp only [ExecResult.Rel] at hex; subst hex
      exact ⟨fun _ => rfl, fun _ => rfl, fun _ h => h, keepsFrozen_refl _, fun _ => rfl⟩

/-- Any `Step Program.pureMem s s'` whose fetched instruction (if any) is not `STXR`/`STXP`
    preserves `State.exclFails`. -/
theorem step_exclFails_eq {s s' : State} (hstep : Step Program.pureMem s s')
    (hnoStxr : ∀ inst, Program.pureMem.fetchMem s.mem s.pc = some inst → isStxrInstr inst = false) :
    s'.exclFails = s.exclFails := by
  cases hstep with
  | halt_unmapped _ _ => rfl
  | exec _ hfetch _ hex =>
    exact (execInst_rel_props hex).1 (hnoStxr _ (fetchMem_of_fetchState_some hfetch))
  | exec_svc _ _ _ hsvc =>
    rcases hsvc with ⟨sRaw, sve', hstd, _, _, rfl⟩
    exact (syscall_standard_exclFails_dit_eq hstd).1
  | exec_svc_movprfx _ _ _ => rfl

/-- Any `Step Program.pureMem s s'` whose fetched instruction (if any) is not `MSR DIT`
    preserves `State.dit`. -/
theorem step_dit_eq {s s' : State} (hstep : Step Program.pureMem s s')
    (hnoDit : ∀ inst, Program.pureMem.fetchMem s.mem s.pc = some inst → isMsrDitInstr inst = false) :
    s'.dit = s.dit := by
  cases hstep with
  | halt_unmapped _ _ => rfl
  | exec _ hfetch _ hex =>
    exact (execInst_rel_props hex).2.1 (hnoDit _ (fetchMem_of_fetchState_some hfetch))
  | exec_svc _ _ _ hsvc =>
    rcases hsvc with ⟨sRaw, sve', hstd, _, _, rfl⟩
    exact (syscall_standard_exclFails_dit_eq hstd).2
  | exec_svc_movprfx _ _ _ => rfl

/-- Any `Step Program.pureMem s s'` whose fetched instruction (if any) does not write `FPSR`
    (`isFpsrWriteInstr inst = false`) preserves `State.fpsr`. -/
theorem step_fpsr_eq {s s' : State} (hstep : Step Program.pureMem s s')
    (hnoFpsr : ∀ inst, Program.pureMem.fetchMem s.mem s.pc = some inst → isFpsrWriteInstr inst = false) :
    s'.fpsr = s.fpsr := by
  cases hstep with
  | halt_unmapped _ _ => rfl
  | exec _ hfetch _ hex =>
    exact (execInst_rel_props hex).2.2.2.2 (hnoFpsr _ (fetchMem_of_fetchState_some hfetch))
  | exec_svc _ _ _ hsvc => exact evalSvcRel_standard_fpsr_eq hsvc
  | exec_svc_movprfx _ _ _ => rfl

/-- Every `Step Program.pureMem s s'` preserves `icache = .synced` on all addresses that are
    already frozen (`Perm.rx` / `Perm.ro`) and `.synced` in `s`. -/
theorem step_pureMem_icache_synced_frozen {s s' : State} (hstep : Step Program.pureMem s s')
    {a : BitVec 64} (hf : (s.mem.perm a).frozen = true) (hs : s.icache a = .synced) :
    s'.icache a = .synced := by
  cases hstep with
  | halt_unmapped _ _ => exact hs
  | exec _ _ _ hex => exact (execInst_rel_props hex).2.2.1 a hs
  | exec_svc _ _ _ hsvc =>
    rcases hsvc with ⟨sRaw, sve', _, _, _, rfl⟩
    simp [wrapSvcState, hf, hs]
  | exec_svc_movprfx _ _ _ => exact hs

/-- Every `Step Program.pureMem s s'` preserves all frozen (`Perm.rx` / `Perm.ro`) memory cells. -/
theorem step_pureMem_keepsFrozen {s s' : State} (hstep : Step Program.pureMem s s') :
    KeepsFrozen s.mem s'.mem := by
  cases hstep with
  | halt_unmapped _ _ => exact keepsFrozen_refl _
  | exec _ _ _ hex => exact (execInst_rel_props hex).2.2.2.1
  | exec_svc _ _ _ hsvc =>
    rcases hsvc with ⟨sRaw, sve', _, _, _, rfl⟩
    intro a hf
    simp [wrapSvcState, hf]
  | exec_svc_movprfx _ _ _ => exact keepsFrozen_refl _

/-- If `KeepsFrozen m0 m` and `[pc, pc + 4)` is mapped `Perm.rx` in `m0`, then instruction fetch
    at `pc` in `m` equals instruction fetch at `pc` in `m0`. -/
theorem fetchMem_eq_of_keepsFrozen_rx {prog : Program} {m0 m : Memory} {pc : BitVec 64}
    (hkf : KeepsFrozen m0 m) (hrx : isRxWord m0 pc = true) :
    prog.fetchMem m pc = prog.fetchMem m0 pc := by
  have hcell : ∀ i, i < 4 → m.cells (pc + BitVec.ofNat 64 i) = m0.cells (pc + BitVec.ofNat 64 i) := by
    intro i hi
    have hp := allPerm_at (m := m0) (addr := pc) 4 i hi hrx
    have hprx : m0.perm (pc + BitVec.ofNat 64 i) = some Perm.rx := by simpa using hp
    exact hkf (pc + BitVec.ofNat 64 i) (by simp [hprx, Perm.frozen, Perm.rx])
  have hperm : ∀ i, i < 4 → m.perm (pc + BitVec.ofNat 64 i) = m0.perm (pc + BitVec.ofNat 64 i) :=
    fun i hi => by simp only [Mem.perm, hcell i hi]
  have hread : ∀ i, i < 4 → m.read8 (pc + BitVec.ofNat 64 i) = m0.read8 (pc + BitVec.ofNat 64 i) :=
    fun i hi => by simp only [Mem.read8, hcell i hi]
  have hce : m.canExec pc 4 = m0.canExec pc 4 := by
    simp only [Mem.canExec, Mem.allPerm]
    have h0 := hperm 0 (by omega)
    have h1 := hperm 1 (by omega)
    have h2 := hperm 2 (by omega)
    have h3 := hperm 3 (by omega)
    have ha0 : pc + BitVec.ofNat 64 0 = pc := by simp
    have ha1 : pc + BitVec.ofNat 64 1 = pc + 1#64 := rfl
    have ha2 : pc + BitVec.ofNat 64 2 = pc + 1#64 + 1#64 := by rw [BitVec.add_assoc]; rfl
    have ha3 : pc + BitVec.ofNat 64 3 = pc + 1#64 + 1#64 + 1#64 := by
      rw [BitVec.add_assoc, BitVec.add_assoc]; rfl
    rw [ha0] at h0; rw [ha1] at h1; rw [ha2] at h2; rw [ha3] at h3
    rw [h0, h1, h2, h3]
  have hr32 : m.read32 pc = m0.read32 pc := by
    simp only [Mem.read32]
    rw [hread 0 (by omega), hread 1 (by omega), hread 2 (by omega), hread 3 (by omega)]
  unfold CpuProgram.fetchMem
  rw [hce, hr32]

/-- Each of the 4 bytes of an `isRxWord m pc` word has `Perm.rx` in `m`. -/
theorem isRxWord_perm_at {m : Memory} {pc : BitVec 64} (hrx : isRxWord m pc = true)
    (i : Nat) (hi : i < 4) : m.perm (pc + BitVec.ofNat 64 i) = some Perm.rx := by
  simpa using allPerm_at (m := m) (addr := pc) 4 i hi hrx

/-- If all 4 bytes of `[s.pc, s.pc + 4)` are `.synced` in `s.icache`, then
    `prog.fetchState s = prog.fetchMem s.mem s.pc`. -/
theorem fetchState_eq_fetchMem_of_word_synced {prog : Program} {s : State}
    (hic : ∀ i, i < 4 → s.icache (s.pc + BitVec.ofNat 64 i) = .synced) :
    prog.fetchState s = prog.fetchMem s.mem s.pc := by
  have hall : s.allIcacheSynced s.pc 4 = true := by
    have h0 : s.icache s.pc = .synced := by simpa using hic 0 (by omega)
    have h1 : s.icache (s.pc + 1#64) = .synced := by simpa using hic 1 (by omega)
    have h2 : s.icache (s.pc + 1#64 + 1#64) = .synced := by
      rw [BitVec.add_assoc]; simpa using hic 2 (by omega)
    have h3 : s.icache (s.pc + 1#64 + 1#64 + 1#64) = .synced := by
      rw [BitVec.add_assoc, BitVec.add_assoc]; simpa using hic 3 (by omega)
    simp only [CpuState.allIcacheSynced, h0, h1, h2, h3]; rfl
  simp only [CpuProgram.fetchState, hall, Bool.not_true, Bool.false_eq_true, ↓reduceIte]

/-- If `KeepsFrozen m0 s.mem`, all 4 bytes of `[s.pc, s.pc + 4)` are `.synced` in `s.icache`, and
    `[s.pc, s.pc + 4)` is mapped `Perm.rx` in `m0`, then `prog.fetchState s = prog.fetchMem m0 s.pc`. -/
theorem fetchState_eq_of_keepsFrozen_rx_word {prog : Program} {m0 : Memory} {s : State}
    (hkf : KeepsFrozen m0 s.mem)
    (hic : ∀ i, i < 4 → s.icache (s.pc + BitVec.ofNat 64 i) = .synced)
    (hrx : isRxWord m0 s.pc = true) :
    prog.fetchState s = prog.fetchMem m0 s.pc :=
  (fetchState_eq_fetchMem_of_word_synced hic).trans (fetchMem_eq_of_keepsFrozen_rx hkf hrx)

/-- Derive `s0.icache a = .synced` for every `a` with `frozenDom a = true` from
    `CodeIcacheSynced codeLoaded s0.icache` and `hfrozen`. -/
theorem codeIcacheSynced_of_frozenDom {codeLoaded : Memory → Prop} {s0 : State}
    {frozenDom : BitVec 64 → Bool}
    (hfrozen : ∀ m, codeLoaded m → ∀ a, frozenDom a = true →
      (m.perm a = some Perm.rx ∨ m.perm a = some Perm.ro) ∧ m.isLazyFree a = false)
    (hic : CodeIcacheSynced codeLoaded s0.icache) :
    ∀ a, frozenDom a = true → s0.icache a = .synced := fun a hdom =>
  hic a fun m hm => by
    rcases (hfrozen m hm a hdom).1 with h | h <;> (rw [h]; decide)

/-- From `CodeIcacheSynced codeLoaded s0.icache` and `∀ m, codeLoaded m → isRxWord m pc = true`,
    every byte of `[pc, pc + 4)` is `.synced` in `s0.icache`. -/
theorem codeIcacheSynced_word_of_isRxWord {codeLoaded : Memory → Prop} {s0 : State}
    {pc : BitVec 64}
    (hic : CodeIcacheSynced codeLoaded s0.icache)
    (hrx : ∀ m, codeLoaded m → isRxWord m pc = true) :
    ∀ i, i < 4 → s0.icache (pc + BitVec.ofNat 64 i) = .synced := fun i hi =>
  hic _ fun m hm => by
    rw [isRxWord_perm_at (hrx m hm) i hi]; decide

/-- If `KeepsFrozen m0 s.mem`, every frozen byte of `m0` is `.synced` in `s.icache`, and
    `[s.pc, s.pc + 4)` is mapped `Perm.rx` in `m0`, then `prog.fetchState s = prog.fetchMem m0 s.pc`. -/
theorem fetchState_eq_of_keepsFrozen_rx {prog : Program} {m0 : Memory} {s : State}
    (hkf : KeepsFrozen m0 s.mem)
    (hic : ∀ a, (m0.perm a).frozen = true → s.icache a = .synced)
    (hrx : isRxWord m0 s.pc = true) :
    prog.fetchState s = prog.fetchMem m0 s.pc :=
  fetchState_eq_of_keepsFrozen_rx_word hkf
    (fun i hi => hic _ (by rw [isRxWord_perm_at hrx i hi]; decide)) hrx

/-- Multi-step preservation of `exclFails` along any `StepsTrace Program.pureMem` trace whose
    executed PCs all lie in `Perm.rx` cells of `s0.mem` with no `STXR`/`STXP` instruction. -/
private theorem stepEffects_eq_some {prog : Program} {s s' : State} {inst : Instr}
    (h : prog.fetchState s = some inst) :
    Arm64.stepEffects prog s s' = .pc s.pc :: instEffects s s' inst := by
  delta Arm64.stepEffects; rw [h]

private theorem stepEffects_eq_none {prog : Program} {s s' : State}
    (h : prog.fetchState s = none) :
    Arm64.stepEffects prog s s' = [.pc s.pc] := by
  delta Arm64.stepEffects; rw [h]

private theorem stepEffects_head_pc (prog : Program) (s s' : State) :
    ∃ tail, Arm64.stepEffects prog s s' = .pc s.pc :: tail := by
  cases hf : prog.fetchState s with
  | none => exact ⟨[], stepEffects_eq_none hf⟩
  | some inst => exact ⟨instEffects s s' inst, stepEffects_eq_some hf⟩

private theorem stepEffects_svc0_eq {prog : Program} {s s' : State}
    (hfetch : prog.fetchState s = some (.system false 0#16)) :
    Arm64.stepEffects prog s s' = .pc s.pc :: linuxSvcEffects s s' := by
  rw [stepEffects_eq_some hfetch]
  delta instEffects
  cases s.dit <;> rfl

theorem exclFails_of_noStxr_trace {s0 sf : State} {eff : List Effect}
    (hsteps : StepsTrace Program.pureMem s0 sf eff)
    (hnoStxr : ∀ p, Effect.pc p ∈ eff →
      isRxWord s0.mem p = true ∧
      ∀ inst, Program.pureMem.fetchMem s0.mem p = some inst → isStxrInstr inst = false) :
    sf.exclFails = s0.exclFails := by
  suffices ∀ s1 s2 tr, StepsTrace Program.pureMem s1 s2 tr →
      KeepsFrozen s0.mem s1.mem →
      (∀ p, Effect.pc p ∈ tr →
        isRxWord s0.mem p = true ∧
        ∀ inst, Program.pureMem.fetchMem s0.mem p = some inst → isStxrInstr inst = false) →
      s2.exclFails = s1.exclFails by
    exact this s0 sf eff hsteps (keepsFrozen_refl _) hnoStxr
  intro s1 s2 tr hst
  induction hst with
  | refl _ => intro _ _; rfl
  | @step u v w tr' h1 h2 ih =>
    intro hkf hno
    have hpc_mem : Effect.pc u.pc ∈ stepEffects Program.pureMem u v := by
      rcases stepEffects_head_pc Program.pureMem u v with ⟨tail, htail⟩
      rw [htail]; exact List.mem_cons_self ..
    have hu := hno u.pc (List.mem_append_left tr' hpc_mem)
    have hfeq := fetchMem_eq_of_keepsFrozen_rx (prog := Program.pureMem) hkf hu.1
    have h1_eq : v.exclFails = u.exclFails :=
      step_exclFails_eq h1 fun inst hf => hu.2 inst (hfeq ▸ hf)
    have hrest := ih (keepsFrozen_trans hkf (step_pureMem_keepsFrozen h1))
      (fun p hp => hno p (List.mem_append_right _ hp))
    exact hrest.trans h1_eq

theorem fpsr_of_noFpsr_trace {s0 sf : State} {eff : List Effect}
    (hsteps : StepsTrace Program.pureMem s0 sf eff)
    (hnoFpsr : ∀ p, Effect.pc p ∈ eff →
      isRxWord s0.mem p = true ∧
      ∀ inst, Program.pureMem.fetchMem s0.mem p = some inst → isFpsrWriteInstr inst = false) :
    sf.fpsr = s0.fpsr := by
  suffices ∀ s1 s2 tr, StepsTrace Program.pureMem s1 s2 tr →
      KeepsFrozen s0.mem s1.mem →
      (∀ p, Effect.pc p ∈ tr →
        isRxWord s0.mem p = true ∧
        ∀ inst, Program.pureMem.fetchMem s0.mem p = some inst → isFpsrWriteInstr inst = false) →
      s2.fpsr = s1.fpsr by
    exact this s0 sf eff hsteps (keepsFrozen_refl _) hnoFpsr
  intro s1 s2 tr hst
  induction hst with
  | refl _ => intro _ _; rfl
  | @step u v w tr' h1 h2 ih =>
    intro hkf hno
    have hpc_mem : Effect.pc u.pc ∈ stepEffects Program.pureMem u v := by
      rcases stepEffects_head_pc Program.pureMem u v with ⟨tail, htail⟩
      rw [htail]; exact List.mem_cons_self ..
    have hu := hno u.pc (List.mem_append_left tr' hpc_mem)
    have hfeq := fetchMem_eq_of_keepsFrozen_rx (prog := Program.pureMem) hkf hu.1
    have h1_eq : v.fpsr = u.fpsr :=
      step_fpsr_eq h1 fun inst hf => hu.2 inst (hfeq ▸ hf)
    have hrest := ih (keepsFrozen_trans hkf (step_pureMem_keepsFrozen h1))
      (fun p hp => hno p (List.mem_append_right _ hp))
    exact hrest.trans h1_eq

/-- Frame `tpidrOwn .full s0.tpidrEl0` automatically across any `ReachesEff` derivation whose
    precondition `F ∗ P_pre` embeds `P_pre` via `GroundHoldsExactBupd`, returning a `GroundHoldsAt`
    precondition `P_pre'` that carries `tpidrOwn .full s0.tpidrEl0` through to the postcondition so
    `GroundHoldsAt.tpidrOwn_sound` discharges `sf.tpidrEl0 = s0.tpidrEl0`. -/
theorem tpidr_preserved_via_frame {onExit : ProcessOutcome → List Effect → Prop}
    {entry : BitVec 64} {s0 : State} {h_pre : GroundHeap} {F P_pre : AtomSep.SepProp}
    {Q : BitVec 64 → AtomSep.SepProp}
    (hva : UserVaMappedMem s0.mem) (hsig : SigStateInvState s0)
    (hm : h_pre.Matches s0.mem)
    (hexact : GroundHoldsExactBupd h_pre P_pre)
    (hreach : ReachesEff onExit entry (F ∗ P_pre) Q)
    (hfpcr : s0.fpcr = 0#32 := by assumption)
    (hmov : s0.sve.pendingMovprfx = none := by assumption) :
    ∃ P_pre' : AtomSep.SepProp,
      GroundHoldsAt s0 h_pre P_pre' ∧
      ReachesEff onExit entry (F ∗ P_pre') (fun pc' => Q pc' ∗ tpidrOwn .full s0.tpidrEl0) := by
  obtain ⟨P_ex, hupd, hh⟩ := hexact
  have htp0 : GroundHoldsAt s0 GroundHeap.empty (tpidrOwn .full s0.tpidrEl0) :=
    GroundHoldsAt.tpidrOwn_full_holdsAt hva hsig hfpcr hmov
  have hpre_at : GroundHoldsAt s0 h_pre (P_ex ∗ tpidrOwn .full s0.tpidrEl0) := by
    have hsep := GroundHoldsExact.sep_holdsAt (GroundHeap.disjoint_symm (gh_disjoint_empty_left h_pre))
      hm hh htp0
    rwa [gh_union_comm_of_disjoint (GroundHeap.disjoint_symm (gh_disjoint_empty_left h_pre)),
      gh_union_empty_left] at hsep
  refine ⟨P_ex ∗ tpidrOwn .full s0.tpidrEl0, hpre_at, ?_⟩
  have hbupd : (F ∗ (P_ex ∗ tpidrOwn .full s0.tpidrEl0)) ⊢
      |==> ((F ∗ P_pre) ∗ tpidrOwn .full s0.tpidrEl0) := by
    have hrw : (F ∗ (P_ex ∗ tpidrOwn .full s0.tpidrEl0)) ⊢
        (P_ex ∗ (F ∗ tpidrOwn .full s0.tpidrEl0)) := by sep_perm
    refine Entails.trans hrw ?_
    refine Entails.trans (sepConj_mono hupd (Entails.refl _)) ?_
    refine Entails.trans (bupd_frame_r _ _) ?_
    exact bupd_mono (by sep_perm)
  exact ReachesEff.bupd_left hbupd (ReachesEff.frame (tpidrOwn .full s0.tpidrEl0) hreach)

/-- Enter `ctUnboundedCtx` from the initial unbounded adequacy bundle for an arbitrary entry `dit`
    and target `Dfrac` (`dq = .full` or `dq = .discarded`). -/
theorem enter_ctUnboundedCtx_dit (dit : Bool) (dq : Dfrac)
    (hdq : dq = .full ∨ dq = .discarded) :
    (effectsOwn [] ∗ ctTraceOwn [] ∗ syscallTraceOwn [] ∗ ditOwn .full dit ∗ memCreditsUnbounded) ⊢
      |==> (ctUnboundedCtx ∗ ctTraceOwn [] ∗ ditOwn dq dit) := by
  have hdit : ditOwn .full dit ⊢ |==> ditOwn dq dit := by
    rcases hdq with rfl | rfl
    · exact bupd_intro _
    · exact ditOwn_persist .full dit
  have h1 :
      (effectsOwn [] ∗ ctTraceOwn [] ∗ syscallTraceOwn [] ∗ ditOwn .full dit ∗ memCreditsUnbounded) ⊢
      ((effectsOwn [] ∗ syscallTraceOwn [] ∗ memCreditsUnbounded) ∗ ctTraceOwn [] ∗ ditOwn .full dit) := by
    sep_perm
  refine Entails.trans h1 ?_
  have hctx :
      (effectsOwn [] ∗ syscallTraceOwn [] ∗ memCreditsUnbounded) ⊢ |==> ctUnboundedCtx := by
    unfold ctUnboundedCtx
    refine Entails.trans (sepConj_mono (effectsOwn_discard [])
      (sepConj_mono (syscallTraceOwn_discard []) (bupd_intro _))) ?_
    refine Entails.trans (sepConj_mono (Entails.refl _) (bupd_sepConj _ _)) ?_
    exact bupd_sepConj _ _
  refine Entails.trans (sepConj_mono hctx (sepConj_mono (bupd_intro _) hdit)) ?_
  refine Entails.trans (sepConj_mono (Entails.refl _) (bupd_sepConj _ _)) ?_
  exact bupd_sepConj _ _

/-- General CT-mode pure/register instruction stepper working for **any** `dit : Bool` and
    explicit non-`.varTime` effect delta `delta` (covers bitwise `FMOV`, `MRS`/`MSR NZCV`, and
    arbitrary-`DIT` `.classicCt` steps). -/
theorem step_pure_nonDit_ct {onExit : ProcessOutcome → List Effect → Prop}
    {pc nextPc : BitVec 64} {word : BitVec 32} {inst : Instr} {rb rb' : MachineRegs}
    {dq : Dfrac} {dit : Bool} {ct0 delta : List Effect}
    (halign : pc.toNat % 4 = 0)
    (hdec : Arm64.decode word = some inst)
    (heval : evalPureInstr? pc inst rb = some (nextPc, rb'))
    (hdit_pres : ∀ s : State, (execInstPure inst s).dit = s.dit)
    (heff : ∀ s : State, s.status = .Running → s.pc = pc → MachineRegs.ofState s = rb →
      s.dit = dit → instEffects s (execInstPure inst s) inst = delta)
    (hct : ctTrace? (.pc pc :: delta) = some (.pc pc :: delta))
    (hsy : syscallTrace (.pc pc :: delta) = [])
    (hmem : memAccessBytes (.pc pc :: delta) = 0)
    (hcpu : instrSupportedBy .baseline inst = true := by rfl) :
    ReachesEffAt onExit pc
      (codeAt pc (leBytes32 word) ∗ (effectsIgnored ∗ ctTraceOwn ct0 ∗ ditOwn dq dit) ∗ regsOwn rb)
      nextPc
      ((effectsIgnored ∗ ctTraceOwn (ct0 ++ (.pc pc :: delta)) ∗ ditOwn dq dit) ∗ regsOwn rb') := by
  have hnot_svc : inst ≠ .system false 0#16 := by intro h; subst h; cases heval
  have hdet : isDetPureInst inst = true := by unfold isDetPureInst; split <;> first | rfl | cases heval
  have hnm : isMovprfxInst inst = false := by unfold isMovprfxInst; split <;> first | rfl | cases heval
  refine ReachesEff.step_pure_instr_eff_inv halign hdec
    (EffStep.ct_zero (Pdelta := fun d => d = .pc pc :: delta)
      (fun _ h => by subst h; exact hct)
      (fun _ h => by subst h; exact hsy)
      (fun _ h => by subst h; exact hmem))
    ?_ hnot_svc hdet hnm
  intro s hrun hpc hrb hdit _hva hfpcr
  have hs := evalPureInstr?_sound (s := s) hpc hfpcr (hrb ▸ heval)
    (instrSupportedBy_of_baseline hcpu s.cpu)
  rw [hdit_pres s] at hs
  have hie := heff s hrun hpc hrb hdit
  refine ⟨by rw [hs]; exact hrun, by rw [hs]; rfl,
    by rw [hs]; exact MachineRegs.ofState_applyToState _ _, by rw [hie],
    by rw [hs]; rfl, by rw [hs]; rfl, by rw [hs]; rfl, by rw [hs]; rfl, by rw [hs]; rfl,
    by rw [hs]; rfl, by rw [hs]; rfl, by rw [hs]; rfl, by rw [hs]; rfl, by rw [hs]; rfl,
    by rw [hs]; rfl, by rw [hs]; rfl, by rw [hs]; rfl, by rw [hs]; rfl⟩

/-- General CT-mode `CpuProfile`-gated pure/register instruction stepper working for **any**
    `dit : Bool` and explicit non-`.varTime` effect delta `delta`, requiring persistent
    `cpuProp Pcpu` with `∀ c, Pcpu c → instrSupportedBy c inst = true`. -/
theorem step_pure_nonDit_ct_cpu {onExit : ProcessOutcome → List Effect → Prop}
    {pc nextPc : BitVec 64} {word : BitVec 32} {inst : Instr} {rb rb' : MachineRegs}
    {dq : Dfrac} {dit : Bool} {ct0 delta : List Effect} {Pcpu : CpuProfile → Prop}
    (halign : pc.toNat % 4 = 0)
    (hdec : Arm64.decode word = some inst)
    (heval : evalPureInstr? pc inst rb = some (nextPc, rb'))
    (hcpu : ∀ c, Pcpu c → instrSupportedBy c inst = true := by intro c h; exact h)
    (hdit_pres : ∀ s : State, (execInstPure inst s).dit = s.dit := evalPureInstr?_dit_eq heval)
    (heff : ∀ s : State, s.status = .Running → s.pc = pc → MachineRegs.ofState s = rb →
      s.dit = dit → Pcpu s.cpu → instEffects s (execInstPure inst s) inst = delta)
    (hct : ctTrace? (.pc pc :: delta) = some (.pc pc :: delta))
    (hsy : syscallTrace (.pc pc :: delta) = [])
    (hmem : memAccessBytes (.pc pc :: delta) = 0) :
    ReachesEffAt onExit pc
      (codeAt pc (leBytes32 word) ∗ (effectsIgnored ∗ ctTraceOwn ct0 ∗ ditOwn dq dit) ∗
        cpuProp Pcpu ∗ regsOwn rb)
      nextPc
      ((effectsIgnored ∗ ctTraceOwn (ct0 ++ (.pc pc :: delta)) ∗ ditOwn dq dit) ∗ regsOwn rb') := by
  have hnot_svc : inst ≠ .system false 0#16 := by intro h; subst h; cases heval
  have hnot_dit : (match (generalizing := false) inst with
      | .msrDitImm _ => true | .sysReg false sysreg _ => sysreg == 0x5a15#15 | _ => false) = false := by
    split <;> first | cases heval | rfl
  have hdet : isDetPureInst inst = true := by unfold isDetPureInst; split <;> first | rfl | cases heval
  have hnm : isMovprfxInst inst = false := by unfold isMovprfxInst; split <;> first | rfl | cases heval
  have hnot_ldxr : isExclLoadInst inst = false := by unfold isExclLoadInst; split <;> first | rfl | cases heval
  refine ReachesEff.step_pure_instr_eff_inv_cpu (Pcpu := Pcpu) halign hdec
    (EffStep.ct_zero (Pdelta := fun d => d = .pc pc :: delta)
      (fun _ h => by subst h; exact hct)
      (fun _ h => by subst h; exact hsy)
      (fun _ h => by subst h; exact hmem))
    ?_ hnot_svc hnot_dit hdet hnm hnot_ldxr
  intro s hrun hpc hrb hdit _hva hfpcr hPcpu
  have hs := evalPureInstr?_sound (s := s) hpc hfpcr (hrb ▸ heval) (hcpu s.cpu hPcpu)
  rw [hdit_pres s] at hs
  have hie := heff s hrun hpc hrb hdit hPcpu
  refine ⟨by rw [hs]; exact hrun, by rw [hs]; rfl,
    by rw [hs]; exact MachineRegs.ofState_applyToState _ _, by rw [hie],
    by rw [hs]; rfl, by rw [hs]; rfl, by rw [hs]; rfl, by rw [hs]; rfl, by rw [hs]; rfl,
    by rw [hs]; rfl, by rw [hs]; rfl, by rw [hs]; rfl, by rw [hs]; rfl, by rw [hs]; rfl,
    by rw [hs]; rfl, by rw [hs]; rfl, by rw [hs]; rfl, by rw [hs]; rfl⟩

/-- CT-mode bitwise GPR↔SIMD `FMOV (general)` stepper under `PSTATE.DIT = 1`: records the exact
    `.nonDit` source-operand observation emitted by `Arm64.stepEffects`, which
    `stripNonDitAfter` erases cleanly under `LeakageModel.armFeatDitPlusFmov`. -/
theorem step_bitwise_fmov_ct {onExit : ProcessOutcome → List Effect → Prop}
    {pc nextPc : BitVec 64} {word : BitVec 32}
    {sf : Bool} {ftype rmode : BitVec 2} {opcode : BitVec 3} {rn rd : VReg}
    {rb rb' : MachineRegs} {dq : Dfrac} {ct0 : List Effect} {vals : List (BitVec 64)}
    (halign : pc.toNat % 4 = 0)
    (hdec : Arm64.decode word = some (.fmovGprVec sf ftype rmode opcode rn rd))
    (hbw : fmovGprVecIsBitwise sf ftype rmode opcode = true)
    (heval : evalPureInstr? pc (.fmovGprVec sf ftype rmode opcode rn rd) rb = some (nextPc, rb'))
    (hvals : ∀ s : State, MachineRegs.ofState s = rb →
      nonDitDataVals s (execInstPure (.fmovGprVec sf ftype rmode opcode rn rd) s)
        (.fmovGprVec sf ftype rmode opcode rn rd) [] = vals)
    (hne : vals ≠ []) :
    ReachesEffAt onExit pc
      (codeAt pc (leBytes32 word) ∗ (effectsIgnored ∗ ctTraceOwn ct0 ∗ ditOwn dq true) ∗ regsOwn rb)
      nextPc
      ((effectsIgnored ∗ ctTraceOwn (ct0 ++ [.pc pc, .nonDit vals]) ∗ ditOwn dq true) ∗ regsOwn rb') := by
  refine step_pure_nonDit_ct halign hdec heval
    (fun s => (execInstPure_exclFails_dit_keepsFrozen _ s).2.1 rfl) ?_ rfl rfl rfl
  intro s _ _ hrb _
  have hbase : instEffectsBase s (execInstPure (.fmovGprVec sf ftype rmode opcode rn rd) s)
      (.fmovGprVec sf ftype rmode opcode rn rd) = [] := by
    change (if fmovGprVecIsBitwise sf ftype rmode opcode then [] else [Effect.varTime]) = []
    rw [hbw]; rfl
  delta instEffects
  rw [hbase, show isDitCovered (.fmovGprVec sf ftype rmode opcode rn rd) = false by rfl]
  simp only [Bool.and_false, Bool.false_eq_true, ↓reduceIte, hvals s hrb]
  cases hv : vals with
  | nil => exact absurd hv hne
  | cons _ _ => rfl

/-- CT-mode `MRS Xt, NZCV` stepper working for **any** `dit : Bool`. -/
theorem step_mrs_nzcv_ct {onExit : ProcessOutcome → List Effect → Prop}
    {pc : BitVec 64} {word : BitVec 32} {rt : Reg} {rb : MachineRegs}
    {dq : Dfrac} {dit : Bool} {ct0 : List Effect}
    (halign : pc.toNat % 4 = 0)
    (hdec : Arm64.decode word = some (.sysReg true 0x5a10#15 rt)) :
    let nzcv : BitVec 64 := pstateBits rb.pstate <<< 28
    ReachesEffAt onExit pc
      (codeAt pc (leBytes32 word) ∗ (effectsIgnored ∗ ctTraceOwn ct0 ∗ ditOwn dq dit) ∗ regsOwn rb)
      (pc + 4#64)
      ((effectsIgnored ∗ ctTraceOwn (ct0 ++ [.pc pc, .nonDit [nzcv]]) ∗ ditOwn dq dit) ∗
        regsOwn (rb.writeReg64 rt nzcv)) := by
  intro nzcv
  refine ReachesEff.step_pure_instr_eff_inv halign hdec
    (EffStep.ct_zero (Pdelta := fun d => d = [.pc pc, .nonDit [nzcv]])
      (fun _ h => by subst h; rfl)
      (fun _ h => by subst h; rfl)
      (fun _ h => by subst h; rfl))
    ?_ (fun h => by cases h)
  intro s hrun hpc hrb _ _ _
  have hps : s.pstate = rb.pstate := by subst hrb; rfl
  have hbit :
      (let ps := s.pstate
       let b (x : Bool) (i : Nat) : BitVec 64 := if x then 1#64 <<< i else 0#64
       b ps.n 31 ||| b ps.z 30 ||| b ps.c 29 ||| b ps.v 28) = nzcv := by
    dsimp only [nzcv]; rw [hps]
    cases rb.pstate with
    | mk n z c v => cases n <;> cases z <;> cases c <;> cases v <;> decide
  have hex : execInstPure (.sysReg true 0x5a10#15 rt) s = (s.writeReg64 rt nzcv).advancePC := by
    change (s.writeReg64 rt
      (let ps := s.pstate
       let b (x : Bool) (i : Nat) : BitVec 64 := if x then 1#64 <<< i else 0#64
       b ps.n 31 ||| b ps.z 30 ||| b ps.c 29 ||| b ps.v 28)).advancePC = _
    rw [hbit]
  have hie : instEffects s (execInstPure (.sysReg true 0x5a10#15 rt) s) (.sysReg true 0x5a10#15 rt) =
      [.nonDit [nzcv]] := by
    change (if s.dit && false then [] else [Effect.nonDit [pstateBits s.pstate <<< 28]]) = [Effect.nonDit [nzcv]]
    rw [Bool.and_false, hps]; rfl
  have hrb' : MachineRegs.ofState (s.writeReg64 rt nzcv).advancePC = rb.writeReg64 rt nzcv := by
    subst hrb
    exact MachineRegs.ofState_writeReg64 s rt nzcv
  refine ⟨by rw [hex]; simpa [CpuState.writeReg64, CpuState.advancePC] using hrun,
    by rw [hex]; simpa [CpuState.writeReg64, CpuState.advancePC] using congrArg (· + 4#64) hpc,
    by rw [hex]; exact hrb', by rw [hie],
    by rw [hex]; rfl, by rw [hex]; rfl, by rw [hex]; rfl, by rw [hex]; rfl,
    by rw [hex]; rfl, by rw [hex]; rfl, by rw [hex]; rfl, by rw [hex]; rfl,
    by rw [hex]; rfl, by rw [hex]; rfl, by rw [hex]; rfl, by rw [hex]; rfl,
    by rw [hex]; rfl, by rw [hex]; rfl⟩

/-- CT-mode `MSR NZCV, Xt` stepper working for **any** `dit : Bool`. -/
theorem step_msr_nzcv_ct {onExit : ProcessOutcome → List Effect → Prop}
    {pc : BitVec 64} {word : BitVec 32} {rt : Reg} {rb : MachineRegs}
    {dq : Dfrac} {dit : Bool} {ct0 : List Effect}
    (halign : pc.toNat % 4 = 0)
    (hdec : Arm64.decode word = some (.sysReg false 0x5a10#15 rt)) :
    let v := rb.readReg64 rt
    let ps' : PState := PState.ofBits4 (v.extractLsb' 28 4)
    ReachesEffAt onExit pc
      (codeAt pc (leBytes32 word) ∗ (effectsIgnored ∗ ctTraceOwn ct0 ∗ ditOwn dq dit) ∗ regsOwn rb)
      (pc + 4#64)
      ((effectsIgnored ∗ ctTraceOwn (ct0 ++ [.pc pc, .nonDit [v]]) ∗ ditOwn dq dit) ∗
        regsOwn { rb with pstate := ps' }) := by
  intro v ps'
  refine ReachesEff.step_pure_instr_eff_inv halign hdec
    (EffStep.ct_zero (Pdelta := fun d => d = [.pc pc, .nonDit [v]])
      (fun _ h => by subst h; rfl)
      (fun _ h => by subst h; rfl)
      (fun _ h => by subst h; rfl))
    ?_ (fun h => by cases h)
  intro s hrun hpc hrb _ _ _
  have hread : s.readReg64 rt = v := by subst hrb; exact (MachineRegs.readReg64_ofState s rt).symm
  have hex : execInstPure (.sysReg false 0x5a10#15 rt) s = (s.setPState ps').advancePC := by
    change (s.setPState (PState.ofBits4 ((s.readReg64 rt).extractLsb' 28 4))).advancePC = _
    rw [hread]
  have hie : instEffects s (execInstPure (.sysReg false 0x5a10#15 rt) s) (.sysReg false 0x5a10#15 rt) =
      [.nonDit [v]] := by
    change (if s.dit && false then [] else [Effect.nonDit [s.readReg64 rt]]) = [Effect.nonDit [v]]
    rw [Bool.and_false, hread]; rfl
  have hrb' : MachineRegs.ofState (s.setPState ps').advancePC = { rb with pstate := ps' } := by
    subst hrb; rfl
  refine ⟨by rw [hex]; exact hrun, by rw [hex]; exact congrArg (· + 4#64) hpc,
    by rw [hex]; exact hrb', by rw [hie],
    by rw [hex]; rfl, by rw [hex]; rfl, by rw [hex]; rfl, by rw [hex]; rfl,
    by rw [hex]; rfl, by rw [hex]; rfl, by rw [hex]; rfl, by rw [hex]; rfl,
    by rw [hex]; rfl, by rw [hex]; rfl, by rw [hex]; rfl, by rw [hex]; rfl,
    by rw [hex]; rfl, by rw [hex]; rfl⟩

/-- CT-mode pure/RET instruction stepper working for **any** `dit : Bool` (for `.classicCt` proofs
    where `PSTATE.DIT` may be `0` or `1`). -/
theorem step_pure_anyDit_ct {onExit : ProcessOutcome → List Effect → Prop}
    {pc nextPc : BitVec 64} {word : BitVec 32} {inst : Instr} {rb rb' : MachineRegs}
    {dq : Dfrac} {dit : Bool} {ct0 : List Effect} {vals : List (BitVec 64)}
    (halign : pc.toNat % 4 = 0)
    (hdec : Arm64.decode word = some inst)
    (heval : evalPureInstr? pc inst rb = some (nextPc, rb'))
    (hpure : isCtPureNoEff inst = true := by decide)
    (hdit_pres : ∀ s : State, (execInstPure inst s).dit = s.dit := by
      exact execInstPure_dit_of_isPureAluBranch (by decide))
    (hvals : ∀ s : State, MachineRegs.ofState s = rb →
      nonDitDataVals s (execInstPure inst s) inst [] = vals) :
    let delta : List Effect :=
      if dit then [] else match vals with | [] => [] | vs => [.nonDit vs]
    ReachesEffAt onExit pc
      (codeAt pc (leBytes32 word) ∗ (effectsIgnored ∗ ctTraceOwn ct0 ∗ ditOwn dq dit) ∗ regsOwn rb)
      nextPc
      ((effectsIgnored ∗ ctTraceOwn (ct0 ++ (.pc pc :: delta)) ∗ ditOwn dq dit) ∗ regsOwn rb') := by
  intro delta
  have hct : ctTrace? (.pc pc :: delta) = some (.pc pc :: delta) := by
    dsimp only [delta]; cases dit <;> (try rfl); cases vals <;> rfl
  have hsy : syscallTrace (.pc pc :: delta) = [] := by
    dsimp only [delta]; cases dit <;> (try rfl); cases vals <;> rfl
  have hmem : memAccessBytes (.pc pc :: delta) = 0 := by
    dsimp only [delta]; cases dit <;> (try rfl); cases vals <;> rfl
  have hcpu : instrSupportedBy .baseline inst = true := by
    cases inst <;> simp only [isCtPureNoEff, isDitCovered, instrSupportedBy, Bool.and_eq_true] at hpure ⊢ <;>
      first | rfl | exact absurd hpure (by decide) | exact absurd hpure.2 (by decide) | simp [hpure.2]
  refine step_pure_nonDit_ct halign hdec heval hdit_pres ?_ hct hsy hmem hcpu
  intro s _ _ hrb hdit
  have hbase : instEffectsBase s (execInstPure inst s) inst = [] :=
    instEffectsBase_eq_nil_of_isCtPureNoEff hpure
  have hcov : isDitCovered inst = true :=
    isDitCovered_of_isCtPureNoEff hpure
  delta instEffects
  simp only [hbase, hdit, hcov, Bool.and_true, hvals s hrb]
  dsimp only [delta]
  cases dit <;> cases vals <;> simp

/-- CT-mode `CpuProfile`-gated pure instruction stepper working for **any** `dit : Bool`
    (for `.classicCt` proofs of optional-ISA crypto/CRC32/SIMD kernels where `PSTATE.DIT` may be
    `0` or `1`). -/
theorem step_pure_anyDit_ct_cpu {onExit : ProcessOutcome → List Effect → Prop}
    {pc nextPc : BitVec 64} {word : BitVec 32} {inst : Instr} {rb rb' : MachineRegs}
    {dq : Dfrac} {dit : Bool} {ct0 : List Effect} {vals : List (BitVec 64)}
    {Pcpu : CpuProfile → Prop}
    (halign : pc.toNat % 4 = 0)
    (hdec : Arm64.decode word = some inst)
    (heval : evalPureInstr? pc inst rb = some (nextPc, rb'))
    (hcpu : ∀ c, Pcpu c → instrSupportedBy c inst = true := by intro c h; exact h)
    (hpure : isCtPureNoEffCpu inst = true := by decide)
    (hdit_pres : ∀ s : State, (execInstPure inst s).dit = s.dit := evalPureInstr?_dit_eq heval)
    (hvals : ∀ s : State, MachineRegs.ofState s = rb →
      nonDitDataVals s (execInstPure inst s) inst [] = vals) :
    let delta : List Effect :=
      if dit then [] else match vals with | [] => [] | vs => [.nonDit vs]
    ReachesEffAt onExit pc
      (codeAt pc (leBytes32 word) ∗ (effectsIgnored ∗ ctTraceOwn ct0 ∗ ditOwn dq dit) ∗
        cpuProp Pcpu ∗ regsOwn rb)
      nextPc
      ((effectsIgnored ∗ ctTraceOwn (ct0 ++ (.pc pc :: delta)) ∗ ditOwn dq dit) ∗ regsOwn rb') := by
  intro delta
  have hct : ctTrace? (.pc pc :: delta) = some (.pc pc :: delta) := by
    dsimp only [delta]; cases dit <;> (try rfl); cases vals <;> rfl
  have hsy : syscallTrace (.pc pc :: delta) = [] := by
    dsimp only [delta]; cases dit <;> (try rfl); cases vals <;> rfl
  have hmem : memAccessBytes (.pc pc :: delta) = 0 := by
    dsimp only [delta]; cases dit <;> (try rfl); cases vals <;> rfl
  refine step_pure_nonDit_ct_cpu (Pcpu := Pcpu) halign hdec heval hcpu hdit_pres ?_ hct hsy hmem
  intro s _ _ hrb hdit hPcpu
  have hbase : instEffectsBase s (execInstPure inst s) inst = [] :=
    instEffectsBase_eq_nil_of_isCtPureNoEffCpu hpure (hcpu s.cpu hPcpu)
  have hcov : isDitCovered inst = true :=
    isDitCovered_of_isCtPureNoEffCpu hpure
  delta instEffects
  simp only [hbase, hdit, hcov, Bool.and_true, hvals s hrb]
  dsimp only [delta]
  cases dit <;> cases vals <;> simp

/-- Direct `RET` stepper working for **any** `dit : Bool` (for `.classicCt` proofs). -/
theorem step_ret_anyDit_ct {onExit : ProcessOutcome → List Effect → Prop}
    {pc : BitVec 64} {word : BitVec 32} {rn : Reg} {rb : MachineRegs}
    {dq : Dfrac} {dit : Bool} {ct0 : List Effect}
    (halign : pc.toNat % 4 = 0)
    (hdec : Arm64.decode word = some (.ret rn)) :
    let delta : List Effect := if dit then [] else [.nonDit [rb.readReg64 rn]]
    ReachesEffAt onExit pc
      (codeAt pc (leBytes32 word) ∗ (effectsIgnored ∗ ctTraceOwn ct0 ∗ ditOwn dq dit) ∗ regsOwn rb)
      (rb.readReg64 rn)
      ((effectsIgnored ∗ ctTraceOwn (ct0 ++ (.pc pc :: delta)) ∗ ditOwn dq dit) ∗ regsOwn rb) := by
  intro delta
  refine step_pure_anyDit_ct halign hdec rfl (show isCtPureNoEff (.ret rn) = true from rfl)
    (fun _ => rfl) (vals := [rb.readReg64 rn]) ?_
  intro s hrb; subst hrb
  change [s.readReg64 rn] = [(MachineRegs.ofState s).readReg64 rn]
  rw [MachineRegs.readReg64_ofState]

/-- CT-mode deterministic `SYS_mmap` (`222`) zero-length error stepper (`rb.x1 = 0`, valid
    anonymous private protection/flags, `rb.x5 = 0`): returns `-EINVAL` in `X0` and appends
    `[.pc pc, .svcObs SYS_MMAP [rb.x0, 0#64, rb.x2, rb.x3, 0#64, 0#64, -EINVAL]]` to `ctTraceOwn`. -/
theorem step_sys_mmap_zero_einval_ct {onExit : ProcessOutcome → List Effect → Prop}
    {pc : BitVec 64} {rb : MachineRegs} {dq : Dfrac} {ct0 : List Effect}
    (halign : pc.toNat % 4 = 0)
    (hnr : rb.x8 = SYS_MMAP)
    (hlen : rb.x1 = 0#64)
    (hprot : rb.x2 = MMAP_PROT_RW ∨ rb.x2 = MMAP_PROT_NONE)
    (hflags : rb.x3 = MMAP_FLAGS_PRIVATE_ANON ∨ rb.x3 = MMAP_FLAGS_PRIVATE_ANON_STACK ∨
      rb.x3 = MMAP_FLAGS_PRIVATE_ANON_FIXED)
    (hoff : rb.x5 = 0#64) :
    ReachesEffAt onExit pc
      (codeAt pc (leBytes32 svc0InstrWord) ∗ (effectsIgnored ∗ ctTraceOwn ct0 ∗ ditOwn dq true) ∗ regsOwn rb)
      (pc + 4#64)
      ((effectsIgnored ∗
        ctTraceOwn (ct0 ++ [.pc pc, .svcObs SYS_MMAP [rb.x0, 0#64, rb.x2, rb.x3, 0#64, 0#64, -EINVAL]]) ∗
        ditOwn dq true) ∗
        regsOwn { rb with x0 := -EINVAL }) :=
  ReachesEff.step_sys_mmap_zero_einval_eff halign hnr hlen hprot hflags hoff
    (EffStep.ct_zero
      (Pdelta := fun d => d = [.pc pc, .svcObs SYS_MMAP [rb.x0, 0#64, rb.x2, rb.x3, 0#64, 0#64, -EINVAL]])
      (fun _ h => by subst h; rfl) (fun _ h => by subst h; rfl) (fun _ h => by subst h; rfl))
    rfl

/-! ## 2. Exact Trace Homomorphisms & `EnvModel` Lifters -/

/-- True when an `Effect` is NOT a syscall observation, external syscall event, or `.varTime`. -/
@[expose] def isNotSvcEffect : Effect → Bool
  | .svcObs _ _ => false
  | .syscall _ => false
  | .varTime => false
  | _ => true

/-- Trace predicate certifying that no syscall or `.varTime` effect appears in `eff`. -/
@[expose] def noSvcEffects (eff : List Effect) : Prop :=
  ∀ e ∈ eff, isNotSvcEffect e = true

/-- True iff `nr` is one of the 6 Linux AArch64 virtual-memory allocator syscalls in
    `Syscall.allocTable` (`brk`, `munmap`, `mremap`, `mmap`, `mprotect`, `madvise`). -/
@[expose] def isAllocSyscallNr (nr : BitVec 64) : Bool :=
  nr == SYS_BRK || nr == SYS_MUNMAP || nr == SYS_MREMAP ||
  nr == SYS_MMAP || nr == SYS_MPROTECT || nr == SYS_MADVISE

/-- True when an `Effect` is either non-syscall or an allocator-only `.svcObs` observation. -/
@[expose] def isAllocOrNonSvcEffect : Effect → Bool
  | .svcObs nr _ => isAllocSyscallNr nr
  | .syscall _ => false
  | .varTime => false
  | _ => true

/-- Every event in `eff` is either a non-syscall observation or an allocator-only `.svcObs`. -/
@[expose] def allocOnlySvcEffects (eff : List Effect) : Prop :=
  ∀ e ∈ eff, isAllocOrNonSvcEffect e = true

/-- Any trace with no syscall observations (`noSvcEffects`) trivially satisfies
    `allocOnlySvcEffects`. -/
theorem allocOnlySvcEffects_of_noSvcEffects {eff : List Effect}
    (h : noSvcEffects eff) : allocOnlySvcEffects eff := by
  intro e he
  have h1 := h e he
  cases e <;> simp_all [isNotSvcEffect, isAllocOrNonSvcEffect]

private theorem ctEffect?_syscall_eq {ev : AsmCore.SyscallEvent} {e' : Effect}
    (he : ctEffect? (.syscall ev) = some e') : ∃ ev', e' = .syscall ev' := by
  cases ev with
  | write _ data _ =>
    cases data <;> (cases he; exact ⟨_, rfl⟩)
  | pwrite64 _ data _ _ =>
    cases data <;> (cases he; exact ⟨_, rfl⟩)
  | sendto _ data _ _ _ =>
    cases data <;> (cases he; exact ⟨_, rfl⟩)
  | recvfrom _ data _ _ _ =>
    cases data <;> (cases he; exact ⟨_, rfl⟩)
  | _ => cases he; exact ⟨_, rfl⟩

/-- If `ctTrace? eff = some ct` and `allocOnlySvcEffects ct`, then `allocOnlySvcEffects eff`. -/
theorem allocOnlySvcEffects_of_ctTrace?_some {eff ct : List Effect}
    (hct : ctTrace? eff = some ct) (hall : allocOnlySvcEffects ct) : allocOnlySvcEffects eff := by
  induction eff generalizing ct with
  | nil => intro _ h; cases h
  | cons e rest ih =>
    simp only [ctTrace?, List.mapM_cons] at hct
    cases he : ctEffect? e with
    | none => rw [he] at hct; cases hct
    | some e' =>
      rw [he] at hct
      cases hr : rest.mapM ctEffect? with
      | none => rw [hr] at hct; cases hct
      | some ctRest =>
        rw [hr] at hct
        simp only [Bind.bind, Option.bind, Pure.pure, Option.some.injEq] at hct
        subst ct
        intro x hx
        rcases List.mem_cons.mp hx with rfl | hx'
        · have he' : isAllocOrNonSvcEffect e' = true := hall e' (List.mem_cons_self ..)
          cases x with
          | svcObs _ _ => cases he; exact he'
          | syscall ev =>
            obtain ⟨ev', rfl⟩ := ctEffect?_syscall_eq he
            cases he'
          | varTime => cases he
          | _ => rfl
        · exact ih hr (fun y hy => hall y (List.mem_cons_of_mem _ hy)) x hx'

/-- True when an `Effect` is not `.pc _`. -/
@[expose] def isNotPc : Effect → Bool
  | .pc _ => false
  | _ => true

/-- Exact trace homomorphism for `LeakageModel.armFeatDitPlusFmov`: strips `.nonDit` events
    immediately following a `.pc p` with `p ∈ fmovPcs`. -/
@[expose] def stripNonDitAfter (fmovPcs : List (BitVec 64)) : Bool → List Effect → List Effect
  | _, [] => []
  | _, .pc pc :: rest => .pc pc :: stripNonDitAfter fmovPcs (fmovPcs.contains pc) rest
  | true, .nonDit _ :: rest => stripNonDitAfter fmovPcs true rest
  | inFmov, e :: rest => e :: stripNonDitAfter fmovPcs inFmov rest

/-- Whether the most recently seen `.pc p` in `eff` (starting from `b`) belongs to `fmovPcs`. -/
@[expose] def endsInFmov (fmovPcs : List (BitVec 64)) : Bool → List Effect → Bool
  | b, [] => b
  | _, .pc pc :: rest => endsInFmov fmovPcs (fmovPcs.contains pc) rest
  | b, _ :: rest => endsInFmov fmovPcs b rest

/-- If `ctTrace? eff = some ct` and `noSvcEffects ct`, then `noSvcEffects eff`. -/
theorem noSvcEffects_of_ctTrace?_some {eff ct : List Effect}
    (hct : ctTrace? eff = some ct) (hno : noSvcEffects ct) : noSvcEffects eff := by
  induction eff generalizing ct with
  | nil => intro _ h; cases h
  | cons e rest ih =>
    simp only [ctTrace?, List.mapM_cons] at hct
    cases he : ctEffect? e with
    | none => rw [he] at hct; cases hct
    | some e' =>
      rw [he] at hct
      cases hr : rest.mapM ctEffect? with
      | none => rw [hr] at hct; cases hct
      | some ctRest =>
        rw [hr] at hct
        simp only [Bind.bind, Option.bind, Pure.pure, Option.some.injEq] at hct
        subst ct
        intro x hx
        rcases List.mem_cons.mp hx with rfl | hx'
        · have he' : isNotSvcEffect e' = true := hno e' (List.mem_cons_self ..)
          cases x with
          | svcObs _ _ => cases he; cases he'
          | syscall ev =>
            obtain ⟨ev', rfl⟩ := ctEffect?_syscall_eq he
            cases he'
          | varTime => cases he
          | _ => rfl
        · exact ih hr (fun y hy => hno y (List.mem_cons_of_mem _ hy)) x hx'

private theorem iovTransferEvents_no_pc (isWrite : Bool) :
    ∀ (iovs : List (BitVec 64 × BitVec 64)) (rem : Nat),
      ∀ e ∈ iovTransferEvents isWrite iovs rem, isNotPc e = true
  | [], rem, _, h => by cases rem <;> cases h
  | _ :: _, 0, _, h => by cases h
  | (b, l) :: rest, rem + 1, e, h => by
    rw [show iovTransferEvents isWrite ((b, l) :: rest) (rem + 1) =
        (if min l.toNat (rem + 1) > 0 then
          [if isWrite then .memWrite b (min l.toNat (rem + 1)) else .memRead b (min l.toNat (rem + 1))]
         else []) ++ iovTransferEvents isWrite rest (rem + 1 - min l.toNat (rem + 1)) from rfl] at h
    rcases List.mem_append.mp h with h1 | h2
    · by_cases hpos : min l.toNat (rem + 1) > 0
      · simp only [hpos, ↓reduceIte, List.mem_singleton] at h1
        rw [h1]; cases isWrite <;> rfl
      · simp only [hpos, ↓reduceIte] at h1; cases h1
    · exact iovTransferEvents_no_pc isWrite rest _ e h2

private def NoPc (l : List Effect) : Prop := ∀ e ∈ l, isNotPc e = true

private theorem noPc_nil : NoPc [] := fun _ h => nomatch h

private theorem noPc_cons {e : Effect} {l : List Effect}
    (he : isNotPc e = true) (hl : NoPc l) : NoPc (e :: l) :=
  fun x hx => by
    rcases List.mem_cons.mp hx with rfl | hx'
    · exact he
    · exact hl x hx'

private theorem noPc_append {l1 l2 : List Effect}
    (h1 : NoPc l1) (h2 : NoPc l2) : NoPc (l1 ++ l2) :=
  fun x hx => by
    rcases List.mem_append.mp hx with h | h
    · exact h1 x h
    · exact h2 x h

private theorem noPc_ite {c : Prop} [Decidable c] {l1 l2 : List Effect}
    (h1 : NoPc l1) (h2 : NoPc l2) : NoPc (if c then l1 else l2) := by
  by_cases hc : c
  · simp only [hc, ↓reduceIte]; exact h1
  · simp only [hc, ↓reduceIte]; exact h2

private theorem noPc_filterMap {α : Type} {l : List α} {f : α → Option Effect}
    (hf : ∀ x e, f x = some e → isNotPc e = true) : NoPc (l.filterMap f) :=
  fun e he => by
    obtain ⟨x, _, hx⟩ := List.mem_filterMap.mp he
    exact hf x e hx

private theorem noPc_map {α : Type} {l : List α} {f : α → Effect}
    (hf : ∀ x, isNotPc (f x) = true) : NoPc (l.map f) :=
  fun e he => by
    obtain ⟨x, _, rfl⟩ := List.mem_map.mp he
    exact hf x

private theorem noPc_option {α : Type} {o : Option α} {f : α → List Effect} {d : List Effect}
    (hs : ∀ x, NoPc (f x)) (hn : NoPc d) :
    NoPc (Option.casesOn o d f) := by
  cases o with
  | none => exact hn
  | some x => exact hs x

private def SvcEffOk (nr : BitVec 64) (l : List Effect) : Prop :=
  ((∃ args, Effect.svcObs nr args ∈ l) ∨ Effect.varTime ∈ l) ∧ NoPc l

private theorem svcEffOk_svcObs {nr : BitVec 64} {args : List (BitVec 64)} {tail : List Effect}
    (htail : NoPc tail) : SvcEffOk nr (.svcObs nr args :: tail) :=
  ⟨Or.inl ⟨args, List.mem_cons_self ..⟩, noPc_cons rfl htail⟩

private theorem svcEffOk_varTime {nr : BitVec 64} {tail : List Effect}
    (htail : NoPc tail) : SvcEffOk nr (.varTime :: tail) :=
  ⟨Or.inr (List.mem_cons_self ..), noPc_cons rfl htail⟩

private theorem svcEffOk_ite {nr : BitVec 64} {c : Prop} [Decidable c] {l1 l2 : List Effect}
    (h1 : SvcEffOk nr l1) (h2 : SvcEffOk nr l2) : SvcEffOk nr (if c then l1 else l2) := by
  by_cases hc : c
  · simp only [hc, ↓reduceIte]; exact h1
  · simp only [hc, ↓reduceIte]; exact h2

private theorem svcEffOk_option {α : Type} {nr : BitVec 64} {o : Option α}
    {f : α → List Effect} {d : List Effect}
    (hs : ∀ x, SvcEffOk nr (f x)) (hn : SvcEffOk nr d) :
    SvcEffOk nr (Option.casesOn o d f) := by
  cases o with
  | none => exact hn
  | some x => exact hs x

private theorem dite_eq_prop {α : Type} {P : α → Prop} {x c : Nat}
    {a : α} {b : ¬ (x = c) → α}
    (ha : P a) (hb : ∀ h, P (b h)) :
    P (dite (x = c) (Eq.ndrec_symm (motive := fun _ => α) (a := c) (b := x) a) b) := by
  by_cases h : x = c
  · subst h; simp only [↓reduceDIte]; exact ha
  · simp only [h, ↓reduceDIte]; exact hb h

private theorem noPc_option_prod {α β : Type} {o : Option (α × β)}
    {f : α → β → List Effect} {d : List Effect}
    (hs : ∀ a b, NoPc (f a b)) (hn : NoPc d) :
    NoPc (Option.casesOn o d (fun p => Prod.casesOn p f)) := by
  cases o with
  | none => exact hn
  | some p => cases p; exact hs _ _

private theorem linuxSvcEffects_ok (s s' : State) :
    SvcEffOk (s.readReg64 Reg.x8) (linuxSvcEffects s s') := by
  delta Arm64.linuxSvcEffects
  cases hst : s'.status with
  | Exited code =>
    delta Arm64.linuxSvcEffects.match_1
    repeat' refine dite_eq_prop ?_ fun _ => ?_
    all_goals first
      | exact svcEffOk_svcObs (noPc_cons rfl noPc_nil)
      | exact svcEffOk_varTime (noPc_cons rfl noPc_nil)
  | Signaled sig =>
    delta Arm64.linuxSvcEffects.match_3
    repeat' refine dite_eq_prop ?_ fun _ => ?_
    all_goals
      repeat' (first
        | exact svcEffOk_svcObs (noPc_cons rfl noPc_nil)
        | (refine svcEffOk_varTime ?_)
        | exact noPc_nil
        | (refine noPc_cons rfl ?_)
        | apply noPc_ite
        | apply noPc_append)
  | Running =>
    dsimp only
    split
    all_goals
      repeat' (first
        | (refine svcEffOk_ite ?_ ?_)
        | (refine svcEffOk_option (fun _ => ?_) ?_)
        | (refine svcEffOk_svcObs ?_)
        | (refine svcEffOk_varTime ?_)
        | exact noPc_nil
        | (refine noPc_cons rfl ?_)
        | (refine noPc_ite ?_ ?_)
        | (refine noPc_append ?_ ?_)
        | (refine noPc_option (fun _ => ?_) ?_)
        | (refine noPc_option_prod (fun _ _ => ?_) ?_)
        | exact iovTransferEvents_no_pc _ _ _
        | exact noPc_map (fun _ => rfl)
        | split)
  | Halted | Panicked | OutOfMemory | Exception _ =>
    exact svcEffOk_varTime noPc_nil

/-- Every branch of `linuxSvcEffects s s'` contains either `.svcObs (s.readReg64 Reg.x8) _`
    or `.varTime`. -/
theorem linuxSvcEffects_has_svc_nr_or_varTime (s s' : State) :
    (∃ args, Effect.svcObs (s.readReg64 Reg.x8) args ∈ linuxSvcEffects s s') ∨
    Effect.varTime ∈ linuxSvcEffects s s' :=
  (linuxSvcEffects_ok s s').1

/-- Every branch of `linuxSvcEffects s s'` contains at least one element with
    `isNotSvcEffect e = false` (`.svcObs` or `.varTime`). -/
theorem linuxSvcEffects_has_svc_or_varTime (s s' : State) :
    ∃ e ∈ linuxSvcEffects s s', isNotSvcEffect e = false := by
  rcases linuxSvcEffects_has_svc_nr_or_varTime s s' with ⟨args, hmem⟩ | hmem
  · exact ⟨_, hmem, rfl⟩
  · exact ⟨_, hmem, rfl⟩

/-- If `noSvcEffects (Arm64.stepEffects Program.pureMem s s')`, then `s` is not about to execute
    `SVC #0`. -/
theorem not_svc_of_noSvcEffects_step {s s' : State}
    (hno : noSvcEffects (Arm64.stepEffects Program.pureMem s s')) :
    Program.pureMem.fetchState s ≠ some (.system false 0#16) := by
  intro hfetch
  rw [stepEffects_svc0_eq hfetch] at hno
  obtain ⟨e, hmem, hfalse⟩ := linuxSvcEffects_has_svc_or_varTime s s'
  have htrue := hno e (List.mem_cons_of_mem _ hmem)
  rw [hfalse] at htrue
  cases htrue

/-- If `allocOnlySvcEffects (Arm64.stepEffects Program.pureMem s s')` and `s` is at `SVC #0`,
    then `s.readReg64 Reg.x8` is one of the 6 `Syscall.allocTable` syscall numbers. -/
theorem isAllocSyscallNr_of_allocOnlySvcEffects_step {s s' : State}
    (hall : allocOnlySvcEffects (Arm64.stepEffects Program.pureMem s s'))
    (hfetch : Program.pureMem.fetchState s = some (.system false 0#16)) :
    isAllocSyscallNr (s.readReg64 Reg.x8) = true := by
  rw [stepEffects_svc0_eq hfetch] at hall
  rcases linuxSvcEffects_has_svc_nr_or_varTime s s' with ⟨args, hmem⟩ | hmem
  · exact hall (.svcObs (s.readReg64 Reg.x8) args) (List.mem_cons_of_mem _ hmem)
  · have hvt := hall .varTime (List.mem_cons_of_mem _ hmem)
    cases hvt

private theorem dispatch_standard_iff_alloc {s sRaw : State}
    (hnr : isAllocSyscallNr (s.readReg64 Reg.x8) = true) :
    Syscall.standard s sRaw ↔ Syscall.alloc s sRaw := by
  have hcases :
      s.readReg64 Reg.x8 = SYS_BRK ∨ s.readReg64 Reg.x8 = SYS_MUNMAP ∨
      s.readReg64 Reg.x8 = SYS_MREMAP ∨ s.readReg64 Reg.x8 = SYS_MMAP ∨
      s.readReg64 Reg.x8 = SYS_MPROTECT ∨ s.readReg64 Reg.x8 = SYS_MADVISE := by
    simp only [isAllocSyscallNr, Bool.or_eq_true, beq_iff_eq] at hnr
    rcases hnr with ((((h | h) | h) | h) | h) | h
    · exact Or.inl h
    · exact Or.inr (Or.inl h)
    · exact Or.inr (Or.inr (Or.inl h))
    · exact Or.inr (Or.inr (Or.inr (Or.inl h)))
    · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl h))))
    · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr h))))
  unfold Syscall.standard Syscall.alloc Syscall.dispatch
  rcases hcases with h | h | h | h | h | h <;> rw [h] <;> rfl

/-- On any non-`SVC #0` state or any `SVC #0` state whose syscall number belongs to
    `Syscall.allocTable`, `Step Program.pureMem` and `Step Program.alloc` coincide. -/
theorem step_pureMem_iff_alloc {s s' : State}
    (hguard : Program.pureMem.fetchState s = some (.system false 0#16) →
      isAllocSyscallNr (s.readReg64 Reg.x8) = true) :
    Step Program.pureMem s s' ↔ Step Program.alloc s s' := by
  constructor
  · intro h
    cases h with
    | exec hr hf hne hex => exact .exec hr hf hne hex
    | halt_unmapped hr hf => exact .halt_unmapped hr hf
    | exec_svc hr hf hmp hsvc =>
      rcases hsvc with ⟨sRaw, sve', hstd, hsve, hmp', rfl⟩
      exact .exec_svc hr hf hmp ⟨sRaw, sve', (dispatch_standard_iff_alloc (hguard hf)).mp hstd, hsve, hmp', rfl⟩
    | exec_svc_movprfx hr hf hmp => exact .exec_svc_movprfx hr hf hmp
  · intro h
    cases h with
    | exec hr hf hne hex => exact .exec hr hf hne hex
    | halt_unmapped hr hf => exact .halt_unmapped hr hf
    | exec_svc hr hf hmp hsvc =>
      rcases hsvc with ⟨sRaw, sve', hall, hsve, hmp', rfl⟩
      exact .exec_svc hr hf hmp ⟨sRaw, sve', (dispatch_standard_iff_alloc (hguard hf)).mpr hall, hsve, hmp', rfl⟩
    | exec_svc_movprfx hr hf hmp => exact .exec_svc_movprfx hr hf hmp

/-- When the fetched instruction is not `SVC #0`, `Step Program.pureMem` and `Step prog`
    are equivalent for any `prog : Program`. -/
theorem step_pureMem_iff_of_not_svc (prog : Program) {s s' : State}
    (hnsvc : Program.pureMem.fetchState s ≠ some (.system false 0#16)) :
    Step Program.pureMem s s' ↔ Step prog s s' := by
  constructor
  · intro h
    cases h with
    | exec hr hf hne hex => exact .exec hr hf hne hex
    | exec_svc _ hf _ _ => exact absurd hf hnsvc
    | exec_svc_movprfx _ hf _ => exact absurd hf hnsvc
    | halt_unmapped hr hf => exact .halt_unmapped hr hf
  · intro h
    cases h with
    | exec hr hf hne hex => exact .exec hr hf hne hex
    | exec_svc _ hf _ _ => exact absurd hf hnsvc
    | exec_svc_movprfx _ hf _ => exact absurd hf hnsvc
    | halt_unmapped hr hf => exact .halt_unmapped hr hf

private theorem linuxSvcEffects_no_pc (s s' : State) :
    NoPc (linuxSvcEffects s s') :=
  (linuxSvcEffects_ok s s').2

private theorem noPc_simdElemEffects (isLoad : Bool) (s : State) (elemBytes : Nat) :
    ∀ (k : Nat) (rawEa : BitVec 64), NoPc (simdElemEffects isLoad s rawEa elemBytes k)
  | 0, _ => noPc_nil
  | k + 1, rawEa => by
    cases isLoad <;>
      exact noPc_cons rfl (noPc_simdElemEffects _ s elemBytes k _)

private theorem instEffectsBase_no_pc (s s' : State) (inst : Instr) :
    NoPc (instEffectsBase s s' inst) := by
  cases inst
  case system isBrk imm =>
    delta instEffectsBase; dsimp only []
    exact noPc_ite (linuxSvcEffects_no_pc s s') (noPc_cons rfl noPc_nil)
  case sve op =>
    cases op <;> (delta instEffectsBase; dsimp only [])
    all_goals
      repeat' (first
        | exact noPc_nil
        | (refine noPc_cons rfl ?_)
        | apply noPc_ite
        | apply noPc_append
        | exact noPc_map (fun _ => rfl)
        | (refine noPc_filterMap fun _ _ h => ?_; split at h <;> cases h; rfl)
        | split)
  all_goals
    delta instEffectsBase; dsimp only []
    repeat' (first
      | exact noPc_nil
      | exact noPc_simdElemEffects _ _ _ _ _
      | (refine noPc_cons rfl ?_)
      | apply noPc_ite
      | apply noPc_append
      | split)

/-- `Arm64.instEffects` never emits a `.pc` event. -/
theorem instEffects_no_pc (s s' : State) (inst : Instr) :
    ∀ e ∈ instEffects s s' inst, isNotPc e = true := by
  delta instEffects
  cases hdit : s.dit && isDitCovered inst with
  | true =>
    simp only [↓reduceIte]
    exact instEffectsBase_no_pc s s' inst
  | false =>
    simp only [Bool.false_eq_true, ↓reduceIte]
    cases nonDitDataVals s s' inst (instEffectsBase s s' inst) with
    | nil => exact instEffectsBase_no_pc s s' inst
    | cons _ _ =>
      intro e he
      rcases List.mem_append.mp he with h1 | h2
      · exact instEffectsBase_no_pc s s' inst e h1
      · simp at h2; rw [h2]; rfl

/-- Append law for `stripNonDitAfter`. -/
theorem stripNonDitAfter_append (fmovPcs : List (BitVec 64)) (b : Bool)
    (l1 l2 : List Effect) :
    stripNonDitAfter fmovPcs b (l1 ++ l2) =
      stripNonDitAfter fmovPcs b l1 ++
        stripNonDitAfter fmovPcs (endsInFmov fmovPcs b l1) l2 := by
  induction l1 generalizing b with
  | nil => rfl
  | cons e rest ih =>
    cases e with
    | pc p => simp [stripNonDitAfter, endsInFmov, ih]
    | nonDit xs =>
      cases b <;> simp [stripNonDitAfter, endsInFmov, ih]
    | _ =>
      cases b <;> simp [stripNonDitAfter, endsInFmov, ih]

private theorem stripNonDitAfter_true_no_pc (fmovPcs : List (BitVec 64)) :
    ∀ (l : List Effect), (∀ e ∈ l, isNotPc e = true) →
      stripNonDitAfter fmovPcs true l = l.filter isNotNonDit
  | [], _ => rfl
  | e :: rest, hno => by
    have he := hno e (List.mem_cons_self ..)
    have hrest := fun x hx => hno x (List.mem_cons_of_mem _ hx)
    cases e with
    | pc _ => cases he
    | nonDit _ => simp [stripNonDitAfter, isNotNonDit, stripNonDitAfter_true_no_pc fmovPcs rest hrest]
    | _ => simp [stripNonDitAfter, List.filter_cons, isNotNonDit, stripNonDitAfter_true_no_pc fmovPcs rest hrest]

private theorem stripNonDitAfter_false_no_pc (fmovPcs : List (BitVec 64)) :
    ∀ (l : List Effect), (∀ e ∈ l, isNotPc e = true) →
      stripNonDitAfter fmovPcs false l = l
  | [], _ => rfl
  | e :: rest, hno => by
    have he := hno e (List.mem_cons_self ..)
    have hrest := fun x hx => hno x (List.mem_cons_of_mem _ hx)
    cases e with
    | pc _ => cases he
    | nonDit _ => simp [stripNonDitAfter, stripNonDitAfter_false_no_pc fmovPcs rest hrest]
    | _ => simp [stripNonDitAfter, stripNonDitAfter_false_no_pc fmovPcs rest hrest]

/-- Exact one-step append homomorphism for `stripNonDitAfter` over `Arm64.stepEffects`:
    because every step begins with `.pc s.pc` and `instEffects` emits no `.pc`, `stripNonDitAfter`
    splits cleanly at every single step boundary! -/
theorem stripNonDitAfter_append_stepEffects (fmovPcs : List (BitVec 64)) (b : Bool)
    (prog : Program) (tr : List Effect) (s s' : State) :
    stripNonDitAfter fmovPcs b (tr ++ Arm64.stepEffects prog s s') =
      stripNonDitAfter fmovPcs b tr ++
        (if fmovPcs.contains s.pc then (Arm64.stepEffects prog s s').filter isNotNonDit
         else Arm64.stepEffects prog s s') := by
  rw [stripNonDitAfter_append]
  congr 1
  cases hfetch : prog.fetchState s with
  | none =>
    rw [stepEffects_eq_none hfetch]
    cases hmem : fmovPcs.contains s.pc <;> simp [stripNonDitAfter, List.filter_cons, isNotNonDit]
  | some inst =>
    rw [stepEffects_eq_some hfetch]
    simp only [stripNonDitAfter]
    have hno := instEffects_no_pc s s' inst
    cases hmem : fmovPcs.contains s.pc
    · simp [stripNonDitAfter_false_no_pc fmovPcs _ hno]
    · simp [List.filter_cons, isNotNonDit, stripNonDitAfter_true_no_pc fmovPcs _ hno]

/-- `ctTrace?` commutes with `stripNonDitAfter`. -/
theorem ctTrace?_stripNonDitAfter (fmovPcs : List (BitVec 64)) (b : Bool) (eff : List Effect)
    {ct : List Effect} (hct : ctTrace? eff = some ct) :
    ctTrace? (stripNonDitAfter fmovPcs b eff) = some (stripNonDitAfter fmovPcs b ct) := by
  induction eff generalizing b ct with
  | nil => simp [ctTrace?] at hct; subst hct; rfl
  | cons e rest ih =>
    simp only [ctTrace?, List.mapM_cons] at hct
    cases he : ctEffect? e with
    | none => rw [he] at hct; cases hct
    | some e' =>
      rw [he] at hct
      cases hr : rest.mapM ctEffect? with
      | none => rw [hr] at hct; cases hct
      | some ctRest =>
        rw [hr] at hct
        simp only [Bind.bind, Option.bind, Pure.pure, Option.some.injEq] at hct
        subst ct
        cases e with
        | pc p =>
          cases he
          simp only [stripNonDitAfter, ctTrace?, List.mapM_cons, Option.bind, Pure.pure, Bind.bind]
          rw [show ctEffect? (.pc p) = some (.pc p) from rfl]
          rw [show (stripNonDitAfter fmovPcs (fmovPcs.contains p) rest).mapM ctEffect? =
              some (stripNonDitAfter fmovPcs (fmovPcs.contains p) ctRest) from ih _ hr]
        | nonDit xs =>
          cases he
          cases b with
          | true =>
            simp only [stripNonDitAfter]
            exact ih true hr
          | false =>
            simp only [stripNonDitAfter, ctTrace?, List.mapM_cons, Option.bind, Pure.pure, Bind.bind]
            rw [show ctEffect? (.nonDit xs) = some (.nonDit xs) from rfl]
            rw [show (stripNonDitAfter fmovPcs false rest).mapM ctEffect? =
                some (stripNonDitAfter fmovPcs false ctRest) from ih false hr]
        | varTime => cases he
        | branch _ | memRead _ _ | memWrite _ _ | divOp _ _ _ _ | svcObs _ _ =>
          cases he
          cases b <;> (
            simp only [stripNonDitAfter, ctTrace?, List.mapM_cons, Option.bind, Pure.pure, Bind.bind]
            rw [show ctEffect? _ = some _ from rfl]
            rw [show (stripNonDitAfter fmovPcs _ rest).mapM ctEffect? =
                some (stripNonDitAfter fmovPcs _ ctRest) from ih _ hr])
        | syscall ev =>
          have he' : (∀ p, e' ≠ .pc p) ∧ (∀ xs, e' ≠ .nonDit xs) := by
            obtain ⟨ev', rfl⟩ := ctEffect?_syscall_eq he
            exact ⟨(fun _ h => by cases h), (fun _ h => by cases h)⟩
          have hst_e' : ∀ b0 l, stripNonDitAfter fmovPcs b0 (e' :: l) = e' :: stripNonDitAfter fmovPcs b0 l := by
            intro b0 l
            cases e' with
            | pc p => exact absurd rfl (he'.1 p)
            | nonDit xs => exact absurd rfl (he'.2 xs)
            | _ => cases b0 <;> rfl
          cases b <;> (
            simp only [stripNonDitAfter, hst_e', ctTrace?, List.mapM_cons, he, Option.bind, Pure.pure, Bind.bind]
            rw [show (stripNonDitAfter fmovPcs _ rest).mapM ctEffect? =
                some (stripNonDitAfter fmovPcs _ ctRest) from ih _ hr])

/-- `ctTrace?` commutes with `List.filter isNotNonDit`. -/
theorem ctTrace?_filter_isNotNonDit (eff : List Effect) {ct : List Effect}
    (hct : ctTrace? eff = some ct) :
    ctTrace? (eff.filter isNotNonDit) = some (ct.filter isNotNonDit) := by
  induction eff generalizing ct with
  | nil => simp [ctTrace?] at hct; subst hct; rfl
  | cons e rest ih =>
    simp only [ctTrace?, List.mapM_cons] at hct
    cases he : ctEffect? e with
    | none => rw [he] at hct; cases hct
    | some e' =>
      rw [he] at hct
      cases hr : rest.mapM ctEffect? with
      | none => rw [hr] at hct; cases hct
      | some ctRest =>
        rw [hr] at hct
        simp only [Bind.bind, Option.bind, Pure.pure, Option.some.injEq] at hct
        subst ct
        cases e with
        | nonDit _ =>
          cases he
          simp only [List.filter, isNotNonDit]
          exact ih hr
        | varTime => cases he
        | syscall ev =>
          have hnf : isNotNonDit e' = true := by
            obtain ⟨ev', rfl⟩ := ctEffect?_syscall_eq he
            rfl
          have hnf0 : isNotNonDit (.syscall ev) = true := rfl
          simp only [List.filter_cons, hnf0, hnf, ↓reduceIte, ctTrace?, List.mapM_cons, he,
            Option.bind, Pure.pure, Bind.bind]
          rw [show (rest.filter isNotNonDit).mapM ctEffect? = some (ctRest.filter isNotNonDit) from ih hr]
        | _ =>
          cases he
          simp only [List.filter_cons, isNotNonDit, ↓reduceIte, ctTrace?, List.mapM_cons,
            Option.bind, Pure.pure, Bind.bind]
          rw [show ctEffect? _ = some _ from rfl]
          rw [show (rest.filter isNotNonDit).mapM ctEffect? = some (ctRest.filter isNotNonDit) from ih hr]

/-- `.pc p` membership is preserved identically by `ctTrace?`. -/
theorem ctTrace?_mem_pc_iff {eff ct : List Effect} (hct : ctTrace? eff = some ct) (p : BitVec 64) :
    Effect.pc p ∈ eff ↔ Effect.pc p ∈ ct := by
  induction eff generalizing ct with
  | nil => simp [ctTrace?] at hct; subst hct; rfl
  | cons e rest ih =>
    simp only [ctTrace?, List.mapM_cons] at hct
    cases he : ctEffect? e with
    | none => rw [he] at hct; cases hct
    | some e' =>
      rw [he] at hct
      cases hr : rest.mapM ctEffect? with
      | none => rw [hr] at hct; cases hct
      | some ctRest =>
        rw [hr] at hct
        simp only [Bind.bind, Option.bind, Pure.pure, Option.some.injEq] at hct
        subst ct
        have hhead : Effect.pc p = e ↔ Effect.pc p = e' := by
          cases e with
          | pc q => cases he; rfl
          | varTime => cases he
          | syscall ev =>
            obtain ⟨ev', rfl⟩ := ctEffect?_syscall_eq he
            simp
          | _ => cases he; simp
        simp only [List.mem_cons, hhead, ih hr]

/-- Every `Arm64.stepEffects prog s s'` contains `.pc s.pc`. -/
theorem mem_pc_stepEffects (prog : Program) (s s' : State) :
    Effect.pc s.pc ∈ Arm64.stepEffects prog s s' := by
  rcases stepEffects_head_pc prog s s' with ⟨tail, htail⟩
  rw [htail]; exact List.mem_cons_self ..

/-- Every `StepReachesTrace` node reaches at least one terminal leaf extending its current trace
    prefix `tr`. -/
theorem stepReachesTrace_exists_done_prefix {prog : Program} {done : State → List Effect → Prop}
    {s : State} {tr : List Effect} (h : StepReachesTrace prog done s tr) :
    ∃ sf suffix, done sf (tr ++ suffix) := by
  induction h with
  | here hdone => exact ⟨_, [], by simpa using hdone⟩
  | @step s tr _ hprog _ ih =>
    obtain ⟨s', hs'⟩ := hprog
    obtain ⟨sf, suf, hdone⟩ := ih s' hs'
    exact ⟨sf, Arm64.stepEffects prog s s' ++ suf, by simpa [List.append_assoc] using hdone⟩

/-- Static deterministic `PSTATE.DIT` tracker along an effect trace `tr` given initial `m0` and
    `dit0`: updates on `MSR DIT, #imm4` instructions fetched from `Perm.rx` cells of `m0`,
    verifies `curDit = true` at every `.pc p` with `p ∈ fmovPcs`, and fails closed (`false`) if
    an `MSR DIT, Xt` register write is encountered. -/
@[expose] def ditValidAtFmov (m0 : Memory) (fmovPcs : List (BitVec 64)) :
    Bool → List Effect → Bool
  | _, [] => true
  | curDit, .pc p :: rest =>
    if fmovPcs.contains p && !curDit then false
    else
      match fetchMemStatic m0 p with
      | some (.msrDitImm imm4) => ditValidAtFmov m0 fmovPcs (imm4.getLsbD 0) rest
      | some (.sysReg false 0x5a15#15 _) => false
      | _ => ditValidAtFmov m0 fmovPcs curDit rest
  | curDit, _ :: rest => ditValidAtFmov m0 fmovPcs curDit rest

/-- Compute the `PSTATE.DIT` bit after scanning `tr` from `dit0` under static `m0`. -/
@[expose] def trackDit (m0 : Memory) : Bool → List Effect → Bool
  | curDit, [] => curDit
  | curDit, .pc p :: rest =>
    match fetchMemStatic m0 p with
    | some (.msrDitImm imm4) => trackDit m0 (imm4.getLsbD 0) rest
    | _ => trackDit m0 curDit rest
  | curDit, _ :: rest => trackDit m0 curDit rest

private theorem ditValidAtFmov_append (m0 : Memory) (fmovPcs : List (BitVec 64)) :
    ∀ (d : Bool) (l1 l2 : List Effect),
      ditValidAtFmov m0 fmovPcs d (l1 ++ l2) =
        (ditValidAtFmov m0 fmovPcs d l1 && ditValidAtFmov m0 fmovPcs (trackDit m0 d l1) l2)
  | _, [], _ => by simp [ditValidAtFmov, trackDit]
  | d, e :: rest, l2 => by
    cases e with
    | pc p =>
      simp only [List.cons_append, ditValidAtFmov, trackDit]
      cases hbad : (fmovPcs.contains p && !d)
      · simp only [Bool.false_eq_true, ↓reduceIte]
        cases fetchMemStatic m0 p with
        | none => exact ditValidAtFmov_append m0 fmovPcs d rest l2
        | some inst =>
          cases inst with
          | msrDitImm imm4 => exact ditValidAtFmov_append m0 fmovPcs (imm4.getLsbD 0) rest l2
          | sysReg isRead sysreg rt =>
            cases isRead with
            | true => exact ditValidAtFmov_append m0 fmovPcs d rest l2
            | false =>
              by_cases h5 : sysreg = 0x5a15#15
              · subst h5; simp
              · simp [h5, ditValidAtFmov_append m0 fmovPcs d rest l2]
          | _ => exact ditValidAtFmov_append m0 fmovPcs d rest l2
      · simp
    | _ => exact ditValidAtFmov_append m0 fmovPcs d rest l2

private theorem ditValidAtFmov_no_pc (m0 : Memory) (fmovPcs : List (BitVec 64)) (d : Bool) :
    ∀ (l : List Effect), (∀ e ∈ l, isNotPc e = true) →
      ditValidAtFmov m0 fmovPcs d l = true ∧ trackDit m0 d l = d
  | [], _ => ⟨rfl, rfl⟩
  | e :: rest, hno => by
    have he := hno e (List.mem_cons_self ..)
    have hrest := fun x hx => hno x (List.mem_cons_of_mem _ hx)
    cases e with
    | pc _ => cases he
    | _ => exact ditValidAtFmov_no_pc m0 fmovPcs d rest hrest

/-- `ditValidAtFmov` is preserved identically by `ctTrace?`. -/
theorem ditValidAtFmov_of_ctTrace?_some (m0 : Memory) (fmovPcs : List (BitVec 64))
    (d : Bool) {eff ct : List Effect}
    (hct : ctTrace? eff = some ct) (hvalid : ditValidAtFmov m0 fmovPcs d ct = true) :
    ditValidAtFmov m0 fmovPcs d eff = true := by
  induction eff generalizing d ct with
  | nil => rfl
  | cons e rest ih =>
    simp only [ctTrace?, List.mapM_cons] at hct
    cases he : ctEffect? e with
    | none => rw [he] at hct; cases hct
    | some e' =>
      rw [he] at hct
      cases hr : rest.mapM ctEffect? with
      | none => rw [hr] at hct; cases hct
      | some ctRest =>
        rw [hr] at hct
        simp only [Bind.bind, Option.bind, Pure.pure, Option.some.injEq] at hct
        subst ct
        cases e with
        | pc p =>
          cases he
          simp only [ditValidAtFmov] at hvalid ⊢
          cases hbad : (fmovPcs.contains p && !d)
          · simp only [hbad, Bool.false_eq_true, ↓reduceIte] at hvalid ⊢
            cases hf : fetchMemStatic m0 p with
            | none => rw [hf] at hvalid; exact ih d hr hvalid
            | some inst =>
              rw [hf] at hvalid
              cases inst with
              | msrDitImm imm4 => exact ih (imm4.getLsbD 0) hr hvalid
              | sysReg isRead sysreg rt =>
                cases isRead with
                | true => exact ih d hr hvalid
                | false =>
                  by_cases h5 : sysreg = 0x5a15#15
                  · subst h5; simp at hvalid
                  · simp [h5] at hvalid ⊢; exact ih d hr hvalid
              | _ => exact ih d hr hvalid
          · simp only [hbad, ↓reduceIte] at hvalid; cases hvalid
        | varTime => cases he
        | syscall ev =>
          have hnp : ∀ p, e' ≠ .pc p := by
            obtain ⟨ev', rfl⟩ := ctEffect?_syscall_eq he
            intro _ h; cases h
          have hve' : ditValidAtFmov m0 fmovPcs d (e' :: ctRest) = ditValidAtFmov m0 fmovPcs d ctRest := by
            cases e' with
            | pc p => exact absurd rfl (hnp p)
            | _ => rfl
          rw [hve'] at hvalid
          exact ih d hr hvalid
        | _ =>
          cases he
          exact ih d hr hvalid

/-- Trace projection homomorphism associated with `model` (and static `fmovPcs` for
    `.armFeatDitPlusFmov`). -/
@[expose] def projectTrace (model : LeakageModel) (fmovPcs : List (BitVec 64))
    (tr : List Effect) : List Effect :=
  match model with
  | .armFeatDit _ => tr
  | .armFeatDitPlusFmov _ => stripNonDitAfter fmovPcs false tr
  | .classicCt => tr.filter isNotNonDit

/-- `ctTrace?` commutes with `projectTrace` for all three `LeakageModel`s. -/
theorem ctTrace?_projectTrace (model : LeakageModel) (fmovPcs : List (BitVec 64))
    {eff ct : List Effect} (hct : ctTrace? eff = some ct) :
    ctTrace? (projectTrace model fmovPcs eff) = some (projectTrace model fmovPcs ct) := by
  cases model with
  | armFeatDit _ => exact hct
  | armFeatDitPlusFmov _ => exact ctTrace?_stripNonDitAfter fmovPcs false eff hct
  | classicCt => exact ctTrace?_filter_isNotNonDit eff hct

private theorem stepReachesTrace_pureMem_to_modelStepReaches_guarded
    (model : LeakageModel) (envM : EnvModel) (oracle : envM.Oracle)
    (fmovPcs : List (BitVec 64)) (svcGuard : State → Prop)
    {done : State → List Effect → Prop} {done' : State → List Effect → Prop}
    {s0 : State}
    (href : ∀ tr s s', svcGuard s → envM.step oracle tr s s' → Step Program.pureMem s s')
    (hstep_ex : ∀ tr s, s.status = .Running →
      (∃ s', Step Program.pureMem s s') → svcGuard s → ∃ s', envM.step oracle tr s s')
    (hguard : ∀ u u1 tr suf sf,
      done sf ((tr ++ Arm64.stepEffects Program.pureMem u u1) ++ suf) → svcGuard u)
    (hnoStxr : ∀ sf eff, done sf eff → ∀ p, Effect.pc p ∈ eff →
      isRxWord s0.mem p = true ∧
      ∀ inst, fetchMemStatic s0.mem p = some inst →
        isStxrInstr inst = false ∧ isFpsrWriteInstr inst = false)
    (hfmov : ∀ ditPol, model = .armFeatDitPlusFmov ditPol → ∀ sf eff, done sf eff →
      ditValidAtFmov s0.mem fmovPcs s0.dit eff = true ∧
      ∀ p, Effect.pc p ∈ eff →
        isRxWord s0.mem p = true ∧
        isBitwiseFmovStatic s0.mem p = fmovPcs.contains p)
    (hreach : StepReachesTrace Program.pureMem done s0 [])
    (hdone : ∀ sf eff, done sf eff →
      sf.exclFails = s0.exclFails →
      sf.fpsr = s0.fpsr →
      done' sf (projectTrace model fmovPcs eff)) :
    ModelStepReaches model envM oracle done' s0 [] := by
  have hproj_nil : projectTrace model fmovPcs [] = [] := by cases model <;> rfl
  suffices ∀ s tr,
      StepReachesTrace Program.pureMem done s tr →
      KeepsFrozen s0.mem s.mem →
      s.exclFails = s0.exclFails →
      s.fpsr = s0.fpsr →
      (∀ ditPol, model = .armFeatDitPlusFmov ditPol → s.status = .Running →
        s.dit = trackDit s0.mem s0.dit tr) →
      ModelStepReaches model envM oracle done' s (projectTrace model fmovPcs tr) by
    have hres := this s0 [] hreach (keepsFrozen_refl _) rfl rfl (fun _ _ _ => rfl)
    rwa [hproj_nil] at hres
  intro s tr hst
  induction hst with
  | here hd =>
    intro _ hexcl hfpsr _
    exact .here (hdone _ _ hd hexcl hfpsr)
  | @step u tr hrun hprog hnext ih =>
    intro hkf hexcl hfpsr hdit_inv
    obtain ⟨u1, hu1⟩ := hprog
    obtain ⟨sf_wit, suf_wit, hd_wit⟩ := stepReachesTrace_exists_done_prefix (hnext u1 hu1)
    have hguard_u : svcGuard u := hguard u u1 tr suf_wit sf_wit hd_wit
    have hpc_u_mem : Effect.pc u.pc ∈ (tr ++ Arm64.stepEffects Program.pureMem u u1) ++ suf_wit :=
      List.mem_append_left _ (List.mem_append_right _ (mem_pc_stepEffects Program.pureMem u u1))
    have hrx_stxr := hnoStxr sf_wit _ hd_wit u.pc hpc_u_mem
    have hfetch_eq : Program.pureMem.fetchMem u.mem u.pc = fetchMemStatic s0.mem u.pc :=
      fetchMem_eq_of_keepsFrozen_rx (prog := Program.pureMem) hkf hrx_stxr.1
    refine .step hrun (hstep_ex (projectTrace model fmovPcs tr) u hrun ⟨u1, hu1⟩ hguard_u) ?_
    intro v hv_env
    have hv_step : Step Program.pureMem u v := href _ u v hguard_u hv_env
    have hv_kf : KeepsFrozen s0.mem v.mem := keepsFrozen_trans hkf (step_pureMem_keepsFrozen hv_step)
    have hv_excl : v.exclFails = s0.exclFails :=
      (step_exclFails_eq hv_step fun inst hf => (hrx_stxr.2 inst (hfetch_eq ▸ hf)).1).trans hexcl
    have hv_fpsr : v.fpsr = s0.fpsr :=
      (step_fpsr_eq hv_step fun inst hf => (hrx_stxr.2 inst (hfetch_eq ▸ hf)).2).trans hfpsr
    have hstepEff_prog : Arm64.stepEffects envM.prog u v = Arm64.stepEffects Program.pureMem u v := rfl
    have hproj_step :
        projectTrace model fmovPcs tr ++ model.stepEffects envM.prog u v =
        projectTrace model fmovPcs (tr ++ Arm64.stepEffects Program.pureMem u v) := by
      cases hmod : model with
      | armFeatDit _ =>
        simp [projectTrace, LeakageModel.stepEffects, hstepEff_prog]
      | classicCt =>
        simp [projectTrace, LeakageModel.stepEffects, hstepEff_prog, List.filter_append]
      | armFeatDitPlusFmov ditPol =>
        simp only [projectTrace, LeakageModel.stepEffects, hstepEff_prog]
        rw [stripNonDitAfter_append_stepEffects]
        congr 1
        cases hfu : Program.pureMem.fetchState u with
        | none =>
          rw [stepEffects_eq_none hfu]
          cases u.dit && isBitwiseFmovAt envM.prog u <;> cases fmovPcs.contains u.pc <;> rfl
        | some inst =>
          have hfs : fetchMemStatic s0.mem u.pc = some inst :=
            hfetch_eq.symm.trans (fetchMem_of_fetchState_some hfu)
          have hdit_u : u.dit = trackDit s0.mem s0.dit tr := hdit_inv ditPol hmod hrun
          obtain ⟨hvalid_wit, hfmov_wit⟩ := hfmov ditPol hmod sf_wit _ hd_wit
          have hfmov_u := hfmov_wit u.pc hpc_u_mem
          have hbf_eq : isBitwiseFmovAt envM.prog u = fmovPcs.contains u.pc := by
            have hfs_prog : envM.prog.fetchState u = Program.pureMem.fetchState u := rfl
            unfold isBitwiseFmovAt
            rw [hfs_prog, hfu]
            have hstat := hfmov_u.2
            unfold isBitwiseFmovStatic at hstat
            rw [hfs] at hstat
            cases inst <;> simpa [Option.elim, isBitwiseFmovInstr] using hstat
          rw [hbf_eq]
          cases hcont : fmovPcs.contains u.pc with
          | false => simp
          | true =>
            rw [ditValidAtFmov_append, ditValidAtFmov_append, Bool.and_eq_true, Bool.and_eq_true] at hvalid_wit
            have hstep_valid := hvalid_wit.1.2
            have hhead_pc := stepEffects_head_pc Program.pureMem u u1
            rcases hhead_pc with ⟨tail, htail⟩
            rw [htail] at hstep_valid
            simp only [ditValidAtFmov, hcont, Bool.true_and] at hstep_valid
            have hdit_true : u.dit = true := by
              rw [hdit_u]
              cases hd : trackDit s0.mem s0.dit tr
              · simp [hd] at hstep_valid
              · rfl
            simp [hdit_true]
    have hv_dit : ∀ ditPol, model = .armFeatDitPlusFmov ditPol → v.status = .Running →
        v.dit = trackDit s0.mem s0.dit (tr ++ Arm64.stepEffects Program.pureMem u v) := by
      intro ditPol hmod hv_run
      have hdit_u := hdit_inv ditPol hmod hrun
      obtain ⟨hvalid_wit, _⟩ := hfmov ditPol hmod sf_wit _ hd_wit
      have htr_app : ∀ (d : Bool) (l1 l2 : List Effect),
          trackDit s0.mem d (l1 ++ l2) = trackDit s0.mem (trackDit s0.mem d l1) l2 := by
        intro d l1 l2
        induction l1 generalizing d with
        | nil => rfl
        | cons e r ih' =>
          cases e with
          | pc p =>
            simp only [List.cons_append, trackDit]
            cases fetchMemStatic s0.mem p with
            | none => exact ih' d
            | some inst => cases inst <;> exact ih' _
          | _ => exact ih' d
      rw [htr_app, ← hdit_u]
      cases hfu : Program.pureMem.fetchState u with
      | none =>
        cases hv_step with
        | exec _ hf _ _ => rw [hfu] at hf; cases hf
        | exec_svc _ hf _ _ => rw [hfu] at hf; cases hf
        | exec_svc_movprfx _ hf _ => rw [hfu] at hf; cases hf
        | halt_unmapped _ _ => cases hv_run
      | some inst =>
        rw [stepEffects_eq_some hfu]
        have hfs : fetchMemStatic s0.mem u.pc = some inst :=
          hfetch_eq.symm.trans (fetchMem_of_fetchState_some hfu)
        have hno_pc := instEffects_no_pc u v inst
        have hrest_eq : ∀ d, trackDit s0.mem d (instEffects u v inst) = d :=
          fun d => (ditValidAtFmov_no_pc s0.mem fmovPcs d _ hno_pc).2
        simp only [trackDit, hfs]
        cases inst with
        | msrDitImm imm4 =>
          cases hv_step with
          | exec _ hf _ hex =>
            rw [hfu] at hf; injection hf with hi; subst hi
            unfold execInst at hex
            cases hmp : u.sve.pendingMovprfx with
            | none =>
              rw [hmp] at hex
              simp only [execInstCore, ExecResult.Rel] at hex; subst hex
              have hcdit : u.cpu.dit = true := by
                cases hc : u.cpu.dit
                · simp [execInstPure, hc, CpuState.setStatus] at hv_run
                · rfl
              have hdit_eq : (execInstPure (.msrDitImm imm4) u).dit = imm4.getLsbD 0 := by
                simp [execInstPure, hcdit, CpuState.setDit, CpuState.advancePC]
              rw [hdit_eq]
              exact (hrest_eq _).symm
            | some mp =>
              rw [hmp] at hex
              simp only [Sve.isValidMovprfxTarget, Bool.false_eq_true, ↓reduceIte, ExecResult.Rel] at hex
              subst hex; cases hv_run
          | exec_svc _ hf _ _ => rw [hfu] at hf; cases hf
          | exec_svc_movprfx _ hf _ => rw [hfu] at hf; cases hf
          | halt_unmapped _ hf => rw [hfu] at hf; cases hf
        | sysReg isRead sysreg rt =>
          cases isRead with
          | true =>
            rw [hrest_eq]
            exact step_dit_eq hv_step fun i hf => by rw [hfetch_eq, hfs] at hf; injection hf with hi; subst hi; rfl
          | false =>
            by_cases h5 : sysreg = 0x5a15#15
            · subst h5
              rw [ditValidAtFmov_append, ditValidAtFmov_append, Bool.and_eq_true, Bool.and_eq_true] at hvalid_wit
              have hstep_v := hvalid_wit.1.2
              have hhead := stepEffects_head_pc Program.pureMem u u1
              rcases hhead with ⟨tail, htail⟩
              rw [htail] at hstep_v
              simp only [ditValidAtFmov, hfs] at hstep_v
              cases hc : (fmovPcs.contains u.pc && !trackDit s0.mem s0.dit tr) <;> simp at hstep_v
            · rw [hrest_eq]
              exact step_dit_eq hv_step fun i hf => by
                rw [hfetch_eq, hfs] at hf; injection hf with hi; subst hi; simp [isMsrDitInstr, h5]
        | _ =>
          rw [hrest_eq]
          exact step_dit_eq hv_step fun i hf => by
            rw [hfetch_eq, hfs] at hf; injection hf with hi; subst hi; rfl
    rw [hproj_step]
    exact ih v hv_step hv_kf hv_excl hv_fpsr hv_dit

private theorem stepReachesTrace_pureMem_to_modelStepReaches_core
    (model : LeakageModel) (envM : EnvModel) (oracle : envM.Oracle)
    (fmovPcs : List (BitVec 64)) (needsNoSvc : Bool)
    {done : State → List Effect → Prop} {done' : State → List Effect → Prop}
    {s0 : State}
    (href : ∀ tr s s',
      (needsNoSvc = true → Program.pureMem.fetchState s ≠ some (.system false 0#16)) →
      envM.step oracle tr s s' → Step Program.pureMem s s')
    (hstep_ex : ∀ tr s, s.status = .Running →
      (∃ s', Step Program.pureMem s s') →
      (needsNoSvc = true → Program.pureMem.fetchState s ≠ some (.system false 0#16)) →
      ∃ s', envM.step oracle tr s s')
    (hnoSvc : needsNoSvc = true → ∀ sf eff, done sf eff → noSvcEffects eff)
    (hnoStxr : ∀ sf eff, done sf eff → ∀ p, Effect.pc p ∈ eff →
      isRxWord s0.mem p = true ∧
      ∀ inst, fetchMemStatic s0.mem p = some inst →
        isStxrInstr inst = false ∧ isFpsrWriteInstr inst = false)
    (hfmov : ∀ ditPol, model = .armFeatDitPlusFmov ditPol → ∀ sf eff, done sf eff →
      ditValidAtFmov s0.mem fmovPcs s0.dit eff = true ∧
      ∀ p, Effect.pc p ∈ eff →
        isRxWord s0.mem p = true ∧
        isBitwiseFmovStatic s0.mem p = fmovPcs.contains p)
    (hreach : StepReachesTrace Program.pureMem done s0 [])
    (hdone : ∀ sf eff, done sf eff →
      sf.exclFails = s0.exclFails →
      sf.fpsr = s0.fpsr →
      done' sf (projectTrace model fmovPcs eff)) :
    ModelStepReaches model envM oracle done' s0 [] :=
  stepReachesTrace_pureMem_to_modelStepReaches_guarded model envM oracle fmovPcs
    (fun u => needsNoSvc = true → Program.pureMem.fetchState u ≠ some (.system false 0#16))
    href hstep_ex
    (fun _ u1 _ _ sf hd hns =>
      not_svc_of_noSvcEffects_step (s' := u1) fun e he =>
        hnoSvc hns sf _ hd e (List.mem_append_left _ (List.mem_append_right _ he)))
    hnoStxr hfmov hreach hdone

/-- Refinement witness connecting an `EnvModel` to `Step Program.pureMem` (either on all
    non-`SVC #0` transitions when `needsNoSvc = true`, such as `EnvModel.ofProgram prog`,
    `EnvModel.linuxAlloc`, and `EnvModel.linuxAllocRand`, or unconditionally when
    `needsNoSvc = false`). -/
structure PureMemEnvRefines (envM : EnvModel) (needsNoSvc : Bool) : Prop where
  step_to_pureMem : ∀ oracle, envM.Valid oracle → ∀ tr s s',
    (needsNoSvc = true → Program.pureMem.fetchState s ≠ some (.system false 0#16)) →
    envM.step oracle tr s s' → Step Program.pureMem s s'
  step_from_pureMem : ∀ oracle, envM.Valid oracle → ∀ tr s,
    s.status = .Running → (∃ s', Step Program.pureMem s s') →
    (needsNoSvc = true → Program.pureMem.fetchState s ≠ some (.system false 0#16)) →
    ∃ s', envM.step oracle tr s s'

/-- Every `EnvModel.ofProgram prog` (including `EnvModel.noSyscalls := EnvModel.ofProgram Program.noSyscalls`)
    refines `Program.pureMem` on all non-`SVC #0` transitions. -/
theorem pureMemEnvRefines_ofProgram (prog : Program) :
    PureMemEnvRefines (EnvModel.ofProgram prog) true where
  step_to_pureMem _ _ _ _ _ hns hst := (step_pureMem_iff_of_not_svc prog (hns rfl)).mpr hst
  step_from_pureMem _ _ _ _ _ hst hns := by
    rcases hst with ⟨s', hs'⟩
    exact ⟨s', (step_pureMem_iff_of_not_svc prog (hns rfl)).mp hs'⟩

/-- `EnvModel.linuxAlloc` refines `Program.pureMem` on all non-`SVC #0` transitions. -/
theorem pureMemEnvRefines_linuxAlloc_noSvc :
    PureMemEnvRefines EnvModel.linuxAlloc true where
  step_to_pureMem _ _ _ _ _ hns h := (step_pureMem_iff_of_not_svc Program.alloc (hns rfl)).mpr h.1
  step_from_pureMem _ _ _ s _ hst hns := by
    rcases hst with ⟨s', hs'⟩
    have hns' : Program.pureMem.fetchState s ≠ some (.system false 0#16) := hns rfl
    refine ⟨s', (step_pureMem_iff_of_not_svc Program.alloc hns').mp hs', fun halloc => ?_⟩
    unfold isAllocSvc at halloc
    cases hf : Program.alloc.fetchState s with
    | none => rw [hf] at halloc; cases halloc
    | some inst =>
      rw [hf] at halloc
      cases inst with
      | system isBrk imm =>
        cases isBrk with
        | true => cases halloc
        | false =>
          by_cases himm : imm = 0#16
          · subst himm; exact absurd hf hns'
          · simp [himm] at halloc
      | _ => cases halloc

/-- `EnvModel.linuxAllocRand` refines `Program.pureMem` on all non-`SVC #0` transitions. -/
theorem pureMemEnvRefines_linuxAllocRand_noSvc :
    PureMemEnvRefines EnvModel.linuxAllocRand true where
  step_to_pureMem _ _ _ _ _ hns h := (step_pureMem_iff_of_not_svc Program.allocRand (hns rfl)).mpr h.1
  step_from_pureMem _ _ _ s _ hst hns := by
    rcases hst with ⟨s', hs'⟩
    have hns' : Program.pureMem.fetchState s ≠ some (.system false 0#16) := hns rfl
    refine ⟨s', (step_pureMem_iff_of_not_svc Program.allocRand hns').mp hs', fun halloc => ?_⟩
    unfold isAllocSvc at halloc
    cases hf : Program.allocRand.fetchState s with
    | none => rw [hf] at halloc; cases halloc
    | some inst =>
      rw [hf] at halloc
      cases inst with
      | system isBrk imm =>
        cases isBrk with
        | true => cases halloc
        | false =>
          by_cases himm : imm = 0#16
          · subst himm; exact absurd hf hns'
          · simp [himm] at halloc
      | _ => cases halloc

/-- Lift a `StepReachesTrace Program.pureMem` derivation to `ModelStepReaches model (EnvModel.ofProgram prog)`
    (including `EnvModel.noSyscalls := EnvModel.ofProgram Program.noSyscalls`) for any of the three
    `LeakageModel`s (`.armFeatDit`, `.armFeatDitPlusFmov`, `.classicCt`). -/
theorem stepReachesTrace_pureMem_to_modelStepReaches_ofProgram
    (model : LeakageModel) (prog : Program) (fmovPcs : List (BitVec 64))
    {done done' : State → List Effect → Prop} {s0 : State}
    (hnoSvc : ∀ sf eff, done sf eff → noSvcEffects eff)
    (hnoStxr : ∀ sf eff, done sf eff → ∀ p, Effect.pc p ∈ eff →
      isRxWord s0.mem p = true ∧
      ∀ inst, fetchMemStatic s0.mem p = some inst →
        isStxrInstr inst = false ∧ isFpsrWriteInstr inst = false)
    (hfmov : ∀ ditPol, model = .armFeatDitPlusFmov ditPol → ∀ sf eff, done sf eff →
      ditValidAtFmov s0.mem fmovPcs s0.dit eff = true ∧
      ∀ p, Effect.pc p ∈ eff →
        isRxWord s0.mem p = true ∧
        isBitwiseFmovStatic s0.mem p = fmovPcs.contains p)
    (hreach : StepReachesTrace Program.pureMem done s0 [])
    (hdone : ∀ sf eff, done sf eff →
      sf.exclFails = s0.exclFails →
      sf.fpsr = s0.fpsr →
      done' sf (projectTrace model fmovPcs eff)) :
    ModelStepReaches model (EnvModel.ofProgram prog) () done' s0 [] :=
  stepReachesTrace_pureMem_to_modelStepReaches_core model (EnvModel.ofProgram prog) () fmovPcs true
    ((pureMemEnvRefines_ofProgram prog).step_to_pureMem () trivial)
    ((pureMemEnvRefines_ofProgram prog).step_from_pureMem () trivial)
    (fun _ => hnoSvc) hnoStxr hfmov hreach hdone

/-- Lift a `StepReachesTrace Program.pureMem` derivation whose syscall observations lie strictly
    within `Syscall.allocTable` (`allocOnlySvcEffects`) to `ModelStepReaches model EnvModel.linuxAlloc`
    for every valid `AllocOracle` and any of the three `LeakageModel`s. Requires no store-exclusive
    (`isStxrInstr inst = false`) or `FPSR`-modifying (`isFpsrWriteInstr inst = false`) instructions
    on the executed trace to preserve `exclFails` and `fpsr`. -/
theorem stepReachesTrace_pureMem_to_modelStepReaches_linuxAlloc
    (model : LeakageModel) (oracle : AllocOracle) (horacle : AllocOracle.Valid oracle)
    (fmovPcs : List (BitVec 64))
    {done done' : State → List Effect → Prop} {s0 : State}
    (hallocSvc : ∀ sf eff, done sf eff → allocOnlySvcEffects eff)
    (hnoStxr : ∀ sf eff, done sf eff → ∀ p, Effect.pc p ∈ eff →
      isRxWord s0.mem p = true ∧
      ∀ inst, fetchMemStatic s0.mem p = some inst →
        isStxrInstr inst = false ∧ isFpsrWriteInstr inst = false)
    (hfmov : ∀ ditPol, model = .armFeatDitPlusFmov ditPol → ∀ sf eff, done sf eff →
      ditValidAtFmov s0.mem fmovPcs s0.dit eff = true ∧
      ∀ p, Effect.pc p ∈ eff →
        isRxWord s0.mem p = true ∧
        isBitwiseFmovStatic s0.mem p = fmovPcs.contains p)
    (hreach : StepReachesTrace Program.pureMem done s0 [])
    (hdone : ∀ sf eff, done sf eff →
      sf.exclFails = s0.exclFails →
      sf.fpsr = s0.fpsr →
      done' sf (projectTrace model fmovPcs eff)) :
    ModelStepReaches model EnvModel.linuxAlloc oracle done' s0 [] :=
  stepReachesTrace_pureMem_to_modelStepReaches_guarded model EnvModel.linuxAlloc oracle fmovPcs
    (fun u => Program.pureMem.fetchState u = some (.system false 0#16) →
      isAllocSyscallNr (u.readReg64 Reg.x8) = true)
    (fun _ _ _ hguard h => (step_pureMem_iff_alloc hguard).mpr h.1)
    (fun tr s hrun hst hguard => by
      rcases hst with ⟨s', hs'⟩
      cases halloc : isAllocSvc Program.alloc s with
      | true =>
        obtain ⟨s1, hs1, hm1⟩ := horacle tr s hrun halloc
        exact ⟨s1, hs1, fun _ => hm1⟩
      | false =>
        exact ⟨s', (step_pureMem_iff_alloc hguard).mp hs', fun h => by rw [halloc] at h; cases h⟩)
    (fun u u1 _ _ sf hd =>
      isAllocSyscallNr_of_allocOnlySvcEffects_step (s' := u1) fun e he =>
        hallocSvc sf _ hd e (List.mem_append_left _ (List.mem_append_right _ he)))
    hnoStxr hfmov hreach hdone

/-! ## 3. Top-Level Adequacy Bridges (`subroutine_ct_with`, `ComputesCT`, `ElfLib`) -/

private theorem wellFormedEntry_to_va_sig {s0 : State} (hwf : WellFormedEntry s0) :
    UserVaMappedMem s0.mem ∧ SigStateInvState s0 ∧ s0.fpcr = 0#32 := by
  refine ⟨hwf.1, ⟨hwf.2.1.1, hwf.2.1.2, ?_⟩, hwf.2.2.2⟩
  have hr := hwf.2.2.1
  cases hrl : s0.os.rlimits with
  | mk a d f => rw [hrl] at hr; rcases hr with ⟨rfl, rfl, rfl⟩; rfl

private theorem calleeSaved_to_dsl_ct {s0 sf : State}
    (h : AtomSep.CalleeSavedPreserved (MachineRegs.ofState s0) (MachineRegs.ofState sf))
    (hfpcr : sf.fpcr = s0.fpcr) :
    Specs.Dsl.CallingConventionPreserved s0 sf := by
  refine ⟨h.sp_eq, h.x19_eq, h.x20_eq, h.x21_eq, h.x22_eq, h.x23_eq, h.x24_eq, h.x25_eq,
    h.x26_eq, h.x27_eq, h.x28_eq, h.x29_eq, ?_, hfpcr⟩
  dsimp only [Specs.Dsl.calleeSavedVRegs]
  refine Prod.ext h.d8_eq (Prod.ext h.d9_eq (Prod.ext h.d10_eq (Prod.ext h.d11_eq
    (Prod.ext h.d12_eq (Prod.ext h.d13_eq (Prod.ext h.d14_eq h.d15_eq))))))

/-- Master adequacy bridge from `ProofLib.Effects` (`ReachesEff`) to `Specs.Dsl.subroutine_ct_with`
    covering all three `LeakageModel`s (`.armFeatDit`, `.armFeatDitPlusFmov`, `.classicCt`) and
    both `EnvModel.noSyscalls` and `EnvModel.linuxAlloc`.

    - Automatically supplies `ctx` from `memPool s0.mem frozenDom`, frames `tpidrOwn .full s0.tpidrEl0`
      when callers embed via `GroundHoldsExactBupd` (or checks `sf.tpidrEl0 = s0.tpidrEl0` via
      `GroundHoldsAt`), lifts `StepReachesTrace Program.pureMem` to `ModelStepReaches`, and
      establishes `SubroutineOutcomeWith`, `model.Exit`, `ExitEnv`, and `ctTrace?`. -/
theorem subroutine_ct_with_of_reachesEff_core
    {Layout Pub : Type} {Sec : Pub → Type}
    (model : LeakageModel) (envM : EnvModel) {needsNoSvc : Bool}
    (href : PureMemEnvRefines envM needsNoSvc) (abi : AbiPolicy)
    (codeLoaded : Memory → Prop) (entry_pc : BitVec 64)
    (validLayout : BitVec 64 → Layout → Pub → Prop)
    (spec : Spec (Layout × Sigma Sec))
    (fmovPcs : List (BitVec 64))
    {frozenDom : BitVec 64 → Bool} {ctx : AtomSep.SepProp}
    {entryInv : State → Prop}
    (hinv_wf : ∀ s0, entryInv s0 → WellFormedEntry s0)
    (hfrozen : ∀ m, codeLoaded m → ∀ a, frozenDom a = true →
      (m.perm a = some Perm.rx ∨ m.perm a = some Perm.ro) ∧ m.isLazyFree a = false)
    (hctx : ∀ m, codeLoaded m → memPool m frozenDom ⊢ |==> ctx)
    (hbridge :
      ∀ (oracle : envM.Oracle), envM.Valid oracle →
      ∀ (cenv : CallEnv) (envPub : envM.PubState) (loc : Layout) (p : Pub),
        validLayout cenv.sp loc p →
        ∃ (trace : List Effect) (exitDit : Bool),
          (∀ s0 sf, CallEnv.ofState s0 = cenv → model.Entry s0 → sf.dit = exitDit → model.Exit s0 sf) ∧
          ∀ (s : Sec p) (s0 : State) (h_pre : Specs.Dsl.Heap),
            CtEntryOk model codeLoaded entry_pc entryInv cenv s0 →
            envM.pubState s0 = envPub →
            (spec.pre (loc, ⟨p, s⟩) s0).holds h_pre →
            h_pre.Matches s0.mem →
            ∃ (dqDit : Dfrac) (ct_raw : List Effect)
              (P_pre : AtomSep.SepProp) (R_post : BitVec 64 → MachineRegs → AtomSep.SepProp),
              (dqDit = .full ∨ dqDit = .discarded) ∧
              projectTrace model fmovPcs ct_raw = trace ∧
              (needsNoSvc = true → noSvcEffects ct_raw) ∧
              (∀ pc0, Effect.pc pc0 ∈ ct_raw →
                isRxWord s0.mem pc0 = true ∧
                ∀ inst, fetchMemStatic s0.mem pc0 = some inst →
                  isStxrInstr inst = false ∧ isFpsrWriteInstr inst = false) ∧
              (∀ ditPol, model = .armFeatDitPlusFmov ditPol →
                ditValidAtFmov s0.mem fmovPcs s0.dit ct_raw = true ∧
                ∀ pc0, Effect.pc pc0 ∈ ct_raw →
                  isRxWord s0.mem pc0 = true ∧
                  isBitwiseFmovStatic s0.mem pc0 = fmovPcs.contains pc0) ∧
              (∀ pc' rb', SepNoStop (R_post pc' rb')) ∧
              GroundHoldsAt s0 (toGroundHeap h_pre) P_pre ∧
              ReachesEff (fun _ _ => False) entry_pc
                (ctx ∗ regsOwn (MachineRegs.ofState s0) ∗ P_pre ∗
                  (ctUnboundedCtx ∗ ctTraceOwn [] ∗ ditOwn dqDit s0.dit))
                (fun pc' => ∃ₛ rb',
                  ⌜pc' = s0.readReg64 Reg.lr ∧
                    AtomSep.CalleeSavedPreserved (MachineRegs.ofState s0) rb' ∧
                    (abi.x18 = .reserved → rb'.x18 = s0.readReg64 Reg.x18)⌝ ∗
                  regsOwn rb' ∗ R_post pc' rb' ∗
                  (ctUnboundedCtx ∗ ctTraceOwn ct_raw ∗ ditOwn dqDit exitDit)) ∧
              (∀ (sf : State) (h_post : GroundHeap),
                sf.pc = s0.readReg64 Reg.lr →
                sf.status = .Running →
                sf.dit = exitDit →
                sf.exclFails = s0.exclFails →
                Specs.Dsl.CallingConventionPreserved s0 sf →
                abi.x18.Preserved s0 sf →
                GroundHoldsAt sf h_post (R_post sf.pc (MachineRegs.ofState sf)) →
                sf.tpidrEl0 = s0.tpidrEl0 ∧
                ∃ h_dsl : Specs.Dsl.Heap,
                  (toGroundHeap h_dsl).Sub h_post ∧
                  (spec.post (loc, ⟨p, s⟩) s0 sf).holds h_dsl)) :
    subroutine_ct_with model envM abi codeLoaded entry_pc validLayout spec entryInv := by
  intro oracle horacle cenv envPub loc p hvl
  obtain ⟨trace, exitDit, hexit_ok, hsec⟩ := hbridge oracle horacle cenv envPub loc p hvl
  refine ⟨trace, ⟨cenv.tpidrEl0, exitDit, cenv.exclFails, cenv.fpcr, cenv.fpsr⟩, .Running, ?_⟩
  intro s R s0 hentry hpub ⟨h_tot, ⟨h_pre, h_fr, hd, h_tot_eq, hpre_dsl, hfr_dsl⟩, htot_match⟩
  subst h_tot_eq
  obtain ⟨haapcs, hcenv_eq, hmod_entry, hinv, hcode, hic⟩ := hentry
  obtain ⟨hva, hsig, hfpcr⟩ := wellFormedEntry_to_va_sig (hinv_wf s0 hinv)
  have hd_g : (toGroundHeap h_pre).Disjoint (toGroundHeap h_fr) :=
    (toGroundHeap_disjoint_iff h_pre h_fr).mpr hd
  have hm_tot_g : ((toGroundHeap h_pre).union (toGroundHeap h_fr)).Matches s0.mem := by
    rw [← toGroundHeap_union]; exact (toGroundHeap_matches_iff _ _).mpr htot_match
  have hm_pre : h_pre.Matches s0.mem :=
    (toGroundHeap_matches_iff h_pre _).mp (GroundHeap.matches_union_left hd_g hm_tot_g)
  obtain ⟨dqDit, ct_raw, P_pre, R_post, hdq, hproj_eq, hnoSvc_ct, hnoStxr_ct, hfmov_ct,
      hns_post, hpre_at, hreach_raw, hpost_extract⟩ :=
    hsec s s0 h_pre ⟨haapcs, hcenv_eq, hmod_entry, hinv, hcode, hic⟩ hpub hpre_dsl hm_pre
  have hpre_eff :
      (ctx ∗ regsOwn (MachineRegs.ofState s0) ∗ P_pre ∗
        (effectsOwn [] ∗ ctTraceOwn [] ∗ syscallTraceOwn [] ∗ ditOwn .full s0.dit ∗ memCreditsUnbounded)) ⊢
        |==> (ctx ∗ regsOwn (MachineRegs.ofState s0) ∗ P_pre ∗
          (ctUnboundedCtx ∗ ctTraceOwn [] ∗ ditOwn dqDit s0.dit)) := by
    have hent := enter_ctUnboundedCtx_dit s0.dit dqDit hdq
    refine Entails.trans (sepConj_mono (Entails.refl _) (sepConj_mono (Entails.refl _)
      (sepConj_mono (Entails.refl _) hent))) ?_
    refine Entails.trans (sepConj_mono (Entails.refl _) (sepConj_mono (Entails.refl _) (bupd_frame_l _ _))) ?_
    refine Entails.trans (sepConj_mono (Entails.refl _) (bupd_frame_l _ _)) ?_
    exact bupd_frame_l _ _
  have hpost_eff :
      (ctUnboundedCtx ∗ ctTraceOwn ct_raw ∗ ditOwn dqDit exitDit) ⊢
        (ctTraceOwn ct_raw ∗ ditOwn dqDit exitDit) :=
    sepConj_elim_right _ _
  have hreach_eff :
      ReachesEff (fun _ _ => False) entry_pc
        (ctx ∗ regsOwn (MachineRegs.ofState s0) ∗ P_pre ∗
          (effectsOwn [] ∗ ctTraceOwn [] ∗ syscallTraceOwn [] ∗ ditOwn .full s0.dit ∗ memCreditsUnbounded))
        (fun pc' => ∃ₛ rb',
          ⌜pc' = s0.readReg64 Reg.lr ∧
            AtomSep.CalleeSavedPreserved (MachineRegs.ofState s0) rb' ∧
            (abi.x18 = .reserved → rb'.x18 = s0.readReg64 Reg.x18)⌝ ∗
          regsOwn rb' ∗ R_post pc' rb' ∗ (ctTraceOwn ct_raw ∗ ditOwn dqDit exitDit)) := by
    refine ReachesEff.bupd_left hpre_eff ?_
    refine ReachesEff.conseq (Entails.refl _) hreach_raw (fun pc' => ?_)
    refine sepExists_elim fun rb' => ?_
    refine Entails.trans ?_ (sepExists_intro _ rb')
    exact sepConj_mono (Entails.refl _) (sepConj_mono (Entails.refl _)
      (sepConj_mono (Entails.refl _) hpost_eff))
  haveI : ∀ pc' rb', SepNoStop (R_post pc' rb') := fun pc' rb' => hns_post pc' rb'
  have hstep_trace :=
    ReachesEff.ground_adequacy_stepReachesTrace
      (ctPost := fun _ _ => ct_raw) (dqDit := dqDit) (ditPost := fun _ _ => exitDit)
      (hrun := haapcs.2.1) (hpc := haapcs.1)
      (hva := hva) (hsig := hsig)
      (hd := hd_g) (hm := hm_tot_g)
      (hfrozen := hfrozen s0.mem hcode)
      (hctx := hctx s0.mem hcode)
      (hpre := hpre_at)
      hreach_eff
      (hicache := fun a hdom _ => codeIcacheSynced_of_frozenDom hfrozen hic a hdom)
  let doneRaw : State → List Effect → Prop := fun sf eff_raw =>
    ∃ h_post : GroundHeap,
      sf.status = .Running ∧
      (sf.pc = s0.readReg64 Reg.lr ∧
        AtomSep.CalleeSavedPreserved (MachineRegs.ofState s0) (MachineRegs.ofState sf) ∧
        (abi.x18 = .reserved → (MachineRegs.ofState sf).x18 = s0.readReg64 Reg.x18)) ∧
      h_post.Disjoint (toGroundHeap h_fr) ∧
      (h_post.union (toGroundHeap h_fr)).Matches sf.mem ∧
      GroundHoldsAt sf h_post (R_post sf.pc (MachineRegs.ofState sf)) ∧
      ctTrace? eff_raw = some ct_raw ∧
      sf.dit = exitDit
  have hct_of_done : ∀ sf eff_raw, doneRaw sf eff_raw →
      ctTrace? eff_raw = some ct_raw ∧ sf.dit = exitDit :=
    fun _ _ ⟨_, _, _, _, _, _, hct_eq, hdit_eq⟩ => ⟨hct_eq, hdit_eq⟩
  have hnoStxr_done : ∀ sf eff_raw, doneRaw sf eff_raw → ∀ pc0, Effect.pc pc0 ∈ eff_raw →
      isRxWord s0.mem pc0 = true ∧
      ∀ inst, fetchMemStatic s0.mem pc0 = some inst →
        isStxrInstr inst = false ∧ isFpsrWriteInstr inst = false := by
    intro sf eff_raw hd_sf pc0 hpc0
    have hct_eq := (hct_of_done sf eff_raw hd_sf).1
    exact hnoStxr_ct pc0 ((ctTrace?_mem_pc_iff hct_eq pc0).mp hpc0)
  have hfmov_done : ∀ ditPol, model = .armFeatDitPlusFmov ditPol → ∀ sf eff_raw, doneRaw sf eff_raw →
      ditValidAtFmov s0.mem fmovPcs s0.dit eff_raw = true ∧
      ∀ pc0, Effect.pc pc0 ∈ eff_raw →
        isRxWord s0.mem pc0 = true ∧
        isBitwiseFmovStatic s0.mem pc0 = fmovPcs.contains pc0 := by
    intro ditPol hmod sf eff_raw hd_sf
    have hct_eq := (hct_of_done sf eff_raw hd_sf).1
    obtain ⟨hv_ct, hf_ct⟩ := hfmov_ct ditPol hmod
    exact ⟨ditValidAtFmov_of_ctTrace?_some s0.mem fmovPcs s0.dit hct_eq hv_ct,
      fun pc0 hpc0 => hf_ct pc0 ((ctTrace?_mem_pc_iff hct_eq pc0).mp hpc0)⟩
  have hfinish : ∀ sf eff_raw, doneRaw sf eff_raw →
      sf.exclFails = s0.exclFails → sf.fpsr = s0.fpsr →
      SubroutineOutcomeWith abi spec (loc, ⟨p, s⟩) R s0 sf ∧
      sf.status = .Running ∧
      (Returned s0 sf → model.Exit s0 sf ∧
        ExitEnv.ofState sf = ⟨cenv.tpidrEl0, exitDit, cenv.exclFails, cenv.fpcr, cenv.fpsr⟩) ∧
      ctTrace? (projectTrace model fmovPcs eff_raw) = some trace := by
    intro sf eff_raw hd_sf hexcl_sf hfpsr_sf
    obtain ⟨h_post, hsf_run, ⟨hsf_pc, hcs, hx18_raw⟩, hd_post, hm_post_union, hpost_at,
        hct_eq, hdit_eq⟩ := hd_sf
    have hfpcr_sf : sf.fpcr = s0.fpcr := hpost_at.fpcr_eq.trans hfpcr.symm
    have hcs_dsl : Specs.Dsl.CallingConventionPreserved s0 sf := calleeSaved_to_dsl_ct hcs hfpcr_sf
    have hx18_dsl : abi.x18.Preserved s0 sf := by
      cases hx : abi.x18 with
      | callerClobbered => trivial
      | reserved => exact hx18_raw hx
    obtain ⟨htpidr_eq, h_dsl, hsub_dsl, hdsl_post⟩ :=
      hpost_extract sf h_post hsf_pc hsf_run hdit_eq hexcl_sf hcs_dsl hx18_dsl hpost_at
    have htpidr_dsl : abi.tpidr.Preserved s0 sf := by
      cases ht : abi.tpidr with
      | unconstrained => trivial
      | preserved => exact htpidr_eq
    have hd_dsl_fr_g : (toGroundHeap h_dsl).Disjoint (toGroundHeap h_fr) :=
      GroundHeap.sub_disjoint_left hsub_dsl hd_post
    have hm_dsl_fr_g : ((toGroundHeap h_dsl).union (toGroundHeap h_fr)).Matches sf.mem :=
      GroundHeap.sub_union_matches_left hsub_dsl hd_post hm_post_union
    have hm_dsl_fr : (h_dsl.union h_fr).Matches sf.mem :=
      (toGroundHeap_matches_iff _ _).mp (by rw [toGroundHeap_union]; exact hm_dsl_fr_g)
    have hret_outcome : SubroutineOutcomeWith abi spec (loc, ⟨p, s⟩) R s0 sf :=
      Or.inl ⟨⟨hsf_pc, hcs_dsl.1, hsf_run⟩, ⟨hcs_dsl, hx18_dsl, htpidr_dsl⟩,
        ⟨h_dsl.union h_fr,
          ⟨h_dsl, h_fr, (toGroundHeap_disjoint_iff _ _).mp hd_dsl_fr_g, rfl, hdsl_post, hfr_dsl⟩,
          hm_dsl_fr⟩⟩
    have hexit_env :
        ExitEnv.ofState sf = ⟨cenv.tpidrEl0, exitDit, cenv.exclFails, cenv.fpcr, cenv.fpsr⟩ := by
      have htp_c : s0.tpidrEl0 = cenv.tpidrEl0 := congrArg CallEnv.tpidrEl0 hcenv_eq
      have hex_c : s0.exclFails = cenv.exclFails := congrArg CallEnv.exclFails hcenv_eq
      have hfpcr_c : s0.fpcr = cenv.fpcr := congrArg CallEnv.fpcr hcenv_eq
      have hfpsr_c : s0.fpsr = cenv.fpsr := congrArg CallEnv.fpsr hcenv_eq
      unfold ExitEnv.ofState
      rw [htpidr_eq, htp_c, hdit_eq, hexcl_sf, hex_c, hfpcr_sf, hfpcr_c, hfpsr_sf, hfpsr_c]
    have hct_proj : ctTrace? (projectTrace model fmovPcs eff_raw) = some trace := by
      rw [ctTrace?_projectTrace model fmovPcs hct_eq, hproj_eq]
    exact ⟨hret_outcome, hsf_run, fun _ => ⟨hexit_ok s0 sf hcenv_eq hmod_entry hdit_eq, hexit_env⟩,
      hct_proj⟩
  exact stepReachesTrace_pureMem_to_modelStepReaches_core model envM oracle fmovPcs needsNoSvc
    (href.step_to_pureMem oracle horacle)
    (href.step_from_pureMem oracle horacle)
    (fun hns sf eff hd_sf => noSvcEffects_of_ctTrace?_some (hct_of_done sf eff hd_sf).1 (hnoSvc_ct hns))
    hnoStxr_done hfmov_done hstep_trace hfinish

/-- Shared per-secret `ReachesEff` obligation for the `SubroutineCt` adequacy bridges:
    given `abi`, `entry_pc`, persistent code context `ctx`, postcondition `post`, entry state
    `s0` / DSL heap `h_pre`, `DIT` fraction `dqDit`, raw trace `ct_raw`, and exit `DIT` bit
    `exitDit`, requires `P_pre` / `R_post` such that `P_pre` embeds `h_pre` via
    `GroundHoldsExactBupd`, `ReachesEff` reaches `s0.lr` emitting `ct_raw` and `exitDit` while
    preserving callee-saved registers (and `x18` when reserved), and `R_post` extracts a
    `post`-satisfying `Specs.Dsl.Heap`.

    Caller `TPIDR_EL0` preservation (`sf.tpidrEl0 = s0.tpidrEl0`) is discharged automatically by
    the bridge via `tpidr_preserved_via_frame`. -/
abbrev CtReachesStep
    (abi : AbiPolicy) (entry_pc : BitVec 64) (ctx : AtomSep.SepProp)
    (post : State → State → Specs.Dsl.SepProp)
    (s0 : State) (h_pre : Specs.Dsl.Heap) (dqDit : Dfrac) (ct_raw : List Effect)
    (exitDit : Bool) : Prop :=
  ∃ (P_pre : AtomSep.SepProp) (R_post : BitVec 64 → MachineRegs → AtomSep.SepProp),
    (∀ pc' rb', SepNoStop (R_post pc' rb')) ∧
    GroundHoldsExactBupd (toGroundHeap h_pre) P_pre ∧
    ReachesEff (fun _ _ => False) entry_pc
      (ctx ∗ regsOwn (MachineRegs.ofState s0) ∗ P_pre ∗
        (ctUnboundedCtx ∗ ctTraceOwn [] ∗ ditOwn dqDit s0.dit))
      (fun pc' => ∃ₛ rb',
        ⌜pc' = s0.readReg64 Reg.lr ∧
          AtomSep.CalleeSavedPreserved (MachineRegs.ofState s0) rb' ∧
          (abi.x18 = .reserved → rb'.x18 = s0.readReg64 Reg.x18)⌝ ∗
        regsOwn rb' ∗ R_post pc' rb' ∗
        (ctUnboundedCtx ∗ ctTraceOwn ct_raw ∗ ditOwn dqDit exitDit)) ∧
    (∀ (sf : State) (h_post : GroundHeap),
      sf.pc = s0.readReg64 Reg.lr →
      sf.status = .Running →
      sf.dit = exitDit →
      sf.exclFails = s0.exclFails →
      Specs.Dsl.CallingConventionPreserved s0 sf →
      abi.x18.Preserved s0 sf →
      GroundHoldsAt sf h_post (R_post sf.pc (MachineRegs.ofState sf)) →
      ∃ h_dsl : Specs.Dsl.Heap,
        (toGroundHeap h_dsl).Sub h_post ∧
        (post s0 sf).holds h_dsl)

/-- Per-public-input `ReachesEff` proof obligation for strict `FEAT_DIT`
    (`LeakageModel.armFeatDit ditPol`). Requires every executed PC along `trace` to be a
    `Perm.rx` non-store-exclusive instruction (`isStxrInstr inst = false`). -/
abbrev CtReachesBridgeDit
    {Layout Pub : Type} {Sec : Pub → Type}
    (ditPol : DitPolicy) (envM : EnvModel) (needsNoSvc : Bool) (abi : AbiPolicy)
    (codeLoaded : Memory → Prop) (entry_pc : BitVec 64)
    (validLayout : BitVec 64 → Layout → Pub → Prop)
    (spec : Spec (Layout × Sigma Sec))
    (ctx : AtomSep.SepProp) (entryInv : State → Prop) : Prop :=
  ∀ (oracle : envM.Oracle), envM.Valid oracle →
  ∀ (cenv : CallEnv) (envPub : envM.PubState) (loc : Layout) (p : Pub),
    validLayout cenv.sp loc p →
    ∃ (trace : List Effect) (exitDit : Bool),
      (ditPol = .callerEnabled → exitDit = true) ∧
      (ditPol = .selfEnabled → cenv.dit = true → exitDit = true) ∧
      (needsNoSvc = true → noSvcEffects trace) ∧
      ∀ (s : Sec p) (s0 : State) (h_pre : Specs.Dsl.Heap),
        CtEntryOk (.armFeatDit ditPol) codeLoaded entry_pc entryInv cenv s0 →
        envM.pubState s0 = envPub →
        (spec.pre (loc, ⟨p, s⟩) s0).holds h_pre →
        h_pre.Matches s0.mem →
        ∃ (dqDit : Dfrac),
          (dqDit = .full ∨ dqDit = .discarded) ∧
          (∀ pc0, Effect.pc pc0 ∈ trace →
            isRxWord s0.mem pc0 = true ∧
            ∀ inst, fetchMemStatic s0.mem pc0 = some inst →
              isStxrInstr inst = false ∧ isFpsrWriteInstr inst = false) ∧
          CtReachesStep abi entry_pc ctx (spec.post (loc, ⟨p, s⟩)) s0 h_pre dqDit trace exitDit

/-- Per-public-input `ReachesEff` proof obligation for `LeakageModel.armFeatDitPlusFmov ditPol`.
    Strips `.nonDit` observations at verified static `Perm.rx` bitwise-`FMOV` PCs `fmovPcs` via
    `stripNonDitAfter`, requiring no store-exclusive or `FPSR`-modifying instructions. -/
abbrev CtReachesBridgeFmov
    {Layout Pub : Type} {Sec : Pub → Type}
    (ditPol : DitPolicy) (envM : EnvModel) (needsNoSvc : Bool) (abi : AbiPolicy)
    (codeLoaded : Memory → Prop) (entry_pc : BitVec 64)
    (validLayout : BitVec 64 → Layout → Pub → Prop)
    (spec : Spec (Layout × Sigma Sec))
    (fmovPcs : List (BitVec 64))
    (ctx : AtomSep.SepProp) (entryInv : State → Prop) : Prop :=
  ∀ (oracle : envM.Oracle), envM.Valid oracle →
  ∀ (cenv : CallEnv) (envPub : envM.PubState) (loc : Layout) (p : Pub),
    validLayout cenv.sp loc p →
    ∃ (trace : List Effect) (exitDit : Bool),
      (ditPol = .callerEnabled → exitDit = true) ∧
      (ditPol = .selfEnabled → cenv.dit = true → exitDit = true) ∧
      ∀ (s : Sec p) (s0 : State) (h_pre : Specs.Dsl.Heap),
        CtEntryOk (.armFeatDitPlusFmov ditPol) codeLoaded entry_pc entryInv cenv s0 →
        envM.pubState s0 = envPub →
        (spec.pre (loc, ⟨p, s⟩) s0).holds h_pre →
        h_pre.Matches s0.mem →
        ∃ (dqDit : Dfrac) (ct_raw : List Effect),
          (dqDit = .full ∨ dqDit = .discarded) ∧
          stripNonDitAfter fmovPcs false ct_raw = trace ∧
          (needsNoSvc = true → noSvcEffects ct_raw) ∧
          ditValidAtFmov s0.mem fmovPcs s0.dit ct_raw = true ∧
          (∀ pc0, Effect.pc pc0 ∈ ct_raw →
            isRxWord s0.mem pc0 = true ∧
            (∀ inst, fetchMemStatic s0.mem pc0 = some inst →
              isStxrInstr inst = false ∧ isFpsrWriteInstr inst = false) ∧
            isBitwiseFmovStatic s0.mem pc0 = fmovPcs.contains pc0) ∧
          CtReachesStep abi entry_pc ctx (spec.post (loc, ⟨p, s⟩)) s0 h_pre dqDit ct_raw exitDit

/-- Per-public-input `ReachesEff` proof obligation for `LeakageModel.classicCt`.
    Strips all `.nonDit` observations via `List.filter isNotNonDit`, requiring no store-exclusive
    or `FPSR`-modifying instructions. -/
abbrev CtReachesBridgeClassicCt
    {Layout Pub : Type} {Sec : Pub → Type}
    (envM : EnvModel) (needsNoSvc : Bool) (abi : AbiPolicy)
    (codeLoaded : Memory → Prop) (entry_pc : BitVec 64)
    (validLayout : BitVec 64 → Layout → Pub → Prop)
    (spec : Spec (Layout × Sigma Sec))
    (ctx : AtomSep.SepProp) (entryInv : State → Prop) : Prop :=
  ∀ (oracle : envM.Oracle), envM.Valid oracle →
  ∀ (cenv : CallEnv) (envPub : envM.PubState) (loc : Layout) (p : Pub),
    validLayout cenv.sp loc p →
    ∃ (trace : List Effect) (exitDit : Bool),
      ∀ (s : Sec p) (s0 : State) (h_pre : Specs.Dsl.Heap),
        CtEntryOk .classicCt codeLoaded entry_pc entryInv cenv s0 →
        envM.pubState s0 = envPub →
        (spec.pre (loc, ⟨p, s⟩) s0).holds h_pre →
        h_pre.Matches s0.mem →
        ∃ (dqDit : Dfrac) (ct_raw : List Effect),
          (dqDit = .full ∨ dqDit = .discarded) ∧
          ct_raw.filter isNotNonDit = trace ∧
          (needsNoSvc = true → noSvcEffects ct_raw) ∧
          (∀ pc0, Effect.pc pc0 ∈ ct_raw →
            isRxWord s0.mem pc0 = true ∧
            ∀ inst, fetchMemStatic s0.mem pc0 = some inst →
              isStxrInstr inst = false ∧ isFpsrWriteInstr inst = false) ∧
          CtReachesStep abi entry_pc ctx (spec.post (loc, ⟨p, s⟩)) s0 h_pre dqDit ct_raw exitDit

private theorem ditPol_exit_ok (ditPol : DitPolicy) {cenv : CallEnv} {exitDit : Bool}
    (hce : ditPol = .callerEnabled → exitDit = true)
    (hse : ditPol = .selfEnabled → cenv.dit = true → exitDit = true)
    (s0 sf : State) (hcenv : CallEnv.ofState s0 = cenv) (hsf_dit : sf.dit = exitDit) :
    ditPol.Exit s0 sf := by
  cases ditPol with
  | callerEnabled => exact hsf_dit.trans (hce rfl)
  | selfEnabled =>
    intro hs0_dit
    have hc : cenv.dit = true := by rw [← hcenv]; exact hs0_dit
    exact hsf_dit.trans (hse rfl hc)

private theorem frame_tpidr_exact
    {abi : AbiPolicy} {entry_pc : BitVec 64} {ctx : AtomSep.SepProp}
    {post : State → State → Specs.Dsl.SepProp}
    {s0 : State} {h_pre : Specs.Dsl.Heap} {dqDit : Dfrac} {ct_raw : List Effect} {exitDit : Bool}
    (hwf : WellFormedEntry s0) (hmov : s0.sve.pendingMovprfx = none) (hm_pre : h_pre.Matches s0.mem)
    (hstep : CtReachesStep abi entry_pc ctx post s0 h_pre dqDit ct_raw exitDit) :
    ∃ (P_pre' : AtomSep.SepProp) (R_post' : BitVec 64 → MachineRegs → AtomSep.SepProp),
      (∀ pc' rb', SepNoStop (R_post' pc' rb')) ∧
      GroundHoldsAt s0 (toGroundHeap h_pre) P_pre' ∧
      ReachesEff (fun _ _ => False) entry_pc
        (ctx ∗ regsOwn (MachineRegs.ofState s0) ∗ P_pre' ∗
          (ctUnboundedCtx ∗ ctTraceOwn [] ∗ ditOwn dqDit s0.dit))
        (fun pc' => ∃ₛ rb',
          ⌜pc' = s0.readReg64 Reg.lr ∧
            AtomSep.CalleeSavedPreserved (MachineRegs.ofState s0) rb' ∧
            (abi.x18 = .reserved → rb'.x18 = s0.readReg64 Reg.x18)⌝ ∗
          regsOwn rb' ∗ R_post' pc' rb' ∗
          (ctUnboundedCtx ∗ ctTraceOwn ct_raw ∗ ditOwn dqDit exitDit)) ∧
      (∀ (sf : State) (h_post : GroundHeap),
        sf.pc = s0.readReg64 Reg.lr →
        sf.status = .Running →
        sf.dit = exitDit →
        sf.exclFails = s0.exclFails →
        Specs.Dsl.CallingConventionPreserved s0 sf →
        abi.x18.Preserved s0 sf →
        GroundHoldsAt sf h_post (R_post' sf.pc (MachineRegs.ofState sf)) →
        sf.tpidrEl0 = s0.tpidrEl0 ∧
        ∃ h_dsl : Specs.Dsl.Heap,
          (toGroundHeap h_dsl).Sub h_post ∧
          (post s0 sf).holds h_dsl) := by
  obtain ⟨P_pre, R_post, hns_post, hexact, hreach, hpost_ex⟩ := hstep
  obtain ⟨hva, hsig, hfpcr⟩ := wellFormedEntry_to_va_sig hwf
  have hm_pre_g : (toGroundHeap h_pre).Matches s0.mem := (toGroundHeap_matches_iff _ _).mpr hm_pre
  have hperm_in :
      ((ctx ∗ regsOwn (MachineRegs.ofState s0) ∗
        (ctUnboundedCtx ∗ ctTraceOwn [] ∗ ditOwn dqDit s0.dit)) ∗ P_pre) ⊢
      (ctx ∗ regsOwn (MachineRegs.ofState s0) ∗ P_pre ∗
        (ctUnboundedCtx ∗ ctTraceOwn [] ∗ ditOwn dqDit s0.dit)) := by sep_perm
  have hreach_perm := ReachesEff.conseq hperm_in hreach (fun _ => Entails.refl _)
  obtain ⟨P_pre', hpre_at, hreach_tp⟩ :=
    tpidr_preserved_via_frame
      (F := ctx ∗ regsOwn (MachineRegs.ofState s0) ∗
        (ctUnboundedCtx ∗ ctTraceOwn [] ∗ ditOwn dqDit s0.dit))
      hva hsig hm_pre_g hexact hreach_perm hfpcr hmov
  let R_post' : BitVec 64 → MachineRegs → AtomSep.SepProp :=
    fun pc' rb' => R_post pc' rb' ∗ tpidrOwn .full s0.tpidrEl0
  refine ⟨P_pre', R_post',
    fun pc' rb' => @sepNoStop_sepConj _ _ (hns_post pc' rb') (sepNoStop_tpidrOwn _ _),
    hpre_at, ?_, ?_⟩
  · refine ReachesEff.conseq (by sep_perm) hreach_tp (fun pc' => ?_)
    rw [sepExists_sepConj_left]
    refine sepExists_elim fun rb' => ?_
    refine Entails.trans ?_ (sepExists_intro _ rb')
    dsimp only [R_post']
    sep_perm
  · intro sf h_post hpc hrun hdit hexcl hcs hx18 hpost_at
    have htp_eq : sf.tpidrEl0 = s0.tpidrEl0 :=
      GroundHoldsAt.tpidrOwn_sound (hpost_at.entails (sepConj_elim_right _ _))
    exact ⟨htp_eq, hpost_ex sf h_post hpc hrun hdit hexcl hcs hx18
      (hpost_at.entails (sepConj_elim_left _ _))⟩

/-- Strict `FEAT_DIT` (`LeakageModel.armFeatDit ditPol`) adequacy bridge from `ProofLib.Effects`
    (`ReachesEff`) to `Specs.Dsl.subroutine_ct_with`, automatically framing `tpidrOwn .full s0.tpidrEl0`.
    Requires no store-exclusive instructions (`isStxrInstr inst = false`) on the trace. For
    `EnvModel.linuxAlloc`, universal `ReachesEff` covers deterministic syscall paths (non-allocating
    runs, deterministic `SYS_brk`, `MAP_FIXED` `SYS_mmap`, and zero-length / `-EINVAL` paths);
    non-`MAP_FIXED` anonymous `SYS_mmap` requires an oracle-coupled `ReachesEff` follow-up. -/
theorem subroutine_ct_with_of_reachesEff_dit
    {Layout Pub : Type} {Sec : Pub → Type}
    (ditPol : DitPolicy) (envM : EnvModel) {needsNoSvc : Bool}
    (href : PureMemEnvRefines envM needsNoSvc) (abi : AbiPolicy)
    (codeLoaded : Memory → Prop) (entry_pc : BitVec 64)
    (validLayout : BitVec 64 → Layout → Pub → Prop)
    (spec : Spec (Layout × Sigma Sec))
    {frozenDom : BitVec 64 → Bool} {ctx : AtomSep.SepProp}
    {entryInv : State → Prop}
    (hinv_wf : ∀ s0, entryInv s0 → WellFormedEntry s0)
    (hfrozen : ∀ m, codeLoaded m → ∀ a, frozenDom a = true →
      (m.perm a = some Perm.rx ∨ m.perm a = some Perm.ro) ∧ m.isLazyFree a = false)
    (hctx : ∀ m, codeLoaded m → memPool m frozenDom ⊢ |==> ctx)
    (hbridge : CtReachesBridgeDit ditPol envM needsNoSvc abi codeLoaded entry_pc
      validLayout spec ctx entryInv) :
    subroutine_ct_with (.armFeatDit ditPol) envM abi codeLoaded entry_pc
      validLayout spec entryInv := by
  refine subroutine_ct_with_of_reachesEff_core (.armFeatDit ditPol) envM href abi codeLoaded entry_pc
    validLayout spec [] hinv_wf hfrozen hctx ?_
  intro oracle horacle cenv envPub loc p hvl
  obtain ⟨trace, exitDit, hce, hse, hns, hsec⟩ := hbridge oracle horacle cenv envPub loc p hvl
  refine ⟨trace, exitDit, fun s0 sf hcenv _ hsf_dit => ditPol_exit_ok ditPol hce hse s0 sf hcenv hsf_dit, ?_⟩
  intro s s0 h_pre hentry hpub hpre_dsl hm_pre
  obtain ⟨dqDit, hdq, hnoStxr, hstep⟩ := hsec s s0 h_pre hentry hpub hpre_dsl hm_pre
  obtain ⟨P_pre', R_post', hns_post, hpre_at, hreach', hpost_ex⟩ :=
    frame_tpidr_exact (hinv_wf s0 hentry.2.2.2.1) hentry.1.2.2.2 hm_pre hstep
  exact ⟨dqDit, trace, P_pre', R_post', hdq, rfl, hns, hnoStxr, (fun _ h => by cases h),
    hns_post, hpre_at, hreach', hpost_ex⟩

/-- Bitwise-`FMOV` `FEAT_DIT` (`LeakageModel.armFeatDitPlusFmov ditPol`) adequacy bridge from
    `ProofLib.Effects` (`ReachesEff`) to `Specs.Dsl.subroutine_ct_with`, automatically stripping
    `.nonDit` observations at verified static `Perm.rx` bitwise-`FMOV` PCs `fmovPcs` via
    `stripNonDitAfter` and framing `tpidrOwn .full s0.tpidrEl0`. Requires no store-exclusive
    instructions (`isStxrInstr inst = false`) on the trace. For `EnvModel.linuxAlloc`, universal
    `ReachesEff` covers deterministic syscall paths; non-`MAP_FIXED` anonymous `SYS_mmap` requires
    an oracle-coupled `ReachesEff` follow-up. -/
theorem subroutine_ct_with_of_reachesEff_fmov
    {Layout Pub : Type} {Sec : Pub → Type}
    (ditPol : DitPolicy) (envM : EnvModel) {needsNoSvc : Bool}
    (href : PureMemEnvRefines envM needsNoSvc) (abi : AbiPolicy)
    (codeLoaded : Memory → Prop) (entry_pc : BitVec 64)
    (validLayout : BitVec 64 → Layout → Pub → Prop)
    (spec : Spec (Layout × Sigma Sec))
    (fmovPcs : List (BitVec 64))
    {frozenDom : BitVec 64 → Bool} {ctx : AtomSep.SepProp}
    {entryInv : State → Prop}
    (hinv_wf : ∀ s0, entryInv s0 → WellFormedEntry s0)
    (hfrozen : ∀ m, codeLoaded m → ∀ a, frozenDom a = true →
      (m.perm a = some Perm.rx ∨ m.perm a = some Perm.ro) ∧ m.isLazyFree a = false)
    (hctx : ∀ m, codeLoaded m → memPool m frozenDom ⊢ |==> ctx)
    (hbridge : CtReachesBridgeFmov ditPol envM needsNoSvc abi codeLoaded entry_pc
      validLayout spec fmovPcs ctx entryInv) :
    subroutine_ct_with (.armFeatDitPlusFmov ditPol) envM abi codeLoaded entry_pc
      validLayout spec entryInv := by
  refine subroutine_ct_with_of_reachesEff_core (.armFeatDitPlusFmov ditPol) envM href abi codeLoaded
    entry_pc validLayout spec fmovPcs hinv_wf hfrozen hctx ?_
  intro oracle horacle cenv envPub loc p hvl
  obtain ⟨trace, exitDit, hce, hse, hsec⟩ := hbridge oracle horacle cenv envPub loc p hvl
  refine ⟨trace, exitDit, fun s0 sf hcenv _ hsf_dit => ditPol_exit_ok ditPol hce hse s0 sf hcenv hsf_dit, ?_⟩
  intro s s0 h_pre hentry hpub hpre_dsl hm_pre
  obtain ⟨dqDit, ct_raw, hdq, hstrip, hns, hdv, hpc_info, hstep⟩ :=
    hsec s s0 h_pre hentry hpub hpre_dsl hm_pre
  obtain ⟨P_pre', R_post', hns_post, hpre_at, hreach', hpost_ex⟩ :=
    frame_tpidr_exact (hinv_wf s0 hentry.2.2.2.1) hentry.1.2.2.2 hm_pre hstep
  exact ⟨dqDit, ct_raw, P_pre', R_post', hdq, hstrip, hns,
    fun pc0 hmem => ⟨(hpc_info pc0 hmem).1, (hpc_info pc0 hmem).2.1⟩,
    fun _ _ => ⟨hdv, fun pc0 hmem => ⟨(hpc_info pc0 hmem).1, (hpc_info pc0 hmem).2.2⟩⟩,
    hns_post, hpre_at, hreach', hpost_ex⟩

/-- Classic sequential constant-time (`LeakageModel.classicCt`) adequacy bridge from
    `ProofLib.Effects` (`ReachesEff`) to `Specs.Dsl.subroutine_ct_with`, automatically stripping
    all `.nonDit` observations via `List.filter isNotNonDit` and framing `tpidrOwn .full s0.tpidrEl0`.
    Requires no store-exclusive instructions (`isStxrInstr inst = false`) on the trace. For
    `EnvModel.linuxAlloc`, universal `ReachesEff` covers deterministic syscall paths; non-`MAP_FIXED`
    anonymous `SYS_mmap` requires an oracle-coupled `ReachesEff` follow-up. -/
theorem subroutine_ct_with_of_reachesEff_classicCt
    {Layout Pub : Type} {Sec : Pub → Type}
    (envM : EnvModel) {needsNoSvc : Bool}
    (href : PureMemEnvRefines envM needsNoSvc) (abi : AbiPolicy)
    (codeLoaded : Memory → Prop) (entry_pc : BitVec 64)
    (validLayout : BitVec 64 → Layout → Pub → Prop)
    (spec : Spec (Layout × Sigma Sec))
    {frozenDom : BitVec 64 → Bool} {ctx : AtomSep.SepProp}
    {entryInv : State → Prop}
    (hinv_wf : ∀ s0, entryInv s0 → WellFormedEntry s0)
    (hfrozen : ∀ m, codeLoaded m → ∀ a, frozenDom a = true →
      (m.perm a = some Perm.rx ∨ m.perm a = some Perm.ro) ∧ m.isLazyFree a = false)
    (hctx : ∀ m, codeLoaded m → memPool m frozenDom ⊢ |==> ctx)
    (hbridge : CtReachesBridgeClassicCt envM needsNoSvc abi codeLoaded entry_pc
      validLayout spec ctx entryInv) :
    subroutine_ct_with .classicCt envM abi codeLoaded entry_pc
      validLayout spec entryInv := by
  refine subroutine_ct_with_of_reachesEff_core .classicCt envM href abi codeLoaded entry_pc
    validLayout spec [] hinv_wf hfrozen hctx ?_
  intro oracle horacle cenv envPub loc p hvl
  obtain ⟨trace, exitDit, hsec⟩ := hbridge oracle horacle cenv envPub loc p hvl
  refine ⟨trace, exitDit, fun _ _ _ _ _ => trivial, ?_⟩
  intro s s0 h_pre hentry hpub hpre_dsl hm_pre
  obtain ⟨dqDit, ct_raw, hdq, hfilt, hns, hnoStxr, hstep⟩ :=
    hsec s s0 h_pre hentry hpub hpre_dsl hm_pre
  obtain ⟨P_pre', R_post', hns_post, hpre_at, hreach', hpost_ex⟩ :=
    frame_tpidr_exact (hinv_wf s0 hentry.2.2.2.1) hentry.1.2.2.2 hm_pre hstep
  exact ⟨dqDit, ct_raw, P_pre', R_post', hdq, hfilt, hns, hnoStxr, (fun _ h => by cases h),
    hns_post, hpre_at, hreach', hpost_ex⟩

/-- Direct `ComputesCT` bridge under `LeakageModel.armFeatDit ditPol` (see
    `subroutine_ct_with_of_reachesEff_dit` for `EnvModel.linuxAlloc` and `isStxrInstr` scope). -/
theorem computesCt_of_reachesEff_dit
    {Layout Pub : Type} {Sec Out : Pub → Type}
    (ditPol : DitPolicy) (envM : EnvModel) {needsNoSvc : Bool}
    (href : PureMemEnvRefines envM needsNoSvc) (abi : AbiPolicy)
    (codeLoaded : Memory → Prop) (entry_pc : BitVec 64)
    (f : (p : Pub) → Sec p → Out p) (enc : FnEncoding Layout Pub Sec Out)
    {frozenDom : BitVec 64 → Bool} {ctx : AtomSep.SepProp}
    {entryInv : State → Prop}
    (htotal : enc.TotalOnSecrets (.armFeatDit ditPol) envM codeLoaded entry_pc entryInv)
    (hinv_wf : ∀ s0, entryInv s0 → WellFormedEntry s0)
    (hfrozen : ∀ m, codeLoaded m → ∀ a, frozenDom a = true →
      (m.perm a = some Perm.rx ∨ m.perm a = some Perm.ro) ∧ m.isLazyFree a = false)
    (hctx : ∀ m, codeLoaded m → memPool m frozenDom ⊢ |==> ctx)
    (hbridge : CtReachesBridgeDit ditPol envM needsNoSvc abi codeLoaded entry_pc
      enc.validLayout (enc.toSpec f) ctx entryInv) :
    ComputesCT (.armFeatDit ditPol) envM codeLoaded entry_pc f enc abi entryInv :=
  ⟨htotal, subroutine_ct_with_of_reachesEff_dit ditPol envM href abi codeLoaded entry_pc
    enc.validLayout (enc.toSpec f) hinv_wf hfrozen hctx hbridge⟩

/-- Direct `ComputesCT` bridge under `LeakageModel.armFeatDitPlusFmov ditPol` (see
    `subroutine_ct_with_of_reachesEff_fmov` for `EnvModel.linuxAlloc` and `isStxrInstr` scope). -/
theorem computesCt_of_reachesEff_fmov
    {Layout Pub : Type} {Sec Out : Pub → Type}
    (ditPol : DitPolicy) (envM : EnvModel) {needsNoSvc : Bool}
    (href : PureMemEnvRefines envM needsNoSvc) (abi : AbiPolicy)
    (codeLoaded : Memory → Prop) (entry_pc : BitVec 64)
    (f : (p : Pub) → Sec p → Out p) (enc : FnEncoding Layout Pub Sec Out)
    (fmovPcs : List (BitVec 64))
    {frozenDom : BitVec 64 → Bool} {ctx : AtomSep.SepProp}
    {entryInv : State → Prop}
    (htotal : enc.TotalOnSecrets (.armFeatDitPlusFmov ditPol) envM codeLoaded entry_pc entryInv)
    (hinv_wf : ∀ s0, entryInv s0 → WellFormedEntry s0)
    (hfrozen : ∀ m, codeLoaded m → ∀ a, frozenDom a = true →
      (m.perm a = some Perm.rx ∨ m.perm a = some Perm.ro) ∧ m.isLazyFree a = false)
    (hctx : ∀ m, codeLoaded m → memPool m frozenDom ⊢ |==> ctx)
    (hbridge : CtReachesBridgeFmov ditPol envM needsNoSvc abi codeLoaded entry_pc
      enc.validLayout (enc.toSpec f) fmovPcs ctx entryInv) :
    ComputesCT (.armFeatDitPlusFmov ditPol) envM codeLoaded entry_pc f enc abi entryInv :=
  ⟨htotal, subroutine_ct_with_of_reachesEff_fmov ditPol envM href abi codeLoaded entry_pc
    enc.validLayout (enc.toSpec f) fmovPcs hinv_wf hfrozen hctx hbridge⟩

/-- Direct `ComputesCT` bridge under `LeakageModel.classicCt` (see
    `subroutine_ct_with_of_reachesEff_classicCt` for `EnvModel.linuxAlloc` and `isStxrInstr` scope). -/
theorem computesCt_of_reachesEff_classicCt
    {Layout Pub : Type} {Sec Out : Pub → Type}
    (envM : EnvModel) {needsNoSvc : Bool}
    (href : PureMemEnvRefines envM needsNoSvc) (abi : AbiPolicy)
    (codeLoaded : Memory → Prop) (entry_pc : BitVec 64)
    (f : (p : Pub) → Sec p → Out p) (enc : FnEncoding Layout Pub Sec Out)
    {frozenDom : BitVec 64 → Bool} {ctx : AtomSep.SepProp}
    {entryInv : State → Prop}
    (htotal : enc.TotalOnSecrets .classicCt envM codeLoaded entry_pc entryInv)
    (hinv_wf : ∀ s0, entryInv s0 → WellFormedEntry s0)
    (hfrozen : ∀ m, codeLoaded m → ∀ a, frozenDom a = true →
      (m.perm a = some Perm.rx ∨ m.perm a = some Perm.ro) ∧ m.isLazyFree a = false)
    (hctx : ∀ m, codeLoaded m → memPool m frozenDom ⊢ |==> ctx)
    (hbridge : CtReachesBridgeClassicCt envM needsNoSvc abi codeLoaded entry_pc
      enc.validLayout (enc.toSpec f) ctx entryInv) :
    ComputesCT .classicCt envM codeLoaded entry_pc f enc abi entryInv :=
  ⟨htotal, subroutine_ct_with_of_reachesEff_classicCt envM href abi codeLoaded entry_pc
    enc.validLayout (enc.toSpec f) hinv_wf hfrozen hctx hbridge⟩

/-- Strict `FEAT_DIT` (`LeakageModel.armFeatDit ditPol`) adequacy bridge from `ProofLib.Effects`
    (`ReachesEff`) to `Specs.Dsl.subroutine_ct_with` under `EnvModel.linuxAlloc`, permitting
    deterministic allocator-only `SVC #0` observations (`allocOnlySvcEffects`) while rejecting all
    non-allocator syscalls. -/
theorem subroutine_ct_with_of_reachesEff_dit_linuxAlloc
    {Layout Pub : Type} {Sec : Pub → Type}
    (ditPol : DitPolicy) (abi : AbiPolicy)
    (codeLoaded : Memory → Prop) (entry_pc : BitVec 64)
    (validLayout : BitVec 64 → Layout → Pub → Prop)
    (spec : Spec (Layout × Sigma Sec))
    {frozenDom : BitVec 64 → Bool} {ctx : AtomSep.SepProp}
    {entryInv : State → Prop}
    (hinv_wf : ∀ s0, entryInv s0 → WellFormedEntry s0)
    (hfrozen : ∀ m, codeLoaded m → ∀ a, frozenDom a = true →
      (m.perm a = some Perm.rx ∨ m.perm a = some Perm.ro) ∧ m.isLazyFree a = false)
    (hctx : ∀ m, codeLoaded m → memPool m frozenDom ⊢ |==> ctx)
    (hbridge :
      ∀ (oracle : AllocOracle), oracle.Valid →
      ∀ (cenv : CallEnv) (envPub : LinuxVmPub) (loc : Layout) (p : Pub),
        validLayout cenv.sp loc p →
        ∃ (trace : List Effect) (exitDit : Bool),
          (ditPol = .callerEnabled → exitDit = true) ∧
          (ditPol = .selfEnabled → cenv.dit = true → exitDit = true) ∧
          allocOnlySvcEffects trace ∧
          ∀ (s : Sec p) (s0 : State) (h_pre : Specs.Dsl.Heap),
            CtEntryOk (.armFeatDit ditPol) codeLoaded entry_pc entryInv cenv s0 →
            LinuxVmPub.ofState s0 = envPub →
            (spec.pre (loc, ⟨p, s⟩) s0).holds h_pre →
            h_pre.Matches s0.mem →
            ∃ (dqDit : Dfrac),
              (dqDit = .full ∨ dqDit = .discarded) ∧
              (∀ pc0, Effect.pc pc0 ∈ trace →
                isRxWord s0.mem pc0 = true ∧
                ∀ inst, fetchMemStatic s0.mem pc0 = some inst →
                  isStxrInstr inst = false ∧ isFpsrWriteInstr inst = false) ∧
              CtReachesStep abi entry_pc ctx (spec.post (loc, ⟨p, s⟩)) s0 h_pre dqDit trace exitDit) :
    subroutine_ct_with (.armFeatDit ditPol) EnvModel.linuxAlloc abi codeLoaded entry_pc
      validLayout spec entryInv := by
  intro oracle horacle cenv envPub loc p hvl
  change AllocOracle at oracle
  change oracle.Valid at horacle
  change LinuxVmPub at envPub
  obtain ⟨trace, exitDit, hce, hse, halloc_tr, hsec⟩ := hbridge oracle horacle cenv envPub loc p hvl
  refine ⟨trace, ⟨cenv.tpidrEl0, exitDit, cenv.exclFails, cenv.fpcr, cenv.fpsr⟩, .Running, ?_⟩
  intro s R s0 hentry hpub ⟨h_tot, ⟨h_pre, h_fr, hd, h_tot_eq, hpre_dsl, hfr_dsl⟩, htot_match⟩
  subst h_tot_eq
  change LinuxVmPub.ofState s0 = envPub at hpub
  obtain ⟨haapcs, hcenv_eq, hmod_entry, hinv, hcode, hic⟩ := hentry
  obtain ⟨hva, hsig, hfpcr⟩ := wellFormedEntry_to_va_sig (hinv_wf s0 hinv)
  have hd_g : (toGroundHeap h_pre).Disjoint (toGroundHeap h_fr) :=
    (toGroundHeap_disjoint_iff h_pre h_fr).mpr hd
  have hm_tot_g : ((toGroundHeap h_pre).union (toGroundHeap h_fr)).Matches s0.mem := by
    rw [← toGroundHeap_union]; exact (toGroundHeap_matches_iff _ _).mpr htot_match
  have hm_pre : h_pre.Matches s0.mem :=
    (toGroundHeap_matches_iff h_pre _).mp (GroundHeap.matches_union_left hd_g hm_tot_g)
  obtain ⟨dqDit, hdq, hnoStxr_ct, hstep_ct⟩ :=
    hsec s s0 h_pre ⟨haapcs, hcenv_eq, hmod_entry, hinv, hcode, hic⟩ hpub hpre_dsl hm_pre
  obtain ⟨P_pre, R_post, hns_post, hpre_at, hreach_raw, hpost_extract⟩ :=
    frame_tpidr_exact (hinv_wf s0 hinv) haapcs.2.2.2 hm_pre hstep_ct
  have hpre_eff :
      (ctx ∗ regsOwn (MachineRegs.ofState s0) ∗ P_pre ∗
        (effectsOwn [] ∗ ctTraceOwn [] ∗ syscallTraceOwn [] ∗ ditOwn .full s0.dit ∗ memCreditsUnbounded)) ⊢
        |==> (ctx ∗ regsOwn (MachineRegs.ofState s0) ∗ P_pre ∗
          (ctUnboundedCtx ∗ ctTraceOwn [] ∗ ditOwn dqDit s0.dit)) := by
    have hent := enter_ctUnboundedCtx_dit s0.dit dqDit hdq
    refine Entails.trans (sepConj_mono (Entails.refl _) (sepConj_mono (Entails.refl _)
      (sepConj_mono (Entails.refl _) hent))) ?_
    refine Entails.trans (sepConj_mono (Entails.refl _) (sepConj_mono (Entails.refl _) (bupd_frame_l _ _))) ?_
    refine Entails.trans (sepConj_mono (Entails.refl _) (bupd_frame_l _ _)) ?_
    exact bupd_frame_l _ _
  have hreach_eff :
      ReachesEff (fun _ _ => False) entry_pc
        (ctx ∗ regsOwn (MachineRegs.ofState s0) ∗ P_pre ∗
          (effectsOwn [] ∗ ctTraceOwn [] ∗ syscallTraceOwn [] ∗ ditOwn .full s0.dit ∗ memCreditsUnbounded))
        (fun pc' => ∃ₛ rb',
          ⌜pc' = s0.readReg64 Reg.lr ∧
            AtomSep.CalleeSavedPreserved (MachineRegs.ofState s0) rb' ∧
            (abi.x18 = .reserved → rb'.x18 = s0.readReg64 Reg.x18)⌝ ∗
          regsOwn rb' ∗ R_post pc' rb' ∗ (ctTraceOwn trace ∗ ditOwn dqDit exitDit)) := by
    refine ReachesEff.bupd_left hpre_eff ?_
    refine ReachesEff.conseq (Entails.refl _) hreach_raw (fun pc' => ?_)
    refine sepExists_elim fun rb' => ?_
    refine Entails.trans ?_ (sepExists_intro _ rb')
    exact sepConj_mono (Entails.refl _) (sepConj_mono (Entails.refl _)
      (sepConj_mono (Entails.refl _) (sepConj_elim_right _ _)))
  haveI : ∀ pc' rb', SepNoStop (R_post pc' rb') := fun pc' rb' => hns_post pc' rb'
  have hstep_trace :=
    ReachesEff.ground_adequacy_stepReachesTrace
      (ctPost := fun _ _ => trace) (dqDit := dqDit) (ditPost := fun _ _ => exitDit)
      (hrun := haapcs.2.1) (hpc := haapcs.1)
      (hva := hva) (hsig := hsig)
      (hd := hd_g) (hm := hm_tot_g)
      (hfrozen := hfrozen s0.mem hcode)
      (hctx := hctx s0.mem hcode)
      (hpre := hpre_at)
      hreach_eff
      (hicache := fun a hdom _ => codeIcacheSynced_of_frozenDom hfrozen hic a hdom)
  refine stepReachesTrace_pureMem_to_modelStepReaches_linuxAlloc (.armFeatDit ditPol) oracle horacle []
    (fun _ _ ⟨_, _, _, _, _, _, hct_eq, _⟩ => allocOnlySvcEffects_of_ctTrace?_some hct_eq halloc_tr)
    (fun _ _ ⟨_, _, _, _, _, _, hct_eq, _⟩ pc0 hpc0 =>
      hnoStxr_ct pc0 ((ctTrace?_mem_pc_iff hct_eq pc0).mp hpc0))
    (fun _ h => by cases h)
    hstep_trace
    (fun sf eff_raw ⟨h_post, hsf_run, ⟨hsf_pc, hcs, hx18_raw⟩, hd_post, hm_post_union, hpost_at,
        hct_eq, hdit_eq⟩ hexcl_sf hfpsr_sf => ?_)
  have hfpcr_sf : sf.fpcr = s0.fpcr := hpost_at.fpcr_eq.trans hfpcr.symm
  have hcs_dsl : Specs.Dsl.CallingConventionPreserved s0 sf := calleeSaved_to_dsl_ct hcs hfpcr_sf
  have hx18_dsl : abi.x18.Preserved s0 sf := by
    cases hx : abi.x18 with
    | callerClobbered => trivial
    | reserved => exact hx18_raw hx
  obtain ⟨htpidr_eq, h_dsl, hsub_dsl, hdsl_post⟩ :=
    hpost_extract sf h_post hsf_pc hsf_run hdit_eq hexcl_sf hcs_dsl hx18_dsl hpost_at
  have htpidr_dsl : abi.tpidr.Preserved s0 sf := by
    cases abi.tpidr with
    | unconstrained => trivial
    | preserved => exact htpidr_eq
  have hd_dsl_fr_g : (toGroundHeap h_dsl).Disjoint (toGroundHeap h_fr) :=
    GroundHeap.sub_disjoint_left hsub_dsl hd_post
  have hm_dsl_fr_g : ((toGroundHeap h_dsl).union (toGroundHeap h_fr)).Matches sf.mem :=
    GroundHeap.sub_union_matches_left hsub_dsl hd_post hm_post_union
  have hm_dsl_fr : (h_dsl.union h_fr).Matches sf.mem :=
    (toGroundHeap_matches_iff _ _).mp (by rw [toGroundHeap_union]; exact hm_dsl_fr_g)
  have hret_outcome : SubroutineOutcomeWith abi spec (loc, ⟨p, s⟩) R s0 sf :=
    Or.inl ⟨⟨hsf_pc, hcs_dsl.1, hsf_run⟩, ⟨hcs_dsl, hx18_dsl, htpidr_dsl⟩,
      ⟨h_dsl.union h_fr,
        ⟨h_dsl, h_fr, (toGroundHeap_disjoint_iff _ _).mp hd_dsl_fr_g, rfl, hdsl_post, hfr_dsl⟩,
        hm_dsl_fr⟩⟩
  have hexit_env :
      ExitEnv.ofState sf = ⟨cenv.tpidrEl0, exitDit, cenv.exclFails, cenv.fpcr, cenv.fpsr⟩ := by
    have htp_c : s0.tpidrEl0 = cenv.tpidrEl0 := congrArg CallEnv.tpidrEl0 hcenv_eq
    have hex_c : s0.exclFails = cenv.exclFails := congrArg CallEnv.exclFails hcenv_eq
    have hfpcr_c : s0.fpcr = cenv.fpcr := congrArg CallEnv.fpcr hcenv_eq
    have hfpsr_c : s0.fpsr = cenv.fpsr := congrArg CallEnv.fpsr hcenv_eq
    unfold ExitEnv.ofState
    rw [htpidr_eq, htp_c, hdit_eq, hexcl_sf, hex_c, hfpcr_sf, hfpcr_c, hfpsr_sf, hfpsr_c]
  exact ⟨hret_outcome, hsf_run,
    fun _ => ⟨ditPol_exit_ok ditPol hce hse s0 sf hcenv_eq hdit_eq, hexit_env⟩,
    hct_eq⟩

/-- Direct `ComputesCT` bridge under `LeakageModel.armFeatDit ditPol` and `EnvModel.linuxAlloc`
    for deterministic allocator-only syscall traces (`allocOnlySvcEffects`). -/
theorem computesCt_of_reachesEff_dit_linuxAlloc
    {Layout Pub : Type} {Sec Out : Pub → Type}
    (ditPol : DitPolicy) (abi : AbiPolicy)
    (codeLoaded : Memory → Prop) (entry_pc : BitVec 64)
    (f : (p : Pub) → Sec p → Out p) (enc : FnEncoding Layout Pub Sec Out)
    {frozenDom : BitVec 64 → Bool} {ctx : AtomSep.SepProp}
    {entryInv : State → Prop}
    (htotal : enc.TotalOnSecrets (.armFeatDit ditPol) EnvModel.linuxAlloc codeLoaded entry_pc entryInv)
    (hinv_wf : ∀ s0, entryInv s0 → WellFormedEntry s0)
    (hfrozen : ∀ m, codeLoaded m → ∀ a, frozenDom a = true →
      (m.perm a = some Perm.rx ∨ m.perm a = some Perm.ro) ∧ m.isLazyFree a = false)
    (hctx : ∀ m, codeLoaded m → memPool m frozenDom ⊢ |==> ctx)
    (hbridge :
      ∀ (oracle : AllocOracle), oracle.Valid →
      ∀ (cenv : CallEnv) (envPub : LinuxVmPub) (loc : Layout) (p : Pub),
        enc.validLayout cenv.sp loc p →
        ∃ (trace : List Effect) (exitDit : Bool),
          (ditPol = .callerEnabled → exitDit = true) ∧
          (ditPol = .selfEnabled → cenv.dit = true → exitDit = true) ∧
          allocOnlySvcEffects trace ∧
          ∀ (s : Sec p) (s0 : State) (h_pre : Specs.Dsl.Heap),
            CtEntryOk (.armFeatDit ditPol) codeLoaded entry_pc entryInv cenv s0 →
            LinuxVmPub.ofState s0 = envPub →
            (enc.pre loc p s s0).holds h_pre →
            h_pre.Matches s0.mem →
            ∃ (dqDit : Dfrac),
              (dqDit = .full ∨ dqDit = .discarded) ∧
              (∀ pc0, Effect.pc pc0 ∈ trace →
                isRxWord s0.mem pc0 = true ∧
                ∀ inst, fetchMemStatic s0.mem pc0 = some inst →
                  isStxrInstr inst = false ∧ isFpsrWriteInstr inst = false) ∧
              CtReachesStep abi entry_pc ctx (enc.post loc p s (f p s)) s0 h_pre dqDit trace exitDit) :
    ComputesCT (.armFeatDit ditPol) EnvModel.linuxAlloc codeLoaded entry_pc f enc abi entryInv :=
  ⟨htotal, subroutine_ct_with_of_reachesEff_dit_linuxAlloc ditPol abi codeLoaded entry_pc
    enc.validLayout (enc.toSpec f) hinv_wf hfrozen hctx hbridge⟩

/-- Turnkey bridge from a `CallSpec.withCt` `FnSpecEffAt` contract into `subroutine_ct_with`
    under `LeakageModel.armFeatDit .callerEnabled` (requires `isStxrInstr inst = false` and
    `isFpsrWriteInstr inst = false` on the trace; see `subroutine_ct_with_of_reachesEff_dit` for
    `EnvModel.linuxAlloc` scope). -/
theorem subroutine_ct_with_of_fnSpecEffAt_dit
    {Layout Pub : Type} {Sec : Pub → Type}
    (envM : EnvModel) {needsNoSvc : Bool}
    (href : PureMemEnvRefines envM needsNoSvc) (abi : AbiPolicy)
    (codeLoaded : Memory → Prop) (entry_pc : BitVec 64)
    (validLayout : BitVec 64 → Layout → Pub → Prop)
    (spec : Spec (Layout × Sigma Sec))
    {frozenDom : BitVec 64 → Bool} {ctx : AtomSep.SepProp}
    (hfrozen : ∀ m, codeLoaded m → ∀ a, frozenDom a = true →
      (m.perm a = some Perm.rx ∨ m.perm a = some Perm.ro) ∧ m.isLazyFree a = false)
    (hctx : ∀ m, codeLoaded m → memPool m frozenDom ⊢ |==> ctx)
    (hbridge :
      ∀ (oracle : envM.Oracle), envM.Valid oracle →
      ∀ (cenv : CallEnv) (envPub : envM.PubState) (loc : Layout) (p : Pub),
        validLayout cenv.sp loc p →
        ∃ (trace : List Effect),
          (needsNoSvc = true → noSvcEffects trace) ∧
          ∀ (s : Sec p) (s0 : State) (h_pre : Specs.Dsl.Heap),
            CtEntryOk (.armFeatDit .callerEnabled) codeLoaded entry_pc WellFormedEntry cenv s0 →
            envM.pubState s0 = envPub →
            (spec.pre (loc, ⟨p, s⟩) s0).holds h_pre →
            h_pre.Matches s0.mem →
            ∃ (cap : Nat) (dqDit : Dfrac) (callSpec : AtomSep.ABI.V2.CallSpec),
              (dqDit = .full ∨ dqDit = .discarded) ∧
              callSpec.sig.flavor = abiFlavorOfX18Policy abi.x18 ∧
              callSpec.sig.stackNeed ≤ cap ∧
              ((ctx ∗ ctUnboundedCtx) ⊢ FnSpecEffAt (fun _ _ => False) entry_pc
                (CallSpec.withCt callSpec [] trace dqDit true)) ∧
              (∀ pc0, Effect.pc pc0 ∈ trace →
                isRxWord s0.mem pc0 = true ∧
                ∀ inst, fetchMemStatic s0.mem pc0 = some inst →
                  isStxrInstr inst = false ∧ isFpsrWriteInstr inst = false) ∧
              (∀ rb', SepNoStop (callSpec.post (callSpec.sig.readArgs (MachineRegs.ofState s0))
                (callSpec.sig.readRets rb'))) ∧
              GroundHoldsExactBupd (toGroundHeap h_pre)
                (StackBelow s0.sp cap ∗ callSpec.pre (callSpec.sig.readArgs (MachineRegs.ofState s0))) ∧
              (∀ (sf : State) (h_post : GroundHeap),
                sf.pc = s0.readReg64 Reg.lr →
                sf.status = .Running →
                sf.dit = true →
                sf.exclFails = s0.exclFails →
                Specs.Dsl.CallingConventionPreserved s0 sf →
                abi.x18.Preserved s0 sf →
                GroundHoldsAt sf h_post
                  (StackBelow s0.sp cap ∗
                    callSpec.post (callSpec.sig.readArgs (MachineRegs.ofState s0))
                      (callSpec.sig.readRets (MachineRegs.ofState sf))) →
                ∃ h_dsl : Specs.Dsl.Heap,
                  (toGroundHeap h_dsl).Sub h_post ∧
                  (spec.post (loc, ⟨p, s⟩) s0 sf).holds h_dsl)) :
    subroutine_ct_with (.armFeatDit .callerEnabled) envM abi codeLoaded entry_pc
      validLayout spec WellFormedEntry := by
  refine subroutine_ct_with_of_reachesEff_dit .callerEnabled envM href abi codeLoaded entry_pc
    validLayout spec (fun _ h => h) hfrozen hctx ?_
  intro oracle horacle cenv envPub loc p hvl
  obtain ⟨trace, hns, hsec⟩ := hbridge oracle horacle cenv envPub loc p hvl
  refine ⟨trace, true, fun _ => rfl, (fun h _ => by cases h), hns, ?_⟩
  intro s s0 h_pre hentry hpub hpre_dsl hm_pre
  obtain ⟨cap, dqDit, callSpec, hdq, hflav, hcap, hfn, hnoStxr, hns_post, hexact, hpost_ex⟩ :=
    hsec s s0 h_pre hentry hpub hpre_dsl hm_pre
  have hdit1 : s0.dit = true := hentry.2.2.1.1
  have hsp16 : (MachineRegs.ofState s0).sp.toNat % 16 = 0 := by
    have hsp := hentry.1.2.2.1
    simp only [CpuState.spAligned, beq_iff_eq] at hsp
    have h4 : (s0.sp &&& 15#64).toNat = s0.sp.toNat % 16 := by
      have : (15#64 : BitVec 64) = BitVec.ofNat 64 (2 ^ 4 - 1) := rfl
      rw [BitVec.toNat_and]
      change s0.sp.toNat &&& 15 = s0.sp.toNat % 16
      exact Nat.and_two_pow_sub_one_eq_mod s0.sp.toNat 4
    have h0 : (s0.sp &&& 15#64).toNat = 0 := by rw [hsp]; rfl
    change s0.sp.toNat % 16 = 0
    omega
  refine ⟨dqDit, hdq, hnoStxr,
    StackBelow s0.sp cap ∗ callSpec.pre (callSpec.sig.readArgs (MachineRegs.ofState s0)),
    fun _ rb' => StackBelow s0.sp cap ∗
      callSpec.post (callSpec.sig.readArgs (MachineRegs.ofState s0)) (callSpec.sig.readRets rb'),
    fun _ rb' => @sepNoStop_sepConj _ _ (sepNoStop_stackBelow _ _) (hns_post rb'),
    hexact, ?_, hpost_ex⟩
  have helim := fnSpecEffAt_elim (onExit := fun _ _ => False) (entry := entry_pc)
    (spec := CallSpec.withCt callSpec [] trace dqDit true) (MachineRegs.ofState s0) cap hsp16 hcap
  have hfr := ReachesEff.frame ctUnboundedCtx helim
  refine ReachesEff.conseq ?_ hfr (fun pc' => ?_)
  · rw [hdit1]
    dsimp only [CallSpec.withCt]
    have hdup : ctUnboundedCtx ⊢ (ctUnboundedCtx ∗ ctUnboundedCtx) :=
      (pers_dup ctUnboundedCtx) ▸ Entails.refl _
    have hpre_rw :
        (ctx ∗ regsOwn (MachineRegs.ofState s0) ∗
          (StackBelow s0.sp cap ∗ callSpec.pre (callSpec.sig.readArgs (MachineRegs.ofState s0))) ∗
          (ctUnboundedCtx ∗ ctTraceOwn [] ∗ ditOwn dqDit true)) ⊢
        (ctUnboundedCtx ∗
          (ctx ∗ regsOwn (MachineRegs.ofState s0) ∗ StackBelow (MachineRegs.ofState s0).sp cap ∗
            (callSpec.pre (callSpec.sig.readArgs (MachineRegs.ofState s0)) ∗
              ctTraceOwn [] ∗ ditOwn dqDit true))) := by
      sep_perm
    refine Entails.trans hpre_rw (Entails.trans (sepConj_mono hdup (Entails.refl _)) ?_)
    have hpre_rw2 :
        ((ctUnboundedCtx ∗ ctUnboundedCtx) ∗
          (ctx ∗ regsOwn (MachineRegs.ofState s0) ∗ StackBelow (MachineRegs.ofState s0).sp cap ∗
            (callSpec.pre (callSpec.sig.readArgs (MachineRegs.ofState s0)) ∗
              ctTraceOwn [] ∗ ditOwn dqDit true))) ⊢
        (((ctx ∗ ctUnboundedCtx) ∗ regsOwn (MachineRegs.ofState s0) ∗ StackBelow (MachineRegs.ofState s0).sp cap ∗
          (callSpec.pre (callSpec.sig.readArgs (MachineRegs.ofState s0)) ∗
            ctTraceOwn [] ∗ ditOwn dqDit true)) ∗ ctUnboundedCtx) := by
      sep_perm
    exact Entails.trans hpre_rw2 (sepConj_mono (sepConj_mono hfn (Entails.refl _)) (Entails.refl _))
  · dsimp only [CallSpec.withCt]
    rw [List.nil_append]
    rw [sepExists_sepConj_right, sepExists_sepConj_left]
    refine sepExists_elim fun rb' => ?_
    refine Entails.trans ?_ (sepExists_intro _ rb')
    have hrw :
        ((⌜pc' = (MachineRegs.ofState s0).x30⌝ ∗
          ⌜CalleeSavedPreservedFor callSpec.sig.flavor (MachineRegs.ofState s0) rb'⌝ ∗
          regsOwn rb' ∗ StackBelow (MachineRegs.ofState s0).sp cap ∗
          (callSpec.post (callSpec.sig.readArgs (MachineRegs.ofState s0)) (callSpec.sig.readRets rb') ∗
            ctTraceOwn trace ∗ ditOwn dqDit true)) ∗ ctUnboundedCtx) ⊢
        ((⌜pc' = (MachineRegs.ofState s0).x30⌝ ∗
          ⌜CalleeSavedPreservedFor callSpec.sig.flavor (MachineRegs.ofState s0) rb'⌝) ∗
          regsOwn rb' ∗ (StackBelow s0.sp cap ∗
            callSpec.post (callSpec.sig.readArgs (MachineRegs.ofState s0)) (callSpec.sig.readRets rb')) ∗
          (ctUnboundedCtx ∗ ctTraceOwn trace ∗ ditOwn dqDit true)) := by
      sep_perm
    refine Entails.trans hrw (sepConj_mono ?_ (Entails.refl _))
    rw [pure_sepConj_pure]
    refine pure_elim fun ⟨hpc', hcsf⟩ => pure_intro ?_
    refine ⟨hpc', ?_, ?_⟩
    · cases hx : abi.x18 <;> rw [hflav, hx] at hcsf
      · exact hcsf
      · exact hcsf.1
    · intro hx; rw [hflav, hx] at hcsf; exact hcsf.2

/-- Turnkey `ElfLib.uniqueSubroutineCt` wrapper combining fast unique `.symtab` lookup
    (`findUniqueSymAddr_of_fastCheckUniqueSym`) and fast `Perm.rx` segment check
    (`entryInRx_of_fastHasRxSegment`). -/
theorem elfLib_uniqueSubroutineCt_of_fastCheck {Layout Pub : Type} {Sec : Pub → Type}
    {lib : Specs.Dsl.ElfLib} {img : ElfImage}
    {model : LeakageModel} {envM : EnvModel}
    {target : List (BitVec 8)} {entry : BitVec 64} {segStart segLen : Nat}
    {validLayout : BitVec 64 → Layout → Pub → Prop}
    {spec : Spec (Layout × Sigma Sec)}
    (hparse : ElfImage.parse lib.bytes = .ok img)
    (hsym : fastCheckUniqueSym lib.bytes target entry = true)
    (hrx : fastHasRxSegment lib.bytes segStart segLen = true)
    (halign : (entry &&& 3#64) = 0#64)
    (hlo : segStart ≤ entry.toNat)
    (hhi : entry.toNat + 4 ≤ segStart + segLen)
    (hct : subroutine_ct model envM (ElfCodeLoaded img) entry validLayout spec) :
    lib.uniqueSubroutineCt model envM
      (String.ofList (target.map (fun b => Char.ofNat b.toNat))) validLayout spec :=
  ⟨img, entry, hparse, findUniqueSymAddr_of_fastCheckUniqueSym hparse hsym,
    entryInRx_of_fastHasRxSegment hparse hrx halign hlo hhi, hct⟩

/-- Turnkey `ElfLib.computesCt` wrapper combining fast unique `.symtab` lookup and fast `Perm.rx`
    segment check. -/
theorem elfLib_computesCt_of_fastCheck {Layout Pub : Type} {Sec Out : Pub → Type}
    {lib : Specs.Dsl.ElfLib} {img : ElfImage}
    {model : LeakageModel} {envM : EnvModel} {abi : AbiPolicy}
    {target : List (BitVec 8)} {entry : BitVec 64} {segStart segLen : Nat}
    {f : (p : Pub) → Sec p → Out p} {enc : FnEncoding Layout Pub Sec Out}
    (hparse : ElfImage.parse lib.bytes = .ok img)
    (hsym : fastCheckUniqueSym lib.bytes target entry = true)
    (hrx : fastHasRxSegment lib.bytes segStart segLen = true)
    (halign : (entry &&& 3#64) = 0#64)
    (hlo : segStart ≤ entry.toNat)
    (hhi : entry.toNat + 4 ≤ segStart + segLen)
    (hct : ComputesCT model envM (ElfCodeLoaded img) entry f enc abi) :
    lib.computesCt model envM
      (String.ofList (target.map (fun b => Char.ofNat b.toNat))) f enc abi :=
  ⟨img, entry, hparse, findUniqueSymAddr_of_fastCheckUniqueSym hparse hsym,
    entryInRx_of_fastHasRxSegment hparse hrx halign hlo hhi, hct⟩

/-- Turnkey `ElfLib.rustComputesCt` wrapper combining fast unique Rust v0 `.symtab` lookup
    (`findRustSymAddr_of_fastCheckRustSym`) and fast `Perm.rx` segment check. -/
theorem elfLib_rustComputesCt_of_fastCheck {Layout Pub : Type} {Sec Out : Pub → Type}
    {lib : Specs.Dsl.ElfLib} {img : ElfImage}
    {model : LeakageModel} {envM : EnvModel} {abi : AbiPolicy}
    {rustPath : String} {entry : BitVec 64} {segStart segLen : Nat}
    {f : (p : Pub) → Sec p → Out p} {enc : FnEncoding Layout Pub Sec Out}
    (hparse : ElfImage.parse lib.bytes = .ok img)
    (hsym : fastCheckRustSym lib.bytes rustPath entry = true)
    (hrx : fastHasRxSegment lib.bytes segStart segLen = true)
    (halign : (entry &&& 3#64) = 0#64)
    (hlo : segStart ≤ entry.toNat)
    (hhi : entry.toNat + 4 ≤ segStart + segLen)
    (hct : ComputesCT model envM (ElfCodeLoaded img) entry f enc abi) :
    lib.rustComputesCt model envM rustPath f enc abi :=
  ⟨img, entry, hparse, findRustSymAddr_of_fastCheckRustSym hparse hsym,
    entryInRx_of_fastHasRxSegment hparse hrx halign hlo hhi, hct⟩

/-! ## 4. Reusable `FnEncoding.TotalOnSecrets` Automation -/

/-- Overwrite **only** the `BitVec 8` payload of existing `Perm.rw` cells in
    `[addr, addr + bs.length)`, preserving every cell's `Perm` and `LinuxVmMeta` (`lazyFree`,
    `anon`) — and therefore `LinuxVmPub.ofState`, `UserVaMapped`, `ElfCodeLoaded`, and
    `CodeBytesLoaded` — identically. -/
@[expose] def patchRwBytesOnly (m : Memory) (addr : BitVec 64) (bs : List (BitVec 8)) : Memory where
  cells := fun a =>
    if h : (a - addr).toNat < bs.length then
      match m.cells a with
      | some (some (p, v), b) =>
        if p == Perm.rw then some (some (p, v), bs[(a - addr).toNat]'h)
        else some (some (p, v), b)
      | c => c
    else m.cells a

/-- Apply a list of metadata-preserving `patchRwBytesOnly` updates left-to-right. -/
@[expose] def patchRwBytesOnlyList (m : Memory) : List (BitVec 64 × List (BitVec 8)) → Memory
  | [] => m
  | (addr, bs) :: rest => patchRwBytesOnlyList (patchRwBytesOnly m addr bs) rest

/-- `patchRwBytesOnly` leaves cells outside `[addr, addr + bs.length)` completely unchanged. -/
theorem patchRwBytesOnly_other {m : Memory} {addr a : BitVec 64} {bs : List (BitVec 8)}
    (hout : ¬ ((a - addr).toNat < bs.length)) :
    (patchRwBytesOnly m addr bs).cells a = m.cells a := by
  dsimp only [patchRwBytesOnly]; simp only [hout, ↓reduceDIte]

/-- `patchRwBytesOnly` preserves every cell's permission `Mem.perm`. -/
theorem patchRwBytesOnly_perm (m : Memory) (addr : BitVec 64) (bs : List (BitVec 8)) (a : BitVec 64) :
    (patchRwBytesOnly m addr bs).perm a = m.perm a := by
  dsimp only [Mem.perm, patchRwBytesOnly]
  by_cases hlt : (a - addr).toNat < bs.length
  · simp only [hlt, ↓reduceDIte]
    cases h : m.cells a with
    | none => rfl
    | some cell =>
      rcases cell with ⟨pv, b⟩
      cases pv with
      | none => rfl
      | some pv =>
        rcases pv with ⟨p, v⟩
        cases hp : (p == Perm.rw) <;> simp [hp]
  · simp only [hlt, ↓reduceDIte]

/-- `patchRwBytesOnly` preserves every cell's anonymous-mapping metadata `Mem.isAnon`. -/
theorem patchRwBytesOnly_isAnon (m : Memory) (addr : BitVec 64) (bs : List (BitVec 8)) (a : BitVec 64) :
    (patchRwBytesOnly m addr bs).isAnon a = m.isAnon a := by
  dsimp only [Mem.isAnon, patchRwBytesOnly]
  by_cases hlt : (a - addr).toNat < bs.length
  · simp only [hlt, ↓reduceDIte]
    cases h : m.cells a with
    | none => rfl
    | some cell =>
      rcases cell with ⟨pv, b⟩
      cases pv with
      | none => rfl
      | some pv =>
        rcases pv with ⟨p, v⟩
        cases hp : (p == Perm.rw) <;> simp [hp]
  · simp only [hlt, ↓reduceDIte]

/-- `patchRwBytesOnly` preserves every cell's lazy-free metadata `Mem.isLazyFree`. -/
theorem patchRwBytesOnly_isLazyFree (m : Memory) (addr : BitVec 64) (bs : List (BitVec 8)) (a : BitVec 64) :
    (patchRwBytesOnly m addr bs).isLazyFree a = m.isLazyFree a := by
  dsimp only [Mem.isLazyFree, patchRwBytesOnly]
  by_cases hlt : (a - addr).toNat < bs.length
  · simp only [hlt, ↓reduceDIte]
    cases h : m.cells a with
    | none => rfl
    | some cell =>
      rcases cell with ⟨pv, b⟩
      cases pv with
      | none => rfl
      | some pv =>
        rcases pv with ⟨p, v⟩
        cases hp : (p == Perm.rw) <;> simp [hp]
  · simp only [hlt, ↓reduceDIte]

/-- `patchRwBytesOnly` preserves every cell's `Mem.metaReadable` bit. -/
theorem patchRwBytesOnly_metaReadable (m : Memory) (addr : BitVec 64) (bs : List (BitVec 8)) (a : BitVec 64) :
    (patchRwBytesOnly m addr bs).metaReadable a = m.metaReadable a := by
  dsimp only [Mem.metaReadable, patchRwBytesOnly]
  by_cases hlt : (a - addr).toNat < bs.length
  · simp only [hlt, ↓reduceDIte]
    cases h : m.cells a with
    | none => rfl
    | some cell =>
      rcases cell with ⟨pv, b⟩
      cases pv with
      | none => rfl
      | some pv =>
        rcases pv with ⟨p, v⟩
        cases hp : (p == Perm.rw) <;> simp [hp]
  · simp only [hlt, ↓reduceDIte]

/-- `patchRwBytesOnly` leaves every non-`Perm.rw` cell completely untouched. -/
theorem patchRwBytesOnly_cells_nonRw {m : Memory} {addr a : BitVec 64} {bs : List (BitVec 8)}
    (hne : m.perm a ≠ some Perm.rw) :
    (patchRwBytesOnly m addr bs).cells a = m.cells a := by
  dsimp only [patchRwBytesOnly]
  by_cases hlt : (a - addr).toNat < bs.length
  · simp only [hlt, ↓reduceDIte]
    cases h : m.cells a with
    | none => rfl
    | some cell =>
      rcases cell with ⟨pv, b⟩
      cases pv with
      | none => rfl
      | some pv =>
        rcases pv with ⟨p, v⟩
        have hbeq : (p == Perm.rw) = false := by
          cases hb : (p == Perm.rw)
          · rfl
          · have hp : p = Perm.rw := beq_iff_eq.mp hb
            subst hp; exact absurd (by simp [Mem.perm, h]) hne
        simp [hbeq]
  · simp only [hlt, ↓reduceDIte]

/-- `patchRwBytesOnly` preserves `LinuxVmPub.ofState` identically. -/
theorem patchRwBytesOnly_linuxVmPub (s : State) (addr : BitVec 64) (bs : List (BitVec 8)) :
    LinuxVmPub.ofState { s with mem := patchRwBytesOnly s.mem addr bs } = LinuxVmPub.ofState s := by
  dsimp only [LinuxVmPub.ofState]
  congr 1
  · funext a; exact patchRwBytesOnly_perm s.mem addr bs a
  · funext a; exact patchRwBytesOnly_isAnon s.mem addr bs a
  · funext a; exact patchRwBytesOnly_isLazyFree s.mem addr bs a

/-- `patchRwBytesOnly` preserves `Specs.Dsl.ElfCodeLoaded` (since `rx`/`ro` cells are non-`rw`). -/
theorem patchRwBytesOnly_elfCodeLoaded {img : ElfImage} {m : Memory}
    {addr : BitVec 64} {bs : List (BitVec 8)}
    (hcode : Specs.Dsl.ElfCodeLoaded img m) :
    Specs.Dsl.ElfCodeLoaded img (patchRwBytesOnly m addr bs) := by
  intro reg hreg hrxro i hi
  have hc := hcode reg hreg hrxro i hi
  have hne : m.perm (reg.start + BitVec.ofNat 64 i) ≠ some Perm.rw := by
    rw [hc.1]; rcases hrxro with h | h <;> rw [h] <;> decide
  have hcell := patchRwBytesOnly_cells_nonRw (addr := addr) (bs := bs) hne
  exact ⟨by simp only [Mem.perm, hcell]; exact hc.1,
    by simp only [Mem.isLazyFree, hcell]; exact hc.2.1,
    by simp only [Mem.read8, hcell]; exact hc.2.2⟩

/-- `patchRwBytesOnly` preserves `Specs.Dsl.CodeBytesLoaded` (since `rx` cells are non-`rw`). -/
theorem patchRwBytesOnly_codeBytesLoaded {base : BitVec 64} {code : List (BitVec 8)} {m : Memory}
    {addr : BitVec 64} {bs : List (BitVec 8)}
    (hcode : Specs.Dsl.CodeBytesLoaded base code m) :
    Specs.Dsl.CodeBytesLoaded base code (patchRwBytesOnly m addr bs) := by
  intro i hi
  have hc := hcode i hi
  have hne : m.perm (base + BitVec.ofNat 64 i) ≠ some Perm.rw := by
    rw [hc.1]; decide
  have hcell := patchRwBytesOnly_cells_nonRw (addr := addr) (bs := bs) hne
  exact ⟨by simp only [Mem.perm, hcell]; exact hc.1,
    by simp only [Mem.isLazyFree, hcell]; exact hc.2.1,
    by simp only [Mem.read8, hcell]; exact hc.2.2⟩

/-- Reading at offset `i < bs.length` from `addr` after `patchRwBytesOnly` when the cell was
    already `Perm.rw` and non-`lazyFree` yields `bs[i]`. -/
theorem patchRwBytesOnly_self {m : Memory} {addr : BitVec 64} {bs : List (BitVec 8)}
    (hbound : addr.toNat + bs.length ≤ 2 ^ 64)
    (hrw : ∀ i, i < bs.length →
      m.perm (addr + BitVec.ofNat 64 i) = some Perm.rw ∧
      m.isLazyFree (addr + BitVec.ofNat 64 i) = false) :
    ∀ i (hi : i < bs.length),
      (patchRwBytesOnly m addr bs).perm (addr + BitVec.ofNat 64 i) = some Perm.rw ∧
      (patchRwBytesOnly m addr bs).isLazyFree (addr + BitVec.ofNat 64 i) = false ∧
      (patchRwBytesOnly m addr bs).read8 (addr + BitVec.ofNat 64 i) = bs[i]'hi := by
  intro i hi
  have hsub : ((addr + BitVec.ofNat 64 i) - addr).toNat = i := by
    rw [BitVec.add_comm addr (BitVec.ofNat 64 i), BitVec.add_sub_cancel, BitVec.toNat_ofNat]
    exact Nat.mod_eq_of_lt (by omega)
  have hlt : ((addr + BitVec.ofNat 64 i) - addr).toNat < bs.length := by omega
  obtain ⟨hp, hlf⟩ := hrw i hi
  refine ⟨by rw [patchRwBytesOnly_perm]; exact hp,
    by rw [patchRwBytesOnly_isLazyFree]; exact hlf, ?_⟩
  dsimp only [Mem.read8, patchRwBytesOnly]
  simp only [hlt, ↓reduceDIte]
  cases hc : m.cells (addr + BitVec.ofNat 64 i) with
  | none => simp [Mem.perm, hc] at hp
  | some cell =>
    rcases cell with ⟨pv, b⟩
    cases pv with
    | none => simp [Mem.perm, hc] at hp
    | some pv =>
      rcases pv with ⟨p, v⟩
      simp only [Mem.perm, hc, Option.some.injEq] at hp
      subst hp
      simp [hsub]

/-- Any `Specs.Dsl.Heap` whose value-carrying (`.rw`/`.ro`) entries are disjoint from
    `[addr, addr + bs.length)` continues to match `patchRwBytesOnly m addr bs`. -/
theorem patchRwBytesOnly_matches_of_disjoint {m : Memory} {h : Specs.Dsl.Heap}
    {addr : BitVec 64} {bs : List (BitVec 8)}
    (hm : h.Matches m)
    (hdisj : ∀ a b, (h.phys a = some (.rw b) ∨ h.phys a = some (.ro b)) →
      ¬ ((a - addr).toNat < bs.length)) :
    h.Matches (patchRwBytesOnly m addr bs) := by
  refine ⟨fun a c hc => ?_, hm.2⟩
  have h1 := hm.1 a c hc
  cases c with
  | rw b =>
    have hcell := patchRwBytesOnly_other (m := m) (addr := addr) (bs := bs) (hdisj a b (Or.inl hc))
    exact ⟨by simp only [Mem.read8, hcell]; exact h1.1,
      by simp only [Mem.perm, hcell]; exact h1.2.1,
      by simp only [Mem.metaReadable, hcell]; exact h1.2.2⟩
  | ro b =>
    have hcell := patchRwBytesOnly_other (m := m) (addr := addr) (bs := bs) (hdisj a b (Or.inr hc))
    exact ⟨by simp only [Mem.read8, hcell]; exact h1.1,
      by simp only [Mem.perm, hcell]; exact h1.2.1,
      by simp only [Mem.metaReadable, hcell]; exact h1.2.2⟩
  | protNone =>
    exact ⟨by rw [patchRwBytesOnly_perm]; exact h1.1,
      by rw [patchRwBytesOnly_metaReadable]; exact h1.2⟩
  | lazy =>
    rw [patchRwBytesOnly_perm]; exact h1

/-- `patchRwBytesOnlyList` preserves every cell's permission `Mem.perm`. -/
theorem patchRwBytesOnlyList_perm (m : Memory) (patches : List (BitVec 64 × List (BitVec 8)))
    (a : BitVec 64) : (patchRwBytesOnlyList m patches).perm a = m.perm a := by
  induction patches generalizing m with
  | nil => rfl
  | cons p rest ih =>
    rcases p with ⟨addr, bs⟩
    rw [patchRwBytesOnlyList, ih, patchRwBytesOnly_perm]

/-- `patchRwBytesOnlyList` preserves every cell's anonymous-mapping metadata `Mem.isAnon`. -/
theorem patchRwBytesOnlyList_isAnon (m : Memory) (patches : List (BitVec 64 × List (BitVec 8)))
    (a : BitVec 64) : (patchRwBytesOnlyList m patches).isAnon a = m.isAnon a := by
  induction patches generalizing m with
  | nil => rfl
  | cons p rest ih =>
    rcases p with ⟨addr, bs⟩
    rw [patchRwBytesOnlyList, ih, patchRwBytesOnly_isAnon]

/-- `patchRwBytesOnlyList` preserves every cell's lazy-free metadata `Mem.isLazyFree`. -/
theorem patchRwBytesOnlyList_isLazyFree (m : Memory) (patches : List (BitVec 64 × List (BitVec 8)))
    (a : BitVec 64) : (patchRwBytesOnlyList m patches).isLazyFree a = m.isLazyFree a := by
  induction patches generalizing m with
  | nil => rfl
  | cons p rest ih =>
    rcases p with ⟨addr, bs⟩
    rw [patchRwBytesOnlyList, ih, patchRwBytesOnly_isLazyFree]

/-- `patchRwBytesOnlyList` preserves `LinuxVmPub.ofState` identically. -/
theorem patchRwBytesOnlyList_linuxVmPub (s : State) (patches : List (BitVec 64 × List (BitVec 8))) :
    LinuxVmPub.ofState { s with mem := patchRwBytesOnlyList s.mem patches } = LinuxVmPub.ofState s := by
  dsimp only [LinuxVmPub.ofState]
  congr 1
  · funext a; exact patchRwBytesOnlyList_perm s.mem patches a
  · funext a; exact patchRwBytesOnlyList_isAnon s.mem patches a
  · funext a; exact patchRwBytesOnlyList_isLazyFree s.mem patches a

/-- `patchRwBytesOnlyList` preserves `Specs.Dsl.UserVaMapped`. -/
theorem patchRwBytesOnlyList_userVaMapped {m : Memory}
    {patches : List (BitVec 64 × List (BitVec 8))}
    (hm : Specs.Dsl.UserVaMapped m) :
    Specs.Dsl.UserVaMapped (patchRwBytesOnlyList m patches) := by
  intro a hmap
  rw [patchRwBytesOnlyList_perm] at hmap
  exact hm a hmap

/-- `patchRwBytesOnlyList` preserves `Specs.Dsl.ElfCodeLoaded`. -/
theorem patchRwBytesOnlyList_elfCodeLoaded {img : ElfImage} {m : Memory}
    {patches : List (BitVec 64 × List (BitVec 8))}
    (hcode : Specs.Dsl.ElfCodeLoaded img m) :
    Specs.Dsl.ElfCodeLoaded img (patchRwBytesOnlyList m patches) := by
  induction patches generalizing m with
  | nil => exact hcode
  | cons p rest ih =>
    rcases p with ⟨addr, bs⟩
    exact ih (patchRwBytesOnly_elfCodeLoaded hcode)

/-- `patchRwBytesOnlyList` preserves `Specs.Dsl.CodeBytesLoaded`. -/
theorem patchRwBytesOnlyList_codeBytesLoaded {base : BitVec 64} {code : List (BitVec 8)}
    {m : Memory} {patches : List (BitVec 64 × List (BitVec 8))}
    (hcode : Specs.Dsl.CodeBytesLoaded base code m) :
    Specs.Dsl.CodeBytesLoaded base code (patchRwBytesOnlyList m patches) := by
  induction patches generalizing m with
  | nil => exact hcode
  | cons p rest ih =>
    rcases p with ⟨addr, bs⟩
    exact ih (patchRwBytesOnly_codeBytesLoaded hcode)

/-- Upper bound on the number of `size`-byte slots starting at `MMAP_MIN_ADDR` that can intersect
    the finite list of `[lo, hi)` byte intervals `ranges`. -/
@[expose] def blockedSlots (size : Nat) : List (Nat × Nat) → Nat
  | [] => 0
  | r :: rest => ((r.2 - r.1) / size + 2) + blockedSlots size rest

/-- True when slot `k` (`[MMAP_MIN_ADDR + k * size, MMAP_MIN_ADDR + (k + 1) * size)`) overlaps
    interval `[r.1, r.2)`. -/
@[expose] def slotHit (size : Nat) (r : Nat × Nat) (k : Nat) : Bool :=
  decide (AsmCore.MMAP_MIN_ADDR + k * size < r.2 ∧ r.1 < AsmCore.MMAP_MIN_ADDR + (k + 1) * size)

private theorem filter_interval_range_le (a b : Nat) :
    ∀ n, ((List.range n).filter (fun k => decide (a ≤ k ∧ k < b))).length ≤ min n b - a
  | 0 => by simp
  | n + 1 => by
    rw [List.range_succ, List.filter_append, List.length_append]
    have ih := filter_interval_range_le a b n
    by_cases h : a ≤ n ∧ n < b
    · have h1 : ([n].filter (fun k => decide (a ≤ k ∧ k < b))).length = 1 := by
        simp [h]
      rw [h1]; omega
    · have h0 : ([n].filter (fun k => decide (a ≤ k ∧ k < b))).length = 0 := by
        simp [h]
      rw [h0]; omega

private theorem filter_mono_length {α : Type} (p q : α → Bool) (h : ∀ x, p x = true → q x = true) :
    ∀ l : List α, (l.filter p).length ≤ (l.filter q).length
  | [] => Nat.le_refl 0
  | x :: xs => by
    have ih := filter_mono_length p q h xs
    cases hp : p x with
    | false =>
      simp only [List.filter_cons, hp]
      cases q x <;> simp <;> omega
    | true =>
      have hq := h x hp
      simp [hp, hq]; omega

private theorem filter_or_length_le {α : Type} (p q : α → Bool) :
    ∀ l : List α, (l.filter (fun x => p x || q x)).length ≤ (l.filter p).length + (l.filter q).length
  | [] => Nat.le_refl 0
  | x :: xs => by
    have ih := filter_or_length_le p q xs
    cases hp : p x <;> cases hq : q x <;> simp [hp, hq] <;> omega

private theorem filter_not_length_add {α : Type} (p : α → Bool) :
    ∀ l : List α, (l.filter p).length + (l.filter (fun x => !p x)).length = l.length
  | [] => rfl
  | x :: xs => by
    have ih := filter_not_length_add p xs
    cases hp : p x <;> simp [hp] <;> omega

private theorem slotHit_in_interval {size : Nat} (hpos : 0 < size) (r : Nat × Nat) (k : Nat)
    (hhit : slotHit size r k = true) :
    let kLo := (r.1 - AsmCore.MMAP_MIN_ADDR) / size
    kLo ≤ k ∧ k < kLo + ((r.2 - r.1) / size + 2) := by
  simp only [slotHit, decide_eq_true_eq] at hhit
  rcases hhit with ⟨h1, h2⟩
  intro kLo
  have hlo : (r.1 - AsmCore.MMAP_MIN_ADDR) / size ≤ k := by
    by_cases hge : AsmCore.MMAP_MIN_ADDR ≤ r.1
    · have hlt : r.1 - AsmCore.MMAP_MIN_ADDR < (k + 1) * size := by omega
      have hdiv : (r.1 - AsmCore.MMAP_MIN_ADDR) / size < k + 1 :=
        (Nat.div_lt_iff_lt_mul hpos).mpr hlt
      omega
    · have hz : r.1 - AsmCore.MMAP_MIN_ADDR = 0 := by omega
      rw [hz, Nat.zero_div]; exact Nat.zero_le k
  have hhi : k < (r.1 - AsmCore.MMAP_MIN_ADDR) / size + ((r.2 - r.1) / size + 2) := by
    apply Nat.lt_of_not_le
    intro hk_ge
    have hmul_ge : ((r.1 - AsmCore.MMAP_MIN_ADDR) / size + 1) * size +
        ((r.2 - r.1) / size + 1) * size ≤ k * size := by
      have hsum : ((r.1 - AsmCore.MMAP_MIN_ADDR) / size + 1) + ((r.2 - r.1) / size + 1) ≤ k := by omega
      calc ((r.1 - AsmCore.MMAP_MIN_ADDR) / size + 1) * size + ((r.2 - r.1) / size + 1) * size
          = (((r.1 - AsmCore.MMAP_MIN_ADDR) / size + 1) + ((r.2 - r.1) / size + 1)) * size :=
            (Nat.add_mul _ _ _).symm
        _ ≤ k * size := Nat.mul_le_mul_right size hsum
    have hrem1 : r.1 - AsmCore.MMAP_MIN_ADDR < ((r.1 - AsmCore.MMAP_MIN_ADDR) / size + 1) * size := by
      have hmod := Nat.mod_lt (r.1 - AsmCore.MMAP_MIN_ADDR) hpos
      have hdm := Nat.div_add_mod (r.1 - AsmCore.MMAP_MIN_ADDR) size
      rw [Nat.add_mul, Nat.one_mul, Nat.mul_comm size] at *
      omega
    have hrem2 : r.2 - r.1 < ((r.2 - r.1) / size + 1) * size := by
      have hmod := Nat.mod_lt (r.2 - r.1) hpos
      have hdm := Nat.div_add_mod (r.2 - r.1) size
      rw [Nat.add_mul, Nat.one_mul, Nat.mul_comm size] at *
      omega
    omega
  exact ⟨hlo, hhi⟩

private theorem filter_slotHit_any_le {size : Nat} (hpos : 0 < size) (n : Nat) :
    ∀ (ranges : List (Nat × Nat)),
      ((List.range n).filter (fun k => ranges.any (fun r => slotHit size r k))).length ≤
        blockedSlots size ranges
  | [] => by simp [blockedSlots]
  | r :: rest => by
    have h1 : ((List.range n).filter (fun k => slotHit size r k)).length ≤ (r.2 - r.1) / size + 2 := by
      let kLo := (r.1 - AsmCore.MMAP_MIN_ADDR) / size
      have hmono := filter_mono_length (fun k => slotHit size r k)
        (fun k => decide (kLo ≤ k ∧ k < kLo + ((r.2 - r.1) / size + 2)))
        (fun k hk => decide_eq_true (slotHit_in_interval hpos r k hk)) (List.range n)
      have hlen := filter_interval_range_le kLo (kLo + ((r.2 - r.1) / size + 2)) n
      have hmin : min n (kLo + ((r.2 - r.1) / size + 2)) - kLo ≤ (r.2 - r.1) / size + 2 := by
        calc min n (kLo + ((r.2 - r.1) / size + 2)) - kLo
            ≤ (kLo + ((r.2 - r.1) / size + 2)) - kLo := Nat.sub_le_sub_right (Nat.min_le_right _ _) kLo
          _ = (r.2 - r.1) / size + 2 := Nat.add_sub_cancel_left _ _
      exact Nat.le_trans hmono (Nat.le_trans hlen hmin)
    have h2 := filter_slotHit_any_le hpos n rest
    have hor := filter_or_length_le (fun k => slotHit size r k)
      (fun k => rest.any (fun q => slotHit size q k)) (List.range n)
    have heq : (fun k => (r :: rest).any (fun q => slotHit size q k)) =
        (fun k => slotHit size r k || rest.any (fun q => slotHit size q k)) := by
      funext k; rfl
    rw [heq]
    unfold blockedSlots
    omega

/-- Finite pigeonhole lemma: whenever `[MMAP_MIN_ADDR, vaLimit)` has room for
    `blockedSlots size ranges + 1` disjoint `size`-byte slots, there exists a `PAGE_SIZE`-aligned
    base address `base` with `[base, base + size) ⊆ [MMAP_MIN_ADDR, vaLimit)` completely disjoint
    from every forbidden interval `[lo, hi) ∈ ranges`. -/
theorem exists_aligned_slot_avoiding_ranges {vaLimit size : Nat}
    (ranges : List (Nat × Nat))
    (hpos : 0 < size) (halign : size % AsmCore.PAGE_SIZE = 0)
    (hva64 : vaLimit ≤ 2 ^ 64)
    (hroom : AsmCore.MMAP_MIN_ADDR + (blockedSlots size ranges + 1) * size ≤ vaLimit) :
    ∃ base : BitVec 64,
      AsmCore.MMAP_MIN_ADDR ≤ base.toNat ∧
      base.toNat % AsmCore.PAGE_SIZE = 0 ∧
      base.toNat + size ≤ vaLimit ∧
      ∀ r ∈ ranges, base.toNat + size ≤ r.1 ∨ r.2 ≤ base.toNat := by
  let n := blockedSlots size ranges + 1
  have hhit_le := filter_slotHit_any_le hpos n ranges
  have hsum := filter_not_length_add (fun k => ranges.any (fun r => slotHit size r k)) (List.range n)
  rw [List.length_range] at hsum
  have hfree_pos : 0 < ((List.range n).filter (fun k => !ranges.any (fun r => slotHit size r k))).length := by
    omega
  cases hf : (List.range n).filter (fun k => !ranges.any (fun r => slotHit size r k)) with
  | nil => rw [hf] at hfree_pos; cases hfree_pos
  | cons k ks =>
    have hmem : k ∈ (List.range n).filter (fun k => !ranges.any (fun r => slotHit size r k)) := by
      rw [hf]; exact List.mem_cons_self ..
    rw [List.mem_filter, List.mem_range] at hmem
    obtain ⟨hk_lt, hnot_any⟩ := hmem
    have hbase_lt : AsmCore.MMAP_MIN_ADDR + k * size + size ≤ vaLimit := by
      have hmul : (k + 1) * size ≤ n * size := Nat.mul_le_mul_right size hk_lt
      rw [Nat.add_mul, Nat.one_mul] at hmul
      have hn : n * size = (blockedSlots size ranges + 1) * size := rfl
      omega
    let base : BitVec 64 := BitVec.ofNat 64 (AsmCore.MMAP_MIN_ADDR + k * size)
    have hbase_nat : base.toNat = AsmCore.MMAP_MIN_ADDR + k * size := by
      dsimp only [base]; rw [BitVec.toNat_ofNat]; exact Nat.mod_eq_of_lt (by omega)
    refine ⟨base, by omega, ?_, by omega, ?_⟩
    · rw [hbase_nat]
      have hmin_mod : AsmCore.MMAP_MIN_ADDR % AsmCore.PAGE_SIZE = 0 := by decide
      rw [Nat.add_mod, hmin_mod, Nat.mul_mod, halign, Nat.mul_zero, Nat.zero_mod, Nat.add_zero]
      rfl
    · intro r hr
      have hfalse : slotHit size r k = false := by
        cases hsh : slotHit size r k with
        | false => rfl
        | true =>
          have hany : ranges.any (fun q => slotHit size q k) = true :=
            List.any_eq_true.mpr ⟨r, hr, hsh⟩
          simp [hany] at hnot_any
      simp only [slotHit, decide_eq_false_iff_not] at hfalse
      rw [hbase_nat]
      rw [Nat.add_mul, Nat.one_mul] at hfalse
      by_cases h1 : AsmCore.MMAP_MIN_ADDR + k * size < r.2
      · exact Or.inl (by omega)
      · exact Or.inr (by omega)

/-- Pigeonhole `ValidMmapAddr` witness: whenever `m` is unmapped outside the finite list of
    forbidden ranges `ranges` and `[MMAP_MIN_ADDR, vaLimit)` has room for
    `blockedSlots size ranges + 1` slots, there exists a clean `PAGE_SIZE`-aligned `base`
    satisfying `AsmCore.ValidMmapAddr vaLimit m base size` and disjoint from every range in
    `ranges`. -/
theorem exists_validMmapAddr_avoiding_ranges {vaLimit size : Nat} {m : Memory}
    (ranges : List (Nat × Nat))
    (hpos : 0 < size) (halign : size % AsmCore.PAGE_SIZE = 0)
    (hva64 : vaLimit ≤ 2 ^ 64)
    (hroom : AsmCore.MMAP_MIN_ADDR + (blockedSlots size ranges + 1) * size ≤ vaLimit)
    (hunmap : ∀ a : BitVec 64, (∀ r ∈ ranges, a.toNat < r.1 ∨ r.2 ≤ a.toNat) → m.perm a = none) :
    ∃ base : BitVec 64,
      AsmCore.ValidMmapAddr vaLimit m base size ∧
      ∀ r ∈ ranges, base.toNat + size ≤ r.1 ∨ r.2 ≤ base.toNat := by
  obtain ⟨base, hmin, hmod, hhi, hdisj⟩ :=
    exists_aligned_slot_avoiding_ranges ranges hpos halign hva64 hroom
  have hcanMap : m.canMap base size = true := by
    suffices ∀ k off, off + k ≤ size → m.canMap (base + BitVec.ofNat 64 off) k = true by
      simpa using this size 0 (by omega)
    intro k
    induction k with
    | zero => intro _ _; rfl
    | succ k ih =>
      intro off hle
      simp only [Mem.canMap, Mem.allPerm, Bool.and_eq_true]
      have ha_nat : (base + BitVec.ofNat 64 off).toNat = base.toNat + off := by
        rw [BitVec.toNat_add, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)]
      have hnone : m.perm (base + BitVec.ofNat 64 off) = none := by
        refine hunmap (base + BitVec.ofNat 64 off) fun r hr => ?_
        rw [ha_nat]
        rcases hdisj r hr with h1 | h2
        · exact Or.inl (by omega)
        · exact Or.inr (by omega)
      refine ⟨by simp [hnone], ?_⟩
      have hadd : (base + BitVec.ofNat 64 off) + 1#64 = base + BitVec.ofNat 64 (off + 1) := by
        rw [BitVec.add_assoc, ← BitVec.ofNat_add]
      rw [hadd]
      exact ih (off + 1) (by omega)
  exact ⟨base, ⟨hpos, halign, hmin, hmod, hhi, hcanMap⟩, hdisj⟩

private theorem allPerm_of_perm_eq_ct {m₁ m₂ : Memory} (hp : ∀ a, m₁.perm a = m₂.perm a)
    (f : Option Perm → Bool) (addr : BitVec 64) :
    ∀ n, m₁.allPerm f addr n = m₂.allPerm f addr n
  | 0 => rfl
  | n + 1 => by simp only [Mem.allPerm, hp addr, allPerm_of_perm_eq_ct hp f (addr + 1#64) n]

private theorem countPerm_of_perm_eq_ct {m₁ m₂ : Memory} (hp : ∀ a, m₁.perm a = m₂.perm a)
    (f : Option Perm → Bool) (addr : BitVec 64) :
    ∀ n, m₁.countPerm f addr n = m₂.countPerm f addr n
  | 0 => rfl
  | n + 1 => by simp only [Mem.countPerm, hp addr, countPerm_of_perm_eq_ct hp f (addr + 1#64) n]

private theorem countDataRw_of_perm_eq_ct {m₁ m₂ : Memory} (hp : ∀ a, m₁.perm a = m₂.perm a)
    (isStack : BitVec 64 → Bool) (addr : BitVec 64) :
    ∀ n, m₁.countDataRw isStack addr n = m₂.countDataRw isStack addr n
  | 0 => rfl
  | n + 1 => by
      simp only [AsmCore.Mem.countDataRw, hp addr, countDataRw_of_perm_eq_ct hp isStack (addr + 1#64) n]

private theorem validMmapAddr_of_perm_eq_ct {m₁ m₂ : Memory} (hp : ∀ a, m₁.perm a = m₂.perm a)
    (vaLim : Nat) (base : BitVec 64) (size : Nat) :
    AsmCore.ValidMmapAddr vaLim m₁ base size ↔ AsmCore.ValidMmapAddr vaLim m₂ base size := by
  simp only [AsmCore.ValidMmapAddr, Mem.canMap, allPerm_of_perm_eq_ct hp]

private def queryMemCt (q : AllocQuery) : Memory :=
  ⟨fun a => (q.perm a).map fun p => (some (p, { anon := q.isAnon a, lazyFree := false }), 0#8)⟩

private def queryOsCt (q : AllocQuery) : LinuxOsState :=
  { physMemAvail := q.physMemAvail
    rlimits      := q.rlimits
    totalVm      := q.totalVm
    dataVm       := q.dataVm
    isStackByte  := q.isStackByte }

private theorem queryMemCt_perm (q : AllocQuery) (a : BitVec 64) :
    (queryMemCt q).perm a = q.perm a := by
  simp only [queryMemCt, Mem.perm]
  cases q.perm a <;> rfl

private theorem matches_wrap_apply_ret_ct {s : State} (hrun : s.status = .Running)
    (m : Memory) (os : LinuxOsState) (v : BitVec 64) :
    (AllocOutcome.ret v).Matches (wrapSvcState s (applySyscallResult s (.retVal m os v))) := by
  simp [AllocOutcome.Matches, wrapSvcState, AsmCore.SyscallResult.retVal, CpuState.readReg64,
    RegFile.write, RegFile.read, hrun]

private theorem matches_wrap_apply_oom_ct (s : State) (m : Memory) (os : LinuxOsState) :
    AllocOutcome.oom.Matches (wrapSvcState s (applySyscallResult s (.oom m os))) := by
  simp [AllocOutcome.Matches, wrapSvcState, AsmCore.SyscallResult.oom]

private theorem matches_wrap_apply_trap_ct (s : State) (m : Memory) (os : LinuxOsState) (msg : String) :
    AllocOutcome.trap.Matches (wrapSvcState s (applySyscallResult s (.trap m os msg))) := by
  exact ⟨msg, by simp [wrapSvcState, AsmCore.SyscallResult.trap]⟩

private def pickMmapAtOutcomeCt (os : LinuxOsState) (base : BitVec 64) (size : Nat) (prot : BitVec 64)
    (reclaimed : Nat := 0) (oldMapped : Nat := 0) (_oldData : Nat := 0) : AllocOutcome :=
  if prot == AsmCore.MMAP_PROT_NONE then
    if decide (oldMapped < size) && os.rlimitAsExceeded (size - oldMapped) then .ret (-AsmCore.ENOMEM)
    else .ret base
  else if prot == AsmCore.MMAP_PROT_READ then
    if decide (oldMapped < size) && os.rlimitAsExceeded (size - oldMapped) then .ret (-AsmCore.ENOMEM)
    else .ret base
  else if (decide (oldMapped < size) && os.rlimitAsExceeded (size - oldMapped)) ||
      os.rlimitDataExceeded (size - oldMapped) then .ret (-AsmCore.ENOMEM)
  else if !decide (size ≤ os.physMemAvail + reclaimed) then .oom
  else .ret base

private theorem matches_execMmapAt_ct {s : State} (hrun : s.status = .Running)
    (base : BitVec 64) (size : Nat) (prot : BitVec 64)
    (baseMem : Memory) (reclaimed oldMapped oldData : Nat) :
    (pickMmapAtOutcomeCt s.os base size prot reclaimed oldMapped oldData).Matches
      (wrapSvcState s (applySyscallResult s
        (AsmCore.execMmapAt s.mem s.os base size prot baseMem reclaimed oldMapped oldData))) := by
  dsimp only [pickMmapAtOutcomeCt, AsmCore.execMmapAt]
  split
  · split <;> exact matches_wrap_apply_ret_ct hrun ..
  · split
    · split <;> exact matches_wrap_apply_ret_ct hrun ..
    · split
      · exact matches_wrap_apply_ret_ct hrun ..
      · split
        · exact matches_wrap_apply_oom_ct ..
        · exact matches_wrap_apply_ret_ct hrun ..

/-- `AllocOracle.Valid` is inhabited (so `EnvModel.linuxAlloc` and `EnvModel.linuxAllocRand`
    oracle quantification is never vacuous). -/
theorem linuxAlloc_valid_nonempty : ∃ oracle : AllocOracle, AllocOracle.Valid oracle := by
  let pick : AllocOracle := fun q =>
    if q.nr == SYS_MMAP then
      let m := queryMemCt q
      let len := q.a1.toNat
      let prot := q.a2
      let flags := q.a3
      let vaLim := arm64Abi.userVaLimit.toNat
      if (prot != AsmCore.MMAP_PROT_RW && prot != AsmCore.MMAP_PROT_NONE &&
            prot != AsmCore.MMAP_PROT_READ) ||
          !AsmCore.mmapFlagsSupported flags ||
          q.a5 != 0#64 then .trap
      else if len == 0 then .ret (-AsmCore.EINVAL)
      else if !decide (len ≤ 2 ^ 64 - AsmCore.PAGE_SIZE) then .ret (-AsmCore.ENOMEM)
      else if (flags &&& AsmCore.MAP_FIXED_NOREPLACE) != 0#64 then
        let addr := q.a0
        let size := AsmCore.pageAlignUp len
        if !decide (addr.toNat + size ≤ vaLim) then .ret (-AsmCore.ENOMEM)
        else if addr.toNat % AsmCore.PAGE_SIZE != 0 then .ret (-AsmCore.EINVAL)
        else if addr.toNat < AsmCore.MMAP_MIN_ADDR then
          if !m.canMap addr size then .ret (-AsmCore.EPERM)
          else .trap
        else if !m.canMap addr size then .ret (-AsmCore.EEXIST)
        else pickMmapAtOutcomeCt (queryOsCt q) addr size prot
      else if (flags &&& AsmCore.MAP_FIXED) != 0#64 then
        let addr := q.a0
        let size := AsmCore.pageAlignUp len
        if addr.toNat % AsmCore.PAGE_SIZE != 0 || addr.toNat < AsmCore.MMAP_MIN_ADDR ||
            !decide (addr.toNat + size ≤ vaLim) then .trap
        else if !m.allPerm (fun p => !p.frozen) addr size then .trap
        else
          let oldMapped := m.countPerm (·.mapped) addr size
          let oldData := m.countDataRw q.isStackByte addr size
          let reclaimed := m.countRw addr size
          pickMmapAtOutcomeCt (queryOsCt q) addr size prot reclaimed oldMapped oldData
      else
        let size := AsmCore.pageAlignUp len
        @dite _ (∃ base, AsmCore.ValidMmapAddr vaLim m base size) (Classical.propDecidable _)
          (fun h =>
            let base := Classical.choose h
            pickMmapAtOutcomeCt (queryOsCt q) base size prot)
          (fun _ => .oom)
    else
      let oldAddr := arm64Abi.untagAddr q.a0
      let oldLen := q.a1.toNat
      let newLen := q.a2.toNat
      let flags := q.a3
      let vaLim := arm64Abi.userVaLimit.toNat
      if flags != 0#64 && flags != AsmCore.MREMAP_MAYMOVE then .trap
      else if oldAddr.toNat % AsmCore.PAGE_SIZE != 0 || newLen == 0 ||
          !decide (newLen ≤ vaLim) then .ret (-AsmCore.EINVAL)
      else if oldLen == 0 || !decide (oldLen ≤ 2 ^ 64 - AsmCore.PAGE_SIZE) then .trap
      else .ret (-AsmCore.ENOMEM)
  refine ⟨pick, fun tr s hrun halloc => ?_⟩
  unfold isAllocSvc at halloc
  cases hf : Program.alloc.fetchState s with
  | none => rw [hf] at halloc; cases halloc
  | some inst =>
    rw [hf] at halloc
    cases inst with
    | system isBrk imm =>
      cases isBrk with
      | true => cases halloc
      | false =>
        by_cases himm : imm = 0#16
        · subst himm
          simp only [Bool.and_eq_true, Option.isNone_iff_eq_none, Bool.or_eq_true, beq_iff_eq] at halloc
          rcases halloc with ⟨hmp, halloc⟩
          have hperm : ∀ a, (queryMemCt (AllocQuery.ofState tr s)).perm a = s.mem.perm a :=
            fun a => queryMemCt_perm _ a
          rcases halloc with hnr | hnr
          · have hdisp : Syscall.alloc s = execMmapRel s := by
              funext s'
              simp only [Syscall.alloc, Syscall.dispatch, hnr]
              rfl
            suffices ∃ r, AsmCore.execMmapRel arm64Abi (arm64Args s) s.mem s.os
                  (fun x => applySyscallResult s r = applySyscallResult s x) ∧
                (pick (AllocQuery.ofState tr s)).Matches (wrapSvcState s (applySyscallResult s r)) by
              rcases this with ⟨r, hr, hm⟩
              refine ⟨_, .exec_svc hrun hf hmp ⟨applySyscallResult s r, s.sve, ?_, rfl, hmp, rfl⟩, hm⟩
              change Syscall.alloc s _
              rw [hdisp]
              exact hr
            dsimp only [pick, AsmCore.execMmapRel, arm64Args]
            rw [ite_eq_left (by simp [AllocQuery.ofState, hnr])]
            have hallEq : (queryMemCt (AllocQuery.ofState tr s)).allPerm (fun p => !p.frozen)
                (s.readReg64 Reg.x0) (AsmCore.pageAlignUp (s.readReg64 Reg.x1).toNat) =
                s.mem.allPerm (fun p => !p.frozen) (s.readReg64 Reg.x0)
                  (AsmCore.pageAlignUp (s.readReg64 Reg.x1).toNat) :=
              allPerm_of_perm_eq_ct hperm _ _ _
            have hcntEq : (queryMemCt (AllocQuery.ofState tr s)).countRw
                (s.readReg64 Reg.x0) (AsmCore.pageAlignUp (s.readReg64 Reg.x1).toNat) =
                s.mem.countRw (s.readReg64 Reg.x0)
                  (AsmCore.pageAlignUp (s.readReg64 Reg.x1).toNat) :=
              countPerm_of_perm_eq_ct hperm _ _ _
            have hmapEq : (queryMemCt (AllocQuery.ofState tr s)).countPerm (·.mapped)
                (s.readReg64 Reg.x0) (AsmCore.pageAlignUp (s.readReg64 Reg.x1).toNat) =
                s.mem.countPerm (·.mapped) (s.readReg64 Reg.x0)
                  (AsmCore.pageAlignUp (s.readReg64 Reg.x1).toNat) :=
              countPerm_of_perm_eq_ct hperm _ _ _
            have hdataEq : (queryMemCt (AllocQuery.ofState tr s)).countDataRw s.os.isStackByte
                (s.readReg64 Reg.x0) (AsmCore.pageAlignUp (s.readReg64 Reg.x1).toNat) =
                s.mem.countDataRw s.os.isStackByte (s.readReg64 Reg.x0)
                  (AsmCore.pageAlignUp (s.readReg64 Reg.x1).toNat) :=
              countDataRw_of_perm_eq_ct hperm _ _ _
            have hcanMapEq : (queryMemCt (AllocQuery.ofState tr s)).canMap
                (s.readReg64 Reg.x0) (AsmCore.pageAlignUp (s.readReg64 Reg.x1).toNat) =
                s.mem.canMap (s.readReg64 Reg.x0)
                  (AsmCore.pageAlignUp (s.readReg64 Reg.x1).toNat) :=
              allPerm_of_perm_eq_ct hperm _ _ _
            dsimp only [AllocQuery.ofState] at hallEq hcntEq hmapEq hdataEq hcanMapEq ⊢
            simp only [hnr, beq_self_eq_true, ↓reduceIte] at hallEq hcntEq hmapEq hdataEq hcanMapEq ⊢
            by_cases h1 : ((s.readReg64 Reg.x2 != AsmCore.MMAP_PROT_RW &&
                s.readReg64 Reg.x2 != AsmCore.MMAP_PROT_NONE &&
                s.readReg64 Reg.x2 != AsmCore.MMAP_PROT_READ) ||
                !AsmCore.mmapFlagsSupported (s.readReg64 Reg.x3) ||
                s.readReg64 Reg.x5 != 0#64) = true
            · simp only [h1, ↓reduceIte]
              exact ⟨_, rfl, matches_wrap_apply_trap_ct ..⟩
            · have h1f := Bool.eq_false_iff.mpr h1
              simp only [h1f, Bool.false_eq_true, ↓reduceIte]
              by_cases h2 : ((s.readReg64 Reg.x1).toNat == 0) = true
              · simp only [h2, ↓reduceIte]
                exact ⟨_, rfl, matches_wrap_apply_ret_ct hrun ..⟩
              · have h2f := Bool.eq_false_iff.mpr h2
                simp only [h2f, Bool.false_eq_true, ↓reduceIte]
                by_cases h2b : (s.readReg64 Reg.x1).toNat ≤ 2 ^ 64 - AsmCore.PAGE_SIZE
                · simp only [h2b, decide_true, Bool.not_true, Bool.false_eq_true, ↓reduceIte]
                  by_cases h3nr : ((s.readReg64 Reg.x3 &&& AsmCore.MAP_FIXED_NOREPLACE) != 0#64) = true
                  · simp only [h3nr, ↓reduceIte, hcanMapEq]
                    by_cases hnr2 : (s.readReg64 Reg.x0).toNat +
                        AsmCore.pageAlignUp (s.readReg64 Reg.x1).toNat ≤
                        (BitVec.ofNat 64 USER_VA_LIMIT).toNat
                    · simp only [hnr2, decide_true, Bool.not_true, Bool.false_eq_true, ↓reduceIte]
                      by_cases hnr1 : ((s.readReg64 Reg.x0).toNat % AsmCore.PAGE_SIZE != 0) = true
                      · simp only [hnr1, ↓reduceIte]
                        exact ⟨_, rfl, matches_wrap_apply_ret_ct hrun ..⟩
                      · have hnr1f := Bool.eq_false_iff.mpr hnr1
                        simp only [hnr1f, Bool.false_eq_true, ↓reduceIte]
                        by_cases hnr3 : (s.readReg64 Reg.x0).toNat < AsmCore.MMAP_MIN_ADDR
                        · simp only [hnr3, ↓reduceIte]
                          by_cases hnr3b : (!s.mem.canMap (s.readReg64 Reg.x0)
                              (AsmCore.pageAlignUp (s.readReg64 Reg.x1).toNat)) = true
                          · simp only [hnr3b, ↓reduceIte]
                            exact ⟨_, Or.inl rfl, matches_wrap_apply_ret_ct hrun ..⟩
                          · have hnr3bf := Bool.eq_false_iff.mpr hnr3b
                            simp only [hnr3bf, Bool.false_eq_true, ↓reduceIte]
                            exact ⟨_, rfl, matches_wrap_apply_trap_ct ..⟩
                        · simp only [hnr3, ↓reduceIte]
                          by_cases hnr4 : (!s.mem.canMap (s.readReg64 Reg.x0)
                              (AsmCore.pageAlignUp (s.readReg64 Reg.x1).toNat)) = true
                          · simp only [hnr4, ↓reduceIte]
                            exact ⟨_, rfl, matches_wrap_apply_ret_ct hrun ..⟩
                          · have hnr4f := Bool.eq_false_iff.mpr hnr4
                            simp only [hnr4f, Bool.false_eq_true, ↓reduceIte]
                            exact ⟨_, rfl, matches_execMmapAt_ct hrun ..⟩
                    · simp only [hnr2, decide_false, Bool.not_false, ↓reduceIte]
                      exact ⟨_, rfl, matches_wrap_apply_ret_ct hrun ..⟩
                  · have h3nrf := Bool.eq_false_iff.mpr h3nr
                    simp only [h3nrf, Bool.false_eq_true, ↓reduceIte]
                    by_cases h3 : ((s.readReg64 Reg.x3 &&& AsmCore.MAP_FIXED) != 0#64) = true
                    · simp only [h3, ↓reduceIte]
                      by_cases h4 : ((s.readReg64 Reg.x0).toNat % AsmCore.PAGE_SIZE != 0 ||
                          (s.readReg64 Reg.x0).toNat < AsmCore.MMAP_MIN_ADDR ||
                          !decide ((s.readReg64 Reg.x0).toNat +
                            AsmCore.pageAlignUp (s.readReg64 Reg.x1).toNat ≤
                            (BitVec.ofNat 64 USER_VA_LIMIT).toNat)) = true
                      · simp only [h4, ↓reduceIte]
                        refine ⟨_, rfl, ?_⟩
                        have htrap : ∀ {c : Prop} [Decidable c] {e : AllocOutcome} {st : State},
                            c → AllocOutcome.trap.Matches st →
                            (if c then AllocOutcome.trap else e).Matches st := by
                          intro _ _ _ _ hc hm; rwa [ite_eq_left hc]
                        apply htrap
                        · simp only [Bool.or_eq_true, Bool.not_eq_true', bne_iff_ne] at h4 ⊢
                          rcases h4 with (h | h) | h
                          · exact .inl (.inl h)
                          · exact .inl (.inr (decide_eq_true (of_decide_eq_true h)))
                          · exact .inr (decide_eq_false (of_decide_eq_false h))
                        · exact matches_wrap_apply_trap_ct ..
                      · have h4f := Bool.eq_false_iff.mpr h4
                        simp only [h4f, Bool.false_eq_true, ↓reduceIte, hallEq, hcntEq, hmapEq, hdataEq]
                        by_cases h5 : (!s.mem.allPerm (fun p => !p.frozen) (s.readReg64 Reg.x0)
                            (AsmCore.pageAlignUp (s.readReg64 Reg.x1).toNat)) = true
                        · simp only [h5, ↓reduceIte]
                          refine ⟨_, rfl, ?_⟩
                          split <;> exact matches_wrap_apply_trap_ct ..
                        · have h5f := Bool.eq_false_iff.mpr h5
                          simp only [h5f, Bool.false_eq_true, ↓reduceIte]
                          refine ⟨_, rfl, ?_⟩
                          split
                          · rename_i hc
                            simp only [Bool.or_eq_true, Bool.not_eq_true', decide_eq_true_eq,
                              decide_eq_false_iff_not, bne_iff_ne] at h4 hc
                            exfalso; apply h4
                            rcases hc with (h | h) | h
                            · exact .inl (.inl h)
                            · exact .inl (.inr (of_decide_eq_true h))
                            · exact .inr (of_decide_eq_false h)
                          · exact matches_execMmapAt_ct hrun ..
                    · have h3f := Bool.eq_false_iff.mpr h3
                      simp only [h3f, Bool.false_eq_true, ↓reduceIte]
                      by_cases hex : ∃ base, AsmCore.ValidMmapAddr arm64Abi.userVaLimit.toNat
                          (queryMemCt (AllocQuery.ofState tr s)) base
                          (AsmCore.pageAlignUp (s.readReg64 Reg.x1).toNat)
                      · have hbase := (validMmapAddr_of_perm_eq_ct hperm _ _ _).mp (Classical.choose_spec hex)
                        dsimp only [AllocQuery.ofState] at hex
                        simp only [hex, ↓reduceDIte]
                        exact ⟨_, .inl ⟨_, hbase, rfl⟩, matches_execMmapAt_ct hrun ..⟩
                      · have hnex' : ¬ ∃ base, AsmCore.ValidMmapAddr arm64Abi.userVaLimit.toNat s.mem
                            base (AsmCore.pageAlignUp (s.readReg64 Reg.x1).toNat) := by
                          rintro ⟨b, hb⟩
                          exact hex ⟨b, (validMmapAddr_of_perm_eq_ct hperm _ _ _).mpr hb⟩
                        dsimp only [AllocQuery.ofState] at hex
                        simp only [hex, ↓reduceDIte]
                        exact ⟨_, .inr ⟨hnex', rfl⟩, matches_wrap_apply_oom_ct ..⟩
                · simp only [h2b, decide_false, Bool.not_false, ↓reduceIte]
                  exact ⟨_, rfl, matches_wrap_apply_ret_ct hrun ..⟩
          · have hdisp : Syscall.alloc s = execMremapRel s := by
              funext s'
              simp only [Syscall.alloc, Syscall.dispatch, hnr]
              rfl
            dsimp only [pick, AllocQuery.ofState]
            rw [ite_eq_right (by simp [hnr, SYS_MREMAP, SYS_MMAP])]
            by_cases h1 : (s.readReg64 Reg.x3 != 0#64 &&
                s.readReg64 Reg.x3 != AsmCore.MREMAP_MAYMOVE) = true
            · simp only [h1, ↓reduceIte]
              refine ⟨_, .exec_svc hrun hf hmp
                ⟨applySyscallResult s (.trap s.mem s.os "unmodeled mremap flags"), s.sve, ?_, rfl, hmp, rfl⟩,
                matches_wrap_apply_trap_ct s s.mem s.os _⟩
              change Syscall.alloc s _
              rw [hdisp]
              simp only [execMremapRel, AsmCore.execMremapRel, h1, ↓reduceIte]
            · have h1f := Bool.eq_false_iff.mpr h1
              simp only [h1f, Bool.false_eq_true, ↓reduceIte]
              by_cases h2 : ((arm64Abi.untagAddr (s.readReg64 Reg.x0)).toNat % AsmCore.PAGE_SIZE != 0 ||
                  (s.readReg64 Reg.x2).toNat == 0 ||
                  !decide ((s.readReg64 Reg.x2).toNat ≤ arm64Abi.userVaLimit.toNat)) = true
              · simp only [h2, ↓reduceIte]
                refine ⟨_, .exec_svc hrun hf hmp
                  ⟨applySyscallResult s (.retVal s.mem s.os (-AsmCore.EINVAL)), s.sve, ?_, rfl, hmp, rfl⟩,
                  matches_wrap_apply_ret_ct hrun s.mem s.os _⟩
                change Syscall.alloc s _
                rw [hdisp]
                simp only [execMremapRel, AsmCore.execMremapRel, h1f, h2, Bool.false_eq_true,
                  ↓reduceIte]
              · have h2f := Bool.eq_false_iff.mpr h2
                simp only [h2f, Bool.false_eq_true, ↓reduceIte]
                by_cases h3 : ((s.readReg64 Reg.x1).toNat == 0 ||
                    !decide ((s.readReg64 Reg.x1).toNat ≤ 2 ^ 64 - AsmCore.PAGE_SIZE)) = true
                · simp only [h3, ↓reduceIte]
                  refine ⟨_, .exec_svc hrun hf hmp
                    ⟨applySyscallResult s (.trap s.mem s.os "unmodeled mremap (old_size == 0)"), s.sve, ?_, rfl, hmp, rfl⟩,
                    matches_wrap_apply_trap_ct s s.mem s.os _⟩
                  change Syscall.alloc s _
                  rw [hdisp]
                  simp only [execMremapRel, AsmCore.execMremapRel, h1f, h2f, h3, Bool.false_eq_true,
                    ↓reduceIte]
                · have h3f := Bool.eq_false_iff.mpr h3
                  simp only [h3f, Bool.false_eq_true, ↓reduceIte]
                  refine ⟨_, .exec_svc hrun hf hmp
                    ⟨applySyscallResult s (.retVal s.mem s.os (-AsmCore.ENOMEM)), s.sve, ?_, rfl, hmp, rfl⟩,
                    matches_wrap_apply_ret_ct hrun s.mem s.os _⟩
                  change Syscall.alloc s _
                  rw [hdisp]
                  simp only [execMremapRel, AsmCore.execMremapRel, h1f, h2f, h3f,
                    Bool.false_eq_true, ↓reduceIte]
                  exact .inl trivial
        · simp [himm] at halloc
    | _ => cases halloc

/-- Typeclass witnessing that `envM.Valid` is inhabited by at least one oracle. -/
class EnvModelValidNonempty (envM : EnvModel) : Prop where
  exists_valid : ∃ oracle : envM.Oracle, envM.Valid oracle

instance instEnvModelValidNonempty_ofProgram (prog : Program) :
    EnvModelValidNonempty (EnvModel.ofProgram prog) :=
  ⟨⟨(), trivial⟩⟩

instance instEnvModelValidNonempty_noSyscalls :
    EnvModelValidNonempty EnvModel.noSyscalls :=
  ⟨⟨(), trivial⟩⟩

instance instEnvModelValidNonempty_linuxAlloc :
    EnvModelValidNonempty EnvModel.linuxAlloc :=
  ⟨linuxAlloc_valid_nonempty⟩

instance instEnvModelValidNonempty_linuxAllocRand :
    EnvModelValidNonempty EnvModel.linuxAllocRand :=
  ⟨linuxAlloc_valid_nonempty⟩

instance instEnvModelValidNonempty_withRandTape (envM : EnvModel) (tape : List (BitVec 8))
    [h : EnvModelValidNonempty envM] :
    EnvModelValidNonempty (envM.withRandTape tape) :=
  ⟨h.exists_valid⟩

/-- Reusable `FnEncoding.TotalOnSecrets` automation discharging domain/oracle non-emptiness,
    layout existence, uniform `(tpidrEl0, envPub)` witness across all `(lr, dit, exclFails, s)`,
    and fiber uniformity via metadata-preserving `patchRwBytesOnlyList` so `LinuxVmPub` and caller
    frame `R₁` stay untouched. Works uniformly for `EnvModel.noSyscalls`, `EnvModel.linuxAlloc`,
    and `EnvModel.linuxAllocRand`. -/
theorem totalOnSecrets_of_patchRw
    {Layout Pub : Type} {Sec Out : Pub → Type}
    {model : LeakageModel} {envM : EnvModel}
    {codeLoaded : Memory → Prop} {entry_pc : BitVec 64}
    {enc : FnEncoding Layout Pub Sec Out}
    (hpub_vm : ∀ s₁ s₂ : State, LinuxVmPub.ofState s₁ = LinuxVmPub.ofState s₂ →
      envM.pubState s₁ = envM.pubState s₂)
    (hcode_patch : ∀ m patches, codeLoaded m → codeLoaded (patchRwBytesOnlyList m patches))
    (mkLayout : Pub → BitVec 64 × Layout)
    (hlayout_ok : ∀ p : Pub,
      ((mkLayout p).1 &&& 0b1111#64) = 0#64 ∧ enc.validLayout (mkLayout p).1 (mkLayout p).2 p)
    (baseMem : BitVec 64 → Layout → Pub → Memory)
    (baseOs : BitVec 64 → Layout → Pub → LinuxOsState)
    (baseTpidr : BitVec 64 → Layout → Pub → BitVec 64)
    (mkRegs : CallEnv → Layout → (p : Pub) → Sec p → RegFile)
    (mkVRegs : CallEnv → Layout → (p : Pub) → Sec p → VRegFile)
    (mkPatches : Layout → (p : Pub) → Sec p → List (BitVec 64 × List (BitVec 8)))
    (hbase_wf : ∀ sp loc p, (sp &&& 0b1111#64) = 0#64 → enc.validLayout sp loc p →
      Specs.Dsl.UserVaMapped (baseMem sp loc p) ∧
      ((baseOs sp loc p).sigPending &&& ~~~(baseOs sp loc p).sigMask) = 0#64 ∧
      ((baseOs sp loc p).sigPending &&& ~~~SIGABRT_MASK) = 0#64 ∧
      (baseOs sp loc p).rlimits.rlimAs = none ∧
      (baseOs sp loc p).rlimits.rlimData = none ∧
      (baseOs sp loc p).rlimits.rlimFsize = none ∧
      codeLoaded (baseMem sp loc p))
    (hmkRegs_lr : ∀ cenv loc p s, (mkRegs cenv loc p s).read 30#5 = cenv.lr)
    (hbase_pre : ∀ sp loc p lr dit exclFails fpsr (s : Sec p),
      (sp &&& 0b1111#64) = 0#64 → enc.validLayout sp loc p → model.entryDit dit →
      let cenv : CallEnv :=
        { sp, lr, tpidrEl0 := baseTpidr sp loc p, dit, exclFails, fpcr := 0#32, fpsr,
          cpu := { CpuProfile.baseline with dit := true } }
      let s0 : State :=
        { regs := mkRegs cenv loc p s
          vregs := mkVRegs cenv loc p s
          sp := sp
          pc := entry_pc
          tpidrEl0 := baseTpidr sp loc p
          dit := dit
          exclFails := exclFails
          fpcr := 0#32
          fpsr := fpsr
          cpu := { CpuProfile.baseline with dit := true }
          mem := patchRwBytesOnlyList (baseMem sp loc p) (mkPatches loc p s)
          os := baseOs sp loc p }
      ∃ R : Specs.Dsl.SepProp, s0.mem ⊨ enc.pre loc p s s0 ∗ R)
    (hfiber : ∀ cenv loc p (s₁ : Sec p) (R₁ : Specs.Dsl.SepProp) (s0₁ : State) (s₂ : Sec p),
      enc.validLayout cenv.sp loc p →
      CtEntryOk model codeLoaded entry_pc WellFormedEntry cenv s0₁ →
      (s0₁.mem ⊨ enc.pre loc p s₁ s0₁ ∗ R₁) →
      let s0₂ : State :=
        { s0₁ with
          regs := mkRegs cenv loc p s₂
          vregs := mkVRegs cenv loc p s₂
          mem := patchRwBytesOnlyList s0₁.mem (mkPatches loc p s₂) }
      ∃ R₂ : Specs.Dsl.SepProp, s0₂.mem ⊨ enc.pre loc p s₂ s0₂ ∗ R₂)
    (hpubNe : Nonempty Pub := by infer_instance)
    (hsecNe : ∀ p : Pub, Nonempty (Sec p) := by intro _; infer_instance)
    (horacle : ∃ oracle : envM.Oracle, envM.Valid oracle := by exact EnvModelValidNonempty.exists_valid) :
    enc.TotalOnSecrets model envM codeLoaded entry_pc WellFormedEntry := by
  refine ⟨hpubNe, hsecNe, horacle, fun p => ⟨(mkLayout p).1, (mkLayout p).2, hlayout_ok p⟩, ?_, ?_⟩
  · intro sp loc p hsp hvl
    obtain ⟨hva0, hact0, halt0, has0, hdata0, hfsize0, hcode0⟩ := hbase_wf sp loc p hsp hvl
    let sRef : State :=
      { sp := sp, pc := entry_pc, tpidrEl0 := baseTpidr sp loc p,
        cpu := { CpuProfile.baseline with dit := true },
        mem := baseMem sp loc p, os := baseOs sp loc p }
    refine ⟨baseTpidr sp loc p, 0#32, { CpuProfile.baseline with dit := true }, envM.pubState sRef,
      fun lr dit exclFails fpsr hdit s => ?_⟩
    let cenv : CallEnv :=
      { sp, lr, tpidrEl0 := baseTpidr sp loc p, dit, exclFails, fpcr := 0#32, fpsr,
        cpu := { CpuProfile.baseline with dit := true } }
    let s0 : State :=
      { regs := mkRegs cenv loc p s
        vregs := mkVRegs cenv loc p s
        sp := sp
        pc := entry_pc
        tpidrEl0 := baseTpidr sp loc p
        dit := dit
        exclFails := exclFails
        fpcr := 0#32
        fpsr := fpsr
        cpu := { CpuProfile.baseline with dit := true }
        mem := patchRwBytesOnlyList (baseMem sp loc p) (mkPatches loc p s)
        os := baseOs sp loc p }
    obtain ⟨R, hsat⟩ := hbase_pre sp loc p lr dit exclFails fpsr s hsp hvl hdit
    have hcenv : CallEnv.ofState s0 = cenv := by
      simp [CallEnv.ofState, s0, cenv, CpuState.readReg64, hmkRegs_lr]
    have haapcs : Specs.Dsl.AapcsEntry s0 entry_pc :=
      ⟨rfl, rfl, by simp [CpuState.spAligned, s0, hsp], rfl⟩
    have hwf : WellFormedEntry s0 :=
      ⟨patchRwBytesOnlyList_userVaMapped hva0, ⟨hact0, halt0⟩, ⟨has0, hdata0, hfsize0⟩, rfl⟩
    have hpub : envM.pubState s0 = envM.pubState sRef := by
      refine hpub_vm s0 sRef ?_
      have h1 := patchRwBytesOnlyList_linuxVmPub sRef (mkPatches loc p s)
      simpa [LinuxVmPub.ofState, s0, sRef] using h1
    have hcpu_entry : model.entryCpu { CpuProfile.baseline with dit := true } := by
      cases model <;> simp [LeakageModel.entryCpu, CpuProfile.Valid, CpuProfile.baseline]
    exact ⟨s0, R, ⟨haapcs, hcenv, ⟨hdit, hcpu_entry⟩, hwf, hcode_patch _ _ hcode0, fun _ _ => rfl⟩, hpub, hsat⟩
  · intro cenv envPub loc p s₁ R₁ s0₁ hvl hentry₁ hpub₁ hsat₁ s₂
    obtain ⟨haapcs₁, hcenv₁, hdit₁, hwf₁, hcode₁, hic₁⟩ := hentry₁
    let s0₂ : State :=
      { s0₁ with
        regs := mkRegs cenv loc p s₂
        vregs := mkVRegs cenv loc p s₂
        mem := patchRwBytesOnlyList s0₁.mem (mkPatches loc p s₂) }
    obtain ⟨R₂, hsat₂⟩ := hfiber cenv loc p s₁ R₁ s0₁ s₂ hvl
      ⟨haapcs₁, hcenv₁, hdit₁, hwf₁, hcode₁, hic₁⟩ hsat₁
    have hcenv₂ : CallEnv.ofState s0₂ = cenv := by
      have hsp1 : s0₁.sp = cenv.sp := congrArg CallEnv.sp hcenv₁
      have htp1 : s0₁.tpidrEl0 = cenv.tpidrEl0 := congrArg CallEnv.tpidrEl0 hcenv₁
      have hd1 : s0₁.dit = cenv.dit := congrArg CallEnv.dit hcenv₁
      have hex1 : s0₁.exclFails = cenv.exclFails := congrArg CallEnv.exclFails hcenv₁
      have hfpcr1 : s0₁.fpcr = cenv.fpcr := congrArg CallEnv.fpcr hcenv₁
      have hfpsr1 : s0₁.fpsr = cenv.fpsr := congrArg CallEnv.fpsr hcenv₁
      have hcpu1 : s0₁.cpu = cenv.cpu := congrArg CallEnv.cpu hcenv₁
      simp [CallEnv.ofState, s0₂, CpuState.readReg64, hmkRegs_lr, hsp1, htp1, hd1, hex1,
        hfpcr1, hfpsr1, hcpu1]
    have haapcs₂ : Specs.Dsl.AapcsEntry s0₂ entry_pc :=
      ⟨haapcs₁.1, haapcs₁.2.1, haapcs₁.2.2⟩
    have hwf₂ : WellFormedEntry s0₂ :=
      ⟨patchRwBytesOnlyList_userVaMapped hwf₁.1, hwf₁.2.1, hwf₁.2.2⟩
    have hpub₂ : envM.pubState s0₂ = envPub := by
      rw [← hpub₁]
      refine hpub_vm s0₂ s0₁ ?_
      have h1 := patchRwBytesOnlyList_linuxVmPub s0₁ (mkPatches loc p s₂)
      simpa [LinuxVmPub.ofState, s0₂] using h1
    exact ⟨s0₂, R₂, ⟨haapcs₂, hcenv₂, hdit₁, hwf₂, hcode_patch _ _ hcode₁, hic₁⟩, hpub₂, hsat₂⟩

end

end AtomSep.Effects
