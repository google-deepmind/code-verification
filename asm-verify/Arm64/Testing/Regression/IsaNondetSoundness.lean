/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

import Arm64.Trusted
import Arm64.Trusted.Process

/-!
# AArch64 ISA Nondeterminism & Soundness Regression Suite (`Arm64.Testing.Regression.IsaNondetSoundness`)

Kernel-checked positive witnesses and demonic soundness disproofs covering:
1. **SVE `WRFFR` monotonic vs. non-monotonic predicates**:
   - Monotonic predicates (`0xff#256`) update `FFR` deterministically (`.det`).
   - Non-monotonic predicates (`0x02#256`) produce `.nondet`, witness two distinct reachable `FFR`
     values under `Step Program.pureMem`, and refute any fixed deterministic `FFR` post-value.
2. **`MSR FPCR` (`RMode`, `FEAT_AFP`/`FEAT_EBF16`, and `ImpDefBool` trap-enable bits)**:
   - Architectural `RMode` writes (`0x00400000#64` = RP) succeed deterministically (`.det`).
   - Unmodeled `FEAT_AFP` (`FIZ`/`AH`/`NEP`, bits `[2:0]`) and `FEAT_EBF16` (`EBF`, bit `13`)
     writes fail closed with `.Exception "unsupported FPCR extension bits"`.
   - `ImpDefBool` trap-enable writes (`IOE` = bit `8`) return `.nondet`, witness both RAZ/WI
     (`0#32`) and latched (`0x00000100#32`) `Step` successors, and refute any single fixed `FPCR`
     post-value.
3. **Architectural exclusive monitor (`CpuState.exclMon`) under `Step` and `MtStep`**:
   - Bare `STXR` (`exclMon = none`) fails (`Ws = 1`) without modifying memory.
   - `LDXR` sets `exclMon = some ⟨ea, sz.bytes⟩`; matching `STXR` commits (`Ws = 0`) when
     `exclFails = []` and fails (`Ws = 1`, memory unchanged) when `exclFails = [true]`, clearing
     `exclMon = none` in both cases.
   - `CLREX`, same-thread `STR`, and `SVC #0` (`SYS_GETPID`) all clear `exclMon = none` so a
     subsequent `STXR` fails (`Ws = 1`).
   - Mismatched `STXR` (wrong address or wrong access size) fails closed with
     `.Exception "CONSTRAINED UNPREDICTABLE mismatched STXR"`.
   - Under `MtStep`, an interfering store from another thread clears thread 0's `exclMon`, causing
     thread 0's `STXR` to return `Ws = 1`.
4. **SVE `MOVPRFX` pairing rules under `Step` and `MtStep`**:
   - Legal unpredicated `MOVPRFX Z0, Z1` and predicated `MOVPRFX Z0.S, P0/M, Z1.S` paired with
     `ADD Z0.S, P0/M, Z0.S, Z2.S` clear `pendingMovprfx = none` and produce exact `Z0` results.
   - Non-SVE followers (`ADD X0, X0, #1`), mismatched `Zd`, mismatched `Pg`, mismatched element
     size, and aliased source `Zm = Zd` all fail closed with
     `.Exception "CONSTRAINED UNPREDICTABLE MOVPRFX"`.
   - `MOVPRFX` followed by `SVC #0` fails closed via `Step.exec_svc_movprfx` and
     `MtStep.exec_svc_movprfx`.
5. **`HINT` whitelist**:
   - Pure architectural hints (`NOP`, `YIELD`, `SEV`, `SEVL`, `ESB`, `CSDB`, `BTI` variants)
     advance `PC` deterministically.
   - State-mutating / unallocated hints (`XPACLRI`, `PACIA1716`, `PACIASP`, `AUTIASP`, `PACM`,
     `CHKFEAT`, unallocated `#15`) fail closed with `.Exception "unsupported HINT"`.
6. **Hardware cache-line / `DC ZVA` granule parameterization (`CacheLineSize.b64` vs. `.b128`)**:
   - `MRS X0, DCZID_EL0` and `MRS X0, CTR_EL0` reflect `zvaGranule` and `cacheLine`.
   - `DC ZVA`, `DC CVAU`, and `IC IVAU` act on 64-byte vs. 128-byte aligned lines respectively.
-/

set_option autoImplicit false

namespace Arm64.Testing.Regression.IsaNondetSoundness

open Arm64 Arm64.Process

/-! ## Shared Test Memory & State Builders -/

private def loadRxWords (base : BitVec 64) (ws : List (BitVec 32)) (m : Memory) : Memory :=
  match ws with
  | [] => m
  | w :: rest =>
    let bs := leBytes32 w
    let m1 : Memory := ⟨fun a =>
      if (a - base).toNat < 4 then
        some (some (Perm.rx, VmMeta.defaultMeta), bs.getD (a - base).toNat 0#8)
      else m.cells a⟩
    loadRxWords (base + 4#64) rest m1

private def mapRwFilled (base : BitVec 64) (len : Nat) (fill : BitVec 8) (m : Memory) : Memory :=
  ⟨fun a =>
    if (a - base).toNat < len then
      some (some (Perm.rw, VmMeta.defaultMeta), fill)
    else m.cells a⟩

private def mkCodeState (words : List (BitVec 32)) (baseMem : Memory := Mem.empty) : State :=
  { pc     := 0x10000#64
    mem    := loadRxWords 0x10000#64 words baseMem
    status := .Running
    os     := {} }

/-- Helper: execute a deterministic non-`SVC #0` `Step` from an explicit instruction. -/
private theorem step_of_det (inst : Instr) {s s' : State}
    (hrun : s.status = .Running)
    (hfetch : Program.pureMem.fetchState s = some inst)
    (hnotSvc : inst ≠ .system false 0#16)
    (hdet : execInst inst s = .det s') :
    Step Program.pureMem s s' := by
  refine Step.exec hrun hfetch hnotSvc ?_
  rw [hdet]
  rfl

/-- Helper: execute a pure deterministic non-`SVC #0` `Step` when `pendingMovprfx = none`. -/
private theorem step_of_pure (inst : Instr) {s : State}
    (hrun : s.status = .Running)
    (hfetch : Program.pureMem.fetchState s = some inst)
    (hnotSvc : inst ≠ .system false 0#16)
    (hmp : s.sve.pendingMovprfx = none)
    (hcore : execInstCore inst s = .det (execInstPure inst s)) :
    Step Program.pureMem s (execInstPure inst s) := by
  refine step_of_det inst hrun hfetch hnotSvc ?_
  unfold execInst
  rw [hmp]
  exact hcore

/-! ## 1. SVE `WRFFR` Monotonic vs. Non-Monotonic Predicates -/

private def wrffrP1Word : BitVec 32 := 0x25289020#32

private def wrffrMonoState : State :=
  { (mkCodeState [wrffrP1Word]).writePReg 1#4 0xff#256 with cpu := CpuProfile.neoverseV2 }

private def wrffrNonMonoState : State :=
  { (mkCodeState [wrffrP1Word]).writePReg 1#4 0x02#256 with cpu := CpuProfile.neoverseV2 }

/-- Monotonic `WRFFR P1.B` (`0xff#256`) executes deterministically (`.det`) and sets
    `FFR = 0xff#256`. -/
theorem wrffr_monotonic_det :
    let s' := (wrffrMonoState.writeFfr 0xff#256).advancePC
    execInst (.sve (.wrffr 1#4)) wrffrMonoState = .det s' ∧
    Step Program.pureMem wrffrMonoState s' ∧
    s'.readFfr = 0xff#256 ∧
    s'.pc = 0x10004#64 := by
  dsimp only
  have hmp : wrffrMonoState.sve.pendingMovprfx = none := rfl
  have hval : wrffrMonoState.readPReg 1#4 = 0xff#256 := by decide
  have hmono : Sve.isMonotonicPred 0xff#256 = true := by decide
  have hdet : execInst (.sve (.wrffr 1#4)) wrffrMonoState =
      .det ((wrffrMonoState.writeFfr 0xff#256).advancePC) := by
    have hsve : wrffrMonoState.cpu.sve = true := rfl
    simp only [execInst, hmp, execInstCore, hsve, Bool.not_true, Bool.false_eq_true, ↓reduceIte,
      hval, hmono]
  refine ⟨hdet, ?_, by decide, by decide⟩
  exact step_of_det (.sve (.wrffr 1#4)) rfl (by decide) (by decide) hdet

/-- Non-monotonic `WRFFR P1.B` (`0x02#256`, bit 0 = 0, bit 1 = 1) evaluates to `.nondet`, admits
    two distinct reachable `Step Program.pureMem` post-states with different `FFR` values, and
    refutes any fixed deterministic `FFR` post-value across all `Step` successors. -/
theorem wrffr_nonmonotonic_nondet_and_disproof :
    (execInst (.sve (.wrffr 1#4)) wrffrNonMonoState =
      .nondet (fun s' => ∃ ffr' : BitVec 256, s' = (wrffrNonMonoState.writeFfr ffr').advancePC)) ∧
    (∃ s₁ s₂, Step Program.pureMem wrffrNonMonoState s₁ ∧
      Step Program.pureMem wrffrNonMonoState s₂ ∧ s₁.readFfr ≠ s₂.readFfr) ∧
    (∀ ffr_expected : BitVec 256,
      ¬ (∀ s', Step Program.pureMem wrffrNonMonoState s' → s'.readFfr = ffr_expected)) := by
  have hmp : wrffrNonMonoState.sve.pendingMovprfx = none := rfl
  have hval : wrffrNonMonoState.readPReg 1#4 = 0x02#256 := by decide
  have hnonmono : Sve.isMonotonicPred 0x02#256 = false := by decide
  have hnondet : execInst (.sve (.wrffr 1#4)) wrffrNonMonoState =
      .nondet (fun s' => ∃ ffr' : BitVec 256, s' = (wrffrNonMonoState.writeFfr ffr').advancePC) := by
    have hsve : wrffrNonMonoState.cpu.sve = true := rfl
    simp only [execInst, hmp, execInstCore, hsve, Bool.not_true, Bool.false_eq_true, ↓reduceIte,
      hval, hnonmono, Bool.false_eq_true]
  have hfetch : Program.pureMem.fetchState wrffrNonMonoState = some (.sve (.wrffr 1#4)) := by
    decide
  let s₁ := (wrffrNonMonoState.writeFfr 0#256).advancePC
  let s₂ := (wrffrNonMonoState.writeFfr 0xff#256).advancePC
  have hstep1 : Step Program.pureMem wrffrNonMonoState s₁ := by
    refine Step.exec rfl hfetch (by decide) ?_
    rw [hnondet]
    exact ⟨0#256, rfl⟩
  have hstep2 : Step Program.pureMem wrffrNonMonoState s₂ := by
    refine Step.exec rfl hfetch (by decide) ?_
    rw [hnondet]
    exact ⟨0xff#256, rfl⟩
  have hne : s₁.readFfr ≠ s₂.readFfr := by decide
  refine ⟨hnondet, ⟨s₁, s₂, hstep1, hstep2, hne⟩, ?_⟩
  intro ffr_expected hall
  have h1 : s₁.readFfr = ffr_expected := hall s₁ hstep1
  have h2 : s₂.readFfr = ffr_expected := hall s₂ hstep2
  exact hne (h1.trans h2.symm)

/-! ## 2. `MSR FPCR` (`RMode`, `FEAT_AFP`/`FEAT_EBF16`, and `ImpDefBool` Trap-Enable Bits) -/

private def msrFpcrX0Word : BitVec 32 := 0xd51b4400#32

private def msrFpcrState (val : BitVec 64) : State :=
  (mkCodeState [msrFpcrX0Word]).writeReg64 .x0 val

private theorem execInstPure_msr_fpcr (s : State) (rt : Reg) :
    execInstPure (.sysReg false 0x5a20#15 rt) s =
      let raw := (s.readReg64 rt).truncate 32
      if (raw &&& fpcrUnsupportedExtMask != 0#32) then
        s.setStatus (.Exception "unsupported FPCR extension bits")
      else
        (s.setFpcr (raw &&& s.cpu.fpcrWriteMask)).advancePC := by
  simp only [execInstPure]
  have h1 : (0x5a20#15 == 0x5e82#15) = false := by decide
  have h2 : (0x5a20#15 == 0x5a10#15) = false := by decide
  have h3 : (0x5a20#15 == 0x5a20#15) = true := by decide
  simp only [h1, h2, h3, Bool.false_eq_true, ↓reduceIte]

/-- Writing architectural `FPCR.RMode` (`0x00400000#64` = RP) with trap-enable and unsupported
    extension bits clear executes deterministically (`.det`) and sets `fpcr = 0x00400000#32`. -/
theorem msr_fpcr_rmode_det :
    let s := msrFpcrState 0x00400000#64
    let s' := (s.setFpcr 0x00400000#32).advancePC
    execInst (.sysReg false 0x5a20#15 .x0) s = .det s' ∧
    Step Program.pureMem s s' ∧
    s'.fpcr = 0x00400000#32 ∧
    s'.status = .Running := by
  dsimp only
  let s := msrFpcrState 0x00400000#64
  have hmp : s.sve.pendingMovprfx = none := rfl
  have hraw : (s.readReg64 .x0).truncate 32 = 0x00400000#32 := by decide
  have hdet : execInst (.sysReg false 0x5a20#15 .x0) s =
      .det ((s.setFpcr 0x00400000#32).advancePC) := by
    have hcond : (0x00400000#32 &&& fpcrUnsupportedExtMask != 0#32) = false := by decide
    have hval : 0x00400000#32 &&& s.cpu.fpcrWriteMask = 0x00400000#32 := by decide
    simp only [execInst, hmp, execInstCore, execInstPure_msr_fpcr, hraw, hcond, Bool.false_eq_true,
      ↓reduceIte, hval]
  refine ⟨hdet, step_of_det (.sysReg false 0x5a20#15 .x0) rfl (by decide) (by decide) hdet, rfl, rfl⟩

private theorem msr_fpcr_ext_bit_fails_closed (v : BitVec 64)
    (hext : ((v.truncate 32) &&& fpcrUnsupportedExtMask != 0#32) = true) :
    let s := msrFpcrState v
    let sErr := s.setStatus (.Exception "unsupported FPCR extension bits")
    execInst (.sysReg false 0x5a20#15 .x0) s = .det sErr ∧
    Step Program.pureMem s sErr := by
  dsimp only
  let s := msrFpcrState v
  have hmp : s.sve.pendingMovprfx = none := rfl
  have hraw : (s.readReg64 .x0).truncate 32 = v.truncate 32 := by
    simp [s, msrFpcrState, CpuState.readReg64, CpuState.writeReg64, RegFile.read, RegFile.write]
  have hdet : execInst (.sysReg false 0x5a20#15 .x0) s =
      .det (s.setStatus (.Exception "unsupported FPCR extension bits")) := by
    simp only [execInst, hmp, execInstCore, execInstPure_msr_fpcr, hraw, hext, ↓reduceIte]
  have hfetch : Program.pureMem.fetchState s = some (.sysReg false 0x5a20#15 .x0) := by
    have hmem : s.mem = (mkCodeState [msrFpcrX0Word]).mem := rfl
    have hpc : s.pc = (mkCodeState [msrFpcrX0Word]).pc := rfl
    have hic : s.icache = (mkCodeState [msrFpcrX0Word]).icache := rfl
    change Program.pureMem.fetchState (mkCodeState [msrFpcrX0Word]) =
      some (.sysReg false 0x5a20#15 .x0)
    decide
  exact ⟨hdet, step_of_det (.sysReg false 0x5a20#15 .x0) rfl hfetch (by decide) hdet⟩

/-- Writing any unmodeled `FEAT_AFP` (`FIZ` bit 0, `AH` bit 1, `NEP` bit 2) or `FEAT_EBF16`
    (`EBF` bit 13) bit via `MSR FPCR` fails closed with
    `.Exception "unsupported FPCR extension bits"`. -/
theorem msr_fpcr_unsupported_ext_fails_closed :
    ∀ v ∈ ([0x00000001#64, 0x00000002#64, 0x00000004#64, 0x00002000#64] : List (BitVec 64)),
      let s := msrFpcrState v
      let sErr := s.setStatus (.Exception "unsupported FPCR extension bits")
      execInst (.sysReg false 0x5a20#15 .x0) s = .det sErr ∧
      Step Program.pureMem s sErr := by
  intro v hv
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hv
  rcases hv with rfl | rfl | rfl | rfl <;>
    exact msr_fpcr_ext_bit_fails_closed _ (by decide)

/-- Writing an `ImpDefBool` trap-enable bit (`IOE` = bit 8, `0x00000100#64`) via `MSR FPCR`
    is deterministic per silicon `CpuProfile`: RAZ/WI (`fpcr = 0#32`) under `CpuProfile.baseline`
    (`fpcrTrapIoe = false`) and latched (`fpcr = 0x00000100#32`) under `{ fpcrTrapIoe := true }`,
    refuting any single fixed `FPCR` post-value across all valid `CpuProfile`s. -/
theorem msr_fpcr_trap_enable_nondet_and_disproof :
    let sBase := msrFpcrState 0x00000100#64
    let sIoe : State := { sBase with cpu := { fpcrTrapIoe := true } }
    let s1 := (sBase.setFpcr 0#32).advancePC
    let s2 := (sIoe.setFpcr 0x00000100#32).advancePC
    (execInst (.sysReg false 0x5a20#15 .x0) sBase = .det s1) ∧
    (execInst (.sysReg false 0x5a20#15 .x0) sIoe = .det s2) ∧
    (Step Program.pureMem sBase s1 ∧ Step Program.pureMem sIoe s2 ∧
      s1.fpcr = 0#32 ∧ s2.fpcr = 0x00000100#32) ∧
    (∀ fpcr_expected : BitVec 32,
      ¬ (∀ cpu : CpuProfile, cpu.Valid →
        ∀ s', Step Program.pureMem { sBase with cpu := cpu } s' → s'.fpcr = fpcr_expected)) := by
  dsimp only
  let sBase := msrFpcrState 0x00000100#64
  let sIoe : State := { sBase with cpu := { fpcrTrapIoe := true } }
  let s1 := (sBase.setFpcr 0#32).advancePC
  let s2 := (sIoe.setFpcr 0x00000100#32).advancePC
  have hdet1 : execInst (.sysReg false 0x5a20#15 .x0) sBase = .det s1 := by
    have hmp : sBase.sve.pendingMovprfx = none := rfl
    have hraw : (sBase.readReg64 .x0).truncate 32 = 0x00000100#32 := by decide
    have hcond : (0x00000100#32 &&& fpcrUnsupportedExtMask != 0#32) = false := by decide
    have hval : 0x00000100#32 &&& sBase.cpu.fpcrWriteMask = 0#32 := by decide
    simp only [execInst, hmp, execInstCore, execInstPure_msr_fpcr, hraw, hcond, Bool.false_eq_true,
      ↓reduceIte, hval, s1]
  have hdet2 : execInst (.sysReg false 0x5a20#15 .x0) sIoe = .det s2 := by
    have hmp : sIoe.sve.pendingMovprfx = none := rfl
    have hraw : (sIoe.readReg64 .x0).truncate 32 = 0x00000100#32 := by decide
    have hcond : (0x00000100#32 &&& fpcrUnsupportedExtMask != 0#32) = false := by decide
    have hval : 0x00000100#32 &&& sIoe.cpu.fpcrWriteMask = 0x00000100#32 := by decide
    simp only [execInst, hmp, execInstCore, execInstPure_msr_fpcr, hraw, hcond, Bool.false_eq_true,
      ↓reduceIte, hval, s2]
  have hstep1 : Step Program.pureMem sBase s1 :=
    step_of_det (.sysReg false 0x5a20#15 .x0) rfl (by decide) (by decide) hdet1
  have hstep2 : Step Program.pureMem sIoe s2 :=
    step_of_det (.sysReg false 0x5a20#15 .x0) rfl (by decide) (by decide) hdet2
  refine ⟨hdet1, hdet2, ⟨hstep1, hstep2, rfl, rfl⟩, ?_⟩
  intro fpcr_expected hall
  have h1 : (0#32 : BitVec 32) = fpcr_expected := hall .baseline (by decide) s1 hstep1
  have h2 : (0x00000100#32 : BitVec 32) = fpcr_expected :=
    hall { fpcrTrapIoe := true } (by decide) s2 hstep2
  have hne : (0#32 : BitVec 32) ≠ 0x00000100#32 := by decide
  exact hne (h1.trans h2.symm)

/-! ## 3. Architectural Exclusive Monitor (`CpuState.exclMon`) Under `Step` & `MtStep` -/

private def ldxrW2X1Word : BitVec 32 := 0x885f7c22#32
private def stxrW0W3X1Word : BitVec 32 := 0x88007c23#32
private def stxrW0W3X4Word : BitVec 32 := 0x88007c83#32
private def stxrW0X3X1Word : BitVec 32 := 0xc8007c23#32
private def clrexWord : BitVec 32 := 0xd5033f5f#32
private def strW5X1Word : BitVec 32 := 0xb9000025#32
private def svc0Word : BitVec 32 := 0xd4000001#32

private def exclDataAddr : BitVec 64 := 0x20000#64
private def exclAltAddr : BitVec 64 := 0x20004#64

private def exclDataMem : Memory :=
  (mapRwFilled exclDataAddr 0x100 0#8 Mem.empty).writeSized .W32 exclDataAddr 0x11223344#64

private def mkExclState (words : List (BitVec 32)) (fails : List Bool := []) : State :=
  let s0 : State := { mkCodeState words exclDataMem with exclFails := fails }
  ((((s0.writeReg64 .x1 exclDataAddr).writeReg64 .x3 0xaabbccdd#64)
      |>.writeReg64 .x4 exclAltAddr)
      |>.writeReg64 .x5 0x55667788#64)
      |>.writeReg64 .x8 SYS_GETPID

/-- Bare `STXR` with `exclMon = none` fails (`Ws = 1`) and leaves memory unchanged. -/
theorem stxr_bare_without_ldxr_fails :
    let s0 := mkExclState [stxrW0W3X1Word] []
    let s1 := execInstPure (.stxr .W32 false .x0 .x1 .x3) s0
    Step Program.pureMem s0 s1 ∧
    s1.readReg32 .x0 = 1#32 ∧
    s1.mem.readSized .W32 false exclDataAddr = 0x11223344#64 ∧
    s1.exclMon = none := by
  dsimp only
  refine ⟨step_of_pure (.stxr .W32 false .x0 .x1 .x3) rfl (by decide) (by decide) rfl rfl,
    by decide, by decide, by decide⟩

/-- `LDXR` establishes `exclMon = some ⟨0x20000#64, 4⟩`; a matching `STXR` commits (`Ws = 0`,
    writes memory, clears `exclMon = none`) when `exclFails = []` and fails (`Ws = 1`, leaves
    memory unchanged, clears `exclMon = none`) when `exclFails = [true]`. -/
theorem ldxr_stxr_commit_and_spurious_fail :
    let sOk0 := mkExclState [ldxrW2X1Word, stxrW0W3X1Word] []
    let sOk1 := execInstPure (.ldxr .W32 false .x1 .x2) sOk0
    let sOk2 := execInstPure (.stxr .W32 false .x0 .x1 .x3) sOk1
    let sFail0 := mkExclState [ldxrW2X1Word, stxrW0W3X1Word] [true]
    let sFail1 := execInstPure (.ldxr .W32 false .x1 .x2) sFail0
    let sFail2 := execInstPure (.stxr .W32 false .x0 .x1 .x3) sFail1
    Step Program.pureMem sOk0 sOk1 ∧
    sOk1.exclMon = some ⟨exclDataAddr, 4⟩ ∧
    Step Program.pureMem sOk1 sOk2 ∧
    sOk2.readReg32 .x0 = 0#32 ∧
    sOk2.mem.readSized .W32 false exclDataAddr = 0xaabbccdd#64 ∧
    sOk2.exclMon = none ∧
    Step Program.pureMem sFail0 sFail1 ∧
    sFail1.exclMon = some ⟨exclDataAddr, 4⟩ ∧
    Step Program.pureMem sFail1 sFail2 ∧
    sFail2.readReg32 .x0 = 1#32 ∧
    sFail2.mem.readSized .W32 false exclDataAddr = 0x11223344#64 ∧
    sFail2.exclMon = none := by
  dsimp only
  refine ⟨step_of_pure (.ldxr .W32 false .x1 .x2) rfl (by decide) (by decide) rfl rfl,
    by decide,
    step_of_pure (.stxr .W32 false .x0 .x1 .x3) (by decide) (by decide) (by decide) (by decide) rfl,
    by decide, by decide, by decide,
    step_of_pure (.ldxr .W32 false .x1 .x2) rfl (by decide) (by decide) rfl rfl,
    by decide,
    step_of_pure (.stxr .W32 false .x0 .x1 .x3) (by decide) (by decide) (by decide) (by decide) rfl,
    by decide, by decide, by decide⟩

/-- `CLREX` after `LDXR` clears `exclMon = none` so a subsequent `STXR` returns `Ws = 1` and
    leaves memory unchanged. -/
theorem ldxr_clrex_stxr_fails :
    let s0 := mkExclState [ldxrW2X1Word, clrexWord, stxrW0W3X1Word] []
    let s1 := execInstPure (.ldxr .W32 false .x1 .x2) s0
    let s2 := execInstPure (.barrier 0xf#4 2#3) s1
    let s3 := execInstPure (.stxr .W32 false .x0 .x1 .x3) s2
    Step Program.pureMem s0 s1 ∧
    Step Program.pureMem s1 s2 ∧
    s2.exclMon = none ∧
    Step Program.pureMem s2 s3 ∧
    s3.readReg32 .x0 = 1#32 ∧
    s3.mem.readSized .W32 false exclDataAddr = 0x11223344#64 := by
  dsimp only
  refine ⟨step_of_pure (.ldxr .W32 false .x1 .x2) rfl (by decide) (by decide) rfl rfl,
    step_of_pure (.barrier 0xf#4 2#3) (by decide) (by decide) (by decide) (by decide) rfl,
    by decide,
    step_of_pure (.stxr .W32 false .x0 .x1 .x3) (by decide) (by decide) (by decide) (by decide) rfl,
    by decide, by decide⟩

/-- A same-thread `STR` after `LDXR` clears `exclMon = none`, causing the subsequent `STXR` to
    return `Ws = 1` without overwriting the `STR` value. -/
theorem ldxr_same_thread_str_clears_exclMon :
    let s0 := mkExclState [ldxrW2X1Word, strW5X1Word, stxrW0W3X1Word] []
    let s1 := execInstPure (.ldxr .W32 false .x1 .x2) s0
    let s2 := execInstPure (.str .W32 .x5 (.Offset .x1 0#64)) s1
    let s3 := execInstPure (.stxr .W32 false .x0 .x1 .x3) s2
    Step Program.pureMem s0 s1 ∧
    Step Program.pureMem s1 s2 ∧
    s2.exclMon = none ∧
    Step Program.pureMem s2 s3 ∧
    s3.readReg32 .x0 = 1#32 ∧
    s3.mem.readSized .W32 false exclDataAddr = 0x55667788#64 := by
  dsimp only
  refine ⟨step_of_pure (.ldxr .W32 false .x1 .x2) rfl (by decide) (by decide) rfl rfl,
    step_of_pure (.str .W32 .x5 (.Offset .x1 0#64)) (by decide) (by decide) (by decide) (by decide) rfl,
    by decide,
    step_of_pure (.stxr .W32 false .x0 .x1 .x3) (by decide) (by decide) (by decide) (by decide) rfl,
    by decide, by decide⟩

/-- `SVC #0` (`SYS_GETPID`) after `LDXR` clears `exclMon = none` across the exception boundary
    so the subsequent `STXR` returns `Ws = 1` and leaves memory unchanged. -/
theorem ldxr_svc_clears_exclMon :
    let s0 := mkExclState [ldxrW2X1Word, svc0Word, stxrW0W3X1Word] []
    let s1 := execInstPure (.ldxr .W32 false .x1 .x2) s0
    let s2Raw := execGetpid s1
    let s2 := { wrapSvcState s1 s2Raw with sve := { s1.sve with pendingMovprfx := none } }
    let s3 := execInstPure (.stxr .W32 false .x0 .x1 .x3) s2
    Step Program.pureMem s0 s1 ∧
    Step Program.pureMem s1 s2 ∧
    s2.exclMon = none ∧
    Step Program.pureMem s2 s3 ∧
    s3.readReg32 .x0 = 1#32 ∧
    s3.mem.readSized .W32 false exclDataAddr = 0x11223344#64 := by
  intro s0 s1 s2Raw s2 s3
  have hsvc : Step Program.pureMem s1 s2 := by
    refine Step.exec_svc (by decide) (by decide) (by decide)
      ⟨s2Raw, { s1.sve with pendingMovprfx := none }, ?_, rfl, rfl, rfl⟩
    have hnr : s1.readReg64 .x8 = SYS_GETPID := by decide
    change Syscall.standard s1 s2Raw
    unfold Syscall.standard Syscall.dispatch
    rw [hnr]
    rfl
  refine ⟨step_of_pure (.ldxr .W32 false .x1 .x2) rfl (by decide) (by decide) rfl rfl,
    hsvc, rfl,
    step_of_pure (.stxr .W32 false .x0 .x1 .x3) (by decide) (by decide) (by decide) rfl rfl,
    by decide, by decide⟩

/-- Mismatched `STXR` (wrong address OR wrong access size after `LDXR`) fails closed with
    `.Exception "CONSTRAINED UNPREDICTABLE mismatched STXR"`. -/
theorem ldxr_mismatched_stxr_addr_and_size_fail_closed :
    let sAddr0 := mkExclState [ldxrW2X1Word, stxrW0W3X4Word] []
    let sAddr1 := execInstPure (.ldxr .W32 false .x1 .x2) sAddr0
    let sAddr2 := execInstPure (.stxr .W32 false .x0 .x4 .x3) sAddr1
    let sSize0 := mkExclState [ldxrW2X1Word, stxrW0X3X1Word] []
    let sSize1 := execInstPure (.ldxr .W32 false .x1 .x2) sSize0
    let sSize2 := execInstPure (.stxr .X64 false .x0 .x1 .x3) sSize1
    Step Program.pureMem sAddr0 sAddr1 ∧
    Step Program.pureMem sAddr1 sAddr2 ∧
    sAddr2.status = .Exception "CONSTRAINED UNPREDICTABLE mismatched STXR" ∧
    Step Program.pureMem sSize0 sSize1 ∧
    Step Program.pureMem sSize1 sSize2 ∧
    sSize2.status = .Exception "CONSTRAINED UNPREDICTABLE mismatched STXR" := by
  dsimp only
  refine ⟨step_of_pure (.ldxr .W32 false .x1 .x2) rfl (by decide) (by decide) rfl rfl,
    step_of_pure (.stxr .W32 false .x0 .x4 .x3) (by decide) (by decide) (by decide) (by decide) rfl,
    by decide,
    step_of_pure (.ldxr .W32 false .x1 .x2) rfl (by decide) (by decide) rfl rfl,
    step_of_pure (.stxr .X64 false .x0 .x1 .x3) (by decide) (by decide) (by decide) (by decide) rfl,
    by decide⟩

/-- Multi-thread `MtStep`: Thread 0 executes `LDXR` (setting `exclMon`), Thread 1 executes an
    overlapping `STR` (clearing Thread 0's `exclMon`), and Thread 0's subsequent `STXR` returns
    `Ws = 1` while preserving Thread 1's written value in shared memory. -/
theorem mt_ldxr_interfering_str_clears_exclMon :
    let codeMem := loadRxWords 0x10000#64 [ldxrW2X1Word, stxrW0W3X1Word, strW5X1Word] exclDataMem
    let t0 : ThreadState := {
      regs := (RegFile.empty.write 1#5 exclDataAddr).write 3#5 0xaabbccdd#64
      pc   := 0x10000#64
    }
    let t1 : ThreadState := {
      regs := (RegFile.empty.write 1#5 exclDataAddr).write 5#5 0x55667788#64
      pc   := 0x10008#64
    }
    let ms0 : MtState := {
      shared  := { mem := codeMem }
      threads := fun tid => if tid == 0 then some t0 else if tid == 1 then some t1 else none
    }
    let ms1 := execThreadPure ms0 0 t0 (.ldxr .W32 false .x1 .x2)
    let ms2 := execThreadPure ms1 1 t1 (.str .W32 .x5 (.Offset .x1 0#64))
    let t0AfterStr := (ms2.threads 0).getD {}
    let ms3 := execThreadPure ms2 0 t0AfterStr (.stxr .W32 false .x0 .x1 .x3)
    MtStep Program.pureMem ms0 0 ms1 ∧
    (ms1.threads 0).bind (·.exclMon) = some ⟨exclDataAddr, 4⟩ ∧
    MtStep Program.pureMem ms1 1 ms2 ∧
    (ms2.threads 0).bind (·.exclMon) = none ∧
    MtStep Program.pureMem ms2 0 ms3 ∧
    (ms3.threads 0).map (fun t => (t.regs.read 0#5).truncate 32) = some 1#32 ∧
    ms3.shared.mem.readSized .W32 false exclDataAddr = 0x55667788#64 := by
  intro codeMem t0 t1 ms0 ms1 ms2 t0AfterStr ms3
  have ht1InMs1 : ms1.threads 1 = some t1 := rfl
  have hsome0 : (ms2.threads 0).isSome = true := by decide
  have ht0InMs2 : ms2.threads 0 = some t0AfterStr := by
    cases h : ms2.threads 0 <;> simp_all [t0AfterStr]
  have hMp1 : (ms1.toThreadSingle t1).sve.pendingMovprfx = none := by decide
  have hMp2 : (ms2.toThreadSingle t0AfterStr).sve.pendingMovprfx = none := by decide
  refine ⟨MtStep.exec rfl rfl rfl rfl (by decide) (by decide) rfl,
    by decide,
    MtStep.exec (by decide) ht1InMs1 rfl rfl (by decide) (by decide)
      (by unfold execInst; rw [hMp1]; rfl),
    by decide,
    MtStep.exec (by decide) ht0InMs2 (by decide) (by decide) (by decide) (by decide)
      (by unfold execInst; rw [hMp2]; rfl),
    by decide, by decide⟩

/-! ## 4. SVE `MOVPRFX` Pairing Rules Under `Step` & `MtStep` -/

private def movprfxUnpredZ0Z1Word : BitVec 32 := 0x0420bc20#32
private def movprfxPredZ0SP0MZ1Word : BitVec 32 := 0x04912020#32
private def addZ0SP0Z0Z2Word : BitVec 32 := 0x04800040#32
private def addX0X0Imm1Word : BitVec 32 := 0x91000400#32
private def addZ3SP0Z3Z2Word : BitVec 32 := 0x04800043#32
private def addZ0SP1Z0Z2Word : BitVec 32 := 0x04800440#32
private def addZ0DP0Z0Z2Word : BitVec 32 := 0x04c00040#32
private def addZ0SP0Z0Z0Word : BitVec 32 := 0x04800000#32

private def mkMovprfxState (words : List (BitVec 32)) : State :=
  let z0Init : BitVec 2048 := 0xaaaaaaaa_bbbbbbbb_cccccccc_dddddddd#2048
  let z1Init : BitVec 2048 := 0x00000040_00000030_00000020_00000010#2048
  let z2Init : BitVec 2048 := 0x00000004_00000003_00000002_00000001#2048
  -- Active lanes 0 and 2 for 32-bit elements (bit 0 = lane 0, bit 8 = lane 2 in 16-byte VL=128).
  let p0Mask : BitVec 256 := 0x0101#256
  { ((((mkCodeState words).writeZReg 0#5 z0Init).writeZReg 1#5 z1Init).writeZReg 2#5 z2Init)
      |>.writePReg 0#4 p0Mask with cpu := CpuProfile.neoverseV2 }

/-- Legal unpredicated `MOVPRFX Z0, Z1` followed by `ADD Z0.S, P0/M, Z0.S, Z2.S` clears
    `pendingMovprfx = none` and computes the exact expected `Z0` result (active lanes 0 and 2
    summed from `Z1 + Z2`; inactive lanes 1 and 3 copied from `Z1`). -/
theorem movprfx_unpred_paired_add_succeeds :
    let s0 := mkMovprfxState [movprfxUnpredZ0Z1Word, addZ0SP0Z0Z2Word]
    let s1 := execInstPure (.sve (.movprfxUnpred 1#5 0#5)) s0
    let s2 := execInstPure (.sve (.intBinPred .S32 .add 0#3 2#5 0#5))
      { s1 with sve := { s1.sve with pendingMovprfx := none } }
    Step Program.pureMem s0 s1 ∧
    s1.sve.pendingMovprfx = some ⟨0#5, none⟩ ∧
    Step Program.pureMem s1 s2 ∧
    s2.sve.pendingMovprfx = none ∧
    s2.status = .Running ∧
    s2.readZReg 0#5 = 0x00000040_00000033_00000020_00000011#2048 := by
  dsimp only
  let s0 := mkMovprfxState [movprfxUnpredZ0Z1Word, addZ0SP0Z0Z2Word]
  let s1 := execInstPure (.sve (.movprfxUnpred 1#5 0#5)) s0
  let s2 := execInstPure (.sve (.intBinPred .S32 .add 0#3 2#5 0#5))
    { s1 with sve := { s1.sve with pendingMovprfx := none } }
  have h1Mp : s1.sve.pendingMovprfx = some ⟨0#5, none⟩ := by decide
  have h2Exec : execInst (.sve (.intBinPred .S32 .add 0#3 2#5 0#5)) s1 = .det s2 := by
    unfold execInst
    rw [h1Mp]
    rfl
  refine ⟨step_of_pure (.sve (.movprfxUnpred 1#5 0#5)) rfl (by decide) (by decide) rfl rfl,
    h1Mp,
    step_of_det (.sve (.intBinPred .S32 .add 0#3 2#5 0#5)) (by decide) (by decide) (by decide) h2Exec,
    by decide, by decide, by decide +kernel⟩

/-- Legal predicated `MOVPRFX Z0.S, P0/M, Z1.S` followed by matching
    `ADD Z0.S, P0/M, Z0.S, Z2.S` clears `pendingMovprfx = none` and produces the exact merged `Z0`
    result (active lanes 0 and 2 summed from `Z1 + Z2`; inactive lanes 1 and 3 preserved from
    initial `Z0`). -/
theorem movprfx_pred_paired_add_succeeds :
    let s0 := mkMovprfxState [movprfxPredZ0SP0MZ1Word, addZ0SP0Z0Z2Word]
    let s1 := execInstPure (.sve (.movprfxPred .S32 false 0#3 1#5 0#5)) s0
    let s2 := execInstPure (.sve (.intBinPred .S32 .add 0#3 2#5 0#5))
      { s1 with sve := { s1.sve with pendingMovprfx := none } }
    Step Program.pureMem s0 s1 ∧
    s1.sve.pendingMovprfx = some ⟨0#5, some (.S32, 0#3)⟩ ∧
    Step Program.pureMem s1 s2 ∧
    s2.sve.pendingMovprfx = none ∧
    s2.status = .Running ∧
    s2.readZReg 0#5 = 0xaaaaaaaa_00000033_cccccccc_00000011#2048 := by
  dsimp only
  let s0 := mkMovprfxState [movprfxPredZ0SP0MZ1Word, addZ0SP0Z0Z2Word]
  let s1 := execInstPure (.sve (.movprfxPred .S32 false 0#3 1#5 0#5)) s0
  let s2 := execInstPure (.sve (.intBinPred .S32 .add 0#3 2#5 0#5))
    { s1 with sve := { s1.sve with pendingMovprfx := none } }
  have h1Mp : s1.sve.pendingMovprfx = some ⟨0#5, some (.S32, 0#3)⟩ := by decide
  have h2Exec : execInst (.sve (.intBinPred .S32 .add 0#3 2#5 0#5)) s1 = .det s2 := by
    unfold execInst
    rw [h1Mp]
    rfl
  refine ⟨step_of_pure (.sve (.movprfxPred .S32 false 0#3 1#5 0#5)) rfl (by decide) (by decide) rfl rfl,
    h1Mp,
    step_of_det (.sve (.intBinPred .S32 .add 0#3 2#5 0#5)) (by decide) (by decide) (by decide) h2Exec,
    by decide, by decide, by decide +kernel⟩

/-- Helper: executing an invalid instruction after a pending `MOVPRFX` steps deterministically
    to `.Exception "CONSTRAINED UNPREDICTABLE MOVPRFX"`. -/
private theorem movprfx_invalid_follower_step (inst : Instr) (mp : PendingMovprfx) {s : State}
    (hrun : s.status = .Running)
    (hfetch : Program.pureMem.fetchState s = some inst)
    (hnotSvc : inst ≠ .system false 0#16)
    (hmp : s.sve.pendingMovprfx = some mp)
    (hinvalid : Sve.isValidMovprfxTarget mp inst = false) :
    Step Program.pureMem s (s.setStatus (.Exception "CONSTRAINED UNPREDICTABLE MOVPRFX")) := by
  refine step_of_det inst hrun hfetch hnotSvc ?_
  simp only [execInst, hmp, hinvalid, Bool.false_eq_true, ↓reduceIte]

/-- `MOVPRFX` followed by non-SVE `ADD X0, X0, #1`, mismatched `Zd`, mismatched `Pg`, mismatched
    element size, or aliased source `Zm = Zd` all fail closed with
    `.Exception "CONSTRAINED UNPREDICTABLE MOVPRFX"`. -/
theorem movprfx_illegal_followers_fail_closed :
    let sNonSve0 := mkMovprfxState [movprfxUnpredZ0Z1Word, addX0X0Imm1Word]
    let sNonSve1 := execInstPure (.sve (.movprfxUnpred 1#5 0#5)) sNonSve0
    let sBadZd0 := mkMovprfxState [movprfxPredZ0SP0MZ1Word, addZ3SP0Z3Z2Word]
    let sBadZd1 := execInstPure (.sve (.movprfxPred .S32 false 0#3 1#5 0#5)) sBadZd0
    let sBadPg0 := mkMovprfxState [movprfxPredZ0SP0MZ1Word, addZ0SP1Z0Z2Word]
    let sBadPg1 := execInstPure (.sve (.movprfxPred .S32 false 0#3 1#5 0#5)) sBadPg0
    let sBadEs0 := mkMovprfxState [movprfxPredZ0SP0MZ1Word, addZ0DP0Z0Z2Word]
    let sBadEs1 := execInstPure (.sve (.movprfxPred .S32 false 0#3 1#5 0#5)) sBadEs0
    let sAlias0 := mkMovprfxState [movprfxUnpredZ0Z1Word, addZ0SP0Z0Z0Word]
    let sAlias1 := execInstPure (.sve (.movprfxUnpred 1#5 0#5)) sAlias0
    Step Program.pureMem sNonSve0 sNonSve1 ∧
    Step Program.pureMem sNonSve1
      (sNonSve1.setStatus (.Exception "CONSTRAINED UNPREDICTABLE MOVPRFX")) ∧
    Step Program.pureMem sBadZd0 sBadZd1 ∧
    Step Program.pureMem sBadZd1
      (sBadZd1.setStatus (.Exception "CONSTRAINED UNPREDICTABLE MOVPRFX")) ∧
    Step Program.pureMem sBadPg0 sBadPg1 ∧
    Step Program.pureMem sBadPg1
      (sBadPg1.setStatus (.Exception "CONSTRAINED UNPREDICTABLE MOVPRFX")) ∧
    Step Program.pureMem sBadEs0 sBadEs1 ∧
    Step Program.pureMem sBadEs1
      (sBadEs1.setStatus (.Exception "CONSTRAINED UNPREDICTABLE MOVPRFX")) ∧
    Step Program.pureMem sAlias0 sAlias1 ∧
    Step Program.pureMem sAlias1
      (sAlias1.setStatus (.Exception "CONSTRAINED UNPREDICTABLE MOVPRFX")) := by
  dsimp only
  refine ⟨step_of_pure (.sve (.movprfxUnpred 1#5 0#5)) rfl (by decide) (by decide) rfl rfl,
    movprfx_invalid_follower_step (.addSubImm .W64 .ADD .x0 .x0 1#12 false) ⟨0#5, none⟩
      (by decide) (by decide) (by decide) (by decide) (by decide),
    step_of_pure (.sve (.movprfxPred .S32 false 0#3 1#5 0#5)) rfl (by decide) (by decide) rfl rfl,
    movprfx_invalid_follower_step (.sve (.intBinPred .S32 .add 0#3 2#5 3#5)) ⟨0#5, some (.S32, 0#3)⟩
      (by decide) (by decide) (by decide) (by decide) (by decide),
    step_of_pure (.sve (.movprfxPred .S32 false 0#3 1#5 0#5)) rfl (by decide) (by decide) rfl rfl,
    movprfx_invalid_follower_step (.sve (.intBinPred .S32 .add 1#3 2#5 0#5)) ⟨0#5, some (.S32, 0#3)⟩
      (by decide) (by decide) (by decide) (by decide) (by decide),
    step_of_pure (.sve (.movprfxPred .S32 false 0#3 1#5 0#5)) rfl (by decide) (by decide) rfl rfl,
    movprfx_invalid_follower_step (.sve (.intBinPred .D64 .add 0#3 2#5 0#5)) ⟨0#5, some (.S32, 0#3)⟩
      (by decide) (by decide) (by decide) (by decide) (by decide),
    step_of_pure (.sve (.movprfxUnpred 1#5 0#5)) rfl (by decide) (by decide) rfl rfl,
    movprfx_invalid_follower_step (.sve (.intBinPred .S32 .add 0#3 0#5 0#5)) ⟨0#5, none⟩
      (by decide) (by decide) (by decide) (by decide) (by decide)⟩

/-- `MOVPRFX` followed by `SVC #0` fails closed via `Step.exec_svc_movprfx` (single-thread) and
    `MtStep.exec_svc_movprfx` (multi-thread), and no alternative `Step` or `MtStep` transition can
    bypass the trap. -/
theorem movprfx_followed_by_svc_fails_closed_single_and_mt :
    let s0 := (mkMovprfxState [movprfxUnpredZ0Z1Word, svc0Word]).writeReg64 .x8 SYS_GETPID
    let s1 := execInstPure (.sve (.movprfxUnpred 1#5 0#5)) s0
    let s2Err := s1.setStatus (.Exception "CONSTRAINED UNPREDICTABLE MOVPRFX")
    let ms0 := MtState.ofSingle s0
    let ts0 := ThreadState.ofSingle s0
    let ms1 := execThreadPure ms0 mainTid ts0 (.sve (.movprfxUnpred 1#5 0#5))
    let ts1 := (ms1.threads mainTid).getD {}
    let ms2Err := ms1.applyThreadSingle mainTid ts1
      ((ms1.toThreadSingle ts1).setStatus (.Exception "CONSTRAINED UNPREDICTABLE MOVPRFX"))
      ts1.exclMon false
    Step Program.pureMem s0 s1 ∧
    Step Program.pureMem s1 s2Err ∧
    (∀ s', Step Program.pureMem s1 s' →
      s'.status = .Exception "CONSTRAINED UNPREDICTABLE MOVPRFX") ∧
    MtStep Program.pureMem ms0 mainTid ms1 ∧
    MtStep Program.pureMem ms1 mainTid ms2Err ∧
    ms2Err.shared.groupExit = some (.Exception "CONSTRAINED UNPREDICTABLE MOVPRFX") ∧
    (∀ ms', MtStep Program.pureMem ms1 mainTid ms' →
      ms'.shared.groupExit = some (.Exception "CONSTRAINED UNPREDICTABLE MOVPRFX")) := by
  dsimp only
  let s0 := (mkMovprfxState [movprfxUnpredZ0Z1Word, svc0Word]).writeReg64 .x8 SYS_GETPID
  let s1 := execInstPure (.sve (.movprfxUnpred 1#5 0#5)) s0
  let s2Err := s1.setStatus (.Exception "CONSTRAINED UNPREDICTABLE MOVPRFX")
  let ms0 := MtState.ofSingle s0
  let ts0 := ThreadState.ofSingle s0
  let ms1 := execThreadPure ms0 mainTid ts0 (.sve (.movprfxUnpred 1#5 0#5))
  let ts1 := (ms1.threads mainTid).getD {}
  let ms2Err := ms1.applyThreadSingle mainTid ts1
    ((ms1.toThreadSingle ts1).setStatus (.Exception "CONSTRAINED UNPREDICTABLE MOVPRFX"))
    ts1.exclMon false
  have hfetchS1 : Program.pureMem.fetchState s1 = some (.system false 0#16) := by decide
  have hmpS1 : s1.sve.pendingMovprfx.isSome = true := by decide
  have hts1InMs1 : ms1.threads mainTid = some ts1 := rfl
  have hfetchMs1 : Program.pureMem.fetchState (ms1.toThreadSingle ts1) =
      some (.system false 0#16) := by decide
  have hmpTs1 : ts1.sve.pendingMovprfx.isSome = true := by decide
  refine ⟨step_of_pure (.sve (.movprfxUnpred 1#5 0#5)) rfl (by decide) (by decide) rfl rfl,
    Step.exec_svc_movprfx (by decide) hfetchS1 hmpS1,
    ?_,
    MtStep.exec rfl rfl rfl rfl (by decide) (by decide) rfl,
    MtStep.exec_svc_movprfx (by decide) hts1InMs1 (by decide) (by decide) hfetchMs1 hmpTs1,
    rfl,
    ?_⟩
  · intro s' hstep
    cases hstep with
    | exec _ hf hnot _ =>
      rw [hfetchS1] at hf
      injection hf with hinst
      exact absurd hinst.symm hnot
    | exec_svc _ _ hno _ =>
      rw [hno] at hmpS1
      cases hmpS1
    | exec_svc_movprfx _ _ _ => rfl
    | halt_unmapped _ hf =>
      rw [hfetchS1] at hf
      cases hf
  · intro ms' hstep
    cases hstep with
    | exec _ htid _ _ hf hnot _ =>
      rw [hts1InMs1] at htid
      injection htid with hteq
      subst hteq
      rw [hfetchMs1] at hf
      injection hf with hinst
      exact absurd hinst.symm hnot
    | exec_svc _ htid _ _ _ hno _ =>
      rw [hts1InMs1] at htid
      injection htid with hteq
      subst hteq
      rw [hno] at hmpTs1
      cases hmpTs1
    | exec_svc_movprfx _ _ _ _ _ _ => rfl
    | halt_unmapped _ htid _ _ _ hf =>
      rw [hts1InMs1] at htid
      injection htid with hteq
      subst hteq
      rw [hfetchMs1] at hf
      cases hf
    | deliver_sig _ _ htid _ _ hnomp _ _ =>
      rw [hts1InMs1] at htid
      injection htid with hteq
      subst hteq
      rw [hnomp] at hmpTs1
      cases hmpTs1
    | exec_rt_sigreturn_trampoline _ _ htid _ _ hdepth _ _ =>
      rw [hts1InMs1] at htid
      injection htid with hteq
      subst hteq
      have h0 : ts1.sigTrampolineDepth = 0 := by decide
      rw [h0] at hdepth
      cases hdepth
    | futex_signal_wake _ _ htid _ hwait _ _ =>
      rw [hts1InMs1] at htid
      injection htid with hteq
      subst hteq
      have hnone : ts1.futexWait = none := by decide
      rw [hnone] at hwait
      cases hwait
    | futex_spurious_wake _ htid _ hwait _ _ =>
      rw [hts1InMs1] at htid
      injection htid with hteq
      subst hteq
      have hnone : ts1.futexWait = none := by decide
      rw [hnone] at hwait
      cases hwait
    | futex_deadlock_stutter _ htid _ hwait _ _ =>
      rw [hts1InMs1] at htid
      injection htid with hteq
      subst hteq
      have hnone : ts1.futexWait = none := by decide
      rw [hnone] at hwait
      cases hwait

/-! ## 5. `HINT` Whitelist -/

private def hintWord (imm : BitVec 7) : BitVec 32 :=
  0xd503201f#32 ||| (imm.zeroExtend 32 <<< 5)

/-- Pure architectural hints (`NOP` `#0`, `YIELD` `#1`, `SEV` `#4`, `SEVL` `#5`, `ESB` `#16`,
    `CSDB` `#20`, `BTI` `#32`/`#34`/`#36`/`#38`) decode cleanly and advance `PC` deterministically
    without mutating other state. -/
theorem hint_pure_architectural_advances_pc :
    ∀ imm ∈ ([0#7, 1#7, 4#7, 5#7, 16#7, 20#7, 32#7, 34#7, 36#7, 38#7] : List (BitVec 7)),
      let s := mkCodeState [hintWord imm]
      Step Program.pureMem s s.advancePC := by
  intro imm himm
  simp only [List.mem_cons, List.not_mem_nil, or_false] at himm
  rcases himm with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact step_of_det .nop rfl (by decide) (by decide) rfl
  · exact step_of_det (.hint 1#7) rfl (by decide) (by decide) rfl
  · exact step_of_det (.hint 4#7) rfl (by decide) (by decide) rfl
  · exact step_of_det (.hint 5#7) rfl (by decide) (by decide) rfl
  · exact step_of_det (.hint 16#7) rfl (by decide) (by decide) rfl
  · exact step_of_det (.hint 20#7) rfl (by decide) (by decide) rfl
  · exact step_of_det (.hint 32#7) rfl (by decide) (by decide) rfl
  · exact step_of_det (.hint 34#7) rfl (by decide) (by decide) rfl
  · exact step_of_det (.hint 36#7) rfl (by decide) (by decide) rfl
  · exact step_of_det (.hint 38#7) rfl (by decide) (by decide) rfl

/-- Side-effectful pointer-authentication / feature-check hints (`XPACLRI` `#7`, `PACIA1716` `#8`,
    `PACIASP` `#25`, `AUTIASP` `#29`, `PACM` `#39`, `CHKFEAT` `#40`) and unallocated `#15` decode
    to `.hint imm` and fail closed with `.Exception "unsupported HINT"`. -/
theorem hint_side_effectful_and_unallocated_fail_closed :
    ∀ imm ∈ ([7#7, 8#7, 15#7, 25#7, 29#7, 39#7, 40#7] : List (BitVec 7)),
      let s := mkCodeState [hintWord imm]
      decode (hintWord imm) = some (.hint imm) ∧
      execInst (.hint imm) s = .det (s.setStatus (.Exception "unsupported HINT")) ∧
      Step Program.pureMem s (s.setStatus (.Exception "unsupported HINT")) := by
  intro imm himm
  simp only [List.mem_cons, List.not_mem_nil, or_false] at himm
  rcases himm with rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact ⟨by decide, rfl, step_of_det (.hint 7#7) rfl (by decide) (by decide) rfl⟩
  · exact ⟨by decide, rfl, step_of_det (.hint 8#7) rfl (by decide) (by decide) rfl⟩
  · exact ⟨by decide, rfl, step_of_det (.hint 15#7) rfl (by decide) (by decide) rfl⟩
  · exact ⟨by decide, rfl, step_of_det (.hint 25#7) rfl (by decide) (by decide) rfl⟩
  · exact ⟨by decide, rfl, step_of_det (.hint 29#7) rfl (by decide) (by decide) rfl⟩
  · exact ⟨by decide, rfl, step_of_det (.hint 39#7) rfl (by decide) (by decide) rfl⟩
  · exact ⟨by decide, rfl, step_of_det (.hint 40#7) rfl (by decide) (by decide) rfl⟩

/-! ## 6. Hardware Cache-Line & `DC ZVA` Granule Parameterization (`.b64` vs. `.b128`) -/

private def mrsX0DczidWord : BitVec 32 := 0xd53b00e0#32
private def mrsX0CtrWord : BitVec 32 := 0xd53b0020#32
private def dcZvaX1Word : BitVec 32 := 0xd50b7421#32
private def dcCvauX1Word : BitVec 32 := 0xd50b7b21#32
private def dsbIshWord : BitVec 32 := 0xd5033b9f#32
private def icIvauX1Word : BitVec 32 := 0xd50b7521#32

private def cacheBufAddr : BitVec 64 := 0x20000#64

private def cacheBufMem : Memory :=
  mapRwFilled cacheBufAddr 0x100 0xaa#8 Mem.empty

/-- `MRS X0, DCZID_EL0` reads `4#64` under `CacheLineSize.b64` and `5#64` under
    `CacheLineSize.b128` (`DZP = 0`). -/
theorem mrs_dczid_el0_granule_parameterized :
    let s64 : State := { mkCodeState [mrsX0DczidWord] with cpu := { zvaGranule := .b64 } }
    let s64' := execInstPure (.sysReg true 0x5807#15 .x0) s64
    let s128 : State := { mkCodeState [mrsX0DczidWord] with cpu := { zvaGranule := .b128 } }
    let s128' := execInstPure (.sysReg true 0x5807#15 .x0) s128
    Step Program.pureMem s64 s64' ∧
    s64'.readReg64 .x0 = 4#64 ∧
    Step Program.pureMem s128 s128' ∧
    s128'.readReg64 .x0 = 5#64 := by
  dsimp only
  refine ⟨step_of_pure (.sysReg true 0x5807#15 .x0) rfl (by decide) (by decide) rfl rfl, by decide,
    step_of_pure (.sysReg true 0x5807#15 .x0) rfl (by decide) (by decide) rfl rfl, by decide⟩

/-- `MRS X0, CTR_EL0` reads `ctrEl0ValOf .b64` (`DminLine = IminLine = 4`) under `.b64` and
    `ctrEl0ValOf .b128` (`DminLine = IminLine = 5`) under `.b128`. -/
theorem mrs_ctr_el0_granule_parameterized :
    let s64 : State := { mkCodeState [mrsX0CtrWord] with cpu := { cacheLine := .b64 } }
    let s64' := execInstPure (.sysReg true 0x5801#15 .x0) s64
    let s128 : State := { mkCodeState [mrsX0CtrWord] with cpu := { cacheLine := .b128 } }
    let s128' := execInstPure (.sysReg true 0x5801#15 .x0) s128
    Step Program.pureMem s64 s64' ∧
    s64'.readReg64 .x0 = ctrEl0ValOf .b64 ∧
    (s64'.readReg64 .x0).extractLsb' 16 4 = 4#4 ∧
    (s64'.readReg64 .x0).extractLsb' 0 4 = 4#4 ∧
    Step Program.pureMem s128 s128' ∧
    s128'.readReg64 .x0 = ctrEl0ValOf .b128 ∧
    (s128'.readReg64 .x0).extractLsb' 16 4 = 5#4 ∧
    (s128'.readReg64 .x0).extractLsb' 0 4 = 5#4 := by
  dsimp only
  refine ⟨step_of_pure (.sysReg true 0x5801#15 .x0) rfl (by decide) (by decide) rfl rfl,
    by decide, by decide, by decide,
    step_of_pure (.sysReg true 0x5801#15 .x0) rfl (by decide) (by decide) rfl rfl,
    by decide, by decide, by decide⟩

/-- `DC ZVA, X1` zeroes bytes `[0..63]` (leaving byte `64` untouched) under `zvaGranule = .b64`,
    and zeroes bytes `[0..127]` (leaving byte `128` untouched) under `zvaGranule = .b128`. -/
theorem dc_zva_granule_parameterized :
    let s64 : State := { (mkCodeState [dcZvaX1Word] cacheBufMem).writeReg64 .x1 (cacheBufAddr + 17#64) with
      cpu := { zvaGranule := .b64 } }
    let s64' := execInstPure (.dcZva .x1) s64
    let s128 : State := { (mkCodeState [dcZvaX1Word] cacheBufMem).writeReg64 .x1 (cacheBufAddr + 17#64) with
      cpu := { zvaGranule := .b128 } }
    let s128' := execInstPure (.dcZva .x1) s128
    Step Program.pureMem s64 s64' ∧
    (∀ i : Fin 64, s64'.mem.read8 (cacheBufAddr + BitVec.ofNat 64 i.val) = 0#8) ∧
    s64'.mem.read8 (cacheBufAddr + 64#64) = 0xaa#8 ∧
    Step Program.pureMem s128 s128' ∧
    (∀ i : Fin 128, s128'.mem.read8 (cacheBufAddr + BitVec.ofNat 64 i.val) = 0#8) ∧
    s128'.mem.read8 (cacheBufAddr + 128#64) = 0xaa#8 := by
  dsimp only
  let s64 : State := { (mkCodeState [dcZvaX1Word] cacheBufMem).writeReg64 .x1 (cacheBufAddr + 17#64) with
    cpu := { zvaGranule := .b64 } }
  let s64' := execInstPure (.dcZva .x1) s64
  let s128 : State := { (mkCodeState [dcZvaX1Word] cacheBufMem).writeReg64 .x1 (cacheBufAddr + 17#64) with
    cpu := { zvaGranule := .b128 } }
  let s128' := execInstPure (.dcZva .x1) s128
  have hm64 : s64'.mem = simdStoreRegs .Q128 (fun _ => 0#128) 4 0#5 cacheBufAddr s64.mem := by
    have hea : s64.untagDataAddr (s64.readReg64 .x1) &&& s64.zvaGranule.alignMask = cacheBufAddr := by
      decide
    have hcw : s64.mem.canWrite cacheBufAddr 64 = true := by decide
    change ((if !(s64.mem.canWrite (s64.untagDataAddr (s64.readReg64 .x1) &&& s64.zvaGranule.alignMask) 64) then _
      else (s64.storeMem (simdStoreRegs .Q128 (fun _ => 0#128) 4 0#5
        (s64.untagDataAddr (s64.readReg64 .x1) &&& s64.zvaGranule.alignMask) s64.mem)).advancePC).mem) = _
    rw [hea, hcw]
    rfl
  have hm128 : s128'.mem = simdStoreRegs .Q128 (fun _ => 0#128) 8 0#5 cacheBufAddr s128.mem := by
    have hea : s128.untagDataAddr (s128.readReg64 .x1) &&& s128.zvaGranule.alignMask = cacheBufAddr := by
      decide
    have hcw : s128.mem.canWrite cacheBufAddr 128 = true := by decide
    change ((if !(s128.mem.canWrite (s128.untagDataAddr (s128.readReg64 .x1) &&& s128.zvaGranule.alignMask) 128) then _
      else (s128.storeMem (simdStoreRegs .Q128 (fun _ => 0#128) 8 0#5
        (s128.untagDataAddr (s128.readReg64 .x1) &&& s128.zvaGranule.alignMask) s128.mem)).advancePC).mem) = _
    rw [hea, hcw]
    rfl
  refine ⟨step_of_pure (.dcZva .x1) rfl (by decide) (by decide) rfl rfl,
    ?_, by rw [hm64]; decide,
    step_of_pure (.dcZva .x1) rfl (by decide) (by decide) rfl rfl,
    ?_, by rw [hm128]; decide⟩
  · rw [hm64]; decide +kernel
  · rw [hm128]; decide +kernel

/-- `DC CVAU` and `IC IVAU` clean/invalidate 64-byte lines under `cacheLine = .b64` (leaving
    byte `64` untouched) and 128-byte lines under `cacheLine = .b128` (updating bytes `[0..127]`
    and leaving byte `128` untouched). -/
theorem dc_cvau_and_ic_ivau_granule_parameterized :
    let dirtyBuf : BitVec 64 → ICacheState :=
      fun a => if (a - cacheBufAddr).toNat < 0x100 then .dirty else .synced
    let mkState (c : CacheLineSize) : State :=
      { (mkCodeState [dcCvauX1Word, dsbIshWord, icIvauX1Word] cacheBufMem).writeReg64 .x1
          (cacheBufAddr + 17#64) with
        cpu    := { cacheLine := c }
        icache := dirtyBuf }
    let s64_0 := mkState .b64
    let s64_1 := execInstPure (.dcCvau .x1) s64_0
    let s64_2 := execInstPure (.barrier 0xb#4 4#3) s64_1
    let s64_3 := execInstPure (.icIvau .x1) s64_2
    let s128_0 := mkState .b128
    let s128_1 := execInstPure (.dcCvau .x1) s128_0
    let s128_2 := execInstPure (.barrier 0xb#4 4#3) s128_1
    let s128_3 := execInstPure (.icIvau .x1) s128_2
    Step Program.pureMem s64_0 s64_1 ∧
    (∀ i : Fin 64, s64_1.icache (cacheBufAddr + BitVec.ofNat 64 i.val) = .dcCleaned) ∧
    s64_1.icache (cacheBufAddr + 64#64) = .dirty ∧
    Step Program.pureMem s64_1 s64_2 ∧
    Step Program.pureMem s64_2 s64_3 ∧
    (∀ i : Fin 64, s64_3.icache (cacheBufAddr + BitVec.ofNat 64 i.val) = .icInvalidated) ∧
    s64_3.icache (cacheBufAddr + 64#64) = .dirty ∧
    Step Program.pureMem s128_0 s128_1 ∧
    (∀ i : Fin 128, s128_1.icache (cacheBufAddr + BitVec.ofNat 64 i.val) = .dcCleaned) ∧
    s128_1.icache (cacheBufAddr + 128#64) = .dirty ∧
    Step Program.pureMem s128_1 s128_2 ∧
    Step Program.pureMem s128_2 s128_3 ∧
    (∀ i : Fin 128, s128_3.icache (cacheBufAddr + BitVec.ofNat 64 i.val) = .icInvalidated) ∧
    s128_3.icache (cacheBufAddr + 128#64) = .dirty := by
  intro dirtyBuf mkState s64_0 s64_1 s64_2 s64_3 s128_0 s128_1 s128_2 s128_3
  have hs64_1_eq : s64_1 = (s64_0.dcCvauLine cacheBufAddr).advancePC := by
    have hea : s64_0.untagDataAddr (s64_0.readReg64 .x1) &&& s64_0.cacheLine.alignMask = cacheBufAddr := by
      decide
    have hcr : s64_0.mem.canRead cacheBufAddr 64 = true := by decide
    change (if !(s64_0.mem.canRead (s64_0.untagDataAddr (s64_0.readReg64 .x1) &&& s64_0.cacheLine.alignMask) 64) then _
      else (s64_0.dcCvauLine (s64_0.untagDataAddr (s64_0.readReg64 .x1) &&& s64_0.cacheLine.alignMask)).advancePC) = _
    rw [hea, hcr]
    rfl
  have hs64_2_eq : s64_2 = s64_1.dsbIcache.advancePC := rfl
  have hs64_3_eq : s64_3 = (s64_2.icIvauLine cacheBufAddr).advancePC := by
    have hea : s64_2.untagDataAddr (s64_2.readReg64 .x1) &&& s64_2.cacheLine.alignMask = cacheBufAddr := by
      rw [hs64_2_eq, hs64_1_eq]; decide
    have hcr : s64_2.mem.canRead cacheBufAddr 64 = true := by
      rw [hs64_2_eq, hs64_1_eq]; decide
    have hcl : s64_2.cacheLine.bytes = 64 := by
      rw [hs64_2_eq, hs64_1_eq]; rfl
    change (if !(s64_2.mem.canRead (s64_2.untagDataAddr (s64_2.readReg64 .x1) &&& s64_2.cacheLine.alignMask) s64_2.cacheLine.bytes) then _
      else (s64_2.icIvauLine (s64_2.untagDataAddr (s64_2.readReg64 .x1) &&& s64_2.cacheLine.alignMask)).advancePC) = _
    rw [hea, hcl, hcr]
    rfl
  have hs128_1_eq : s128_1 = (s128_0.dcCvauLine cacheBufAddr).advancePC := by
    have hea : s128_0.untagDataAddr (s128_0.readReg64 .x1) &&& s128_0.cacheLine.alignMask = cacheBufAddr := by
      decide
    have hcr : s128_0.mem.canRead cacheBufAddr 128 = true := by decide
    change (if !(s128_0.mem.canRead (s128_0.untagDataAddr (s128_0.readReg64 .x1) &&& s128_0.cacheLine.alignMask) 128) then _
      else (s128_0.dcCvauLine (s128_0.untagDataAddr (s128_0.readReg64 .x1) &&& s128_0.cacheLine.alignMask)).advancePC) = _
    rw [hea, hcr]
    rfl
  have hs128_2_eq : s128_2 = s128_1.dsbIcache.advancePC := rfl
  have hs128_3_eq : s128_3 = (s128_2.icIvauLine cacheBufAddr).advancePC := by
    have hea : s128_2.untagDataAddr (s128_2.readReg64 .x1) &&& s128_2.cacheLine.alignMask = cacheBufAddr := by
      rw [hs128_2_eq, hs128_1_eq]; decide
    have hcr : s128_2.mem.canRead cacheBufAddr 128 = true := by
      rw [hs128_2_eq, hs128_1_eq]; decide
    have hcl : s128_2.cacheLine.bytes = 128 := by
      rw [hs128_2_eq, hs128_1_eq]; rfl
    change (if !(s128_2.mem.canRead (s128_2.untagDataAddr (s128_2.readReg64 .x1) &&& s128_2.cacheLine.alignMask) s128_2.cacheLine.bytes) then _
      else (s128_2.icIvauLine (s128_2.untagDataAddr (s128_2.readReg64 .x1) &&& s128_2.cacheLine.alignMask)).advancePC) = _
    rw [hea, hcl, hcr]
    rfl
  have hic64_1 : ∀ a, s64_1.icache a =
      if (a - cacheBufAddr).toNat < 64 then (dirtyBuf a).onDcCvau else dirtyBuf a := by
    intro a; rw [hs64_1_eq]; rfl
  have hic64_3 : ∀ a, s64_3.icache a =
      if (a - cacheBufAddr).toNat < 64 then
        ((if (a - cacheBufAddr).toNat < 64 then (dirtyBuf a).onDcCvau else dirtyBuf a).onDsb).onIcIvau
      else
        (if (a - cacheBufAddr).toNat < 64 then (dirtyBuf a).onDcCvau else dirtyBuf a).onDsb := by
    intro a; rw [hs64_3_eq, hs64_2_eq, hs64_1_eq]; rfl
  have hic128_1 : ∀ a, s128_1.icache a =
      if (a - cacheBufAddr).toNat < 128 then (dirtyBuf a).onDcCvau else dirtyBuf a := by
    intro a; rw [hs128_1_eq]; rfl
  have hic128_3 : ∀ a, s128_3.icache a =
      if (a - cacheBufAddr).toNat < 128 then
        ((if (a - cacheBufAddr).toNat < 128 then (dirtyBuf a).onDcCvau else dirtyBuf a).onDsb).onIcIvau
      else
        (if (a - cacheBufAddr).toNat < 128 then (dirtyBuf a).onDcCvau else dirtyBuf a).onDsb := by
    intro a; rw [hs128_3_eq, hs128_2_eq, hs128_1_eq]; rfl
  refine ⟨step_of_pure (.dcCvau .x1) rfl (by decide) (by decide) rfl rfl,
    ?_, by rw [hic64_1]; decide,
    step_of_pure (.barrier 0xb#4 4#3) (by rw [hs64_1_eq]; rfl) (by rw [hs64_1_eq]; decide)
      (by decide) (by rw [hs64_1_eq]; rfl) rfl,
    step_of_pure (.icIvau .x1) (by rw [hs64_2_eq, hs64_1_eq]; rfl)
      (by rw [hs64_2_eq, hs64_1_eq]; decide) (by decide) (by rw [hs64_2_eq, hs64_1_eq]; rfl) rfl,
    ?_, by rw [hic64_3]; decide,
    step_of_pure (.dcCvau .x1) rfl (by decide) (by decide) rfl rfl,
    ?_, by rw [hic128_1]; decide,
    step_of_pure (.barrier 0xb#4 4#3) (by rw [hs128_1_eq]; rfl) (by rw [hs128_1_eq]; decide)
      (by decide) (by rw [hs128_1_eq]; rfl) rfl,
    step_of_pure (.icIvau .x1) (by rw [hs128_2_eq, hs128_1_eq]; rfl)
      (by rw [hs128_2_eq, hs128_1_eq]; decide) (by decide) (by rw [hs128_2_eq, hs128_1_eq]; rfl) rfl,
    ?_, by rw [hic128_3]; decide⟩
  · intro i; rw [hic64_1]; revert i; decide
  · intro i; rw [hic64_3]; revert i; decide
  · intro i; rw [hic128_1]; revert i; decide
  · intro i; rw [hic128_3]; revert i; decide

end Arm64.Testing.Regression.IsaNondetSoundness
