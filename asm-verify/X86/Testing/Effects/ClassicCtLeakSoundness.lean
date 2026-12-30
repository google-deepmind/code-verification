/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

import X86.Trusted.Linux.Effects
import X86.Testing.Effects.FootprintSoundness

/-!
# Vendor-Neutral `.classicCt` Leakage Soundness Proofs (`X86.Testing.Effects.ClassicCtLeakSoundness`)

Mechanically verifies the soundness invariants of `X86.classicCtLeakVals` and `X86.instEffects`
(`X86.Trusted.Linux.Effects`) across **all 81** `X86.Instr` constructors:
1. **Zero `undefFlags` self-divergence** (`classicCtLeakVals_flag_invariance`,
   `classicCtLeakVals_af_invariant`, `instEffects_af_invariant`): `classicCtLeakVals` never reads
   `AF`, `PF`, `ZF`, `SF`, or `OF` (reading at most `DF`, plus `CF` on `lockAlu .adc`/`.sbb`), so
   architecturally undefined status flags cannot cause `.classicCt` traces to self-diverge.
2. **Zero phantom memory reads** (`classicCtLeakVals_read_footprint`,
   `instEffects_non_syscall_read_footprint`): every memory byte observed by `classicCtLeakVals`
   (and by `.divOp` in `instEffectsBase`) lies strictly inside
   `InReadFootprint (instEffectsBase ...)`. Includes direct witnesses for unaligned
   `.sseShiftReg`, faulting-`rsi` `.cmps`, non-register memory `.bitTest`, and faulting atomics.
3. **Fail-closed `.varTime` coverage** (`varTime_ops_emit_varTime_and_reject_ct`): all 10 scalar
   floating-point / `MXCSR` constructors and `RCL`/`RCR` emit `Effect.varTime`, yield
   `ctTrace? = none`, and never satisfy `ctTraceEquiv`.
4. **Integer division completeness** (`div_idiv_captures_full_operands`): `DIV`/`IDIV` captures
   the exact width, signedness, full dividend (including `RDX` for `.W16`/`.D32`/`.Q64`), and
   divisor via `.divOp`.
5. **Exact timing-relevant operand exposure & secret non-leakage**: verifies every
   `classicCtLeakVals` class (`BSF`/`BSR`/`TZCNT`/`LZCNT`/`POPCNT`, variable-count shifts
   `.shift`/`.shld`/`.shrd`, `.sseShiftReg`, memory `.bitTest`, `MOVS`/`STOS`/`SCAS`/`CMPS`, and
   atomics `XCHG`/`CMPXCHG`/`XADD`/`LOCK *`) exposes the exact timing-relevant operands while
   never leaking non-timing secret operands (e.g., `dst` of `SHL cl`, shifted lanes of
   `.sseShiftReg`, or target word of memory `.bitTest`).
-/

set_option autoImplicit false


namespace X86.Testing.Effects.ClassicCtLeakSoundness

open X86
open X86.Testing.Effects.FootprintSoundness

/-! ## 1. `ctTrace?` & `Effect.varTime` Helper Lemmas -/

private theorem ctEffect?_eq_none_iff {e : Effect} :
    ctEffect? e = none ↔ e = .varTime := by
  cases e with
  | varTime => simp [ctEffect?]
  | syscall ev =>
    cases ev with
    | write _ data _ => cases data <;> simp [ctEffect?]
    | pwrite64 _ data _ _ => cases data <;> simp [ctEffect?]
    | sendto _ data _ _ _ => cases data <;> simp [ctEffect?]
    | recvfrom _ data _ _ _ => cases data <;> simp [ctEffect?]
    | _ => simp [ctEffect?]
  | _ => simp [ctEffect?]

/-- `ctTrace? effs = none` whenever `Effect.varTime ∈ effs`. -/
theorem ctTrace?_eq_none_of_mem_varTime {effs : List Effect} (hmem : Effect.varTime ∈ effs) :
    ctTrace? effs = none := by
  induction effs with
  | nil => cases hmem
  | cons e es ih =>
    simp only [ctTrace?, List.mapM_cons]
    rcases List.mem_cons.mp hmem with rfl | htail
    · simp [ctEffect?]
    · cases he : ctEffect? e with
      | none => rfl
      | some e' =>
        have hnone := ih htail
        simp only [ctTrace?] at hnone
        rw [hnone]; rfl

/-- No trace containing `Effect.varTime` can satisfy `ctTraceEquiv` (even with itself). -/
theorem not_ctTraceEquiv_of_mem_varTime {tr₁ tr₂ : List Effect} (hmem : Effect.varTime ∈ tr₁) :
    ¬ ctTraceEquiv tr₁ tr₂ := by
  rintro ⟨t, h1, _⟩
  rw [ctTrace?_eq_none_of_mem_varTime hmem] at h1
  cases h1

/-! ## 2. Zero `undefFlags` Self-Divergence (All 81 `X86.Instr` Constructors) -/

@[local simp] private theorem setRFlags_mem (s : State) (f' : RFlags) :
    (s.setRFlags f').mem = s.mem := rfl
@[local simp] private theorem setRFlags_rflags (s : State) (f' : RFlags) :
    (s.setRFlags f').rflags = f' := rfl
@[local simp] private theorem setRFlags_readReg64 (s : State) (f' : RFlags) (r : Reg64) :
    (s.setRFlags f').readReg64 r = s.readReg64 r := rfl
@[local simp] private theorem setRFlags_readReg32 (s : State) (f' : RFlags) (r : Reg64) :
    (s.setRFlags f').readReg32 r = s.readReg32 r := rfl
@[local simp] private theorem setRFlags_cpu (s : State) (f' : RFlags) :
    (s.setRFlags f').cpu = s.cpu := rfl
@[local simp] private theorem setRFlags_readReg8 (s : State) (f' : RFlags) (r : Reg8) :
    (s.setRFlags f').readReg8 r = s.readReg8 r := rfl
@[local simp] private theorem setRFlags_readRegSize (s : State) (f' : RFlags) (sz : OpSize) (r : Reg64) :
    (s.setRFlags f').readRegSize sz r = s.readRegSize sz r := rfl
@[local simp] private theorem setRFlags_evalAddr (s : State) (f' : RFlags) (a : MemAddr) (l : Nat) :
    evalAddr (s.setRFlags f') a l = evalAddr s a l := rfl
@[local simp] private theorem setRFlags_readRmOperand (s : State) (f' : RFlags) (sz : OpSize) (rm : RmOperand) (l : Nat) :
    readRmOperand (s.setRFlags f') sz rm l = readRmOperand s sz rm l := by cases rm <;> rfl
@[local simp] private theorem setRFlags_readOperand (s : State) (f' : RFlags) (sz : OpSize) (op : Operand) (l : Nat) :
    readOperand (s.setRFlags f') sz op l = readOperand s sz op l := by cases op <;> rfl
@[local simp] private theorem setRFlags_readXmmRm128 (s : State) (f' : RFlags) (op : XmmRm) (l : Nat) (al : Bool) :
    readXmmRm128 (s.setRFlags f') op l al = readXmmRm128 s op l al := by cases op <;> rfl
@[local simp] private theorem setRFlags_bitTestMemAddr (s : State) (f' : RFlags) (sz : OpSize) (addr : MemAddr) (bit : Operand) (l : Nat) :
    bitTestMemAddr (s.setRFlags f') sz addr bit l = bitTestMemAddr s sz addr bit l := by cases bit <;> rfl

@[local simp] private theorem setMem_mem_aux (s : State) (m : Memory) :
    (s.setMem m).mem = m := rfl
@[local simp] private theorem setMem_rflags_aux (s : State) (m : Memory) :
    (s.setMem m).rflags = s.rflags := rfl
@[local simp] private theorem setMem_readReg64_aux (s : State) (m : Memory) (r : Reg64) :
    (s.setMem m).readReg64 r = s.readReg64 r := rfl
@[local simp] private theorem setMem_readReg32_aux (s : State) (m : Memory) (r : Reg64) :
    (s.setMem m).readReg32 r = s.readReg32 r := rfl
@[local simp] private theorem setMem_readReg16_aux (s : State) (m : Memory) (r : Reg64) :
    (s.setMem m).readReg16 r = s.readReg16 r := rfl
@[local simp] private theorem setMem_readReg8_aux (s : State) (m : Memory) (r : Reg8) :
    (s.setMem m).readReg8 r = s.readReg8 r := rfl
@[local simp] private theorem setMem_readRegSize_aux (s : State) (m : Memory) (sz : OpSize) (r : Reg64) :
    (s.setMem m).readRegSize sz r = s.readRegSize sz r := rfl
@[local simp] private theorem setMem_evalAddr_aux (s : State) (m : Memory) (a : MemAddr) (l : Nat) :
    evalAddr (s.setMem m) a l = evalAddr s a l := rfl
@[local simp] private theorem setMem_cpu_aux (s : State) (m : Memory) :
    (s.setMem m).cpu = s.cpu := rfl

/-- `classicCtLeakVals` depends on `s.rflags` ONLY via `df` (and `cf` on `lockAlu .adc`/`.sbb`),
    never on `af`, `pf`, `zf`, `sf`, or `of`. -/
theorem classicCtLeakVals_flag_invariance (inst : Instr) (insnLen : Nat) (s : State) (f' : RFlags)
    (hdf : s.rflags.df = f'.df) (hcf : s.rflags.cf = f'.cf) :
    classicCtLeakVals s inst insnLen = classicCtLeakVals (s.setRFlags f') inst insnLen := by
  cases inst with
  | movs _ _ | stos _ _ | lods _ _ | scas _ _ | cmps _ _ =>
    all_goals
      dsimp only [classicCtLeakVals]; simp only [dfBit, hdf, memDataVal, setRFlags_mem, setRFlags_rflags, setRFlags_readReg64, setRFlags_readRegSize]
      rfl
  | lockAlu op sz addr src =>
    dsimp only [classicCtLeakVals]; simp only [cfBit, hcf, setRFlags_mem, setRFlags_rflags, setRFlags_evalAddr, setRFlags_readOperand]
    rfl
  | lockBitTest _ sz addr bit =>
    dsimp only [classicCtLeakVals]; simp only [memDataVal, setRFlags_mem, setRFlags_bitTestMemAddr, setRFlags_readRegSize]
  | sseShiftReg _ _ src =>
    dsimp only [classicCtLeakVals]; simp only [setRFlags_readXmmRm128]
  | vexShiftReg _ _ _ _ src2 =>
    dsimp only [classicCtLeakVals]; simp only [setRFlags_cpu, setRFlags_readXmmRm128]
  | bsf _ _ _ | bsr _ _ _ | tzcnt _ _ _ | lzcnt _ _ _ | popcnt _ _ _
  | pdep _ _ _ _ | pext _ _ _ _ | cpuid | xgetbv
  | xchg _ _ _ | cmpxchg _ _ _ | cmpxchg16b _ | lockCmpxchg16b _
  | xadd _ _ _ | lockCmpxchg _ _ _ | lockXadd _ _ _ | xchgMem _ _ _ =>
    all_goals
      dsimp only [classicCtLeakVals]; simp only [rmDataVals, setRFlags_mem, setRFlags_cpu, setRFlags_evalAddr, setRFlags_readRmOperand, setRFlags_readReg64, setRFlags_readReg32, setRFlags_readRegSize]
      try rfl
  | shift _ _ _ _ | shld _ _ _ _ | shrd _ _ _ _ =>
    all_goals (dsimp only [classicCtLeakVals]; simp only [shiftCntVals, setRFlags_readReg8])
  | _ =>
    all_goals rfl

/-- Outside `.lockAlu .adc`/`.sbb`, `classicCtLeakVals` is invariant even under arbitrary `CF` changes. -/
theorem classicCtLeakVals_cf_invariant (inst : Instr) (insnLen : Nat) (s : State) (f' : RFlags)
    (hdf : s.rflags.df = f'.df)
    (hnot : ∀ sz addr src, inst ≠ .lockAlu .adc sz addr src ∧ inst ≠ .lockAlu .sbb sz addr src) :
    classicCtLeakVals s inst insnLen = classicCtLeakVals (s.setRFlags f') inst insnLen := by
  cases inst with
  | lockAlu op sz addr src =>
    have hne := hnot sz addr src
    have hfalse : (op == .adc || op == .sbb) = false := by
      cases op with
      | adc => exact absurd rfl hne.1
      | sbb => exact absurd rfl hne.2
      | add | sub | cmp | and | or | xor => rfl
    dsimp only [classicCtLeakVals]; simp only [hfalse, Bool.false_eq_true, ↓reduceIte, setRFlags_mem, setRFlags_evalAddr, setRFlags_readOperand]
  | movs _ _ | stos _ _ | lods _ _ | scas _ _ | cmps _ _ =>
    all_goals
      dsimp only [classicCtLeakVals]; simp only [dfBit, hdf, memDataVal, setRFlags_mem, setRFlags_rflags, setRFlags_readReg64, setRFlags_readRegSize]
      rfl
  | lockBitTest _ sz addr bit =>
    dsimp only [classicCtLeakVals]; simp only [memDataVal, setRFlags_mem, setRFlags_bitTestMemAddr, setRFlags_readRegSize]
  | sseShiftReg _ _ src =>
    dsimp only [classicCtLeakVals]; simp only [setRFlags_readXmmRm128]
  | vexShiftReg _ _ _ _ src2 =>
    dsimp only [classicCtLeakVals]; simp only [setRFlags_cpu, setRFlags_readXmmRm128]
  | bsf _ _ _ | bsr _ _ _ | tzcnt _ _ _ | lzcnt _ _ _ | popcnt _ _ _
  | pdep _ _ _ _ | pext _ _ _ _ | cpuid | xgetbv
  | xchg _ _ _ | cmpxchg _ _ _ | cmpxchg16b _ | lockCmpxchg16b _
  | xadd _ _ _ | lockCmpxchg _ _ _ | lockXadd _ _ _ | xchgMem _ _ _ =>
    all_goals
      dsimp only [classicCtLeakVals]; simp only [rmDataVals, setRFlags_mem, setRFlags_cpu, setRFlags_evalAddr, setRFlags_readRmOperand, setRFlags_readReg64, setRFlags_readReg32, setRFlags_readRegSize]
      try rfl
  | shift _ _ _ _ | shld _ _ _ _ | shrd _ _ _ _ =>
    all_goals (dsimp only [classicCtLeakVals]; simp only [shiftCntVals, setRFlags_readReg8])
  | _ =>
    all_goals rfl

/-- Universal `AF`-invariance of `classicCtLeakVals`: flipping the auxiliary carry flag `AF`
    (undefined on bitwise logic, shifts, multiplies, bit-tests, and bit-scans) never alters
    `classicCtLeakVals`. -/
theorem classicCtLeakVals_af_invariant (inst : Instr) (insnLen : Nat) (s : State) (af' : Bool) :
    classicCtLeakVals s inst insnLen =
      classicCtLeakVals (s.setRFlags { s.rflags with af := af' }) inst insnLen :=
  classicCtLeakVals_flag_invariance inst insnLen s { s.rflags with af := af' } rfl rfl

/-- Universal `AF`-invariance of `instEffects` across **all 81** `X86.Instr` constructors
    (including `.jccRel`, since no x86-64 condition code tests `AF`, and `.syscall`, since
    `linuxSvcEffects` never inspects `s.rflags`). -/
theorem instEffects_af_invariant (inst : Instr) (insnLen : Nat) (s s' : State) (af' : Bool) :
    instEffects s s' inst insnLen =
      instEffects (s.setRFlags { s.rflags with af := af' }) s' inst insnLen := by
  have hleak := classicCtLeakVals_af_invariant inst insnLen s af'
  have hbase : instEffectsBase s s' inst insnLen =
      instEffectsBase (s.setRFlags { s.rflags with af := af' }) s' inst insnLen := by
    let sf := s.setRFlags { s.rflags with af := af' }
    have hcpu_af : sf.cpu = s.cpu := rfl
    have hmem_af : sf.mem = s.mem := rfl
    have hev_af : ∀ addr, evalAddr sf addr insnLen = evalAddr s addr insnLen := fun _ => rfl
    have hkm_af : ∀ k, sf.readKMask k = s.readKMask k := fun _ => rfl
    have hact_af : ∀ mask n, evexAnyActiveMask sf mask n = evexAnyActiveMask s mask n := fun _ _ => rfl
    have hefr_af : ∀ w elem mask fs reqAl (src : ZmmRm),
        evexFullReadEff s insnLen w elem mask fs reqAl src =
        evexFullReadEff sf insnLen w elem mask fs reqAl src := by
      intro w elem mask fs reqAl src
      cases src with
      | reg _ => rfl
      | mem addr =>
        unfold evexFullReadEff; dsimp only
        rw [hev_af, hact_af, hkm_af]
        split
        · rfl
        · split
          · split
            · rfl
            · rfl
          · split
            · rfl
            · split; · rfl
              have hgo : ∀ (k i : Nat), w.bytes / elem.bytes - i = k →
                  evexFullReadEff.go s elem (evalAddr s addr insnLen) (w.bytes / elem.bytes)
                    (s.readKMask mask.mask) i =
                  evexFullReadEff.go sf elem (evalAddr s addr insnLen) (w.bytes / elem.bytes)
                    (s.readKMask mask.mask) i := by
                intro k; induction k with
                | zero =>
                  intro i hk; have hge : ¬ (i < w.bytes / elem.bytes) := by omega
                  rw [evexFullReadEff.go.eq_def s, evexFullReadEff.go.eq_def sf]; simp [hge]
                | succ k ih =>
                  intro i hk; have hlt : i < w.bytes / elem.bytes := by omega
                  rw [evexFullReadEff.go.eq_def s, evexFullReadEff.go.eq_def sf]
                  simp only [hlt, ↓reduceDIte]
                  have hnext := ih (i + 1) (by omega)
                  by_cases hm : (s.readKMask mask.mask).getLsbD i = true
                  · simp only [hm, ↓reduceIte, hmem_af]
                    cases s.mem.canRead _ _ <;> simp [hnext]
                  · have hmF := Bool.eq_false_iff.mpr hm
                    simp only [hmF, Bool.false_eq_true, ↓reduceIte]; exact hnext
              exact hgo (w.bytes / elem.bytes) 0 (Nat.sub_zero _)
    have hepr_af : ∀ nBytes elem mask fs (src : ZmmRm),
        evexPartialReadEff s insnLen nBytes elem mask fs src =
        evexPartialReadEff sf insnLen nBytes elem mask fs src := by
      intro nBytes elem mask fs src
      cases src with
      | reg _ => rfl
      | mem addr =>
        unfold evexPartialReadEff; dsimp only
        rw [hev_af, hkm_af, hact_af]
        split
        · rfl
        · split; · rfl
          have hgo : ∀ (k i : Nat), nBytes / elem.bytes - i = k →
              evexPartialReadEff.go s elem (evalAddr s addr insnLen) (nBytes / elem.bytes)
                (s.readKMask mask.mask) i =
              evexPartialReadEff.go sf elem (evalAddr s addr insnLen) (nBytes / elem.bytes)
                (s.readKMask mask.mask) i := by
            intro k; induction k with
            | zero =>
              intro i hk; have hge : ¬ (i < nBytes / elem.bytes) := by omega
              rw [evexPartialReadEff.go.eq_def s, evexPartialReadEff.go.eq_def sf]; simp [hge]
            | succ k ih =>
              intro i hk; have hlt : i < nBytes / elem.bytes := by omega
              rw [evexPartialReadEff.go.eq_def s, evexPartialReadEff.go.eq_def sf]
              simp only [hlt, ↓reduceDIte]
              have hnext := ih (i + 1) (by omega)
              by_cases hm : (s.readKMask mask.mask).getLsbD i = true
              · simp only [hm, ↓reduceIte, hmem_af]
                cases s.mem.canRead _ _ <;> simp [hnext]
              · have hmF := Bool.eq_false_iff.mpr hm
                simp only [hmF, Bool.false_eq_true, ↓reduceIte]; exact hnext
          exact hgo (nBytes / elem.bytes) 0 (Nat.sub_zero _)
    have hebr_af : ∀ totalBytes chunkBytes elem mask (src : ZmmRm),
        evexBroadcastReadEff s insnLen totalBytes chunkBytes elem mask src =
        evexBroadcastReadEff sf insnLen totalBytes chunkBytes elem mask src := by
      intro totalBytes chunkBytes elem mask src
      cases src with
      | reg _ => rfl
      | mem addr =>
        unfold evexBroadcastReadEff; dsimp only
        rw [hev_af, hkm_af, hact_af]
        split
        · rfl
        · split; · rfl
          have hgo : ∀ (k i : Nat), chunkBytes / elem.bytes - i = k →
              evexBroadcastReadEff.go s elem (evalAddr s addr insnLen) (chunkBytes / elem.bytes)
                (totalBytes / chunkBytes) (s.readKMask mask.mask) i =
              evexBroadcastReadEff.go sf elem (evalAddr s addr insnLen) (chunkBytes / elem.bytes)
                (totalBytes / chunkBytes) (s.readKMask mask.mask) i := by
            intro k; induction k with
            | zero =>
              intro i hk; have hge : ¬ (i < chunkBytes / elem.bytes) := by omega
              rw [evexBroadcastReadEff.go.eq_def s, evexBroadcastReadEff.go.eq_def sf]; simp [hge]
            | succ k ih =>
              intro i hk; have hlt : i < chunkBytes / elem.bytes := by omega
              rw [evexBroadcastReadEff.go.eq_def s, evexBroadcastReadEff.go.eq_def sf]
              simp only [hlt, ↓reduceDIte]
              have hnext := ih (i + 1) (by omega)
              by_cases hm : evexBroadcastReadEff.anyCopyActive (chunkBytes / elem.bytes)
                  (totalBytes / chunkBytes) (s.readKMask mask.mask) i 0 = true
              · simp only [hm, ↓reduceIte, hmem_af]
                cases s.mem.canRead _ _ <;> simp [hnext]
              · have hmF := Bool.eq_false_iff.mpr hm
                simp only [hmF, Bool.false_eq_true, ↓reduceIte]; exact hnext
          exact hgo (chunkBytes / elem.bytes) 0 (Nat.sub_zero _)
    have hemw_af : ∀ nBytes elem mask reqAl alignMask (addr : MemAddr),
        evexMaskedWriteEff s insnLen nBytes elem mask reqAl alignMask addr =
        evexMaskedWriteEff sf insnLen nBytes elem mask reqAl alignMask addr := by
      intro nBytes elem mask reqAl alignMask addr
      unfold evexMaskedWriteEff; dsimp only
      rw [hev_af, hkm_af, hact_af]
      split
      · rfl
      · split
        · rfl
        · split; · rfl
          have hgo : ∀ (k i : Nat), nBytes / elem.bytes - i = k →
              evexMaskedWriteEff.go s elem (evalAddr s addr insnLen) (nBytes / elem.bytes)
                (s.readKMask mask.mask) i =
              evexMaskedWriteEff.go sf elem (evalAddr s addr insnLen) (nBytes / elem.bytes)
                (s.readKMask mask.mask) i := by
            intro k; induction k with
            | zero =>
              intro i hk; have hge : ¬ (i < nBytes / elem.bytes) := by omega
              rw [evexMaskedWriteEff.go.eq_def s, evexMaskedWriteEff.go.eq_def sf]; simp [hge]
            | succ k ih =>
              intro i hk; have hlt : i < nBytes / elem.bytes := by omega
              rw [evexMaskedWriteEff.go.eq_def s, evexMaskedWriteEff.go.eq_def sf]
              simp only [hlt, ↓reduceDIte]
              have hnext := ih (i + 1) (by omega)
              by_cases hm : (s.readKMask mask.mask).getLsbD i = true
              · simp only [hm, ↓reduceIte, hmem_af]
                cases s.mem.canWrite _ _ <;> simp [hnext]
              · have hmF := Bool.eq_false_iff.mpr hm
                simp only [hmF, Bool.false_eq_true, ↓reduceIte]; exact hnext
          exact hgo (nBytes / elem.bytes) 0 (Nat.sub_zero _)
    change instEffectsBase s s' inst insnLen = instEffectsBase sf s' inst insnLen
    cases inst with
    | jccRel cc _ =>
      cases cc <;> rfl
    | bitTest _ _ dst bit =>
      cases dst <;> cases bit <;> rfl
    | lockBitTest _ _ _ bit =>
      cases bit <;> rfl
    | mulDiv op sz src =>
      cases op <;> cases src <;> rfl
    | syscall =>
      rfl
    | vexMaskmovLoad w kind _ mask addr =>
      dsimp only [instEffectsBase]; simp only [vexMaskmovLoadEff]
      have hev : evalAddr (s.setRFlags { s.rflags with af := af' }) addr insnLen = evalAddr s addr insnLen := rfl
      have hrv : readVexReg w mask (s.setRFlags { s.rflags with af := af' }) = readVexReg w mask s := by cases w <;> rfl
      have hcpu : (s.setRFlags { s.rflags with af := af' }).cpu = s.cpu := rfl
      rw [hev, hrv, hcpu]
      split
      · split; · rfl
        have hgo : ∀ (k i : Nat), w.bytes / kind.elemBytes - i = k →
            vexMaskmovLoadEff.go s (evalAddr s addr insnLen) (readVexReg w mask s)
              kind.elemBytes (kind.elemBytes * 8) (w.bytes / kind.elemBytes) i =
            vexMaskmovLoadEff.go (s.setRFlags { s.rflags with af := af' })
              (evalAddr s addr insnLen) (readVexReg w mask s)
              kind.elemBytes (kind.elemBytes * 8) (w.bytes / kind.elemBytes) i := by
          intro k; induction k with
          | zero =>
            intro i hk; have hge : ¬ (i < w.bytes / kind.elemBytes) := by omega
            conv => lhs; rw [vexMaskmovLoadEff.go.eq_def]
            conv => rhs; rw [vexMaskmovLoadEff.go.eq_def]
            simp [hge]
          | succ k ih =>
            intro i hk; have hlt : i < w.bytes / kind.elemBytes := by omega
            conv => lhs; rw [vexMaskmovLoadEff.go.eq_def]
            conv => rhs; rw [vexMaskmovLoadEff.go.eq_def]
            simp only [hlt, ↓reduceDIte]
            have hnext := ih (i + 1) (by omega)
            by_cases hm : (readVexReg w mask s).getLsbD (i * (kind.elemBytes * 8) + kind.elemBytes * 8 - 1) = true
            · have hmem : (s.setRFlags { s.rflags with af := af' }).mem = s.mem := rfl
              simp only [hm, ↓reduceIte, hmem]
              cases s.mem.canRead _ _ <;> simp [hnext]
            · have hmF := Bool.eq_false_iff.mpr hm
              simp only [hmF, Bool.false_eq_true, ↓reduceIte]; exact hnext
        exact hgo (w.bytes / kind.elemBytes) 0 (Nat.sub_zero _)
      · rfl
    | vexMaskmovStore w kind addr mask _ =>
      dsimp only [instEffectsBase]; simp only [vexMaskmovStoreEff]
      have hev : evalAddr (s.setRFlags { s.rflags with af := af' }) addr insnLen = evalAddr s addr insnLen := rfl
      have hrv : readVexReg w mask (s.setRFlags { s.rflags with af := af' }) = readVexReg w mask s := by cases w <;> rfl
      have hcpu : (s.setRFlags { s.rflags with af := af' }).cpu = s.cpu := rfl
      rw [hev, hrv, hcpu]
      split
      · split; · rfl
        have hgo : ∀ (k i : Nat), w.bytes / kind.elemBytes - i = k →
            vexMaskmovStoreEff.go s (evalAddr s addr insnLen) (readVexReg w mask s)
              kind.elemBytes (kind.elemBytes * 8) (w.bytes / kind.elemBytes) i =
            vexMaskmovStoreEff.go (s.setRFlags { s.rflags with af := af' })
              (evalAddr s addr insnLen) (readVexReg w mask s)
              kind.elemBytes (kind.elemBytes * 8) (w.bytes / kind.elemBytes) i := by
          intro k; induction k with
          | zero =>
            intro i hk; have hge : ¬ (i < w.bytes / kind.elemBytes) := by omega
            conv => lhs; rw [vexMaskmovStoreEff.go.eq_def]
            conv => rhs; rw [vexMaskmovStoreEff.go.eq_def]
            simp [hge]
          | succ k ih =>
            intro i hk; have hlt : i < w.bytes / kind.elemBytes := by omega
            conv => lhs; rw [vexMaskmovStoreEff.go.eq_def]
            conv => rhs; rw [vexMaskmovStoreEff.go.eq_def]
            simp only [hlt, ↓reduceDIte]
            have hnext := ih (i + 1) (by omega)
            by_cases hm : (readVexReg w mask s).getLsbD (i * (kind.elemBytes * 8) + kind.elemBytes * 8 - 1) = true
            · have hmem : (s.setRFlags { s.rflags with af := af' }).mem = s.mem := rfl
              simp only [hm, ↓reduceIte, hmem]
              cases s.mem.canWrite _ _ <;> simp [hnext]
            · have hmF := Bool.eq_false_iff.mpr hm
              simp only [hmF, Bool.false_eq_true, ↓reduceIte]; exact hnext
        exact hgo (w.bytes / kind.elemBytes) 0 (Nat.sub_zero _)
      · rfl
    | evexMove _ _ dst src _ =>
      cases dst <;> cases src <;> (dsimp only [instEffectsBase]; simp only [hcpu_af, hefr_af, hemw_af])
    | evexUnary op _ _ _ _ _ =>
      cases op <;> (dsimp only [instEffectsBase]; simp only [hcpu_af, hefr_af, hepr_af])
    | evexBin op _ _ _ _ _ =>
      cases op <;> (dsimp only [instEffectsBase]; simp only [hcpu_af, hefr_af, hepr_af])
    | evexBinImm _ _ _ _ _ _ _ | evexTernary _ _ _ _ _ _ _ | evexCmpMask _ _ _ _ _ _ =>
      all_goals (dsimp only [instEffectsBase]; simp only [hcpu_af, hefr_af])
    | evexBroadcast _ _ _ _ _ =>
      dsimp only [instEffectsBase]; simp only [hcpu_af, hebr_af]
    | evexLaneXfer isExtract _ _ dst _ _ _ _ =>
      cases isExtract with
      | false =>
        cases dst <;> (dsimp only [instEffectsBase]; simp only [Bool.false_eq_true, ↓reduceIte, hcpu_af, hepr_af])
      | true =>
        cases dst with
        | reg _ => dsimp only [instEffectsBase]; simp only [↓reduceIte, hcpu_af]
        | mem _ => dsimp only [instEffectsBase]; simp only [↓reduceIte, hcpu_af, hmem_af, hev_af, hemw_af]
    | _ =>
      all_goals rfl
  simp [instEffects, hbase, hleak]

/-! ## 3. Zero Phantom Memory Reads (All 81 `X86.Instr` Constructors) -/

private theorem inReadFootprint_rmRmwEff {s : State} {insnLen n : Nat} {rm : RmOperand}
    {a : BitVec 64} (h : InReadFootprint (rmReadEff s insnLen n rm) a) :
    InReadFootprint (rmRmwEff s insnLen n rm) a := by
  cases rm with
  | reg _ | reg8 _ => simp [rmReadEff, InReadFootprint] at h
  | mem addr =>
    rcases h with ⟨ea, m, hmem, hsp⟩
    cases hcr : s.mem.canRead (evalAddr s addr insnLen) n with
    | false => simp [rmReadEff, memReadEff, hcr] at hmem
    | true =>
      simp only [rmReadEff, memReadEff, hcr, ↓reduceIte, List.mem_singleton, AsmCore.Effect.memRead.injEq] at hmem
      rcases hmem with ⟨rfl, rfl⟩
      cases hcw : s.mem.canWrite (evalAddr s addr insnLen) m <;>
        exact ⟨_, _, by simp [rmRmwEff, memRmwEff, hcr, hcw], hsp⟩

private theorem readOpSize_some_canRead_aux {m : Memory} {sz : OpSize} {ea v : BitVec 64}
    (h : readOpSize m sz ea = some v) : m.canRead ea sz.bytes = true := by
  unfold readOpSize at h
  cases hr : m.canRead ea sz.bytes with
  | false => simp [hr] at h
  | true => rfl

private theorem readRmOperand_ok_canRead_aux {s : State} {sz : OpSize} {rm : RmOperand}
    {insnLen : Nat} {v : BitVec 64} (h : readRmOperand s sz rm insnLen = .ok v) :
    match rm with
    | .mem addr => s.mem.canRead (evalAddr s addr insnLen) sz.bytes = true
    | _ => True := by
  cases rm with
  | reg _ | reg8 _ => trivial
  | mem addr =>
    simp only [readRmOperand] at h
    cases hr : readOpSize s.mem sz (evalAddr s addr insnLen) with
    | none => simp [hr] at h
    | some _ => exact readOpSize_some_canRead_aux hr

private theorem readOperand_ok_canRead_aux {s : State} {sz : OpSize} {op : Operand}
    {insnLen : Nat} {v : BitVec 64} (h : readOperand s sz op insnLen = .ok v) :
    match op with
    | .mem addr => s.mem.canRead (evalAddr s addr insnLen) sz.bytes = true
    | _ => True := by
  cases op with
  | reg _ | reg8 _ | imm _ => trivial
  | mem addr =>
    simp only [readOperand] at h
    cases hr : readOpSize s.mem sz (evalAddr s addr insnLen) with
    | none => simp [hr] at h
    | some _ => exact readOpSize_some_canRead_aux hr

private theorem readRmOperand_error_eq {s : State} {m₂ : Memory} {sz : OpSize} {rm : RmOperand}
    {insnLen : Nat} {msg : String} (hp : SameMemPerms s.mem m₂)
    (h : readRmOperand s sz rm insnLen = .error msg) :
    readRmOperand (s.setMem m₂) sz rm insnLen = .error msg := by
  cases rm with
  | reg _ | reg8 _ => simp [readRmOperand] at h
  | mem addr =>
    simp only [readRmOperand, readOpSize, setMem_mem_aux, setMem_evalAddr_aux, ← canRead_eq_of_samePerms hp] at h ⊢
    cases hcr : s.mem.canRead (evalAddr s addr insnLen) sz.bytes <;> simp_all

private theorem readOperand_error_eq {s : State} {m₂ : Memory} {sz : OpSize} {op : Operand}
    {insnLen : Nat} {msg : String} (hp : SameMemPerms s.mem m₂)
    (h : readOperand s sz op insnLen = .error msg) :
    readOperand (s.setMem m₂) sz op insnLen = .error msg := by
  cases op with
  | reg _ | reg8 _ | imm _ => simp [readOperand] at h
  | mem addr =>
    simp only [readOperand, readOpSize, setMem_mem_aux, setMem_evalAddr_aux, ← canRead_eq_of_samePerms hp] at h ⊢
    cases hcr : s.mem.canRead (evalAddr s addr insnLen) sz.bytes <;> simp_all

private theorem readOpSize_none_eq {m₁ m₂ : Memory} {sz : OpSize} {ea : BitVec 64}
    (hp : SameMemPerms m₁ m₂) (h : readOpSize m₁ sz ea = none) :
    readOpSize m₂ sz ea = none := by
  unfold readOpSize at h ⊢
  rw [← canRead_eq_of_samePerms hp]
  cases hcr : m₁.canRead ea sz.bytes <;> simp_all

private theorem classicCtLeakVals_read_footprint_setMem (inst : Instr) (insnLen : Nat)
    (s s' : State) (m₂ : Memory) (hp : SameMemPerms s.mem m₂)
    (hread : ∀ a, InReadFootprint (instEffectsBase s s' inst insnLen) a →
      s.mem.read8 a = m₂.read8 a) :
    classicCtLeakVals s inst insnLen = classicCtLeakVals (s.setMem m₂) inst insnLen := by
  cases inst with
  | bsf sz _ src | bsr sz _ src | tzcnt sz _ src | lzcnt sz _ src =>
    all_goals
      have hr := readRmOperand_eq_of_agree (s := s) (m₂ := m₂) (sz := sz) (rm := src)
        (insnLen := insnLen) hp (fun a ha => hread a (by dsimp only [instEffectsBase]; simpa using ha))
      dsimp only [classicCtLeakVals]; simp [rmDataVals, hr]
  | popcnt sz _ src =>
    dsimp only [classicCtLeakVals]; simp only [setMem_cpu_aux]
    by_cases hc : s.cpu.popcnt = true
    · simp only [hc, ↓reduceIte]
      have hr := readRmOperand_eq_of_agree (s := s) (m₂ := m₂) (sz := sz) (rm := src)
        (insnLen := insnLen) hp (fun a ha => hread a (by dsimp only [instEffectsBase]; simpa [hc] using ha))
      simp [rmDataVals, hr]
    · have hcF := Bool.eq_false_iff.mpr hc
      simp only [hcF, Bool.false_eq_true, ↓reduceIte]
  | pdep sz _ _ mask | pext sz _ _ mask =>
    all_goals
      dsimp only [classicCtLeakVals]; simp only [setMem_cpu_aux, setMem_readRegSize_aux]
      by_cases hc : s.cpu.bmi2 = true
      · simp only [hc, ↓reduceIte]
        have hr := readRmOperand_eq_of_agree (s := s) (m₂ := m₂) (sz := sz) (rm := mask)
          (insnLen := insnLen) hp (fun a ha => hread a (by dsimp only [instEffectsBase]; simpa [hc] using ha))
        simp [hr]
      · have hcF := Bool.eq_false_iff.mpr hc
        simp only [hcF, Bool.false_eq_true, ↓reduceIte]
  | lods sz pfx =>
    dsimp only [classicCtLeakVals]
    simp only [setMem_rflags_aux, setMem_readReg64_aux]
    by_cases hzero : (pfx != .none && s.readReg64 .rcx == 0#64) = true
    · simp only [hzero, ↓reduceIte]
    · have hzeroF : (pfx != .none && s.readReg64 .rcx == 0#64) = false := Bool.eq_false_iff.mpr hzero
      have hr : readOpSize s.mem sz (s.readReg64 .rsi) = readOpSize m₂ sz (s.readReg64 .rsi) :=
        readOpSize_eq_of_agree hp (fun hcr a hsp =>
          hread a ⟨_, _, by dsimp only [instEffectsBase]; simp [hzeroF, memReadEff, hcr], hsp⟩)
      simp only [hzeroF, Bool.false_eq_true, ↓reduceIte, memDataVal, setMem_mem_aux, hr]
  | cmpxchg16b addr | lockCmpxchg16b addr =>
    all_goals
      dsimp only [classicCtLeakVals]
      simp only [setMem_cpu_aux, setMem_evalAddr_aux, setMem_mem_aux, setMem_readReg64_aux]
      by_cases hc : s.cpu.cmpxchg16b = true
      · simp only [hc, ↓reduceIte]
        by_cases ha : ((evalAddr s addr insnLen &&& 15#64) == 0#64) = true
        · by_cases hcr : s.mem.canRead (evalAddr s addr insnLen) 16 = true
          · have hcr2 : m₂.canRead (evalAddr s addr insnLen) 16 = true := by
              rw [← canRead_eq_of_samePerms hp]; exact hcr
            have h128 : s.mem.read128 (evalAddr s addr insnLen) = m₂.read128 (evalAddr s addr insnLen) :=
              read128_eq_of_agree (fun a hsp => hread a ⟨evalAddr s addr insnLen, 16, by
                dsimp only [instEffectsBase]; simp only [hc, ha, Bool.and_self, ↓reduceIte, memRmwEff, hcr]
                split <;> simp, hsp⟩)
            simp only [ha, hcr, hcr2, Bool.and_self, ↓reduceIte, h128]
          · have hcrF : s.mem.canRead (evalAddr s addr insnLen) 16 = false := Bool.eq_false_iff.mpr hcr
            have hcr2F : m₂.canRead (evalAddr s addr insnLen) 16 = false := by
              rw [← canRead_eq_of_samePerms hp]; exact hcrF
            simp only [hcrF, hcr2F, Bool.and_false, Bool.false_eq_true, ↓reduceIte]
        · have haF := Bool.eq_false_iff.mpr ha
          simp only [haF, Bool.false_and, Bool.false_eq_true, ↓reduceIte]
      · have hcF := Bool.eq_false_iff.mpr hc
        simp only [hcF, Bool.false_eq_true, ↓reduceIte]
  | sseShiftReg _ _ src =>
    have hr := readXmmRm128_eq_of_agree (s := s) (m₂ := m₂) (op := src) (insnLen := insnLen)
      (align16 := true) hp (fun a ha => hread a (by dsimp only [instEffectsBase]; simpa using ha))
    dsimp only [classicCtLeakVals]; simp [hr]
  | vexShiftReg w _ _ _ src2 =>
    dsimp only [classicCtLeakVals]
    simp only [setMem_cpu_aux]
    by_cases hc : requireAvxForWidth w true s.cpu = true
    · simp only [hc, ↓reduceIte]
      have hr := readXmmRm128_eq_of_agree (s := s) (m₂ := m₂) (op := src2) (insnLen := insnLen)
        (align16 := false) hp (fun a ha => hread a (by dsimp only [instEffectsBase]; simpa [hc] using ha))
      rw [← hr]
    · have hcF := Bool.eq_false_iff.mpr hc
      simp only [hcF, Bool.false_eq_true, ↓reduceIte]
  | movs sz pfx =>
    dsimp only [classicCtLeakVals]
    simp only [setMem_rflags_aux, setMem_readReg64_aux]
    by_cases hzero : (pfx != .none && s.readReg64 .rcx == 0#64) = true
    · simp only [hzero, ↓reduceIte]
    · have hzeroF : (pfx != .none && s.readReg64 .rcx == 0#64) = false := Bool.eq_false_iff.mpr hzero
      have hr : readOpSize s.mem sz (s.readReg64 .rsi) = readOpSize m₂ sz (s.readReg64 .rsi) :=
        readOpSize_eq_of_agree hp (fun hcr a hsp =>
          hread a ⟨_, _, by dsimp only [instEffectsBase]; simp [hzeroF, hcr], hsp⟩)
      simp only [hzeroF, Bool.false_eq_true, ↓reduceIte, memDataVal, setMem_mem_aux, hr]
  | scas sz pfx =>
    dsimp only [classicCtLeakVals]
    simp only [setMem_rflags_aux, setMem_readReg64_aux, setMem_readRegSize_aux]
    by_cases hzero : (pfx != .none && s.readReg64 .rcx == 0#64) = true
    · simp only [hzero, ↓reduceIte]
    · have hzeroF : (pfx != .none && s.readReg64 .rcx == 0#64) = false := Bool.eq_false_iff.mpr hzero
      have hr : readOpSize s.mem sz (s.readReg64 .rdi) = readOpSize m₂ sz (s.readReg64 .rdi) :=
        readOpSize_eq_of_agree hp (fun hcr a hsp =>
          hread a ⟨_, _, by dsimp only [instEffectsBase]; simp [hzeroF, memReadEff, hcr], hsp⟩)
      simp only [hzeroF, Bool.false_eq_true, ↓reduceIte, memDataVal, setMem_mem_aux, hr]
  | cmps sz pfx =>
    dsimp only [classicCtLeakVals]
    simp only [setMem_mem_aux, setMem_rflags_aux, setMem_readReg64_aux]
    by_cases hzero : (pfx != .none && s.readReg64 .rcx == 0#64) = true
    · simp only [hzero, ↓reduceIte]
    · have hzeroF : (pfx != .none && s.readReg64 .rcx == 0#64) = false := Bool.eq_false_iff.mpr hzero
      have hr1 : readOpSize s.mem sz (s.readReg64 .rsi) = readOpSize m₂ sz (s.readReg64 .rsi) :=
        readOpSize_eq_of_agree hp (fun hcr a hsp =>
          hread a ⟨_, _, by dsimp only [instEffectsBase]; simp [hzeroF, hcr], hsp⟩)
      simp only [hzeroF, Bool.false_eq_true, ↓reduceIte]
      rw [← hr1]
      cases h1 : readOpSize s.mem sz (s.readReg64 .rsi) with
      | none => rfl
      | some v1 =>
        have hcr1 := readOpSize_some_canRead_aux h1
        have hr2 : readOpSize s.mem sz (s.readReg64 .rdi) = readOpSize m₂ sz (s.readReg64 .rdi) :=
          readOpSize_eq_of_agree hp (fun hcr2 a hsp =>
            hread a ⟨_, _, by dsimp only [instEffectsBase]; simp [hzeroF, hcr1, memReadEff, hcr2], hsp⟩)
        simp only [memDataVal, setMem_mem_aux, hr2]
  | xchg sz dst src =>
    dsimp only [classicCtLeakVals]
    cases dst <;> cases src
    · rfl
    · rfl
    · rename_i r a2
      have hr := readRmOperand_eq_of_agree (s := s) (m₂ := m₂) (sz := sz) (rm := .mem a2)
        (insnLen := insnLen) hp (fun a ha => hread a (by
          dsimp only [instEffectsBase]; simpa using inReadFootprint_rmRmwEff ha))
      simp only [hr]; rfl
    · rfl
    · rfl
    · rename_i r a2
      have hr := readRmOperand_eq_of_agree (s := s) (m₂ := m₂) (sz := sz) (rm := .mem a2)
        (insnLen := insnLen) hp (fun a ha => hread a (by
          dsimp only [instEffectsBase]; simpa using inReadFootprint_rmRmwEff ha))
      simp only [hr]; rfl
    · rename_i a1 r
      have hr := readRmOperand_eq_of_agree (s := s) (m₂ := m₂) (sz := sz) (rm := .mem a1)
        (insnLen := insnLen) hp (fun a ha => hread a (by
          dsimp only [instEffectsBase]; simpa using inReadFootprint_rmRmwEff ha))
      simp only [hr]; rfl
    · rename_i a1 r
      have hr := readRmOperand_eq_of_agree (s := s) (m₂ := m₂) (sz := sz) (rm := .mem a1)
        (insnLen := insnLen) hp (fun a ha => hread a (by
          dsimp only [instEffectsBase]; simpa using inReadFootprint_rmRmwEff ha))
      simp only [hr]; rfl
    · rename_i a1 a2
      cases hd1 : readRmOperand s sz (.mem a1) insnLen with
      | error e =>
        have hd2 := readRmOperand_error_eq hp hd1
        simp only [hd2]
      | ok v1 =>
        cases hs1 : readRmOperand s sz (.mem a2) insnLen with
        | error e =>
          have hs2 := readRmOperand_error_eq hp hs1
          simp only [hs2]
          cases readRmOperand (s.setMem m₂) sz (.mem a1) insnLen <;> rfl
        | ok v2 =>
          have hcr1 : s.mem.canRead (evalAddr s a1 insnLen) sz.bytes = true :=
            readRmOperand_ok_canRead_aux hd1
          have hcr2 : s.mem.canRead (evalAddr s a2 insnLen) sz.bytes = true :=
            readRmOperand_ok_canRead_aux hs1
          have hdEq : readRmOperand s sz (.mem a1) insnLen =
              readRmOperand (s.setMem m₂) sz (.mem a1) insnLen :=
            readRmOperand_eq_of_agree hp (fun a ha => by
              rcases ha with ⟨ea, n, hmem, hsp⟩
              simp only [rmReadEff, memReadEff, hcr1, ↓reduceIte, List.mem_singleton, AsmCore.Effect.memRead.injEq] at hmem
              rcases hmem with ⟨rfl, rfl⟩
              exact hread a ⟨_, _, by dsimp only [instEffectsBase]; simp [hcr1, hcr2], hsp⟩)
          have hsEq : readRmOperand s sz (.mem a2) insnLen =
              readRmOperand (s.setMem m₂) sz (.mem a2) insnLen :=
            readRmOperand_eq_of_agree hp (fun a ha => by
              rcases ha with ⟨ea, n, hmem, hsp⟩
              simp only [rmReadEff, memReadEff, hcr2, ↓reduceIte, List.mem_singleton, AsmCore.Effect.memRead.injEq] at hmem
              rcases hmem with ⟨rfl, rfl⟩
              exact hread a ⟨_, _, by dsimp only [instEffectsBase]; simp [hcr1, hcr2], hsp⟩)
          rw [← hdEq, ← hsEq, hd1, hs1]
  | cmpxchg sz dst src =>
    dsimp only [classicCtLeakVals]
    cases hd1 : readRmOperand s sz dst insnLen with
    | error e =>
      have hd2 := readRmOperand_error_eq hp hd1
      simp only [hd2]
    | ok v1 =>
      cases hs1 : readRmOperand s sz src insnLen with
      | error e =>
        have hs2 := readRmOperand_error_eq hp hs1
        simp only [hs2]
        cases readRmOperand (s.setMem m₂) sz dst insnLen <;> rfl
      | ok v2 =>
        have hdEq : readRmOperand s sz dst insnLen = readRmOperand (s.setMem m₂) sz dst insnLen := by
          apply readRmOperand_eq_of_agree hp
          intro a ha
          have hrmw := inReadFootprint_rmRmwEff ha
          apply hread a
          cases src with
          | reg _ | reg8 _ => dsimp only [instEffectsBase]; simpa using hrmw
          | mem srcAddr =>
            have hcr : s.mem.canRead (evalAddr s srcAddr insnLen) sz.bytes = true :=
              readRmOperand_ok_canRead_aux hs1
            rcases hrmw with ⟨ea, n, hmem, hsp⟩
            exact ⟨ea, n, by dsimp only [instEffectsBase]; simp [hcr, hmem], hsp⟩
        have hsEq : readRmOperand s sz src insnLen = readRmOperand (s.setMem m₂) sz src insnLen := by
          apply readRmOperand_eq_of_agree hp
          intro a ha
          apply hread a
          cases src with
          | reg _ | reg8 _ => simp [rmReadEff, InReadFootprint] at ha
          | mem srcAddr =>
            have hcr : s.mem.canRead (evalAddr s srcAddr insnLen) sz.bytes = true :=
              readRmOperand_ok_canRead_aux hs1
            rcases ha with ⟨ea, n, hmem, hsp⟩
            simp only [rmReadEff, memReadEff, hcr, ↓reduceIte, List.mem_singleton, AsmCore.Effect.memRead.injEq] at hmem
            rcases hmem with ⟨rfl, rfl⟩
            exact ⟨_, _, by dsimp only [instEffectsBase]; simp [hcr], hsp⟩
        rw [← hdEq, ← hsEq, hd1, hs1]; rfl
  | xadd sz dst src =>
    dsimp only [classicCtLeakVals]
    cases hd1 : readRmOperand s sz dst insnLen with
    | error e =>
      have hd2 := readRmOperand_error_eq hp hd1
      simp only [hd2]
    | ok v1 =>
      cases hs1 : readRmOperand s sz src insnLen with
      | error e =>
        have hs2 := readRmOperand_error_eq hp hs1
        simp only [hs2]
        cases readRmOperand (s.setMem m₂) sz dst insnLen <;> rfl
      | ok v2 =>
        have hdEq : readRmOperand s sz dst insnLen = readRmOperand (s.setMem m₂) sz dst insnLen := by
          apply readRmOperand_eq_of_agree hp
          intro a ha
          apply hread a
          cases dst with
          | reg _ | reg8 _ => simp [rmReadEff, InReadFootprint] at ha
          | mem a1 =>
            cases src with
            | reg _ | reg8 _ => dsimp only [instEffectsBase]; simpa using inReadFootprint_rmRmwEff ha
            | mem a2 =>
              have hcr1 : s.mem.canRead (evalAddr s a1 insnLen) sz.bytes = true := readRmOperand_ok_canRead_aux hd1
              have hcr2 : s.mem.canRead (evalAddr s a2 insnLen) sz.bytes = true := readRmOperand_ok_canRead_aux hs1
              rcases ha with ⟨ea, n, hmem, hsp⟩
              simp only [rmReadEff, memReadEff, hcr1, ↓reduceIte, List.mem_singleton, AsmCore.Effect.memRead.injEq] at hmem
              rcases hmem with ⟨rfl, rfl⟩
              exact ⟨_, _, by dsimp only [instEffectsBase]; simp [hcr1, hcr2], hsp⟩
        have hsEq : readRmOperand s sz src insnLen = readRmOperand (s.setMem m₂) sz src insnLen := by
          apply readRmOperand_eq_of_agree hp
          intro a ha
          apply hread a
          cases src with
          | reg _ | reg8 _ => simp [rmReadEff, InReadFootprint] at ha
          | mem a2 =>
            cases dst with
            | reg _ | reg8 _ => dsimp only [instEffectsBase]; simpa using inReadFootprint_rmRmwEff ha
            | mem a1 =>
              have hcr1 : s.mem.canRead (evalAddr s a1 insnLen) sz.bytes = true := readRmOperand_ok_canRead_aux hd1
              have hcr2 : s.mem.canRead (evalAddr s a2 insnLen) sz.bytes = true := readRmOperand_ok_canRead_aux hs1
              rcases ha with ⟨ea, n, hmem, hsp⟩
              simp only [rmReadEff, memReadEff, hcr2, ↓reduceIte, List.mem_singleton, AsmCore.Effect.memRead.injEq] at hmem
              rcases hmem with ⟨rfl, rfl⟩
              exact ⟨_, _, by dsimp only [instEffectsBase]; simp [hcr1, hcr2], hsp⟩
        rw [← hdEq, ← hsEq, hd1, hs1]
  | lockAlu op sz addr src =>
    dsimp only [classicCtLeakVals]
    simp only [setMem_mem_aux, setMem_evalAddr_aux, setMem_rflags_aux]
    cases hd1 : readOpSize s.mem sz (evalAddr s addr insnLen) with
    | none =>
      have hd2 := readOpSize_none_eq hp hd1
      simp only [hd2]
    | some v1 =>
      cases hs1 : readOperand s sz src insnLen with
      | error e =>
        have hs2 := readOperand_error_eq hp hs1
        simp only [hs2]
        cases readOpSize m₂ sz (evalAddr s addr insnLen) <;> rfl
      | ok v2 =>
        have hcr1 := readOpSize_some_canRead_aux hd1
        have hdEq : readOpSize s.mem sz (evalAddr s addr insnLen) =
            readOpSize m₂ sz (evalAddr s addr insnLen) := by
          apply readOpSize_eq_of_agree hp
          intro _ a hsp
          apply hread a
          cases op with
          | cmp => exact ⟨_, _, by dsimp only [instEffectsBase]; simp [hcr1], hsp⟩
          | add | adc | sub | sbb | and | or | xor =>
            all_goals
              cases src with
              | reg _ | reg8 _ | imm _ =>
                cases hcw : s.mem.canWrite (evalAddr s addr insnLen) sz.bytes <;>
                  exact ⟨_, _, by dsimp only [instEffectsBase]; simp [memRmwEff, hcr1, hcw], hsp⟩
              | mem srcAddr =>
                have hcr2 : s.mem.canRead (evalAddr s srcAddr insnLen) sz.bytes = true :=
                  readOperand_ok_canRead_aux hs1
                cases hcw : s.mem.canWrite (evalAddr s addr insnLen) sz.bytes <;>
                  exact ⟨_, _, by dsimp only [instEffectsBase]; simp [hcr2, memRmwEff, hcr1, hcw], hsp⟩
        have hsEq : readOperand s sz src insnLen = readOperand (s.setMem m₂) sz src insnLen := by
          apply readOperand_eq_of_agree hp
          intro a ha
          apply hread a
          cases src with
          | reg _ | reg8 _ | imm _ => simp [opReadEff, InReadFootprint] at ha
          | mem srcAddr =>
            have hcr2 : s.mem.canRead (evalAddr s srcAddr insnLen) sz.bytes = true :=
              readOperand_ok_canRead_aux hs1
            rcases ha with ⟨ea, n, hmem, hsp⟩
            simp only [opReadEff, memReadEff, hcr2, ↓reduceIte, List.mem_singleton, AsmCore.Effect.memRead.injEq] at hmem
            rcases hmem with ⟨rfl, rfl⟩
            cases op with
            | cmp => exact ⟨_, _, by dsimp only [instEffectsBase]; simp [hcr1, opReadEff, memReadEff, hcr2], hsp⟩
            | add | adc | sub | sbb | and | or | xor =>
              all_goals exact ⟨_, _, by dsimp only [instEffectsBase]; simp [hcr2], hsp⟩
        rw [← hdEq, ← hsEq, hd1, hs1]
  | lockIncDec _ sz addr =>
    dsimp only [classicCtLeakVals, memDataVal]
    simp only [setMem_mem_aux, setMem_evalAddr_aux]
    have hr : readOpSize s.mem sz (evalAddr s addr insnLen) =
        readOpSize m₂ sz (evalAddr s addr insnLen) :=
      readOpSize_eq_of_agree hp (fun hcr a hsp => hread a (by
        cases hcw : s.mem.canWrite (evalAddr s addr insnLen) sz.bytes <;>
          exact ⟨_, _, by dsimp only [instEffectsBase]; simp [memRmwEff, hcr, hcw], hsp⟩))
    rw [hr]
  | lockCmpxchg sz addr src =>
    dsimp only [classicCtLeakVals]
    simp only [setMem_mem_aux, setMem_evalAddr_aux, setMem_readRegSize_aux]
    cases hd1 : readOpSize s.mem sz (evalAddr s addr insnLen) with
    | none =>
      have hd2 := readOpSize_none_eq hp hd1
      simp only [hd2]
    | some v1 =>
      cases hs1 : readRmOperand s sz src insnLen with
      | error e =>
        have hs2 := readRmOperand_error_eq hp hs1
        simp only [hs2]
        cases readOpSize m₂ sz (evalAddr s addr insnLen) <;> rfl
      | ok v2 =>
        have hcr1 := readOpSize_some_canRead_aux hd1
        have hdEq : readOpSize s.mem sz (evalAddr s addr insnLen) =
            readOpSize m₂ sz (evalAddr s addr insnLen) := by
          apply readOpSize_eq_of_agree hp
          intro _ a hsp
          apply hread a
          cases src with
          | reg _ | reg8 _ =>
            cases hcw : s.mem.canWrite (evalAddr s addr insnLen) sz.bytes <;>
              exact ⟨_, _, by dsimp only [instEffectsBase]; simp [memRmwEff, hcr1, hcw], hsp⟩
          | mem srcAddr =>
            have hcr2 : s.mem.canRead (evalAddr s srcAddr insnLen) sz.bytes = true :=
              readRmOperand_ok_canRead_aux hs1
            cases hcw : s.mem.canWrite (evalAddr s addr insnLen) sz.bytes <;>
              exact ⟨_, _, by dsimp only [instEffectsBase]; simp [hcr2, memRmwEff, hcr1, hcw], hsp⟩
        have hsEq : readRmOperand s sz src insnLen = readRmOperand (s.setMem m₂) sz src insnLen := by
          apply readRmOperand_eq_of_agree hp
          intro a ha
          apply hread a
          cases src with
          | reg _ | reg8 _ => simp [rmReadEff, InReadFootprint] at ha
          | mem srcAddr =>
            have hcr2 : s.mem.canRead (evalAddr s srcAddr insnLen) sz.bytes = true :=
              readRmOperand_ok_canRead_aux hs1
            rcases ha with ⟨ea, n, hmem, hsp⟩
            simp only [rmReadEff, memReadEff, hcr2, ↓reduceIte, List.mem_singleton, AsmCore.Effect.memRead.injEq] at hmem
            rcases hmem with ⟨rfl, rfl⟩
            exact ⟨_, _, by dsimp only [instEffectsBase]; simp [hcr2], hsp⟩
        rw [← hdEq, ← hsEq, hd1, hs1]
  | lockXadd sz addr src | xchgMem sz addr src =>
    all_goals
      dsimp only [classicCtLeakVals]
      simp only [setMem_mem_aux, setMem_evalAddr_aux]
      cases hd1 : readOpSize s.mem sz (evalAddr s addr insnLen) with
      | none =>
        have hd2 := readOpSize_none_eq hp hd1
        simp only [hd2]
      | some v1 =>
        cases hs1 : readRmOperand s sz src insnLen with
        | error e =>
          have hs2 := readRmOperand_error_eq hp hs1
          simp only [hs2]
          cases readOpSize m₂ sz (evalAddr s addr insnLen) <;> rfl
        | ok v2 =>
          have hcr1 := readOpSize_some_canRead_aux hd1
          have hdEq : readOpSize s.mem sz (evalAddr s addr insnLen) =
              readOpSize m₂ sz (evalAddr s addr insnLen) := by
            apply readOpSize_eq_of_agree hp
            intro _ a hsp
            apply hread a
            cases src with
            | reg _ | reg8 _ =>
              cases hcw : s.mem.canWrite (evalAddr s addr insnLen) sz.bytes <;>
                exact ⟨_, _, by dsimp only [instEffectsBase]; simp [memRmwEff, hcr1, hcw], hsp⟩
            | mem srcAddr =>
              have hcr2 : s.mem.canRead (evalAddr s srcAddr insnLen) sz.bytes = true :=
                readRmOperand_ok_canRead_aux hs1
              exact ⟨_, _, by dsimp only [instEffectsBase]; simp [hcr1, hcr2], hsp⟩
          have hsEq : readRmOperand s sz src insnLen = readRmOperand (s.setMem m₂) sz src insnLen := by
            apply readRmOperand_eq_of_agree hp
            intro a ha
            apply hread a
            cases src with
            | reg _ | reg8 _ => simp [rmReadEff, InReadFootprint] at ha
            | mem srcAddr =>
              have hcr2 : s.mem.canRead (evalAddr s srcAddr insnLen) sz.bytes = true :=
                readRmOperand_ok_canRead_aux hs1
              rcases ha with ⟨ea, n, hmem, hsp⟩
              simp only [rmReadEff, memReadEff, hcr2, ↓reduceIte, List.mem_singleton, AsmCore.Effect.memRead.injEq] at hmem
              rcases hmem with ⟨rfl, rfl⟩
              exact ⟨_, _, by dsimp only [instEffectsBase]; simp [hcr1, hcr2], hsp⟩
          rw [← hdEq, ← hsEq, hd1, hs1]
  | lockBitTest op sz addr bit =>
    dsimp only [classicCtLeakVals, memDataVal]
    have hva : bitTestMemAddr (s.setMem m₂) sz addr bit insnLen =
        bitTestMemAddr s sz addr bit insnLen := by cases bit <;> rfl
    simp only [hva]
    have hr : readOpSize s.mem sz (bitTestMemAddr s sz addr bit insnLen) =
        readOpSize m₂ sz (bitTestMemAddr s sz addr bit insnLen) :=
      readOpSize_eq_of_agree hp (fun hcr a hsp => hread a (by
        cases op with
        | bt => exact ⟨_, _, by dsimp only [instEffectsBase]; simp only [memReadEff, hcr, ↓reduceIte, List.mem_singleton], hsp⟩
        | bts | btr | btc =>
          all_goals
            cases hcw : s.mem.canWrite (bitTestMemAddr s sz addr bit insnLen) sz.bytes with
            | true => exact ⟨_, _, by dsimp only [instEffectsBase]; simp only [memRmwEff, hcr, hcw, ↓reduceIte, List.mem_cons, true_or], hsp⟩
            | false => exact ⟨_, _, by dsimp only [instEffectsBase]; simp only [memRmwEff, hcr, hcw, Bool.false_eq_true, ↓reduceIte, List.mem_singleton], hsp⟩))
    simp only [setMem_mem_aux, setMem_readRegSize_aux, hr]
  | evexBin op w _ _ src2 mask =>
    cases op with
    | vshiftReg sop =>
      dsimp only [classicCtLeakVals]
      simp only [setMem_cpu_aux]
      by_cases hc : evexBinEnabled (.vshiftReg sop) w s.cpu = true
      · simp only [hc, ↓reduceIte]
        have hr := evexReadPartialMem_eq_of_agree (s := s) (m₂ := m₂) (nBytes := 16)
          (srcElem := .b8) (mask := mask) (fs := false) (src := src2) (insnLen := insnLen) hp
          (fun a ha => hread a (by dsimp only [instEffectsBase]; simpa only [hc, ↓reduceIte] using ha))
        rw [hr]
      · have hcF := Bool.eq_false_iff.mpr hc
        simp only [hcF, Bool.false_eq_true, ↓reduceIte]
    | _ => all_goals rfl
  | _ =>
    all_goals rfl

private theorem eq_setMem_of_sameNonMem_aux {s₁ s₂ : State} (h : SameNonMem s₁ s₂) :
    s₂ = s₁.setMem s₂.mem := by
  rcases h with ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12⟩
  cases s₁; cases s₂
  dsimp only [CpuState.setMem] at *
  subst_vars; rfl

/-- **Zero phantom memory reads (`classicCtLeakVals`):** across ALL 81 `X86.Instr` constructors,
    if two states agree on non-memory state (`SameNonMem`), share memory permissions (`SameMemPerms`),
    and agree on every byte inside `InReadFootprint (instEffectsBase s₁ s₁' inst insnLen)`, then
    `classicCtLeakVals` yields the exact same value list. -/
theorem classicCtLeakVals_read_footprint (inst : Instr) (insnLen : Nat) (s₁ s₂ s₁' : State)
    (hnm : SameNonMem s₁ s₂) (hp : SameMemPerms s₁.mem s₂.mem)
    (hread : ∀ a, InReadFootprint (instEffectsBase s₁ s₁' inst insnLen) a →
      s₁.mem.read8 a = s₂.mem.read8 a) :
    classicCtLeakVals s₁ inst insnLen = classicCtLeakVals s₂ inst insnLen := by
  rw [eq_setMem_of_sameNonMem_aux hnm]
  exact classicCtLeakVals_read_footprint_setMem inst insnLen s₁ s₁' s₂.mem hp hread

/-- **Zero phantom memory reads (`instEffects`, all 80 non-`syscall` instructions):** both
    `instEffectsBase` (including `.divOp`'s divisor read) and `classicCtLeakVals` depend on memory
    bytes strictly inside `InReadFootprint (instEffectsBase ...)`. -/
theorem instEffects_non_syscall_read_footprint (inst : Instr) (hnot : inst ≠ .syscall)
    (insnLen : Nat) (s₁ s₂ s₁' s₂' : State)
    (hnm : SameNonMem s₁ s₂) (hp : SameMemPerms s₁.mem s₂.mem)
    (hread : ∀ a, InReadFootprint (instEffectsBase s₁ s₁' inst insnLen) a →
      s₁.mem.read8 a = s₂.mem.read8 a) :
    instEffects s₁ s₁' inst insnLen = instEffects s₂ s₂' inst insnLen := by
  have hleak := classicCtLeakVals_read_footprint inst insnLen s₁ s₂ s₁' hnm hp hread
  have hs2 := eq_setMem_of_sameNonMem_aux hnm
  have hbase : instEffectsBase s₁ s₁' inst insnLen = instEffectsBase s₂ s₂' inst insnLen := by
    rw [hs2]
    have hcr : ∀ addr n, s₂.mem.canRead addr n = s₁.mem.canRead addr n :=
      fun addr n => (canRead_eq_of_samePerms hp addr n).symm
    have hcw : ∀ addr n, s₂.mem.canWrite addr n = s₁.mem.canWrite addr n :=
      fun addr n => (canWrite_eq_of_samePerms hp addr n).symm
    have hmre : ∀ addr n, memReadEff (s₁.setMem s₂.mem) addr n = memReadEff s₁ addr n :=
      fun addr n => by simp only [memReadEff, setMem_mem_aux, hcr]
    have hmwe : ∀ addr n, memWriteEff (s₁.setMem s₂.mem) addr n = memWriteEff s₁ addr n :=
      fun addr n => by simp only [memWriteEff, setMem_mem_aux, hcw]
    have hmrmw : ∀ addr n, memRmwEff (s₁.setMem s₂.mem) addr n = memRmwEff s₁ addr n :=
      fun addr n => by simp only [memRmwEff, setMem_mem_aux, hcr, hcw]
    have hrmr : ∀ n rm, rmReadEff (s₁.setMem s₂.mem) insnLen n rm = rmReadEff s₁ insnLen n rm :=
      fun n rm => by cases rm <;> simp only [rmReadEff, hmre, setMem_evalAddr_aux]
    have hrmw : ∀ n rm, rmWriteEff (s₁.setMem s₂.mem) insnLen n rm = rmWriteEff s₁ insnLen n rm :=
      fun n rm => by cases rm <;> simp only [rmWriteEff, hmwe, setMem_evalAddr_aux]
    have hrmrmw : ∀ n rm, rmRmwEff (s₁.setMem s₂.mem) insnLen n rm = rmRmwEff s₁ insnLen n rm :=
      fun n rm => by cases rm <;> simp only [rmRmwEff, hmrmw, setMem_evalAddr_aux]
    have hopr : ∀ n op, opReadEff (s₁.setMem s₂.mem) insnLen n op = opReadEff s₁ insnLen n op :=
      fun n op => by cases op <;> simp only [opReadEff, hmre, setMem_evalAddr_aux]
    have hxr : ∀ n al op, xmmReadEff (s₁.setMem s₂.mem) insnLen n al op = xmmReadEff s₁ insnLen n al op :=
      fun n al op => by cases op <;> simp only [xmmReadEff, hmre, setMem_evalAddr_aux]
    have hxw : ∀ n al op, xmmWriteEff (s₁.setMem s₂.mem) insnLen n al op = xmmWriteEff s₁ insnLen n al op :=
      fun n al op => by cases op <;> simp only [xmmWriteEff, hmwe, setMem_evalAddr_aux]
    have hvr : ∀ w al op, vecReadEff (s₁.setMem s₂.mem) insnLen w al op = vecReadEff s₁ insnLen w al op :=
      fun w al op => by cases op <;> simp only [vecReadEff, hmre, setMem_evalAddr_aux]
    have hvw : ∀ w al addr, vecWriteEff (s₁.setMem s₂.mem) insnLen w al addr = vecWriteEff s₁ insnLen w al addr :=
      fun w al addr => by simp only [vecWriteEff, hmwe, setMem_evalAddr_aux]
    have hvml : ∀ w kind mask addr, vexMaskmovLoadEff (s₁.setMem s₂.mem) insnLen w kind mask addr =
        vexMaskmovLoadEff s₁ insnLen w kind mask addr := by
      intro w kind mask addr
      have hrv : readVexReg w mask (s₁.setMem s₂.mem) = readVexReg w mask s₁ := by cases w <;> rfl
      simp only [vexMaskmovLoadEff, setMem_evalAddr_aux, hrv]
      split; · rfl
      have hgo : ∀ (k i : Nat), w.bytes / kind.elemBytes - i = k →
          vexMaskmovLoadEff.go (s₁.setMem s₂.mem) (evalAddr s₁ addr insnLen) (readVexReg w mask s₁)
            kind.elemBytes (kind.elemBytes * 8) (w.bytes / kind.elemBytes) i =
          vexMaskmovLoadEff.go s₁ (evalAddr s₁ addr insnLen) (readVexReg w mask s₁)
            kind.elemBytes (kind.elemBytes * 8) (w.bytes / kind.elemBytes) i := by
        intro k; induction k with
        | zero =>
          intro i hk; have hge : ¬ (i < w.bytes / kind.elemBytes) := by omega
          conv => lhs; rw [vexMaskmovLoadEff.go.eq_def]
          conv => rhs; rw [vexMaskmovLoadEff.go.eq_def]
          simp [hge]
        | succ k ih =>
          intro i hk; have hlt : i < w.bytes / kind.elemBytes := by omega
          conv => lhs; rw [vexMaskmovLoadEff.go.eq_def]
          conv => rhs; rw [vexMaskmovLoadEff.go.eq_def]
          simp only [hlt, ↓reduceDIte]
          have hnext := ih (i + 1) (by omega)
          by_cases hm : (readVexReg w mask s₁).getLsbD (i * (kind.elemBytes * 8) + kind.elemBytes * 8 - 1) = true
          · simp only [hm, ↓reduceIte, setMem_mem_aux, hcr]
            cases s₁.mem.canRead _ _ <;> simp [hnext]
          · have hmF := Bool.eq_false_iff.mpr hm
            simp only [hmF, Bool.false_eq_true, ↓reduceIte]; exact hnext
      exact hgo (w.bytes / kind.elemBytes) 0 (Nat.sub_zero _)
    have hvms : ∀ w kind mask addr, vexMaskmovStoreEff (s₁.setMem s₂.mem) insnLen w kind mask addr =
        vexMaskmovStoreEff s₁ insnLen w kind mask addr := by
      intro w kind mask addr
      have hrv : readVexReg w mask (s₁.setMem s₂.mem) = readVexReg w mask s₁ := by cases w <;> rfl
      simp only [vexMaskmovStoreEff, setMem_evalAddr_aux, hrv]
      split; · rfl
      have hgo : ∀ (k i : Nat), w.bytes / kind.elemBytes - i = k →
          vexMaskmovStoreEff.go (s₁.setMem s₂.mem) (evalAddr s₁ addr insnLen) (readVexReg w mask s₁)
            kind.elemBytes (kind.elemBytes * 8) (w.bytes / kind.elemBytes) i =
          vexMaskmovStoreEff.go s₁ (evalAddr s₁ addr insnLen) (readVexReg w mask s₁)
            kind.elemBytes (kind.elemBytes * 8) (w.bytes / kind.elemBytes) i := by
        intro k; induction k with
        | zero =>
          intro i hk; have hge : ¬ (i < w.bytes / kind.elemBytes) := by omega
          conv => lhs; rw [vexMaskmovStoreEff.go.eq_def]
          conv => rhs; rw [vexMaskmovStoreEff.go.eq_def]
          simp [hge]
        | succ k ih =>
          intro i hk; have hlt : i < w.bytes / kind.elemBytes := by omega
          conv => lhs; rw [vexMaskmovStoreEff.go.eq_def]
          conv => rhs; rw [vexMaskmovStoreEff.go.eq_def]
          simp only [hlt, ↓reduceDIte]
          have hnext := ih (i + 1) (by omega)
          by_cases hm : (readVexReg w mask s₁).getLsbD (i * (kind.elemBytes * 8) + kind.elemBytes * 8 - 1) = true
          · simp only [hm, ↓reduceIte, setMem_mem_aux, hcw]
            cases s₁.mem.canWrite _ _ <;> simp [hnext]
          · have hmF := Bool.eq_false_iff.mpr hm
            simp only [hmF, Bool.false_eq_true, ↓reduceIte]; exact hnext
      exact hgo (w.bytes / kind.elemBytes) 0 (Nat.sub_zero _)
    have hefr : ∀ w elem mask fs reqAl src,
        evexFullReadEff (s₁.setMem s₂.mem) insnLen w elem mask fs reqAl src =
        evexFullReadEff s₁ insnLen w elem mask fs reqAl src := by
      intro w elem mask fs reqAl src
      cases src with
      | reg _ => rfl
      | mem addr =>
        unfold evexFullReadEff
        simp only [setMem_evalAddr_aux, hmre]
        have hact : evexAnyActiveMask (s₁.setMem s₂.mem) mask (w.bytes / elem.bytes) =
            evexAnyActiveMask s₁ mask (w.bytes / elem.bytes) := rfl
        have hkm : (s₁.setMem s₂.mem).readKMask mask.mask = s₁.readKMask mask.mask := rfl
        simp only [hact, hkm]
        split; · rfl
        split; · split <;> rfl
        split; · rfl
        split; · rfl
        have hgo : ∀ (k i : Nat), w.bytes / elem.bytes - i = k →
            evexFullReadEff.go (s₁.setMem s₂.mem) elem (evalAddr s₁ addr insnLen)
              (w.bytes / elem.bytes) (s₁.readKMask mask.mask) i =
            evexFullReadEff.go s₁ elem (evalAddr s₁ addr insnLen)
              (w.bytes / elem.bytes) (s₁.readKMask mask.mask) i := by
          intro k; induction k with
          | zero =>
            intro i hk; have hge : ¬ (i < w.bytes / elem.bytes) := by omega
            conv => lhs; rw [evexFullReadEff.go.eq_def]
            conv => rhs; rw [evexFullReadEff.go.eq_def]
            simp [hge]
          | succ k ih =>
            intro i hk; have hlt : i < w.bytes / elem.bytes := by omega
            conv => lhs; rw [evexFullReadEff.go.eq_def]
            conv => rhs; rw [evexFullReadEff.go.eq_def]
            simp only [hlt, ↓reduceDIte]
            have hnext := ih (i + 1) (by omega)
            by_cases hm : (s₁.readKMask mask.mask).getLsbD i = true
            · simp only [hm, ↓reduceIte, setMem_mem_aux, hcr]
              cases s₁.mem.canRead _ _ <;> simp [hnext]
            · have hmF := Bool.eq_false_iff.mpr hm
              simp only [hmF, Bool.false_eq_true, ↓reduceIte]; exact hnext
        exact hgo (w.bytes / elem.bytes) 0 (Nat.sub_zero _)
    have hepr : ∀ nBytes srcElem mask fs src,
        evexPartialReadEff (s₁.setMem s₂.mem) insnLen nBytes srcElem mask fs src =
        evexPartialReadEff s₁ insnLen nBytes srcElem mask fs src := by
      intro nBytes srcElem mask fs src
      cases src with
      | reg _ => rfl
      | mem addr =>
        unfold evexPartialReadEff
        have hkm : (s₁.setMem s₂.mem).readKMask mask.mask = s₁.readKMask mask.mask := rfl
        have hact : evexAnyActiveMask (s₁.setMem s₂.mem) mask (nBytes / srcElem.bytes) =
            evexAnyActiveMask s₁ mask (nBytes / srcElem.bytes) := rfl
        simp only [setMem_evalAddr_aux, hmre, hkm, hact]
        split; · rfl
        split; · rfl
        have hgo : ∀ (k i : Nat), nBytes / srcElem.bytes - i = k →
            evexPartialReadEff.go (s₁.setMem s₂.mem) srcElem (evalAddr s₁ addr insnLen)
              (nBytes / srcElem.bytes) (s₁.readKMask mask.mask) i =
            evexPartialReadEff.go s₁ srcElem (evalAddr s₁ addr insnLen)
              (nBytes / srcElem.bytes) (s₁.readKMask mask.mask) i := by
          intro k; induction k with
          | zero =>
            intro i hk; have hge : ¬ (i < nBytes / srcElem.bytes) := by omega
            conv => lhs; rw [evexPartialReadEff.go.eq_def]
            conv => rhs; rw [evexPartialReadEff.go.eq_def]
            simp [hge]
          | succ k ih =>
            intro i hk; have hlt : i < nBytes / srcElem.bytes := by omega
            conv => lhs; rw [evexPartialReadEff.go.eq_def]
            conv => rhs; rw [evexPartialReadEff.go.eq_def]
            simp only [hlt, ↓reduceDIte]
            have hnext := ih (i + 1) (by omega)
            by_cases hm : (s₁.readKMask mask.mask).getLsbD i = true
            · simp only [hm, ↓reduceIte, setMem_mem_aux, hcr]
              cases s₁.mem.canRead _ _ <;> simp [hnext]
            · have hmF := Bool.eq_false_iff.mpr hm
              simp only [hmF, Bool.false_eq_true, ↓reduceIte]; exact hnext
        exact hgo (nBytes / srcElem.bytes) 0 (Nat.sub_zero _)
    have hebr : ∀ totalBytes chunkBytes elem mask src,
        evexBroadcastReadEff (s₁.setMem s₂.mem) insnLen totalBytes chunkBytes elem mask src =
        evexBroadcastReadEff s₁ insnLen totalBytes chunkBytes elem mask src := by
      intro totalBytes chunkBytes elem mask src
      cases src with
      | reg _ => rfl
      | mem addr =>
        unfold evexBroadcastReadEff
        have hkm : (s₁.setMem s₂.mem).readKMask mask.mask = s₁.readKMask mask.mask := rfl
        have hact : evexAnyActiveMask (s₁.setMem s₂.mem) mask
              ((totalBytes / chunkBytes) * (chunkBytes / elem.bytes)) =
            evexAnyActiveMask s₁ mask ((totalBytes / chunkBytes) * (chunkBytes / elem.bytes)) := rfl
        simp only [setMem_evalAddr_aux, hmre, hkm, hact]
        split; · rfl
        split; · rfl
        have hgo : ∀ (k i : Nat), chunkBytes / elem.bytes - i = k →
            evexBroadcastReadEff.go (s₁.setMem s₂.mem) elem (evalAddr s₁ addr insnLen)
              (chunkBytes / elem.bytes) (totalBytes / chunkBytes) (s₁.readKMask mask.mask) i =
            evexBroadcastReadEff.go s₁ elem (evalAddr s₁ addr insnLen)
              (chunkBytes / elem.bytes) (totalBytes / chunkBytes) (s₁.readKMask mask.mask) i := by
          intro k; induction k with
          | zero =>
            intro i hk; have hge : ¬ (i < chunkBytes / elem.bytes) := by omega
            conv => lhs; rw [evexBroadcastReadEff.go.eq_def]
            conv => rhs; rw [evexBroadcastReadEff.go.eq_def]
            simp [hge]
          | succ k ih =>
            intro i hk; have hlt : i < chunkBytes / elem.bytes := by omega
            conv => lhs; rw [evexBroadcastReadEff.go.eq_def]
            conv => rhs; rw [evexBroadcastReadEff.go.eq_def]
            simp only [hlt, ↓reduceDIte]
            have hnext := ih (i + 1) (by omega)
            by_cases hm : evexBroadcastReadEff.anyCopyActive (chunkBytes / elem.bytes)
                (totalBytes / chunkBytes) (s₁.readKMask mask.mask) i 0 = true
            · simp only [hm, ↓reduceIte, setMem_mem_aux, hcr]
              cases s₁.mem.canRead _ _ <;> simp [hnext]
            · have hmF := Bool.eq_false_iff.mpr hm
              simp only [hmF, Bool.false_eq_true, ↓reduceIte]; exact hnext
        exact hgo (chunkBytes / elem.bytes) 0 (Nat.sub_zero _)
    have hemw : ∀ nBytes elem mask reqAl alignMask addr,
        evexMaskedWriteEff (s₁.setMem s₂.mem) insnLen nBytes elem mask reqAl alignMask addr =
        evexMaskedWriteEff s₁ insnLen nBytes elem mask reqAl alignMask addr := by
      intro nBytes elem mask reqAl alignMask addr
      unfold evexMaskedWriteEff
      have hkm : (s₁.setMem s₂.mem).readKMask mask.mask = s₁.readKMask mask.mask := rfl
      have hact : evexAnyActiveMask (s₁.setMem s₂.mem) mask (nBytes / elem.bytes) =
          evexAnyActiveMask s₁ mask (nBytes / elem.bytes) := rfl
      simp only [setMem_evalAddr_aux, hmwe, hkm, hact]
      split; · rfl
      split; · rfl
      split; · rfl
      have hgo : ∀ (k i : Nat), nBytes / elem.bytes - i = k →
          evexMaskedWriteEff.go (s₁.setMem s₂.mem) elem (evalAddr s₁ addr insnLen)
            (nBytes / elem.bytes) (s₁.readKMask mask.mask) i =
          evexMaskedWriteEff.go s₁ elem (evalAddr s₁ addr insnLen)
            (nBytes / elem.bytes) (s₁.readKMask mask.mask) i := by
        intro k; induction k with
        | zero =>
          intro i hk; have hge : ¬ (i < nBytes / elem.bytes) := by omega
          conv => lhs; rw [evexMaskedWriteEff.go.eq_def]
          conv => rhs; rw [evexMaskedWriteEff.go.eq_def]
          simp [hge]
        | succ k ih =>
          intro i hk; have hlt : i < nBytes / elem.bytes := by omega
          conv => lhs; rw [evexMaskedWriteEff.go.eq_def]
          conv => rhs; rw [evexMaskedWriteEff.go.eq_def]
          simp only [hlt, ↓reduceDIte]
          have hnext := ih (i + 1) (by omega)
          by_cases hm : (s₁.readKMask mask.mask).getLsbD i = true
          · simp only [hm, ↓reduceIte, setMem_mem_aux, hcw]
            cases s₁.mem.canWrite _ _ <;> simp [hnext]
          · have hmF := Bool.eq_false_iff.mpr hm
            simp only [hmF, Bool.false_eq_true, ↓reduceIte]; exact hnext
      exact hgo (nBytes / elem.bytes) 0 (Nat.sub_zero _)
    have hpop : ∀ mask n, evexMaskPopcount (s₁.setMem s₂.mem) mask n = evexMaskPopcount s₁ mask n :=
      fun _ _ => rfl
    cases inst with
    | syscall => exact absurd rfl hnot
    | mulDiv op sz src =>
      cases op with
      | mul | imul1 => dsimp only [instEffectsBase]; simp only [hrmr]
      | div | idiv =>
        all_goals
          have hdiv : readRmOperand s₁ sz src insnLen = readRmOperand (s₁.setMem s₂.mem) sz src insnLen :=
            readRmOperand_eq_of_agree hp (fun a ha => by
              apply hread a
              rcases ha with ⟨ea, n, hmem, hsp⟩
              cases hro : readRmOperand s₁ sz src insnLen <;>
                exact ⟨ea, n, by dsimp only [instEffectsBase]; simp [hro, hmem], hsp⟩)
          dsimp only [instEffectsBase]; simp only [hrmr, ← hdiv, setMem_readReg64_aux, setMem_readReg32_aux, setMem_readReg16_aux]
    | pop sz dst =>
      dsimp only [instEffectsBase]; simp only [setMem_mem_aux, setMem_readReg64_aux, hcr]
      cases s₁.mem.canRead (s₁.readReg64 .rsp) sz.bytes with
      | false => rfl
      | true =>
        congr 1
        cases dst with
        | reg _ | reg8 _ => rfl
        | mem addr =>
          have hea : evalAddr ((s₁.setMem s₂.mem).writeReg64 .rsp (s₁.readReg64 .rsp + BitVec.ofNat 64 sz.bytes)) addr insnLen =
              evalAddr (s₁.writeReg64 .rsp (s₁.readReg64 .rsp + BitVec.ofNat 64 sz.bytes)) addr insnLen := rfl
          simp only [rmWriteEff, memWriteEff, hea]
          have hm1 : ((s₁.setMem s₂.mem).writeReg64 .rsp (s₁.readReg64 .rsp + BitVec.ofNat 64 sz.bytes)).mem = s₂.mem := rfl
          have hm2 : (s₁.writeReg64 .rsp (s₁.readReg64 .rsp + BitVec.ofNat 64 sz.bytes)).mem = s₁.mem := rfl
          rw [hm1, hm2, hcw]
    | bitTest op sz dst bit =>
      have hbt : ∀ addr, bitTestMemAddr (s₁.setMem s₂.mem) sz addr bit insnLen =
          bitTestMemAddr s₁ sz addr bit insnLen := fun _ => by cases bit <;> rfl
      cases dst <;> cases op <;> (dsimp only [instEffectsBase]; simp only [hbt, hmre, hmrmw, hopr])
    | lockBitTest op sz addr bit =>
      have hbt : bitTestMemAddr (s₁.setMem s₂.mem) sz addr bit insnLen =
          bitTestMemAddr s₁ sz addr bit insnLen := by cases bit <;> rfl
      cases op <;> (dsimp only [instEffectsBase]; simp only [hbt, hmre, hmrmw])
    | mov _ _ src | push _ src | callInd src =>
      all_goals cases src <;> (dsimp only [instEffectsBase]; simp only [setMem_mem_aux, setMem_evalAddr_aux, setMem_readReg64_aux, hcr, hmwe, hrmw])
    | alu op _ dst src =>
      cases op <;> cases dst <;> cases src <;>
        (dsimp only [instEffectsBase]; simp only [setMem_mem_aux, setMem_evalAddr_aux, hcr, hopr, hrmrmw])
    | test _ lhs _ =>
      cases lhs <;> (dsimp only [instEffectsBase]; simp only [setMem_mem_aux, setMem_evalAddr_aux, hcr, hopr])
    | xchg _ dst src | xadd _ dst src =>
      all_goals cases dst <;> cases src <;>
        (dsimp only [instEffectsBase]; try simp only [setMem_mem_aux, setMem_evalAddr_aux, hcr, hcw, hmwe, hrmrmw])
    | cmpxchg _ _ src =>
      cases src <;> (dsimp only [instEffectsBase]; simp only [setMem_mem_aux, setMem_evalAddr_aux, hcr, hrmrmw])
    | lockAlu op _ _ src =>
      cases op <;> cases src <;>
        (dsimp only [instEffectsBase]; simp only [setMem_mem_aux, setMem_evalAddr_aux, hcr, hopr, hmrmw])
    | lockCmpxchg _ _ src | lockXadd _ _ src | xchgMem _ _ src =>
      all_goals cases src <;>
        (dsimp only [instEffectsBase]; simp only [setMem_mem_aux, setMem_evalAddr_aux, hcr, hcw, hmwe, hmrmw])
    | sseMove128 _ dst src | movqXmm dst src =>
      all_goals cases dst <;> cases src <;>
        (dsimp only [instEffectsBase]; try simp only [setMem_mem_aux, setMem_evalAddr_aux, hcr, hxw])
    | movss dst src | movsd dst src =>
      all_goals cases dst <;> cases src <;> (dsimp only [instEffectsBase]; try simp only [hxr, hxw])
    | sseCvt op _ _ =>
      cases op <;> (dsimp only [instEffectsBase]; simp only [hxr])
    | sseRound kind _ _ _ =>
      cases kind <;> (dsimp only [instEffectsBase]; simp only [setMem_cpu_aux, hxr])
    | sseFpLane op _ _ =>
      cases op <;> (dsimp only [instEffectsBase]; try simp only [setMem_cpu_aux, hxr])
    | sseHalfMem op _ _ =>
      cases op <;> (dsimp only [instEffectsBase]; simp only [setMem_evalAddr_aux, hmre, hmwe])
    | vexMoveLoad _ kind _ src =>
      cases kind <;> cases src <;>
        first
        | (dsimp only [instEffectsBase]; simp only [setMem_cpu_aux]; rfl)
        | dsimp only [instEffectsBase]; simp only [setMem_cpu_aux, hvr]
    | vexFpLane w op _ _ _ =>
      cases op with
      | movhlps | movlhps => dsimp only [instEffectsBase]; simp only [setMem_cpu_aux]; rfl
      | movddup =>
        cases w with
        | w128 => dsimp only [instEffectsBase]; simp only [setMem_cpu_aux, hxr]
        | w256 => dsimp only [instEffectsBase]; simp only [setMem_cpu_aux, hvr]
      | unpcklps | unpckhps | unpcklpd | unpckhpd | movshdup | movsldup =>
        dsimp only [instEffectsBase]; simp only [setMem_cpu_aux, hvr]
    | vexRound _ kind _ _ _ _ =>
      cases kind <;> (dsimp only [instEffectsBase]; simp only [setMem_cpu_aux, hxr, hvr])
    | opmaskMov _ dst src =>
      cases src <;> cases dst <;>
        (dsimp only [instEffectsBase]; simp only [setMem_cpu_aux, setMem_mem_aux, setMem_evalAddr_aux, hcr, hmwe]; try rfl)
    | evexMove _ _ dst src _ =>
      cases dst <;> cases src <;>
        (dsimp only [instEffectsBase]; simp only [setMem_cpu_aux, hefr, hemw]; try rfl)
    | evexMovq dst src =>
      cases dst <;> cases src <;>
        (dsimp only [instEffectsBase]; simp only [setMem_cpu_aux, setMem_evalAddr_aux, hmre, hmwe]; try rfl)
    | evexUnary op _ _ _ _ _ =>
      cases op <;> (dsimp only [instEffectsBase]; simp only [setMem_cpu_aux, hefr, hepr])
    | evexBin op _ _ _ _ _ =>
      cases op <;> (dsimp only [instEffectsBase]; simp only [setMem_cpu_aux, hefr, hepr])
    | evexLaneXfer isExt _ _ dst _ _ _ _ =>
      cases isExt with
      | false =>
        cases dst <;> (dsimp only [instEffectsBase]; simp only [Bool.false_eq_true, ↓reduceIte, setMem_cpu_aux, hepr])
      | true =>
        cases dst with
        | reg _ => dsimp only [instEffectsBase]; simp only [↓reduceIte, setMem_cpu_aux]
        | mem _ => dsimp only [instEffectsBase]; simp only [↓reduceIte, setMem_cpu_aux, setMem_mem_aux, setMem_evalAddr_aux, hcw, hemw]
    | evexCompressExpand isComp _ _ dst src _ =>
      cases isComp <;> cases dst <;> cases src <;>
        (dsimp only [instEffectsBase]; simp only [setMem_cpu_aux, setMem_evalAddr_aux, hpop, hmre, hmwe]; try rfl)
    | _ =>
      all_goals (dsimp only [instEffectsBase]; try simp only [setMem_mem_aux, setMem_cpu_aux, setMem_evalAddr_aux, setMem_readReg64_aux, setMem_rflags_aux, hcr, hmre, hmwe, hmrmw, hrmr, hrmw, hrmrmw, hxr, hxw, hvr, hvw, hvml, hvms, hefr, hebr])
  simp only [instEffects, hbase, hleak]

/-- Concrete witness: unaligned `.sseShiftReg` produces zero memory reads and `classicCtLeakVals = []`
    (no phantom unaligned 8-byte read). -/
theorem sseShiftReg_unaligned_no_phantom_read (op : SseShiftOp) (dst : XmmReg) (addr : MemAddr)
    (insnLen : Nat) (s s' : State)
    (hunaligned : (evalAddr s addr insnLen &&& 15#64) != 0#64) :
    instEffectsBase s s' (.sseShiftReg op dst (.mem addr)) insnLen = [] ∧
    classicCtLeakVals s (.sseShiftReg op dst (.mem addr)) insnLen = [] := by
  dsimp only [instEffectsBase, classicCtLeakVals]; simp [xmmReadEff, readXmmRm128, readMem128, hunaligned]

/-- Concrete witness: `.cmps` with unreadable `rsi` never performs a phantom read of `rdi`. -/
theorem cmps_unreadable_rsi_no_phantom_rdi_read (sz : OpSize) (pfx : RepPrefix) (insnLen : Nat)
    (s s' : State) (hactive : (pfx != .none && s.readReg64 .rcx == 0#64) = false)
    (hunread : s.mem.canRead (s.readReg64 .rsi) sz.bytes = false) :
    instEffectsBase s s' (.cmps sz pfx) insnLen = [] ∧
    classicCtLeakVals s (.cmps sz pfx) insnLen =
      (if pfx != .none then [s.readReg64 .rcx, dfBit s.rflags] else [dfBit s.rflags]) := by
  dsimp only [instEffectsBase, classicCtLeakVals]; simp [hactive, readOpSize, hunread]

/-- Concrete witness: memory `.bitTest` with non-`.reg` bit operand emits `classicCtLeakVals = []`
    (zero phantom memory read even if `bit = .mem _`). -/
theorem bitTest_mem_non_reg_no_phantom_read (op : BitTestOp) (sz : OpSize) (addr : MemAddr)
    (bit : Operand) (hnotReg : ∀ r, bit ≠ .reg r) (insnLen : Nat) (s : State) :
    classicCtLeakVals s (.bitTest op sz (.mem addr) bit) insnLen = [] := by
  cases bit with
  | reg r => exact absurd rfl (hnotReg r)
  | reg8 _ | imm _ | mem _ => rfl

/-! ## 4. Fail-Closed `.varTime` Coverage (All 10 Scalar FP / `MXCSR` Ops + `RCL` / `RCR`) -/

/-- True for every x86-64 instruction that must fail closed with `Effect.varTime` under `.classicCt`
    (all 10 scalar FP / `MXCSR` constructors plus `RCL` and `RCR`). -/
def isVarTimeInst : Instr → Bool
  | .sseFpBin .. | .sseFpSqrt .. | .sseFpCmp ..
  | .cvtsi2s .. | .cvtts2si .. | .cvts2si ..
  | .cvtss2sd .. | .cvtsd2ss .. | .stmxcsr .. | .ldmxcsr ..
  | .ssePackedFp .. | .ssePackedFpCmp .. | .sseCvt .. => true
  | .shift .rcl .. | .shift .rcr .. => true
  | _ => false

/-- Every fail-closed variable-time instruction (all 13 unconditional FP/`MXCSR` constructors plus
    `RCL`/`RCR`) emits `Effect.varTime`, yields `ctTrace? = none`, and fails `ctTraceEquiv` even
    against itself. -/
theorem varTime_ops_emit_varTime_and_reject_ct (inst : Instr) (hv : isVarTimeInst inst = true)
    (insnLen : Nat) (s s' : State) :
    Effect.varTime ∈ instEffects s s' inst insnLen ∧
    ctTrace? (instEffects s s' inst insnLen) = none ∧
    ¬ ctTraceEquiv (instEffects s s' inst insnLen) (instEffects s s' inst insnLen) := by
  have hmem : Effect.varTime ∈ instEffects s s' inst insnLen := by
    cases inst with
    | sseFpBin _ _ _ _ | sseFpSqrt _ _ _ | sseFpCmp _ _ _ _
    | cvtsi2s _ _ _ _ | cvtts2si _ _ _ _ | cvts2si _ _ _ _
    | cvtss2sd _ _ | cvtsd2ss _ _ | stmxcsr _ | ldmxcsr _
    | ssePackedFp _ _ _ _ | ssePackedFpCmp _ _ _ _ =>
      all_goals (dsimp only [instEffects, instEffectsBase, classicCtLeakVals]; simp)
    | sseCvt op _ _ =>
      cases op <;> (dsimp only [instEffects, instEffectsBase, classicCtLeakVals]; simp)
    | shift op _ _ _ =>
      cases op with
      | rcl =>
        have h : (ShiftOp.rcl == .rcl || ShiftOp.rcl == .rcr) = true := rfl
        dsimp only [instEffects, instEffectsBase, classicCtLeakVals]; simp [h]
      | rcr =>
        have h : (ShiftOp.rcr == .rcl || ShiftOp.rcr == .rcr) = true := rfl
        dsimp only [instEffects, instEffectsBase, classicCtLeakVals]; simp [h]
      | shl | shr | sar | rol | ror => dsimp only [isVarTimeInst] at hv; cases hv
    | _ => dsimp only [isVarTimeInst] at hv; cases hv
  exact ⟨hmem, ctTrace?_eq_none_of_mem_varTime hmem, not_ctTraceEquiv_of_mem_varTime hmem⟩

/-! ## 5. `.divOp` Operand Completeness (`DIV` / `IDIV`) -/

/-- For `.mulDiv .div` / `.idiv` with a readable divisor, `instEffects` emits `.divOp` capturing
    the exact operand width (including upper 64-bit `RDX` for `.Q64`), signedness, dividend, and
    divisor. -/
theorem mulDiv_div_idiv_emits_divOp (op : MulDivOp) (hop : op = .div ∨ op = .idiv)
    (sz : OpSize) (src : RmOperand) (insnLen : Nat) (s s' : State) (divisor : BitVec 64)
    (hread : readRmOperand s sz src insnLen = .ok divisor) :
    let divW : X86DivW :=
      match sz with
      | .B8 => .b8 | .W16 => .w16 | .D32 => .d32 | .Q64 => .q64 (s.readReg64 .rdx)
    let dividend : BitVec 64 :=
      match sz with
      | .B8 => (s.readReg16 .rax).zeroExtend 64
      | .W16 => ((s.readReg16 .rdx).zeroExtend 64 <<< 16) ||| (s.readReg16 .rax).zeroExtend 64
      | .D32 => ((s.readReg32 .rdx).zeroExtend 64 <<< 32) ||| (s.readReg32 .rax).zeroExtend 64
      | .Q64 => s.readReg64 .rax
    instEffects s s' (.mulDiv op sz src) insnLen =
      rmReadEff s insnLen sz.bytes src ++ [.divOp divW (op == .idiv) dividend divisor] := by
  cases sz <;> rcases hop with rfl | rfl <;> (dsimp only [instEffects, instEffectsBase, classicCtLeakVals]; simp [hread])

/-- If two `.Q64` `DIV`/`IDIV` executions with readable divisors satisfy `ctTraceEquiv`, then their
    full 128-bit `RDX:RAX` dividends and 64-bit divisors MUST agree. -/
theorem div64_ctTraceEquiv_forces_full_128bit_dividend_and_divisor
    (op : MulDivOp) (hop : op = .div ∨ op = .idiv) (src : RmOperand) (insnLen : Nat)
    (s₁ s₂ s₁' s₂' : State) (d₁ d₂ : BitVec 64)
    (hr₁ : readRmOperand s₁ .Q64 src insnLen = .ok d₁)
    (hr₂ : readRmOperand s₂ .Q64 src insnLen = .ok d₂)
    (hct : ctTraceEquiv (instEffects s₁ s₁' (.mulDiv op .Q64 src) insnLen)
                        (instEffects s₂ s₂' (.mulDiv op .Q64 src) insnLen)) :
    s₁.readReg64 .rdx = s₂.readReg64 .rdx ∧
    s₁.readReg64 .rax = s₂.readReg64 .rax ∧
    d₁ = d₂ := by
  rw [mulDiv_div_idiv_emits_divOp op hop .Q64 src insnLen s₁ s₁' d₁ hr₁,
      mulDiv_div_idiv_emits_divOp op hop .Q64 src insnLen s₂ s₂' d₂ hr₂] at hct
  rcases hct with ⟨t, h1, h2⟩
  cases src with
  | reg _ | reg8 _ =>
    simp [rmReadEff, ctTrace?, ctEffect?] at h1 h2
    rw [← h2] at h1
    simpa [AsmCore.Effect.divOp.injEq, X86DivW.q64.injEq] using h1
  | mem addr =>
    have hcr₁ : s₁.mem.canRead (evalAddr s₁ addr insnLen) 8 = true := readRmOperand_ok_canRead_aux hr₁
    have hcr₂ : s₂.mem.canRead (evalAddr s₂ addr insnLen) 8 = true := readRmOperand_ok_canRead_aux hr₂
    simp [rmReadEff, memReadEff, hcr₁, hcr₂, ctTrace?, ctEffect?] at h1 h2
    rw [← h2] at h1
    simp only [List.cons.injEq, AsmCore.Effect.divOp.injEq, X86DivW.q64.injEq] at h1
    exact ⟨h1.2.1.1, h1.2.1.2.2.1, h1.2.1.2.2.2⟩

/-! ## 6. Exact Timing-Relevant Operand Exposure & Secret Non-Leakage -/

/-- `BSF`, `BSR`, `TZCNT`, and `LZCNT` leak `[src]` when readable and `[]` on fault (independent of
    `dst` and invariant across `CpuProfile` because `TZCNT`/`LZCNT` fall back to `BSF`/`BSR` on
    baseline silicon); `POPCNT` is gated on `s.cpu.popcnt` (emitting `[]` on `#UD`). -/
theorem bitScan_popcnt_exact_leakage (sz : OpSize) (dst : Reg64) (src : RmOperand)
    (insnLen : Nat) (s : State) :
    classicCtLeakVals s (.bsf sz dst src) insnLen = rmDataVals s sz src insnLen ∧
    classicCtLeakVals s (.bsr sz dst src) insnLen = rmDataVals s sz src insnLen ∧
    classicCtLeakVals s (.tzcnt sz dst src) insnLen = rmDataVals s sz src insnLen ∧
    classicCtLeakVals s (.lzcnt sz dst src) insnLen = rmDataVals s sz src insnLen ∧
    classicCtLeakVals s (.popcnt sz dst src) insnLen =
      (if s.cpu.popcnt then rmDataVals s sz src insnLen else []) := by
  exact ⟨rfl, rfl, rfl, rfl, rfl⟩

/-- `PDEP`/`PEXT` expose `[src, mask]` when `s.cpu.bmi2` holds and `mask` is readable, and `[]`
    when `bmi2` is disabled or `mask` faults; `CPUID` exposes `[EAX, ECX]`; `XGETBV` exposes `[ECX]`. -/
theorem wave1_nonDit_exact_leakage (sz : OpSize) (dst src : Reg64) (mask : RmOperand)
    (insnLen : Nat) (s : State) :
    (s.cpu.bmi2 = false →
      classicCtLeakVals s (.pdep sz dst src mask) insnLen = [] ∧
      classicCtLeakVals s (.pext sz dst src mask) insnLen = []) ∧
    (s.cpu.bmi2 = true → ∀ mVal, readRmOperand s sz mask insnLen = .ok mVal →
      classicCtLeakVals s (.pdep sz dst src mask) insnLen = [s.readRegSize sz src, mVal] ∧
      classicCtLeakVals s (.pext sz dst src mask) insnLen = [s.readRegSize sz src, mVal]) ∧
    classicCtLeakVals s .cpuid insnLen =
      [(s.readReg32 .rax).zeroExtend 64, (s.readReg32 .rcx).zeroExtend 64] ∧
    classicCtLeakVals s .xgetbv insnLen = [(s.readReg32 .rcx).zeroExtend 64] := by
  refine ⟨fun hf => by dsimp only [classicCtLeakVals]; simp [hf],
    fun ht mVal hm => by dsimp only [classicCtLeakVals]; simp [ht, hm], rfl, rfl⟩

/-- Non-`RCL`/`RCR` shifts and `SHLD`/`SHRD` expose ONLY `[cl]` when `cnt = .cl` (never the
    shifted secret destination or `SHLD`/`SHRD` source value), and `[]` for immediate counts. -/
theorem shift_shld_shrd_leaks_only_cl (op : ShiftOp) (hnot : op ≠ .rcl ∧ op ≠ .rcr)
    (sz : OpSize) (dst : RmOperand) (src : Reg64) (imm : BitVec 8) (insnLen : Nat) (s : State) :
    let cl64 := (s.readReg8 .cl).zeroExtend 64
    classicCtLeakVals s (.shift op sz dst .cl) insnLen = [cl64] ∧
    classicCtLeakVals s (.shift op sz dst .one) insnLen = [] ∧
    classicCtLeakVals s (.shift op sz dst (.imm imm)) insnLen = [] ∧
    classicCtLeakVals s (.shld sz dst src .cl) insnLen = [cl64] ∧
    classicCtLeakVals s (.shld sz dst src (.imm imm)) insnLen = [] ∧
    classicCtLeakVals s (.shrd sz dst src .cl) insnLen = [cl64] ∧
    classicCtLeakVals s (.shrd sz dst src (.imm imm)) insnLen = [] := by
  have hfalse : (op == .rcl || op == .rcr) = false := by
    cases op with
    | rcl => exact absurd rfl hnot.1
    | rcr => exact absurd rfl hnot.2
    | shl | shr | sar | rol | ror => rfl
  dsimp only [classicCtLeakVals]; simp [hfalse, shiftCntVals]

/-- `.sseShiftReg` leaks ONLY the low 64-bit shift count (never the destination XMM register lanes
    nor the upper 64 bits of the count operand). -/
theorem sseShiftReg_leaks_only_count64 (op : SseShiftOp) (dst : XmmReg) (src : XmmRm)
    (insnLen : Nat) (s : State) (v : BitVec 128)
    (hread : readXmmRm128 s src insnLen true = .ok v) :
    classicCtLeakVals s (.sseShiftReg op dst src) insnLen = [v.extractLsb' 0 64] := by
  dsimp only [classicCtLeakVals]; simp [hread]

/-- Changing the secret destination XMM register `dst` (when `src ≠ .xmm dst`) leaves
    `.sseShiftReg`'s `instEffects` completely unchanged. -/
theorem sseShiftReg_secret_dst_non_leakage (op : SseShiftOp) (dst : XmmReg) (src : XmmRm)
    (hdisj : src ≠ .xmm dst) (insnLen : Nat) (s s' : State) (secretVal : BitVec 128) :
    instEffects s s' (.sseShiftReg op dst src) insnLen =
      instEffects (s.writeXmm dst secretVal) s' (.sseShiftReg op dst src) insnLen := by
  have hrx : readXmmRm128 (s.writeXmm dst secretVal) src insnLen true =
      readXmmRm128 s src insnLen true := by
    cases src with
    | mem _ => rfl
    | xmm r =>
      have hne : r ≠ dst := fun h => hdisj (by rw [h])
      cases r <;> cases dst <;> first | exact absurd rfl hne | rfl
  have hxre : xmmReadEff (s.writeXmm dst secretVal) insnLen 16 true src =
      xmmReadEff s insnLen 16 true src := by
    cases src <;> rfl
  dsimp only [instEffects, instEffectsBase, classicCtLeakVals]; simp [hrx, hxre]

/-- Memory `.bitTest` with `.reg rBit` leaks ONLY `[s.readRegSize sz rBit]` (never the secret
    target word at memory); register-dest `.bitTest` leaks `[]`. -/
theorem bitTest_exact_leakage (op : BitTestOp) (sz : OpSize) (addr : MemAddr) (rBit : Reg64)
    (rDst : Reg64) (rDst8 : Reg8) (bit : Operand) (insnLen : Nat) (s : State) :
    classicCtLeakVals s (.bitTest op sz (.mem addr) (.reg rBit)) insnLen = [s.readRegSize sz rBit] ∧
    classicCtLeakVals s (.bitTest op sz (.reg rDst) bit) insnLen = [] ∧
    classicCtLeakVals s (.bitTest op sz (.reg8 rDst8) bit) insnLen = [] := by
  exact ⟨rfl, rfl, rfl⟩

/-- String instructions with `pfx ≠ .none` and zero-trip `rcx == 0` emit `[0#64, dfBit s.rflags]`
    with zero memory reads and zero `rax` exposure. -/
theorem string_ops_zero_trip_exact (sz : OpSize) (pfx : RepPrefix) (hpfx : pfx ≠ .none)
    (insnLen : Nat) (s s' : State) (hrcx : s.readReg64 .rcx = 0#64) :
    let expected := [Effect.nonDit [0#64, dfBit s.rflags]]
    instEffects s s' (.movs sz pfx) insnLen = expected ∧
    instEffects s s' (.stos sz pfx) insnLen = expected ∧
    instEffects s s' (.lods sz pfx) insnLen = expected ∧
    instEffects s s' (.scas sz pfx) insnLen = expected ∧
    instEffects s s' (.cmps sz pfx) insnLen = expected := by
  have hp : (pfx != .none) = true := by
    cases pfx with
    | none => exact absurd rfl hpfx
    | rep | repne => rfl
  dsimp only [instEffects, instEffectsBase, classicCtLeakVals]; simp [hp, hrcx]

/-- Register-to-register `XCHG` is constant-time (`instEffects = []`, `classicCtLeakVals = []`). -/
theorem atomic_reg_xchg_ct_safe (sz : OpSize) (r1 r2 : Reg64) (r1b r2b : Reg8)
    (insnLen : Nat) (s s' : State) :
    instEffects s s' (.xchg sz (.reg r1) (.reg r2)) insnLen = [] ∧
    instEffects s s' (.xchg sz (.reg8 r1b) (.reg8 r2b)) insnLen = [] := by
  exact ⟨rfl, rfl⟩

/-- Direct witness: memory `XCHG`, `CMPXCHG`, `XADD`, and `LOCK` ALU/INC/DEC/CMPXCHG/XADD/`xchgMem`
    return `[]` for both `instEffectsBase` and `classicCtLeakVals` when the memory operand faults
    (`canRead = false`), guaranteeing zero phantom reads. -/
theorem atomic_faulting_mem_no_leak (sz : OpSize) (aluOp : AluOp) (uOp : UnaryOp)
    (addr : MemAddr) (r : Reg64) (insnLen : Nat) (s s' : State)
    (hfail : s.mem.canRead (evalAddr s addr insnLen) sz.bytes = false) :
    instEffects s s' (.xchg sz (.mem addr) (.reg r)) insnLen = [] ∧
    instEffects s s' (.xchg sz (.reg r) (.mem addr)) insnLen = [] ∧
    instEffects s s' (.cmpxchg sz (.mem addr) (.reg r)) insnLen = [] ∧
    instEffects s s' (.xadd sz (.mem addr) (.reg r)) insnLen = [] ∧
    instEffects s s' (.lockAlu aluOp sz addr (.reg r)) insnLen = [] ∧
    instEffects s s' (.lockIncDec uOp sz addr) insnLen = [] ∧
    instEffects s s' (.lockCmpxchg sz addr (.reg r)) insnLen = [] ∧
    instEffects s s' (.lockXadd sz addr (.reg r)) insnLen = [] ∧
    instEffects s s' (.xchgMem sz addr (.reg r)) insnLen = [] := by
  have hro : readOpSize s.mem sz (evalAddr s addr insnLen) = none := by
    simp [readOpSize, hfail]
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · dsimp only [instEffects, instEffectsBase, classicCtLeakVals]; simp [rmRmwEff, memRmwEff, readRmOperand, hfail, hro]
  · dsimp only [instEffects, instEffectsBase, classicCtLeakVals]; simp [rmRmwEff, memRmwEff, readRmOperand, hfail, hro]
  · dsimp only [instEffects, instEffectsBase, classicCtLeakVals]; simp [rmRmwEff, memRmwEff, readRmOperand, hfail, hro]
  · dsimp only [instEffects, instEffectsBase, classicCtLeakVals]; simp [rmRmwEff, memRmwEff, readRmOperand, hfail, hro]
  · cases aluOp <;>
      (dsimp only [instEffects, instEffectsBase, classicCtLeakVals]; simp [memRmwEff, hfail, hro])
  · dsimp only [instEffects, instEffectsBase, classicCtLeakVals]; simp [memRmwEff, memDataVal, hfail, hro]
  · dsimp only [instEffects, instEffectsBase, classicCtLeakVals]; simp [memRmwEff, hfail, hro]
  · dsimp only [instEffects, instEffectsBase, classicCtLeakVals]; simp [memRmwEff, hfail, hro]
  · dsimp only [instEffects, instEffectsBase, classicCtLeakVals]; simp [memRmwEff, hfail, hro]

/-- Direct witness: faulting `.lockBitTest` emits `instEffectsBase = []` and performs zero phantom
    memory reads — exposing only the register bit-index `[s.readRegSize sz rBit]` for `.reg rBit`
    (needed to compute the faulting bit-word address) and `[]` for `.imm`. -/
theorem lockBitTest_faulting_mem_no_phantom_read (op : BitTestOp) (sz : OpSize) (addr : MemAddr)
    (rBit : Reg64) (imm : BitVec 64) (insnLen : Nat) (s s' : State)
    (hfailReg : s.mem.canRead (bitTestMemAddr s sz addr (.reg rBit) insnLen) sz.bytes = false)
    (hfailImm : s.mem.canRead (bitTestMemAddr s sz addr (.imm imm) insnLen) sz.bytes = false) :
    instEffects s s' (.lockBitTest op sz addr (.reg rBit)) insnLen =
      [.nonDit [s.readRegSize sz rBit]] ∧
    instEffects s s' (.lockBitTest op sz addr (.imm imm)) insnLen = [] := by
  have hroReg : readOpSize s.mem sz (bitTestMemAddr s sz addr (.reg rBit) insnLen) = none := by
    simp [readOpSize, hfailReg]
  have hroImm : readOpSize s.mem sz (bitTestMemAddr s sz addr (.imm imm) insnLen) = none := by
    simp [readOpSize, hfailImm]
  constructor
  · cases op <;>
      (dsimp only [instEffects, instEffectsBase, classicCtLeakVals]; simp [memReadEff, memRmwEff, memDataVal, hfailReg, hroReg])
  · cases op <;>
      (dsimp only [instEffects, instEffectsBase, classicCtLeakVals]; simp [memReadEff, memRmwEff, memDataVal, hfailImm, hroImm])

/-- `lockAlu .adc`/`.sbb` with readable operands exposes `cfBit s.rflags` (never `AF`), while
    `lockAlu` with an immediate operand omits the immediate constant from `.nonDit`. -/
theorem lockAlu_adc_imm_exact (sz : OpSize) (addr : MemAddr) (imm : BitVec 64)
    (insnLen : Nat) (s : State) (vDst : BitVec 64)
    (hread : readOpSize s.mem sz (evalAddr s addr insnLen) = some vDst) :
    classicCtLeakVals s (.lockAlu .adc sz addr (.imm imm)) insnLen = [vDst, cfBit s.rflags] ∧
    classicCtLeakVals s (.lockAlu .add sz addr (.imm imm)) insnLen = [vDst] := by
  have h1 : (AluOp.adc == .adc || AluOp.adc == .sbb) = true := rfl
  have h2 : (AluOp.add == .adc || AluOp.add == .sbb) = false := rfl
  dsimp only [classicCtLeakVals]; simp [hread, readOperand, h1, h2]

/-- Direct witness: `CMPXCHG16B` and `LOCK CMPXCHG16B` emit `[]` when disabled, unaligned, or
    unreadable, guaranteeing zero phantom 128-bit memory reads. -/
theorem cmpxchg16b_faulting_or_disabled_no_leak (addr : MemAddr) (insnLen : Nat) (s s' : State)
    (h : s.cpu.cmpxchg16b = false ∨
         ((evalAddr s addr insnLen &&& 15#64) == 0#64) = false ∨
         s.mem.canRead (evalAddr s addr insnLen) 16 = false) :
    instEffects s s' (.cmpxchg16b addr) insnLen = [] ∧
    instEffects s s' (.lockCmpxchg16b addr) insnLen = [] := by
  rcases h with h | h | h <;>
    (dsimp only [instEffects, instEffectsBase, classicCtLeakVals]; simp [memRmwEff, h])

/-- Baseline integer ALU, data movement, stack, control-flow, immediate-count integer SSE2, and
    Wave 1 constant-time BMI1/BMI2/ADX/MOVBE/flag/prefetch instructions have `classicCtLeakVals = []`
    (no `.nonDit` event emitted). -/
theorem baseline_ct_ops_have_empty_leakVals (s : State) (insnLen : Nat)
    (sz : OpSize) (dst : RmOperand) (src : Operand) (r : Reg64) (x : XmmReg) (xr : XmmRm)
    (aluOp : AluOp) (uOp : UnaryOp) (cc : CondCode) (imm : BitVec 64) (imm8 : BitVec 8)
    (sseBit : SseBitOp) (sseInt : SsePackedIntOp) (sseShuf : SseShuffleOp) (sseSh : SseShiftOp) :
    let addr : MemAddr := { base := some r }
    classicCtLeakVals s (.mov sz dst src) insnLen = [] ∧
    classicCtLeakVals s (.alu aluOp sz dst src) insnLen = [] ∧
    classicCtLeakVals s (.test sz dst src) insnLen = [] ∧
    classicCtLeakVals s (.unary uOp sz dst) insnLen = [] ∧
    classicCtLeakVals s (.imul2 sz r dst) insnLen = [] ∧
    classicCtLeakVals s (.imul3 sz r dst imm) insnLen = [] ∧
    classicCtLeakVals s (.cmovcc cc sz r dst) insnLen = [] ∧
    classicCtLeakVals s (.setcc cc dst) insnLen = [] ∧
    classicCtLeakVals s (.sseBitwise sseBit x xr) insnLen = [] ∧
    classicCtLeakVals s (.ssePackedInt sseInt x xr) insnLen = [] ∧
    classicCtLeakVals s (.sseShuffle sseShuf x xr imm8) insnLen = [] ∧
    classicCtLeakVals s (.sseShiftImm sseSh x imm8) insnLen = [] ∧
    classicCtLeakVals s (.pmovmskb r x) insnLen = [] ∧
    classicCtLeakVals s (.pushf sz) insnLen = [] ∧
    classicCtLeakVals s (.popf sz) insnLen = [] ∧
    classicCtLeakVals s .lahf insnLen = [] ∧
    classicCtLeakVals s .sahf insnLen = [] ∧
    classicCtLeakVals s (.movbeLoad sz r addr) insnLen = [] ∧
    classicCtLeakVals s (.movbeStore sz addr r) insnLen = [] ∧
    classicCtLeakVals s (.andn sz r r dst) insnLen = [] ∧
    classicCtLeakVals s (.bextr sz r dst r) insnLen = [] ∧
    classicCtLeakVals s (.blsi sz r dst) insnLen = [] ∧
    classicCtLeakVals s (.blsmsk sz r dst) insnLen = [] ∧
    classicCtLeakVals s (.blsr sz r dst) insnLen = [] ∧
    classicCtLeakVals s (.bzhi sz r dst r) insnLen = [] ∧
    classicCtLeakVals s (.mulx sz r r dst) insnLen = [] ∧
    classicCtLeakVals s (.rorx sz r dst imm8) insnLen = [] ∧
    classicCtLeakVals s (.shlx sz r dst r) insnLen = [] ∧
    classicCtLeakVals s (.shrx sz r dst r) insnLen = [] ∧
    classicCtLeakVals s (.sarx sz r dst r) insnLen = [] ∧
    classicCtLeakVals s (.adcx sz r dst) insnLen = [] ∧
    classicCtLeakVals s (.adox sz r dst) insnLen = [] ∧
    classicCtLeakVals s (.prefetch 0#8 addr) insnLen = [] ∧
    classicCtLeakVals s (.prefetchw addr) insnLen = [] := by
  exact ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl,
         rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl,
         rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

/-- Wave 2A `.classicCt` classification: all 25 SSE1–SSE4.2 constructors emit `classicCtLeakVals = []`,
    while profile-gated `.sseRound` (`SSE4.1`) and `.pcmpStr` (`SSE4.2`) fail closed with
    `Effect.varTime` when enabled and emit `[]` when disabled (`#UD`). -/
theorem wave2a_ct_leakVals_and_gated_varTime (s s' : State) (insnLen : Nat)
    (opInt : SsePackedIntExtOp) (opFp : SsePackedFpOp) (wFp : SsePackedFpWidth)
    (opCvt : SseCvtOp) (rKind : SseRoundKind) (isPd : Bool) (opLane : SseFpLaneOp)
    (opHalf : SseHalfMemOp) (opBImm : SseBlendImmOp) (opBVar : SseBlendVarOp)
    (opPmov : SsePmovExtOp) (wElem : SseElemWidth) (ntKind : Movnt128Kind)
    (pcmpKind : PcmpStrKind) (sz1 sz2 : OpSize) (r : Reg64) (rm : RmOperand)
    (x : XmmReg) (xr : XmmRm) (addr : MemAddr) (imm : BitVec 8) :
    classicCtLeakVals s (.ssePackedIntExt opInt x xr) insnLen = [] ∧
    classicCtLeakVals s (.ssePackedFp opFp wFp x xr) insnLen = [] ∧
    classicCtLeakVals s (.ssePackedFpCmp wFp x xr imm) insnLen = [] ∧
    classicCtLeakVals s (.sseCvt opCvt x xr) insnLen = [] ∧
    classicCtLeakVals s (.sseRound rKind x xr imm) insnLen = [] ∧
    classicCtLeakVals s (.sseShufFp isPd x xr imm) insnLen = [] ∧
    classicCtLeakVals s (.sseFpLane opLane x xr) insnLen = [] ∧
    classicCtLeakVals s (.sseMovmskFp isPd r x) insnLen = [] ∧
    classicCtLeakVals s (.sseHalfMem opHalf x addr) insnLen = [] ∧
    classicCtLeakVals s (.lddqu x addr) insnLen = [] ∧
    classicCtLeakVals s (.palignr x xr imm) insnLen = [] ∧
    classicCtLeakVals s (.sseBlendImm opBImm x xr imm) insnLen = [] ∧
    classicCtLeakVals s (.sseBlendVar opBVar x xr) insnLen = [] ∧
    classicCtLeakVals s (.ptest x xr) insnLen = [] ∧
    classicCtLeakVals s (.ssePmovExt opPmov x xr) insnLen = [] ∧
    classicCtLeakVals s (.pinsr wElem x rm imm) insnLen = [] ∧
    classicCtLeakVals s (.pextr wElem rm x imm) insnLen = [] ∧
    classicCtLeakVals s (.pextrw41 rm x imm) insnLen = [] ∧
    classicCtLeakVals s (.insertps x xr imm) insnLen = [] ∧
    classicCtLeakVals s (.extractps rm x imm) insnLen = [] ∧
    classicCtLeakVals s (.movnti sz1 addr r) insnLen = [] ∧
    classicCtLeakVals s (.movnt128 ntKind addr x) insnLen = [] ∧
    classicCtLeakVals s (.movntdqa x addr) insnLen = [] ∧
    classicCtLeakVals s (.crc32 sz1 sz2 r rm) insnLen = [] ∧
    classicCtLeakVals s (.pcmpStr pcmpKind x xr imm) insnLen = [] ∧
    (s.cpu.sse4_1 = true → Effect.varTime ∈ instEffects s s' (.sseRound rKind x xr imm) insnLen) ∧
    (s.cpu.sse4_1 = false → instEffects s s' (.sseRound rKind x xr imm) insnLen = []) ∧
    (s.cpu.sse4_2 = true → Effect.varTime ∈ instEffects s s' (.pcmpStr pcmpKind x xr imm) insnLen) ∧
    (s.cpu.sse4_2 = false → instEffects s s' (.pcmpStr pcmpKind x xr imm) insnLen = []) := by
  refine ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl,
          rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, ?_, ?_, ?_, ?_⟩
  · intro h; cases rKind <;> (dsimp only [instEffects, instEffectsBase, classicCtLeakVals]; simp [h])
  · intro h; dsimp only [instEffects, instEffectsBase, classicCtLeakVals]; simp [h]
  · intro h; dsimp only [instEffects, instEffectsBase, classicCtLeakVals]; simp [h]
  · intro h; dsimp only [instEffects, instEffectsBase, classicCtLeakVals]; simp [h]

/-- Wave 2B `.classicCt` classification across all 54 `AVX`/`AVX2`/`F16C`/`FMA3` constructors:
    - All 53 non-`vexShiftReg` Wave 2B constructors have `classicCtLeakVals = []`;
    - `.vexShiftReg` leaks strictly the low 64-bit shift count when enabled (`[]` when disabled);
    - All 13 VEX FP, `F16C`, and `FMA3` constructors fail closed with `Effect.varTime` when enabled
      and emit `[]` when disabled (`#UD`). -/
theorem wave2b_ct_leakVals_and_gated_varTime (s s' : State) (insnLen : Nat)
    (w : VexWidth) (mvKind : VexMoveKind) (halfOp : SseHalfMemOp) (bitOp : SseBitOp)
    (tKind : VexTestKind) (mKind : VexMovmskKind) (pInt : SsePackedIntOp)
    (pIntExt : SsePackedIntExtOp) (shufOp : SseShuffleOp) (shOp : SseShiftOp)
    (vShOp : VexVarShiftOp) (bImmOp : VexBlendImmOp) (bVarOp : VexBlendVarOp)
    (pmovOp : SsePmovExtOp) (ew : SseElemSize) (bcOp : VexBroadcastOp) (permOp : VexPermOp)
    (laneOp : SseFpLaneOp) (mmKind : VexMaskmovKind) (fpOp : SsePackedFpOp)
    (fpW : SsePackedFpWidth) (scCvt : VexScalarCvtOp) (cvtOp : SseCvtOp)
    (rKind : SseRoundKind) (fKind : FmaKind) (fOrd : FmaOrder) (fSh : FmaShape)
    (b1 b2 : Bool) (sz : OpSize) (r : Reg64) (rm : RmOperand)
    (x1 x2 x3 : XmmReg) (xr : XmmRm) (addr : MemAddr) (imm : BitVec 8) :
    classicCtLeakVals s .vzeroupper insnLen = [] ∧
    classicCtLeakVals s .vzeroall insnLen = [] ∧
    classicCtLeakVals s (.vexMoveLoad w mvKind x1 xr) insnLen = [] ∧
    classicCtLeakVals s (.vexMoveStore w mvKind addr x1) insnLen = [] ∧
    classicCtLeakVals s (.vexMovdToXmm x1 rm) insnLen = [] ∧
    classicCtLeakVals s (.vexMovdFromXmm rm x1) insnLen = [] ∧
    classicCtLeakVals s (.vexMovqToXmm x1 rm) insnLen = [] ∧
    classicCtLeakVals s (.vexMovqFromXmm rm x1) insnLen = [] ∧
    classicCtLeakVals s (.vexMovqXmm x1 xr) insnLen = [] ∧
    classicCtLeakVals s (.vexMovqStore addr x1) insnLen = [] ∧
    classicCtLeakVals s (.vexMovScalarLoad b1 x1 addr) insnLen = [] ∧
    classicCtLeakVals s (.vexMovScalarStore b1 addr x1) insnLen = [] ∧
    classicCtLeakVals s (.vexMovScalarReg b1 x1 x2 x3) insnLen = [] ∧
    classicCtLeakVals s (.vexHalfMemLoad halfOp x1 x2 addr) insnLen = [] ∧
    classicCtLeakVals s (.vexHalfMemStore halfOp addr x1) insnLen = [] ∧
    classicCtLeakVals s (.vexBitwise w bitOp b1 x1 x2 xr) insnLen = [] ∧
    classicCtLeakVals s (.vexTest w tKind x1 xr) insnLen = [] ∧
    classicCtLeakVals s (.vexMovmsk w mKind r x1) insnLen = [] ∧
    classicCtLeakVals s (.vexPackedInt w pInt x1 x2 xr) insnLen = [] ∧
    classicCtLeakVals s (.vexPackedIntExt w pIntExt x1 x2 xr) insnLen = [] ∧
    classicCtLeakVals s (.vexShuffle w shufOp x1 xr imm) insnLen = [] ∧
    classicCtLeakVals s (.vexShiftImm w shOp x1 x2 imm) insnLen = [] ∧
    classicCtLeakVals s (.vexVarShift w vShOp x1 x2 xr) insnLen = [] ∧
    classicCtLeakVals s (.vexPalignr w x1 x2 xr imm) insnLen = [] ∧
    classicCtLeakVals s (.vexBlendImm w bImmOp x1 x2 xr imm) insnLen = [] ∧
    classicCtLeakVals s (.vexBlendVar w bVarOp x1 x2 xr x3) insnLen = [] ∧
    classicCtLeakVals s (.vexPmovExt w pmovOp x1 xr) insnLen = [] ∧
    classicCtLeakVals s (.vexPinsr ew x1 x2 rm imm) insnLen = [] ∧
    classicCtLeakVals s (.vexPextr ew rm x1 imm) insnLen = [] ∧
    classicCtLeakVals s (.vexInsertps x1 x2 xr imm) insnLen = [] ∧
    classicCtLeakVals s (.vexExtractps rm x1 imm) insnLen = [] ∧
    classicCtLeakVals s (.vexBroadcast w bcOp x1 xr) insnLen = [] ∧
    classicCtLeakVals s (.vexInsert128 b1 x1 x2 xr imm) insnLen = [] ∧
    classicCtLeakVals s (.vexExtract128 b1 xr x1 imm) insnLen = [] ∧
    classicCtLeakVals s (.vexPerm2x128 b1 x1 x2 xr imm) insnLen = [] ∧
    classicCtLeakVals s (.vexPerm w permOp x1 x2 xr imm) insnLen = [] ∧
    classicCtLeakVals s (.vexShufFp w b1 x1 x2 xr imm) insnLen = [] ∧
    classicCtLeakVals s (.vexFpLane w laneOp x1 x2 xr) insnLen = [] ∧
    classicCtLeakVals s (.vexMaskmovLoad w mmKind x1 x2 addr) insnLen = [] ∧
    classicCtLeakVals s (.vexMaskmovStore w mmKind addr x1 x2) insnLen = [] ∧
    classicCtLeakVals s (.vexScalarFp fpOp b1 x1 x2 xr) insnLen = [] ∧
    classicCtLeakVals s (.vexScalarFpCmp b1 x1 x2 xr imm) insnLen = [] ∧
    classicCtLeakVals s (.vexUcomi b1 b2 x1 xr) insnLen = [] ∧
    classicCtLeakVals s (.vexScalarCvt scCvt x1 x2 xr) insnLen = [] ∧
    classicCtLeakVals s (.vexCvtFpToGp b1 b2 sz r xr) insnLen = [] ∧
    classicCtLeakVals s (.vexCvtGpToFp b1 sz x1 x2 rm) insnLen = [] ∧
    classicCtLeakVals s (.vexPackedFp w fpOp fpW x1 x2 xr) insnLen = [] ∧
    classicCtLeakVals s (.vexPackedFpCmp w fpW x1 x2 xr imm) insnLen = [] ∧
    classicCtLeakVals s (.vexCvt w cvtOp x1 xr) insnLen = [] ∧
    classicCtLeakVals s (.vexRound w rKind x1 x2 xr imm) insnLen = [] ∧
    classicCtLeakVals s (.vcvtph2ps w x1 xr) insnLen = [] ∧
    classicCtLeakVals s (.vcvtps2ph w xr x1 imm) insnLen = [] ∧
    classicCtLeakVals s (.vexFma fKind fOrd fSh x1 x2 xr) insnLen = [] ∧
    -- vexShiftReg: leaks only low 64 bits of shift count when enabled, [] when disabled
    (∀ v, requireAvxForWidth w true s.cpu = true →
      readXmmRm128 s xr insnLen false = .ok v →
      classicCtLeakVals s (.vexShiftReg w shOp x1 x2 xr) insnLen = [v.extractLsb' 0 64]) ∧
    (requireAvxForWidth w true s.cpu = false →
      classicCtLeakVals s (.vexShiftReg w shOp x1 x2 xr) insnLen = []) ∧
    -- All 13 VEX FP, F16C, & FMA3 constructors fail closed with .varTime when enabled & [] when disabled
    (s.cpu.avxEnabled = true →
      Effect.varTime ∈ instEffects s s' (.vexScalarFp fpOp b1 x1 x2 xr) insnLen ∧
      Effect.varTime ∈ instEffects s s' (.vexScalarFpCmp b1 x1 x2 xr imm) insnLen ∧
      Effect.varTime ∈ instEffects s s' (.vexUcomi b1 b2 x1 xr) insnLen ∧
      Effect.varTime ∈ instEffects s s' (.vexScalarCvt scCvt x1 x2 xr) insnLen ∧
      Effect.varTime ∈ instEffects s s' (.vexCvtFpToGp b1 b2 sz r xr) insnLen ∧
      Effect.varTime ∈ instEffects s s' (.vexCvtGpToFp b1 sz x1 x2 rm) insnLen ∧
      Effect.varTime ∈ instEffects s s' (.vexPackedFp w fpOp fpW x1 x2 xr) insnLen ∧
      Effect.varTime ∈ instEffects s s' (.vexPackedFpCmp w fpW x1 x2 xr imm) insnLen ∧
      Effect.varTime ∈ instEffects s s' (.vexCvt w cvtOp x1 xr) insnLen ∧
      Effect.varTime ∈ instEffects s s' (.vexRound w rKind x1 x2 xr imm) insnLen) ∧
    (s.cpu.avxEnabled = false →
      instEffects s s' (.vexScalarFp fpOp b1 x1 x2 xr) insnLen = [] ∧
      instEffects s s' (.vexScalarFpCmp b1 x1 x2 xr imm) insnLen = [] ∧
      instEffects s s' (.vexUcomi b1 b2 x1 xr) insnLen = [] ∧
      instEffects s s' (.vexScalarCvt scCvt x1 x2 xr) insnLen = [] ∧
      instEffects s s' (.vexCvtFpToGp b1 b2 sz r xr) insnLen = [] ∧
      instEffects s s' (.vexCvtGpToFp b1 sz x1 x2 rm) insnLen = [] ∧
      instEffects s s' (.vexPackedFp w fpOp fpW x1 x2 xr) insnLen = [] ∧
      instEffects s s' (.vexPackedFpCmp w fpW x1 x2 xr imm) insnLen = [] ∧
      instEffects s s' (.vexCvt w cvtOp x1 xr) insnLen = [] ∧
      instEffects s s' (.vexRound w rKind x1 x2 xr imm) insnLen = []) ∧
    ((s.cpu.avxEnabled && s.cpu.f16c) = true →
      Effect.varTime ∈ instEffects s s' (.vcvtph2ps w x1 xr) insnLen ∧
      Effect.varTime ∈ instEffects s s' (.vcvtps2ph w xr x1 imm) insnLen) ∧
    ((s.cpu.avxEnabled && s.cpu.f16c) = false →
      instEffects s s' (.vcvtph2ps w x1 xr) insnLen = [] ∧
      instEffects s s' (.vcvtps2ph w xr x1 imm) insnLen = []) ∧
    ((s.cpu.avxEnabled && s.cpu.fma) = true →
      Effect.varTime ∈ instEffects s s' (.vexFma fKind fOrd fSh x1 x2 xr) insnLen) ∧
    ((s.cpu.avxEnabled && s.cpu.fma) = false →
      instEffects s s' (.vexFma fKind fOrd fSh x1 x2 xr) insnLen = []) := by
  refine ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl,
          rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl,
          rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl,
          rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl,
          rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl,
          rfl, rfl, rfl, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro v hc hr; dsimp only [classicCtLeakVals]; simp [hc, hr]
  · intro hc; dsimp only [classicCtLeakVals]; simp [hc]
  · intro h
    refine ⟨by dsimp only [instEffects, instEffectsBase, classicCtLeakVals]; simp [h],
            by dsimp only [instEffects, instEffectsBase, classicCtLeakVals]; simp [h],
            by dsimp only [instEffects, instEffectsBase, classicCtLeakVals]; simp [h],
            by cases scCvt <;> (dsimp only [instEffects, instEffectsBase, classicCtLeakVals]; simp [h]),
            by dsimp only [instEffects, instEffectsBase, classicCtLeakVals]; simp [h],
            by dsimp only [instEffects, instEffectsBase, classicCtLeakVals]; simp [h],
            by dsimp only [instEffects, instEffectsBase, classicCtLeakVals]; simp [h],
            by dsimp only [instEffects, instEffectsBase, classicCtLeakVals]; simp [h],
            by dsimp only [instEffects, instEffectsBase, classicCtLeakVals]; simp [h],
            by cases rKind <;> (dsimp only [instEffects, instEffectsBase, classicCtLeakVals]; simp [h])⟩
  · intro h
    refine ⟨by dsimp only [instEffects, instEffectsBase, classicCtLeakVals]; simp [h],
            by dsimp only [instEffects, instEffectsBase, classicCtLeakVals]; simp [h],
            by dsimp only [instEffects, instEffectsBase, classicCtLeakVals]; simp [h],
            by dsimp only [instEffects, instEffectsBase, classicCtLeakVals]; simp [h],
            by dsimp only [instEffects, instEffectsBase, classicCtLeakVals]; simp [h],
            by dsimp only [instEffects, instEffectsBase, classicCtLeakVals]; simp [h],
            by dsimp only [instEffects, instEffectsBase, classicCtLeakVals]; simp [h],
            by dsimp only [instEffects, instEffectsBase, classicCtLeakVals]; simp [h],
            by dsimp only [instEffects, instEffectsBase, classicCtLeakVals]; simp [h],
            by dsimp only [instEffects, instEffectsBase, classicCtLeakVals]; simp [h]⟩
  · intro h
    exact ⟨by dsimp only [instEffects, instEffectsBase, classicCtLeakVals]; simp [h],
           by dsimp only [instEffects, instEffectsBase, classicCtLeakVals]; simp [h]⟩
  · intro h
    exact ⟨by dsimp only [instEffects, instEffectsBase, classicCtLeakVals]; simp [h],
           by dsimp only [instEffects, instEffectsBase, classicCtLeakVals]; simp [h]⟩
  · intro h; dsimp only [instEffects, instEffectsBase, classicCtLeakVals]; simp [h]
  · intro h; dsimp only [instEffects, instEffectsBase, classicCtLeakVals]; simp [h]

/-- Wave 3A `.classicCt` classification across all 19 `AES-NI`/`VAES`, `PCLMULQDQ`/`VPCLMULQDQ`,
    `SHA-NI`, `GFNI`, entropy/timestamp, and cache-flush constructors:
    - All 19 constructors are hardware constant-time (`classicCtLeakVals = []`, zero `Effect.varTime`
      so `ctTrace?` succeeds and `ctTraceEquiv` is reflexive);
    - `RDRAND`/`RDSEED`/`RDTSC`/`RDTSCP` emit empty `instEffects`;
    - `CLFLUSH`/`CLFLUSHOPT`/`CLWB` emit `[.memRead ea 0]` when feature-enabled and 1-byte readable,
      and `[]` otherwise;
    - Every feature-gated Wave 3A instruction emits `[]` when disabled in `s.cpu`. -/
theorem wave3a_ct_leakVals_and_ditSafe (s s' : State) (insnLen : Nat)
    (w : VexWidth) (aesOp : AesOp) (shaOp : ShaOp) (gfOp : GfniAffineOp) (cfKind : CacheFlushKind)
    (sz : OpSize) (r : Reg64) (x1 x2 : XmmReg) (xr : XmmRm) (addr : MemAddr) (imm : BitVec 8) :
    classicCtLeakVals s (.aesRound aesOp x1 xr) insnLen = [] ∧
    classicCtLeakVals s (.aesImc x1 xr) insnLen = [] ∧
    classicCtLeakVals s (.aesKeygenAssist x1 xr imm) insnLen = [] ∧
    classicCtLeakVals s (.vaesRound w aesOp x1 x2 xr) insnLen = [] ∧
    classicCtLeakVals s (.vaesImc x1 xr) insnLen = [] ∧
    classicCtLeakVals s (.vaesKeygenAssist x1 xr imm) insnLen = [] ∧
    classicCtLeakVals s (.pclmulqdq x1 xr imm) insnLen = [] ∧
    classicCtLeakVals s (.vpclmulqdq w x1 x2 xr imm) insnLen = [] ∧
    classicCtLeakVals s (.shaOp shaOp x1 xr) insnLen = [] ∧
    classicCtLeakVals s (.sha1Rnds4 x1 xr imm) insnLen = [] ∧
    classicCtLeakVals s (.gf2p8Affine gfOp x1 xr imm) insnLen = [] ∧
    classicCtLeakVals s (.gf2p8Mul x1 xr) insnLen = [] ∧
    classicCtLeakVals s (.vgf2p8Affine w gfOp x1 x2 xr imm) insnLen = [] ∧
    classicCtLeakVals s (.vgf2p8Mul w x1 x2 xr) insnLen = [] ∧
    classicCtLeakVals s (.rdrand sz r) insnLen = [] ∧
    classicCtLeakVals s (.rdseed sz r) insnLen = [] ∧
    classicCtLeakVals s .rdtsc insnLen = [] ∧
    classicCtLeakVals s .rdtscp insnLen = [] ∧
    classicCtLeakVals s (.cacheFlush cfKind addr) insnLen = [] ∧
    -- Zero .varTime across all 19 Wave 3A constructors
    Effect.varTime ∉ instEffects s s' (.aesRound aesOp x1 xr) insnLen ∧
    Effect.varTime ∉ instEffects s s' (.aesImc x1 xr) insnLen ∧
    Effect.varTime ∉ instEffects s s' (.aesKeygenAssist x1 xr imm) insnLen ∧
    Effect.varTime ∉ instEffects s s' (.vaesRound w aesOp x1 x2 xr) insnLen ∧
    Effect.varTime ∉ instEffects s s' (.vaesImc x1 xr) insnLen ∧
    Effect.varTime ∉ instEffects s s' (.vaesKeygenAssist x1 xr imm) insnLen ∧
    Effect.varTime ∉ instEffects s s' (.pclmulqdq x1 xr imm) insnLen ∧
    Effect.varTime ∉ instEffects s s' (.vpclmulqdq w x1 x2 xr imm) insnLen ∧
    Effect.varTime ∉ instEffects s s' (.shaOp shaOp x1 xr) insnLen ∧
    Effect.varTime ∉ instEffects s s' (.sha1Rnds4 x1 xr imm) insnLen ∧
    Effect.varTime ∉ instEffects s s' (.gf2p8Affine gfOp x1 xr imm) insnLen ∧
    Effect.varTime ∉ instEffects s s' (.gf2p8Mul x1 xr) insnLen ∧
    Effect.varTime ∉ instEffects s s' (.vgf2p8Affine w gfOp x1 x2 xr imm) insnLen ∧
    Effect.varTime ∉ instEffects s s' (.vgf2p8Mul w x1 x2 xr) insnLen ∧
    -- Entropy / timestamp instructions emit empty effects
    instEffects s s' (.rdrand sz r) insnLen = [] ∧
    instEffects s s' (.rdseed sz r) insnLen = [] ∧
    instEffects s s' .rdtsc insnLen = [] ∧
    instEffects s s' .rdtscp insnLen = [] ∧
    -- Cache flush emits 0-byte .memRead when enabled and readable, [] otherwise
    (cacheFlushEnabled cfKind s.cpu = true →
      s.mem.canRead (evalAddr s addr insnLen) 1 = true →
      instEffects s s' (.cacheFlush cfKind addr) insnLen = [.memRead (evalAddr s addr insnLen) 0]) ∧
    (cacheFlushEnabled cfKind s.cpu = false ∨ s.mem.canRead (evalAddr s addr insnLen) 1 = false →
      instEffects s s' (.cacheFlush cfKind addr) insnLen = []) ∧
    -- Disabled feature gates emit empty effects
    (s.cpu.aes = false →
      instEffects s s' (.aesRound aesOp x1 xr) insnLen = [] ∧
      instEffects s s' (.aesImc x1 xr) insnLen = [] ∧
      instEffects s s' (.aesKeygenAssist x1 xr imm) insnLen = []) ∧
    (vaesRoundEnabled w s.cpu = false →
      instEffects s s' (.vaesRound w aesOp x1 x2 xr) insnLen = []) ∧
    ((s.cpu.avxEnabled && s.cpu.aes) = false →
      instEffects s s' (.vaesImc x1 xr) insnLen = [] ∧
      instEffects s s' (.vaesKeygenAssist x1 xr imm) insnLen = []) ∧
    (s.cpu.pclmulqdq = false →
      instEffects s s' (.pclmulqdq x1 xr imm) insnLen = []) ∧
    (vpclmulEnabled w s.cpu = false →
      instEffects s s' (.vpclmulqdq w x1 x2 xr imm) insnLen = []) ∧
    (s.cpu.sha = false →
      instEffects s s' (.shaOp shaOp x1 xr) insnLen = [] ∧
      instEffects s s' (.sha1Rnds4 x1 xr imm) insnLen = []) ∧
    (s.cpu.gfni = false →
      instEffects s s' (.gf2p8Affine gfOp x1 xr imm) insnLen = [] ∧
      instEffects s s' (.gf2p8Mul x1 xr) insnLen = []) ∧
    ((s.cpu.avxEnabled && s.cpu.gfni) = false →
      instEffects s s' (.vgf2p8Affine w gfOp x1 x2 xr imm) insnLen = [] ∧
      instEffects s s' (.vgf2p8Mul w x1 x2 xr) insnLen = []) := by
  have hnotXmm : ∀ (al : Bool), Effect.varTime ∉ xmmReadEff s insnLen 16 al xr := by
    intro al; cases xr with
    | xmm _ => simp [xmmReadEff]
    | mem _ => simp only [xmmReadEff, memReadEff]; split <;> (try split) <;> simp
  have hnotVec : Effect.varTime ∉ vecReadEff s insnLen w false xr := by
    cases xr with
    | xmm _ => simp [vecReadEff]
    | mem _ => simp only [vecReadEff, memReadEff]; split <;> (try split) <;> simp
  refine ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl,
          rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl,
          ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_,
          rfl, rfl, rfl, rfl, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · dsimp only [instEffects, instEffectsBase, classicCtLeakVals]; split
    · exact hnotXmm true
    · simp
  · dsimp only [instEffects, instEffectsBase, classicCtLeakVals]; split
    · exact hnotXmm true
    · simp
  · dsimp only [instEffects, instEffectsBase, classicCtLeakVals]; split
    · exact hnotXmm true
    · simp
  · dsimp only [instEffects, instEffectsBase, classicCtLeakVals]; split
    · exact hnotVec
    · simp
  · dsimp only [instEffects, instEffectsBase, classicCtLeakVals]; split
    · exact hnotXmm false
    · simp
  · dsimp only [instEffects, instEffectsBase, classicCtLeakVals]; split
    · exact hnotXmm false
    · simp
  · dsimp only [instEffects, instEffectsBase, classicCtLeakVals]; split
    · exact hnotXmm true
    · simp
  · dsimp only [instEffects, instEffectsBase, classicCtLeakVals]; split
    · exact hnotVec
    · simp
  · dsimp only [instEffects, instEffectsBase, classicCtLeakVals]; split
    · exact hnotXmm true
    · simp
  · dsimp only [instEffects, instEffectsBase, classicCtLeakVals]; split
    · exact hnotXmm true
    · simp
  · dsimp only [instEffects, instEffectsBase, classicCtLeakVals]; split
    · exact hnotXmm true
    · simp
  · dsimp only [instEffects, instEffectsBase, classicCtLeakVals]; split
    · exact hnotXmm true
    · simp
  · dsimp only [instEffects, instEffectsBase, classicCtLeakVals]; split
    · exact hnotVec
    · simp
  · dsimp only [instEffects, instEffectsBase, classicCtLeakVals]; split
    · exact hnotVec
    · simp
  · intro hc hr; dsimp only [instEffects, instEffectsBase, classicCtLeakVals]; simp [hc, hr]
  · rintro (hc | hr)
    · dsimp only [instEffects, instEffectsBase, classicCtLeakVals]; simp [hc]
    · dsimp only [instEffects, instEffectsBase, classicCtLeakVals]; simp only [hr, Bool.false_eq_true, ↓reduceIte]
      split <;> rfl
  · intro h
    exact ⟨by dsimp only [instEffects, instEffectsBase, classicCtLeakVals]; simp [h],
           by dsimp only [instEffects, instEffectsBase, classicCtLeakVals]; simp [h],
           by dsimp only [instEffects, instEffectsBase, classicCtLeakVals]; simp [h]⟩
  · intro h; dsimp only [instEffects, instEffectsBase, classicCtLeakVals]; simp [h]
  · intro h
    exact ⟨by dsimp only [instEffects, instEffectsBase, classicCtLeakVals]; simp [h],
           by dsimp only [instEffects, instEffectsBase, classicCtLeakVals]; simp [h]⟩
  · intro h; dsimp only [instEffects, instEffectsBase, classicCtLeakVals]; simp [h]
  · intro h; dsimp only [instEffects, instEffectsBase, classicCtLeakVals]; simp [h]
  · intro h
    exact ⟨by dsimp only [instEffects, instEffectsBase, classicCtLeakVals]; simp [h],
           by dsimp only [instEffects, instEffectsBase, classicCtLeakVals]; simp [h]⟩
  · intro h
    exact ⟨by dsimp only [instEffects, instEffectsBase, classicCtLeakVals]; simp [h],
           by dsimp only [instEffects, instEffectsBase, classicCtLeakVals]; simp [h]⟩
  · intro h
    exact ⟨by dsimp only [instEffects, instEffectsBase, classicCtLeakVals]; simp [h],
           by dsimp only [instEffects, instEffectsBase, classicCtLeakVals]; simp [h]⟩

/-- Wave 3B `.classicCt` classification across all 18 VEX opmask and EVEX constructors:
    - All 17 non-shift-count Wave 3B constructors have `classicCtLeakVals = []`;
    - `.evexBin (.vshiftReg sop)` leaks the 64-bit shift count when enabled and readable (mirroring
      `SSE2`/`AVX2` variable-count shifts), and `[]` when disabled;
    - Zero `Effect.varTime` across all 18 Wave 3B constructors;
    - Every feature-gated Wave 3B instruction emits `[]` when disabled in `s.cpu`. -/
theorem wave3b_ct_leakVals_and_ditSafe (s s' : State) (insnLen : Nat)
    (sz : OpSize) (esz : SseElemSize) (w : VecWidth)
    (kOp : OpmaskBinOp) (ksOp : OpmaskShiftOp) (ktOp : OpmaskTestOp)
    (mvKind : EvexMoveKind) (uOp : EvexUnaryOp) (biOp : EvexBinImmOp) (tOp : EvexTernaryOp)
    (cKind : EvexCmpKind) (bOp : EvexBroadcastOp) (lOp : EvexLaneXferOp) (sOp : SseShiftOp)
    (ka kb kc : KMaskReg) (km1 km2 : KMaskRm) (r : Reg64) (rm : RmOperand)
    (z1 z2 : ZmmReg) (zr1 zr2 : ZmmRm) (imm : BitVec 8) (mask : EvexMask)
    (b1 b2 : Bool) :
    classicCtLeakVals s (.opmaskMov sz km1 km2) insnLen = [] ∧
    classicCtLeakVals s (.opmaskBin kOp sz ka kb kc) insnLen = [] ∧
    classicCtLeakVals s (.opmaskNot sz ka kb) insnLen = [] ∧
    classicCtLeakVals s (.opmaskShift ksOp sz ka kb imm) insnLen = [] ∧
    classicCtLeakVals s (.opmaskTest ktOp sz ka kb) insnLen = [] ∧
    classicCtLeakVals s (.evexMove mvKind w zr1 zr2 mask) insnLen = [] ∧
    classicCtLeakVals s (.evexMovGpr b1 b2 z1 rm) insnLen = [] ∧
    classicCtLeakVals s (.evexMovq zr1 zr2) insnLen = [] ∧
    classicCtLeakVals s (.evexUnary uOp w z1 zr1 imm mask) insnLen = [] ∧
    classicCtLeakVals s (.evexBin (.vpadd esz) w z1 z2 zr1 mask) insnLen = [] ∧
    classicCtLeakVals s (.evexBin (.vaes .enc) w z1 z2 zr1 mask) insnLen = [] ∧
    classicCtLeakVals s (.evexBin .vgf2p8mulb w z1 z2 zr1 mask) insnLen = [] ∧
    classicCtLeakVals s (.evexBinImm biOp w z1 z2 zr1 imm mask) insnLen = [] ∧
    classicCtLeakVals s (.evexTernary tOp w z1 z2 zr1 imm mask) insnLen = [] ∧
    classicCtLeakVals s (.evexCmpMask cKind w ka z1 zr1 mask) insnLen = [] ∧
    classicCtLeakVals s (.evexVecMaskCvt b1 esz w ka z1) insnLen = [] ∧
    classicCtLeakVals s (.evexBroadcast bOp w z1 zr1 mask) insnLen = [] ∧
    classicCtLeakVals s (.evexBroadcastGpr esz w z1 r mask) insnLen = [] ∧
    classicCtLeakVals s (.evexLaneXfer b1 lOp w zr1 z1 zr2 imm mask) insnLen = [] ∧
    classicCtLeakVals s (.evexCompressExpand b1 esz w zr1 zr2 mask) insnLen = [] ∧
    -- Zero .varTime across all 18 Wave 3B constructors
    Effect.varTime ∉ instEffects s s' (.opmaskMov sz km1 km2) insnLen ∧
    Effect.varTime ∉ instEffects s s' (.opmaskBin kOp sz ka kb kc) insnLen ∧
    Effect.varTime ∉ instEffects s s' (.opmaskNot sz ka kb) insnLen ∧
    Effect.varTime ∉ instEffects s s' (.opmaskShift ksOp sz ka kb imm) insnLen ∧
    Effect.varTime ∉ instEffects s s' (.opmaskTest ktOp sz ka kb) insnLen ∧
    Effect.varTime ∉ instEffects s s' (.evexMove mvKind w zr1 zr2 mask) insnLen ∧
    Effect.varTime ∉ instEffects s s' (.evexMovGpr b1 b2 z1 rm) insnLen ∧
    Effect.varTime ∉ instEffects s s' (.evexMovq zr1 zr2) insnLen ∧
    Effect.varTime ∉ instEffects s s' (.evexUnary uOp w z1 zr1 imm mask) insnLen ∧
    Effect.varTime ∉ instEffects s s' (.evexBin (.vshiftReg sOp) w z1 z2 zr1 mask) insnLen ∧
    Effect.varTime ∉ instEffects s s' (.evexBinImm biOp w z1 z2 zr1 imm mask) insnLen ∧
    Effect.varTime ∉ instEffects s s' (.evexTernary tOp w z1 z2 zr1 imm mask) insnLen ∧
    Effect.varTime ∉ instEffects s s' (.evexCmpMask cKind w ka z1 zr1 mask) insnLen ∧
    Effect.varTime ∉ instEffects s s' (.evexVecMaskCvt b1 esz w ka z1) insnLen ∧
    Effect.varTime ∉ instEffects s s' (.evexBroadcast bOp w z1 zr1 mask) insnLen ∧
    Effect.varTime ∉ instEffects s s' (.evexBroadcastGpr esz w z1 r mask) insnLen ∧
    Effect.varTime ∉ instEffects s s' (.evexLaneXfer b1 lOp w zr1 z1 zr2 imm mask) insnLen ∧
    Effect.varTime ∉ instEffects s s' (.evexCompressExpand b1 esz w zr1 zr2 mask) insnLen ∧
    -- Disabled CPUID gates emit empty instEffects
    (evexMoveEnabled mvKind w s.cpu = false →
      instEffects s s' (.evexMove mvKind w zr1 zr2 mask) insnLen = []) ∧
    (evexUnaryEnabled uOp w s.cpu = false →
      instEffects s s' (.evexUnary uOp w z1 zr1 imm mask) insnLen = []) ∧
    (evexBinEnabled (.vshiftReg sOp) w s.cpu = false →
      instEffects s s' (.evexBin (.vshiftReg sOp) w z1 z2 zr1 mask) insnLen = []) ∧
    (evexBinImmEnabled biOp w s.cpu = false →
      instEffects s s' (.evexBinImm biOp w z1 z2 zr1 imm mask) insnLen = []) ∧
    (evexTernaryEnabled tOp w s.cpu = false →
      instEffects s s' (.evexTernary tOp w z1 z2 zr1 imm mask) insnLen = []) ∧
    (evexCmpEnabled cKind w s.cpu = false →
      instEffects s s' (.evexCmpMask cKind w ka z1 zr1 mask) insnLen = []) ∧
    (evexBroadcastEnabled bOp w s.cpu = false →
      instEffects s s' (.evexBroadcast bOp w z1 zr1 mask) insnLen = []) ∧
    (evexLaneXferEnabled lOp w s.cpu = false →
      instEffects s s' (.evexLaneXfer b1 lOp w zr1 z1 zr2 imm mask) insnLen = []) ∧
    (evexCompressExpandEnabled esz w s.cpu = false →
      instEffects s s' (.evexCompressExpand b1 esz w zr1 zr2 mask) insnLen = []) := by
  have hnotMemR : ∀ ea n, Effect.varTime ∉ memReadEff s ea n := by
    intro ea n; unfold memReadEff; split <;> simp
  have hnotMemW : ∀ ea n, Effect.varTime ∉ memWriteEff s ea n := by
    intro ea n; unfold memWriteEff; split <;> simp
  have hnotFullR : ∀ elem fs reqAl src,
      Effect.varTime ∉ evexFullReadEff s insnLen w elem mask fs reqAl src := by
    intro elem fs reqAl src
    cases src with
    | reg _ => simp [evexFullReadEff]
    | mem addr =>
      unfold evexFullReadEff; dsimp only
      split
      · simp
      · split
        · split
          · simp
          · exact hnotMemR _ _
        · split
          · exact hnotMemR _ _
          · split; · simp
            have hgo : ∀ (k i : Nat), w.bytes / elem.bytes - i = k →
                Effect.varTime ∉ evexFullReadEff.go s elem (evalAddr s addr insnLen)
                  (w.bytes / elem.bytes) (s.readKMask mask.mask) i := by
              intro k; induction k with
              | zero =>
                intro i hk; have hge : ¬ (i < w.bytes / elem.bytes) := by omega
                rw [evexFullReadEff.go.eq_def]; simp [hge]
              | succ k ih =>
                intro i hk; have hlt : i < w.bytes / elem.bytes := by omega
                rw [evexFullReadEff.go.eq_def]; simp only [hlt, ↓reduceDIte]
                split
                · split
                  · simp only [List.mem_cons, not_or]; exact ⟨by simp, ih (i + 1) (by omega)⟩
                  · simp
                · exact ih (i + 1) (by omega)
            exact hgo (w.bytes / elem.bytes) 0 (Nat.sub_zero _)
  have hnotPartR : ∀ nBytes elem fs src,
      Effect.varTime ∉ evexPartialReadEff s insnLen nBytes elem mask fs src := by
    intro nBytes elem fs src
    cases src with
    | reg _ => simp [evexPartialReadEff]
    | mem addr =>
      unfold evexPartialReadEff; dsimp only
      split; · exact hnotMemR _ _
      split; · simp
      have hgo : ∀ (k i : Nat), nBytes / elem.bytes - i = k →
          Effect.varTime ∉ evexPartialReadEff.go s elem (evalAddr s addr insnLen)
            (nBytes / elem.bytes) (s.readKMask mask.mask) i := by
        intro k; induction k with
        | zero =>
          intro i hk; have hge : ¬ (i < nBytes / elem.bytes) := by omega
          rw [evexPartialReadEff.go.eq_def]; simp [hge]
        | succ k ih =>
          intro i hk; have hlt : i < nBytes / elem.bytes := by omega
          rw [evexPartialReadEff.go.eq_def]; simp only [hlt, ↓reduceDIte]
          split
          · split
            · simp only [List.mem_cons, not_or]; exact ⟨by simp, ih (i + 1) (by omega)⟩
            · simp
          · exact ih (i + 1) (by omega)
      exact hgo (nBytes / elem.bytes) 0 (Nat.sub_zero _)
  have hnotMaskW : ∀ nBytes elem reqAl alignMask addr,
      Effect.varTime ∉ evexMaskedWriteEff s insnLen nBytes elem mask reqAl alignMask addr := by
    intro nBytes elem reqAl alignMask addr
    unfold evexMaskedWriteEff; dsimp only
    split; · simp
    split; · exact hnotMemW _ _
    split; · simp
    have hgo : ∀ (k i : Nat), nBytes / elem.bytes - i = k →
        Effect.varTime ∉ evexMaskedWriteEff.go s elem (evalAddr s addr insnLen)
          (nBytes / elem.bytes) (s.readKMask mask.mask) i := by
      intro k; induction k with
      | zero =>
        intro i hk; have hge : ¬ (i < nBytes / elem.bytes) := by omega
        rw [evexMaskedWriteEff.go.eq_def]; simp [hge]
      | succ k ih =>
        intro i hk; have hlt : i < nBytes / elem.bytes := by omega
        rw [evexMaskedWriteEff.go.eq_def]; simp only [hlt, ↓reduceDIte]
        split
        · split
          · simp only [List.mem_cons, not_or]; exact ⟨by simp, ih (i + 1) (by omega)⟩
          · simp
        · exact ih (i + 1) (by omega)
    exact hgo (nBytes / elem.bytes) 0 (Nat.sub_zero _)
  have hnotBcastR : ∀ totalBytes chunkBytes elem src,
      Effect.varTime ∉ evexBroadcastReadEff s insnLen totalBytes chunkBytes elem mask src := by
    intro totalBytes chunkBytes elem src
    cases src with
    | reg _ => simp [evexBroadcastReadEff]
    | mem addr =>
      unfold evexBroadcastReadEff; dsimp only
      split; · exact hnotMemR _ _
      split; · simp
      have hgo : ∀ (k i : Nat), chunkBytes / elem.bytes - i = k →
          Effect.varTime ∉ evexBroadcastReadEff.go s elem (evalAddr s addr insnLen)
            (chunkBytes / elem.bytes) (totalBytes / chunkBytes) (s.readKMask mask.mask) i := by
        intro k; induction k with
        | zero =>
          intro i hk; have hge : ¬ (i < chunkBytes / elem.bytes) := by omega
          rw [evexBroadcastReadEff.go.eq_def]; simp [hge]
        | succ k ih =>
          intro i hk; have hlt : i < chunkBytes / elem.bytes := by omega
          rw [evexBroadcastReadEff.go.eq_def]; simp only [hlt, ↓reduceDIte]
          split
          · split
            · simp only [List.mem_cons, not_or]; exact ⟨by simp, ih (i + 1) (by omega)⟩
            · simp
          · exact ih (i + 1) (by omega)
      exact hgo (chunkBytes / elem.bytes) 0 (Nat.sub_zero _)
  refine ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl,
          rfl, rfl, rfl,
          ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_,
          ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · dsimp only [instEffects, instEffectsBase, classicCtLeakVals]
    split
    · cases km2 with
      | mem _ =>
        dsimp only
        split
        · simp only [List.mem_cons, not_or]; refine ⟨by simp, ?_⟩
          cases km1 <;> (dsimp only; solve | simp | exact hnotMemW _ _)
        · simp
      | kreg _ | gpr _ =>
        all_goals cases km1 <;> (dsimp only; solve | simp | exact hnotMemW _ _)
    · simp
  · dsimp only [instEffects, instEffectsBase, classicCtLeakVals]; simp
  · dsimp only [instEffects, instEffectsBase, classicCtLeakVals]; simp
  · dsimp only [instEffects, instEffectsBase, classicCtLeakVals]; simp
  · dsimp only [instEffects, instEffectsBase, classicCtLeakVals]; simp
  · dsimp only [instEffects, instEffectsBase, classicCtLeakVals]; split
    · cases zr1 with
      | reg _ => dsimp only; exact hnotFullR _ _ _ _
      | mem _ => cases zr2 with | mem _ => simp | reg _ => dsimp only; exact hnotMaskW _ _ _ _ _
    · simp
  · dsimp only [instEffects, instEffectsBase, classicCtLeakVals]; split
    · cases b1 <;> cases rm <;>
        (simp only [↓reduceIte, Bool.false_eq_true, rmReadEff, rmWriteEff];
         first | simp | exact hnotMemR _ _ | exact hnotMemW _ _)
    · simp
  · dsimp only [instEffects, instEffectsBase, classicCtLeakVals]; split
    · cases zr1 <;> cases zr2 <;> (dsimp only; first | simp | exact hnotMemR _ _ | exact hnotMemW _ _)
    · simp
  · dsimp only [instEffects, instEffectsBase, classicCtLeakVals]; split
    · cases uOp <;> (dsimp only; first | exact hnotPartR _ _ _ _ | exact hnotFullR _ _ _ _)
    · simp
  · dsimp only [instEffects, instEffectsBase, classicCtLeakVals]
    cases evexBinEnabled (.vshiftReg sOp) w s.cpu with
    | false => simp
    | true =>
      simp only [↓reduceIte]
      cases evexReadPartialMem 16 .b8 mask false zr1 insnLen s with
      | error _ => simpa using hnotPartR 16 .b8 false zr1
      | ok v =>
        simp only [List.mem_append, List.mem_singleton, not_or]
        exact ⟨hnotPartR 16 .b8 false zr1, by simp⟩
  · dsimp only [instEffects, instEffectsBase, classicCtLeakVals]; split
    · exact hnotFullR _ _ _ _
    · simp
  · dsimp only [instEffects, instEffectsBase, classicCtLeakVals]; split
    · exact hnotFullR _ _ _ _
    · simp
  · dsimp only [instEffects, instEffectsBase, classicCtLeakVals]; split
    · exact hnotFullR _ _ _ _
    · simp
  · dsimp only [instEffects, instEffectsBase, classicCtLeakVals]; simp
  · dsimp only [instEffects, instEffectsBase, classicCtLeakVals]; split
    · exact hnotBcastR _ _ _ _
    · simp
  · dsimp only [instEffects, instEffectsBase, classicCtLeakVals]; simp
  · dsimp only [instEffects, instEffectsBase, classicCtLeakVals]; split
    · cases b1 with
      | false =>
        cases zr1 with
        | mem _ => simp
        | reg _ => simpa using hnotPartR _ _ _ _
      | true =>
        cases zr1 with
        | reg _ => simp
        | mem _ =>
          simp only [↓reduceIte]
          split
          · exact hnotMaskW _ _ _ _ _
          · simp
    · simp
  · dsimp only [instEffects, instEffectsBase, classicCtLeakVals]; split
    · cases b1 <;> cases zr2 <;> cases zr1 <;>
        (simp only [↓reduceIte, Bool.false_eq_true];
         try split
         all_goals solve | simp | exact hnotMemW _ _ | exact hnotMemR _ _)
    · simp
  · intro h; dsimp only [instEffects, instEffectsBase, classicCtLeakVals]; simp [h]
  · intro h; dsimp only [instEffects, instEffectsBase, classicCtLeakVals]; simp [h]
  · intro h; dsimp only [instEffects, instEffectsBase, classicCtLeakVals]; simp [h]
  · intro h; dsimp only [instEffects, instEffectsBase, classicCtLeakVals]; simp [h]
  · intro h; dsimp only [instEffects, instEffectsBase, classicCtLeakVals]; simp [h]
  · intro h; dsimp only [instEffects, instEffectsBase, classicCtLeakVals]; simp [h]
  · intro h; dsimp only [instEffects, instEffectsBase, classicCtLeakVals]; simp [h]
  · intro h; dsimp only [instEffects, instEffectsBase, classicCtLeakVals]; simp [h]
  · intro h; dsimp only [instEffects, instEffectsBase, classicCtLeakVals]; simp [h]

end X86.Testing.Effects.ClassicCtLeakSoundness
