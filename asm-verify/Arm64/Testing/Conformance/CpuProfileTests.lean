/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

import Arm64.Trusted
import Arm64.Trusted.Process
import Specs.Dsl.Ct

/-!
# AArch64 `CpuProfile` Conformance Tests (`Arm64.Testing.Conformance.CpuProfileTests`)

Kernel-checked positive and negative tests for `Arm64.CpuProfile`:
1. Preset validity (`baseline`, `armv8_1`, `appleM4`, `androidArmv9`, `neoverseV2`, `neoverseV1`)
   and negative rejection of invalid ARM ARM feature combinations (`pmull` without `aes`, `sha512`
   without `sha256`, `lrcpc2` without `lrcpc`, `sve2` without `sve`).
2. Per-instruction feature gating for every modeled optional extension (`FEAT_LSE`, `FEAT_CRC32`,
   `FEAT_RDM`, `FEAT_AES`, `FEAT_PMULL`, `FEAT_SHA1`, `FEAT_SHA256`, `FEAT_SHA512`, `FEAT_SHA3`,
   `FEAT_FP16`, `FEAT_DotProd`, `FEAT_LRCPC`, `FEAT_LRCPC2`, `FEAT_DIT`, `FEAT_SVE`, `FEAT_SVE2`,
   and `WRFFR` in `execInstCore`).
3. Silicon-fixed `FPCR` `ImpDefBool` trap-enable bit latching via `CpuProfile.fpcrTrapEnableMask`.
4. Cache-line and `DC ZVA` granule parameterization (`b64` vs `b128` for `DCZID_EL0`, `CTR_EL0`,
   `DC ZVA`, `DC CVAU`, `IC IVAU`).
5. Linux `AT_HWCAP` / `AT_HWCAP2` consistency (`CpuProfile.hwcap`, `CpuProfile.hwcap2`,
   `CpuProfile.AuxvConsistent`) and `Specs.Dsl.LeakageModel.entryCpu` / `CallEnvOk`.
-/

set_option autoImplicit false

namespace Arm64.Testing.Conformance.CpuProfileTests

open Arm64 Arm64.Process

/-! ## 1. Preset Validity & Architectural Implication Invariants -/

theorem presets_valid :
    CpuProfile.baseline.Valid ∧
    CpuProfile.armv8_1.Valid ∧
    CpuProfile.appleM4.Valid ∧
    CpuProfile.androidArmv9.Valid ∧
    CpuProfile.neoverseV2.Valid ∧
    CpuProfile.neoverseV1.Valid := by
  decide

theorem invalid_profiles_rejected :
    ¬ ({ CpuProfile.baseline with pmull := true } : CpuProfile).Valid ∧
    ¬ ({ CpuProfile.baseline with sha512 := true } : CpuProfile).Valid ∧
    ¬ ({ CpuProfile.baseline with lrcpc2 := true } : CpuProfile).Valid ∧
    ¬ ({ CpuProfile.baseline with sve2 := true } : CpuProfile).Valid := by
  decide

theorem preset_hardware_properties :
    CpuProfile.appleM4.sve = false ∧
    CpuProfile.appleM4.sve2 = false ∧
    CpuProfile.appleM4.dit = true ∧
    CpuProfile.appleM4.lse = true ∧
    CpuProfile.androidArmv9.sve = true ∧
    CpuProfile.androidArmv9.sve2 = true ∧
    CpuProfile.androidArmv9.sveVl = .vl128 ∧
    CpuProfile.neoverseV2.sve = true ∧
    CpuProfile.neoverseV2.sve2 = true ∧
    CpuProfile.neoverseV2.sveVl = .vl128 ∧
    CpuProfile.neoverseV1.sve = true ∧
    CpuProfile.neoverseV1.sve2 = false ∧
    CpuProfile.neoverseV1.sveVl = .vl256 := by
  decide

/-! ## 2. Per-Instruction Optional Extension Gating -/

private def rwMem8 : Mem Unit :=
  Mem.ofFn (fun _ => 0#8) (fun a => if (a - 0x1000#64).toNat < 16 then some Perm.rw else none)

private def mkState (cpu : CpuProfile) : CpuState Unit Unit :=
  { regs := RegFile.empty.write 1#5 0x1000#64
    mem  := rwMem8
    cpu  := cpu
    sve  := SveState.ofVlLen cpu.sveVl.toVlLen
    os   := () }

theorem optional_features_trap_on_baseline :
    let s := mkState .baseline
    (execInstPure (.cas .X64 false false .x0 .x1 .x2) s).status = .Exception "unimplemented ISA feature: FEAT_LSE" ∧
    (execInstPure (.casp .W32 false false .x0 .x1 .x1 .x2 .x3) s).status = .Exception "unimplemented ISA feature: FEAT_LSE" ∧
    (execInstPure (.atomicRmw .ADD .X64 false false .x0 .x1 .x2) s).status = .Exception "unimplemented ISA feature: FEAT_LSE" ∧
    (execInstPure (.crc32 false .W32 .x0 .x1 .x2) s).status = .Exception "unimplemented ISA feature: FEAT_CRC32" ∧
    (execInstPure (.aes .AESE 0#5 1#5) s).status = .Exception "unimplemented ISA feature: FEAT_AES" ∧
    (execInstPure (.simdPmull false true 1#5 2#5 0#5) s).status = .Exception "unimplemented ISA feature: FEAT_PMULL" ∧
    -- 8-bit PMULL is baseline AdvSIMD and must succeed on baseline
    (execInstPure (.simdPmull false false 1#5 2#5 0#5) s).status = .Running ∧
    (execInstPure (.cryptoSha2Reg 0#5 1#5 0#5) s).status = .Exception "unimplemented ISA feature: FEAT_SHA1" ∧
    (execInstPure (.cryptoSha2Reg 2#5 1#5 0#5) s).status = .Exception "unimplemented ISA feature: FEAT_SHA256" ∧
    (execInstPure (.cryptoSha3Reg 0#3 2#5 1#5 0#5) s).status = .Exception "unimplemented ISA feature: FEAT_SHA1" ∧
    (execInstPure (.cryptoSha3Reg 4#3 2#5 1#5 0#5) s).status = .Exception "unimplemented ISA feature: FEAT_SHA256" ∧
    (execInstPure (.cryptoSha512Reg2 1#5 0#5) s).status = .Exception "unimplemented ISA feature: FEAT_SHA512" ∧
    (execInstPure (.cryptoSha512Reg3 0#2 2#5 1#5 0#5) s).status = .Exception "unimplemented ISA feature: FEAT_SHA512" ∧
    (execInstPure (.cryptoSha512Reg3 3#2 2#5 1#5 0#5) s).status = .Exception "unimplemented ISA feature: FEAT_SHA3" ∧
    (execInstPure (.cryptoSha3FourReg false 2#5 3#5 1#5 0#5) s).status = .Exception "unimplemented ISA feature: FEAT_SHA3" ∧
    (execInstPure (.cryptoXar 2#5 1#6 1#5 0#5) s).status = .Exception "unimplemented ISA feature: FEAT_SHA3" ∧
    (execInstPure (.ldapr .X64 .x1 .x0) s).status = .Exception "unimplemented ISA feature: FEAT_LRCPC" ∧
    (execInstPure (.ldapurStlur .X64 1#2 .x1 .x0 0#64) s).status = .Exception "unimplemented ISA feature: FEAT_LRCPC2" ∧
    (execInstPure (.sysReg true 0x5a15#15 .x0) s).status = .Exception "unimplemented ISA feature: FEAT_DIT" ∧
    (execInstPure (.sysReg false 0x5a15#15 .x0) s).status = .Exception "unimplemented ISA feature: FEAT_DIT" ∧
    (execInstPure (.msrDitImm 1#4) s).status = .Exception "unimplemented ISA feature: FEAT_DIT" ∧
    (execInstPure (.simdElem (.int false false .sqrdmlah false 0#3 1#5 2#5 0#5)) s).status = .Exception "unimplemented ISA feature: FEAT_RDM" ∧
    (execInstPure (.simdElem (.dot false false 0#2 1#5 2#5 0#5)) s).status = .Exception "unimplemented ISA feature: FEAT_DotProd" ∧
    (execInstPure (.simdElem (.fp false false .fmul .h 0#3 1#5 2#5 0#5)) s).status = .Exception "unimplemented ISA feature: FEAT_FP16" ∧
    (execInstPure (.sve (.rdvl 0#5 1#6)) s).status = .Exception "unimplemented ISA feature: FEAT_SVE" ∧
    (execInstPure (.sve (.sve2Xar .D64 1#5 0#5 1)) s).status = .Exception "unimplemented ISA feature: FEAT_SVE" := by
  decide

theorem sve2_traps_on_neoverseV1_succeeds_on_neoverseV2 :
    let sV1 := mkState .neoverseV1
    let sV2 := mkState .neoverseV2
    (execInstPure (.sve (.rdvl 0#5 1#6)) sV1).status = .Running ∧
    (execInstPure (.sve (.rdvl 0#5 1#6)) sV1).readReg64 .x0 = 32#64 ∧
    (execInstPure (.sve (.sve2Xar .D64 1#5 0#5 1)) sV1).status = .Exception "unimplemented ISA feature: FEAT_SVE2" ∧
    (execInstPure (.sve (.rdvl 0#5 1#6)) sV2).status = .Running ∧
    (execInstPure (.sve (.rdvl 0#5 1#6)) sV2).readReg64 .x0 = 16#64 ∧
    (execInstPure (.sve (.sve2Xar .D64 1#5 0#5 1)) sV2).status = .Running := by
  decide

theorem optional_features_succeed_on_neoverseV2 :
    let s := mkState .neoverseV2
    (execInstPure (.cas .X64 false false .x0 .x1 .x2) s).status = .Running ∧
    (execInstPure (.atomicRmw .ADD .X64 false false .x0 .x1 .x2) s).status = .Running ∧
    (execInstPure (.crc32 false .W32 .x0 .x1 .x2) s).status = .Running ∧
    (execInstPure (.aes .AESE 0#5 1#5) s).status = .Running ∧
    (execInstPure (.simdPmull false true 1#5 2#5 0#5) s).status = .Running ∧
    (execInstPure (.cryptoSha2Reg 0#5 1#5 0#5) s).status = .Running ∧
    (execInstPure (.cryptoSha2Reg 2#5 1#5 0#5) s).status = .Running ∧
    (execInstPure (.cryptoSha512Reg2 1#5 0#5) s).status = .Running ∧
    (execInstPure (.cryptoSha512Reg3 3#2 2#5 1#5 0#5) s).status = .Running ∧
    (execInstPure (.cryptoSha3FourReg false 2#5 3#5 1#5 0#5) s).status = .Running ∧
    (execInstPure (.ldapr .X64 .x1 .x0) s).status = .Running ∧
    (execInstPure (.ldapurStlur .X64 1#2 .x1 .x0 0#64) s).status = .Running ∧
    (execInstPure (.msrDitImm 1#4) s).dit = true ∧
    (execInstPure (.simdElem (.int false false .sqrdmlah false 0#3 1#5 2#5 0#5)) s).status = .Running ∧
    (execInstPure (.simdElem (.dot false false 0#2 1#5 2#5 0#5)) s).status = .Running ∧
    (execInstPure (.simdElem (.fp false false .fmul .h 0#3 1#5 2#5 0#5)) s).status = .Running := by
  decide

theorem wrffr_traps_without_sve :
    let s := mkState .baseline
    execInst (.sve (.wrffr 0#4)) s =
      .det (s.setStatus (.Exception "unimplemented ISA feature: FEAT_SVE")) := by
  rfl

/-! ## 3. Deterministic Per-CPU `FPCR` `ImpDefBool` Trap-Enable Latching -/

theorem fpcr_trap_bits_follow_cpu_profile :
    let allModeled : BitVec 64 := fpcrMask.zeroExtend 64
    let sNoTraps := (mkState .baseline).writeReg64 .x0 allModeled
    let sFp16 := (mkState { CpuProfile.baseline with fp16 := true }).writeReg64 .x0 allModeled
    let sSomeTraps := (mkState { CpuProfile.baseline with fpcrTrapIoe := true, fpcrTrapIde := true }).writeReg64 .x0 allModeled
    let sAllTraps := (mkState { CpuProfile.baseline with
      fp16 := true,
      fpcrTrapIoe := true, fpcrTrapDze := true, fpcrTrapOfe := true,
      fpcrTrapUfe := true, fpcrTrapIxe := true, fpcrTrapIde := true }).writeReg64 .x0 allModeled
    let sUnsupported := (mkState .baseline).writeReg64 .x0 1#64
    let sFz16Base := (mkState .baseline).writeReg64 .x0 (fpcrFz16Mask.zeroExtend 64)
    let sFz16Fp16 := (mkState { CpuProfile.baseline with fp16 := true }).writeReg64 .x0 (fpcrFz16Mask.zeroExtend 64)
    (execInstPure (.sysReg false 0x5a20#15 .x0) sNoTraps).fpcr = fpcrArchMask ∧
    (execInstPure (.sysReg false 0x5a20#15 .x0) sFp16).fpcr = (fpcrArchMask ||| fpcrFz16Mask) ∧
    (execInstPure (.sysReg false 0x5a20#15 .x0) sSomeTraps).fpcr = (fpcrArchMask ||| 0x00008100#32) ∧
    (execInstPure (.sysReg false 0x5a20#15 .x0) sAllTraps).fpcr = fpcrMask ∧
    (execInstPure (.sysReg false 0x5a20#15 .x0) sFz16Base).fpcr = 0#32 ∧
    (execInstPure (.sysReg false 0x5a20#15 .x0) sFz16Fp16).fpcr = fpcrFz16Mask ∧
    (execInstPure (.sysReg false 0x5a20#15 .x0) sUnsupported).status = .Exception "unsupported FPCR extension bits" := by
  decide

/-! ## 4. Cache-Line & `DC ZVA` Granule Parameterization (`b64` vs `b128`) -/

theorem cache_granules_follow_cpu_profile :
    let s64 := mkState { CpuProfile.baseline with zvaGranule := .b64, cacheLine := .b64 }
    let s128 := mkState { CpuProfile.baseline with zvaGranule := .b128, cacheLine := .b128 }
    (execInstPure (.sysReg true 0x5807#15 .x0) s64).readReg64 .x0 = 4#64 ∧
    (execInstPure (.sysReg true 0x5801#15 .x0) s64).readReg64 .x0 = 0x8444c004#64 ∧
    (execInstPure (.sysReg true 0x5807#15 .x0) s128).readReg64 .x0 = 5#64 ∧
    (execInstPure (.sysReg true 0x5801#15 .x0) s128).readReg64 .x0 = 0x8555c005#64 := by
  decide

/-! ## 5. Linux `AT_HWCAP` / `AT_HWCAP2` Consistency & `Specs.Dsl.Ct` -/

theorem auxv_consistent_with_presets :
    let aBase : AuxvConfig := { hwcap := CpuProfile.baseline.hwcap, hwcap2 := CpuProfile.baseline.hwcap2 }
    let aM4   : AuxvConfig := { hwcap := CpuProfile.appleM4.hwcap, hwcap2 := CpuProfile.appleM4.hwcap2 }
    let aV2   : AuxvConfig := { hwcap := CpuProfile.neoverseV2.hwcap, hwcap2 := CpuProfile.neoverseV2.hwcap2 }
    CpuProfile.baseline.AuxvConsistent aBase ∧
    AuxvValid aBase ∧
    CpuProfile.appleM4.AuxvConsistent aM4 ∧
    AuxvValid aM4 ∧
    CpuProfile.neoverseV2.AuxvConsistent aV2 ∧
    AuxvValid aV2 ∧
    ¬ CpuProfile.baseline.AuxvConsistent aV2 := by
  decide

private theorem bit64_and_true (b : Bool) (n : Nat) :
    (CpuProfile.bit64 b n &&& CpuProfile.bit64 true n) = CpuProfile.bit64 b n := by
  cases b <;> simp [CpuProfile.bit64]

private theorem bit64_and_or_subset {a b c d : BitVec 64}
    (h1 : (a &&& c) = a) (h2 : (b &&& d) = b) :
    ((a ||| b) &&& (c ||| d)) = (a ||| b) := by
  apply BitVec.eq_of_getElem_eq
  intro i hi
  have h1i := congrArg (fun v : BitVec 64 => v[i]) h1
  have h2i := congrArg (fun v : BitVec 64 => v[i]) h2
  simp only [BitVec.getElem_and] at h1i h2i
  simp only [BitVec.getElem_and, BitVec.getElem_or]
  cases ha : a[i] <;> cases hb : b[i] <;> cases hc : c[i] <;> cases hd : d[i] <;> simp_all

private theorem hwcap_and_mask (cpu : CpuProfile) :
    (cpu.hwcap &&& CpuProfile.hwcapMask) = cpu.hwcap := by
  unfold CpuProfile.hwcap CpuProfile.hwcapMask
  repeat (first | apply bit64_and_or_subset | exact bit64_and_true _ _)

private theorem hwcap2_and_mask (cpu : CpuProfile) :
    (cpu.hwcap2 &&& CpuProfile.hwcap2Mask) = cpu.hwcap2 := by
  unfold CpuProfile.hwcap2 CpuProfile.hwcap2Mask
  exact bit64_and_true _ _

private theorem hwcap_and_fp_asimd (cpu : CpuProfile) :
    (cpu.hwcap &&& 0x3#64) = 0x3#64 := by
  apply BitVec.eq_of_getLsbD_eq
  intro i
  simp only [CpuProfile.hwcap, BitVec.getLsbD_and, BitVec.getLsbD_or]
  match i with
  | 0 =>
    have hb0 : (CpuProfile.bit64 true 0).getLsbD 0 = true := by decide
    simp [hb0]
  | 1 =>
    have hb1 : (CpuProfile.bit64 true 1).getLsbD 1 = true := by decide
    simp [hb1]
  | k + 2 =>
    have h0 : (0x3#64 : BitVec 64).getLsbD (k + 2) = false := by
      simp [BitVec.getLsbD, Nat.testBit_eq_decide_div_mod_eq]
      have hdiv : 3 / 2 ^ (k + 2) = 0 := by
        apply Nat.div_eq_of_lt
        have hpow : 4 ≤ 2 ^ (k + 2) := by
          calc 4 = 2 ^ 2 := by decide
            _ ≤ 2 ^ (k + 2) := Nat.pow_le_pow_right (by omega) (by omega)
        omega
      omega
    simp [h0]

/-- Universal non-vacuity regression: for every `cpu : CpuProfile` (valid or not), the canonical
    auxiliary vector `{ hwcap := cpu.hwcap, hwcap2 := cpu.hwcap2 }` satisfies both `AuxvValid` and
    `cpu.AuxvConsistent`. -/
theorem auxv_consistent_nonvacuous_all (cpu : CpuProfile) :
    ∃ auxv : AuxvConfig, AuxvValid auxv ∧ cpu.AuxvConsistent auxv := by
  refine ⟨{ hwcap := cpu.hwcap, hwcap2 := cpu.hwcap2 }, ?_, ?_⟩
  · have hdef : AuxvValid {} := by decide
    exact
      { random16 := hdef.random16
        nonsecure := hdef.nonsecure
        no_setugid := hdef.no_setugid
        extra_le := hdef.extra_le
        extra_fresh := hdef.extra_fresh
        no_vdso := hdef.no_vdso
        hwcap_required := hwcap_and_fp_asimd cpu
        minsigstksz_bound := hdef.minsigstksz_bound
        nonroot := hdef.nonroot }
  · exact ⟨hwcap_and_mask cpu, hwcap2_and_mask cpu⟩

/-- Universal non-vacuity of `CpuProfile.AuxvConsistent` over all valid `CpuProfile`s. -/
theorem auxv_consistent_nonvacuous_valid :
    ∀ cpu : CpuProfile, cpu.Valid → ∃ auxv : AuxvConfig, cpu.AuxvConsistent auxv := by
  intro cpu _
  obtain ⟨auxv, _, hcons⟩ := auxv_consistent_nonvacuous_all cpu
  exact ⟨auxv, hcons⟩

/-- Universal non-vacuity of `ProcessInputs.Valid ∧ cpu.AuxvConsistent inputs.init.auxv`. -/
theorem processInputs_valid_auxv_consistent_nonvacuous (cpu : CpuProfile) :
    ∃ inputs : ProcessInputs, ProcessInputs.Valid inputs ∧ cpu.AuxvConsistent inputs.init.auxv := by
  have hdef : ProcessInputs.Valid {} := by decide
  obtain ⟨auxv, hauxvValid, hauxvCons⟩ := auxv_consistent_nonvacuous_all cpu
  rcases hdef with ⟨hargs, ⟨_, hstack, hrlim, hmask⟩, hfs⟩
  refine ⟨{ init := { auxv := auxv } }, ?_, hauxvCons⟩
  exact ⟨⟨hargs.1, hargs.2, hargs.3, hargs.4, hargs.5⟩,
    ⟨hauxvValid,
     ⟨hstack.1, hstack.2, hstack.3, hstack.4, hstack.5, hstack.6⟩,
     ⟨hrlim.1, hrlim.2, hrlim.3⟩, hmask⟩,
    ⟨hfs.1, hfs.2, hfs.3, hfs.4, hfs.5⟩⟩

/-- Unmodeled `AT_HWCAP` / `AT_HWCAP2` bits remain unconstrained, while flipping any modeled bit
    breaks `AuxvConsistent`. -/
theorem auxv_consistent_unmodeled_and_modeled_bits (cpu : CpuProfile) :
    cpu.AuxvConsistent { hwcap := cpu.hwcap ||| (1#64 <<< 63), hwcap2 := cpu.hwcap2 ||| (1#64 <<< 63) } ∧
    ¬ cpu.AuxvConsistent { hwcap := cpu.hwcap ^^^ (1#64 <<< 8), hwcap2 := cpu.hwcap2 } ∧
    ¬ cpu.AuxvConsistent { hwcap := cpu.hwcap, hwcap2 := cpu.hwcap2 ^^^ (1#64 <<< 1) } := by
  refine ⟨⟨?_, ?_⟩, ?_, ?_⟩
  · have h0 : ((1#64 <<< 63 : BitVec 64) &&& CpuProfile.hwcapMask) = 0#64 := by decide
    rw [BitVec.and_or_distrib_right, hwcap_and_mask, h0, BitVec.or_zero]
  · have h0 : ((1#64 <<< 63 : BitVec 64) &&& CpuProfile.hwcap2Mask) = 0#64 := by decide
    rw [BitVec.and_or_distrib_right, hwcap2_and_mask, h0, BitVec.or_zero]
  · intro h
    have h8 := congrArg (fun v : BitVec 64 => v.getLsbD 8) h.1
    have hmask8 : CpuProfile.hwcapMask.getLsbD 8 = true := by decide
    have hbit8 : (1#64 <<< 8 : BitVec 64).getLsbD 8 = true := by decide
    simp only [BitVec.getLsbD_and, BitVec.getLsbD_xor, hmask8, hbit8, Bool.and_true] at h8
    cases cpu.hwcap.getLsbD 8 <;> simp at h8
  · intro h
    have h1 := congrArg (fun v : BitVec 64 => v.getLsbD 1) h.2
    have hmask1 : CpuProfile.hwcap2Mask.getLsbD 1 = true := by decide
    have hbit1 : (1#64 <<< 1 : BitVec 64).getLsbD 1 = true := by decide
    simp only [BitVec.getLsbD_and, BitVec.getLsbD_xor, hmask1, hbit1, Bool.and_true] at h1
    cases cpu.hwcap2.getLsbD 1 <;> simp at h1

theorem ct_leakage_model_entry_cpu :
    (Specs.Dsl.LeakageModel.armFeatDit .callerEnabled).entryCpu CpuProfile.appleM4 ∧
    ¬ (Specs.Dsl.LeakageModel.armFeatDit .callerEnabled).entryCpu CpuProfile.baseline ∧
    Specs.Dsl.LeakageModel.classicCt.entryCpu CpuProfile.baseline ∧
    ¬ Specs.Dsl.LeakageModel.classicCt.entryCpu { CpuProfile.baseline with sve2 := true } := by
  simp only [Specs.Dsl.LeakageModel.entryCpu]
  decide

end Arm64.Testing.Conformance.CpuProfileTests
