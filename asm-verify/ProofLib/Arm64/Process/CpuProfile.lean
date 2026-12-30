/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import Arm64.Trusted.Process.Assumptions

/-!
# `Arm64.CpuProfile` Auxiliary-Vector Witness Construction & Non-Vacuity (`ProofLib.Arm64.Process.CpuProfile`)

- **Layer / Role**: Untrusted proof infrastructure (`ProofLib:Proof`, zero Iris / zero `ProofLib.Arm64.Logic`
  dependencies).
- **Purpose & Key Exports**:
  1. Bitmask-closure lemmas (`hwcap_and_mask`, `hwcap2_and_mask`, `hwcap_and_fp_asimd`,
     `hwcapMatches_self`, `hwcapMatches_with_unmodeled`) showing every modeled bit emitted by
     `CpuProfile.hwcap` / `CpuProfile.hwcap2` lies inside `hwcapMask` / `hwcap2Mask` and always
     retains baseline `HWCAP_FP | HWCAP_ASIMD`.
  2. Canonical witness constructors (`defaultAuxv`, `withAuxv`, `withProcessInputs`) preserving
     `AuxvValid` and `ProcessInputs.Valid` while satisfying `CpuProfile.AuxvConsistent`.
  3. Universal non-vacuity theorems (`exists_auxvConsistent`, `exists_valid_auxvConsistent`,
     `exists_valid_processInputs_auxvConsistent`, `auxvConsistent_nonvacuous`) proving that
     `CpuProfile.AuxvConsistent` (jointly with `AuxvValid` and `ProcessInputs.Valid`) is never
     vacuous for any `cpu : Arm64.CpuProfile` (and a fortiori every `cpu.Valid`).
  4. Simplification lemmas (`pmullEnabled_eq_of_valid`, `sha512Enabled_eq_of_valid`,
     `lrcpc2Enabled_eq_of_valid`, `sve2Enabled_eq_of_valid`) under `CpuProfile.Valid`.
-/

set_option autoImplicit false

public section

namespace Arm64.CpuProfile

open Arm64.Process AsmCore.Process

private theorem bit64_and_true (b : Bool) (n : Nat) :
    (bit64 b n &&& bit64 true n) = bit64 b n := by
  cases b <;> simp [bit64]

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

/-- Every bit set in `p.hwcap` lies inside `CpuProfile.hwcapMask`. -/
theorem hwcap_and_mask (p : CpuProfile) :
    (p.hwcap &&& hwcapMask) = p.hwcap := by
  unfold hwcap hwcapMask
  repeat (first | apply bit64_and_or_subset | exact bit64_and_true _ _)

/-- Every bit set in `p.hwcap2` lies inside `CpuProfile.hwcap2Mask`. -/
theorem hwcap2_and_mask (p : CpuProfile) :
    (p.hwcap2 &&& hwcap2Mask) = p.hwcap2 := by
  unfold hwcap2 hwcap2Mask
  exact bit64_and_true _ _

/-- `p.hwcap` always sets baseline `HWCAP_FP` (bit 0) and `HWCAP_ASIMD` (bit 1). -/
theorem hwcap_and_fp_asimd (p : CpuProfile) :
    (p.hwcap &&& 0x3#64) = 0x3#64 := by
  apply BitVec.eq_of_getLsbD_eq
  intro i
  simp only [hwcap, BitVec.getLsbD_and, BitVec.getLsbD_or]
  match i with
  | 0 =>
    have hb0 : (bit64 true 0).getLsbD 0 = true := by decide
    simp [hb0]
  | 1 =>
    have hb1 : (bit64 true 1).getLsbD 1 = true := by decide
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

/-- Every `CpuProfile` matches its own canonical `hwcap` / `hwcap2` words. -/
theorem hwcapMatches_self (p : CpuProfile) :
    p.hwcapMatches p.hwcap p.hwcap2 :=
  ⟨p.hwcap_and_mask, p.hwcap2_and_mask⟩

/-- Overwriting only the modeled bits of arbitrary `extraHwcap` / `extraHwcap2` words yields a
    pair matching `p`, confirming unmodeled `AT_HWCAP` / `AT_HWCAP2` bits remain unconstrained. -/
theorem hwcapMatches_with_unmodeled (p : CpuProfile) (extraHwcap extraHwcap2 : BitVec 64) :
    p.hwcapMatches
      ((extraHwcap &&& ~~~hwcapMask) ||| p.hwcap)
      ((extraHwcap2 &&& ~~~hwcap2Mask) ||| p.hwcap2) := by
  constructor
  · apply BitVec.eq_of_getElem_eq
    intro i hi
    have hm := congrArg (fun v : BitVec 64 => v[i]) p.hwcap_and_mask
    simp only [BitVec.getElem_and] at hm
    simp only [BitVec.getElem_and, BitVec.getElem_or, BitVec.getElem_not]
    cases hmask : hwcapMask[i] <;> cases hp : p.hwcap[i] <;> simp_all
  · apply BitVec.eq_of_getElem_eq
    intro i hi
    have hm := congrArg (fun v : BitVec 64 => v[i]) p.hwcap2_and_mask
    simp only [BitVec.getElem_and] at hm
    simp only [BitVec.getElem_and, BitVec.getElem_or, BitVec.getElem_not]
    cases hmask : hwcap2Mask[i] <;> cases hp : p.hwcap2[i] <;> simp_all

/-- Canonical valid `AuxvConfig` witness consistent with `p`. -/
@[expose] def defaultAuxv (p : CpuProfile) : AuxvConfig :=
  { hwcap := p.hwcap, hwcap2 := p.hwcap2 }

/-- Update `a : AuxvConfig` with `p`'s canonical `AT_HWCAP` and `AT_HWCAP2` words. -/
@[expose] def withAuxv (p : CpuProfile) (a : AuxvConfig) : AuxvConfig :=
  { a with hwcap := p.hwcap, hwcap2 := p.hwcap2 }

/-- Update `inputs.init.auxv` with `p`'s canonical `AT_HWCAP` and `AT_HWCAP2` words, leaving all
    other `ProcessInputs` fields (`argv`, `envp`, `stdin`, `files`, `dirs`, stack geometry,
    `physMemAvail`, `rlimits`, `exclFails`, and non-hwcap `auxv` fields) unchanged. -/
@[expose] def withProcessInputs (p : CpuProfile) (inputs : ProcessInputs) : ProcessInputs :=
  { inputs with init := { inputs.init with auxv := p.withAuxv inputs.init.auxv } }

/-- `p.withAuxv a` is always `AuxvConsistent` with `p`. -/
theorem auxvConsistent_withAuxv (p : CpuProfile) (a : AuxvConfig) :
    p.AuxvConsistent (p.withAuxv a) :=
  p.hwcapMatches_self

/-- `p.defaultAuxv` is always `AuxvConsistent` with `p`. -/
theorem auxvConsistent_defaultAuxv (p : CpuProfile) :
    p.AuxvConsistent p.defaultAuxv :=
  p.hwcapMatches_self

/-- Updating any `AuxvValid` configuration with `p.withAuxv` preserves `AuxvValid`. -/
theorem auxvValid_withAuxv {p : CpuProfile} {a : AuxvConfig}
    (ha : Arm64.Process.AuxvValid a) :
    Arm64.Process.AuxvValid (p.withAuxv a) where
  random16 := ha.random16
  nonsecure := ha.nonsecure
  no_setugid := ha.no_setugid
  extra_le := ha.extra_le
  extra_fresh := ha.extra_fresh
  no_vdso := ha.no_vdso
  hwcap_required := p.hwcap_and_fp_asimd
  minsigstksz_bound := ha.minsigstksz_bound
  nonroot := ha.nonroot

/-- `p.defaultAuxv` always satisfies `Arm64.Process.AuxvValid`. -/
theorem auxvValid_defaultAuxv (p : CpuProfile) :
    Arm64.Process.AuxvValid p.defaultAuxv :=
  auxvValid_withAuxv (by decide : Arm64.Process.AuxvValid {})

/-- `p.withProcessInputs inputs` always has `AuxvConsistent` auxiliary vector for `p`. -/
theorem auxvConsistent_withProcessInputs (p : CpuProfile) (inputs : ProcessInputs) :
    p.AuxvConsistent (p.withProcessInputs inputs).init.auxv :=
  p.hwcapMatches_self

/-- Updating any valid `ProcessInputs` with `p.withProcessInputs` preserves `ProcessInputs.Valid`. -/
theorem processInputs_valid_withProcessInputs {p : CpuProfile} {inputs : ProcessInputs}
    (hv : inputs.Valid) :
    (p.withProcessInputs inputs).Valid := by
  rcases hv with ⟨hargs, ⟨hauxv, hstack, hrlim, hmask⟩, hfs⟩
  exact ⟨⟨hargs.1, hargs.2, hargs.3, hargs.4, hargs.5⟩,
    ⟨auxvValid_withAuxv hauxv,
     ⟨hstack.1, hstack.2, hstack.3, hstack.4, hstack.5, hstack.6⟩,
     ⟨hrlim.1, hrlim.2, hrlim.3⟩, hmask⟩,
    ⟨hfs.1, hfs.2, hfs.3, hfs.4, hfs.5⟩⟩

/-- Unconditional non-vacuity of `CpuProfile.AuxvConsistent` for every `p : Arm64.CpuProfile`. -/
theorem exists_auxvConsistent (p : CpuProfile) :
    ∃ auxv : AuxvConfig, p.AuxvConsistent auxv :=
  ⟨p.defaultAuxv, p.auxvConsistent_defaultAuxv⟩

/-- Unconditional joint non-vacuity of `AuxvValid` and `CpuProfile.AuxvConsistent` for every
    `p : Arm64.CpuProfile`. -/
theorem exists_valid_auxvConsistent (p : CpuProfile) :
    ∃ auxv : AuxvConfig, Arm64.Process.AuxvValid auxv ∧ p.AuxvConsistent auxv :=
  ⟨p.defaultAuxv, p.auxvValid_defaultAuxv, p.auxvConsistent_defaultAuxv⟩

/-- Unconditional joint non-vacuity of `ProcessInputs.Valid` and `CpuProfile.AuxvConsistent` for
    every `p : Arm64.CpuProfile`. -/
theorem exists_valid_processInputs_auxvConsistent (p : CpuProfile) :
    ∃ inputs : ProcessInputs, inputs.Valid ∧ p.AuxvConsistent inputs.init.auxv :=
  ⟨p.withProcessInputs {},
   processInputs_valid_withProcessInputs (by decide : ({} : ProcessInputs).Valid),
   p.auxvConsistent_withProcessInputs {}⟩

/-- Non-vacuity of `CpuProfile.AuxvConsistent` (jointly with `AuxvValid`) for every valid
    `cpu : Arm64.CpuProfile`. -/
theorem auxvConsistent_nonvacuous :
    ∀ cpu : CpuProfile, cpu.Valid →
      ∃ auxv : AuxvConfig, Arm64.Process.AuxvValid auxv ∧ cpu.AuxvConsistent auxv :=
  fun cpu _ => cpu.exists_valid_auxvConsistent

/-- Under `p.Valid`, `p.pmullEnabled` reduces to `p.pmull`. -/
theorem pmullEnabled_eq_of_valid {p : CpuProfile} (hv : p.Valid) :
    p.pmullEnabled = p.pmull := by
  have h := hv.1
  unfold pmullEnabled
  cases hpm : p.pmull
  · simp
  · simp [h hpm]

/-- Under `p.Valid`, `p.sha512Enabled` reduces to `p.sha512`. -/
theorem sha512Enabled_eq_of_valid {p : CpuProfile} (hv : p.Valid) :
    p.sha512Enabled = p.sha512 := by
  have h := hv.2.1
  unfold sha512Enabled
  cases h512 : p.sha512
  · simp
  · simp [h h512]

/-- Under `p.Valid`, `p.lrcpc2Enabled` reduces to `p.lrcpc2`. -/
theorem lrcpc2Enabled_eq_of_valid {p : CpuProfile} (hv : p.Valid) :
    p.lrcpc2Enabled = p.lrcpc2 := by
  have h := hv.2.2.1
  unfold lrcpc2Enabled
  cases hl2 : p.lrcpc2
  · simp
  · simp [h hl2]

/-- Under `p.Valid`, `p.sve2Enabled` reduces to `p.sve2`. -/
theorem sve2Enabled_eq_of_valid {p : CpuProfile} (hv : p.Valid) :
    p.sve2Enabled = p.sve2 := by
  have h := hv.2.2.2
  unfold sve2Enabled
  cases hs2 : p.sve2
  · simp
  · simp [h hs2]

end Arm64.CpuProfile
