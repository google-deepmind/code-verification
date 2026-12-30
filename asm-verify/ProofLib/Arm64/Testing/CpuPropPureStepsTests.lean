/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

import ProofLib.Arm64.SymExec.Stepper
import ProofLib.Arm64.Effects.Tactics
import ProofLib.Arm64.Effects.SubroutineCt
import ProofLib.Arm64.FastExec.HoareHookBridge
import ProofLib.Arm64.V4.Arm64AtomBridge

/-!
# `cpuProp` Pure-Step, `Effects` CT, and V4/V5 `Arm64AtomBridge` Unit Tests

Regression tests exercising optional AArch64 ISA extensions (`FEAT_AES`, `FEAT_PMULL`,
`FEAT_SHA256`, `FEAT_SHA512`, `FEAT_SHA3`, `FEAT_CRC32`) across:
1. `sym_steps` / `sym_block` (positive tests with `cpuAes`, `cpuPmull`, `cpuSha2`, `cpuSha256`,
   `cpuSha3`, `cpuSha512`, `cpuCrc32`, `cpuProfileOwn`, and multi-atom contexts, plus a negative
   `#guard_msgs` test confirming `sym_step` fails without `cpuProp`).
2. `Effects` constant-time and memory-bound `cpuProp` step rules (`step_pure_ct_cpu`,
   `step_pure_ct_cpu_ctx`, `step_pure_ct_unbounded_cpu_ctx`, `step_pure_nonDit_ct_cpu`,
   `step_pure_anyDit_ct_cpu`, `step_pure_mem_cpu_ctx`, `eff_eval`).
3. V4/V5 `Arm64AtomBridge` `*_cpu` checkers and lowering wrappers (`checkArm64AtomNoTpidrFastCpu`,
   `checkArm64AtomCpu_of_noTpidrFastCpu`, `arm64AtomBridge_abiLowerSoundTermNoTpidrWith_cpu`) on
   HW AES (`AESE`) and HW SHA256 (`SHA256H`), plus negative baseline rejection checks.
-/

set_option autoImplicit false

namespace AtomSep.Testing.CpuPropPureSteps

open Arm64 Arm64.Obj Arm64.Process AsmCore
open AtomSep AtomSep.ObjLink AtomSep.ABI.V2 AtomSep.Effects
open ProofLib.V4 ProofLib.V4.L1 ProofLib.Arm64.V4

private def wordsToBytes (ws : List (BitVec 32)) : List (BitVec 8) :=
  ws.flatMap Arm64.leBytes32

-- Verified AArch64 instruction words for optional ISA extensions:
--   0x4e284820 : AESE v0.16b, v1.16b
--   0x4e286800 : AESMC v0.16b, v0.16b
--   0x0ee2e020 : PMULL v0.1q, v1.1d, v2.1d (64-bit, FEAT_PMULL)
--   0x5e282820 : SHA256SU0 v0.4s, v1.4s
--   0x5e024020 : SHA256H q0, q1, v2.4s
--   0xcec08020 : SHA512SU0 v0.2d, v1.2d
--   0xce020c20 : EOR3 v0.16b, v1.16b, v2.16b, v3.16b
--   0xce824420 : XAR v0.2d, v1.2d, v2.2d, #17
--   0x1ac24020 : CRC32B w0, w1, w2
--   0x9ac25c20 : CRC32CX w0, w1, x2
--   0xd65f03c0 : RET

-- Sanity-check instruction word encodings against `Arm64.decode`.
example :
    Arm64.decode 0x4e284820#32 = some (.aes .AESE 0#5 1#5) ∧
    Arm64.decode 0x4e286800#32 = some (.aes .AESMC 0#5 0#5) ∧
    Arm64.decode 0x0ee2e020#32 = some (.simdPmull false true 2#5 1#5 0#5) ∧
    Arm64.decode 0x5e282820#32 = some (.cryptoSha2Reg 2#5 1#5 0#5) ∧
    Arm64.decode 0x5e024020#32 = some (.cryptoSha3Reg 4#3 2#5 1#5 0#5) ∧
    Arm64.decode 0xcec08020#32 = some (.cryptoSha512Reg2 1#5 0#5) ∧
    Arm64.decode 0xce020c20#32 = some (.cryptoSha3FourReg false 2#5 3#5 1#5 0#5) ∧
    Arm64.decode 0xce824420#32 = some (.cryptoXar 2#5 17#6 1#5 0#5) ∧
    Arm64.decode 0x1ac24020#32 = some (.crc32 false .B8 (.gpr 0#5) (.gpr 1#5) (.gpr 2#5)) ∧
    Arm64.decode 0x9ac25c20#32 = some (.crc32 true .X64 (.gpr 0#5) (.gpr 1#5) (.gpr 2#5)) ∧
    Arm64.decode 0xd65f03c0#32 = some (.ret (.gpr 30#5)) := by
  decide +kernel

/-! ## 1. `sym_steps` / `sym_block` on HW Crypto & CRC32 -/

private def aesAtom : CodeAtom :=
  { id := ⟨"crypto_test.o", 1⟩
    align := 4
    bytes := wordsToBytes [0x4e284820#32, 0x4e286800#32, 0xd65f03c0#32]
    relocs := [] }

private def pmullAtom : CodeAtom :=
  { id := ⟨"crypto_test.o", 2⟩
    align := 4
    bytes := wordsToBytes [0x0ee2e020#32, 0xd65f03c0#32]
    relocs := [] }

private def sha256Atom : CodeAtom :=
  { id := ⟨"crypto_test.o", 3⟩
    align := 4
    bytes := wordsToBytes [0x5e282820#32, 0x5e024020#32, 0xd65f03c0#32]
    relocs := [] }

private def sha3Atom : CodeAtom :=
  { id := ⟨"crypto_test.o", 4⟩
    align := 4
    bytes := wordsToBytes [0xce020c20#32, 0xce824420#32, 0xd65f03c0#32]
    relocs := [] }

private def sha512Atom : CodeAtom :=
  { id := ⟨"crypto_test.o", 5⟩
    align := 4
    bytes := wordsToBytes [0xcec08020#32, 0xd65f03c0#32]
    relocs := [] }

private def crc32Atom : CodeAtom :=
  { id := ⟨"crypto_test.o", 6⟩
    align := 4
    bytes := wordsToBytes [0x1ac24020#32, 0x9ac25c20#32, 0xd65f03c0#32]
    relocs := [] }

/-- `sym_block` discharges `AESE; AESMC; RET` automatically under persistent `cpuAes`. -/
private theorem sym_block_aes_with_cpuAes
    (onExit : ProcessOutcome → Prop) (pl : LinkPlacement) (rb0 : MachineRegs) :
    let ctx := CodeAtomLoaded aesAtom pl ∗ cpuAes
    Reaches onExit (pl.atomAddr aesAtom.id)
      (ctx ∗ regsOwn rb0)
      (fun pc' => ⌜pc' = rb0.x30⌝ ∗ ∃ₛ rb', regsOwn rb') := by
  intro ctx
  sym_block
  refine Reaches.mono_pre ?_ (Reaches.refl_post _ _ _)
  refine pure_sepConj_intro_left rfl ?_
  exact Entails.trans (sepConj_elim_right _ _) (sepExists_intro _ _)

/-- `sym_steps` discharges `AESE; AESMC; RET` under `cpuProfileOwn cpu` + `cpu.aes = true`. -/
private theorem sym_steps_aes_with_cpuProfileOwn
    (onExit : ProcessOutcome → Prop) (pl : LinkPlacement) (rb0 : MachineRegs)
    (cpu : CpuProfile) (haes : cpu.aes = true) :
    let ctx := CodeAtomLoaded aesAtom pl ∗ cpuProfileOwn cpu
    Reaches onExit (pl.atomAddr aesAtom.id)
      (ctx ∗ regsOwn rb0)
      (fun pc' => ⌜pc' = rb0.x30⌝ ∗ ∃ₛ rb', regsOwn rb') := by
  intro ctx
  sym_steps 3
  refine Reaches.mono_pre ?_ (Reaches.refl_post _ _ _)
  refine pure_sepConj_intro_left rfl ?_
  exact Entails.trans (sepConj_elim_right _ _) (sepExists_intro _ _)

/-- `sym_steps` discharges 64-bit `PMULL` under `cpuPmull`. -/
private theorem sym_steps_pmull_with_cpuPmull
    (onExit : ProcessOutcome → Prop) (pl : LinkPlacement) (rb0 : MachineRegs) :
    let ctx := CodeAtomLoaded pmullAtom pl ∗ cpuPmull
    Reaches onExit (pl.atomAddr pmullAtom.id)
      (ctx ∗ regsOwn rb0)
      (fun pc' => ⌜pc' = rb0.x30⌝ ∗ ∃ₛ rb', regsOwn rb') := by
  intro ctx
  sym_steps 2
  refine Reaches.mono_pre ?_ (Reaches.refl_post _ _ _)
  refine pure_sepConj_intro_left rfl ?_
  exact Entails.trans (sepConj_elim_right _ _) (sepExists_intro _ _)

/-- `sym_steps` combines separate `cpuAes` and `cpuProp (fun c => c.pmull = true)` atoms via
    `cpuProp_sep_and` to satisfy `pmullEnabled = (c.aes && c.pmull)`. -/
private theorem sym_steps_pmull_with_split_cpuProps
    (onExit : ProcessOutcome → Prop) (pl : LinkPlacement) (rb0 : MachineRegs) :
    let ctx := CodeAtomLoaded pmullAtom pl ∗ cpuAes ∗ cpuProp (fun c => c.pmull = true)
    Reaches onExit (pl.atomAddr pmullAtom.id)
      (ctx ∗ regsOwn rb0)
      (fun pc' => ⌜pc' = rb0.x30⌝ ∗ ∃ₛ rb', regsOwn rb') := by
  intro ctx
  sym_steps 2
  refine Reaches.mono_pre ?_ (Reaches.refl_post _ _ _)
  refine pure_sepConj_intro_left rfl ?_
  exact Entails.trans (sepConj_elim_right _ _) (sepExists_intro _ _)

/-- `sym_steps` uses `cpu.Valid` + `cpu.pmull = true` to derive `cpu.aes = true` and discharge
    64-bit `PMULL`. -/
private theorem sym_steps_pmull_with_valid_cpuProfileOwn
    (onExit : ProcessOutcome → Prop) (pl : LinkPlacement) (rb0 : MachineRegs)
    (cpu : CpuProfile) (hvalid : cpu.Valid) (hpmull : cpu.pmull = true) :
    let ctx := CodeAtomLoaded pmullAtom pl ∗ cpuProfileOwn cpu
    Reaches onExit (pl.atomAddr pmullAtom.id)
      (ctx ∗ regsOwn rb0)
      (fun pc' => ⌜pc' = rb0.x30⌝ ∗ ∃ₛ rb', regsOwn rb') := by
  intro ctx
  sym_steps 2
  refine Reaches.mono_pre ?_ (Reaches.refl_post _ _ _)
  refine pure_sepConj_intro_left rfl ?_
  exact Entails.trans (sepConj_elim_right _ _) (sepExists_intro _ _)

/-- `sym_steps` discharges `SHA256SU0; SHA256H; RET` under `cpuSha2`. -/
private theorem sym_steps_sha256_with_cpuSha2
    (onExit : ProcessOutcome → Prop) (pl : LinkPlacement) (rb0 : MachineRegs) :
    let ctx := CodeAtomLoaded sha256Atom pl ∗ cpuSha2
    Reaches onExit (pl.atomAddr sha256Atom.id)
      (ctx ∗ regsOwn rb0)
      (fun pc' => ⌜pc' = rb0.x30⌝ ∗ ∃ₛ rb', regsOwn rb') := by
  intro ctx
  sym_steps 3
  refine Reaches.mono_pre ?_ (Reaches.refl_post _ _ _)
  refine pure_sepConj_intro_left rfl ?_
  exact Entails.trans (sepConj_elim_right _ _) (sepExists_intro _ _)

/-- `sym_steps` discharges `EOR3; XAR; RET` under `cpuSha3`. -/
private theorem sym_steps_sha3_with_cpuSha3
    (onExit : ProcessOutcome → Prop) (pl : LinkPlacement) (rb0 : MachineRegs) :
    let ctx := CodeAtomLoaded sha3Atom pl ∗ cpuSha3
    Reaches onExit (pl.atomAddr sha3Atom.id)
      (ctx ∗ regsOwn rb0)
      (fun pc' => ⌜pc' = rb0.x30⌝ ∗ ∃ₛ rb', regsOwn rb') := by
  intro ctx
  sym_steps 3
  refine Reaches.mono_pre ?_ (Reaches.refl_post _ _ _)
  refine pure_sepConj_intro_left rfl ?_
  exact Entails.trans (sepConj_elim_right _ _) (sepExists_intro _ _)

/-- `sym_steps` discharges `SHA512SU0; RET` under `cpuSha512`. -/
private theorem sym_steps_sha512_with_cpuSha512
    (onExit : ProcessOutcome → Prop) (pl : LinkPlacement) (rb0 : MachineRegs) :
    let ctx := CodeAtomLoaded sha512Atom pl ∗ cpuSha512
    Reaches onExit (pl.atomAddr sha512Atom.id)
      (ctx ∗ regsOwn rb0)
      (fun pc' => ⌜pc' = rb0.x30⌝ ∗ ∃ₛ rb', regsOwn rb') := by
  intro ctx
  sym_steps 2
  refine Reaches.mono_pre ?_ (Reaches.refl_post _ _ _)
  refine pure_sepConj_intro_left rfl ?_
  exact Entails.trans (sepConj_elim_right _ _) (sepExists_intro _ _)

/-- `sym_steps` discharges `CRC32B; CRC32CX; RET` under `cpuCrc32`. -/
private theorem sym_steps_crc32_with_cpuCrc32
    (onExit : ProcessOutcome → Prop) (pl : LinkPlacement) (rb0 : MachineRegs) :
    let ctx := CodeAtomLoaded crc32Atom pl ∗ cpuCrc32
    Reaches onExit (pl.atomAddr crc32Atom.id)
      (ctx ∗ regsOwn rb0)
      (fun pc' => ⌜pc' = rb0.x30⌝ ∗ ∃ₛ rb', regsOwn rb') := by
  intro ctx
  sym_steps 3
  refine Reaches.mono_pre ?_ (Reaches.refl_post _ _ _)
  refine pure_sepConj_intro_left rfl ?_
  exact Entails.trans (sepConj_elim_right _ _) (sepExists_intro _ _)

-- Negative guard: `sym_step` fails on `AESE` when no `cpuAes`/`cpuProp` is in context.
/--
error: sym_step: optional-ISA pure instruction `Instr.aes AesOp.AESE 0#5
  1#5` at offset 0 requires `cpuProp (fun c => instrSupportedBy c _ = true)` (e.g. `cpuAes`, `cpuPmull`, `cpuSha2`, `cpuSha3`, `cpuSha512`, `cpuCrc32`, or `cpuProfileOwn c` with the matching feature) in context
-/
#guard_msgs in
private example (onExit : ProcessOutcome → Prop) (pl : LinkPlacement) (rb0 : MachineRegs) :
    let ctx := CodeAtomLoaded aesAtom pl
    Reaches onExit (pl.atomAddr aesAtom.id)
      (ctx ∗ regsOwn rb0)
      (fun _ => ⌜True⌝) := by
  intro ctx
  sym_step

/-! ## 2. `Effects` CT & Memory-Bound `cpuProp` Step Rules -/

/-- `step_pure_ct_cpu_ctx` steps `AESE`, `PMULL` (64-bit), `SHA256SU0`, `SHA512SU0`, `EOR3`,
    `XAR`, and `CRC32B` under `PSTATE.DIT = 1` with zero timing-leak effects. -/
private theorem effects_ct_cpu_all_crypto_and_crc32
    (onExit : ProcessOutcome → List Effect → Prop)
    (base : BitVec 64) (halign : base.toNat % 4 = 0)
    (rb0 : MachineRegs) (dq : Dfrac) (ct0 : List Effect) :
    let bs := wordsToBytes [
      0x4e284820#32, -- AESE
      0x0ee2e020#32, -- PMULL (64-bit)
      0x5e282820#32, -- SHA256SU0
      0xcec08020#32, -- SHA512SU0
      0xce020c20#32, -- EOR3
      0xce824420#32, -- XAR
      0x1ac24020#32  -- CRC32B
    ]
    let Pcpu : CpuProfile → Prop := fun c =>
      c.aes = true ∧ c.pmull = true ∧ c.sha256 = true ∧ c.sha512 = true ∧
      c.sha3 = true ∧ c.crc32 = true
    ∃ rbFinal,
      ReachesEffAt onExit base
        (codeAt base bs ∗ cpuProp Pcpu ∗ effectsIgnored ∗ ctTraceOwn ct0 ∗ ditOwn dq true ∗ regsOwn rb0)
        (base + 28#64)
        (codeAt base bs ∗ cpuProp Pcpu ∗ effectsIgnored ∗
          ctTraceOwn (ct0 ++ [.pc base, .pc (base + 4#64), .pc (base + 8#64),
            .pc (base + 12#64), .pc (base + 16#64), .pc (base + 20#64), .pc (base + 24#64)]) ∗
          ditOwn dq true ∗ regsOwn rbFinal) := by
  intro bs Pcpu
  have hlen : bs.length ≤ 2 ^ 64 := by decide
  have h1 := step_pure_ct_cpu_ctx (onExit := onExit) (base := base) (pc := base) (off := 0)
    (w := 0x4e284820#32) (inst := .aes .AESE 0#5 1#5) (rb := rb0) (dq := dq) (ct0 := ct0)
    (Pcpu := Pcpu) hlen (by decide) (by bv_omega) halign (by decide) (by decide)
    (heval := by rfl) (hcpu := fun c hc => hc.1)
  have h2 := ReachesEffAt.bind h1 (step_pure_ct_cpu_ctx (onExit := onExit) (base := base)
    (pc := base + 4#64) (off := 4) (w := 0x0ee2e020#32)
    (inst := .simdPmull false true 2#5 1#5 0#5) (dq := dq)
    (ct0 := ct0 ++ [.pc base]) (Pcpu := Pcpu)
    hlen (by decide) rfl (by bv_omega) (by decide) (by decide)
    (heval := by rfl) (hcpu := fun c hc => by
      change (!true || (c.aes && c.pmull)) = true; simp [hc.1, hc.2.1]))
  have hpc8 : base + 4#64 + 4#64 = base + 8#64 := by bv_omega
  rw [hpc8] at h2
  have h3 := ReachesEffAt.bind h2 (step_pure_ct_cpu_ctx (onExit := onExit) (base := base)
    (pc := base + 8#64) (off := 8) (w := 0x5e282820#32)
    (inst := .cryptoSha2Reg 2#5 1#5 0#5) (dq := dq)
    (ct0 := ct0 ++ [.pc base] ++ [.pc (base + 4#64)]) (Pcpu := Pcpu)
    hlen (by decide) rfl (by bv_omega) (by decide) (by decide)
    (heval := by rfl) (hcpu := fun c hc => by
      change c.sha256 = true; exact hc.2.2.1))
  have hpc12 : base + 8#64 + 4#64 = base + 12#64 := by bv_omega
  rw [hpc12] at h3
  have h4 := ReachesEffAt.bind h3 (step_pure_ct_cpu_ctx (onExit := onExit) (base := base)
    (pc := base + 12#64) (off := 12) (w := 0xcec08020#32)
    (inst := .cryptoSha512Reg2 1#5 0#5) (dq := dq)
    (ct0 := ct0 ++ [.pc base] ++ [.pc (base + 4#64)] ++ [.pc (base + 8#64)]) (Pcpu := Pcpu)
    hlen (by decide) rfl (by bv_omega) (by decide) (by decide)
    (heval := by rfl) (hcpu := fun c hc => by
      change (c.sha256 && c.sha512) = true; simp [hc.2.2.1, hc.2.2.2.1]))
  have hpc16 : base + 12#64 + 4#64 = base + 16#64 := by bv_omega
  rw [hpc16] at h4
  have h5 := ReachesEffAt.bind h4 (step_pure_ct_cpu_ctx (onExit := onExit) (base := base)
    (pc := base + 16#64) (off := 16) (w := 0xce020c20#32)
    (inst := .cryptoSha3FourReg false 2#5 3#5 1#5 0#5) (dq := dq)
    (ct0 := ct0 ++ [.pc base] ++ [.pc (base + 4#64)] ++ [.pc (base + 8#64)] ++ [.pc (base + 12#64)])
    (Pcpu := Pcpu) hlen (by decide) rfl (by bv_omega) (by decide) (by decide)
    (heval := by rfl) (hcpu := fun c hc => hc.2.2.2.2.1))
  have hpc20 : base + 16#64 + 4#64 = base + 20#64 := by bv_omega
  rw [hpc20] at h5
  have h6 := ReachesEffAt.bind h5 (step_pure_ct_cpu_ctx (onExit := onExit) (base := base)
    (pc := base + 20#64) (off := 20) (w := 0xce824420#32)
    (inst := .cryptoXar 2#5 17#6 1#5 0#5) (dq := dq)
    (ct0 := ct0 ++ [.pc base] ++ [.pc (base + 4#64)] ++ [.pc (base + 8#64)] ++
      [.pc (base + 12#64)] ++ [.pc (base + 16#64)])
    (Pcpu := Pcpu) hlen (by decide) rfl (by bv_omega) (by decide) (by decide)
    (heval := by rfl) (hcpu := fun c hc => hc.2.2.2.2.1))
  have hpc24 : base + 20#64 + 4#64 = base + 24#64 := by bv_omega
  rw [hpc24] at h6
  have h7 := ReachesEffAt.bind h6 (step_pure_ct_cpu_ctx (onExit := onExit) (base := base)
    (pc := base + 24#64) (off := 24) (w := 0x1ac24020#32)
    (inst := .crc32 false .B8 (.gpr 0#5) (.gpr 1#5) (.gpr 2#5)) (dq := dq)
    (ct0 := ct0 ++ [.pc base] ++ [.pc (base + 4#64)] ++ [.pc (base + 8#64)] ++
      [.pc (base + 12#64)] ++ [.pc (base + 16#64)] ++ [.pc (base + 20#64)])
    (Pcpu := Pcpu) hlen (by decide) rfl (by bv_omega) (by decide) (by decide)
    (heval := by rfl) (hcpu := fun c hc => hc.2.2.2.2.2))
  have hpc28 : base + 24#64 + 4#64 = base + 28#64 := by bv_omega
  rw [hpc28] at h7
  exact ⟨_, by simpa only [List.append_assoc, List.cons_append, List.nil_append] using h7⟩

/-- `step_pure_nonDit_ct_cpu` and `step_pure_anyDit_ct_cpu` step `AESE` / `CRC32B` cleanly
    (tracking exact `.nonDit` operand leakage when `dit = false`), and `step_pure_mem_cpu_ctx`
    steps `CRC32CX` in memory-bound mode. -/
private theorem effects_nonDit_anyDit_and_mem_cpu
    (onExit : ProcessOutcome → List Effect → Prop)
    (pc : BitVec 64) (halign : pc.toNat % 4 = 0)
    (rb0 : MachineRegs) (dq : Dfrac) (ditVal : Bool) (ct0 : List Effect) :
    let v0 := rb0.readVReg128 0#5
    let v1 := rb0.readVReg128 1#5
    let aesNonDit := [v0.truncate 64, (v0 >>> 64).truncate 64,
                      v1.truncate 64, (v1 >>> 64).truncate 64]
    let crcVals := [rb0.readReg .W32 (.gpr 1#5), rb0.readReg .W32 (.gpr 2#5)]
    (∃ rb1,
      ReachesEffAt onExit pc
        (codeAt pc (leBytes32 0x4e284820#32) ∗
          (effectsIgnored ∗ ctTraceOwn ct0 ∗ ditOwn dq false) ∗ cpuAes ∗ regsOwn rb0)
        (pc + 4#64)
        ((effectsIgnored ∗ ctTraceOwn (ct0 ++ [.pc pc, .nonDit aesNonDit]) ∗ ditOwn dq false) ∗
          regsOwn rb1)) ∧
    (∃ rb2,
      ReachesEffAt onExit pc
        (codeAt pc (leBytes32 0x1ac24020#32) ∗
          (effectsIgnored ∗ ctTraceOwn ct0 ∗ ditOwn dq ditVal) ∗ cpuCrc32 ∗ regsOwn rb0)
        (pc + 4#64)
        ((effectsIgnored ∗
            ctTraceOwn (ct0 ++ .pc pc :: (if ditVal then [] else [.nonDit crcVals])) ∗
            ditOwn dq ditVal) ∗
          regsOwn rb2)) ∧
    (∃ rb3,
      ReachesEffAt onExit pc
        (codeAt pc (leBytes32 0x9ac25c20#32) ∗ cpuCrc32 ∗
          effectsIgnored ∗ ctTraceIgnored ∗ regsOwn rb0)
        (pc + 4#64)
        (codeAt pc (leBytes32 0x9ac25c20#32) ∗ cpuCrc32 ∗
          effectsIgnored ∗ ctTraceIgnored ∗ regsOwn rb3)) := by
  intro v0 v1 aesNonDit crcVals
  refine ⟨?_, ?_, ?_⟩
  · rw [cpuAes_eq]
    exact ⟨_, step_pure_nonDit_ct_cpu (onExit := onExit) (pc := pc)
      (word := 0x4e284820#32) (inst := .aes .AESE 0#5 1#5) (rb := rb0) (dq := dq) (dit := false)
      (ct0 := ct0) (delta := [.nonDit aesNonDit]) (Pcpu := fun c => c.aes = true) halign (by decide)
      (heval := by rfl) (hcpu := fun _ h => h)
      (heff := fun s _ _ hrb hdit haes => by
        subst hrb
        simp [instEffects, instEffectsBase, nonDitDataVals, vregWords, CpuState.readVReg128,
          hdit, haes, aesNonDit, v0, v1])
      (hct := rfl) (hsy := rfl) (hmem := rfl)⟩
  · rw [cpuCrc32_eq]
    have hstep := step_pure_anyDit_ct_cpu (onExit := onExit) (pc := pc)
      (word := 0x1ac24020#32) (inst := .crc32 false .B8 (.gpr 0#5) (.gpr 1#5) (.gpr 2#5))
      (rb := rb0) (dq := dq) (dit := ditVal) (ct0 := ct0) (vals := crcVals)
      (Pcpu := fun c => c.crc32 = true) halign (by decide) (heval := by rfl)
      (hcpu := fun _ h => h)
      (hvals := fun s hrb => by
        subst hrb
        rfl)
    cases ditVal <;> exact ⟨_, hstep⟩
  · rw [cpuCrc32_eq]
    exact ⟨_, step_pure_mem_cpu_ctx (onExit := onExit) (base := pc) (pc := pc) (off := 0)
      (bs := leBytes32 0x9ac25c20#32) (w := 0x9ac25c20#32)
      (inst := .crc32 true .X64 (.gpr 0#5) (.gpr 1#5) (.gpr 2#5)) (rb := rb0)
      (Pcpu := fun c => c.crc32 = true)
      (by decide) (by decide) (by bv_omega) halign (by decide) (by decide)
      (heval := by rfl) (hcpu := fun _ h => h)⟩

/-! ## 3. V4/V5 `Arm64AtomBridge` `*_cpu` Cert 1 Checkers & Lowering -/

private def v4AesCc : CallConv Arm64Loc :=
  aapcs64CallConv 0 0 2 1 false

private def v4AesCcTable : CallConvTable Arm64Loc :=
  { lookup := fun id => if id == 0 then some v4AesCc else none }

private def v4AesAtom : CodeAtom :=
  { id := ⟨"v4_crypto_test.o", 1⟩
    debugName := "v4_aese_ret"
    align := 4
    bytes := wordsToBytes [0x4e284820#32, 0xd65f03c0#32]
    relocs := [] }

private def v4AesHints : Arm64AtomHints :=
  { frameSize := 0
    maxCalleeStack := 0
    chunks := []
    spills := []
    callees := []
    reqCpu := { aes := true }
    blocks :=
      [ { off := 0x0, insnsLen := 2,
          entryLocs := @LocMap.ofParams Arm64Loc arm64LocDecEq [Arm64Loc.v0, Arm64Loc.v1],
          spOff := 0,
          saved := @PreservedMap.allInReg Arm64Loc arm64LocDecEq .sp v4AesCc,
          retState := .inReg, freeSlots := [], dead := false } ] }

private def v4AesFn : V4Fn :=
  { cc := 0, entry := 0, allocas := [],
    blocks :=
      [ { params := [.v128, .v128]
          ops := [.isaRaw Arm64RawId.aese.toRawId [1, 0]]
          term := .ret [0] } ] }

private def v4Sha256Cc : CallConv Arm64Loc :=
  aapcs64CallConv 0 0 3 1 false

private def v4Sha256CcTable : CallConvTable Arm64Loc :=
  { lookup := fun id => if id == 0 then some v4Sha256Cc else none }

private def v4Sha256Atom : CodeAtom :=
  { id := ⟨"v4_crypto_test.o", 2⟩
    debugName := "v4_sha256h_ret"
    align := 4
    bytes := wordsToBytes [0x5e024020#32, 0xd65f03c0#32]
    relocs := [] }

private def v4Sha256Hints : Arm64AtomHints :=
  { frameSize := 0
    maxCalleeStack := 0
    chunks := []
    spills := []
    callees := []
    reqCpu := { sha256 := true }
    blocks :=
      [ { off := 0x0, insnsLen := 2,
          entryLocs := @LocMap.ofParams Arm64Loc arm64LocDecEq [Arm64Loc.v0, Arm64Loc.v1, Arm64Loc.v2],
          spOff := 0,
          saved := @PreservedMap.allInReg Arm64Loc arm64LocDecEq .sp v4Sha256Cc,
          retState := .inReg, freeSlots := [], dead := false } ] }

private def v4Sha256Fn : V4Fn :=
  { cc := 0, entry := 0, allocas := [],
    blocks :=
      [ { params := [.v128, .v128, .v128]
          ops := [.isaRaw Arm64RawId.sha256h.toRawId [2, 1, 0]]
          term := .ret [0] } ] }

/-- V4/V5 `Arm64AtomBridge` Cert 1 checking + lowering for HW AES (`AESE; RET`):
    `checkArm64AtomNoTpidrFastCpu` succeeds, baseline `checkArm64AtomNoTpidrFast` rejects it,
    and `arm64AtomBridge_abiLowerSoundTermNoTpidrWith_cpu` lowers cleanly with `cpuAes`. -/
private theorem v4_atomBridge_hw_aes_cert_and_lower
    (onExit : ProcessOutcome → Prop)
    (pl : LinkPlacement) (ctx : SepProp) [SepPersistent ctx]
    (envCtx : Arm64EnvCtx)
    (hCode : ctx ⊢ CodeAtomLoaded v4AesAtom pl)
    (hVen : ctx ⊢ AtomVeneersLoaded v4AesAtom pl)
    (hAes : ctx ⊢ cpuAes) :
    checkArm64AtomNoTpidrFastCpu v4AesAtom v4AesCcTable v4AesHints v4AesFn = true ∧
    checkArm64AtomNoTpidrFast v4AesAtom v4AesCcTable v4AesHints v4AesFn = false ∧
    Arm64AbiLowerSoundTermNoTpidrWith onExit (pl.atomAddr v4AesAtom.id) ctx envCtx
      v4AesCc 0 .sysv (FrameChunksAbLayout 0 []) v4AesFn := by
  have hFastCpu : checkArm64AtomNoTpidrFastCpu v4AesAtom v4AesCcTable v4AesHints v4AesFn = true := by
    decide +kernel
  have hBaseReject : checkArm64AtomNoTpidrFast v4AesAtom v4AesCcTable v4AesHints v4AesFn = false := by
    decide +kernel
  have hChk := checkArm64AtomCpu_of_noTpidrFastCpu v4AesAtom v4AesCcTable v4AesHints v4AesFn hFastCpu
  have hNoTp := checkAtomNoTpidr_of_noTpidrFastCpu v4AesAtom v4AesCcTable v4AesHints v4AesFn hFastCpu
  rw [cpuAes_eq] at hAes
  have hCpu : ctx ⊢ cpuProp (fun c => cpuProfileSupports v4AesHints.reqCpu c = true) :=
    Entails.trans hAes (cpuProp_mono fun c hc => by
      simp [v4AesHints, cpuProfileSupports, CpuProfile.pmullEnabled,
        CpuProfile.sha512Enabled, CpuProfile.lrcpc2Enabled, hc])
  refine ⟨hFastCpu, hBaseReject,
    arm64AtomBridge_abiLowerSoundTermNoTpidrWith_cpu onExit v4AesAtom pl ctx
      v4AesCcTable v4AesCc v4AesHints v4AesFn envCtx 0 (fun _ => 0)
      rfl (fun _ h => h) hCode hVen hChk hCpu hNoTp
      (fun _ h => nomatch h) (fun _ _ _ _ h => nomatch h)⟩

/-- V4/V5 `Arm64AtomBridge` Cert 1 checking + lowering for HW SHA256 (`SHA256H; RET`):
    `checkArm64AtomNoTpidrFastCpu` succeeds, baseline `checkArm64AtomNoTpidrFast` rejects it,
    and `arm64AtomBridge_abiLowerSoundTermNoTpidrWith_cpu` lowers cleanly with `cpuSha2`. -/
private theorem v4_atomBridge_hw_sha256_cert_and_lower
    (onExit : ProcessOutcome → Prop)
    (pl : LinkPlacement) (ctx : SepProp) [SepPersistent ctx]
    (envCtx : Arm64EnvCtx)
    (hCode : ctx ⊢ CodeAtomLoaded v4Sha256Atom pl)
    (hVen : ctx ⊢ AtomVeneersLoaded v4Sha256Atom pl)
    (hSha2 : ctx ⊢ cpuSha2) :
    checkArm64AtomNoTpidrFastCpu v4Sha256Atom v4Sha256CcTable v4Sha256Hints v4Sha256Fn = true ∧
    checkArm64AtomNoTpidrFast v4Sha256Atom v4Sha256CcTable v4Sha256Hints v4Sha256Fn = false ∧
    Arm64AbiLowerSoundTermNoTpidrWith onExit (pl.atomAddr v4Sha256Atom.id) ctx envCtx
      v4Sha256Cc 0 .sysv (FrameChunksAbLayout 0 []) v4Sha256Fn := by
  have hFastCpu : checkArm64AtomNoTpidrFastCpu v4Sha256Atom v4Sha256CcTable v4Sha256Hints v4Sha256Fn = true := by
    decide +kernel
  have hBaseReject : checkArm64AtomNoTpidrFast v4Sha256Atom v4Sha256CcTable v4Sha256Hints v4Sha256Fn = false := by
    decide +kernel
  have hChk := checkArm64AtomCpu_of_noTpidrFastCpu v4Sha256Atom v4Sha256CcTable v4Sha256Hints v4Sha256Fn hFastCpu
  have hNoTp := checkAtomNoTpidr_of_noTpidrFastCpu v4Sha256Atom v4Sha256CcTable v4Sha256Hints v4Sha256Fn hFastCpu
  rw [cpuSha2_eq] at hSha2
  have hCpu : ctx ⊢ cpuProp (fun c => cpuProfileSupports v4Sha256Hints.reqCpu c = true) :=
    Entails.trans hSha2 (cpuProp_mono fun c hc => by
      simp [v4Sha256Hints, cpuProfileSupports, CpuProfile.pmullEnabled,
        CpuProfile.sha512Enabled, CpuProfile.lrcpc2Enabled, hc])
  refine ⟨hFastCpu, hBaseReject,
    arm64AtomBridge_abiLowerSoundTermNoTpidrWith_cpu onExit v4Sha256Atom pl ctx
      v4Sha256CcTable v4Sha256Cc v4Sha256Hints v4Sha256Fn envCtx 0 (fun _ => 0)
      rfl (fun _ h => h) hCode hVen hChk hCpu hNoTp
      (fun _ h => nomatch h) (fun _ _ _ _ h => nomatch h)⟩

/-! ## 4. `GroundHoldsAt{,Oom}.with_cpuProfileOwn`, `SepNoStop`, & `HoareHookBridge` `_cpu` Canaries -/

private theorem groundHoldsAt_with_cpuProfileOwn_canary
    {s : State} {h : GroundHeap} {P : SepProp}
    (hp : GroundHoldsAt s h P) :
    GroundHoldsAt s h (cpuProfileOwn s.cpu ∗ P) :=
  hp.with_cpuProfileOwn

private theorem groundHoldsAtOom_with_cpuProfileOwn_canary
    {s : State} {h : GroundHeap} {P : SepProp}
    (hp : GroundHoldsAtOom s h P) :
    GroundHoldsAtOom s h (cpuProfileOwn s.cpu ∗ P) :=
  hp.with_cpuProfileOwn

private theorem groundHoldsAt_cpuProfileOwn_oom_transport_canary
    {s : State} {h : GroundHeap} {P : SepProp} [SepNoOom P] [SepNoStrictOomMode P]
    (hp : GroundHoldsAt s h P) :
    GroundHoldsAtOom s h (cpuProfileOwn s.cpu ∗ P) ∧
    GroundHoldsAtOom s h (oomAllowed ∗ cpuProfileOwn s.cpu ∗ P) :=
  ⟨hp.with_cpuProfileOwn.to_oom, hp.with_cpuProfileOwn.to_oom_with_oomAllowed⟩

private example (c : CpuProfile) (P : CpuProfile → Prop) :
    SepNoStop (cpuProfileOwn c) ∧
    SepNoStop (cpuProp P) ∧
    SepNoStop cpuLse ∧
    SepNoStop cpuDit ∧
    SepNoStop cpuCrc32 ∧
    SepNoStop cpuRdm ∧
    SepNoStop cpuAes ∧
    SepNoStop cpuPmull ∧
    SepNoStop cpuSha1 ∧
    SepNoStop cpuSha256 ∧
    SepNoStop cpuSha2 ∧
    SepNoStop cpuSha512 ∧
    SepNoStop cpuSha3 ∧
    SepNoStop cpuFp16 ∧
    SepNoStop cpuDotprod ∧
    SepNoStop cpuLrcpc ∧
    SepNoStop cpuLrcpc2 :=
  ⟨inferInstance, inferInstance, inferInstance, inferInstance, inferInstance, inferInstance,
   inferInstance, inferInstance, inferInstance, inferInstance, inferInstance, inferInstance,
   inferInstance, inferInstance, inferInstance, inferInstance, inferInstance⟩

private theorem reaches_monStepReachesTrace_nosvc_exact_cpu_canary
    {s0 : State} {entryPc nextPc : BitVec 64} {mon : Bool} {tr : List Effect}
    {frozenDom preDom writableDom : BitVec 64 → Bool}
    {ctx P_exact : SepProp} {h_pre : GroundHeap}
    (hrun : s0.status = .Running)
    (hpc : s0.pc = entryPc)
    (hva : UserVaMappedMem s0.mem)
    (hsig : SigStateInvState s0)
    (hfrozen : ∀ a, frozenDom a = true →
      (s0.mem.perm a = some Perm.rx ∨ s0.mem.perm a = some Perm.ro) ∧
      s0.mem.isLazyFree a = false)
    (hpre_nx : ∀ a, preDom a = true → (s0.mem.perm a).x = false)
    (hwritable : ∀ a, preDom a = true → (s0.mem.perm a).w = true → writableDom a = true)
    (hns_svc : ProofLib.Arm64.FastExec.NoSvcInMem (ProofLib.Arm64.FastExec.maskMem s0.mem frozenDom))
    (hctx : memPool (ProofLib.Arm64.FastExec.maskMem s0.mem (fun a => frozenDom a || preDom a)) frozenDom ⊢ |==> ctx)
    (hm_pre : h_pre.Matches (ProofLib.Arm64.FastExec.maskMem s0.mem (fun a => frozenDom a || preDom a)))
    (hpre_exact : GroundHoldsExact h_pre P_exact)
    (hsha512 : s0.cpu.sha512Enabled = true)
    (hreaches :
      Reaches (fun _ => False) entryPc
        ((ctx ∗ cpuSha512) ∗ regsOwn (MachineRegs.ofState s0) ∗ (P_exact ∗ cpuSha512))
        (fun pc' => ∃ₛ rb',
          ⌜pc' = nextPc ∧ rb' = MachineRegs.ofState s0⌝ ∗
          regsOwn rb' ∗ cpuSha512))
    (hicache : ∀ a, s0.icache a = .synced)
    (hfpcr : s0.fpcr = 0#32)
    (hmov : s0.sve.pendingMovprfx = none) :
    Arm64.Process.MonStepReachesTrace Program.pureMem (fun _ sf _ =>
      let keepDom : BitVec 64 → Bool := fun a => frozenDom a || preDom a
      let sf_sub : State := { sf with mem := ProofLib.Arm64.FastExec.maskMem sf.mem keepDom }
      ∃ h_post : GroundHeap,
        ProofLib.Arm64.FastExec.MaskedPostRel keepDom writableDom s0 sf sf_sub ∧
        sf.status = .Running ∧
        sf.pc = nextPc ∧
        sf.tpidrEl0 = s0.tpidrEl0 ∧
        MachineRegs.ofState sf = MachineRegs.ofState s0 ∧
        UserVaMappedMem sf.mem ∧
        SigStateInvState sf ∧
        h_post.Matches sf_sub.mem ∧
        GroundHoldsAt sf_sub h_post cpuSha512)
      mon s0 tr :=
  ProofLib.Arm64.FastExec.reaches_monStepReachesTrace_nosvc_exact_cpu
    hrun hpc hva hsig hfrozen hpre_nx hwritable hns_svc
    (Entails.trans (sepConj_mono hctx (cpuSha512_of_profile hsha512)) (bupd_frame_r _ _))
    hm_pre hpre_exact
    (Entails.trans
      (sepConj_mono (Entails.refl _)
        (Entails.trans (sepConj_elim_right _ _) (cpuSha512_of_profile hsha512)))
      (bupd_intro _))
    hreaches hicache hfpcr hmov

private theorem abiCallOk_monStepReachesTrace_nosvc_exact_cpu_canary
    {s0 : State} {entryPc : BitVec 64} {cap : Nat} {mon : Bool} {tr : List Effect}
    {frozenDom preDom writableDom : BitVec 64 → Bool}
    {ctx P_exact : SepProp} {spec : AbiSpec} {h_pre : GroundHeap}
    [∀ rb', SepNoStop (spec.post (MachineRegs.ofState s0) rb')]
    (hrun : s0.status = .Running)
    (hpc : s0.pc = entryPc)
    (hsp16 : s0.sp.toNat % 16 = 0)
    (hcap : spec.stackNeed ≤ cap)
    (hva : UserVaMappedMem s0.mem)
    (hsig : SigStateInvState s0)
    (hfrozen : ∀ a, frozenDom a = true →
      (s0.mem.perm a = some Perm.rx ∨ s0.mem.perm a = some Perm.ro) ∧
      s0.mem.isLazyFree a = false)
    (hpre_nx : ∀ a, preDom a = true → (s0.mem.perm a).x = false)
    (hwritable : ∀ a, preDom a = true → (s0.mem.perm a).w = true → writableDom a = true)
    (hns_svc : ProofLib.Arm64.FastExec.NoSvcInMem (ProofLib.Arm64.FastExec.maskMem s0.mem frozenDom))
    (hctx : memPool (ProofLib.Arm64.FastExec.maskMem s0.mem (fun a => frozenDom a || preDom a)) frozenDom ⊢ |==> ctx)
    (hm_pre : h_pre.Matches (ProofLib.Arm64.FastExec.maskMem s0.mem (fun a => frozenDom a || preDom a)))
    (hpre_exact : GroundHoldsExact h_pre P_exact)
    (hsha512 : s0.cpu.sha512Enabled = true)
    (hbupd : (P_exact ∗ tpidrOwn .discarded s0.tpidrEl0 ∗ cpuProfileOwn s0.cpu) ⊢
      |==> (StackBelow s0.sp cap ∗ spec.pre (MachineRegs.ofState s0)))
    (hcall : AbiCallOk (fun _ => False) entryPc (ctx ∗ cpuSha512) spec .sysv)
    (hicache : ∀ a, s0.icache a = .synced)
    (hfpcr : s0.fpcr = 0#32)
    (hmov : s0.sve.pendingMovprfx = none) :
    Arm64.Process.MonStepReachesTrace Program.pureMem (fun _ sf _ =>
      let keepDom : BitVec 64 → Bool := fun a => frozenDom a || preDom a
      let sf_sub : State := { sf with mem := ProofLib.Arm64.FastExec.maskMem sf.mem keepDom }
      ∃ h_post : GroundHeap,
        ProofLib.Arm64.FastExec.MaskedPostRel keepDom writableDom s0 sf sf_sub ∧
        sf.status = .Running ∧
        sf.pc = s0.readReg64 Reg.x30 ∧
        sf.tpidrEl0 = s0.tpidrEl0 ∧
        CalleeSavedPreserved (MachineRegs.ofState s0) (MachineRegs.ofState sf) ∧
        UserVaMappedMem sf.mem ∧
        SigStateInvState sf ∧
        h_post.Matches sf_sub.mem ∧
        GroundHoldsAt sf_sub h_post
          (StackBelow s0.sp cap ∗ spec.post (MachineRegs.ofState s0) (MachineRegs.ofState sf)))
      mon s0 tr :=
  ProofLib.Arm64.FastExec.abiCallOk_monStepReachesTrace_nosvc_exact_cpu
    hrun hpc hsp16 hcap hva hsig hfrozen hpre_nx hwritable hns_svc
    (Entails.trans (sepConj_mono hctx (cpuSha512_of_profile hsha512)) (bupd_frame_r _ _))
    hm_pre hpre_exact hbupd hcall hicache hfpcr hmov

/-! ## 5. Strict Axiom Audit -/

/-- info: '_private.ProofLib.Arm64.Testing.CpuPropPureStepsTests.0.AtomSep.Testing.CpuPropPureSteps.sym_block_aes_with_cpuAes' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in #print axioms sym_block_aes_with_cpuAes

/-- info: '_private.ProofLib.Arm64.Testing.CpuPropPureStepsTests.0.AtomSep.Testing.CpuPropPureSteps.sym_steps_pmull_with_split_cpuProps' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in #print axioms sym_steps_pmull_with_split_cpuProps

/-- info: '_private.ProofLib.Arm64.Testing.CpuPropPureStepsTests.0.AtomSep.Testing.CpuPropPureSteps.effects_ct_cpu_all_crypto_and_crc32' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in #print axioms effects_ct_cpu_all_crypto_and_crc32

/-- info: '_private.ProofLib.Arm64.Testing.CpuPropPureStepsTests.0.AtomSep.Testing.CpuPropPureSteps.v4_atomBridge_hw_aes_cert_and_lower' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in #print axioms v4_atomBridge_hw_aes_cert_and_lower

/-- info: '_private.ProofLib.Arm64.Testing.CpuPropPureStepsTests.0.AtomSep.Testing.CpuPropPureSteps.v4_atomBridge_hw_sha256_cert_and_lower' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in #print axioms v4_atomBridge_hw_sha256_cert_and_lower

/-- info: '_private.ProofLib.Arm64.Testing.CpuPropPureStepsTests.0.AtomSep.Testing.CpuPropPureSteps.groundHoldsAt_with_cpuProfileOwn_canary' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in #print axioms groundHoldsAt_with_cpuProfileOwn_canary

/-- info: '_private.ProofLib.Arm64.Testing.CpuPropPureStepsTests.0.AtomSep.Testing.CpuPropPureSteps.groundHoldsAtOom_with_cpuProfileOwn_canary' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in #print axioms groundHoldsAtOom_with_cpuProfileOwn_canary

/-- info: '_private.ProofLib.Arm64.Testing.CpuPropPureStepsTests.0.AtomSep.Testing.CpuPropPureSteps.reaches_monStepReachesTrace_nosvc_exact_cpu_canary' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in #print axioms reaches_monStepReachesTrace_nosvc_exact_cpu_canary

/-- info: '_private.ProofLib.Arm64.Testing.CpuPropPureStepsTests.0.AtomSep.Testing.CpuPropPureSteps.abiCallOk_monStepReachesTrace_nosvc_exact_cpu_canary' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in #print axioms abiCallOk_monStepReachesTrace_nosvc_exact_cpu_canary

end AtomSep.Testing.CpuPropPureSteps
