/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import X86.Trusted.Linux.Effects
public import X86.Testing.Effects.WriteFootprintSoundness

/-!
# Mechanized x86-64 `Effects ↔ Eval` Read-Footprint & Preservation Proofs (`X86.Testing.Effects.FootprintSoundness`)

Continues `X86.Testing.Effects.WriteFootprintSoundness` (which establishes universal write-footprint
completeness across all 225 `X86.Instr` constructors) with:
1. **Read-footprint completeness & memory-permission / CPU-profile preservation**
   (`execInstPure_read_footprint`, `execInstPure_preserves_mem_perms`,
   `execInstPure_preserves_cpu`): across all 225 constructors, `execInstPure` preserves
   architectural memory permissions (`s.mem.perm`) and CPU feature profile (`s.cpu`); and across
   all 224 non-`syscall` instructions, if two memories share permissions and `metaReadable`
   (`SameMemPerms`) and agree on every byte inside the `.memRead ea n` events of `instEffectsBase`,
   then `execInstPure` yields identical non-memory post-state (`SameNonMem`), preserved post-state
   `SameMemPerms`, identical written memory bytes (`SameWrittenBytes`), `undefFlags`, and
   `undefGpr`.
2. **Conditional-branch alignment** (`jccRel_branch_sound`): the emitted `Effect.branch taken` bit
   matches `execInstPure`'s branch decision.
3. **Footprint regression witnesses**: verifies register-dest `.bitTest` read width (`sz.bytes`
   for `.reg`, `1` for `.reg8`), dual-memory writes on `.xadd`/`.lockXadd`/`.xchgMem`, and
   write-free `.lockAlu .cmp`.
-/

set_option autoImplicit false

namespace X86.Testing.Effects.FootprintSoundness

open X86

attribute [local simp]
  writeRegSize_mem
  writeReg64_mem
  writeReg32_mem
  writeReg16_mem
  writeReg8_mem
  writeXmm_mem
  setRip_mem
  setRFlags_mem
  setMxcsr_mem
  setStatus_mem
  fault_mem
  setMem_mem
  setMem_rflags
  setMem_rip
  setMem_regs
  setMem_xmms
  setMem_mxcsr
  setMem_cpu
  setMem_readReg64
  setMem_readReg32
  setMem_readReg16
  setMem_readReg8
  setMem_readRegSize
  setMem_readXmm
  setMem_readYmm
  setMem_readVexReg
  writeVexWidth_mem
  writeVexWidth_setMem
  writeVexXmm_mem
  writeYmm_mem
  setMem_readZmm
  setMem_readKMask
  setMem_readZmmWidth
  setMem_evexMaskBit
  setMem_evexAnyActiveMask
  setMem_evexMaskPopcount
  setMem_applyEvexMask
  writeZmm_mem
  writeZmmWidth_mem
  writeKMask_mem
  writeZmm_setMem
  writeZmmWidth_setMem
  writeKMask_setMem
  sseElemSize_toOpSize_bytes
  vexWidth_beq_w256_true
  vexWidth_beq_w256_false
  setMem_evalAddr
  setMem_readShiftCount
  evalResult_pure_mem
  evalResult_fault_mem
  evalResult_fault_sameNonMem
  evalResult_fault_undefFlags
  evalResult_fault_undefGpr

private structure SameResult (r₁ r₂ : EvalResult LinuxOsState LinuxVmMeta) : Prop where
  nonMem : SameNonMem r₁.state r₂.state
  undefFlags : r₁.undefFlags = r₂.undefFlags
  undefGpr : r₁.undefGpr = r₂.undefGpr

@[local simp] private theorem sameResult_fault_self (s : State) (m₂ : Memory) (msg : String) :
    SameResult (EvalResult.fault s msg) (EvalResult.fault (s.setMem m₂) msg) :=
  ⟨sameNonMem_self_setMem _ _, rfl, rfl⟩

@[local simp] private theorem sameResult_pure_self (s : State) (m₂ : Memory) :
    SameResult (EvalResult.pure s) (EvalResult.pure (s.setMem m₂)) :=
  ⟨sameNonMem_self_setMem _ _, rfl, rfl⟩

private theorem snm_setRip {s₁ s₂ : State} (h : SameNonMem s₁ s₂) (rip : BitVec 64) :
    SameNonMem (s₁.setRip rip) (s₂.setRip rip) :=
  ⟨h.1, h.2.1, h.2.2.1, h.2.2.2.1, rfl, h.2.2.2.2.2.1, h.2.2.2.2.2.2.1,
   h.2.2.2.2.2.2.2.1, h.2.2.2.2.2.2.2.2.1, h.2.2.2.2.2.2.2.2.2.1,
   h.2.2.2.2.2.2.2.2.2.2.1, h.2.2.2.2.2.2.2.2.2.2.2⟩

private theorem snm_setRFlags {s₁ s₂ : State} (h : SameNonMem s₁ s₂) (f : RFlags) :
    SameNonMem (s₁.setRFlags f) (s₂.setRFlags f) :=
  ⟨h.1, h.2.1, h.2.2.1, h.2.2.2.1, h.2.2.2.2.1, rfl, h.2.2.2.2.2.2.1,
   h.2.2.2.2.2.2.2.1, h.2.2.2.2.2.2.2.2.1, h.2.2.2.2.2.2.2.2.2.1,
   h.2.2.2.2.2.2.2.2.2.2.1, h.2.2.2.2.2.2.2.2.2.2.2⟩

private theorem snm_writeReg64 {s₁ s₂ : State} (h : SameNonMem s₁ s₂) (r : Reg64) (v : BitVec 64) :
    SameNonMem (s₁.writeReg64 r v) (s₂.writeReg64 r v) :=
  ⟨by dsimp [CpuState.writeReg64]; rw [h.1], h.2.1, h.2.2.1, h.2.2.2.1, h.2.2.2.2.1,
   h.2.2.2.2.2.1, h.2.2.2.2.2.2.1, h.2.2.2.2.2.2.2.1, h.2.2.2.2.2.2.2.2.1,
   h.2.2.2.2.2.2.2.2.2.1, h.2.2.2.2.2.2.2.2.2.2.1, h.2.2.2.2.2.2.2.2.2.2.2⟩

private theorem snm_writeReg32 {s₁ s₂ : State} (h : SameNonMem s₁ s₂) (r : Reg64) (v : BitVec 32) :
    SameNonMem (s₁.writeReg32 r v) (s₂.writeReg32 r v) :=
  snm_writeReg64 h r (v.zeroExtend 64)

private theorem snm_writeReg16 {s₁ s₂ : State} (h : SameNonMem s₁ s₂) (r : Reg64) (v : BitVec 16) :
    SameNonMem (s₁.writeReg16 r v) (s₂.writeReg16 r v) :=
  ⟨by dsimp [CpuState.writeReg16]; rw [h.1], h.2.1, h.2.2.1, h.2.2.2.1, h.2.2.2.2.1,
   h.2.2.2.2.2.1, h.2.2.2.2.2.2.1, h.2.2.2.2.2.2.2.1, h.2.2.2.2.2.2.2.2.1,
   h.2.2.2.2.2.2.2.2.2.1, h.2.2.2.2.2.2.2.2.2.2.1, h.2.2.2.2.2.2.2.2.2.2.2⟩

private theorem snm_readReg64 {s₁ s₂ : State} (h : SameNonMem s₁ s₂) (r : Reg64) :
    s₁.readReg64 r = s₂.readReg64 r :=
  congrArg (fun regs => regs.get r) h.1

private theorem snm_writeReg8 {s₁ s₂ : State} (h : SameNonMem s₁ s₂) (r : Reg8) (v : BitVec 8) :
    SameNonMem (s₁.writeReg8 r v) (s₂.writeReg8 r v) :=
  ⟨by dsimp [CpuState.writeReg8]; rw [h.1], h.2.1, h.2.2.1, h.2.2.2.1, h.2.2.2.2.1,
   h.2.2.2.2.2.1, h.2.2.2.2.2.2.1, h.2.2.2.2.2.2.2.1, h.2.2.2.2.2.2.2.2.1,
   h.2.2.2.2.2.2.2.2.2.1, h.2.2.2.2.2.2.2.2.2.2.1, h.2.2.2.2.2.2.2.2.2.2.2⟩

private theorem snm_writeRegSize {s₁ s₂ : State} (h : SameNonMem s₁ s₂) (sz : OpSize) (r : Reg64) (v : BitVec 64) :
    SameNonMem (s₁.writeRegSize sz r v) (s₂.writeRegSize sz r v) := by
  cases sz with
  | B8 => exact snm_writeReg8 h (Reg8.lowOfReg64 r) _
  | W16 => exact snm_writeReg16 h r _
  | D32 => exact snm_writeReg32 h r _
  | Q64 => exact snm_writeReg64 h r _

private theorem sameNonMem_ite {c : Prop} [Decidable c] {s : State} {m₂ : Memory} {msg : String}
    {r₁ r₂ : EvalResult LinuxOsState LinuxVmMeta}
    (h : ¬ c → SameResult r₁ r₂) :
    SameResult (if c then EvalResult.fault s msg else r₁)
      (if c then EvalResult.fault (s.setMem m₂) msg else r₂) := by
  by_cases hc : c
  · simp only [hc, ↓reduceIte]; exact ⟨sameNonMem_self_setMem _ _, rfl, rfl⟩
  · simp only [hc, ↓reduceIte]; exact h hc

/-! ## 4. Primitive Memory Read-Footprint Lemmas -/

/-- Two memories with `SameMemPerms` have identical `allPerm`. -/
public theorem allPerm_eq_of_samePerms {m₁ m₂ : Memory} (hp : SameMemPerms m₁ m₂)
    (p : Option AsmCore.Perm → Bool) (addr : BitVec 64) (n : Nat) :
    m₁.allPerm p addr n = m₂.allPerm p addr n :=
  allPerm_eq_of_perm_eq hp.1 p addr n

/-- Two memories with `SameMemPerms` have identical `allMetaReadable`. -/
theorem allMetaReadable_eq_of_samePerms {m₁ m₂ : Memory} (hp : SameMemPerms m₁ m₂)
    (addr : BitVec 64) (n : Nat) :
    m₁.allMetaReadable addr n = m₂.allMetaReadable addr n := by
  induction n generalizing addr with
  | zero => rfl
  | succ k ih => simp only [AsmCore.Mem.allMetaReadable, hp.2 addr, ih (addr + 1#64)]

/-- Two memories with `SameMemPerms` have identical `canRead`. -/
public theorem canRead_eq_of_samePerms {m₁ m₂ : Memory} (hp : SameMemPerms m₁ m₂)
    (addr : BitVec 64) (n : Nat) :
    m₁.canRead addr n = m₂.canRead addr n := by
  simp only [AsmCore.Mem.canRead, allPerm_eq_of_samePerms hp, allMetaReadable_eq_of_samePerms hp]

/-- Two memories with `SameMemPerms` have identical `canWrite`. -/
public theorem canWrite_eq_of_samePerms {m₁ m₂ : Memory} (hp : SameMemPerms m₁ m₂)
    (addr : BitVec 64) (n : Nat) :
    m₁.canWrite addr n = m₂.canWrite addr n := by
  simp only [AsmCore.Mem.canWrite, allPerm_eq_of_samePerms hp]

private theorem read16_eq_of_agree {m₁ m₂ : Memory} {ea : BitVec 64}
    (hag : ∀ a, InSpan ea 2 a → m₁.read8 a = m₂.read8 a) : m₁.read16 ea = m₂.read16 ea := by
  simp only [AsmCore.Mem.read16]
  rw [hag _ ⟨0, by omega, rfl⟩, hag _ ⟨1, by omega, rfl⟩]

private theorem read32_eq_of_agree {m₁ m₂ : Memory} {ea : BitVec 64}
    (hag : ∀ a, InSpan ea 4 a → m₁.read8 a = m₂.read8 a) : m₁.read32 ea = m₂.read32 ea := by
  simp only [AsmCore.Mem.read32]
  rw [hag _ ⟨0, by omega, rfl⟩, hag _ ⟨1, by omega, rfl⟩,
      hag _ ⟨2, by omega, rfl⟩, hag _ ⟨3, by omega, rfl⟩]

private theorem read64_eq_of_agree {m₁ m₂ : Memory} {ea : BitVec 64}
    (hag : ∀ a, InSpan ea 8 a → m₁.read8 a = m₂.read8 a) : m₁.read64 ea = m₂.read64 ea := by
  simp only [AsmCore.Mem.read64]
  rw [hag _ ⟨0, by omega, rfl⟩, hag _ ⟨1, by omega, rfl⟩,
      hag _ ⟨2, by omega, rfl⟩, hag _ ⟨3, by omega, rfl⟩,
      hag _ ⟨4, by omega, rfl⟩, hag _ ⟨5, by omega, rfl⟩,
      hag _ ⟨6, by omega, rfl⟩, hag _ ⟨7, by omega, rfl⟩]

public theorem read128_eq_of_agree {m₁ m₂ : Memory} {ea : BitVec 64}
    (hag : ∀ a, InSpan ea 16 a → m₁.read8 a = m₂.read8 a) : m₁.read128 ea = m₂.read128 ea := by
  simp only [AsmCore.Mem.read128]
  rw [read64_eq_of_agree (fun a ha => hag a (inSpan_mono (by omega) ha)),
      read64_eq_of_agree (fun a ha => hag a (inSpan_shift (off := 8) (by omega) ha))]

/-- `readOpSize` agrees on `m₁, m₂` with `SameMemPerms` whenever readable bytes agree. -/
public theorem readOpSize_eq_of_agree {m₁ m₂ : Memory} {sz : OpSize} {ea : BitVec 64}
    (hp : SameMemPerms m₁ m₂)
    (hag : m₁.canRead ea sz.bytes = true → ∀ a, InSpan ea sz.bytes a → m₁.read8 a = m₂.read8 a) :
    readOpSize m₁ sz ea = readOpSize m₂ sz ea := by
  dsimp only [readOpSize]
  rw [canRead_eq_of_samePerms hp]
  cases hr : m₂.canRead ea sz.bytes with
  | false => simp
  | true =>
    have hr1 : m₁.canRead ea sz.bytes = true := by rw [canRead_eq_of_samePerms hp]; exact hr
    have hbytes := hag hr1
    simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte, Option.some.injEq]
    cases sz with
    | B8 => have h0 := hbytes ea ⟨0, by decide, by simp⟩; simp [h0]
    | W16 => simp [read16_eq_of_agree hbytes]
    | D32 => simp [read32_eq_of_agree hbytes]
    | Q64 => exact read64_eq_of_agree hbytes

/-- `readMem128` agrees on `m₁, m₂` with `SameMemPerms` whenever aligned readable bytes agree. -/
theorem readMem128_eq_of_agree {m₁ m₂ : Memory} {ea : BitVec 64} {align16 : Bool}
    (hp : SameMemPerms m₁ m₂)
    (hag : (align16 && (ea &&& 15#64) != 0#64) = false → m₁.canRead ea 16 = true →
      ∀ a, InSpan ea 16 a → m₁.read8 a = m₂.read8 a) :
    readMem128 m₁ ea align16 = readMem128 m₂ ea align16 := by
  dsimp only [readMem128]
  cases ha : (align16 && (ea &&& 0xf#64) != 0#64) with
  | true => simp
  | false =>
    simp only [Bool.false_eq_true, ↓reduceIte]
    rw [canRead_eq_of_samePerms hp]
    cases hr : m₂.canRead ea 16 with
    | false => simp
    | true =>
      have hr1 : m₁.canRead ea 16 = true := by rw [canRead_eq_of_samePerms hp]; exact hr
      simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte, Except.ok.injEq]
      exact read128_eq_of_agree (hag ha hr1)

/-- `readRmOperand` agrees across `(s, s.setMem m₂)` when covered by `rmReadEff`. -/
public theorem readRmOperand_eq_of_agree {s : State} {m₂ : Memory} {sz : OpSize} {rm : RmOperand}
    {insnLen : Nat} (hp : SameMemPerms s.mem m₂)
    (hread : ∀ a, InReadFootprint (rmReadEff s insnLen sz.bytes rm) a → s.mem.read8 a = m₂.read8 a) :
    readRmOperand s sz rm insnLen = readRmOperand (s.setMem m₂) sz rm insnLen := by
  cases rm with
  | reg _ | reg8 _ => rfl
  | mem addr =>
    simp only [readRmOperand, setMem_mem]
    have hea : evalAddr (s.setMem m₂) addr insnLen = evalAddr s addr insnLen := rfl
    rw [hea]
    have hro := readOpSize_eq_of_agree (sz := sz) (ea := evalAddr s addr insnLen) hp (fun hcr a hsp =>
      hread a ⟨evalAddr s addr insnLen, sz.bytes, by simp [rmReadEff, memReadEff, hcr], hsp⟩)
    rw [hro]

/-- `readOperand` agrees across `(s, s.setMem m₂)` when covered by `opReadEff`. -/
public theorem readOperand_eq_of_agree {s : State} {m₂ : Memory} {sz : OpSize} {op : Operand}
    {insnLen : Nat} (hp : SameMemPerms s.mem m₂)
    (hread : ∀ a, InReadFootprint (opReadEff s insnLen sz.bytes op) a → s.mem.read8 a = m₂.read8 a) :
    readOperand s sz op insnLen = readOperand (s.setMem m₂) sz op insnLen := by
  cases op with
  | reg _ | reg8 _ | imm _ => rfl
  | mem addr =>
    simp only [readOperand, setMem_mem]
    have hea : evalAddr (s.setMem m₂) addr insnLen = evalAddr s addr insnLen := rfl
    rw [hea]
    have hro := readOpSize_eq_of_agree (sz := sz) (ea := evalAddr s addr insnLen) hp (fun hcr a hsp =>
      hread a ⟨evalAddr s addr insnLen, sz.bytes, by simp [opReadEff, memReadEff, hcr], hsp⟩)
    rw [hro]

/-- `readXmmRm128` agrees across `(s, s.setMem m₂)` when covered by `xmmReadEff`. -/
public theorem readXmmRm128_eq_of_agree {s : State} {m₂ : Memory} {op : XmmRm} {insnLen : Nat}
    {align16 : Bool} (hp : SameMemPerms s.mem m₂)
    (hread : ∀ a, InReadFootprint (xmmReadEff s insnLen 16 align16 op) a → s.mem.read8 a = m₂.read8 a) :
    readXmmRm128 s op insnLen align16 = readXmmRm128 (s.setMem m₂) op insnLen align16 := by
  cases op with
  | xmm _ => rfl
  | mem addr =>
    simp only [readXmmRm128, setMem_mem]
    have hea : evalAddr (s.setMem m₂) addr insnLen = evalAddr s addr insnLen := rfl
    rw [hea]
    exact readMem128_eq_of_agree hp (fun hnotMis hcr a hsp =>
      hread a ⟨evalAddr s addr insnLen, 16, by simp [xmmReadEff, memReadEff, hnotMis, hcr], hsp⟩)

/-- `readXmmRm64` agrees across `(s, s.setMem m₂)` when covered by `xmmReadEff ... 8 false`. -/
theorem readXmmRm64_eq_of_agree {s : State} {m₂ : Memory} {op : XmmRm} {insnLen : Nat}
    (hp : SameMemPerms s.mem m₂)
    (hread : ∀ a, InReadFootprint (xmmReadEff s insnLen 8 false op) a → s.mem.read8 a = m₂.read8 a) :
    readXmmRm64 s op insnLen = readXmmRm64 (s.setMem m₂) op insnLen := by
  cases op with
  | xmm _ => rfl
  | mem addr =>
    simp only [readXmmRm64, setMem_mem]
    have hea : evalAddr (s.setMem m₂) addr insnLen = evalAddr s addr insnLen := rfl
    rw [hea]
    have hro := readOpSize_eq_of_agree (sz := .Q64) (ea := evalAddr s addr insnLen) hp (fun hcr a hsp =>
      hread a ⟨evalAddr s addr insnLen, 8, by simp [xmmReadEff, memReadEff, hcr], hsp⟩)
    rw [hro]

/-- `readXmmRm32` agrees across `(s, s.setMem m₂)` when covered by `xmmReadEff ... 4 false`. -/
theorem readXmmRm32_eq_of_agree {s : State} {m₂ : Memory} {op : XmmRm} {insnLen : Nat}
    (hp : SameMemPerms s.mem m₂)
    (hread : ∀ a, InReadFootprint (xmmReadEff s insnLen 4 false op) a → s.mem.read8 a = m₂.read8 a) :
    readXmmRm32 s op insnLen = readXmmRm32 (s.setMem m₂) op insnLen := by
  cases op with
  | xmm _ => rfl
  | mem addr =>
    simp only [readXmmRm32, setMem_mem]
    have hea : evalAddr (s.setMem m₂) addr insnLen = evalAddr s addr insnLen := rfl
    rw [hea]
    have hro := readOpSize_eq_of_agree (sz := .D32) (ea := evalAddr s addr insnLen) hp (fun hcr a hsp =>
      hread a ⟨evalAddr s addr insnLen, 4, by simp [xmmReadEff, memReadEff, hcr], hsp⟩)
    rw [hro]

/-- `readXmmRm16` agrees across `(s, s.setMem m₂)` when covered by `xmmReadEff ... 2 false`. -/
theorem readXmmRm16_eq_of_agree {s : State} {m₂ : Memory} {op : XmmRm} {insnLen : Nat}
    (hp : SameMemPerms s.mem m₂)
    (hread : ∀ a, InReadFootprint (xmmReadEff s insnLen 2 false op) a → s.mem.read8 a = m₂.read8 a) :
    readXmmRm16 s op insnLen = readXmmRm16 (s.setMem m₂) op insnLen := by
  cases op with
  | xmm _ => rfl
  | mem addr =>
    simp only [readXmmRm16, setMem_mem]
    have hea : evalAddr (s.setMem m₂) addr insnLen = evalAddr s addr insnLen := rfl
    rw [hea]
    have hro := readOpSize_eq_of_agree (sz := .W16) (ea := evalAddr s addr insnLen) hp (fun hcr a hsp =>
      hread a ⟨evalAddr s addr insnLen, 2, by simp [xmmReadEff, memReadEff, hcr], hsp⟩)
    rw [hro]

/-- `readXmmRm8` agrees across `(s, s.setMem m₂)` when covered by `xmmReadEff ... 1 false`. -/
theorem readXmmRm8_eq_of_agree {s : State} {m₂ : Memory} {op : XmmRm} {insnLen : Nat}
    (hp : SameMemPerms s.mem m₂)
    (hread : ∀ a, InReadFootprint (xmmReadEff s insnLen 1 false op) a → s.mem.read8 a = m₂.read8 a) :
    readXmmRm8 s op insnLen = readXmmRm8 (s.setMem m₂) op insnLen := by
  cases op with
  | xmm _ => rfl
  | mem addr =>
    simp only [readXmmRm8, setMem_mem]
    have hea : evalAddr (s.setMem m₂) addr insnLen = evalAddr s addr insnLen := rfl
    rw [hea]
    have hro := readOpSize_eq_of_agree (sz := .B8) (ea := evalAddr s addr insnLen) hp (fun hcr a hsp =>
      hread a ⟨evalAddr s addr insnLen, 1, by simp [xmmReadEff, memReadEff, hcr], hsp⟩)
    rw [hro]

/-- `readMem256` agrees on `m₁, m₂` with `SameMemPerms` whenever aligned readable bytes agree. -/
theorem readMem256_eq_of_agree {m₁ m₂ : Memory} {ea : BitVec 64} {align32 : Bool}
    (hp : SameMemPerms m₁ m₂)
    (hag : (align32 && (ea &&& 31#64) != 0#64) = false → m₁.canRead ea 32 = true →
      ∀ a, InSpan ea 32 a → m₁.read8 a = m₂.read8 a) :
    readMem256 m₁ ea align32 = readMem256 m₂ ea align32 := by
  dsimp only [readMem256]
  cases ha : (align32 && (ea &&& 0x1f#64) != 0#64) with
  | true => simp
  | false =>
    simp only [Bool.false_eq_true, ↓reduceIte]
    rw [canRead_eq_of_samePerms hp]
    cases hr : m₂.canRead ea 32 with
    | false => simp
    | true =>
      have hr1 : m₁.canRead ea 32 = true := by rw [canRead_eq_of_samePerms hp]; exact hr
      simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte, Except.ok.injEq]
      have hbytes := hag ha hr1
      rw [read128_eq_of_agree (fun a hs => hbytes a (inSpan_mono (by omega) hs)),
          read128_eq_of_agree (fun a hs => hbytes a (inSpan_shift (off := 16) (by omega) hs))]

/-- `readXmmRm256` agrees across `(s, s.setMem m₂)` when covered by `vecReadEff ... .w256`. -/
theorem readXmmRm256_eq_of_agree {s : State} {m₂ : Memory} {op : XmmRm} {insnLen : Nat}
    {align32 : Bool} (hp : SameMemPerms s.mem m₂)
    (hread : ∀ a, InReadFootprint (vecReadEff s insnLen .w256 align32 op) a → s.mem.read8 a = m₂.read8 a) :
    readXmmRm256 s op insnLen align32 = readXmmRm256 (s.setMem m₂) op insnLen align32 := by
  cases op with
  | xmm _ => rfl
  | mem addr =>
    simp only [readXmmRm256, setMem_mem]
    have hea : evalAddr (s.setMem m₂) addr insnLen = evalAddr s addr insnLen := rfl
    rw [hea]
    exact readMem256_eq_of_agree hp (fun hnotMis hcr a hsp =>
      hread a ⟨evalAddr s addr insnLen, 32, by simp [vecReadEff, memReadEff, hnotMis, hcr], hsp⟩)

/-- `readXmmRm256` (unaligned) agrees across `(s, s.setMem m₂)` when covered by `xmmReadEff ... 32 false`. -/
theorem readXmmRm256_eq_of_xmm32_agree {s : State} {m₂ : Memory} {op : XmmRm} {insnLen : Nat}
    (hp : SameMemPerms s.mem m₂)
    (hread : ∀ a, InReadFootprint (xmmReadEff s insnLen 32 false op) a → s.mem.read8 a = m₂.read8 a) :
    readXmmRm256 s op insnLen false = readXmmRm256 (s.setMem m₂) op insnLen false := by
  cases op with
  | xmm _ => rfl
  | mem addr =>
    simp only [readXmmRm256, setMem_mem]
    have hea : evalAddr (s.setMem m₂) addr insnLen = evalAddr s addr insnLen := rfl
    rw [hea]
    exact readMem256_eq_of_agree hp (fun _ hcr a hsp =>
      hread a ⟨evalAddr s addr insnLen, 32, by simp [xmmReadEff, memReadEff, hcr], hsp⟩)

/-- `readVecRm` agrees across `(s, s.setMem m₂)` when covered by `vecReadEff`. -/
theorem readVecRm_eq_of_agree {s : State} {m₂ : Memory} {w : VexWidth} {align : Bool}
    {op : XmmRm} {insnLen : Nat} (hp : SameMemPerms s.mem m₂)
    (hread : ∀ a, InReadFootprint (vecReadEff s insnLen w align op) a → s.mem.read8 a = m₂.read8 a) :
    readVecRm s w.is256 align op insnLen = readVecRm (s.setMem m₂) w.is256 align op insnLen := by
  cases w with
  | w128 =>
    simp only [readVecRm, VexWidth.is256, Bool.false_eq_true, ↓reduceIte]
    have hr := readXmmRm128_eq_of_agree (s := s) (m₂ := m₂) (op := op) (insnLen := insnLen)
      (align16 := align) hp (fun a ha => by
        apply hread a
        cases op with
        | xmm _ => simp [xmmReadEff, InReadFootprint] at ha
        | mem addr => simpa [vecReadEff, xmmReadEff] using ha)
    rw [hr]
  | w256 =>
    simp only [readVecRm, VexWidth.is256, ↓reduceIte]
    exact readXmmRm256_eq_of_agree hp hread

private theorem writeMem128_sameNonMem {m₁ m₂ : Memory} {ea : BitVec 64} {v : BitVec 128}
    {align16 : Bool} (hp : SameMemPerms m₁ m₂) :
    (match writeMem128 m₁ ea v align16, writeMem128 m₂ ea v align16 with
     | .error e₁, .error e₂ => e₁ = e₂
     | .ok _, .ok _ => True
     | _, _ => False) := by
  dsimp only [writeMem128]; rw [canWrite_eq_of_samePerms hp]
  cases (align16 && (ea &&& 0xf#64) != 0#64) with
  | true => rfl
  | false =>
    simp only [Bool.false_eq_true, ↓reduceIte]
    cases m₂.canWrite ea 16 <;> simp

private theorem writeMem256_sameNonMem {m₁ m₂ : Memory} {ea : BitVec 64} {v : BitVec 256}
    {align32 : Bool} (hp : SameMemPerms m₁ m₂) :
    (match writeMem256 m₁ ea v align32, writeMem256 m₂ ea v align32 with
     | .error e₁, .error e₂ => e₁ = e₂
     | .ok _, .ok _ => True
     | _, _ => False) := by
  dsimp only [writeMem256]; rw [canWrite_eq_of_samePerms hp]
  cases (align32 && (ea &&& 0x1f#64) != 0#64) with
  | true => rfl
  | false =>
    simp only [Bool.false_eq_true, ↓reduceIte]
    cases m₂.canWrite ea 32 <;> simp

/-- `readMem512` agrees on `m₁, m₂` with `SameMemPerms` whenever aligned readable bytes agree. -/
theorem readMem512_eq_of_agree {m₁ m₂ : Memory} {ea : BitVec 64} {align64 : Bool}
    (hp : SameMemPerms m₁ m₂)
    (hag : (align64 && (ea &&& 63#64) != 0#64) = false → m₁.canRead ea 64 = true →
      ∀ a, InSpan ea 64 a → m₁.read8 a = m₂.read8 a) :
    readMem512 m₁ ea align64 = readMem512 m₂ ea align64 := by
  dsimp only [readMem512]
  cases ha : (align64 && (ea &&& 0x3f#64) != 0#64) with
  | true => simp
  | false =>
    simp only [Bool.false_eq_true, ↓reduceIte]
    rw [canRead_eq_of_samePerms hp]
    cases hr : m₂.canRead ea 64 with
    | false => simp
    | true =>
      have hr1 : m₁.canRead ea 64 = true := by rw [canRead_eq_of_samePerms hp]; exact hr
      simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte, Except.ok.injEq]
      have hbytes := hag ha hr1
      rw [read128_eq_of_agree (fun a hs => hbytes a (inSpan_mono (by omega) hs)),
          read128_eq_of_agree (fun a hs => hbytes a (inSpan_shift (off := 16) (by omega) hs)),
          read128_eq_of_agree (fun a hs => hbytes a (inSpan_shift (off := 32) (by omega) hs)),
          read128_eq_of_agree (fun a hs => hbytes a (inSpan_shift (off := 48) (by omega) hs))]

/-- `readMemContig512` agrees on `m₁, m₂` with `SameMemPerms` whenever readable bytes agree. -/
theorem readMemContig512_eq_of_agree {m₁ m₂ : Memory} {ea : BitVec 64} {nBytes : Nat}
    (hp : SameMemPerms m₁ m₂)
    (hag : m₁.canRead ea nBytes = true → ∀ a, InSpan ea nBytes a → m₁.read8 a = m₂.read8 a) :
    readMemContig512 m₁ ea nBytes = readMemContig512 m₂ ea nBytes := by
  dsimp only [readMemContig512]
  split
  · rw [readOpSize_eq_of_agree (sz := .B8) hp hag]
  · rw [readOpSize_eq_of_agree (sz := .W16) hp hag]
  · rw [readOpSize_eq_of_agree (sz := .D32) hp hag]
  · rw [readOpSize_eq_of_agree (sz := .Q64) hp hag]
  · rw [readMem128_eq_of_agree (align16 := false) hp (fun _ => hag)]
  · rw [readMem256_eq_of_agree (align32 := false) hp (fun _ => hag)]
  · rw [readMem512_eq_of_agree (align64 := false) hp (fun _ => hag)]
  · rfl

/-- `evexReadFullMem` agrees across `(s, s.setMem m₂)` when covered by `evexFullReadEff`. -/
theorem evexReadFullMem_eq_of_agree {s : State} {m₂ : Memory} {w : VecWidth} {elem : SseElemSize}
    {mask : EvexMask} {fs reqAl : Bool} {src : ZmmRm} {insnLen : Nat}
    (hp : SameMemPerms s.mem m₂)
    (hread : ∀ a, InReadFootprint (evexFullReadEff s insnLen w elem mask fs reqAl src) a →
      s.mem.read8 a = m₂.read8 a) :
    evexReadFullMem w elem mask fs reqAl src insnLen s =
      evexReadFullMem w elem mask fs reqAl src insnLen (s.setMem m₂) := by
  cases src with
  | reg r => dsimp only [evexReadFullMem]; simp
  | mem addr =>
    dsimp only [evexReadFullMem]
    dsimp only [evexFullReadEff] at hread
    simp only [setMem_evalAddr, setMem_evexAnyActiveMask, setMem_mem, setMem_readKMask] at hread ⊢
    by_cases ha : (reqAl && (evalAddr s addr insnLen &&& w.alignMask) != 0#64) = true
    · simp [ha]
    · have haF := Bool.eq_false_iff.mpr ha
      simp only [haF, Bool.false_eq_true, ↓reduceIte] at hread ⊢
      by_cases hb : mask.broadcast = true
      · simp only [hb, ↓reduceIte] at hread ⊢
        by_cases hfs : (fs && !evexAnyActiveMask s mask (w.bytes / elem.bytes)) = true
        · simp [hfs]
        · have hfsF := Bool.eq_false_iff.mpr hfs
          simp only [hfsF, Bool.false_eq_true, ↓reduceIte] at hread ⊢
          have hro := readOpSize_eq_of_agree (m₁ := s.mem) (m₂ := m₂) (sz := elem.toOpSize)
            (ea := evalAddr s addr insnLen) hp (fun hcr a hsp => by
              simp only [sseElemSize_toOpSize_bytes] at hcr hsp
              exact hread a ⟨evalAddr s addr insnLen, elem.bytes, by simp [memReadEff, hcr], hsp⟩)
          rw [hro]
      · have hbF := Bool.eq_false_iff.mpr hb
        simp only [hbF, Bool.false_eq_true, ↓reduceIte] at hread ⊢
        by_cases hu : (!fs || mask.mask == .k0) = true
        · simp only [hu, ↓reduceIte] at hread ⊢
          exact readMemContig512_eq_of_agree hp (fun hcr a hsp =>
            hread a ⟨evalAddr s addr insnLen, w.bytes, by simp [memReadEff, hcr], hsp⟩)
        · have huF := Bool.eq_false_iff.mpr hu
          simp only [huF, Bool.false_eq_true, ↓reduceIte] at hread ⊢
          by_cases hact : evexAnyActiveMask s mask (w.bytes / elem.bytes) = true
          · simp only [hact, Bool.not_true, Bool.false_eq_true, ↓reduceIte] at hread
            have hgo : ∀ (k i : Nat) (acc : BitVec 512),
                w.bytes / elem.bytes - i = k →
                (∀ a, InReadFootprint
                  (evexFullReadEff.go s elem (evalAddr s addr insnLen) (w.bytes / elem.bytes)
                    (s.readKMask mask.mask) i) a → s.mem.read8 a = m₂.read8 a) →
                evexReadFullMem.go elem s (evalAddr s addr insnLen) (w.bytes / elem.bytes)
                  elem.bits (s.readKMask mask.mask) i acc =
                evexReadFullMem.go elem (s.setMem m₂) (evalAddr s addr insnLen) (w.bytes / elem.bytes)
                  elem.bits (s.readKMask mask.mask) i acc := by
              intro k
              induction k with
              | zero =>
                intro i acc hk _
                have hge : ¬ (i < w.bytes / elem.bytes) := by omega
                conv => lhs; rw [evexReadFullMem.go.eq_def]
                conv => rhs; rw [evexReadFullMem.go.eq_def]
                simp [hge]
              | succ k ih =>
                intro i acc hk hgi
                have hlt : i < w.bytes / elem.bytes := by omega
                conv => lhs; rw [evexReadFullMem.go.eq_def]
                conv => rhs; rw [evexReadFullMem.go.eq_def]
                rw [evexFullReadEff.go.eq_def] at hgi
                simp only [hlt, ↓reduceDIte, setMem_mem] at hgi ⊢
                by_cases hm : (s.readKMask mask.mask).getLsbD i = true
                · simp only [hm, ↓reduceIte] at hgi ⊢
                  have hro := readOpSize_eq_of_agree (m₁ := s.mem) (m₂ := m₂) (sz := elem.toOpSize)
                    (ea := evalAddr s addr insnLen + BitVec.ofNat 64 (i * elem.bytes)) hp (fun hcr a hsp => by
                      simp only [sseElemSize_toOpSize_bytes] at hcr hsp
                      exact hgi a ⟨evalAddr s addr insnLen + BitVec.ofNat 64 (i * elem.bytes),
                        elem.bytes, by simp [hcr], hsp⟩)
                  rw [← hro]
                  cases hr : readOpSize s.mem elem.toOpSize
                      (evalAddr s addr insnLen + BitVec.ofNat 64 (i * elem.bytes)) with
                  | none => rfl
                  | some v =>
                    have hcr : s.mem.canRead (evalAddr s addr insnLen + BitVec.ofNat 64 (i * elem.bytes))
                        elem.bytes = true := by
                      simpa only [sseElemSize_toOpSize_bytes] using readOpSize_some_canRead hr
                    simp only [hcr, ↓reduceIte] at hgi
                    exact ih (i + 1) _ (by omega) (fun a ha => hgi a (inReadFootprint_cons ha))
                · have hmF := Bool.eq_false_iff.mpr hm
                  simp only [hmF, Bool.false_eq_true, ↓reduceIte] at hgi ⊢
                  exact ih (i + 1) acc (by omega) hgi
            exact hgo (w.bytes / elem.bytes) 0 0#512 (Nat.sub_zero _) hread
          · have hactF := Bool.eq_false_iff.mpr hact
            have hk0F : (mask.mask == .k0) = false := by
              cases hk : (mask.mask == .k0) <;> simp_all
            have hzero : ∀ j, j < w.bytes / elem.bytes → (s.readKMask mask.mask).getLsbD j = false := by
              unfold evexAnyActiveMask at hactF
              simp only [hk0F, Bool.false_eq_true, ↓reduceIte, List.any_eq_false, List.mem_range] at hactF
              intro j hj; have h := hactF j hj
              cases hbit : (s.readKMask mask.mask).getLsbD j <;> simp_all
            have hnoop : ∀ (k i : Nat) (acc : BitVec 512), w.bytes / elem.bytes - i = k →
                evexReadFullMem.go elem s (evalAddr s addr insnLen) (w.bytes / elem.bytes)
                  elem.bits (s.readKMask mask.mask) i acc =
                evexReadFullMem.go elem (s.setMem m₂) (evalAddr s addr insnLen) (w.bytes / elem.bytes)
                  elem.bits (s.readKMask mask.mask) i acc := by
              intro k; induction k with
              | zero =>
                intro i acc hk; have hge : ¬ (i < w.bytes / elem.bytes) := by omega
                conv => lhs; rw [evexReadFullMem.go.eq_def]
                conv => rhs; rw [evexReadFullMem.go.eq_def]
                simp [hge]
              | succ k ih =>
                intro i acc hk; have hlt : i < w.bytes / elem.bytes := by omega
                conv => lhs; rw [evexReadFullMem.go.eq_def]
                conv => rhs; rw [evexReadFullMem.go.eq_def]
                simp only [hlt, ↓reduceDIte, hzero i hlt, Bool.false_eq_true, ↓reduceIte]
                exact ih (i + 1) acc (by omega)
            exact hnoop (w.bytes / elem.bytes) 0 0#512 (Nat.sub_zero _)

/-- `evexReadPartialMem` agrees across `(s, s.setMem m₂)` when covered by `evexPartialReadEff`. -/
public theorem evexReadPartialMem_eq_of_agree {s : State} {m₂ : Memory} {nBytes : Nat}
    {srcElem : SseElemSize} {mask : EvexMask} {fs : Bool} {src : ZmmRm} {insnLen : Nat}
    (hp : SameMemPerms s.mem m₂)
    (hread : ∀ a, InReadFootprint (evexPartialReadEff s insnLen nBytes srcElem mask fs src) a →
      s.mem.read8 a = m₂.read8 a) :
    evexReadPartialMem nBytes srcElem mask fs src insnLen s =
      evexReadPartialMem nBytes srcElem mask fs src insnLen (s.setMem m₂) := by
  cases src with
  | reg r => dsimp only [evexReadPartialMem]; simp
  | mem addr =>
    dsimp only [evexReadPartialMem]
    dsimp only [evexPartialReadEff] at hread
    simp only [setMem_evalAddr, setMem_mem, setMem_readKMask] at hread ⊢
    by_cases hu : (!fs || mask.mask == .k0) = true
    · simp only [hu, ↓reduceIte] at hread ⊢
      exact readMemContig512_eq_of_agree hp (fun hcr a hsp =>
        hread a ⟨evalAddr s addr insnLen, nBytes, by simp [memReadEff, hcr], hsp⟩)
    · have huF := Bool.eq_false_iff.mpr hu
      simp only [huF, Bool.false_eq_true, ↓reduceIte] at hread ⊢
      by_cases hact : evexAnyActiveMask s mask (nBytes / srcElem.bytes) = true
      · simp only [hact, Bool.not_true, Bool.false_eq_true, ↓reduceIte] at hread
        have hgo : ∀ (k i : Nat) (acc : BitVec 512),
            nBytes / srcElem.bytes - i = k →
            (∀ a, InReadFootprint
              (evexPartialReadEff.go s srcElem (evalAddr s addr insnLen) (nBytes / srcElem.bytes)
                (s.readKMask mask.mask) i) a → s.mem.read8 a = m₂.read8 a) →
            evexReadPartialMem.go srcElem s (evalAddr s addr insnLen) (nBytes / srcElem.bytes)
              srcElem.bits (s.readKMask mask.mask) i acc =
            evexReadPartialMem.go srcElem (s.setMem m₂) (evalAddr s addr insnLen) (nBytes / srcElem.bytes)
              srcElem.bits (s.readKMask mask.mask) i acc := by
          intro k
          induction k with
          | zero =>
            intro i acc hk _
            have hge : ¬ (i < nBytes / srcElem.bytes) := by omega
            conv => lhs; rw [evexReadPartialMem.go.eq_def]
            conv => rhs; rw [evexReadPartialMem.go.eq_def]
            simp [hge]
          | succ k ih =>
            intro i acc hk hgi
            have hlt : i < nBytes / srcElem.bytes := by omega
            conv => lhs; rw [evexReadPartialMem.go.eq_def]
            conv => rhs; rw [evexReadPartialMem.go.eq_def]
            rw [evexPartialReadEff.go.eq_def] at hgi
            simp only [hlt, ↓reduceDIte, setMem_mem] at hgi ⊢
            by_cases hm : (s.readKMask mask.mask).getLsbD i = true
            · simp only [hm, ↓reduceIte] at hgi ⊢
              have hro := readOpSize_eq_of_agree (m₁ := s.mem) (m₂ := m₂) (sz := srcElem.toOpSize)
                (ea := evalAddr s addr insnLen + BitVec.ofNat 64 (i * srcElem.bytes)) hp (fun hcr a hsp => by
                  simp only [sseElemSize_toOpSize_bytes] at hcr hsp
                  exact hgi a ⟨evalAddr s addr insnLen + BitVec.ofNat 64 (i * srcElem.bytes),
                    srcElem.bytes, by simp [hcr], hsp⟩)
              rw [← hro]
              cases hr : readOpSize s.mem srcElem.toOpSize
                  (evalAddr s addr insnLen + BitVec.ofNat 64 (i * srcElem.bytes)) with
              | none => rfl
              | some v =>
                have hcr : s.mem.canRead (evalAddr s addr insnLen + BitVec.ofNat 64 (i * srcElem.bytes))
                    srcElem.bytes = true := by
                  simpa only [sseElemSize_toOpSize_bytes] using readOpSize_some_canRead hr
                simp only [hcr, ↓reduceIte] at hgi
                exact ih (i + 1) _ (by omega) (fun a ha => hgi a (inReadFootprint_cons ha))
            · have hmF := Bool.eq_false_iff.mpr hm
              simp only [hmF, Bool.false_eq_true, ↓reduceIte] at hgi ⊢
              exact ih (i + 1) acc (by omega) hgi
        exact hgo (nBytes / srcElem.bytes) 0 0#512 (Nat.sub_zero _) hread
      · have hactF := Bool.eq_false_iff.mpr hact
        have hk0F : (mask.mask == .k0) = false := by
          cases hk : (mask.mask == .k0) <;> simp_all
        have hzero : ∀ j, j < nBytes / srcElem.bytes → (s.readKMask mask.mask).getLsbD j = false := by
          unfold evexAnyActiveMask at hactF
          simp only [hk0F, Bool.false_eq_true, ↓reduceIte, List.any_eq_false, List.mem_range] at hactF
          intro j hj; have h := hactF j hj
          cases hbit : (s.readKMask mask.mask).getLsbD j <;> simp_all
        have hnoop : ∀ (k i : Nat) (acc : BitVec 512), nBytes / srcElem.bytes - i = k →
            evexReadPartialMem.go srcElem s (evalAddr s addr insnLen) (nBytes / srcElem.bytes)
              srcElem.bits (s.readKMask mask.mask) i acc =
            evexReadPartialMem.go srcElem (s.setMem m₂) (evalAddr s addr insnLen) (nBytes / srcElem.bytes)
              srcElem.bits (s.readKMask mask.mask) i acc := by
          intro k; induction k with
          | zero =>
            intro i acc hk; have hge : ¬ (i < nBytes / srcElem.bytes) := by omega
            conv => lhs; rw [evexReadPartialMem.go.eq_def]
            conv => rhs; rw [evexReadPartialMem.go.eq_def]
            simp [hge]
          | succ k ih =>
            intro i acc hk; have hlt : i < nBytes / srcElem.bytes := by omega
            conv => lhs; rw [evexReadPartialMem.go.eq_def]
            conv => rhs; rw [evexReadPartialMem.go.eq_def]
            simp only [hlt, ↓reduceDIte, hzero i hlt, Bool.false_eq_true, ↓reduceIte]
            exact ih (i + 1) acc (by omega)
        exact hnoop (nBytes / srcElem.bytes) 0 0#512 (Nat.sub_zero _)

private theorem evexBroadcast_anyCopyActive_eq (nChunkElems nCopies : Nat) (kVal : BitVec 64)
    (i : Nat) : ∀ (k r : Nat), nCopies - r = k →
    evexReadBroadcastMem.anyCopyActive nChunkElems nCopies kVal i r =
    evexBroadcastReadEff.anyCopyActive nChunkElems nCopies kVal i r := by
  intro k
  induction k with
  | zero =>
    intro r hr
    have hge : ¬ (r < nCopies) := by omega
    rw [evexReadBroadcastMem.anyCopyActive.eq_def, evexBroadcastReadEff.anyCopyActive.eq_def]
    simp [hge]
  | succ k ih =>
    intro r hr
    have hlt : r < nCopies := by omega
    rw [evexReadBroadcastMem.anyCopyActive.eq_def, evexBroadcastReadEff.anyCopyActive.eq_def]
    simp only [hlt, ↓reduceDIte]
    split
    · rfl
    · exact ih (r + 1) (by omega)

/-- `evexReadBroadcastMem` agrees across `(s, s.setMem m₂)` when covered by `evexBroadcastReadEff`. -/
public theorem evexReadBroadcastMem_eq_of_agree {s : State} {m₂ : Memory} {totalBytes chunkBytes : Nat}
    {elem : SseElemSize} {mask : EvexMask} {src : ZmmRm} {insnLen : Nat}
    (hp : SameMemPerms s.mem m₂)
    (hread : ∀ a, InReadFootprint (evexBroadcastReadEff s insnLen totalBytes chunkBytes elem mask src) a →
      s.mem.read8 a = m₂.read8 a) :
    evexReadBroadcastMem totalBytes chunkBytes elem mask src insnLen s =
      evexReadBroadcastMem totalBytes chunkBytes elem mask src insnLen (s.setMem m₂) := by
  cases src with
  | reg r => dsimp only [evexReadBroadcastMem]; simp
  | mem addr =>
    dsimp only [evexReadBroadcastMem]
    dsimp only [evexBroadcastReadEff] at hread
    simp only [setMem_evalAddr, setMem_mem, setMem_readKMask] at hread ⊢
    by_cases hu : (mask.mask == .k0) = true
    · simp only [hu, ↓reduceIte] at hread ⊢
      exact readMemContig512_eq_of_agree hp (fun hcr a hsp =>
        hread a ⟨evalAddr s addr insnLen, chunkBytes, by simp [memReadEff, hcr], hsp⟩)
    · have huF := Bool.eq_false_iff.mpr hu
      simp only [huF, Bool.false_eq_true, ↓reduceIte] at hread ⊢
      by_cases hact : evexAnyActiveMask s mask ((totalBytes / chunkBytes) * (chunkBytes / elem.bytes)) = true
      · simp only [hact, Bool.not_true, Bool.false_eq_true, ↓reduceIte] at hread
        have hgo : ∀ (k i : Nat) (acc : BitVec 512),
            chunkBytes / elem.bytes - i = k →
            (∀ a, InReadFootprint
              (evexBroadcastReadEff.go s elem (evalAddr s addr insnLen) (chunkBytes / elem.bytes)
                (totalBytes / chunkBytes) (s.readKMask mask.mask) i) a → s.mem.read8 a = m₂.read8 a) →
            evexReadBroadcastMem.go elem s (evalAddr s addr insnLen) (chunkBytes / elem.bytes)
              (totalBytes / chunkBytes) elem.bits (s.readKMask mask.mask) i acc =
            evexReadBroadcastMem.go elem (s.setMem m₂) (evalAddr s addr insnLen) (chunkBytes / elem.bytes)
              (totalBytes / chunkBytes) elem.bits (s.readKMask mask.mask) i acc := by
          intro k
          induction k with
          | zero =>
            intro i acc hk _
            have hge : ¬ (i < chunkBytes / elem.bytes) := by omega
            conv => lhs; rw [evexReadBroadcastMem.go.eq_def]
            conv => rhs; rw [evexReadBroadcastMem.go.eq_def]
            simp [hge]
          | succ k ih =>
            intro i acc hk hgi
            have hlt : i < chunkBytes / elem.bytes := by omega
            conv => lhs; rw [evexReadBroadcastMem.go.eq_def]
            conv => rhs; rw [evexReadBroadcastMem.go.eq_def]
            rw [evexBroadcastReadEff.go.eq_def] at hgi
            simp only [hlt, ↓reduceDIte, setMem_mem] at hgi ⊢
            have hany := evexBroadcast_anyCopyActive_eq (chunkBytes / elem.bytes) (totalBytes / chunkBytes)
              (s.readKMask mask.mask) i (totalBytes / chunkBytes) 0 (Nat.sub_zero _)
            rw [hany]
            by_cases hm : evexBroadcastReadEff.anyCopyActive (chunkBytes / elem.bytes) (totalBytes / chunkBytes)
                (s.readKMask mask.mask) i 0 = true
            · simp only [hm, ↓reduceIte] at hgi ⊢
              have hro := readOpSize_eq_of_agree (m₁ := s.mem) (m₂ := m₂) (sz := elem.toOpSize)
                (ea := evalAddr s addr insnLen + BitVec.ofNat 64 (i * elem.bytes)) hp (fun hcr a hsp => by
                  simp only [sseElemSize_toOpSize_bytes] at hcr hsp
                  exact hgi a ⟨evalAddr s addr insnLen + BitVec.ofNat 64 (i * elem.bytes),
                    elem.bytes, by simp [hcr], hsp⟩)
              rw [← hro]
              cases hr : readOpSize s.mem elem.toOpSize
                  (evalAddr s addr insnLen + BitVec.ofNat 64 (i * elem.bytes)) with
              | none => rfl
              | some v =>
                have hcr : s.mem.canRead (evalAddr s addr insnLen + BitVec.ofNat 64 (i * elem.bytes))
                    elem.bytes = true := by
                  simpa only [sseElemSize_toOpSize_bytes] using readOpSize_some_canRead hr
                simp only [hcr, ↓reduceIte] at hgi
                exact ih (i + 1) _ (by omega) (fun a ha => hgi a (inReadFootprint_cons ha))
            · have hmF := Bool.eq_false_iff.mpr hm
              simp only [hmF, Bool.false_eq_true, ↓reduceIte] at hgi ⊢
              exact ih (i + 1) acc (by omega) hgi
        exact hgo (chunkBytes / elem.bytes) 0 0#512 (Nat.sub_zero _) hread
      · have hactF := Bool.eq_false_iff.mpr hact
        have hzero : ∀ j, j < (totalBytes / chunkBytes) * (chunkBytes / elem.bytes) →
            (s.readKMask mask.mask).getLsbD j = false := by
          unfold evexAnyActiveMask at hactF
          simp only [huF, Bool.false_eq_true, ↓reduceIte, List.any_eq_false, List.mem_range] at hactF
          intro j hj; have h := hactF j hj
          cases hbit : (s.readKMask mask.mask).getLsbD j <;> simp_all
        have hanyFalse : ∀ i, i < chunkBytes / elem.bytes →
            ∀ (k r : Nat), totalBytes / chunkBytes - r = k →
            evexReadBroadcastMem.anyCopyActive (chunkBytes / elem.bytes) (totalBytes / chunkBytes)
              (s.readKMask mask.mask) i r = false := by
          intro i hi k; induction k with
          | zero =>
            intro r hr; have hge : ¬ (r < totalBytes / chunkBytes) := by omega
            rw [evexReadBroadcastMem.anyCopyActive.eq_def]; simp [hge]
          | succ k ih =>
            intro r hr; have hlt : r < totalBytes / chunkBytes := by omega
            rw [evexReadBroadcastMem.anyCopyActive.eq_def]; simp only [hlt, ↓reduceDIte]
            have hidx : r * (chunkBytes / elem.bytes) + i <
                (totalBytes / chunkBytes) * (chunkBytes / elem.bytes) := by
              have h1 : r * (chunkBytes / elem.bytes) + i < (r + 1) * (chunkBytes / elem.bytes) := by
                rw [Nat.add_mul, Nat.one_mul]; omega
              exact Nat.lt_of_lt_of_le h1 (Nat.mul_le_mul_right _ hlt)
            simp only [hzero _ hidx, Bool.false_eq_true, ↓reduceIte]
            exact ih (r + 1) (by omega)
        have hnoop : ∀ (k i : Nat) (acc : BitVec 512), chunkBytes / elem.bytes - i = k →
            evexReadBroadcastMem.go elem s (evalAddr s addr insnLen) (chunkBytes / elem.bytes)
              (totalBytes / chunkBytes) elem.bits (s.readKMask mask.mask) i acc =
            evexReadBroadcastMem.go elem (s.setMem m₂) (evalAddr s addr insnLen) (chunkBytes / elem.bytes)
              (totalBytes / chunkBytes) elem.bits (s.readKMask mask.mask) i acc := by
          intro k; induction k with
          | zero =>
            intro i acc hk; have hge : ¬ (i < chunkBytes / elem.bytes) := by omega
            conv => lhs; rw [evexReadBroadcastMem.go.eq_def]
            conv => rhs; rw [evexReadBroadcastMem.go.eq_def]
            simp [hge]
          | succ k ih =>
            intro i acc hk; have hlt : i < chunkBytes / elem.bytes := by omega
            conv => lhs; rw [evexReadBroadcastMem.go.eq_def]
            conv => rhs; rw [evexReadBroadcastMem.go.eq_def]
            simp only [hlt, ↓reduceDIte, hanyFalse i hlt (totalBytes / chunkBytes) 0 (Nat.sub_zero _),
              Bool.false_eq_true, ↓reduceIte]
            exact ih (i + 1) acc (by omega)
        exact hnoop (chunkBytes / elem.bytes) 0 0#512 (Nat.sub_zero _)

private theorem writeMem512_sameNonMem {m₁ m₂ : Memory} {ea : BitVec 64} {v : BitVec 512}
    {align64 : Bool} (hp : SameMemPerms m₁ m₂) :
    (match writeMem512 m₁ ea v align64, writeMem512 m₂ ea v align64 with
     | .error e₁, .error e₂ => e₁ = e₂
     | .ok _, .ok _ => True
     | _, _ => False) := by
  dsimp only [writeMem512]; rw [canWrite_eq_of_samePerms hp]
  cases (align64 && (ea &&& 0x3f#64) != 0#64) with
  | true => rfl
  | false =>
    simp only [Bool.false_eq_true, ↓reduceIte]
    cases m₂.canWrite ea 64 <;> simp

private theorem writeMemContig512_sameNonMem {m₁ m₂ : Memory} {ea : BitVec 64} {nBytes : Nat}
    {v : BitVec 512} (hp : SameMemPerms m₁ m₂) :
    (match writeMemContig512 m₁ ea nBytes v, writeMemContig512 m₂ ea nBytes v with
     | .error e₁, .error e₂ => e₁ = e₂
     | .ok _, .ok _ => True
     | _, _ => False) := by
  by_cases h16 : nBytes = 16
  · subst h16; exact writeMem128_sameNonMem hp
  · by_cases h32 : nBytes = 32
    · subst h32; exact writeMem256_sameNonMem hp
    · by_cases h64 : nBytes = 64
      · subst h64; exact writeMem512_sameNonMem hp
      · have hne (m : Memory) : writeMemContig512 m ea nBytes v =
            .error "#UD: invalid EVEX contiguous store width" := by
          dsimp only [writeMemContig512]
          split <;> first | exact absurd rfl h16 | exact absurd rfl h32 | exact absurd rfl h64 | rfl
        rw [hne m₁, hne m₂]

private theorem writeOpSize_none_of_canWrite_false {m : Memory} {sz : OpSize} {ea v : BitVec 64}
    (h : m.canWrite ea sz.bytes = false) : writeOpSize m sz ea v = none := by
  dsimp only [writeOpSize]; simp [h]

private theorem writeOpSize_canWrite_false_of_none {m : Memory} {sz : OpSize} {ea v : BitVec 64}
    (h : writeOpSize m sz ea v = none) : m.canWrite ea sz.bytes = false := by
  cases hc : m.canWrite ea sz.bytes with
  | false => rfl
  | true => exfalso; dsimp only [writeOpSize] at h; cases sz <;> simp [hc] at h

private theorem evexWriteMaskedMem_sameNonMem {s : State} {m₂ : Memory} {nBytes : Nat}
    {elem : SseElemSize} {mask : EvexMask} {reqAl : Bool} {alignMask : BitVec 64}
    {addr : MemAddr} {val : BitVec 512} {insnLen : Nat} (hp : SameMemPerms s.mem m₂) :
    (match evexWriteMaskedMem nBytes elem mask reqAl alignMask addr val insnLen s,
           evexWriteMaskedMem nBytes elem mask reqAl alignMask addr val insnLen (s.setMem m₂) with
     | .error e₁, .error e₂ => e₁ = e₂
     | .ok _, .ok _ => True
     | _, _ => False) := by
  dsimp only [evexWriteMaskedMem]
  simp only [setMem_evalAddr, setMem_mem, setMem_readKMask]
  by_cases ha : (reqAl && (evalAddr s addr insnLen &&& alignMask) != 0#64) = true
  · simp [ha]
  · have haF := Bool.eq_false_iff.mpr ha
    simp only [haF, Bool.false_eq_true, ↓reduceIte]
    by_cases hk0 : (mask.mask == .k0) = true
    · simp only [hk0, ↓reduceIte]; exact writeMemContig512_sameNonMem hp
    · have hk0F := Bool.eq_false_iff.mpr hk0
      simp only [hk0F, Bool.false_eq_true, ↓reduceIte]
      have hgo : ∀ (k i : Nat) (ma mb : Memory),
          nBytes / elem.bytes - i = k →
          (∀ p, ma.perm p = mb.perm p) →
          (match evexWriteMaskedMem.go elem val (evalAddr s addr insnLen) (nBytes / elem.bytes)
              elem.bits (s.readKMask mask.mask) i ma,
                 evexWriteMaskedMem.go elem val (evalAddr s addr insnLen) (nBytes / elem.bytes)
              elem.bits (s.readKMask mask.mask) i mb with
           | .error e₁, .error e₂ => e₁ = e₂
           | .ok _, .ok _ => True
           | _, _ => False) := by
        intro k
        induction k with
        | zero =>
          intro i ma mb hk _
          have hge : ¬ (i < nBytes / elem.bytes) := by omega
          rw [evexWriteMaskedMem.go.eq_def elem val (evalAddr s addr insnLen) (nBytes / elem.bytes)
                elem.bits (s.readKMask mask.mask) i ma,
              evexWriteMaskedMem.go.eq_def elem val (evalAddr s addr insnLen) (nBytes / elem.bytes)
                elem.bits (s.readKMask mask.mask) i mb]
          simp [hge]
        | succ k ih =>
          intro i ma mb hk hperm
          have hlt : i < nBytes / elem.bytes := by omega
          rw [evexWriteMaskedMem.go.eq_def elem val (evalAddr s addr insnLen) (nBytes / elem.bytes)
                elem.bits (s.readKMask mask.mask) i ma,
              evexWriteMaskedMem.go.eq_def elem val (evalAddr s addr insnLen) (nBytes / elem.bytes)
                elem.bits (s.readKMask mask.mask) i mb]
          simp only [hlt, ↓reduceDIte]
          by_cases hm : (s.readKMask mask.mask).getLsbD i = true
          · simp only [hm, ↓reduceIte]
            have hcwEq : ma.canWrite (evalAddr s addr insnLen + BitVec.ofNat 64 (i * elem.bytes))
                elem.toOpSize.bytes =
                mb.canWrite (evalAddr s addr insnLen + BitVec.ofNat 64 (i * elem.bytes))
                elem.toOpSize.bytes := by
              simp only [AsmCore.Mem.canWrite]; exact allPerm_eq_of_perm_eq hperm _ _ _
            cases hw1 : writeOpSize ma elem.toOpSize
                (evalAddr s addr insnLen + BitVec.ofNat 64 (i * elem.bytes))
                ((zmmLane val elem.bits i).zeroExtend 64) with
            | none =>
              have hcF2 : mb.canWrite (evalAddr s addr insnLen + BitVec.ofNat 64 (i * elem.bytes))
                  elem.toOpSize.bytes = false := hcwEq ▸ writeOpSize_canWrite_false_of_none hw1
              rw [writeOpSize_none_of_canWrite_false hcF2]
            | some ma' =>
              have hcT2 : mb.canWrite (evalAddr s addr insnLen + BitVec.ofNat 64 (i * elem.bytes))
                  elem.toOpSize.bytes = true := hcwEq ▸ writeOpSize_some_canWrite hw1
              cases hw2 : writeOpSize mb elem.toOpSize
                  (evalAddr s addr insnLen + BitVec.ofNat 64 (i * elem.bytes))
                  ((zmmLane val elem.bits i).zeroExtend 64) with
              | none =>
                exact absurd (writeOpSize_canWrite_false_of_none hw2) (by rw [hcT2]; decide)
              | some mb' =>
                exact ih (i + 1) ma' mb' (by omega) (fun p => by
                  rw [writeOpSize_perm hw1 p, writeOpSize_perm hw2 p, hperm p])
          · have hmF := Bool.eq_false_iff.mpr hm
            simp only [hmF, Bool.false_eq_true, ↓reduceIte]
            exact ih (i + 1) ma mb (by omega) hperm
      exact hgo (nBytes / elem.bytes) 0 s.mem m₂ (Nat.sub_zero _) hp.1

private theorem evexCompressExpand_readDense_eq_of_agree {s : State} {m₂ : Memory} {sz : SseElemSize}
    {va : BitVec 64} {cnt : Nat} (hp : SameMemPerms s.mem m₂)
    (hag : ∀ a, InSpan va (cnt * sz.bytes) a → s.mem.read8 a = m₂.read8 a) :
    ∀ (rem k : Nat) (acc : BitVec 512), cnt - k = rem →
      evalEvexCompressExpand.readDense sz s sz.bits cnt va k acc =
      evalEvexCompressExpand.readDense sz (s.setMem m₂) sz.bits cnt va k acc := by
  intro rem
  induction rem with
  | zero =>
    intro k acc hk
    have hge : ¬ (k < cnt) := by omega
    conv => lhs; rw [evalEvexCompressExpand.readDense.eq_def]
    conv => rhs; rw [evalEvexCompressExpand.readDense.eq_def]
    simp [hge]
  | succ rem ih =>
    intro k acc hk
    have hlt : k < cnt := by omega
    conv => lhs; rw [evalEvexCompressExpand.readDense.eq_def]
    conv => rhs; rw [evalEvexCompressExpand.readDense.eq_def]
    simp only [hlt, ↓reduceDIte, setMem_mem]
    have hro := readOpSize_eq_of_agree (m₁ := s.mem) (m₂ := m₂) (sz := sz.toOpSize)
      (ea := va + BitVec.ofNat 64 (k * sz.bytes)) hp (fun _ a hsp => by
        simp only [sseElemSize_toOpSize_bytes] at hsp
        have hle : k * sz.bytes + sz.bytes ≤ cnt * sz.bytes := by
          simpa [Nat.add_mul, Nat.one_mul] using Nat.mul_le_mul_right sz.bytes (by omega : k + 1 ≤ cnt)
        exact hag a (inSpan_shift hle hsp))
    rw [← hro]
    cases readOpSize s.mem sz.toOpSize (va + BitVec.ofNat 64 (k * sz.bytes)) with
    | none => rfl
    | some v => exact ih (k + 1) _ (by omega)

private theorem evalEvexCmpMask_build_setMem (kind : EvexCmpKind) (mask : EvexMask)
    (s : State) (m₂ : Memory) (v1 v2 : BitVec 512) (nLanes : Nat) :
    ∀ (rem i : Nat) (acc : BitVec 64), nLanes - i = rem →
      evalEvexCmpMask.build kind mask (s.setMem m₂) v2 v1 nLanes kind.elem.bits i acc =
      evalEvexCmpMask.build kind mask s v2 v1 nLanes kind.elem.bits i acc := by
  intro rem; induction rem with
  | zero =>
    intro i acc hrem; have hge : ¬ (i < nLanes) := by omega
    conv => lhs; rw [evalEvexCmpMask.build.eq_def]
    conv => rhs; rw [evalEvexCmpMask.build.eq_def]
    simp [hge]
  | succ rem ih =>
    intro i acc hrem; have hlt : i < nLanes := by omega
    conv => lhs; rw [evalEvexCmpMask.build.eq_def]
    conv => rhs; rw [evalEvexCmpMask.build.eq_def]
    simp only [hlt, ↓reduceDIte, setMem_evexMaskBit]
    exact ih (i + 1) _ (by omega)

private theorem evalEvexCompressExpand_gather_setMem (mask : EvexMask) (s : State) (m₂ : Memory)
    (nLanes eb : Nat) (srcVal : BitVec 512) :
    ∀ (rem j k : Nat) (acc : BitVec 512), nLanes - j = rem →
      evalEvexCompressExpand.gather mask (s.setMem m₂) nLanes eb srcVal j k acc =
      evalEvexCompressExpand.gather mask s nLanes eb srcVal j k acc := by
  intro rem; induction rem with
  | zero =>
    intro j k acc hrem; have hge : ¬ (j < nLanes) := by omega
    conv => lhs; rw [evalEvexCompressExpand.gather.eq_def]
    conv => rhs; rw [evalEvexCompressExpand.gather.eq_def]
    simp [hge]
  | succ rem ih =>
    intro j k acc hrem; have hlt : j < nLanes := by omega
    conv => lhs; rw [evalEvexCompressExpand.gather.eq_def]
    conv => rhs; rw [evalEvexCompressExpand.gather.eq_def]
    simp only [hlt, ↓reduceDIte, setMem_evexMaskBit]
    by_cases hm : evexMaskBit s mask j = true
    · simp only [hm, ↓reduceIte]; exact ih (j + 1) _ _ (by omega)
    · have hmF := Bool.eq_false_iff.mpr hm
      simp only [hmF, Bool.false_eq_true, ↓reduceIte]; exact ih (j + 1) _ _ (by omega)

private theorem evalEvexCompressExpand_scatter_setMem (mask : EvexMask) (s : State) (m₂ : Memory)
    (nLanes eb : Nat) (dense oldDst : BitVec 512) :
    ∀ (rem j k : Nat) (acc : BitVec 512), nLanes - j = rem →
      evalEvexCompressExpand.scatter mask (s.setMem m₂) nLanes eb dense oldDst j k acc =
      evalEvexCompressExpand.scatter mask s nLanes eb dense oldDst j k acc := by
  intro rem; induction rem with
  | zero =>
    intro j k acc hrem; have hge : ¬ (j < nLanes) := by omega
    conv => lhs; rw [evalEvexCompressExpand.scatter.eq_def]
    conv => rhs; rw [evalEvexCompressExpand.scatter.eq_def]
    simp [hge]
  | succ rem ih =>
    intro j k acc hrem; have hlt : j < nLanes := by omega
    conv => lhs; rw [evalEvexCompressExpand.scatter.eq_def]
    conv => rhs; rw [evalEvexCompressExpand.scatter.eq_def]
    simp only [hlt, ↓reduceDIte, setMem_evexMaskBit]
    by_cases hm : evexMaskBit s mask j = true
    · simp only [hm, ↓reduceIte]; exact ih (j + 1) _ _ (by omega)
    · have hmF := Bool.eq_false_iff.mpr hm
      simp only [hmF, Bool.false_eq_true, ↓reduceIte]; exact ih (j + 1) _ _ (by omega)

private theorem writeRmOperand_sameNonMem {s : State} {m₂ : Memory} {sz : OpSize} {rm : RmOperand}
    {v : BitVec 64} {insnLen : Nat} (hp : SameMemPerms s.mem m₂) :
    (match writeRmOperand s sz rm v insnLen, writeRmOperand (s.setMem m₂) sz rm v insnLen with
     | .error e₁, .error e₂ => e₁ = e₂
     | .ok s₁', .ok s₂' => SameNonMem s₁' s₂' ∧ (∀ a, s₁'.mem.perm a = s₂'.mem.perm a)
     | _, _ => False) := by
  cases rm with
  | reg r =>
    simp only [writeRmOperand]
    exact ⟨sameNonMem_writeRegSize_self_setMem s m₂ sz r v, fun a => by simp [hp.1]⟩
  | reg8 r =>
    simp only [writeRmOperand]
    exact ⟨⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩, fun a => by simp [hp.1]⟩
  | mem addr =>
    simp only [writeRmOperand, setMem_mem]
    have hea : evalAddr (s.setMem m₂) addr insnLen = evalAddr s addr insnLen := rfl
    rw [hea]
    dsimp only [writeOpSize]
    rw [canWrite_eq_of_samePerms hp]
    cases m₂.canWrite (evalAddr s addr insnLen) sz.bytes with
    | false => simp
    | true =>
      simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte]
      refine ⟨sameNonMem_setMem _ _ _, fun a => ?_⟩
      cases sz with
      | B8 => simp [write8_perm, hp.1]
      | W16 => simp [write16_perm, hp.1]
      | D32 => simp [write32_perm, hp.1]
      | Q64 => simp [write64_perm, hp.1]

private theorem writeRmOperand_sameNonMem_perm {s₁ s₂ : State} {sz : OpSize} {rm : RmOperand}
    {v : BitVec 64} {insnLen : Nat} (hnm : SameNonMem s₁ s₂)
    (hp : ∀ a, s₁.mem.perm a = s₂.mem.perm a) :
    (match writeRmOperand s₁ sz rm v insnLen, writeRmOperand s₂ sz rm v insnLen with
     | .error e₁, .error e₂ => e₁ = e₂
     | .ok s₁', .ok s₂' => SameNonMem s₁' s₂'
     | _, _ => False) := by
  have hs2 := eq_setMem_of_sameNonMem hnm
  generalize hm2 : s₂.mem = m₂ at hs2 hp
  subst hs2
  cases rm with
  | reg r => exact sameNonMem_writeRegSize_self_setMem s₁ m₂ sz r v
  | reg8 r => exact ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
  | mem addr =>
    simp only [writeRmOperand, setMem_mem]
    have hea : evalAddr (s₁.setMem m₂) addr insnLen = evalAddr s₁ addr insnLen := rfl
    rw [hea]
    dsimp only [writeOpSize]
    have hcw : s₁.mem.canWrite (evalAddr s₁ addr insnLen) sz.bytes =
        m₂.canWrite (evalAddr s₁ addr insnLen) sz.bytes := by
      simp only [AsmCore.Mem.canWrite]
      exact allPerm_eq_of_perm_eq hp _ _ _
    rw [hcw]
    cases m₂.canWrite (evalAddr s₁ addr insnLen) sz.bytes with
    | false => simp
    | true => simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte]; exact sameNonMem_setMem _ _ _

private theorem inReadFootprint_rmRmwEff_iff (s : State) (insnLen n : Nat) (rm : RmOperand)
    (a : BitVec 64) :
    InReadFootprint (rmRmwEff s insnLen n rm) a ↔
      InReadFootprint (rmReadEff s insnLen n rm) a := by
  cases rm with
  | reg _ | reg8 _ => simp [rmRmwEff, rmReadEff, InReadFootprint]
  | mem addr =>
    simp only [rmRmwEff, rmReadEff, memRmwEff, memReadEff]
    cases s.mem.canRead (evalAddr s addr insnLen) n with
    | false => simp [InReadFootprint]
    | true => cases s.mem.canWrite (evalAddr s addr insnLen) n <;> simp [InReadFootprint]

private theorem writeRmOperand_mem_eq_ite (s : State) (sz : OpSize) (addr : MemAddr)
    (v : BitVec 64) (insnLen : Nat) :
    writeRmOperand s sz (.mem addr) v insnLen =
      if s.mem.canWrite (evalAddr s addr insnLen) sz.bytes then
        .ok (s.setMem (match sz with
          | .B8 => s.mem.write8 (evalAddr s addr insnLen) (v.truncate 8)
          | .W16 => s.mem.write16 (evalAddr s addr insnLen) (v.truncate 16)
          | .D32 => s.mem.write32 (evalAddr s addr insnLen) (v.truncate 32)
          | .Q64 => s.mem.write64 (evalAddr s addr insnLen) v))
      else .error "#PF: unwritable memory" := by
  simp only [writeRmOperand, writeOpSize]
  cases s.mem.canWrite (evalAddr s addr insnLen) sz.bytes <;> rfl

local macro "close_writeOpSize" hp:ident : tactic =>
  `(tactic| (
    simp only [writeOpSize, setMem_mem, setMem_rflags, setMem_rip, setMem_regs, setMem_xmms,
      setMem_mxcsr, setMem_cpu, setMem_readReg64, setMem_readReg32, setMem_readReg16, setMem_readReg8,
      setMem_readRegSize, setMem_readXmm, setMem_evalAddr, setMem_readShiftCount,
      canWrite_eq_of_samePerms $hp]
    split
    · rename_i heq
      split at heq
      · rename_i hcw
        simp only [hcw, ↓reduceIte]
        dsimp only [SameNonMem, EvalResult.fault, EvalResult.pure, CpuState.fault,
          CpuState.setMem, CpuState.setRip, CpuState.setRFlags, CpuState.writeReg64]
        refine ⟨⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩,
          by first | rfl | trivial, by first | rfl | trivial⟩
      · cases heq
    · rename_i m1 heq
      split at heq
      · cases heq
      · rename_i hcw
        simp only [hcw, ↓reduceIte]
        dsimp only [SameNonMem, EvalResult.fault, EvalResult.pure, CpuState.fault,
          CpuState.setMem, CpuState.setRip, CpuState.setRFlags, CpuState.writeReg64]
        refine ⟨⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩,
          by first | rfl | trivial, by first | rfl | trivial⟩))

local macro "close_writeRm" hp:ident "," rm:term "," sz:term : tactic =>
  `(tactic| (
    try simp only [setMem_mem, setMem_rflags, setMem_rip, setMem_regs, setMem_xmms,
      setMem_mxcsr, setMem_readReg64, setMem_readReg32, setMem_readReg16, setMem_readReg8,
      setMem_readRegSize, setMem_readXmm, setMem_evalAddr, setMem_readShiftCount]
    cases $rm:term with
    | reg _ =>
      cases $sz:term <;>
        (dsimp only [writeRmOperand, SameNonMem, EvalResult.pure,
          CpuState.setMem, CpuState.setRip, CpuState.setRFlags,
          CpuState.writeRegSize, CpuState.writeReg64, CpuState.writeReg32,
          CpuState.writeReg16, CpuState.writeReg8]
         refine ⟨⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩,
           by first | rfl | trivial, by first | rfl | trivial⟩)
    | reg8 _ =>
      dsimp only [writeRmOperand, SameNonMem, EvalResult.pure,
        CpuState.setMem, CpuState.setRip, CpuState.setRFlags, CpuState.writeReg8]
      refine ⟨⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩,
        by first | rfl | trivial, by first | rfl | trivial⟩
    | mem _ =>
      simp only [writeRmOperand_mem_eq_ite, setMem_mem, setMem_evalAddr,
        canWrite_eq_of_samePerms $hp]
      split
      · rename_i heq
        split at heq
        · cases heq
        · rename_i hcw
          simp only [Except.error.injEq] at heq
          rw [← heq]
          simp only [hcw, ↓reduceIte]
          dsimp only [SameNonMem, EvalResult.fault, EvalResult.pure,
            CpuState.fault, CpuState.setMem, CpuState.setRip, CpuState.setRFlags]
          refine ⟨⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩,
            by first | rfl | trivial, by first | rfl | trivial⟩
      · rename_i s1 heq
        split at heq
        · rename_i hcw
          simp only [Except.ok.injEq] at heq
          rw [← heq]
          simp only [hcw, ↓reduceIte]
          dsimp only [SameNonMem, EvalResult.fault, EvalResult.pure,
            CpuState.fault, CpuState.setMem, CpuState.setRip, CpuState.setRFlags]
          refine ⟨⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩,
            by first | rfl | trivial, by first | rfl | trivial⟩
        · cases heq))

local macro "close_writeRm_const" hp:ident "," rm:term : tactic =>
  `(tactic| (
    try simp only [setMem_mem, setMem_rflags, setMem_rip, setMem_regs, setMem_xmms,
      setMem_mxcsr, setMem_readReg64, setMem_readReg32, setMem_readReg16, setMem_readReg8,
      setMem_readRegSize, setMem_readXmm, setMem_evalAddr, setMem_readShiftCount]
    cases $rm:term with
    | reg _ =>
      dsimp only [writeRmOperand, SameNonMem, EvalResult.pure,
        CpuState.setMem, CpuState.setRip, CpuState.setRFlags,
        CpuState.writeRegSize, CpuState.writeReg64, CpuState.writeReg32,
        CpuState.writeReg16, CpuState.writeReg8]
      refine ⟨⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩,
        by first | rfl | trivial, by first | rfl | trivial⟩
    | reg8 _ =>
      dsimp only [writeRmOperand, SameNonMem, EvalResult.pure,
        CpuState.setMem, CpuState.setRip, CpuState.setRFlags, CpuState.writeReg8]
      refine ⟨⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩,
        by first | rfl | trivial, by first | rfl | trivial⟩
    | mem _ =>
      simp only [writeRmOperand_mem_eq_ite, setMem_mem, setMem_evalAddr,
        canWrite_eq_of_samePerms $hp]
      split
      · rename_i heq
        split at heq
        · cases heq
        · rename_i hcw
          simp only [Except.error.injEq] at heq
          rw [← heq]
          simp only [hcw, ↓reduceIte]
          dsimp only [SameNonMem, EvalResult.fault, EvalResult.pure,
            CpuState.fault, CpuState.setMem, CpuState.setRip, CpuState.setRFlags]
          refine ⟨⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩,
            by first | rfl | trivial, by first | rfl | trivial⟩
      · rename_i s1 heq
        split at heq
        · rename_i hcw
          simp only [Except.ok.injEq] at heq
          rw [← heq]
          simp only [hcw, ↓reduceIte]
          dsimp only [SameNonMem, EvalResult.fault, EvalResult.pure,
            CpuState.fault, CpuState.setMem, CpuState.setRip, CpuState.setRFlags]
          refine ⟨⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩,
            by first | rfl | trivial, by first | rfl | trivial⟩
        · cases heq))

private theorem sameNonMem_ite_not {c : Bool} {s : State} {m₂ : Memory} {msg : String}
    {r₁ r₂ : EvalResult LinuxOsState LinuxVmMeta}
    (h : c = true → SameResult r₁ r₂) :
    SameResult (if !c then EvalResult.fault s msg else r₁) (if !c then EvalResult.fault (s.setMem m₂) msg else r₂) := by
  cases c with
  | false => exact ⟨sameNonMem_self_setMem _ _, rfl, rfl⟩
  | true => exact h rfl

local macro "split_mxcsr_nonmem" _s:ident : tactic =>
  `(tactic| (apply sameNonMem_ite_not; intro _))

private theorem sameResult_pure_setMem_setRip (s : State) (m₁ m₂ m₂' : Memory) (rip : BitVec 64) :
    SameResult (EvalResult.pure ((s.setMem m₁).setRip rip))
      (EvalResult.pure (((s.setMem m₂).setMem m₂').setRip rip)) :=
  ⟨⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩, rfl, rfl⟩

private theorem sameResult_pure_setMem_setMxcsr_setRip (s : State) (m₁ m₂ m₂' : Memory)
    (mx : BitVec 32) (rip : BitVec 64) :
    SameResult (EvalResult.pure (((s.setMem m₁).setMxcsr mx).setRip rip))
      (EvalResult.pure ((((s.setMem m₂).setMem m₂').setMxcsr mx).setRip rip)) :=
  ⟨⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩, rfl, rfl⟩

private theorem sameNonMem_writeVexXmm_mxcsr_rip (s : State) (m₂ : Memory) (r : XmmReg)
    (v : BitVec 128) (mx : BitVec 32) (rip : BitVec 64) :
    SameResult (EvalResult.pure (((s.writeVexXmm r v).setMxcsr mx).setRip rip)) (EvalResult.pure ((((s.setMem m₂).writeVexXmm r v).setMxcsr mx).setRip rip)) :=
  ⟨⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩, rfl, rfl⟩

private theorem sameNonMem_writeYmm_mxcsr_rip (s : State) (m₂ : Memory) (r : XmmReg)
    (v : BitVec 256) (mx : BitVec 32) (rip : BitVec 64) :
    SameResult (EvalResult.pure (((s.writeYmm r v).setMxcsr mx).setRip rip)) (EvalResult.pure ((((s.setMem m₂).writeYmm r v).setMxcsr mx).setRip rip)) :=
  ⟨⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩, rfl, rfl⟩

private theorem sameNonMem_writeVexWidth_mxcsr_rip (w : VexWidth) (s : State) (m₂ : Memory)
    (r : XmmReg) (v : BitVec 256) (mx : BitVec 32) (rip : BitVec 64) :
    SameResult (EvalResult.pure (((writeVexWidth w r v s).setMxcsr mx).setRip rip)) (EvalResult.pure (((writeVexWidth w r v (s.setMem m₂)).setMxcsr mx).setRip rip)) := by
  cases w <;> exact ⟨⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩, rfl, rfl⟩

private theorem sameNonMem_pure_writeVexWidth_rip (w : VexWidth) (s : State) (m₂ : Memory)
    (r : XmmReg) (v : BitVec 256) (rip : BitVec 64) :
    SameResult (EvalResult.pure ((writeVexWidth w r v s).setRip rip)) (EvalResult.pure ((writeVexWidth w r v (s.setMem m₂)).setRip rip)) := by
  cases w <;> exact ⟨⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩, rfl, rfl⟩

private theorem sameNonMem_pure_writeZmmWidth_rip (w : VecWidth) (s : State) (m₂ : Memory)
    (r : ZmmReg) (v : BitVec 512) (rip : BitVec 64) :
    SameResult (EvalResult.pure ((writeZmmWidth w r v s).setRip rip)) (EvalResult.pure ((writeZmmWidth w r v (s.setMem m₂)).setRip rip)) := by
  rw [writeZmmWidth_setMem]; exact ⟨sameNonMem_self_setMem _ _, rfl, rfl⟩

private theorem readRmOperand_error_samePerms {s : State} {m₂ : Memory} {sz : OpSize}
    {rm : RmOperand} {insnLen : Nat} {msg : String} (hp : SameMemPerms s.mem m₂)
    (h : readRmOperand s sz rm insnLen = .error msg) :
    readRmOperand (s.setMem m₂) sz rm insnLen = .error msg := by
  cases rm with
  | reg _ | reg8 _ => simp [readRmOperand] at h
  | mem a =>
    have hea : evalAddr (s.setMem m₂) a insnLen = evalAddr s a insnLen := rfl
    simp only [readRmOperand, readOpSize, setMem_mem, hea, ← canRead_eq_of_samePerms hp] at h ⊢
    cases hcr : s.mem.canRead (evalAddr s a insnLen) sz.bytes <;> simp_all

private theorem readOperand_error_samePerms {s : State} {m₂ : Memory} {sz : OpSize}
    {op : Operand} {insnLen : Nat} {msg : String} (hp : SameMemPerms s.mem m₂)
    (h : readOperand s sz op insnLen = .error msg) :
    readOperand (s.setMem m₂) sz op insnLen = .error msg := by
  cases op with
  | reg _ | reg8 _ | imm _ => simp [readOperand] at h
  | mem a =>
    have hea : evalAddr (s.setMem m₂) a insnLen = evalAddr s a insnLen := rfl
    simp only [readOperand, readOpSize, setMem_mem, hea, ← canRead_eq_of_samePerms hp] at h ⊢
    cases hcr : s.mem.canRead (evalAddr s a insnLen) sz.bytes <;> simp_all

private theorem readRmOperand_ok_samePerms {s : State} {m₂ : Memory} {sz : OpSize}
    {rm : RmOperand} {insnLen : Nat} {v : BitVec 64} (hp : SameMemPerms s.mem m₂)
    (h : readRmOperand s sz rm insnLen = .ok v) :
    ∃ v', readRmOperand (s.setMem m₂) sz rm insnLen = .ok v' := by
  cases rm with
  | reg _ | reg8 _ => exact ⟨_, rfl⟩
  | mem a =>
    have hcr : m₂.canRead (evalAddr s a insnLen) sz.bytes = true := by
      rw [← canRead_eq_of_samePerms hp]; exact readRmOperand_ok_canRead h a rfl
    have hea : evalAddr (s.setMem m₂) a insnLen = evalAddr s a insnLen := rfl
    simp only [readRmOperand, readOpSize, setMem_mem, hea, hcr, Bool.not_true, Bool.false_eq_true, ↓reduceIte]
    exact ⟨_, rfl⟩

private theorem instEffectsBase_alu_eq (s s' : State) (op : AluOp) (sz : OpSize)
    (dst : RmOperand) (src : Operand) (insnLen : Nat) :
    instEffectsBase s s' (.alu op sz dst src) insnLen =
      if op == .cmp then
        match dst with
        | .mem addr =>
          let ea := evalAddr s addr insnLen
          if s.mem.canRead ea sz.bytes then .memRead ea sz.bytes :: opReadEff s insnLen sz.bytes src else []
        | _ => opReadEff s insnLen sz.bytes src
      else
        match src with
        | .mem addr =>
          let ea := evalAddr s addr insnLen
          if s.mem.canRead ea sz.bytes then .memRead ea sz.bytes :: rmRmwEff s insnLen sz.bytes dst else []
        | _ => rmRmwEff s insnLen sz.bytes dst := by
  cases op <;> rfl

private theorem alu_operands_eq_of_agree {op : AluOp} {sz : OpSize} {dst : RmOperand}
    {src : Operand} {insnLen : Nat} {s : State} {m₂ : Memory} {va vb : BitVec 64}
    (hp : SameMemPerms s.mem m₂)
    (hd1 : readRmOperand s sz dst insnLen = .ok va)
    (hs1 : readOperand s sz src insnLen = .ok vb)
    (hread : ∀ a, InReadFootprint (instEffectsBase s (evalAlu op sz dst src insnLen s).state (.alu op sz dst src) insnLen) a →
      s.mem.read8 a = m₂.read8 a) :
    readRmOperand (s.setMem m₂) sz dst insnLen = .ok va ∧
    readOperand (s.setMem m₂) sz src insnLen = .ok vb := by
  have hread' : ∀ a, InReadFootprint (if op == .cmp then
        match dst with
        | .mem addr =>
          let ea := evalAddr s addr insnLen
          if s.mem.canRead ea sz.bytes then .memRead ea sz.bytes :: opReadEff s insnLen sz.bytes src else []
        | _ => opReadEff s insnLen sz.bytes src
      else
        match src with
        | .mem addr =>
          let ea := evalAddr s addr insnLen
          if s.mem.canRead ea sz.bytes then .memRead ea sz.bytes :: rmRmwEff s insnLen sz.bytes dst else []
        | _ => rmRmwEff s insnLen sz.bytes dst) a → s.mem.read8 a = m₂.read8 a := by
    intro a ha; apply hread a; rw [instEffectsBase_alu_eq]; exact ha
  have hdstR : readRmOperand s sz dst insnLen = readRmOperand (s.setMem m₂) sz dst insnLen := by
    apply readRmOperand_eq_of_agree hp
    intro a ha; apply hread' a
    cases hcmp : (op == .cmp)
    · simp only [Bool.false_eq_true, ↓reduceIte]
      have hrmw := (inReadFootprint_rmRmwEff_iff s insnLen sz.bytes dst a).mpr ha
      cases src with
      | reg _ | reg8 _ | imm _ => exact hrmw
      | mem srcAddr =>
        have hcr : s.mem.canRead (evalAddr s srcAddr insnLen) sz.bytes = true := readOperand_ok_canRead hs1 srcAddr rfl
        simp only [hcr, ↓reduceIte]
        exact inReadFootprint_cons hrmw
    · simp only [↓reduceIte]
      cases dst with
      | reg _ | reg8 _ => simp [rmReadEff, InReadFootprint] at ha
      | mem dstAddr =>
        have hcr : s.mem.canRead (evalAddr s dstAddr insnLen) sz.bytes = true := readRmOperand_ok_canRead hd1 dstAddr rfl
        rcases ha with ⟨ea, n, hmem, hsp⟩
        simp only [rmReadEff, memReadEff, hcr, ↓reduceIte, List.mem_singleton, AsmCore.Effect.memRead.injEq] at hmem
        rcases hmem with ⟨rfl, rfl⟩
        exact ⟨_, _, by simp only [hcr, ↓reduceIte, List.mem_cons, true_or], hsp⟩
  have hsrcR : readOperand s sz src insnLen = readOperand (s.setMem m₂) sz src insnLen := by
    apply readOperand_eq_of_agree hp
    intro a ha; apply hread' a
    cases hcmp : (op == .cmp)
    · simp only [Bool.false_eq_true, ↓reduceIte]
      cases src with
      | reg _ | reg8 _ | imm _ => simp [opReadEff, InReadFootprint] at ha
      | mem srcAddr =>
        have hcr : s.mem.canRead (evalAddr s srcAddr insnLen) sz.bytes = true := readOperand_ok_canRead hs1 srcAddr rfl
        rcases ha with ⟨ea, n, hmem, hsp⟩
        simp only [opReadEff, memReadEff, hcr, ↓reduceIte, List.mem_singleton, AsmCore.Effect.memRead.injEq] at hmem
        rcases hmem with ⟨rfl, rfl⟩
        exact ⟨_, _, by simp only [hcr, ↓reduceIte, List.mem_cons, true_or], hsp⟩
    · simp only [↓reduceIte]
      cases dst with
      | reg _ | reg8 _ => exact ha
      | mem dstAddr =>
        have hcr : s.mem.canRead (evalAddr s dstAddr insnLen) sz.bytes = true := readRmOperand_ok_canRead hd1 dstAddr rfl
        simp only [hcr, ↓reduceIte]
        exact inReadFootprint_cons ha
  exact ⟨hdstR.symm.trans hd1, hsrcR.symm.trans hs1⟩

private def evalAluOp (op : AluOp) (sz : OpSize) (a b : BitVec 64) (rf : RFlags) :
    BitVec 64 × RFlags × RFlagsMask × Bool :=
  match op with
  | .add => let (r, f) := computeAdd sz a b false rf.df; (r, f, RFlagsMask.none, true)
  | .adc => let (r, f) := computeAdd sz a b rf.cf rf.df; (r, f, RFlagsMask.none, true)
  | .sub => let (r, f) := computeSub sz a b false rf.df; (r, f, RFlagsMask.none, true)
  | .sbb => let (r, f) := computeSub sz a b rf.cf rf.df; (r, f, RFlagsMask.none, true)
  | .cmp => let (r, f) := computeSub sz a b false rf.df; (r, f, RFlagsMask.none, false)
  | .and => let r := (a &&& b) &&& opSizeMask sz; let (f, u) := computeLogicFlags sz r rf.df; (r, f, u, true)
  | .or  => let r := (a ||| b) &&& opSizeMask sz; let (f, u) := computeLogicFlags sz r rf.df; (r, f, u, true)
  | .xor => let r := (a ^^^ b) &&& opSizeMask sz; let (f, u) := computeLogicFlags sz r rf.df; (r, f, u, true)

private theorem evalAlu_ok_eq {op : AluOp} {sz : OpSize} {dst : RmOperand} {src : Operand}
    {insnLen : Nat} {s : State} {a b : BitVec 64}
    (hd : readRmOperand s sz dst insnLen = .ok a)
    (hs : readOperand s sz src insnLen = .ok b) :
    evalAlu op sz dst src insnLen s =
      let res := (evalAluOp op sz a b s.rflags).1
      let flags := (evalAluOp op sz a b s.rflags).2.1
      let undef := (evalAluOp op sz a b s.rflags).2.2.1
      if (evalAluOp op sz a b s.rflags).2.2.2 then
        match writeRmOperand s sz dst res insnLen with
        | .error msg => EvalResult.fault s msg
        | .ok s' => { state := (s'.setRFlags flags).setRip (s.rip + BitVec.ofNat 64 insnLen), undefFlags := undef }
      else
        { state := (s.setRFlags flags).setRip (s.rip + BitVec.ofNat 64 insnLen), undefFlags := undef } := by
  dsimp only [evalAlu, evalAluOp]; simp only [hd, hs]
  cases op <;> first | rfl | (cases writeRmOperand s sz dst _ insnLen <;> rfl)

private theorem evalAlu_read_footprint (op : AluOp) (sz : OpSize) (dst : RmOperand)
    (src : Operand) (insnLen : Nat) (s : State) (m₂ : Memory)
    (hp : SameMemPerms s.mem m₂)
    (hread : ∀ a, InReadFootprint (instEffectsBase s (evalAlu op sz dst src insnLen s).state (.alu op sz dst src) insnLen) a →
      s.mem.read8 a = m₂.read8 a) :
    SameResult (evalAlu op sz dst src insnLen s) (evalAlu op sz dst src insnLen (s.setMem m₂)) := by
  cases hd1 : readRmOperand s sz dst insnLen with
  | error e₁ =>
    have hd2 := readRmOperand_error_samePerms hp hd1
    dsimp only [evalAlu]; simp only [hd1, hd2]; exact ⟨sameNonMem_self_setMem _ _, rfl, rfl⟩
  | ok va =>
    cases hs1 : readOperand s sz src insnLen with
    | error e₁ =>
      have hs2 := readOperand_error_samePerms hp hs1
      rcases readRmOperand_ok_samePerms hp hd1 with ⟨va', hd2⟩
      dsimp only [evalAlu]; simp only [hd1, hs1, hd2, hs2]; exact ⟨sameNonMem_self_setMem _ _, rfl, rfl⟩
    | ok vb =>
      rcases alu_operands_eq_of_agree hp hd1 hs1 hread with ⟨hd2, hs2⟩
      rw [evalAlu_ok_eq hd1 hs1, evalAlu_ok_eq hd2 hs2]
      simp only [setMem_rflags, setMem_rip]
      by_cases hwb : (evalAluOp op sz va vb s.rflags).2.2.2 = true
      · simp only [hwb, ↓reduceIte]
        close_writeRm hp, dst, sz
      · have hwbF := Bool.eq_false_iff.mpr hwb
        simp only [hwbF, Bool.false_eq_true, ↓reduceIte]
        refine ⟨sameNonMem_self_setMem _ _, by first | rfl | trivial, by first | rfl | trivial⟩

private theorem evalUnary_read_footprint (op : UnaryOp) (sz : OpSize) (dst : RmOperand)
    (insnLen : Nat) (s : State) (m₂ : Memory) (hp : SameMemPerms s.mem m₂)
    (hread : ∀ a, InReadFootprint (rmRmwEff s insnLen sz.bytes dst) a → s.mem.read8 a = m₂.read8 a) :
    SameResult (evalUnary op sz dst insnLen s) (evalUnary op sz dst insnLen (s.setMem m₂)) := by
  have hd := readRmOperand_eq_of_agree (s := s) (m₂ := m₂) (sz := sz) (rm := dst) (insnLen := insnLen) hp
    (fun a ha => hread a ((inReadFootprint_rmRmwEff_iff _ _ _ _ _).mpr ha))
  dsimp only [evalUnary]; rw [← hd]
  cases readRmOperand s sz dst insnLen with
  | error _ => exact ⟨sameNonMem_self_setMem _ _, rfl, rfl⟩
  | ok _ => dsimp only; close_writeRm hp, dst, sz

private theorem writeRmOperand_sameNonMem_of_eq {s : State} {m₂ : Memory} {sz : OpSize}
    {rm : RmOperand} {v : BitVec 64} {insnLen : Nat} {r₁ r₂ : Except String State}
    (hp : SameMemPerms s.mem m₂)
    (h1 : writeRmOperand s sz rm v insnLen = r₁)
    (h2 : writeRmOperand (s.setMem m₂) sz rm v insnLen = r₂) :
    match r₁, r₂ with
    | .error e₁, .error e₂ => e₁ = e₂
    | .ok s₁', .ok s₂' => SameNonMem s₁' s₂' ∧ (∀ a, s₁'.mem.perm a = s₂'.mem.perm a)
    | _, _ => False := by
  have hw := writeRmOperand_sameNonMem (s := s) (m₂ := m₂) (sz := sz) (rm := rm) (v := v) (insnLen := insnLen) hp
  rw [h1, h2] at hw
  cases r₁ <;> cases r₂ <;> exact hw

local macro "close_writeRm_fast" hp:ident "," st:ident "," m2:ident "," rm:term "," sz:term "," ilen:ident : tactic =>
  `(tactic| (
    cases h1 : writeRmOperand $st $sz $rm _ $ilen <;>
    cases h2 : writeRmOperand (($st).setMem $m2) $sz $rm _ $ilen
    · rw [writeRmOperand_sameNonMem_of_eq $hp h1 h2]
      exact ⟨sameNonMem_self_setMem _ _, rfl, rfl⟩
    · exact False.elim (writeRmOperand_sameNonMem_of_eq $hp h1 h2)
    · exact False.elim (writeRmOperand_sameNonMem_of_eq $hp h1 h2)
    · rcases (writeRmOperand_sameNonMem_of_eq $hp h1 h2).1 with ⟨r1, r2, rv, rk, _, r4, r5, r6, r7, r8, r9, r10⟩
      first
        | exact ⟨⟨r1, r2, rv, rk, rfl, rfl, r5, r6, r7, r8, r9, r10⟩, rfl, rfl⟩
        | exact ⟨⟨r1, r2, rv, rk, rfl, r4, r5, r6, r7, r8, r9, r10⟩, rfl, rfl⟩))

private theorem evalShift_read_footprint (op : ShiftOp) (sz : OpSize) (dst : RmOperand)
    (cnt : ShiftCount) (insnLen : Nat) (s : State) (m₂ : Memory) (hp : SameMemPerms s.mem m₂)
    (hread : ∀ a, InReadFootprint (rmRmwEff s insnLen sz.bytes dst) a → s.mem.read8 a = m₂.read8 a) :
    SameResult (evalShift op sz dst cnt insnLen s) (evalShift op sz dst cnt insnLen (s.setMem m₂)) := by
  have hd := readRmOperand_eq_of_agree (s := s) (m₂ := m₂) (sz := sz) (rm := dst) (insnLen := insnLen) hp
    (fun a ha => hread a ((inReadFootprint_rmRmwEff_iff _ _ _ _ _).mpr ha))
  dsimp only [evalShift]; rw [← hd]
  cases readRmOperand s sz dst insnLen with
  | error _ => exact ⟨sameNonMem_self_setMem _ _, rfl, rfl⟩
  | ok _ =>
    simp only [setMem_readShiftCount, setMem_rflags, setMem_rip]
    by_cases h0 : ((readShiftCount s cnt &&& (if sz == .Q64 then 63 else 31)) == 0) = true
    · simp only [h0, ↓reduceIte]
      close_writeRm_fast hp, s, m₂, dst, sz, insnLen
    · have h0F := Bool.eq_false_iff.mpr h0
      simp only [h0F, Bool.false_eq_true, ↓reduceIte]
      close_writeRm_fast hp, s, m₂, dst, sz, insnLen

private theorem evalShldShrd_read_footprint (isLeft : Bool) (sz : OpSize) (dst : RmOperand)
    (src : Reg64) (cnt : ShiftCount) (insnLen : Nat) (s : State) (m₂ : Memory)
    (hp : SameMemPerms s.mem m₂)
    (hread : ∀ a, InReadFootprint (rmRmwEff s insnLen sz.bytes dst) a → s.mem.read8 a = m₂.read8 a) :
    SameResult (evalShldShrd isLeft sz dst src cnt insnLen s) (evalShldShrd isLeft sz dst src cnt insnLen (s.setMem m₂)) := by
  have hd := readRmOperand_eq_of_agree (s := s) (m₂ := m₂) (sz := sz) (rm := dst) (insnLen := insnLen) hp
    (fun a ha => hread a ((inReadFootprint_rmRmwEff_iff _ _ _ _ _).mpr ha))
  dsimp only [evalShldShrd]; rw [← hd]
  cases readRmOperand s sz dst insnLen with
  | error _ => exact ⟨sameNonMem_self_setMem _ _, rfl, rfl⟩
  | ok va =>
    simp only [setMem_readShiftCount, setMem_readRegSize, setMem_rflags, setMem_rip]
    by_cases h0 : ((readShiftCount s cnt &&& (if sz == .Q64 then 63 else 31)) == 0) = true
    · simp only [h0, ↓reduceIte]
      close_writeRm_fast hp, s, m₂, dst, sz, insnLen
    · have h0F := Bool.eq_false_iff.mpr h0
      simp only [h0F, Bool.false_eq_true, ↓reduceIte]
      by_cases hgt : (readShiftCount s cnt &&& (if sz == .Q64 then 63 else 31)) > sz.bits
      · simp only [hgt, ↓reduceIte]
        have hw := writeRmOperand_sameNonMem (s := s) (m₂ := m₂) (sz := sz) (rm := dst) (v := va) (insnLen := insnLen) hp
        cases h1 : writeRmOperand s sz dst va insnLen <;>
        cases h2 : writeRmOperand (s.setMem m₂) sz dst va insnLen <;>
        rw [h1, h2] at hw
        · subst hw; exact ⟨sameNonMem_self_setMem _ _, rfl, rfl⟩
        · cases hw
        · cases hw
        · rcases hw.1 with ⟨h1', h2', hv', hk', h3', h4', h5', h6', h7', h8', h9', h10'⟩
          refine ⟨⟨h1', h2', hv', hk', ?_, h4', h5', h6', h7', ?_, h9', h10'⟩, rfl, rfl⟩
          · cases dst <;> rfl
          · cases dst <;> simp [h8']
      · simp only [hgt, ↓reduceIte]
        close_writeRm_fast hp, s, m₂, dst, sz, insnLen

private def bitTestBitIdx (s : State) (sz : OpSize) (bit : Operand) : Nat :=
  match bit with
  | .imm imm => imm.toNat % sz.bits
  | .reg rBit => (Int.emod (sInt sz (s.readRegSize sz rBit)) (Int.ofNat sz.bits)).toNat
  | _ => 0

private theorem bitTestMemAddr_setMem (s : State) (m₂ : Memory) (sz : OpSize) (addr : MemAddr)
    (bit : Operand) (insnLen : Nat) :
    bitTestMemAddr (s.setMem m₂) sz addr bit insnLen = bitTestMemAddr s sz addr bit insnLen := by
  dsimp only [bitTestMemAddr]
  cases bit <;> simp only [setMem_readRegSize] <;> rfl

private theorem bitTestBitIdx_setMem (s : State) (m₂ : Memory) (sz : OpSize) (bit : Operand) :
    bitTestBitIdx (s.setMem m₂) sz bit = bitTestBitIdx s sz bit := by
  dsimp only [bitTestBitIdx]
  cases bit <;> simp only [setMem_readRegSize] <;> rfl

private theorem evalBitTest_mem_eq (op : BitTestOp) (sz : OpSize) (addr : MemAddr)
    (bit : Operand) (insnLen : Nat) (s : State) :
    evalBitTest op sz (.mem addr) bit insnLen s =
      let va := bitTestMemAddr s sz addr bit insnLen
      let bitIdx := bitTestBitIdx s sz bit
      match readOpSize s.mem sz va with
      | none => EvalResult.fault s "#PF: unreadable memory"
      | some oldVal =>
        let (tested, newVal) := applyBitTestOp op oldVal bitIdx
        let flags := { s.rflags with cf := tested }
        if op == .bt then
          { state := (s.setRFlags flags).setRip (s.rip + BitVec.ofNat 64 insnLen), undefFlags := bitTestUndefFlags }
        else
          match writeOpSize s.mem sz va newVal with
          | none    => EvalResult.fault s "#PF: unwritable memory"
          | some m' =>
            { state := ((s.setMem m').setRFlags flags).setRip (s.rip + BitVec.ofNat 64 insnLen), undefFlags := bitTestUndefFlags } := by
  dsimp only [evalBitTest, bitTestMemAddr, bitTestBitIdx]
  cases bit <;> cases hseg : addr.seg <;>
    (cases readOpSize s.mem sz _ with
     | none => rfl
     | some _ =>
       cases hbt : (op == .bt)
       · simp only [Bool.false_eq_true, ↓reduceIte]
         cases writeOpSize s.mem sz _ _ <;> rfl
       · simp only [↓reduceIte])

private theorem bitTest_mem_readOpSize_eq {op : BitTestOp} {sz : OpSize} {addr : MemAddr}
    {bit : Operand} {insnLen : Nat} {s : State} {m₂ : Memory} (hp : SameMemPerms s.mem m₂)
    (hread : ∀ a, InReadFootprint (instEffectsBase s (evalBitTest op sz (.mem addr) bit insnLen s).state (.bitTest op sz (.mem addr) bit) insnLen) a →
      s.mem.read8 a = m₂.read8 a) :
    readOpSize s.mem sz (bitTestMemAddr s sz addr bit insnLen) =
      readOpSize m₂ sz (bitTestMemAddr s sz addr bit insnLen) := by
  apply readOpSize_eq_of_agree hp
  intro hcr a hsp; apply hread a
  cases op with
  | bt => exact ⟨_, _, by dsimp only [instEffectsBase]; simp only [memReadEff, hcr, ↓reduceIte, List.mem_singleton], hsp⟩
  | bts | btr | btc =>
    all_goals
      cases hcw : s.mem.canWrite (bitTestMemAddr s sz addr bit insnLen) sz.bytes <;>
      exact ⟨_, _, by dsimp only [instEffectsBase]; simp only [memRmwEff, hcr, hcw, ↓reduceIte, Bool.false_eq_true, List.mem_cons, true_or], hsp⟩

private theorem evalBitTest_read_footprint (op : BitTestOp) (sz : OpSize) (dst : RmOperand)
    (bit : Operand) (insnLen : Nat) (s : State) (m₂ : Memory) (hp : SameMemPerms s.mem m₂)
    (hread : ∀ a, InReadFootprint (instEffectsBase s (evalBitTest op sz dst bit insnLen s).state (.bitTest op sz dst bit) insnLen) a →
      s.mem.read8 a = m₂.read8 a) :
    SameResult (evalBitTest op sz dst bit insnLen s) (evalBitTest op sz dst bit insnLen (s.setMem m₂)) := by
  cases dst with
  | reg r =>
    dsimp only [evalBitTest]
    have hb := readOperand_eq_of_agree (s := s) (m₂ := m₂) (sz := sz) (op := bit) (insnLen := insnLen) hp
      (fun a ha => hread a (by dsimp only [instEffectsBase]; exact ha))
    rw [← hb]
    cases readOperand s sz bit insnLen with
    | error _ => exact ⟨sameNonMem_self_setMem _ _, rfl, rfl⟩
    | ok _ =>
      simp only [setMem_readRegSize, setMem_rip]
      cases hbt : (op == .bt)
      · simp only [Bool.false_eq_true, ↓reduceIte]
        cases sz <;> exact ⟨⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩, rfl, rfl⟩
      · simp only [↓reduceIte]
        exact ⟨sameNonMem_self_setMem _ _, rfl, rfl⟩
  | reg8 r =>
    dsimp only [evalBitTest]
    have hb := readOperand_eq_of_agree (s := s) (m₂ := m₂) (sz := .B8) (op := bit) (insnLen := insnLen) hp
      (fun a ha => hread a (by dsimp only [instEffectsBase]; exact ha))
    rw [← hb]
    cases readOperand s .B8 bit insnLen with
    | error _ => exact ⟨sameNonMem_self_setMem _ _, rfl, rfl⟩
    | ok _ =>
      simp only [setMem_readReg8, setMem_rip]
      cases hbt : (op == .bt)
      · simp only [Bool.false_eq_true, ↓reduceIte]
        exact ⟨⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩, rfl, rfl⟩
      · simp only [↓reduceIte]
        exact ⟨sameNonMem_self_setMem _ _, rfl, rfl⟩
  | mem addr =>
    have hro := bitTest_mem_readOpSize_eq hp hread
    rw [evalBitTest_mem_eq, evalBitTest_mem_eq, bitTestMemAddr_setMem, bitTestBitIdx_setMem]
    simp only [setMem_mem, setMem_rflags, setMem_rip]
    rw [← hro]
    cases readOpSize s.mem sz (bitTestMemAddr s sz addr bit insnLen) with
    | none => exact ⟨sameNonMem_self_setMem _ _, rfl, rfl⟩
    | some _ =>
      dsimp only
      cases hbt : (op == .bt)
      · simp only [Bool.false_eq_true, ↓reduceIte]
        close_writeOpSize hp
      · simp only [↓reduceIte]
        exact ⟨sameNonMem_self_setMem _ _, rfl, rfl⟩

private theorem evalCmpxchg_ok_read_footprint (sz : OpSize) (dst src : RmOperand)
    (insnLen : Nat) (s : State) (m₂ : Memory) (hp : SameMemPerms s.mem m₂)
    (vd vs : BitVec 64)
    (hd1 : readRmOperand s sz dst insnLen = .ok vd)
    (hs1 : readRmOperand s sz src insnLen = .ok vs)
    (hd2 : readRmOperand (s.setMem m₂) sz dst insnLen = .ok vd)
    (hs2 : readRmOperand (s.setMem m₂) sz src insnLen = .ok vs) :
    SameResult (evalCmpxchg sz dst src insnLen s) (evalCmpxchg sz dst src insnLen (s.setMem m₂)) := by
  dsimp only [evalCmpxchg]
  rw [hd1, hs1, hd2, hs2]
  dsimp only []
  simp only [setMem_readRegSize, setMem_rflags, setMem_rip]
  by_cases hzf : (computeSub sz (s.readRegSize sz .rax) vd false s.rflags.df).2.zf = true
  · simp only [hzf, ↓reduceIte]
    cases dst with
    | reg r =>
      dsimp only [writeRmOperand]
      exact ⟨sameNonMem_writeRegSize_rflags_rip .., rfl, rfl⟩
    | reg8 r =>
      dsimp only [writeRmOperand]
      exact ⟨⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩, rfl, rfl⟩
    | mem addr =>
      simp only [writeRmOperand_mem_eq_ite, setMem_mem, setMem_evalAddr, canWrite_eq_of_samePerms hp]
      by_cases hcw : m₂.canWrite (evalAddr s addr insnLen) sz.bytes = true
      · simp only [hcw, ↓reduceIte]
        exact ⟨⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩, rfl, rfl⟩
      · have hcwF := Bool.eq_false_iff.mpr hcw
        simp only [hcwF, Bool.false_eq_true, ↓reduceIte]
        exact ⟨sameNonMem_self_setMem _ _, rfl, rfl⟩
  · have hzfF := Bool.eq_false_iff.mpr hzf
    simp only [hzfF, Bool.false_eq_true, ↓reduceIte]
    cases dst with
    | reg _ | reg8 _ => exact ⟨sameNonMem_writeRegSize_rflags_rip .., rfl, rfl⟩
    | mem addr =>
      dsimp only []
      have hcw : m₂.canWrite (evalAddr (s.setMem m₂) addr insnLen) sz.bytes =
          s.mem.canWrite (evalAddr s addr insnLen) sz.bytes := by
        rw [setMem_evalAddr]; exact (canWrite_eq_of_samePerms hp _ _).symm
      by_cases h : s.mem.canWrite (evalAddr s addr insnLen) sz.bytes = true
      · simp only [setMem_mem, hcw, h, Bool.not_true, Bool.false_eq_true, ↓reduceIte]
        exact ⟨sameNonMem_writeRegSize_rflags_rip .., rfl, rfl⟩
      · have hF := Bool.eq_false_iff.mpr h
        simp only [setMem_mem, hcw, hF, Bool.not_false, ↓reduceIte]
        exact ⟨sameNonMem_self_setMem _ _, rfl, rfl⟩

private theorem evalCmpxchg_read_footprint (sz : OpSize) (dst src : RmOperand)
    (insnLen : Nat) (s : State) (m₂ : Memory) (hp : SameMemPerms s.mem m₂)
    (hread : ∀ a, InReadFootprint (instEffectsBase s (evalCmpxchg sz dst src insnLen s).state (.cmpxchg sz dst src) insnLen) a →
      s.mem.read8 a = m₂.read8 a) :
    SameResult (evalCmpxchg sz dst src insnLen s) (evalCmpxchg sz dst src insnLen (s.setMem m₂)) := by
  cases hd1 : readRmOperand s sz dst insnLen with
  | error e₁ =>
    have hd2 := readRmOperand_error_samePerms hp hd1
    dsimp only [evalCmpxchg]; rw [hd1, hd2]
    exact ⟨sameNonMem_self_setMem _ _, rfl, rfl⟩
  | ok vd =>
    cases hs1 : readRmOperand s sz src insnLen with
    | error e₁ =>
      have hs2 := readRmOperand_error_samePerms hp hs1
      rcases readRmOperand_ok_samePerms hp hd1 with ⟨vd', hd2⟩
      dsimp only [evalCmpxchg]; rw [hd1, hs1, hd2, hs2]
      exact ⟨sameNonMem_self_setMem _ _, rfl, rfl⟩
    | ok vs =>
      have hdstR : readRmOperand s sz dst insnLen = readRmOperand (s.setMem m₂) sz dst insnLen := by
        apply readRmOperand_eq_of_agree hp
        intro a ha; apply hread a
        have hrmw := (inReadFootprint_rmRmwEff_iff s insnLen sz.bytes dst a).mpr ha
        cases src with
        | reg _ | reg8 _ => dsimp only [instEffectsBase]; simpa using hrmw
        | mem srcAddr =>
          have hcr : s.mem.canRead (evalAddr s srcAddr insnLen) sz.bytes = true := readRmOperand_ok_canRead hs1 srcAddr rfl
          dsimp only [instEffectsBase]; simpa [hcr] using inReadFootprint_cons hrmw
      have hsrcR : readRmOperand s sz src insnLen = readRmOperand (s.setMem m₂) sz src insnLen := by
        apply readRmOperand_eq_of_agree hp
        intro a ha; apply hread a
        cases src with
        | reg _ | reg8 _ => simp [rmReadEff, InReadFootprint] at ha
        | mem srcAddr =>
          have hcr : s.mem.canRead (evalAddr s srcAddr insnLen) sz.bytes = true := readRmOperand_ok_canRead hs1 srcAddr rfl
          rcases ha with ⟨ea, n, hmem, hsp⟩
          simp only [rmReadEff, memReadEff, hcr, ↓reduceIte, List.mem_singleton, AsmCore.Effect.memRead.injEq] at hmem
          rcases hmem with ⟨rfl, rfl⟩
          exact ⟨_, _, by dsimp only [instEffectsBase]; simp [hcr], hsp⟩
      exact evalCmpxchg_ok_read_footprint sz dst src insnLen s m₂ hp vd vs hd1 hs1
        (hdstR.symm.trans hd1) (hsrcR.symm.trans hs1)

private theorem evalXadd_read_footprint (sz : OpSize) (dst src : RmOperand)
    (insnLen : Nat) (s : State) (m₂ : Memory) (hp : SameMemPerms s.mem m₂)
    (hread : ∀ a, InReadFootprint (instEffectsBase s (evalXadd sz dst src insnLen s).state (.xadd sz dst src) insnLen) a →
      s.mem.read8 a = m₂.read8 a) :
    SameResult (evalXadd sz dst src insnLen s) (evalXadd sz dst src insnLen (s.setMem m₂)) := by
  cases hd1 : readRmOperand s sz dst insnLen with
  | error e₁ =>
    have hd2 := readRmOperand_error_samePerms hp hd1
    dsimp only [evalXadd]; simp only [hd1, hd2]; exact ⟨sameNonMem_self_setMem _ _, rfl, rfl⟩
  | ok vd =>
    cases hs1 : readRmOperand s sz src insnLen with
    | error e₁ =>
      have hs2 := readRmOperand_error_samePerms hp hs1
      rcases readRmOperand_ok_samePerms hp hd1 with ⟨vd', hd2⟩
      dsimp only [evalXadd]; simp only [hd1, hs1, hd2, hs2]; exact ⟨sameNonMem_self_setMem _ _, rfl, rfl⟩
    | ok vs =>
      have hdstR : readRmOperand s sz dst insnLen = readRmOperand (s.setMem m₂) sz dst insnLen := by
        apply readRmOperand_eq_of_agree hp
        intro a ha; apply hread a
        cases dst with
        | reg _ | reg8 _ => rcases ha with ⟨_, _, hm, _⟩; cases hm
        | mem a1 =>
          cases src with
          | reg _ | reg8 _ =>
            exact (inReadFootprint_rmRmwEff_iff s insnLen sz.bytes (.mem a1) a).mpr ha
          | mem a2 =>
            have hcr1 : s.mem.canRead (evalAddr s a1 insnLen) sz.bytes = true := readRmOperand_ok_canRead hd1 a1 rfl
            have hcr2 : s.mem.canRead (evalAddr s a2 insnLen) sz.bytes = true := readRmOperand_ok_canRead hs1 a2 rfl
            rcases ha with ⟨ea, n, hmem, hsp⟩
            simp only [rmReadEff, memReadEff, hcr1, ↓reduceIte, List.mem_singleton, AsmCore.Effect.memRead.injEq] at hmem
            rcases hmem with ⟨rfl, rfl⟩
            exact ⟨_, _, by dsimp only [instEffectsBase]; simp only [hcr1, hcr2, Bool.and_self, ↓reduceIte, List.mem_append, List.mem_cons, true_or], hsp⟩
      have hsrcR : readRmOperand s sz src insnLen = readRmOperand (s.setMem m₂) sz src insnLen := by
        apply readRmOperand_eq_of_agree hp
        intro a ha; apply hread a
        cases src with
        | reg _ | reg8 _ => rcases ha with ⟨_, _, hm, _⟩; cases hm
        | mem a2 =>
          cases dst with
          | reg _ | reg8 _ =>
            exact (inReadFootprint_rmRmwEff_iff s insnLen sz.bytes (.mem a2) a).mpr ha
          | mem a1 =>
            have hcr1 : s.mem.canRead (evalAddr s a1 insnLen) sz.bytes = true := readRmOperand_ok_canRead hd1 a1 rfl
            have hcr2 : s.mem.canRead (evalAddr s a2 insnLen) sz.bytes = true := readRmOperand_ok_canRead hs1 a2 rfl
            rcases ha with ⟨ea, n, hmem, hsp⟩
            simp only [rmReadEff, memReadEff, hcr2, ↓reduceIte, List.mem_singleton, AsmCore.Effect.memRead.injEq] at hmem
            rcases hmem with ⟨rfl, rfl⟩
            exact ⟨_, _, by dsimp only [instEffectsBase]; simp only [hcr1, hcr2, Bool.and_self, ↓reduceIte, List.mem_append, List.mem_cons, true_or, or_true], hsp⟩
      rw [hd1] at hdstR; rw [hs1] at hsrcR
      dsimp only [evalXadd]
      simp only [hd1, hs1, ← hdstR, ← hsrcR, setMem_rflags, setMem_rip]
      cases dst with
      | mem a1 =>
        dsimp only []
        have hw1 := writeRmOperand_sameNonMem (s := s) (m₂ := m₂) (sz := sz) (rm := .mem a1)
          (v := (computeAdd sz vd vs false s.rflags.df).1) (insnLen := insnLen) hp
        cases h1 : writeRmOperand s sz (.mem a1) (computeAdd sz vd vs false s.rflags.df).1 insnLen with
        | error e₁ =>
          cases h2 : writeRmOperand (s.setMem m₂) sz (.mem a1) (computeAdd sz vd vs false s.rflags.df).1 insnLen with
          | error e₂ => rw [h1, h2] at hw1; subst hw1; exact ⟨sameNonMem_self_setMem _ _, rfl, rfl⟩
          | ok _ => rw [h1, h2] at hw1; exact False.elim hw1
        | ok s1 =>
          cases h2 : writeRmOperand (s.setMem m₂) sz (.mem a1) (computeAdd sz vd vs false s.rflags.df).1 insnLen with
          | error _ => rw [h1, h2] at hw1; exact False.elim hw1
          | ok s2 =>
            dsimp only []
            rw [h1, h2] at hw1
            have hw2 := writeRmOperand_sameNonMem_perm (sz := sz) (rm := src) (v := vd) (insnLen := insnLen)
              hw1.1 hw1.2
            cases h3 : writeRmOperand s1 sz src vd insnLen <;>
            cases h4 : writeRmOperand s2 sz src vd insnLen
            · rw [h3, h4] at hw2; subst hw2; exact ⟨sameNonMem_self_setMem _ _, rfl, rfl⟩
            · rw [h3, h4] at hw2; exact False.elim hw2
            · rw [h3, h4] at hw2; exact False.elim hw2
            · rw [h3, h4] at hw2
              rcases hw2 with ⟨r1, r2, rv, rk, _, _, r5, r6, r7, r8, r9, r10⟩
              exact ⟨⟨r1, r2, rv, rk, rfl, rfl, r5, r6, r7, r8, r9, r10⟩, rfl, rfl⟩
      | reg r =>
        dsimp only []
        have hw1 := writeRmOperand_sameNonMem (s := s) (m₂ := m₂) (sz := sz) (rm := src)
          (v := vd) (insnLen := insnLen) hp
        cases h1 : writeRmOperand s sz src vd insnLen with
        | error e₁ =>
          cases h2 : writeRmOperand (s.setMem m₂) sz src vd insnLen with
          | error e₂ => rw [h1, h2] at hw1; subst hw1; exact ⟨sameNonMem_self_setMem _ _, rfl, rfl⟩
          | ok _ => rw [h1, h2] at hw1; exact False.elim hw1
        | ok s1 =>
          cases h2 : writeRmOperand (s.setMem m₂) sz src vd insnLen with
          | error _ => rw [h1, h2] at hw1; exact False.elim hw1
          | ok s2 =>
            dsimp only []
            rw [h1, h2] at hw1
            have hw2 := writeRmOperand_sameNonMem_perm (sz := sz) (rm := .reg r)
              (v := (computeAdd sz vd vs false s.rflags.df).1) (insnLen := insnLen) hw1.1 hw1.2
            cases h3 : writeRmOperand s1 sz (.reg r) (computeAdd sz vd vs false s.rflags.df).1 insnLen <;>
            cases h4 : writeRmOperand s2 sz (.reg r) (computeAdd sz vd vs false s.rflags.df).1 insnLen
            · rw [h3, h4] at hw2; subst hw2; exact ⟨sameNonMem_self_setMem _ _, rfl, rfl⟩
            · rw [h3, h4] at hw2; exact False.elim hw2
            · rw [h3, h4] at hw2; exact False.elim hw2
            · rw [h3, h4] at hw2
              rcases hw2 with ⟨r1, r2, rv, rk, _, _, r5, r6, r7, r8, r9, r10⟩
              exact ⟨⟨r1, r2, rv, rk, rfl, rfl, r5, r6, r7, r8, r9, r10⟩, rfl, rfl⟩
      | reg8 r =>
        dsimp only []
        have hw1 := writeRmOperand_sameNonMem (s := s) (m₂ := m₂) (sz := sz) (rm := src)
          (v := vd) (insnLen := insnLen) hp
        cases h1 : writeRmOperand s sz src vd insnLen with
        | error e₁ =>
          cases h2 : writeRmOperand (s.setMem m₂) sz src vd insnLen with
          | error e₂ => rw [h1, h2] at hw1; subst hw1; exact ⟨sameNonMem_self_setMem _ _, rfl, rfl⟩
          | ok _ => rw [h1, h2] at hw1; exact False.elim hw1
        | ok s1 =>
          cases h2 : writeRmOperand (s.setMem m₂) sz src vd insnLen with
          | error _ => rw [h1, h2] at hw1; exact False.elim hw1
          | ok s2 =>
            dsimp only []
            rw [h1, h2] at hw1
            have hw2 := writeRmOperand_sameNonMem_perm (sz := sz) (rm := .reg8 r)
              (v := (computeAdd sz vd vs false s.rflags.df).1) (insnLen := insnLen) hw1.1 hw1.2
            cases h3 : writeRmOperand s1 sz (.reg8 r) (computeAdd sz vd vs false s.rflags.df).1 insnLen <;>
            cases h4 : writeRmOperand s2 sz (.reg8 r) (computeAdd sz vd vs false s.rflags.df).1 insnLen
            · rw [h3, h4] at hw2; subst hw2; exact ⟨sameNonMem_self_setMem _ _, rfl, rfl⟩
            · rw [h3, h4] at hw2; exact False.elim hw2
            · rw [h3, h4] at hw2; exact False.elim hw2
            · rw [h3, h4] at hw2
              rcases hw2 with ⟨r1, r2, rv, rk, _, _, r5, r6, r7, r8, r9, r10⟩
              exact ⟨⟨r1, r2, rv, rk, rfl, rfl, r5, r6, r7, r8, r9, r10⟩, rfl, rfl⟩

private theorem sameResult_setMem_rflags_rip (s : State) (m₁ m₂ m₂' : Memory)
    (f : RFlags) (rip' : BitVec 64) :
    SameResult (EvalResult.pure (((s.setMem m₁).setRFlags f).setRip rip'))
      (EvalResult.pure ((((s.setMem m₂).setMem m₂').setRFlags f).setRip rip')) :=
  ⟨⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩, rfl, rfl⟩

private theorem sameResult_writeReg64_2_rflags_rip (s : State) (m₂ : Memory)
    (r₁ r₂ : Reg64) (v₁ v₂ : BitVec 64) (f : RFlags) (rip' : BitVec 64) :
    SameResult (EvalResult.pure ((((s.writeReg64 r₁ v₁).writeReg64 r₂ v₂).setRFlags f).setRip rip'))
      (EvalResult.pure (((((s.setMem m₂).writeReg64 r₁ v₁).writeReg64 r₂ v₂).setRFlags f).setRip rip')) :=
  ⟨⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩, rfl, rfl⟩

private theorem evalCmpxchg16b_body_sameNonMem (s : State) (m₂ : Memory) (ea : BitVec 64)
    (v₁ v₂ : BitVec 128) (hv : v₁ = v₂) (insnLen : Nat) :
    let nextRip := s.rip + BitVec.ofNat 64 insnLen
    let f (st : State) (mv : BitVec 128) : EvalResult AsmCore.LinuxOsState AsmCore.LinuxVmMeta :=
      let memLo := mv.extractLsb' 0 64
      let memHi := mv.extractLsb' 64 64
      if st.readReg64 .rax == memLo && st.readReg64 .rdx == memHi then
        let newVal : BitVec 128 := st.readReg64 .rcx ++ st.readReg64 .rbx
        let m' := st.mem.write128 ea newVal
        let flags := { st.rflags with zf := true }
        EvalResult.pure (((st.setMem m').setRFlags flags).setRip nextRip)
      else
        let flags := { st.rflags with zf := false }
        let s1 := (st.writeReg64 .rax memLo).writeReg64 .rdx memHi
        EvalResult.pure ((s1.setRFlags flags).setRip nextRip)
    SameResult (f s v₁) (f (s.setMem m₂) v₂) := by
  subst hv
  dsimp only
  simp only [setMem_readReg64, setMem_rflags]
  by_cases heq : (s.readReg64 .rax == v₁.extractLsb' 0 64 &&
                  s.readReg64 .rdx == v₁.extractLsb' 64 64) = true
  · simp only [heq, ↓reduceIte]
    exact sameResult_setMem_rflags_rip s _ m₂ _ _ _
  · have heqF := Bool.eq_false_iff.mpr heq
    simp only [heqF, Bool.false_eq_true, ↓reduceIte]
    exact sameResult_writeReg64_2_rflags_rip s m₂ _ _ _ _ _ _

private theorem evalCmpxchg16b_read_footprint (addr : MemAddr) (insnLen : Nat)
    (s : State) (m₂ : Memory) (hp : SameMemPerms s.mem m₂)
    (hread : ∀ a,
      let ea := evalAddr s addr insnLen
      InReadFootprint (if s.cpu.cmpxchg16b && (ea &&& 15#64) == 0#64 then memRmwEff s ea 16 else []) a →
      s.mem.read8 a = m₂.read8 a) :
    SameResult (evalCmpxchg16b addr insnLen s) (evalCmpxchg16b addr insnLen (s.setMem m₂)) := by
  dsimp only [evalCmpxchg16b]
  simp only [setMem_cpu, setMem_evalAddr, setMem_mem, setMem_readReg64, setMem_rflags, setMem_rip,
    canRead_eq_of_samePerms hp, canWrite_eq_of_samePerms hp]
  by_cases hc : s.cpu.cmpxchg16b = true
  · simp only [hc, Bool.not_true, Bool.false_eq_true, ↓reduceIte]
    by_cases ha : ((evalAddr s addr insnLen &&& 0xf#64) != 0#64) = true
    · simp only [ha, ↓reduceIte]; exact ⟨sameNonMem_self_setMem _ _, rfl, rfl⟩
    · have haF : ((evalAddr s addr insnLen &&& 0xf#64) != 0#64) = false := Bool.eq_false_iff.mpr ha
      have ha15 : ((evalAddr s addr insnLen &&& 15#64) == 0#64) = true := by
        cases h15 : ((evalAddr s addr insnLen &&& 15#64) == 0#64)
        · simp [bne, h15] at haF
        · rfl
      simp only [haF, Bool.false_eq_true, ↓reduceIte]
      by_cases hcr : m₂.canRead (evalAddr s addr insnLen) 16 = true
      · simp only [hcr, Bool.not_true, Bool.false_eq_true, ↓reduceIte]
        have hcr1 : s.mem.canRead (evalAddr s addr insnLen) 16 = true := by
          rw [canRead_eq_of_samePerms hp]; exact hcr
        by_cases hcw : m₂.canWrite (evalAddr s addr insnLen) 16 = true
        · simp only [hcw, Bool.not_true, Bool.false_eq_true, ↓reduceIte]
          have hcw1 : s.mem.canWrite (evalAddr s addr insnLen) 16 = true := by
            rw [canWrite_eq_of_samePerms hp]; exact hcw
          have h128 : s.mem.read128 (evalAddr s addr insnLen) = m₂.read128 (evalAddr s addr insnLen) :=
            read128_eq_of_agree (fun a hsp => hread a ⟨evalAddr s addr insnLen, 16, by
              simp [hc, ha15, memRmwEff, hcr1, hcw1], hsp⟩)
          exact evalCmpxchg16b_body_sameNonMem s m₂ (evalAddr s addr insnLen) _ _ h128 insnLen
        · have hcwF : m₂.canWrite (evalAddr s addr insnLen) 16 = false := Bool.eq_false_iff.mpr hcw
          simp only [hcwF, Bool.not_false, ↓reduceIte]; exact ⟨sameNonMem_self_setMem _ _, rfl, rfl⟩
      · have hcrF : m₂.canRead (evalAddr s addr insnLen) 16 = false := Bool.eq_false_iff.mpr hcr
        simp only [hcrF, Bool.not_false, ↓reduceIte]; exact ⟨sameNonMem_self_setMem _ _, rfl, rfl⟩
  · have hcF : s.cpu.cmpxchg16b = false := Bool.eq_false_iff.mpr hc
    simp only [hcF, Bool.not_false, ↓reduceIte]; exact ⟨sameNonMem_self_setMem _ _, rfl, rfl⟩

private theorem evalSseCvt_read_footprint (op : SseCvtOp) (dst : XmmReg) (src : XmmRm)
    (insnLen : Nat) (s : State) (m₂ : Memory) (hp : SameMemPerms s.mem m₂)
    (hread : ∀ a, InReadFootprint (instEffectsBase s (evalSseCvt op dst src insnLen s).state
        (.sseCvt op dst src) insnLen) a → s.mem.read8 a = m₂.read8 a) :
    SameResult (evalSseCvt op dst src insnLen s) (evalSseCvt op dst src insnLen (s.setMem m₂)) := by
  cases op with
  | cvtps2pd | cvtdq2pd =>
    all_goals
      dsimp -zeta only [evalSseCvt]; simp -zeta only [setMem_mxcsr, setMem_rip]
      apply sameNonMem_ite_not; intro _
      have hr := readXmmRm64_eq_of_agree (s := s) (m₂ := m₂) (op := src) (insnLen := insnLen) hp
        (fun a ha => hread a (inReadFootprint_append_left ha))
      rw [← hr]
      cases readXmmRm64 s src insnLen <;> exact ⟨sameNonMem_self_setMem _ _, rfl, rfl⟩
  | cvtpd2ps | cvtdq2ps | cvtps2dq | cvttps2dq | cvtpd2dq | cvttpd2dq =>
    all_goals
      dsimp -zeta only [evalSseCvt]; simp -zeta only [setMem_mxcsr, setMem_rip]
      apply sameNonMem_ite_not; intro _
      have hr := readXmmRm128_eq_of_agree (s := s) (m₂ := m₂) (op := src) (insnLen := insnLen)
        (align16 := true) hp (fun a ha => hread a (inReadFootprint_append_left ha))
      rw [← hr]
      cases readXmmRm128 s src insnLen true <;> exact ⟨sameNonMem_self_setMem _ _, rfl, rfl⟩

private theorem evalSseRound_read_footprint (kind : SseRoundKind) (dst : XmmReg) (src : XmmRm)
    (imm : BitVec 8) (insnLen : Nat) (s : State) (m₂ : Memory) (hp : SameMemPerms s.mem m₂)
    (hread : ∀ a, InReadFootprint (instEffectsBase s (evalSseRound kind dst src imm insnLen s).state
        (.sseRound kind dst src imm) insnLen) a → s.mem.read8 a = m₂.read8 a) :
    SameResult (evalSseRound kind dst src imm insnLen s) (evalSseRound kind dst src imm insnLen (s.setMem m₂)) := by
  cases kind with
  | roundss =>
    dsimp -zeta only [evalSseRound]; simp -zeta only [setMem_cpu, setMem_mxcsr, setMem_readXmm, setMem_rip]
    apply sameNonMem_ite_not; intro hc; apply sameNonMem_ite_not; intro _
    have hr := readXmmRm32_eq_of_agree (s := s) (m₂ := m₂) (op := src) (insnLen := insnLen) hp
      (fun a ha => hread a (by dsimp only [instEffectsBase]; simp only [hc, ↓reduceIte]; exact inReadFootprint_append_left (e₂ := [.varTime]) ha))
    rw [← hr]
    cases readXmmRm32 s src insnLen <;> exact ⟨sameNonMem_self_setMem _ _, rfl, rfl⟩
  | roundsd =>
    dsimp -zeta only [evalSseRound]; simp -zeta only [setMem_cpu, setMem_mxcsr, setMem_readXmm, setMem_rip]
    apply sameNonMem_ite_not; intro hc; apply sameNonMem_ite_not; intro _
    have hr := readXmmRm64_eq_of_agree (s := s) (m₂ := m₂) (op := src) (insnLen := insnLen) hp
      (fun a ha => hread a (by dsimp only [instEffectsBase]; simp only [hc, ↓reduceIte]; exact inReadFootprint_append_left (e₂ := [.varTime]) ha))
    rw [← hr]
    cases readXmmRm64 s src insnLen <;> exact ⟨sameNonMem_self_setMem _ _, rfl, rfl⟩
  | roundps | roundpd =>
    all_goals
      dsimp -zeta only [evalSseRound]; simp -zeta only [setMem_cpu, setMem_mxcsr, setMem_rip]
      apply sameNonMem_ite_not; intro hc; apply sameNonMem_ite_not; intro _
      have hr := readXmmRm128_eq_of_agree (s := s) (m₂ := m₂) (op := src) (insnLen := insnLen)
        (align16 := true) hp
        (fun a ha => hread a (by dsimp only [instEffectsBase]; simp only [hc, ↓reduceIte]; exact inReadFootprint_append_left (e₂ := [.varTime]) ha))
      rw [← hr]
      cases readXmmRm128 s src insnLen true <;> exact ⟨sameNonMem_self_setMem _ _, rfl, rfl⟩

private theorem evalSseFpLane_read_footprint (op : SseFpLaneOp) (dst : XmmReg) (src : XmmRm)
    (insnLen : Nat) (s : State) (m₂ : Memory) (hp : SameMemPerms s.mem m₂)
    (hread : ∀ a, InReadFootprint (instEffectsBase s (evalSseFpLane op dst src insnLen s).state
        (.sseFpLane op dst src) insnLen) a → s.mem.read8 a = m₂.read8 a) :
    SameResult (evalSseFpLane op dst src insnLen s) (evalSseFpLane op dst src insnLen (s.setMem m₂)) := by
  cases op with
  | movhlps | movlhps =>
    all_goals
      dsimp -zeta only [evalSseFpLane]; simp -zeta only [setMem_readXmm, setMem_rip]
      cases src <;> exact ⟨sameNonMem_self_setMem _ _, rfl, rfl⟩
  | unpcklps | unpckhps | unpcklpd | unpckhpd =>
    all_goals
      dsimp -zeta only [evalSseFpLane]; simp -zeta only [setMem_readXmm, setMem_rip]
      have hr := readXmmRm128_eq_of_agree (s := s) (m₂ := m₂) (op := src) (insnLen := insnLen)
        (align16 := true) hp (fun a ha => hread a ha)
      rw [← hr]
      cases readXmmRm128 s src insnLen true <;> exact ⟨sameNonMem_self_setMem _ _, rfl, rfl⟩
  | movshdup | movsldup =>
    all_goals
      dsimp -zeta only [evalSseFpLane]; simp -zeta only [setMem_cpu, setMem_rip]
      apply sameNonMem_ite_not; intro hc
      have hr := readXmmRm128_eq_of_agree (s := s) (m₂ := m₂) (op := src) (insnLen := insnLen)
        (align16 := true) hp (fun a ha => hread a (by dsimp only [instEffectsBase]; simp only [hc, ↓reduceIte]; exact ha))
      rw [← hr]
      cases readXmmRm128 s src insnLen true <;> exact ⟨sameNonMem_self_setMem _ _, rfl, rfl⟩
  | movddup =>
    dsimp -zeta only [evalSseFpLane]; simp -zeta only [setMem_cpu, setMem_rip]
    apply sameNonMem_ite_not; intro hc
    have hr := readXmmRm64_eq_of_agree (s := s) (m₂ := m₂) (op := src) (insnLen := insnLen) hp
      (fun a ha => hread a (by dsimp only [instEffectsBase]; simp only [hc, ↓reduceIte]; exact ha))
    rw [← hr]
    cases readXmmRm64 s src insnLen <;> exact ⟨sameNonMem_self_setMem _ _, rfl, rfl⟩

private theorem evalSseHalfMem_read_footprint (op : SseHalfMemOp) (reg : XmmReg) (addr : MemAddr)
    (insnLen : Nat) (s : State) (m₂ : Memory) (hp : SameMemPerms s.mem m₂)
    (hread : ∀ a, InReadFootprint (instEffectsBase s (evalSseHalfMem op reg addr insnLen s).state
        (.sseHalfMem op reg addr) insnLen) a → s.mem.read8 a = m₂.read8 a) :
    SameResult (evalSseHalfMem op reg addr insnLen s) (evalSseHalfMem op reg addr insnLen (s.setMem m₂)) := by
  cases op with
  | movlpsLoad | movlpdLoad | movhpsLoad | movhpdLoad =>
    all_goals
      dsimp only [evalSseHalfMem]; simp only [setMem_mem, setMem_evalAddr, setMem_readXmm, setMem_rip]
      have hr : readOpSize s.mem .Q64 (evalAddr s addr insnLen) =
          readOpSize m₂ .Q64 (evalAddr s addr insnLen) :=
        readOpSize_eq_of_agree hp (fun hcr a hsp =>
          hread a ⟨_, _, by dsimp only [instEffectsBase]; simp only [memReadEff, hcr, ↓reduceIte, List.mem_singleton], hsp⟩)
      rw [← hr]
      cases readOpSize s.mem .Q64 (evalAddr s addr insnLen) <;> exact ⟨sameNonMem_self_setMem _ _, rfl, rfl⟩
  | movlpsStore | movlpdStore | movhpsStore | movhpdStore =>
    all_goals dsimp only [evalSseHalfMem]; close_writeOpSize hp

private theorem evalSsePmovExt_read_footprint (op : SsePmovExtOp) (dst : XmmReg) (src : XmmRm)
    (insnLen : Nat) (s : State) (m₂ : Memory) (hp : SameMemPerms s.mem m₂)
    (hread : ∀ a, InReadFootprint (instEffectsBase s (evalSsePmovExt op dst src insnLen s).state
        (.ssePmovExt op dst src) insnLen) a → s.mem.read8 a = m₂.read8 a) :
    SameResult (evalSsePmovExt op dst src insnLen s) (evalSsePmovExt op dst src insnLen (s.setMem m₂)) := by
  dsimp only [evalSsePmovExt]; simp only [setMem_cpu, setMem_rip]
  by_cases hc : s.cpu.sse4_1 = true
  · simp only [hc, Bool.not_true, Bool.false_eq_true, ↓reduceIte]
    have hr : readPmovExtSrc s op src insnLen = readPmovExtSrc (s.setMem m₂) op src insnLen := by
      cases src with
      | xmm _ => rfl
      | mem addr =>
        cases op <;>
          (dsimp only [readPmovExtSrc]; simp only [SsePmovExtOp.memBytes, setMem_mem, setMem_evalAddr]
           rw [readOpSize_eq_of_agree hp (fun hcr a hsp =>
             hread a ⟨evalAddr s addr insnLen, _,
               by dsimp only [instEffectsBase]; simp [hc, SsePmovExtOp.memBytes, xmmReadEff, memReadEff, hcr], hsp⟩)])
    rw [← hr]
    cases readPmovExtSrc s op src insnLen <;> exact ⟨sameNonMem_self_setMem _ _, rfl, rfl⟩
  · have hcF : s.cpu.sse4_1 = false := Bool.eq_false_iff.mpr hc
    simp only [hcF, Bool.not_false, ↓reduceIte]; exact ⟨sameNonMem_self_setMem _ _, rfl, rfl⟩

private theorem evalPinsr_read_footprint (w : SseElemWidth) (dst : XmmReg) (src : RmOperand)
    (imm : BitVec 8) (insnLen : Nat) (s : State) (m₂ : Memory) (hp : SameMemPerms s.mem m₂)
    (hread : ∀ a, InReadFootprint (instEffectsBase s (evalPinsr w dst src imm insnLen s).state
        (.pinsr w dst src imm) insnLen) a → s.mem.read8 a = m₂.read8 a) :
    SameResult (evalPinsr w dst src imm insnLen s) (evalPinsr w dst src imm insnLen (s.setMem m₂)) := by
  dsimp only [evalPinsr]; simp only [setMem_cpu, setMem_readXmm, setMem_rip]
  by_cases hc : s.cpu.sse4_1 = true
  · simp only [hc, Bool.not_true, Bool.false_eq_true, ↓reduceIte]
    cases w with
    | b8 =>
      have hr := readRmOperand_eq_of_agree (s := s) (m₂ := m₂) (sz := .B8) (rm := src) (insnLen := insnLen) hp
        (fun a ha => hread a (by dsimp only [instEffectsBase]; simpa [hc, SseElemWidth.bytes] using ha))
      dsimp only; rw [← hr]
      cases readRmOperand s .B8 src insnLen <;> exact ⟨sameNonMem_self_setMem _ _, rfl, rfl⟩
    | d32 =>
      have hr := readRmOperand_eq_of_agree (s := s) (m₂ := m₂) (sz := .D32) (rm := src) (insnLen := insnLen) hp
        (fun a ha => hread a (by dsimp only [instEffectsBase]; simpa [hc, SseElemWidth.bytes] using ha))
      dsimp only; rw [← hr]
      cases readRmOperand s .D32 src insnLen <;> exact ⟨sameNonMem_self_setMem _ _, rfl, rfl⟩
    | q64 =>
      have hr := readRmOperand_eq_of_agree (s := s) (m₂ := m₂) (sz := .Q64) (rm := src) (insnLen := insnLen) hp
        (fun a ha => hread a (by dsimp only [instEffectsBase]; simpa [hc, SseElemWidth.bytes] using ha))
      dsimp only; rw [← hr]
      cases readRmOperand s .Q64 src insnLen <;> exact ⟨sameNonMem_self_setMem _ _, rfl, rfl⟩
  · have hcF : s.cpu.sse4_1 = false := Bool.eq_false_iff.mpr hc
    simp only [hcF, Bool.not_false, ↓reduceIte]; exact ⟨sameNonMem_self_setMem _ _, rfl, rfl⟩

private theorem evalPextr_read_footprint (w : SseElemWidth) (dst : RmOperand) (src : XmmReg)
    (imm : BitVec 8) (insnLen : Nat) (s : State) (m₂ : Memory) (hp : SameMemPerms s.mem m₂) :
    SameResult (evalPextr w dst src imm insnLen s) (evalPextr w dst src imm insnLen (s.setMem m₂)) := by
  dsimp only [evalPextr]; simp only [setMem_cpu, setMem_readXmm, setMem_rip]
  by_cases hc : s.cpu.sse4_1 = true
  · simp only [hc, Bool.not_true, Bool.false_eq_true, ↓reduceIte]
    cases dst with
    | reg _ | reg8 _ => cases w <;> exact ⟨sameNonMem_self_setMem _ _, rfl, rfl⟩
    | mem addr =>
      cases w with
      | b8 =>
        simp only [writePextrDst, writeOpSize, OpSize.bytes, setMem_mem, setMem_evalAddr,
          canWrite_eq_of_samePerms hp]
        by_cases hcw : m₂.canWrite (evalAddr s addr insnLen) 1 = true
        · simp only [hcw]; exact sameResult_pure_setMem_setRip s _ m₂ _ _
        · have hcwF := Bool.eq_false_iff.mpr hcw
          simp only [hcwF]; exact ⟨sameNonMem_self_setMem _ _, rfl, rfl⟩
      | d32 =>
        simp only [writePextrDst, writeOpSize, OpSize.bytes, setMem_mem, setMem_evalAddr,
          canWrite_eq_of_samePerms hp]
        by_cases hcw : m₂.canWrite (evalAddr s addr insnLen) 4 = true
        · simp only [hcw]; exact sameResult_pure_setMem_setRip s _ m₂ _ _
        · have hcwF := Bool.eq_false_iff.mpr hcw
          simp only [hcwF]; exact ⟨sameNonMem_self_setMem _ _, rfl, rfl⟩
      | q64 =>
        simp only [writePextrDst, writeOpSize, OpSize.bytes, setMem_mem, setMem_evalAddr,
          canWrite_eq_of_samePerms hp]
        by_cases hcw : m₂.canWrite (evalAddr s addr insnLen) 8 = true
        · simp only [hcw]; exact sameResult_pure_setMem_setRip s _ m₂ _ _
        · have hcwF := Bool.eq_false_iff.mpr hcw
          simp only [hcwF]; exact ⟨sameNonMem_self_setMem _ _, rfl, rfl⟩
  · have hcF : s.cpu.sse4_1 = false := Bool.eq_false_iff.mpr hc
    simp only [hcF, Bool.not_false, ↓reduceIte]; exact ⟨sameNonMem_self_setMem _ _, rfl, rfl⟩

private theorem evalPextrw41_read_footprint (dst : RmOperand) (src : XmmReg) (imm : BitVec 8)
    (insnLen : Nat) (s : State) (m₂ : Memory) (hp : SameMemPerms s.mem m₂) :
    SameResult (evalPextrw41 dst src imm insnLen s) (evalPextrw41 dst src imm insnLen (s.setMem m₂)) := by
  dsimp only [evalPextrw41]; simp only [setMem_cpu, setMem_readXmm, setMem_rip]
  by_cases hc : s.cpu.sse4_1 = true
  · simp only [hc, Bool.not_true, Bool.false_eq_true, ↓reduceIte]
    cases dst with
    | reg _ | reg8 _ => exact ⟨sameNonMem_self_setMem _ _, rfl, rfl⟩
    | mem addr =>
      simp only [writePextrDst, writeOpSize, OpSize.bytes, setMem_mem, setMem_evalAddr,
        canWrite_eq_of_samePerms hp]
      by_cases hcw : m₂.canWrite (evalAddr s addr insnLen) 2 = true
      · simp only [hcw]; exact sameResult_pure_setMem_setRip s _ m₂ _ _
      · have hcwF := Bool.eq_false_iff.mpr hcw
        simp only [hcwF]; exact ⟨sameNonMem_self_setMem _ _, rfl, rfl⟩
  · have hcF : s.cpu.sse4_1 = false := Bool.eq_false_iff.mpr hc
    simp only [hcF, Bool.not_false, ↓reduceIte]; exact ⟨sameNonMem_self_setMem _ _, rfl, rfl⟩

private theorem evalExtractps_read_footprint (dst : RmOperand) (src : XmmReg) (imm : BitVec 8)
    (insnLen : Nat) (s : State) (m₂ : Memory) (hp : SameMemPerms s.mem m₂) :
    SameResult (evalExtractps dst src imm insnLen s) (evalExtractps dst src imm insnLen (s.setMem m₂)) := by
  dsimp only [evalExtractps]; simp only [setMem_cpu, setMem_readXmm, setMem_rip]
  by_cases hc : s.cpu.sse4_1 = true
  · simp only [hc, Bool.not_true, Bool.false_eq_true, ↓reduceIte]
    cases dst with
    | reg _ | reg8 _ => exact ⟨sameNonMem_self_setMem _ _, rfl, rfl⟩
    | mem addr =>
      simp only [writePextrDst, writeOpSize, OpSize.bytes, setMem_mem, setMem_evalAddr,
        canWrite_eq_of_samePerms hp]
      by_cases hcw : m₂.canWrite (evalAddr s addr insnLen) 4 = true
      · simp only [hcw]; exact sameResult_pure_setMem_setRip s _ m₂ _ _
      · have hcwF := Bool.eq_false_iff.mpr hcw
        simp only [hcwF]; exact ⟨sameNonMem_self_setMem _ _, rfl, rfl⟩
  · have hcF : s.cpu.sse4_1 = false := Bool.eq_false_iff.mpr hc
    simp only [hcF, Bool.not_false, ↓reduceIte]; exact ⟨sameNonMem_self_setMem _ _, rfl, rfl⟩

private theorem evalInsertps_read_footprint (dst : XmmReg) (src : XmmRm) (imm : BitVec 8)
    (insnLen : Nat) (s : State) (m₂ : Memory) (hp : SameMemPerms s.mem m₂)
    (hread : ∀ a, InReadFootprint (instEffectsBase s (evalInsertps dst src imm insnLen s).state
        (.insertps dst src imm) insnLen) a → s.mem.read8 a = m₂.read8 a) :
    SameResult (evalInsertps dst src imm insnLen s) (evalInsertps dst src imm insnLen (s.setMem m₂)) := by
  dsimp only [evalInsertps]; simp only [setMem_cpu, setMem_readXmm, setMem_rip]
  by_cases hc : s.cpu.sse4_1 = true
  · simp only [hc, Bool.not_true, Bool.false_eq_true, ↓reduceIte]
    cases src with
    | xmm _ => exact ⟨sameNonMem_self_setMem _ _, rfl, rfl⟩
    | mem addr =>
      have hr : readOpSize s.mem .D32 (evalAddr s addr insnLen) =
          readOpSize m₂ .D32 (evalAddr s addr insnLen) :=
        readOpSize_eq_of_agree hp (fun hcr a hsp =>
          hread a ⟨_, _, by dsimp only [instEffectsBase]; simp [hc, xmmReadEff, memReadEff, hcr], hsp⟩)
      simp only [setMem_mem, setMem_evalAddr]; rw [← hr]
      cases readOpSize s.mem .D32 (evalAddr s addr insnLen) <;> exact ⟨sameNonMem_self_setMem _ _, rfl, rfl⟩
  · have hcF : s.cpu.sse4_1 = false := Bool.eq_false_iff.mpr hc
    simp only [hcF, Bool.not_false, ↓reduceIte]; exact ⟨sameNonMem_self_setMem _ _, rfl, rfl⟩

private theorem evalMovnt128_read_footprint (kind : Movnt128Kind) (addr : MemAddr) (src : XmmReg)
    (insnLen : Nat) (s : State) (m₂ : Memory) (hp : SameMemPerms s.mem m₂) :
    SameResult (evalMovnt128 kind addr src insnLen s) (evalMovnt128 kind addr src insnLen (s.setMem m₂)) := by
  dsimp only [evalMovnt128]; simp only [setMem_mem, setMem_evalAddr, setMem_readXmm, setMem_rip, writeMem128, canWrite_eq_of_samePerms hp]
  by_cases hmis : (true && (evalAddr s addr insnLen &&& 0xf#64) != 0#64) = true
  · simp only [hmis, ↓reduceIte]; exact ⟨sameNonMem_self_setMem _ _, rfl, rfl⟩
  · have hmisF : (true && (evalAddr s addr insnLen &&& 0xf#64) != 0#64) = false := Bool.eq_false_iff.mpr hmis
    simp only [hmisF, Bool.false_eq_true, ↓reduceIte]
    by_cases hcw : m₂.canWrite (evalAddr s addr insnLen) 16 = true
    · simp only [hcw]; exact sameResult_pure_setMem_setRip s _ m₂ _ _
    · have hcwF := Bool.eq_false_iff.mpr hcw
      simp only [hcwF]; exact ⟨sameNonMem_self_setMem _ _, rfl, rfl⟩

private theorem evalMovntdqa_read_footprint (dst : XmmReg) (addr : MemAddr)
    (insnLen : Nat) (s : State) (m₂ : Memory) (hp : SameMemPerms s.mem m₂)
    (hread : ∀ a, InReadFootprint (instEffectsBase s (evalMovntdqa dst addr insnLen s).state
        (.movntdqa dst addr) insnLen) a → s.mem.read8 a = m₂.read8 a) :
    SameResult (evalMovntdqa dst addr insnLen s) (evalMovntdqa dst addr insnLen (s.setMem m₂)) := by
  dsimp only [evalMovntdqa]; simp only [setMem_cpu, setMem_mem, setMem_evalAddr, setMem_rip]
  by_cases hc : s.cpu.sse4_1 = true
  · simp only [hc, Bool.not_true, Bool.false_eq_true, ↓reduceIte]
    have hr : readMem128 s.mem (evalAddr s addr insnLen) true =
        readMem128 m₂ (evalAddr s addr insnLen) true :=
      readMem128_eq_of_agree hp (fun hnotMis hcr a hsp => by
        have hal : ((evalAddr s addr insnLen &&& 15#64) == 0#64) = true := by
          simp only [Bool.true_and, bne, Bool.not_eq_false'] at hnotMis
          exact hnotMis
        exact hread a ⟨_, _, by dsimp only [instEffectsBase]; simp [hc, hal, memReadEff, hcr], hsp⟩)
    rw [← hr]
    cases readMem128 s.mem (evalAddr s addr insnLen) true <;> exact ⟨sameNonMem_self_setMem _ _, rfl, rfl⟩
  · have hcF : s.cpu.sse4_1 = false := Bool.eq_false_iff.mpr hc
    simp only [hcF, Bool.not_false, ↓reduceIte]; exact ⟨sameNonMem_self_setMem _ _, rfl, rfl⟩

private theorem evalCrc32_read_footprint (dstSz srcSz : OpSize) (dst : Reg64) (src : RmOperand)
    (insnLen : Nat) (s : State) (m₂ : Memory) (hp : SameMemPerms s.mem m₂)
    (hread : ∀ a, InReadFootprint (instEffectsBase s (evalCrc32 dstSz srcSz dst src insnLen s).state
        (.crc32 dstSz srcSz dst src) insnLen) a → s.mem.read8 a = m₂.read8 a) :
    SameResult (evalCrc32 dstSz srcSz dst src insnLen s) (evalCrc32 dstSz srcSz dst src insnLen (s.setMem m₂)) := by
  dsimp only [evalCrc32]; simp only [setMem_cpu, setMem_readReg32, setMem_rip]
  by_cases hc : s.cpu.sse4_2 = true
  · simp only [hc, Bool.not_true, Bool.false_eq_true, ↓reduceIte]
    have hr := readRmOperand_eq_of_agree (s := s) (m₂ := m₂) (sz := srcSz) (rm := src) (insnLen := insnLen) hp
      (fun a ha => hread a (by dsimp only [instEffectsBase]; simpa [hc] using ha))
    rw [← hr]
    cases readRmOperand s srcSz src insnLen <;> exact ⟨sameNonMem_self_setMem _ _, rfl, rfl⟩
  · have hcF : s.cpu.sse4_2 = false := Bool.eq_false_iff.mpr hc
    simp only [hcF, Bool.not_false, ↓reduceIte]; exact ⟨sameNonMem_self_setMem _ _, rfl, rfl⟩

private theorem evalPcmpStr_read_footprint (kind : PcmpStrKind) (dst : XmmReg) (src : XmmRm)
    (imm : BitVec 8) (insnLen : Nat) (s : State) (m₂ : Memory) (hp : SameMemPerms s.mem m₂)
    (hread : ∀ a, InReadFootprint (instEffectsBase s (evalPcmpStr kind dst src imm insnLen s).state
        (.pcmpStr kind dst src imm) insnLen) a → s.mem.read8 a = m₂.read8 a) :
    SameResult (evalPcmpStr kind dst src imm insnLen s) (evalPcmpStr kind dst src imm insnLen (s.setMem m₂)) := by
  dsimp only [evalPcmpStr]; simp only [setMem_cpu, setMem_readXmm, setMem_readReg64, setMem_rflags, setMem_rip]
  by_cases hc : s.cpu.sse4_2 = true
  · simp only [hc, Bool.not_true, Bool.false_eq_true, ↓reduceIte]
    have hr := readXmmRm128_eq_of_agree (s := s) (m₂ := m₂) (op := src) (insnLen := insnLen)
      (align16 := false) hp
      (fun a ha => hread a (by dsimp only [instEffectsBase]; simpa [hc] using inReadFootprint_append_left (e₂ := [.varTime]) ha))
    rw [← hr]
    cases readXmmRm128 s src insnLen false with
    | error _ => exact ⟨sameNonMem_self_setMem _ _, rfl, rfl⟩
    | ok _ => cases kind <;> exact ⟨sameNonMem_self_setMem _ _, rfl, rfl⟩
  · have hcF : s.cpu.sse4_2 = false := Bool.eq_false_iff.mpr hc
    simp only [hcF, Bool.not_false, ↓reduceIte]; exact ⟨sameNonMem_self_setMem _ _, rfl, rfl⟩

private theorem evalSsePackedIntExt_read_footprint (op : SsePackedIntExtOp) (dst : XmmReg)
    (src : XmmRm) (insnLen : Nat) (s : State) (m₂ : Memory) (hp : SameMemPerms s.mem m₂)
    (hread : ∀ a, InReadFootprint (instEffectsBase s (evalSsePackedIntExt op dst src insnLen s).state
        (.ssePackedIntExt op dst src) insnLen) a → s.mem.read8 a = m₂.read8 a) :
    SameResult (evalSsePackedIntExt op dst src insnLen s) (evalSsePackedIntExt op dst src insnLen (s.setMem m₂)) := by
  dsimp only [evalSsePackedIntExt]; simp only [setMem_cpu, setMem_readXmm, setMem_rip]
  by_cases hc : op.isEnabled s.cpu = true
  · simp only [hc, Bool.not_true, Bool.false_eq_true, ↓reduceIte]
    have hr := readXmmRm128_eq_of_agree (s := s) (m₂ := m₂) (op := src) (insnLen := insnLen)
      (align16 := true) hp (fun a ha => hread a (by dsimp only [instEffectsBase]; simpa [hc] using ha))
    rw [← hr]
    cases readXmmRm128 s src insnLen true <;> exact ⟨sameNonMem_self_setMem _ _, rfl, rfl⟩
  · have hcF : op.isEnabled s.cpu = false := Bool.eq_false_iff.mpr hc
    simp only [hcF, Bool.not_false, ↓reduceIte]; exact ⟨sameNonMem_self_setMem _ _, rfl, rfl⟩

private theorem evalLddqu_read_footprint (dst : XmmReg) (addr : MemAddr) (insnLen : Nat)
    (s : State) (m₂ : Memory) (hp : SameMemPerms s.mem m₂)
    (hread : ∀ a, InReadFootprint (instEffectsBase s (evalLddqu dst addr insnLen s).state
        (.lddqu dst addr) insnLen) a → s.mem.read8 a = m₂.read8 a) :
    SameResult (evalLddqu dst addr insnLen s) (evalLddqu dst addr insnLen (s.setMem m₂)) := by
  dsimp only [evalLddqu]; simp only [setMem_cpu, setMem_mem, setMem_evalAddr, setMem_rip]
  by_cases hc : s.cpu.sse3 = true
  · simp only [hc, Bool.not_true, Bool.false_eq_true, ↓reduceIte]
    have hr : readMem128 s.mem (evalAddr s addr insnLen) false =
        readMem128 m₂ (evalAddr s addr insnLen) false :=
      readMem128_eq_of_agree hp (fun _ hcr a hsp =>
        hread a ⟨_, _, by dsimp only [instEffectsBase]; simp [hc, memReadEff, hcr], hsp⟩)
    rw [← hr]
    cases readMem128 s.mem (evalAddr s addr insnLen) false <;> exact ⟨sameNonMem_self_setMem _ _, rfl, rfl⟩
  · have hcF : s.cpu.sse3 = false := Bool.eq_false_iff.mpr hc
    simp only [hcF, Bool.not_false, ↓reduceIte]; exact ⟨sameNonMem_self_setMem _ _, rfl, rfl⟩

private theorem evalPalignr_read_footprint (dst : XmmReg) (src : XmmRm) (imm : BitVec 8)
    (insnLen : Nat) (s : State) (m₂ : Memory) (hp : SameMemPerms s.mem m₂)
    (hread : ∀ a, InReadFootprint (instEffectsBase s (evalPalignr dst src imm insnLen s).state
        (.palignr dst src imm) insnLen) a → s.mem.read8 a = m₂.read8 a) :
    SameResult (evalPalignr dst src imm insnLen s) (evalPalignr dst src imm insnLen (s.setMem m₂)) := by
  dsimp only [evalPalignr]; simp only [setMem_cpu, setMem_readXmm, setMem_rip]
  by_cases hc : s.cpu.ssse3 = true
  · simp only [hc, Bool.not_true, Bool.false_eq_true, ↓reduceIte]
    have hr := readXmmRm128_eq_of_agree (s := s) (m₂ := m₂) (op := src) (insnLen := insnLen)
      (align16 := true) hp (fun a ha => hread a (by dsimp only [instEffectsBase]; simpa [hc] using ha))
    rw [← hr]
    cases readXmmRm128 s src insnLen true <;> exact ⟨sameNonMem_self_setMem _ _, rfl, rfl⟩
  · have hcF : s.cpu.ssse3 = false := Bool.eq_false_iff.mpr hc
    simp only [hcF, Bool.not_false, ↓reduceIte]; exact ⟨sameNonMem_self_setMem _ _, rfl, rfl⟩

private theorem evalSseBlendImm_read_footprint (op : SseBlendImmOp) (dst : XmmReg) (src : XmmRm)
    (imm : BitVec 8) (insnLen : Nat) (s : State) (m₂ : Memory) (hp : SameMemPerms s.mem m₂)
    (hread : ∀ a, InReadFootprint (instEffectsBase s (evalSseBlendImm op dst src imm insnLen s).state
        (.sseBlendImm op dst src imm) insnLen) a → s.mem.read8 a = m₂.read8 a) :
    SameResult (evalSseBlendImm op dst src imm insnLen s) (evalSseBlendImm op dst src imm insnLen (s.setMem m₂)) := by
  dsimp only [evalSseBlendImm]; simp only [setMem_cpu, setMem_readXmm, setMem_rip]
  by_cases hc : s.cpu.sse4_1 = true
  · simp only [hc, Bool.not_true, Bool.false_eq_true, ↓reduceIte]
    have hr := readXmmRm128_eq_of_agree (s := s) (m₂ := m₂) (op := src) (insnLen := insnLen)
      (align16 := true) hp (fun a ha => hread a (by dsimp only [instEffectsBase]; simpa [hc] using ha))
    rw [← hr]
    cases readXmmRm128 s src insnLen true <;> exact ⟨sameNonMem_self_setMem _ _, rfl, rfl⟩
  · have hcF : s.cpu.sse4_1 = false := Bool.eq_false_iff.mpr hc
    simp only [hcF, Bool.not_false, ↓reduceIte]; exact ⟨sameNonMem_self_setMem _ _, rfl, rfl⟩

private theorem evalSseBlendVar_read_footprint (op : SseBlendVarOp) (dst : XmmReg) (src : XmmRm)
    (insnLen : Nat) (s : State) (m₂ : Memory) (hp : SameMemPerms s.mem m₂)
    (hread : ∀ a, InReadFootprint (instEffectsBase s (evalSseBlendVar op dst src insnLen s).state
        (.sseBlendVar op dst src) insnLen) a → s.mem.read8 a = m₂.read8 a) :
    SameResult (evalSseBlendVar op dst src insnLen s) (evalSseBlendVar op dst src insnLen (s.setMem m₂)) := by
  dsimp only [evalSseBlendVar]; simp only [setMem_cpu, setMem_readXmm, setMem_rip]
  by_cases hc : s.cpu.sse4_1 = true
  · simp only [hc, Bool.not_true, Bool.false_eq_true, ↓reduceIte]
    have hr := readXmmRm128_eq_of_agree (s := s) (m₂ := m₂) (op := src) (insnLen := insnLen)
      (align16 := true) hp (fun a ha => hread a (by dsimp only [instEffectsBase]; simpa [hc] using ha))
    rw [← hr]
    cases readXmmRm128 s src insnLen true <;> exact ⟨sameNonMem_self_setMem _ _, rfl, rfl⟩
  · have hcF : s.cpu.sse4_1 = false := Bool.eq_false_iff.mpr hc
    simp only [hcF, Bool.not_false, ↓reduceIte]; exact ⟨sameNonMem_self_setMem _ _, rfl, rfl⟩

private theorem evalPtest_read_footprint (dst : XmmReg) (src : XmmRm)
    (insnLen : Nat) (s : State) (m₂ : Memory) (hp : SameMemPerms s.mem m₂)
    (hread : ∀ a, InReadFootprint (instEffectsBase s (evalPtest dst src insnLen s).state
        (.ptest dst src) insnLen) a → s.mem.read8 a = m₂.read8 a) :
    SameResult (evalPtest dst src insnLen s) (evalPtest dst src insnLen (s.setMem m₂)) := by
  dsimp only [evalPtest]; simp only [setMem_cpu, setMem_readXmm, setMem_rflags, setMem_rip]
  by_cases hc : s.cpu.sse4_1 = true
  · simp only [hc, Bool.not_true, Bool.false_eq_true, ↓reduceIte]
    have hr := readXmmRm128_eq_of_agree (s := s) (m₂ := m₂) (op := src) (insnLen := insnLen)
      (align16 := true) hp (fun a ha => hread a (by dsimp only [instEffectsBase]; simpa [hc] using ha))
    rw [← hr]
    cases readXmmRm128 s src insnLen true <;> exact ⟨sameNonMem_self_setMem _ _, rfl, rfl⟩
  · have hcF : s.cpu.sse4_1 = false := Bool.eq_false_iff.mpr hc
    simp only [hcF, Bool.not_false, ↓reduceIte]; exact ⟨sameNonMem_self_setMem _ _, rfl, rfl⟩

private theorem evalMovnti_read_footprint (sz : OpSize) (addr : MemAddr) (src : Reg64)
    (insnLen : Nat) (s : State) (m₂ : Memory) (hp : SameMemPerms s.mem m₂) :
    SameResult (evalMovnti sz addr src insnLen s) (evalMovnti sz addr src insnLen (s.setMem m₂)) := by
  dsimp only [evalMovnti]; simp only [setMem_readRegSize, setMem_mem, setMem_evalAddr, setMem_rip]
  close_writeOpSize hp

private theorem writeRmOperand_sameNonMem_cases {s : State} {m₂ : Memory} (hp : SameMemPerms s.mem m₂)
    (sz : OpSize) (rm : RmOperand) (v : BitVec 64) (insnLen : Nat) :
    (∃ msg, writeRmOperand s sz rm v insnLen = .error msg ∧ writeRmOperand (s.setMem m₂) sz rm v insnLen = .error msg) ∨
    (∃ s1 s2, writeRmOperand s sz rm v insnLen = .ok s1 ∧ writeRmOperand (s.setMem m₂) sz rm v insnLen = .ok s2 ∧
      SameNonMem s1 s2 ∧ ∀ a, s1.mem.perm a = s2.mem.perm a) := by
  have hw := writeRmOperand_sameNonMem (s := s) (m₂ := m₂) (sz := sz) (rm := rm) (v := v) (insnLen := insnLen) hp
  cases h1 : writeRmOperand s sz rm v insnLen <;>
  cases h2 : writeRmOperand (s.setMem m₂) sz rm v insnLen <;>
  rw [h1, h2] at hw
  · subst hw; exact Or.inl ⟨_, rfl, rfl⟩
  · exact False.elim hw
  · exact False.elim hw
  · exact Or.inr ⟨_, _, rfl, rfl, hw.1, hw.2⟩

private theorem writeRmOperand_sameNonMem_perm_cases {s1 s2 : State}
    (hnm : SameNonMem s1 s2) (hp : ∀ a, s1.mem.perm a = s2.mem.perm a)
    (sz : OpSize) (rm : RmOperand) (v : BitVec 64) (insnLen : Nat) :
    (∃ msg, writeRmOperand s1 sz rm v insnLen = .error msg ∧ writeRmOperand s2 sz rm v insnLen = .error msg) ∨
    (∃ s3 s4, writeRmOperand s1 sz rm v insnLen = .ok s3 ∧ writeRmOperand s2 sz rm v insnLen = .ok s4 ∧
      SameNonMem s3 s4) := by
  have hw := writeRmOperand_sameNonMem_perm (sz := sz) (rm := rm) (v := v) (insnLen := insnLen) hnm hp
  cases h1 : writeRmOperand s1 sz rm v insnLen <;>
  cases h2 : writeRmOperand s2 sz rm v insnLen <;>
  rw [h1, h2] at hw
  · subst hw; exact Or.inl ⟨_, rfl, rfl⟩
  · exact False.elim hw
  · exact False.elim hw
  · exact Or.inr ⟨_, _, rfl, rfl, hw⟩

private theorem setMem_mulDiv (op : MulDivOp) (sz : OpSize) (src : RmOperand) (insnLen : Nat) (s : State) (m₂ : Memory) (hp : SameMemPerms s.mem m₂)
    (hread : ∀ a, InReadFootprint (instEffectsBase s (execInstPure (.mulDiv op sz src) insnLen s).state (.mulDiv op sz src) insnLen) a →
      s.mem.read8 a = m₂.read8 a) :
    SameResult (execInstPure (.mulDiv op sz src) insnLen s) (execInstPure (.mulDiv op sz src) insnLen (s.setMem m₂)) := by
  have hr : readRmOperand s sz src insnLen = readRmOperand (s.setMem m₂) sz src insnLen := by
    apply readRmOperand_eq_of_agree hp
    intro a ha; apply hread a
    cases op with
    | mul | imul1 => exact ha
    | div | idiv =>
      all_goals
        cases hro : readRmOperand s sz src insnLen with
        | error _ => dsimp only [instEffectsBase]; simp only [hro]; exact ha
        | ok _ => dsimp only [instEffectsBase]; simp only [hro]; exact inReadFootprint_append_left ha
  dsimp -zeta only [execInstPure, execInstWithSvc, evalMulDiv]
  rw [← hr]
  cases readRmOperand s sz src insnLen with
  | error _ => exact ⟨sameNonMem_self_setMem _ _, rfl, rfl⟩
  | ok rhs =>
    dsimp -zeta only [setMem_readReg16, setMem_rflags, setMem_rip]
    simp -zeta only [setMem_readRegSize]
    cases op with
    | mul | imul1 =>
      all_goals
        cases sz with
        | B8 => exact ⟨snm_setRip (snm_setRFlags (snm_writeReg16 (sameNonMem_self_setMem s m₂) _ _) _) _, rfl, rfl⟩
        | W16 => exact ⟨snm_setRip (snm_setRFlags (snm_writeReg16 (snm_writeReg16 (sameNonMem_self_setMem s m₂) _ _) _ _) _) _, rfl, rfl⟩
        | D32 => exact ⟨snm_setRip (snm_setRFlags (snm_writeReg32 (snm_writeReg32 (sameNonMem_self_setMem s m₂) _ _) _ _) _) _, rfl, rfl⟩
        | Q64 => exact ⟨snm_setRip (snm_setRFlags (snm_writeReg64 (snm_writeReg64 (sameNonMem_self_setMem s m₂) _ _) _ _) _) _, rfl, rfl⟩
    | div =>
      dsimp -zeta only []
      apply sameNonMem_ite; intro _
      cases sz with
      | B8 =>
        dsimp -zeta only []
        apply sameNonMem_ite; intro _
        exact ⟨snm_setRip (snm_writeReg16 (sameNonMem_self_setMem s m₂) _ _) _, rfl, rfl⟩
      | W16 =>
        dsimp -zeta only []
        apply sameNonMem_ite; intro _
        exact ⟨snm_setRip (snm_writeReg16 (snm_writeReg16 (sameNonMem_self_setMem s m₂) _ _) _ _) _, rfl, rfl⟩
      | D32 =>
        dsimp -zeta only []
        apply sameNonMem_ite; intro _
        exact ⟨snm_setRip (snm_writeReg32 (snm_writeReg32 (sameNonMem_self_setMem s m₂) _ _) _ _) _, rfl, rfl⟩
      | Q64 =>
        dsimp -zeta only []
        apply sameNonMem_ite; intro _
        exact ⟨snm_setRip (snm_writeReg64 (snm_writeReg64 (sameNonMem_self_setMem s m₂) _ _) _ _) _, rfl, rfl⟩
    | idiv =>
      dsimp -zeta only []
      apply sameNonMem_ite; intro _
      cases sz with
      | B8 =>
        dsimp -zeta only []
        apply sameNonMem_ite; intro _
        exact ⟨snm_setRip (snm_writeReg16 (sameNonMem_self_setMem s m₂) _ _) _, rfl, rfl⟩
      | W16 =>
        dsimp -zeta only []
        apply sameNonMem_ite; intro _
        exact ⟨snm_setRip (snm_writeReg16 (snm_writeReg16 (sameNonMem_self_setMem s m₂) _ _) _ _) _, rfl, rfl⟩
      | D32 =>
        dsimp -zeta only []
        apply sameNonMem_ite; intro _
        exact ⟨snm_setRip (snm_writeReg32 (snm_writeReg32 (sameNonMem_self_setMem s m₂) _ _) _ _) _, rfl, rfl⟩
      | Q64 =>
        dsimp -zeta only []
        apply sameNonMem_ite; intro _
        exact ⟨snm_setRip (snm_writeReg64 (snm_writeReg64 (sameNonMem_self_setMem s m₂) _ _) _ _) _, rfl, rfl⟩

private theorem setMem_xchg (sz : OpSize) (dst : RmOperand) (src : RmOperand) (insnLen : Nat) (s : State) (m₂ : Memory) (hp : SameMemPerms s.mem m₂)
    (hread : ∀ a, InReadFootprint (instEffectsBase s (execInstPure (.xchg sz dst src) insnLen s).state (.xchg sz dst src) insnLen) a →
      s.mem.read8 a = m₂.read8 a) :
    SameResult (execInstPure (.xchg sz dst src) insnLen s) (execInstPure (.xchg sz dst src) insnLen (s.setMem m₂)) := by
  dsimp -zeta only [execInstPure, execInstWithSvc]
  cases hd1 : readRmOperand s sz dst insnLen with
  | error e₁ =>
    have hd2 := readRmOperand_error_samePerms hp hd1
    rw [hd2]; exact ⟨sameNonMem_self_setMem _ _, rfl, rfl⟩
  | ok vDst =>
    cases hs1 : readRmOperand s sz src insnLen with
    | error e₁ =>
      have hs2 := readRmOperand_error_samePerms hp hs1
      rcases readRmOperand_ok_samePerms hp hd1 with ⟨vd', hd2⟩
      rw [hd2, hs2]; exact ⟨sameNonMem_self_setMem _ _, rfl, rfl⟩
    | ok vSrc =>
      have hdstR : readRmOperand s sz dst insnLen = readRmOperand (s.setMem m₂) sz dst insnLen := by
        apply readRmOperand_eq_of_agree hp
        intro a ha; apply hread a
        cases dst with
        | reg _ | reg8 _ => rcases ha with ⟨_, _, hm, _⟩; cases hm
        | mem a1 =>
          cases src with
          | reg _ | reg8 _ =>
            exact (inReadFootprint_rmRmwEff_iff s insnLen sz.bytes (.mem a1) a).mpr ha
          | mem a2 =>
            have hcr1 : s.mem.canRead (evalAddr s a1 insnLen) sz.bytes = true := readRmOperand_ok_canRead hd1 a1 rfl
            have hcr2 : s.mem.canRead (evalAddr s a2 insnLen) sz.bytes = true := readRmOperand_ok_canRead hs1 a2 rfl
            rcases ha with ⟨ea, n, hmem, hsp⟩
            simp only [rmReadEff, memReadEff, hcr1, ↓reduceIte, List.mem_singleton, AsmCore.Effect.memRead.injEq] at hmem
            rcases hmem with ⟨rfl, rfl⟩
            exact ⟨_, _, by dsimp only [instEffectsBase]; simp only [hcr1, hcr2, Bool.and_self, ↓reduceIte, List.mem_append, List.mem_cons, true_or], hsp⟩
      have hsrcR : readRmOperand s sz src insnLen = readRmOperand (s.setMem m₂) sz src insnLen := by
        apply readRmOperand_eq_of_agree hp
        intro a ha; apply hread a
        cases src with
        | reg _ | reg8 _ => rcases ha with ⟨_, _, hm, _⟩; cases hm
        | mem a2 =>
          cases dst with
          | reg _ | reg8 _ =>
            exact (inReadFootprint_rmRmwEff_iff s insnLen sz.bytes (.mem a2) a).mpr ha
          | mem a1 =>
            have hcr1 : s.mem.canRead (evalAddr s a1 insnLen) sz.bytes = true := readRmOperand_ok_canRead hd1 a1 rfl
            have hcr2 : s.mem.canRead (evalAddr s a2 insnLen) sz.bytes = true := readRmOperand_ok_canRead hs1 a2 rfl
            rcases ha with ⟨ea, n, hmem, hsp⟩
            simp only [rmReadEff, memReadEff, hcr2, ↓reduceIte, List.mem_singleton, AsmCore.Effect.memRead.injEq] at hmem
            rcases hmem with ⟨rfl, rfl⟩
            exact ⟨_, _, by dsimp only [instEffectsBase]; simp only [hcr1, hcr2, Bool.and_self, ↓reduceIte, List.mem_append, List.mem_cons, true_or, or_true], hsp⟩
      rw [hd1] at hdstR; rw [hs1] at hsrcR
      rw [← hdstR, ← hsrcR]
      dsimp only [setMem_rip]
      cases dst with
      | mem a1 =>
        dsimp only []
        rcases writeRmOperand_sameNonMem_cases hp sz (.mem a1) vSrc insnLen with ⟨msg, h1, h2⟩ | ⟨s1, s2, h1, h2, hnm, hp'⟩
        · rw [h1, h2]; exact ⟨sameNonMem_self_setMem _ _, rfl, rfl⟩
        · rw [h1, h2]; dsimp only []
          rcases writeRmOperand_sameNonMem_perm_cases hnm hp' sz src vDst insnLen with ⟨msg, h3, h4⟩ | ⟨s3, s4, h3, h4, hnm2⟩
          · rw [h3, h4]; exact ⟨sameNonMem_self_setMem _ _, rfl, rfl⟩
          · rw [h3, h4]; exact ⟨snm_setRip hnm2 _, rfl, rfl⟩
      | reg r =>
        cases src with
        | mem a2 =>
          dsimp only []
          rcases writeRmOperand_sameNonMem_cases hp sz (.mem a2) vDst insnLen with ⟨msg, h1, h2⟩ | ⟨s1, s2, h1, h2, hnm, hp'⟩
          · rw [h1, h2]; exact ⟨sameNonMem_self_setMem _ _, rfl, rfl⟩
          · rw [h1, h2]; dsimp only []
            rcases writeRmOperand_sameNonMem_perm_cases hnm hp' sz (.reg r) vSrc insnLen with ⟨msg, h3, h4⟩ | ⟨s3, s4, h3, h4, hnm2⟩
            · rw [h3, h4]; exact ⟨sameNonMem_self_setMem _ _, rfl, rfl⟩
            · rw [h3, h4]; exact ⟨snm_setRip hnm2 _, rfl, rfl⟩
        | reg r2 =>
          dsimp only [writeRmOperand]
          exact ⟨snm_setRip (snm_writeRegSize (snm_writeRegSize (sameNonMem_self_setMem s m₂) sz r vSrc) sz r2 vDst) _, rfl, rfl⟩
        | reg8 r2 =>
          dsimp only [writeRmOperand]
          exact ⟨snm_setRip (snm_writeReg8 (snm_writeRegSize (sameNonMem_self_setMem s m₂) sz r vSrc) r2 _) _, rfl, rfl⟩
      | reg8 r =>
        cases src with
        | mem a2 =>
          dsimp only []
          rcases writeRmOperand_sameNonMem_cases hp sz (.mem a2) vDst insnLen with ⟨msg, h1, h2⟩ | ⟨s1, s2, h1, h2, hnm, hp'⟩
          · rw [h1, h2]; exact ⟨sameNonMem_self_setMem _ _, rfl, rfl⟩
          · rw [h1, h2]; dsimp only []
            rcases writeRmOperand_sameNonMem_perm_cases hnm hp' sz (.reg8 r) vSrc insnLen with ⟨msg, h3, h4⟩ | ⟨s3, s4, h3, h4, hnm2⟩
            · rw [h3, h4]; exact ⟨sameNonMem_self_setMem _ _, rfl, rfl⟩
            · rw [h3, h4]; exact ⟨snm_setRip hnm2 _, rfl, rfl⟩
        | reg r2 =>
          dsimp only [writeRmOperand]
          exact ⟨snm_setRip (snm_writeRegSize (snm_writeReg8 (sameNonMem_self_setMem s m₂) r _) sz r2 vDst) _, rfl, rfl⟩
        | reg8 r2 =>
          dsimp only [writeRmOperand]
          exact ⟨snm_setRip (snm_writeReg8 (snm_writeReg8 (sameNonMem_self_setMem s m₂) r _) r2 _) _, rfl, rfl⟩

private theorem setMem_test (sz : OpSize) (lhs : RmOperand) (rhs : Operand) (insnLen : Nat) (s : State) (m₂ : Memory) (hp : SameMemPerms s.mem m₂)
    (hread : ∀ a, InReadFootprint (instEffectsBase s (execInstPure (.test sz lhs rhs) insnLen s).state (.test sz lhs rhs) insnLen) a →
      s.mem.read8 a = m₂.read8 a) :
    SameResult (execInstPure (.test sz lhs rhs) insnLen s) (execInstPure (.test sz lhs rhs) insnLen (s.setMem m₂)) := by
  cases hl1 : readRmOperand s sz lhs insnLen with
  | error e₁ =>
    have hl2 := readRmOperand_error_samePerms hp hl1
    dsimp only [execInstPure, execInstWithSvc]; dsimp only [evalTest]; simp [hl1, hl2]
  | ok va =>
    cases hr1 : readOperand s sz rhs insnLen with
    | error e₁ =>
      have hr2 := readOperand_error_samePerms hp hr1
      rcases readRmOperand_ok_samePerms hp hl1 with ⟨va', hl2⟩
      dsimp only [execInstPure, execInstWithSvc]; dsimp only [evalTest]; simp [hl1, hr1, hl2, hr2]
    | ok vb =>
      have hlEq : readRmOperand s sz lhs insnLen = readRmOperand (s.setMem m₂) sz lhs insnLen := by
        apply readRmOperand_eq_of_agree hp
        intro a ha; apply hread a
        cases lhs with
        | reg _ | reg8 _ => simp [rmReadEff, InReadFootprint] at ha
        | mem la =>
          have hcr : s.mem.canRead (evalAddr s la insnLen) sz.bytes = true := readRmOperand_ok_canRead hl1 la rfl
          rcases ha with ⟨ea, n, hmem, hsp⟩
          simp only [rmReadEff, memReadEff, hcr, ↓reduceIte, List.mem_singleton, AsmCore.Effect.memRead.injEq] at hmem
          rcases hmem with ⟨rfl, rfl⟩
          exact ⟨_, _, by dsimp only [instEffectsBase]; simp [hcr], hsp⟩
      have hrEq : readOperand s sz rhs insnLen = readOperand (s.setMem m₂) sz rhs insnLen := by
        apply readOperand_eq_of_agree hp
        intro a ha; apply hread a
        cases lhs with
        | reg _ | reg8 _ => dsimp only [instEffectsBase]; simpa using ha
        | mem la =>
          have hcr : s.mem.canRead (evalAddr s la insnLen) sz.bytes = true := readRmOperand_ok_canRead hl1 la rfl
          dsimp only [instEffectsBase]; simpa [hcr] using inReadFootprint_cons ha
      rw [hl1] at hlEq; rw [hr1] at hrEq
      dsimp only [execInstPure, execInstWithSvc, evalTest]
      simp only [hl1, hr1, ← hlEq, ← hrEq, setMem_rflags, setMem_rip]
      exact ⟨⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩, rfl, rfl⟩

private theorem setMem_xchgMem (sz : OpSize) (addr : MemAddr) (reg : RmOperand) (insnLen : Nat) (s : State) (m₂ : Memory) (hp : SameMemPerms s.mem m₂)
    (hread : ∀ a, InReadFootprint (instEffectsBase s (execInstPure (.xchgMem sz addr reg) insnLen s).state (.xchgMem sz addr reg) insnLen) a →
      s.mem.read8 a = m₂.read8 a) :
    SameResult (execInstPure (.xchgMem sz addr reg) insnLen s) (execInstPure (.xchgMem sz addr reg) insnLen (s.setMem m₂)) := by
  cases hd1 : readRmOperand s sz (.mem addr) insnLen with
  | error e₁ =>
    have hd2 := readRmOperand_error_samePerms hp hd1
    dsimp only [execInstPure, execInstWithSvc]; simp [hd1, hd2]
  | ok vMem =>
    cases hs1 : readRmOperand s sz reg insnLen with
    | error e₁ =>
      have hs2 := readRmOperand_error_samePerms hp hs1
      rcases readRmOperand_ok_samePerms hp hd1 with ⟨vm', hd2⟩
      dsimp only [execInstPure, execInstWithSvc]; simp [hd1, hs1, hd2, hs2]
    | ok vReg =>
      have hcr1 : s.mem.canRead (evalAddr s addr insnLen) sz.bytes = true := readRmOperand_ok_canRead hd1 addr rfl
      have hdstR : readRmOperand s sz (.mem addr) insnLen = readRmOperand (s.setMem m₂) sz (.mem addr) insnLen := by
        apply readRmOperand_eq_of_agree hp
        intro a ha; apply hread a
        cases reg with
        | reg _ | reg8 _ =>
          dsimp only [instEffectsBase]; simpa [rmRmwEff] using (inReadFootprint_rmRmwEff_iff s insnLen sz.bytes (.mem addr) a).mpr ha
        | mem regAddr =>
          have hcr2 : s.mem.canRead (evalAddr s regAddr insnLen) sz.bytes = true := readRmOperand_ok_canRead hs1 regAddr rfl
          rcases ha with ⟨ea, n, hmem, hsp⟩
          simp only [rmReadEff, memReadEff, hcr1, ↓reduceIte, List.mem_singleton, AsmCore.Effect.memRead.injEq] at hmem
          rcases hmem with ⟨rfl, rfl⟩
          exact ⟨_, _, by dsimp only [instEffectsBase]; simp [hcr1, hcr2], hsp⟩
      have hsrcR : readRmOperand s sz reg insnLen = readRmOperand (s.setMem m₂) sz reg insnLen := by
        apply readRmOperand_eq_of_agree hp
        intro a ha; apply hread a
        cases reg with
        | reg _ | reg8 _ => simp [rmReadEff, InReadFootprint] at ha
        | mem regAddr =>
          have hcr2 : s.mem.canRead (evalAddr s regAddr insnLen) sz.bytes = true := readRmOperand_ok_canRead hs1 regAddr rfl
          rcases ha with ⟨ea, n, hmem, hsp⟩
          simp only [rmReadEff, memReadEff, hcr2, ↓reduceIte, List.mem_singleton, AsmCore.Effect.memRead.injEq] at hmem
          rcases hmem with ⟨rfl, rfl⟩
          exact ⟨_, _, by dsimp only [instEffectsBase]; simp [hcr1, hcr2], hsp⟩
      rw [hd1] at hdstR; rw [hs1] at hsrcR
      dsimp only [execInstPure, execInstWithSvc]; simp only [hd1, hs1, ← hdstR, ← hsrcR, setMem_rip]
      have hw1 := writeRmOperand_sameNonMem (s := s) (m₂ := m₂) (sz := sz) (rm := .mem addr) (v := vReg) (insnLen := insnLen) hp
      cases h1 : writeRmOperand s sz (.mem addr) vReg insnLen with
      | error e₁ =>
        cases h2 : writeRmOperand (s.setMem m₂) sz (.mem addr) vReg insnLen with
        | error e₂ => simp only [h1, h2] at hw1; subst hw1; exact ⟨sameNonMem_self_setMem _ _, rfl, rfl⟩
        | ok _ => simp [h1, h2] at hw1
      | ok s1 =>
        cases h2 : writeRmOperand (s.setMem m₂) sz (.mem addr) vReg insnLen with
        | error _ => simp [h1, h2] at hw1
        | ok s2 =>
          dsimp only
          simp only [h1, h2] at hw1
          have hw2 := writeRmOperand_sameNonMem_perm (sz := sz) (rm := reg) (v := vMem) (insnLen := insnLen) hw1.1 hw1.2
          cases h3 : writeRmOperand s1 sz reg vMem insnLen <;>
          cases h4 : writeRmOperand s2 sz reg vMem insnLen
          · simp only [h3, h4] at hw2; subst hw2; exact ⟨sameNonMem_self_setMem _ _, rfl, rfl⟩
          · simp [h3, h4] at hw2
          · simp [h3, h4] at hw2
          · simp only [h3, h4] at hw2
            rcases hw2 with ⟨r1, r2, rv, rk, r3, r4, r5, r6, r7, r8, r9, r10⟩
            exact ⟨⟨r1, r2, rv, rk, rfl, r4, r5, r6, r7, r8, r9, r10⟩, rfl, rfl⟩

private theorem setMem_sseMove128 (kind : SseMoveKind) (dst : XmmRm) (src : XmmRm) (insnLen : Nat) (s : State) (m₂ : Memory) (hp : SameMemPerms s.mem m₂)
    (hread : ∀ a, InReadFootprint (instEffectsBase s (execInstPure (.sseMove128 kind dst src) insnLen s).state (.sseMove128 kind dst src) insnLen) a →
      s.mem.read8 a = m₂.read8 a) :
    SameResult (execInstPure (.sseMove128 kind dst src) insnLen s) (execInstPure (.sseMove128 kind dst src) insnLen (s.setMem m₂)) := by
  let aligned := kind == .movaps || kind == .movdqa
  cases dst <;> cases src
  · exact ⟨sameNonMem_self_setMem _ _, rfl, rfl⟩
  · rename_i d srcAddr
    have hr : readXmmRm128 s (.mem srcAddr) insnLen aligned =
        readXmmRm128 (s.setMem m₂) (.mem srcAddr) insnLen aligned := by
      apply readXmmRm128_eq_of_agree hp
      intro a ha; apply hread a
      rcases ha with ⟨ea, n, hmem, hsp⟩
      cases hmis : (aligned && (evalAddr s srcAddr insnLen &&& 15#64) != 0#64) with
      | true => simp [xmmReadEff, hmis] at hmem
      | false =>
        cases hcr : s.mem.canRead (evalAddr s srcAddr insnLen) 16 with
        | false => simp [xmmReadEff, hmis, memReadEff, hcr] at hmem
        | true =>
          simp only [xmmReadEff, hmis, Bool.false_eq_true, ↓reduceIte, memReadEff, hcr,
            List.mem_singleton, AsmCore.Effect.memRead.injEq] at hmem
          rcases hmem with ⟨rfl, rfl⟩
          refine ⟨_, _, ?_, hsp⟩
          dsimp only [instEffectsBase]; simp only [hcr]
          cases h1 : (kind == .movaps) <;> cases h2 : (kind == .movdqa) <;> simp_all [aligned]
    dsimp only [execInstPure, execInstWithSvc]; dsimp only [evalSseMove128]
    rw [show (kind == .movaps || kind == .movdqa) = aligned from rfl, ← hr]
    cases readXmmRm128 s (.mem srcAddr) insnLen aligned <;> exact ⟨sameNonMem_self_setMem _ _, rfl, rfl⟩
  · rename_i dstAddr r
    dsimp only [execInstPure, execInstWithSvc]; dsimp only [evalSseMove128]; simp only [readXmmRm128]
    rw [show (kind == .movaps || kind == .movdqa) = aligned from rfl]
    simp only [setMem_mem, setMem_evalAddr, setMem_rip, writeMem128, canWrite_eq_of_samePerms hp]
    by_cases hmis : (aligned && (evalAddr s dstAddr insnLen &&& 0xf#64) != 0#64) = true
    · simp only [hmis, ↓reduceIte]; exact ⟨sameNonMem_self_setMem _ _, rfl, rfl⟩
    · have hmisF : (aligned && (evalAddr s dstAddr insnLen &&& 0xf#64) != 0#64) = false :=
        Bool.eq_false_iff.mpr hmis
      simp only [hmisF, Bool.false_eq_true, ↓reduceIte]
      by_cases hcw : m₂.canWrite (evalAddr s dstAddr insnLen) 16 = true
      · simp only [hcw]; exact sameResult_pure_setMem_setRip s _ m₂ _ _
      · have hcwF := Bool.eq_false_iff.mpr hcw
        simp only [hcwF]; exact ⟨sameNonMem_self_setMem _ _, rfl, rfl⟩
  · exact ⟨sameNonMem_self_setMem _ _, rfl, rfl⟩

private theorem setMem_vexMoveLoad (w : VexWidth) (kind : VexMoveKind) (dst : XmmReg) (src : XmmRm) (insnLen : Nat) (s : State) (m₂ : Memory) (hp : SameMemPerms s.mem m₂)
    (hread : ∀ a, InReadFootprint (instEffectsBase s (execInstPure (.vexMoveLoad w kind dst src) insnLen s).state (.vexMoveLoad w kind dst src) insnLen) a →
      s.mem.read8 a = m₂.read8 a) :
    SameResult (execInstPure (.vexMoveLoad w kind dst src) insnLen s) (execInstPure (.vexMoveLoad w kind dst src) insnLen (s.setMem m₂)) := by
  cases src with
  | xmm r =>
    dsimp -zeta only [execInstPure, execInstWithSvc, evalVexMoveLoad]; simp -zeta only [setMem_cpu, setMem_rip]
    apply sameNonMem_ite_not; intro _
    cases kind with
    | vlddqu | vmovntdqa => exact ⟨sameNonMem_self_setMem _ _, rfl, rfl⟩
    | _ =>
      all_goals
        cases w with
        | w128 =>
          simp only [readVecRm, VexWidth.is256, Bool.false_eq_true, ↓reduceIte]
          exact sameNonMem_pure_writeVexWidth_rip ..
        | w256 =>
          simp only [readVecRm, VexWidth.is256, ↓reduceIte]
          exact sameNonMem_pure_writeVexWidth_rip ..
  | mem addr =>
    dsimp -zeta only [execInstPure, execInstWithSvc, evalVexMoveLoad]; simp -zeta only [setMem_cpu, setMem_rip]
    apply sameNonMem_ite_not; intro hc
    have hr := readVecRm_eq_of_agree (s := s) (m₂ := m₂) (w := w) (align := kind.requiresAligned)
      (op := .mem addr) (insnLen := insnLen) hp (fun a ha => hread a (by
        dsimp only [instEffectsBase]; simp only [hc, ↓reduceIte]; cases kind <;> exact ha))
    cases kind <;> (
      dsimp only [VexMoveKind.requiresAligned] at hr ⊢
      rw [← hr]
      cases readVecRm s w.is256 _ (.mem addr) insnLen with
      | error _ => exact ⟨sameNonMem_self_setMem _ _, rfl, rfl⟩
      | ok _ => exact sameNonMem_pure_writeVexWidth_rip ..)

private theorem setMem_vexMoveStore (w : VexWidth) (kind : VexMoveKind) (addr : MemAddr) (src : XmmReg) (insnLen : Nat) (s : State) (m₂ : Memory) (hp : SameMemPerms s.mem m₂) :
    SameResult (execInstPure (.vexMoveStore w kind addr src) insnLen s) (execInstPure (.vexMoveStore w kind addr src) insnLen (s.setMem m₂)) := by
  dsimp only [execInstPure, execInstWithSvc]; dsimp only [evalVexMoveStore]; simp only [setMem_cpu, setMem_mem, setMem_evalAddr, setMem_readXmm, setMem_readYmm, setMem_rip]
  by_cases hc : s.cpu.avxEnabled = true
  · simp only [hc, Bool.not_true, Bool.false_eq_true, ↓reduceIte]
    cases w with
    | w128 =>
      have hwm := writeMem128_sameNonMem (m₁ := s.mem) (m₂ := m₂) (ea := evalAddr s addr insnLen)
        (v := s.readXmm src) (align16 := kind.requiresAligned) hp
      cases h1 : writeMem128 s.mem (evalAddr s addr insnLen) (s.readXmm src) kind.requiresAligned <;>
      cases h2 : writeMem128 m₂ (evalAddr s addr insnLen) (s.readXmm src) kind.requiresAligned <;>
      rw [h1, h2] at hwm
      · subst hwm; exact ⟨sameNonMem_self_setMem _ _, rfl, rfl⟩
      · cases hwm
      · cases hwm
      · exact ⟨⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩, rfl, rfl⟩
    | w256 =>
      have hwm := writeMem256_sameNonMem (m₁ := s.mem) (m₂ := m₂) (ea := evalAddr s addr insnLen)
        (v := s.readYmm src) (align32 := kind.requiresAligned) hp
      cases h1 : writeMem256 s.mem (evalAddr s addr insnLen) (s.readYmm src) kind.requiresAligned <;>
      cases h2 : writeMem256 m₂ (evalAddr s addr insnLen) (s.readYmm src) kind.requiresAligned <;>
      rw [h1, h2] at hwm
      · subst hwm; exact ⟨sameNonMem_self_setMem _ _, rfl, rfl⟩
      · cases hwm
      · cases hwm
      · exact ⟨⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩, rfl, rfl⟩
  · have hcF := Bool.eq_false_iff.mpr hc
    simp only [hcF, Bool.not_false, ↓reduceIte]; exact ⟨sameNonMem_self_setMem _ _, rfl, rfl⟩

private theorem setMem_vexPmovExt (w : VexWidth) (op : SsePmovExtOp) (dst : XmmReg) (src : XmmRm) (insnLen : Nat) (s : State) (m₂ : Memory) (hp : SameMemPerms s.mem m₂)
    (hread : ∀ a, InReadFootprint (instEffectsBase s (execInstPure (.vexPmovExt w op dst src) insnLen s).state (.vexPmovExt w op dst src) insnLen) a →
      s.mem.read8 a = m₂.read8 a) :
    SameResult (execInstPure (.vexPmovExt w op dst src) insnLen s) (execInstPure (.vexPmovExt w op dst src) insnLen (s.setMem m₂)) := by
  dsimp only [execInstPure, execInstWithSvc]; dsimp only [evalVexPmovExt]; simp only [setMem_cpu, setMem_mem, setMem_evalAddr, setMem_readXmm, setMem_rip]
  by_cases hc : requireAvxForWidth w true s.cpu = true
  · simp only [hc, Bool.not_true, Bool.false_eq_true, ↓reduceIte]
    cases src with
    | xmm _ => cases w <;> exact ⟨sameNonMem_self_setMem _ _, rfl, rfl⟩
    | mem addr =>
      have hcases : vexPmovExtMemBytes w op = 2 ∨ vexPmovExtMemBytes w op = 4 ∨
          vexPmovExtMemBytes w op = 8 ∨ vexPmovExtMemBytes w op = 16 := by
        cases w <;> cases op <;> decide
      rcases hcases with hb | hb | hb | hb
      · simp only [hb]
        have hr := readOpSize_eq_of_agree (m₁ := s.mem) (m₂ := m₂) (sz := .W16) (ea := evalAddr s addr insnLen) hp
          (fun hcr a hsp => hread a ⟨_, _, by dsimp only [instEffectsBase]; simp [hc, hb, xmmReadEff, memReadEff, hcr], hsp⟩)
        rw [← hr]
        cases readOpSize s.mem .W16 (evalAddr s addr insnLen) with
        | none => exact ⟨sameNonMem_self_setMem _ _, rfl, rfl⟩
        | some _ => cases w <;> exact ⟨sameNonMem_self_setMem _ _, rfl, rfl⟩
      · simp only [hb]
        have hr := readOpSize_eq_of_agree (m₁ := s.mem) (m₂ := m₂) (sz := .D32) (ea := evalAddr s addr insnLen) hp
          (fun hcr a hsp => hread a ⟨_, _, by dsimp only [instEffectsBase]; simp [hc, hb, xmmReadEff, memReadEff, hcr], hsp⟩)
        rw [← hr]
        cases readOpSize s.mem .D32 (evalAddr s addr insnLen) with
        | none => exact ⟨sameNonMem_self_setMem _ _, rfl, rfl⟩
        | some _ => cases w <;> exact ⟨sameNonMem_self_setMem _ _, rfl, rfl⟩
      · simp only [hb]
        have hr := readOpSize_eq_of_agree (m₁ := s.mem) (m₂ := m₂) (sz := .Q64) (ea := evalAddr s addr insnLen) hp
          (fun hcr a hsp => hread a ⟨_, _, by dsimp only [instEffectsBase]; simp [hc, hb, xmmReadEff, memReadEff, hcr], hsp⟩)
        rw [← hr]
        cases readOpSize s.mem .Q64 (evalAddr s addr insnLen) with
        | none => exact ⟨sameNonMem_self_setMem _ _, rfl, rfl⟩
        | some _ => cases w <;> exact ⟨sameNonMem_self_setMem _ _, rfl, rfl⟩
      · simp only [hb]
        have hr := readMem128_eq_of_agree (m₁ := s.mem) (m₂ := m₂) (ea := evalAddr s addr insnLen) (align16 := false) hp
          (fun _ hcr a hsp => hread a ⟨_, _, by dsimp only [instEffectsBase]; simp [hc, hb, xmmReadEff, memReadEff, hcr], hsp⟩)
        rw [← hr]
        cases readMem128 s.mem (evalAddr s addr insnLen) false with
        | error _ => exact ⟨sameNonMem_self_setMem _ _, rfl, rfl⟩
        | ok _ => cases w <;> exact ⟨sameNonMem_self_setMem _ _, rfl, rfl⟩
  · have hcF := Bool.eq_false_iff.mpr hc
    simp only [hcF, Bool.not_false, ↓reduceIte]; exact ⟨sameNonMem_self_setMem _ _, rfl, rfl⟩

private theorem setMem_vexPinsr (w : SseElemSize) (dst : XmmReg) (src1 : XmmReg) (src2 : RmOperand) (imm : BitVec 8) (insnLen : Nat) (s : State) (m₂ : Memory) (hp : SameMemPerms s.mem m₂)
    (hread : ∀ a, InReadFootprint (instEffectsBase s (execInstPure (.vexPinsr w dst src1 src2 imm) insnLen s).state (.vexPinsr w dst src1 src2 imm) insnLen) a →
      s.mem.read8 a = m₂.read8 a) :
    SameResult (execInstPure (.vexPinsr w dst src1 src2 imm) insnLen s) (execInstPure (.vexPinsr w dst src1 src2 imm) insnLen (s.setMem m₂)) := by
  dsimp only [execInstPure, execInstWithSvc]; dsimp only [evalVexPinsr]; simp only [setMem_cpu, setMem_readXmm, setMem_rip]
  by_cases hc : s.cpu.avxEnabled = true
  · simp only [hc, Bool.not_true, Bool.false_eq_true, ↓reduceIte]
    cases w with
    | b8 =>
      have hr := readRmOperand_eq_of_agree (s := s) (m₂ := m₂) (sz := .B8) (rm := src2)
        (insnLen := insnLen) hp (fun a ha => hread a (by dsimp only [instEffectsBase]; simpa [hc, sseElemSizeBytes] using ha))
      rw [← hr]
      cases readRmOperand s .B8 src2 insnLen <;> exact ⟨sameNonMem_self_setMem _ _, rfl, rfl⟩
    | w16 =>
      have hr := readRmOperand_eq_of_agree (s := s) (m₂ := m₂) (sz := .W16) (rm := src2)
        (insnLen := insnLen) hp (fun a ha => hread a (by dsimp only [instEffectsBase]; simpa [hc, sseElemSizeBytes] using ha))
      rw [← hr]
      cases readRmOperand s .W16 src2 insnLen <;> exact ⟨sameNonMem_self_setMem _ _, rfl, rfl⟩
    | d32 =>
      have hr := readRmOperand_eq_of_agree (s := s) (m₂ := m₂) (sz := .D32) (rm := src2)
        (insnLen := insnLen) hp (fun a ha => hread a (by dsimp only [instEffectsBase]; simpa [hc, sseElemSizeBytes] using ha))
      rw [← hr]
      cases readRmOperand s .D32 src2 insnLen <;> exact ⟨sameNonMem_self_setMem _ _, rfl, rfl⟩
    | q64 =>
      have hr := readRmOperand_eq_of_agree (s := s) (m₂ := m₂) (sz := .Q64) (rm := src2)
        (insnLen := insnLen) hp (fun a ha => hread a (by dsimp only [instEffectsBase]; simpa [hc, sseElemSizeBytes] using ha))
      rw [← hr]
      cases readRmOperand s .Q64 src2 insnLen <;> exact ⟨sameNonMem_self_setMem _ _, rfl, rfl⟩
  · have hcF := Bool.eq_false_iff.mpr hc
    simp only [hcF, Bool.not_false, ↓reduceIte]; exact ⟨sameNonMem_self_setMem _ _, rfl, rfl⟩

private theorem setMem_vexPextr (w : SseElemSize) (dst : RmOperand) (src : XmmReg) (imm : BitVec 8) (insnLen : Nat) (s : State) (m₂ : Memory) (hp : SameMemPerms s.mem m₂) :
    SameResult (execInstPure (.vexPextr w dst src imm) insnLen s) (execInstPure (.vexPextr w dst src imm) insnLen (s.setMem m₂)) := by
  dsimp only [execInstPure, execInstWithSvc]; dsimp only [evalVexPextr]; simp only [setMem_cpu, setMem_readXmm, setMem_rip]
  by_cases hc : s.cpu.avxEnabled = true
  · simp only [hc, Bool.not_true, Bool.false_eq_true, ↓reduceIte]
    cases dst with
    | reg _ | reg8 _ => cases w <;> exact ⟨sameNonMem_self_setMem _ _, rfl, rfl⟩
    | mem addr =>
      cases w with
      | b8 =>
        simp only [writePextrDst, writeOpSize, setMem_mem, setMem_evalAddr, canWrite_eq_of_samePerms hp]
        by_cases hcw : m₂.canWrite (evalAddr s addr insnLen) OpSize.B8.bytes = true
        · simp only [hcw, Bool.not_true, Bool.false_eq_true, ↓reduceIte]
          exact sameResult_pure_setMem_setRip s _ m₂ _ _
        · have hcwF := Bool.eq_false_iff.mpr hcw
          simp only [hcwF, Bool.not_false, ↓reduceIte]
          exact ⟨sameNonMem_self_setMem _ _, rfl, rfl⟩
      | w16 =>
        simp only [writePextrDst, writeOpSize, setMem_mem, setMem_evalAddr, canWrite_eq_of_samePerms hp]
        by_cases hcw : m₂.canWrite (evalAddr s addr insnLen) OpSize.W16.bytes = true
        · simp only [hcw, Bool.not_true, Bool.false_eq_true, ↓reduceIte]
          exact sameResult_pure_setMem_setRip s _ m₂ _ _
        · have hcwF := Bool.eq_false_iff.mpr hcw
          simp only [hcwF, Bool.not_false, ↓reduceIte]
          exact ⟨sameNonMem_self_setMem _ _, rfl, rfl⟩
      | d32 =>
        simp only [writePextrDst, writeOpSize, setMem_mem, setMem_evalAddr, canWrite_eq_of_samePerms hp]
        by_cases hcw : m₂.canWrite (evalAddr s addr insnLen) OpSize.D32.bytes = true
        · simp only [hcw, Bool.not_true, Bool.false_eq_true, ↓reduceIte]
          exact sameResult_pure_setMem_setRip s _ m₂ _ _
        · have hcwF := Bool.eq_false_iff.mpr hcw
          simp only [hcwF, Bool.not_false, ↓reduceIte]
          exact ⟨sameNonMem_self_setMem _ _, rfl, rfl⟩
      | q64 =>
        simp only [writePextrDst, writeOpSize, setMem_mem, setMem_evalAddr, canWrite_eq_of_samePerms hp]
        by_cases hcw : m₂.canWrite (evalAddr s addr insnLen) OpSize.Q64.bytes = true
        · simp only [hcw, Bool.not_true, Bool.false_eq_true, ↓reduceIte]
          exact sameResult_pure_setMem_setRip s _ m₂ _ _
        · have hcwF := Bool.eq_false_iff.mpr hcw
          simp only [hcwF, Bool.not_false, ↓reduceIte]
          exact ⟨sameNonMem_self_setMem _ _, rfl, rfl⟩
  · have hcF := Bool.eq_false_iff.mpr hc
    simp only [hcF, Bool.not_false, ↓reduceIte]; exact ⟨sameNonMem_self_setMem _ _, rfl, rfl⟩

private theorem setMem_vexBroadcast (w : VexWidth) (op : VexBroadcastOp) (dst : XmmReg) (src : XmmRm) (insnLen : Nat) (s : State) (m₂ : Memory) (hp : SameMemPerms s.mem m₂)
    (hread : ∀ a, InReadFootprint (instEffectsBase s (execInstPure (.vexBroadcast w op dst src) insnLen s).state (.vexBroadcast w op dst src) insnLen) a →
      s.mem.read8 a = m₂.read8 a) :
    SameResult (execInstPure (.vexBroadcast w op dst src) insnLen s) (execInstPure (.vexBroadcast w op dst src) insnLen (s.setMem m₂)) := by
  dsimp only [execInstPure, execInstWithSvc]; dsimp only [evalVexBroadcast]; simp only [setMem_cpu, setMem_mem, setMem_evalAddr, setMem_rip]
  by_cases hc : vexBroadcastEnabled op src s.cpu = true
  · simp only [hc, Bool.not_true, Bool.false_eq_true, ↓reduceIte]
    cases op with
    | vpbroadcastb =>
      have hr := readXmmRm8_eq_of_agree (s := s) (m₂ := m₂) (op := src) (insnLen := insnLen) hp
        (fun a ha => hread a (by dsimp only [instEffectsBase]; simpa [hc, VexBroadcastOp.memBytes] using ha))
      rw [← hr]
      cases readXmmRm8 s src insnLen with
      | error _ => exact ⟨sameNonMem_self_setMem _ _, rfl, rfl⟩
      | ok _ => simp only [writeVexWidth_setMem]; exact ⟨sameNonMem_self_setMem _ _, rfl, rfl⟩
    | vpbroadcastw =>
      have hr := readXmmRm16_eq_of_agree (s := s) (m₂ := m₂) (op := src) (insnLen := insnLen) hp
        (fun a ha => hread a (by dsimp only [instEffectsBase]; simpa [hc, VexBroadcastOp.memBytes] using ha))
      rw [← hr]
      cases readXmmRm16 s src insnLen with
      | error _ => exact ⟨sameNonMem_self_setMem _ _, rfl, rfl⟩
      | ok _ => simp only [writeVexWidth_setMem]; exact ⟨sameNonMem_self_setMem _ _, rfl, rfl⟩
    | vbroadcastss | vpbroadcastd =>
      all_goals
        have hr := readXmmRm32_eq_of_agree (s := s) (m₂ := m₂) (op := src) (insnLen := insnLen) hp
          (fun a ha => hread a (by dsimp only [instEffectsBase]; simpa [hc, VexBroadcastOp.memBytes] using ha))
        rw [← hr]
        cases readXmmRm32 s src insnLen with
        | error _ => exact ⟨sameNonMem_self_setMem _ _, rfl, rfl⟩
        | ok _ => simp only [writeVexWidth_setMem]; exact ⟨sameNonMem_self_setMem _ _, rfl, rfl⟩
    | vbroadcastsd | vpbroadcastq =>
      all_goals
        have hr := readXmmRm64_eq_of_agree (s := s) (m₂ := m₂) (op := src) (insnLen := insnLen) hp
          (fun a ha => hread a (by dsimp only [instEffectsBase]; simpa [hc, VexBroadcastOp.memBytes] using ha))
        rw [← hr]
        cases readXmmRm64 s src insnLen with
        | error _ => exact ⟨sameNonMem_self_setMem _ _, rfl, rfl⟩
        | ok _ => simp only [writeVexWidth_setMem]; exact ⟨sameNonMem_self_setMem _ _, rfl, rfl⟩
    | vbroadcastf128 | vbroadcasti128 =>
      all_goals
        cases src with
        | xmm _ => exact ⟨sameNonMem_self_setMem _ _, rfl, rfl⟩
        | mem addr =>
          dsimp only
          have hr := readMem128_eq_of_agree (m₁ := s.mem) (m₂ := m₂) (ea := evalAddr s addr insnLen)
            (align16 := false) hp (fun _ hcr a hsp =>
              hread a ⟨_, _, by dsimp only [instEffectsBase]; simp [hc, VexBroadcastOp.memBytes, xmmReadEff, memReadEff, hcr], hsp⟩)
          rw [← hr]; cases readMem128 s.mem (evalAddr s addr insnLen) false <;> exact ⟨sameNonMem_self_setMem _ _, rfl, rfl⟩
  · have hcF := Bool.eq_false_iff.mpr hc
    simp only [hcF, Bool.not_false, ↓reduceIte]; exact ⟨sameNonMem_self_setMem _ _, rfl, rfl⟩

private theorem setMem_vexExtract128 (isInt : Bool) (dst : XmmRm) (src : XmmReg) (imm : BitVec 8) (insnLen : Nat) (s : State) (m₂ : Memory) (hp : SameMemPerms s.mem m₂) :
    SameResult (execInstPure (.vexExtract128 isInt dst src imm) insnLen s) (execInstPure (.vexExtract128 isInt dst src imm) insnLen (s.setMem m₂)) := by
  dsimp only [execInstPure, execInstWithSvc]; dsimp only [evalVexExtract128]; simp only [setMem_cpu, setMem_mem, setMem_evalAddr, setMem_readYmm, setMem_rip]
  by_cases hc : (if isInt then s.cpu.avx2Enabled else s.cpu.avxEnabled) = true
  · simp only [hc, Bool.not_true, Bool.false_eq_true, ↓reduceIte]
    cases dst with
    | xmm _ => exact ⟨sameNonMem_self_setMem _ _, rfl, rfl⟩
    | mem addr =>
      dsimp only
      have hwm := writeMem128_sameNonMem (m₁ := s.mem) (m₂ := m₂) (ea := evalAddr s addr insnLen)
        (v := if imm.getLsbD 0 then (s.readYmm src).extractLsb' 128 128 else (s.readYmm src).extractLsb' 0 128)
        (align16 := false) hp
      cases h1 : writeMem128 s.mem (evalAddr s addr insnLen) _ false <;>
      cases h2 : writeMem128 m₂ (evalAddr s addr insnLen) _ false <;>
      rw [h1, h2] at hwm
      · subst hwm; exact ⟨sameNonMem_self_setMem _ _, rfl, rfl⟩
      · cases hwm
      · cases hwm
      · exact ⟨⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩, rfl, rfl⟩
  · have hcF := Bool.eq_false_iff.mpr hc
    simp only [hcF, Bool.not_false, ↓reduceIte]; exact ⟨sameNonMem_self_setMem _ _, rfl, rfl⟩

private theorem setMem_vexFpLane (w : VexWidth) (op : SseFpLaneOp) (dst : XmmReg) (src1 : XmmReg) (src2 : XmmRm) (insnLen : Nat) (s : State) (m₂ : Memory) (hp : SameMemPerms s.mem m₂)
    (hread : ∀ a, InReadFootprint (instEffectsBase s (execInstPure (.vexFpLane w op dst src1 src2) insnLen s).state (.vexFpLane w op dst src1 src2) insnLen) a →
      s.mem.read8 a = m₂.read8 a) :
    SameResult (execInstPure (.vexFpLane w op dst src1 src2) insnLen s) (execInstPure (.vexFpLane w op dst src1 src2) insnLen (s.setMem m₂)) := by
  dsimp only [execInstPure, execInstWithSvc]; dsimp only [evalVexFpLane]; simp only [setMem_cpu, setMem_readXmm, setMem_readVexReg, setMem_rip]
  by_cases hc : s.cpu.avxEnabled = true
  · simp only [hc, Bool.not_true, Bool.false_eq_true, ↓reduceIte]
    cases op with
    | movhlps | movlhps => cases src2 <;> exact ⟨sameNonMem_self_setMem _ _, rfl, rfl⟩
    | movddup =>
      cases w with
      | w128 =>
        have hr := readXmmRm64_eq_of_agree (s := s) (m₂ := m₂) (op := src2) (insnLen := insnLen) hp
          (fun a ha => hread a (by dsimp only [instEffectsBase]; simpa [hc] using ha))
        rw [← hr]; cases readXmmRm64 s src2 insnLen <;> exact ⟨sameNonMem_self_setMem _ _, rfl, rfl⟩
      | w256 =>
        have hr := readXmmRm256_eq_of_agree (s := s) (m₂ := m₂) (op := src2) (insnLen := insnLen)
          (align32 := false) hp (fun a ha => hread a (by dsimp only [instEffectsBase]; simpa [hc] using ha))
        rw [← hr]; cases readXmmRm256 s src2 insnLen false <;> exact ⟨sameNonMem_self_setMem _ _, rfl, rfl⟩
    | movshdup | movsldup | unpcklps | unpckhps | unpcklpd | unpckhpd =>
      all_goals
        have hr := readVecRm_eq_of_agree (s := s) (m₂ := m₂) (w := w) (align := false) (op := src2)
          (insnLen := insnLen) hp (fun a ha => hread a (by dsimp only [instEffectsBase]; simpa [hc] using ha))
        rw [← hr]
        cases readVecRm s w.is256 false src2 insnLen with
        | error _ => exact ⟨sameNonMem_self_setMem _ _, rfl, rfl⟩
        | ok _ => simp only [writeVexWidth_setMem]; exact ⟨sameNonMem_self_setMem _ _, rfl, rfl⟩
  · have hcF := Bool.eq_false_iff.mpr hc
    simp only [hcF, Bool.not_false, ↓reduceIte]; exact ⟨sameNonMem_self_setMem _ _, rfl, rfl⟩

private theorem setMem_vexMaskmovLoad (w : VexWidth) (kind : VexMaskmovKind) (dst : XmmReg) (mask : XmmReg) (addr : MemAddr) (insnLen : Nat) (s : State) (m₂ : Memory) (hp : SameMemPerms s.mem m₂)
    (hread : ∀ a, InReadFootprint (instEffectsBase s (execInstPure (.vexMaskmovLoad w kind dst mask addr) insnLen s).state (.vexMaskmovLoad w kind dst mask addr) insnLen) a →
      s.mem.read8 a = m₂.read8 a) :
    SameResult (execInstPure (.vexMaskmovLoad w kind dst mask addr) insnLen s) (execInstPure (.vexMaskmovLoad w kind dst mask addr) insnLen (s.setMem m₂)) := by
  dsimp only [execInstPure, execInstWithSvc]; dsimp only [evalVexMaskmovLoad]; simp only [setMem_cpu, setMem_evalAddr, setMem_readVexReg, setMem_rip]
  by_cases hc : vexMaskmovEnabled kind s.cpu = true
  · simp only [hc, Bool.not_true, Bool.false_eq_true, ↓reduceIte]
    have hgo : ∀ (k i : Nat) (acc : BitVec 256),
        w.bytes / kind.elemBytes - i = k →
        (∀ a, InReadFootprint
          (vexMaskmovLoadEff.go s (evalAddr s addr insnLen) (readVexReg w mask s)
            kind.elemBytes (kind.elemBytes * 8) (w.bytes / kind.elemBytes) i) a →
          s.mem.read8 a = m₂.read8 a) →
        evalVexMaskmovLoad.go s (evalAddr s addr insnLen) (readVexReg w mask s)
          kind.elemBytes (kind.elemBytes * 8) (if kind.elemBytes == 4 then .D32 else .Q64)
          (w.bytes / kind.elemBytes) i acc =
        evalVexMaskmovLoad.go (s.setMem m₂) (evalAddr s addr insnLen) (readVexReg w mask s)
          kind.elemBytes (kind.elemBytes * 8) (if kind.elemBytes == 4 then .D32 else .Q64)
          (w.bytes / kind.elemBytes) i acc := by
      intro k
      induction k with
      | zero =>
        intro i acc hk _
        have hge : ¬ (i < w.bytes / kind.elemBytes) := by omega
        conv => lhs; rw [evalVexMaskmovLoad.go.eq_def]
        conv => rhs; rw [evalVexMaskmovLoad.go.eq_def]
        simp [hge]
      | succ k ih =>
        intro i acc hk hrf
        have hlt : i < w.bytes / kind.elemBytes := by omega
        conv => lhs; rw [evalVexMaskmovLoad.go.eq_def]
        conv => rhs; rw [evalVexMaskmovLoad.go.eq_def]
        rw [vexMaskmovLoadEff.go.eq_def] at hrf
        simp only [hlt, ↓reduceDIte] at hrf ⊢
        by_cases hm : (readVexReg w mask s).getLsbD (i * (kind.elemBytes * 8) + kind.elemBytes * 8 - 1) = true
        · simp only [hm, ↓reduceIte] at hrf ⊢
          simp only [setMem_mem]
          have hszB := vexMaskmovKind_sz_bytes kind
          have hr := readOpSize_eq_of_agree (m₁ := s.mem) (m₂ := m₂)
            (sz := if kind.elemBytes == 4 then .D32 else .Q64)
            (ea := evalAddr s addr insnLen + BitVec.ofNat 64 (i * kind.elemBytes)) hp
            (fun hcr a hsp => hrf a ⟨evalAddr s addr insnLen + BitVec.ofNat 64 (i * kind.elemBytes),
              kind.elemBytes, by rw [hszB] at hcr; simp [hcr], by rw [hszB] at hsp; exact hsp⟩)
          rw [← hr]
          cases hro : readOpSize s.mem (if kind.elemBytes == 4 then .D32 else .Q64)
              (evalAddr s addr insnLen + BitVec.ofNat 64 (i * kind.elemBytes)) with
          | none => rfl
          | some v =>
            have hcr : s.mem.canRead (evalAddr s addr insnLen + BitVec.ofNat 64 (i * kind.elemBytes))
                kind.elemBytes = true := by
              have hcr' := readOpSize_some_canRead hro; rw [hszB] at hcr'; exact hcr'
            exact ih (i + 1) _ (by omega) (fun a ha => hrf a (by
              simp only [hcr, ↓reduceIte]; exact inReadFootprint_cons ha))
        · have hmF := Bool.eq_false_iff.mpr hm
          simp only [hmF, Bool.false_eq_true, ↓reduceIte] at hrf ⊢
          exact ih (i + 1) acc (by omega) hrf
    have heq :
        evalVexMaskmovLoad.go s (evalAddr s addr insnLen) (readVexReg w mask s)
          kind.elemBytes (kind.elemBytes * 8) (if kind.elemBytes == 4 then .D32 else .Q64)
          (w.bytes / kind.elemBytes) 0 0#256 =
        evalVexMaskmovLoad.go (s.setMem m₂) (evalAddr s addr insnLen) (readVexReg w mask s)
          kind.elemBytes (kind.elemBytes * 8) (if kind.elemBytes == 4 then .D32 else .Q64)
          (w.bytes / kind.elemBytes) 0 0#256 := by
      by_cases hact : vexMaskmovAnyActive (readVexReg w mask s) (kind.elemBytes * 8)
          (w.bytes / kind.elemBytes) = true
      · exact hgo (w.bytes / kind.elemBytes) 0 0#256 (Nat.sub_zero _)
          (fun a ha => hread a (by dsimp only [instEffectsBase]; simpa [hc, vexMaskmovLoadEff, hact] using ha))
      · have hactF := Bool.eq_false_iff.mpr hact
        have hzero : ∀ j, j < w.bytes / kind.elemBytes →
            (readVexReg w mask s).getLsbD (j * (kind.elemBytes * 8) + kind.elemBytes * 8 - 1) = false := by
          unfold vexMaskmovAnyActive at hactF
          simp only [List.any_eq_false, List.mem_range] at hactF
          intro j hj; have h := hactF j hj
          cases hbit : (readVexReg w mask s).getLsbD (j * (kind.elemBytes * 8) + kind.elemBytes * 8 - 1) <;> simp_all
        have hnoop : ∀ (k i : Nat) (acc : BitVec 256), w.bytes / kind.elemBytes - i = k →
            evalVexMaskmovLoad.go s (evalAddr s addr insnLen) (readVexReg w mask s)
              kind.elemBytes (kind.elemBytes * 8) (if kind.elemBytes == 4 then .D32 else .Q64)
              (w.bytes / kind.elemBytes) i acc =
            evalVexMaskmovLoad.go (s.setMem m₂) (evalAddr s addr insnLen) (readVexReg w mask s)
              kind.elemBytes (kind.elemBytes * 8) (if kind.elemBytes == 4 then .D32 else .Q64)
              (w.bytes / kind.elemBytes) i acc := by
          intro k; induction k with
          | zero =>
            intro i acc hk; have hge : ¬ (i < w.bytes / kind.elemBytes) := by omega
            conv => lhs; rw [evalVexMaskmovLoad.go.eq_def]
            conv => rhs; rw [evalVexMaskmovLoad.go.eq_def]
            simp [hge]
          | succ k ih =>
            intro i acc hk; have hlt : i < w.bytes / kind.elemBytes := by omega
            conv => lhs; rw [evalVexMaskmovLoad.go.eq_def]
            conv => rhs; rw [evalVexMaskmovLoad.go.eq_def]
            simp only [hlt, ↓reduceDIte, hzero i hlt, Bool.false_eq_true, ↓reduceIte]
            exact ih (i + 1) acc (by omega)
        exact hnoop (w.bytes / kind.elemBytes) 0 0#256 (Nat.sub_zero _)
    rw [← heq]
    cases evalVexMaskmovLoad.go s (evalAddr s addr insnLen) (readVexReg w mask s)
        kind.elemBytes (kind.elemBytes * 8) (if kind.elemBytes == 4 then .D32 else .Q64)
        (w.bytes / kind.elemBytes) 0 0#256 with
    | error _ => exact ⟨sameNonMem_self_setMem _ _, rfl, rfl⟩
    | ok _ => simp only [writeVexWidth_setMem]; exact ⟨sameNonMem_self_setMem _ _, rfl, rfl⟩
  · have hcF := Bool.eq_false_iff.mpr hc
    simp only [hcF, Bool.not_false, ↓reduceIte]; exact ⟨sameNonMem_self_setMem _ _, rfl, rfl⟩

private theorem setMem_vexMaskmovStore (w : VexWidth) (kind : VexMaskmovKind) (addr : MemAddr) (mask : XmmReg) (src : XmmReg) (insnLen : Nat) (s : State) (m₂ : Memory) (hp : SameMemPerms s.mem m₂) :
    SameResult (execInstPure (.vexMaskmovStore w kind addr mask src) insnLen s) (execInstPure (.vexMaskmovStore w kind addr mask src) insnLen (s.setMem m₂)) := by
  dsimp -zeta only [execInstPure, execInstWithSvc, evalVexMaskmovStore]; simp -zeta only [setMem_cpu, setMem_evalAddr, setMem_readVexReg, setMem_mem, setMem_rip]
  apply sameNonMem_ite_not; intro _
  let ea := evalAddr s addr insnLen
  let mv := readVexReg w mask s
  let sv := readVexReg w src s
  let eb := kind.elemBytes
  let ebits := eb * 8
  let esz : OpSize := if eb == 4 then .D32 else .Q64
  let nLanes := w.bytes / eb
  have hgo : ∀ (k i : Nat) (m₁ m₂' : Memory),
      nLanes - i = k →
      (∀ p, m₁.perm p = m₂'.perm p) →
      (match evalVexMaskmovStore.go ea mv sv eb ebits esz nLanes i m₁,
        evalVexMaskmovStore.go ea mv sv eb ebits esz nLanes i m₂' with
      | .error e₁, .error e₂ => e₁ = e₂
      | .ok _, .ok _ => True
      | _, _ => False) := by
    intro k
    induction k with
    | zero =>
      intro i m₁ m₂' hk _
      have hge : ¬ (i < nLanes) := by omega
      rw [evalVexMaskmovStore.go.eq_def ea mv sv eb ebits esz nLanes i m₁,
          evalVexMaskmovStore.go.eq_def ea mv sv eb ebits esz nLanes i m₂']
      simp only [hge, ↓reduceDIte]
    | succ k ih =>
      intro i m₁ m₂' hk hpm
      have hlt : i < nLanes := by omega
      rw [evalVexMaskmovStore.go.eq_def ea mv sv eb ebits esz nLanes i m₁,
          evalVexMaskmovStore.go.eq_def ea mv sv eb ebits esz nLanes i m₂']
      simp only [hlt, ↓reduceDIte]
      cases mv.getLsbD (i * ebits + ebits - 1) with
      | false =>
        simp only [Bool.false_eq_true, ↓reduceIte]
        exact ih (i + 1) m₁ m₂' (by omega) hpm
      | true =>
        simp only [↓reduceIte]
        have hcw : m₁.canWrite (ea + BitVec.ofNat 64 (i * eb)) esz.bytes =
            m₂'.canWrite (ea + BitVec.ofNat 64 (i * eb)) esz.bytes := by
          simp only [AsmCore.Mem.canWrite]; exact allPerm_eq_of_perm_eq hpm _ _ _
        cases h1 : writeOpSize m₁ esz (ea + BitVec.ofNat 64 (i * eb))
            ((sv.extractLsb' (i * ebits) ebits).zeroExtend 64) with
        | none =>
          have hcwF := writeOpSize_canWrite_false_of_none h1
          have hcw2F : m₂'.canWrite (ea + BitVec.ofNat 64 (i * eb)) esz.bytes = false := hcw ▸ hcwF
          have h2 : writeOpSize m₂' esz (ea + BitVec.ofNat 64 (i * eb))
              ((sv.extractLsb' (i * ebits) ebits).zeroExtend 64) = none := by
            simp only [writeOpSize, hcw2F, Bool.not_false, ↓reduceIte]
          rw [h2]
        | some m1a =>
          have hcw1 := writeOpSize_some_canWrite h1
          have hcw2 : m₂'.canWrite (ea + BitVec.ofNat 64 (i * eb)) esz.bytes = true := hcw ▸ hcw1
          cases h2 : writeOpSize m₂' esz (ea + BitVec.ofNat 64 (i * eb))
              ((sv.extractLsb' (i * ebits) ebits).zeroExtend 64) with
          | none => exact absurd (writeOpSize_canWrite_false_of_none h2) (by rw [hcw2]; decide)
          | some m2a =>
            exact ih (i + 1) m1a m2a (by omega)
              (fun p => (writeOpSize_perm h1 p).trans ((hpm p).trans (writeOpSize_perm h2 p).symm))
  have hres := hgo nLanes 0 s.mem m₂ (Nat.sub_zero _) hp.1
  dsimp only []
  cases h1 : evalVexMaskmovStore.go ea mv sv eb ebits esz nLanes 0 s.mem <;>
  cases h2 : evalVexMaskmovStore.go ea mv sv eb ebits esz nLanes 0 m₂ <;>
  rw [h1, h2] at hres
  · subst hres; exact ⟨sameNonMem_self_setMem _ _, rfl, rfl⟩
  · cases hres
  · cases hres
  · exact ⟨⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩, rfl, rfl⟩

private theorem setMem_vexCvt (w : VexWidth) (op : SseCvtOp) (dst : XmmReg) (src : XmmRm) (insnLen : Nat) (s : State) (m₂ : Memory) (hp : SameMemPerms s.mem m₂)
    (hread : ∀ a, InReadFootprint (instEffectsBase s (execInstPure (.vexCvt w op dst src) insnLen s).state (.vexCvt w op dst src) insnLen) a →
      s.mem.read8 a = m₂.read8 a) :
    SameResult (execInstPure (.vexCvt w op dst src) insnLen s) (execInstPure (.vexCvt w op dst src) insnLen (s.setMem m₂)) := by
  dsimp -zeta only [execInstPure, execInstWithSvc, evalVexCvt, setMem_cpu, setMem_mxcsr, setMem_rip]
  apply sameNonMem_ite_not; intro hc; apply sameNonMem_ite_not; intro _
  cases op with
  | cvtps2pd | cvtdq2pd =>
    all_goals
      cases w with
      | w128 =>
        dsimp -zeta only []
        have hr := readXmmRm64_eq_of_agree (s := s) (m₂ := m₂) (op := src) (insnLen := insnLen) hp
          (fun a ha => hread a (by dsimp only [instEffectsBase]; simp only [hc, vexCvtMemBytes, ↓reduceIte]; exact inReadFootprint_append_left (e₂ := [.varTime]) ha))
        rw [← hr]
        cases readXmmRm64 s src insnLen with
        | error _ => exact ⟨sameNonMem_self_setMem _ _, rfl, rfl⟩
        | ok _ => exact sameNonMem_writeVexXmm_mxcsr_rip ..
      | w256 =>
        dsimp -zeta only []
        have hr := readXmmRm128_eq_of_agree (s := s) (m₂ := m₂) (op := src) (insnLen := insnLen)
          (align16 := false) hp
          (fun a ha => hread a (by dsimp only [instEffectsBase]; simp only [hc, vexCvtMemBytes, ↓reduceIte]; exact inReadFootprint_append_left (e₂ := [.varTime]) ha))
        rw [← hr]
        cases readXmmRm128 s src insnLen false with
        | error _ => exact ⟨sameNonMem_self_setMem _ _, rfl, rfl⟩
        | ok _ => exact sameNonMem_writeYmm_mxcsr_rip ..
  | cvtpd2ps | cvtpd2dq | cvttpd2dq | cvtdq2ps | cvtps2dq | cvttps2dq =>
    all_goals
      dsimp -zeta only []
      have hr := readVecRm_eq_of_agree (s := s) (m₂ := m₂) (w := w) (align := false) (op := src)
        (insnLen := insnLen) hp (fun a ha => hread a (by
          dsimp only [instEffectsBase]; simp only [hc, ↓reduceIte]
          apply inReadFootprint_append_left
          cases w <;> exact ha))
      rw [← hr]
      cases readVecRm s w.is256 false src insnLen with
      | error _ => exact ⟨sameNonMem_self_setMem _ _, rfl, rfl⟩
      | ok _ =>
        cases w with
        | w128 => dsimp -zeta only []; exact sameNonMem_writeVexXmm_mxcsr_rip ..
        | w256 => dsimp -zeta only []; first | exact sameNonMem_writeVexXmm_mxcsr_rip .. | exact sameNonMem_writeYmm_mxcsr_rip ..

private theorem setMem_vexRound (w : VexWidth) (kind : SseRoundKind) (dst : XmmReg) (src1 : XmmReg) (src2 : XmmRm) (imm : BitVec 8) (insnLen : Nat) (s : State) (m₂ : Memory) (hp : SameMemPerms s.mem m₂)
    (hread : ∀ a, InReadFootprint (instEffectsBase s (execInstPure (.vexRound w kind dst src1 src2 imm) insnLen s).state (.vexRound w kind dst src1 src2 imm) insnLen) a →
      s.mem.read8 a = m₂.read8 a) :
    SameResult (execInstPure (.vexRound w kind dst src1 src2 imm) insnLen s) (execInstPure (.vexRound w kind dst src1 src2 imm) insnLen (s.setMem m₂)) := by
  dsimp -zeta only [execInstPure, execInstWithSvc, evalVexRound, setMem_cpu, setMem_mxcsr, setMem_readXmm, setMem_rip]
  apply sameNonMem_ite_not; intro hc; apply sameNonMem_ite_not; intro _
  cases kind with
  | roundss =>
    dsimp -zeta only []
    have hr := readXmmRm32_eq_of_agree (s := s) (m₂ := m₂) (op := src2) (insnLen := insnLen) hp
      (fun a ha => hread a (by dsimp only [instEffectsBase]; simp only [hc, ↓reduceIte]; exact inReadFootprint_append_left (e₂ := [.varTime]) ha))
    rw [← hr]
    cases readXmmRm32 s src2 insnLen with
    | error _ => exact ⟨sameNonMem_self_setMem _ _, rfl, rfl⟩
    | ok _ => exact sameNonMem_writeVexXmm_mxcsr_rip ..
  | roundsd =>
    dsimp -zeta only []
    have hr := readXmmRm64_eq_of_agree (s := s) (m₂ := m₂) (op := src2) (insnLen := insnLen) hp
      (fun a ha => hread a (by dsimp only [instEffectsBase]; simp only [hc, ↓reduceIte]; exact inReadFootprint_append_left (e₂ := [.varTime]) ha))
    rw [← hr]
    cases readXmmRm64 s src2 insnLen with
    | error _ => exact ⟨sameNonMem_self_setMem _ _, rfl, rfl⟩
    | ok _ => exact sameNonMem_writeVexXmm_mxcsr_rip ..
  | roundps | roundpd =>
    all_goals
      dsimp -zeta only []
      have hr := readVecRm_eq_of_agree (s := s) (m₂ := m₂) (w := w) (align := false) (op := src2)
        (insnLen := insnLen) hp
        (fun a ha => hread a (by dsimp only [instEffectsBase]; simp only [hc, ↓reduceIte]; exact inReadFootprint_append_left (e₂ := [.varTime]) ha))
      rw [← hr]
      cases readVecRm s w.is256 false src2 insnLen with
      | error _ => exact ⟨sameNonMem_self_setMem _ _, rfl, rfl⟩
      | ok _ =>
        cases w with
        | w128 => dsimp -zeta only []; exact sameNonMem_writeVexXmm_mxcsr_rip ..
        | w256 => dsimp -zeta only []; exact sameNonMem_writeYmm_mxcsr_rip ..

private theorem setMem_vcvtps2ph (w : VexWidth) (dst : XmmRm) (src : XmmReg) (imm : BitVec 8) (insnLen : Nat) (s : State) (m₂ : Memory) (hp : SameMemPerms s.mem m₂) :
    SameResult (execInstPure (.vcvtps2ph w dst src imm) insnLen s) (execInstPure (.vcvtps2ph w dst src imm) insnLen (s.setMem m₂)) := by
  dsimp -zeta only [execInstPure, execInstWithSvc, evalVcvtps2ph, setMem_cpu, setMem_mxcsr, setMem_readXmm, setMem_readYmm, setMem_mem, setMem_evalAddr, setMem_rip]
  apply sameNonMem_ite_not; intro _; apply sameNonMem_ite_not; intro _
  cases w with
  | w128 =>
    dsimp -zeta only []
    cases dst with
    | xmm _ => exact sameNonMem_writeVexXmm_mxcsr_rip ..
    | mem addr =>
      simp -zeta only [writeOpSize, canWrite_eq_of_samePerms hp]
      cases m₂.canWrite (evalAddr s addr insnLen) OpSize.Q64.bytes with
      | true => simp -zeta only [Bool.not_true, Bool.false_eq_true, ↓reduceIte]; exact sameResult_pure_setMem_setMxcsr_setRip s _ m₂ _ _ _
      | false => simp -zeta only [Bool.not_false, ↓reduceIte]; exact ⟨sameNonMem_self_setMem _ _, rfl, rfl⟩
  | w256 =>
    dsimp -zeta only []
    cases dst with
    | xmm _ => exact sameNonMem_writeVexXmm_mxcsr_rip ..
    | mem addr =>
      simp -zeta only [writeMem128, Bool.false_and, Bool.false_eq_true, ↓reduceIte, canWrite_eq_of_samePerms hp]
      cases m₂.canWrite (evalAddr s addr insnLen) 16 with
      | true => simp -zeta only [Bool.not_true, Bool.false_eq_true, ↓reduceIte]; exact sameResult_pure_setMem_setMxcsr_setRip s _ m₂ _ _ _
      | false => simp -zeta only [Bool.not_false, ↓reduceIte]; exact ⟨sameNonMem_self_setMem _ _, rfl, rfl⟩

private theorem setMem_vexFma (kind : FmaKind) (order : FmaOrder) (shape : FmaShape) (dst : XmmReg) (src1 : XmmReg) (src2 : XmmRm) (insnLen : Nat) (s : State) (m₂ : Memory) (hp : SameMemPerms s.mem m₂)
    (hread : ∀ a, InReadFootprint (instEffectsBase s (execInstPure (.vexFma kind order shape dst src1 src2) insnLen s).state (.vexFma kind order shape dst src1 src2) insnLen) a →
      s.mem.read8 a = m₂.read8 a) :
    SameResult (execInstPure (.vexFma kind order shape dst src1 src2) insnLen s) (execInstPure (.vexFma kind order shape dst src1 src2) insnLen (s.setMem m₂)) := by
  dsimp -zeta only [execInstPure, execInstWithSvc, evalVexFma, setMem_cpu, setMem_mxcsr, setMem_readXmm, setMem_readYmm, setMem_rip]
  apply sameNonMem_ite_not; intro hc; apply sameNonMem_ite_not; intro _
  cases shape with
  | ss =>
    dsimp -zeta only []
    have hr := readXmmRm32_eq_of_agree (s := s) (m₂ := m₂) (op := src2) (insnLen := insnLen) hp
      (fun a ha => hread a (by dsimp only [instEffectsBase]; simp only [hc, FmaShape.memBytes, ↓reduceIte]; exact inReadFootprint_append_left (e₂ := [.varTime]) ha))
    rw [← hr]
    cases readXmmRm32 s src2 insnLen with
    | error _ => exact ⟨sameNonMem_self_setMem _ _, rfl, rfl⟩
    | ok _ => exact sameNonMem_writeVexXmm_mxcsr_rip ..
  | sd =>
    dsimp -zeta only []
    have hr := readXmmRm64_eq_of_agree (s := s) (m₂ := m₂) (op := src2) (insnLen := insnLen) hp
      (fun a ha => hread a (by dsimp only [instEffectsBase]; simp only [hc, FmaShape.memBytes, ↓reduceIte]; exact inReadFootprint_append_left (e₂ := [.varTime]) ha))
    rw [← hr]
    cases readXmmRm64 s src2 insnLen with
    | error _ => exact ⟨sameNonMem_self_setMem _ _, rfl, rfl⟩
    | ok _ => exact sameNonMem_writeVexXmm_mxcsr_rip ..
  | ps128 | pd128 =>
    all_goals
      dsimp -zeta only []
      have hr := readXmmRm128_eq_of_agree (s := s) (m₂ := m₂) (op := src2) (insnLen := insnLen)
        (align16 := false) hp
        (fun a ha => hread a (by dsimp only [instEffectsBase]; simp only [hc, FmaShape.memBytes, ↓reduceIte]; exact inReadFootprint_append_left (e₂ := [.varTime]) ha))
      rw [← hr]
      cases readXmmRm128 s src2 insnLen false with
      | error _ => exact ⟨sameNonMem_self_setMem _ _, rfl, rfl⟩
      | ok _ => exact sameNonMem_writeVexXmm_mxcsr_rip ..
  | ps256 | pd256 =>
    all_goals
      dsimp -zeta only []
      have hr := readXmmRm256_eq_of_xmm32_agree (s := s) (m₂ := m₂) (op := src2) (insnLen := insnLen) hp
        (fun a ha => hread a (by dsimp only [instEffectsBase]; simp only [hc, FmaShape.memBytes, ↓reduceIte]; exact inReadFootprint_append_left (e₂ := [.varTime]) ha))
      rw [← hr]
      cases readXmmRm256 s src2 insnLen false with
      | error _ => exact ⟨sameNonMem_self_setMem _ _, rfl, rfl⟩
      | ok _ => exact sameNonMem_writeYmm_mxcsr_rip ..

private theorem setMem_opmaskMov (sz : OpSize) (dst : KMaskRm) (src : KMaskRm) (insnLen : Nat) (s : State) (m₂ : Memory) (hp : SameMemPerms s.mem m₂)
    (hread : ∀ a, InReadFootprint (instEffectsBase s (execInstPure (.opmaskMov sz dst src) insnLen s).state (.opmaskMov sz dst src) insnLen) a →
      s.mem.read8 a = m₂.read8 a) :
    SameResult (execInstPure (.opmaskMov sz dst src) insnLen s) (execInstPure (.opmaskMov sz dst src) insnLen (s.setMem m₂)) := by
  dsimp only [execInstPure, execInstWithSvc]; dsimp only [evalOpmaskMov]; simp only [setMem_cpu, setMem_rip, setMem_readKMask, setMem_readReg64, setMem_evalAddr, setMem_mem]
  by_cases hc : opmaskSizeEnabled sz s.cpu = true
  · simp only [hc, Bool.not_true, Bool.false_eq_true, ↓reduceIte]
    cases src with
    | kreg _ | gpr _ =>
      all_goals
        dsimp only
        cases dst with
        | kreg _ | gpr _ => exact ⟨sameNonMem_self_setMem _ _, rfl, rfl⟩
        | mem da =>
          dsimp only
          have hcw := canWrite_eq_of_samePerms hp (evalAddr s da insnLen) sz.bytes
          cases hw1 : writeOpSize s.mem sz (evalAddr s da insnLen) _ with
          | none =>
            have hcF2 : m₂.canWrite (evalAddr s da insnLen) sz.bytes = false :=
              hcw ▸ writeOpSize_canWrite_false_of_none hw1
            rw [writeOpSize_none_of_canWrite_false hcF2]
            exact ⟨sameNonMem_self_setMem _ _, rfl, rfl⟩
          | some m1' =>
            have hct : m₂.canWrite (evalAddr s da insnLen) sz.bytes = true :=
              hcw ▸ writeOpSize_some_canWrite hw1
            cases hw2 : writeOpSize m₂ sz (evalAddr s da insnLen) _ with
            | none => exact absurd (writeOpSize_canWrite_false_of_none hw2) (by rw [hct]; decide)
            | some m2' => exact sameResult_pure_setMem_setRip s m1' m₂ m2' _
    | mem addr =>
      dsimp only
      rw [← readOpSize_eq_of_agree hp (fun hcr a hsp =>
        hread a ⟨evalAddr s addr insnLen, sz.bytes, by dsimp only [instEffectsBase]; simp [hc, hcr], hsp⟩)]
      cases readOpSize s.mem sz (evalAddr s addr insnLen) with
      | none => exact ⟨sameNonMem_self_setMem _ _, rfl, rfl⟩
      | some v =>
        dsimp only
        cases dst with
        | kreg _ | gpr _ => exact ⟨sameNonMem_self_setMem _ _, rfl, rfl⟩
        | mem da =>
          dsimp only
          have hcw := canWrite_eq_of_samePerms hp (evalAddr s da insnLen) sz.bytes
          cases hw1 : writeOpSize s.mem sz (evalAddr s da insnLen) (v &&& opSizeMask sz) with
          | none =>
            have hcF2 : m₂.canWrite (evalAddr s da insnLen) sz.bytes = false :=
              hcw ▸ writeOpSize_canWrite_false_of_none hw1
            rw [writeOpSize_none_of_canWrite_false hcF2]
            exact ⟨sameNonMem_self_setMem _ _, rfl, rfl⟩
          | some m1' =>
            have hct : m₂.canWrite (evalAddr s da insnLen) sz.bytes = true :=
              hcw ▸ writeOpSize_some_canWrite hw1
            cases hw2 : writeOpSize m₂ sz (evalAddr s da insnLen) (v &&& opSizeMask sz) with
            | none => exact absurd (writeOpSize_canWrite_false_of_none hw2) (by rw [hct]; decide)
            | some m2' => exact sameResult_pure_setMem_setRip s m1' m₂ m2' _
  · have hcF := Bool.eq_false_iff.mpr hc
    simp only [hcF, Bool.not_false, ↓reduceIte]; exact ⟨sameNonMem_self_setMem _ _, rfl, rfl⟩

private theorem setMem_evexMove (kind : EvexMoveKind) (w : VecWidth) (dst : ZmmRm) (src : ZmmRm) (mask : EvexMask) (insnLen : Nat) (s : State) (m₂ : Memory) (hp : SameMemPerms s.mem m₂)
    (hread : ∀ a, InReadFootprint (instEffectsBase s (execInstPure (.evexMove kind w dst src mask) insnLen s).state (.evexMove kind w dst src mask) insnLen) a →
      s.mem.read8 a = m₂.read8 a) :
    SameResult (execInstPure (.evexMove kind w dst src mask) insnLen s) (execInstPure (.evexMove kind w dst src mask) insnLen (s.setMem m₂)) := by
  dsimp only [execInstPure, execInstWithSvc]; dsimp only [evalEvexMove]; simp only [setMem_cpu, setMem_rip, setMem_readZmm, setMem_readZmmWidth, setMem_applyEvexMask]
  by_cases hc : evexMoveEnabled kind w s.cpu = true
  · simp only [hc, Bool.not_true, Bool.false_eq_true, ↓reduceIte]
    cases dst with
    | reg dr =>
      dsimp only
      have hr := evexReadFullMem_eq_of_agree (s := s) (m₂ := m₂) (w := w) (elem := kind.elem)
        (mask := mask) (fs := true) (reqAl := kind.requiresAligned) (src := src)
        (insnLen := insnLen) hp (fun a ha => hread a (by
          dsimp only [instEffectsBase]; simpa only [hc, ↓reduceIte] using ha))
      rw [← hr]
      cases evexReadFullMem w kind.elem mask true kind.requiresAligned src insnLen s with
      | error _ => exact ⟨sameNonMem_self_setMem _ _, rfl, rfl⟩
      | ok v =>
        dsimp only; rw [writeZmmWidth_setMem]
        exact ⟨sameNonMem_self_setMem _ _, rfl, rfl⟩
    | mem addr =>
      cases src with
      | mem _ => exact ⟨sameNonMem_self_setMem _ _, rfl, rfl⟩
      | reg sr =>
        dsimp only
        have hwm := evexWriteMaskedMem_sameNonMem (s := s) (m₂ := m₂) (nBytes := w.bytes)
          (elem := kind.elem) (mask := mask) (reqAl := kind.requiresAligned)
          (alignMask := w.alignMask) (addr := addr) (val := readZmmWidth w sr s)
          (insnLen := insnLen) hp
        cases h1 : evexWriteMaskedMem w.bytes kind.elem mask kind.requiresAligned w.alignMask
            addr (readZmmWidth w sr s) insnLen s with
        | error e1 =>
          cases h2 : evexWriteMaskedMem w.bytes kind.elem mask kind.requiresAligned w.alignMask
              addr (readZmmWidth w sr s) insnLen (s.setMem m₂) with
          | error e2 =>
            simp only [h1, h2] at hwm ⊢; subst hwm; exact ⟨sameNonMem_self_setMem _ _, rfl, rfl⟩
          | ok _ => simp only [h1, h2] at hwm
        | ok m1' =>
          cases h2 : evexWriteMaskedMem w.bytes kind.elem mask kind.requiresAligned w.alignMask
              addr (readZmmWidth w sr s) insnLen (s.setMem m₂) with
          | error _ => simp only [h1, h2] at hwm
          | ok m2' => exact sameResult_pure_setMem_setRip s m1' m₂ m2' _
  · have hcF := Bool.eq_false_iff.mpr hc
    simp only [hcF, Bool.not_false, ↓reduceIte]; exact ⟨sameNonMem_self_setMem _ _, rfl, rfl⟩

private theorem setMem_evexMovGpr (toVec : Bool) (isQ : Bool) (zreg : ZmmReg) (rm : RmOperand) (insnLen : Nat) (s : State) (m₂ : Memory) (hp : SameMemPerms s.mem m₂)
    (hread : ∀ a, InReadFootprint (instEffectsBase s (execInstPure (.evexMovGpr toVec isQ zreg rm) insnLen s).state (.evexMovGpr toVec isQ zreg rm) insnLen) a →
      s.mem.read8 a = m₂.read8 a) :
    SameResult (execInstPure (.evexMovGpr toVec isQ zreg rm) insnLen s) (execInstPure (.evexMovGpr toVec isQ zreg rm) insnLen (s.setMem m₂)) := by
  dsimp only [execInstPure, execInstWithSvc]; dsimp only [evalEvexMovGpr]; simp only [setMem_cpu, setMem_rip, setMem_readZmm]
  by_cases hc : s.cpu.avx512Enabled = true
  · simp only [hc, Bool.not_true, Bool.false_eq_true, ↓reduceIte]
    cases toVec with
    | true =>
      simp only [↓reduceIte]
      have hr := readRmOperand_eq_of_agree (s := s) (m₂ := m₂)
        (sz := if isQ then .Q64 else .D32) (rm := rm) (insnLen := insnLen) hp (fun a ha =>
          hread a (by cases isQ <;> (dsimp only [instEffectsBase]; simpa [hc] using ha)))
      rw [← hr]
      cases readRmOperand s (if isQ then .Q64 else .D32) rm insnLen with
      | error _ => exact ⟨sameNonMem_self_setMem _ _, rfl, rfl⟩
      | ok v => dsimp only; rw [writeZmm_setMem]; exact ⟨sameNonMem_self_setMem _ _, rfl, rfl⟩
    | false =>
      simp only [Bool.false_eq_true, ↓reduceIte]
      have hwm := writeRmOperand_sameNonMem (s := s) (m₂ := m₂)
        (sz := if isQ then .Q64 else .D32) (rm := rm)
        (v := (s.readZmm zreg).extractLsb' 0 64 &&& opSizeMask (if isQ then .Q64 else .D32))
        (insnLen := insnLen) hp
      cases h1 : writeRmOperand s (if isQ then .Q64 else .D32) rm
          ((s.readZmm zreg).extractLsb' 0 64 &&& opSizeMask (if isQ then .Q64 else .D32)) insnLen with
      | error e1 =>
        cases h2 : writeRmOperand (s.setMem m₂) (if isQ then .Q64 else .D32) rm
            ((s.readZmm zreg).extractLsb' 0 64 &&& opSizeMask (if isQ then .Q64 else .D32)) insnLen with
        | error e2 => simp only [h1, h2] at hwm ⊢; subst hwm; exact ⟨sameNonMem_self_setMem _ _, rfl, rfl⟩
        | ok _ => simp only [h1, h2] at hwm
      | ok s1' =>
        cases h2 : writeRmOperand (s.setMem m₂) (if isQ then .Q64 else .D32) rm
            ((s.readZmm zreg).extractLsb' 0 64 &&& opSizeMask (if isQ then .Q64 else .D32)) insnLen with
        | error _ => simp only [h1, h2] at hwm
        | ok s2' =>
          simp only [h1, h2] at hwm
          rcases hwm.1 with ⟨h1', h2', hv', hk', _, h4', h5', h6', h7', h8', h9'⟩
          exact ⟨⟨h1', h2', hv', hk', rfl, h4', h5', h6', h7', h8', h9'⟩, rfl, rfl⟩
  · have hcF := Bool.eq_false_iff.mpr hc
    simp only [hcF, Bool.not_false, ↓reduceIte]; exact ⟨sameNonMem_self_setMem _ _, rfl, rfl⟩

private theorem setMem_evexMovq (dst : ZmmRm) (src : ZmmRm) (insnLen : Nat) (s : State) (m₂ : Memory) (hp : SameMemPerms s.mem m₂)
    (hread : ∀ a, InReadFootprint (instEffectsBase s (execInstPure (.evexMovq dst src) insnLen s).state (.evexMovq dst src) insnLen) a →
      s.mem.read8 a = m₂.read8 a) :
    SameResult (execInstPure (.evexMovq dst src) insnLen s) (execInstPure (.evexMovq dst src) insnLen (s.setMem m₂)) := by
  dsimp only [execInstPure, execInstWithSvc]; dsimp only [evalEvexMovq]; simp only [setMem_cpu, setMem_rip, setMem_readZmm, setMem_evalAddr, setMem_mem]
  by_cases hc : s.cpu.avx512Enabled = true
  · simp only [hc, Bool.not_true, Bool.false_eq_true, ↓reduceIte]
    cases dst with
    | reg dr =>
      cases src with
      | reg _ => dsimp only; rw [writeZmm_setMem]; exact ⟨sameNonMem_self_setMem _ _, rfl, rfl⟩
      | mem addr =>
        dsimp only
        rw [← readOpSize_eq_of_agree (sz := .Q64) hp (fun hcr a hsp =>
          hread a ⟨evalAddr s addr insnLen, 8, by dsimp only [instEffectsBase]; simp [hc, memReadEff, hcr], hsp⟩)]
        cases readOpSize s.mem .Q64 (evalAddr s addr insnLen) with
        | none => exact ⟨sameNonMem_self_setMem _ _, rfl, rfl⟩
        | some _ => dsimp only; rw [writeZmm_setMem]; exact ⟨sameNonMem_self_setMem _ _, rfl, rfl⟩
    | mem addr =>
      cases src with
      | mem _ => exact ⟨sameNonMem_self_setMem _ _, rfl, rfl⟩
      | reg sr =>
        dsimp only
        have hcw := canWrite_eq_of_samePerms hp (evalAddr s addr insnLen) OpSize.Q64.bytes
        cases hw1 : writeOpSize s.mem .Q64 (evalAddr s addr insnLen)
            ((s.readZmm sr).extractLsb' 0 64) with
        | none =>
          have hcF2 : m₂.canWrite (evalAddr s addr insnLen) OpSize.Q64.bytes = false :=
            hcw ▸ writeOpSize_canWrite_false_of_none hw1
          rw [writeOpSize_none_of_canWrite_false hcF2]
          exact ⟨sameNonMem_self_setMem _ _, rfl, rfl⟩
        | some m1' =>
          have hct : m₂.canWrite (evalAddr s addr insnLen) OpSize.Q64.bytes = true :=
            hcw ▸ writeOpSize_some_canWrite hw1
          cases hw2 : writeOpSize m₂ .Q64 (evalAddr s addr insnLen)
              ((s.readZmm sr).extractLsb' 0 64) with
          | none => exact absurd (writeOpSize_canWrite_false_of_none hw2) (by rw [hct]; decide)
          | some m2' => exact sameResult_pure_setMem_setRip s m1' m₂ m2' _
  · have hcF := Bool.eq_false_iff.mpr hc
    simp only [hcF, Bool.not_false, ↓reduceIte]; exact ⟨sameNonMem_self_setMem _ _, rfl, rfl⟩

private theorem setMem_evexUnary (op : EvexUnaryOp) (w : VecWidth) (dst : ZmmReg) (src : ZmmRm) (imm : BitVec 8) (mask : EvexMask) (insnLen : Nat) (s : State) (m₂ : Memory) (hp : SameMemPerms s.mem m₂)
    (hread : ∀ a, InReadFootprint (instEffectsBase s (execInstPure (.evexUnary op w dst src imm mask) insnLen s).state (.evexUnary op w dst src imm mask) insnLen) a →
      s.mem.read8 a = m₂.read8 a) :
    SameResult (execInstPure (.evexUnary op w dst src imm mask) insnLen s) (execInstPure (.evexUnary op w dst src imm mask) insnLen (s.setMem m₂)) := by
  dsimp -zeta only [execInstPure, execInstWithSvc, evalEvexUnary]; simp -zeta only [setMem_cpu, setMem_rip, setMem_readZmm, setMem_applyEvexMask]
  apply sameNonMem_ite_not; intro hc
  have hread' : ∀ a, InReadFootprint (match op with
      | .vpmovExt ext => evexPartialReadEff s insnLen (evexPmovExtMemBytes w ext) (evexPmovExtSrcElem ext) mask true src
      | _ => evexFullReadEff s insnLen w op.maskElem mask op.faultSuppress false src) a →
      s.mem.read8 a = m₂.read8 a := by
    intro a ha; apply hread a; dsimp only [instEffectsBase]; simp only [hc, ↓reduceIte]; exact ha
  cases op with
  | vpmovExt ext =>
    dsimp only []
    rw [← evexReadPartialMem_eq_of_agree hp hread']
    cases evexReadPartialMem (evexPmovExtMemBytes w ext) (evexPmovExtSrcElem ext) mask true src insnLen s with
    | error _ => exact ⟨sameNonMem_self_setMem _ _, rfl, rfl⟩
    | ok _ => exact sameNonMem_pure_writeZmmWidth_rip ..
  | _ =>
    all_goals
      dsimp only []
      rw [← evexReadFullMem_eq_of_agree hp hread']
      cases evexReadFullMem w _ mask _ false src insnLen s with
      | error _ => exact ⟨sameNonMem_self_setMem _ _, rfl, rfl⟩
      | ok _ => exact sameNonMem_pure_writeZmmWidth_rip ..

private theorem setMem_evexBin (op : EvexBinOp) (w : VecWidth) (dst : ZmmReg) (src1 : ZmmReg) (src2 : ZmmRm) (mask : EvexMask) (insnLen : Nat) (s : State) (m₂ : Memory) (hp : SameMemPerms s.mem m₂)
    (hread : ∀ a, InReadFootprint (instEffectsBase s (execInstPure (.evexBin op w dst src1 src2 mask) insnLen s).state (.evexBin op w dst src1 src2 mask) insnLen) a →
      s.mem.read8 a = m₂.read8 a) :
    SameResult (execInstPure (.evexBin op w dst src1 src2 mask) insnLen s) (execInstPure (.evexBin op w dst src1 src2 mask) insnLen (s.setMem m₂)) := by
  dsimp -zeta only [execInstPure, execInstWithSvc, evalEvexBin]; simp -zeta only [setMem_cpu, setMem_rip, setMem_readZmm, setMem_readZmmWidth, setMem_applyEvexMask]
  apply sameNonMem_ite_not; intro hc
  have hread' : ∀ a, InReadFootprint (match op with
      | .vshiftReg _ => evexPartialReadEff s insnLen 16 .b8 mask false src2
      | _ => evexFullReadEff s insnLen w op.memElem mask op.faultSuppress false src2) a →
      s.mem.read8 a = m₂.read8 a := by
    intro a ha; apply hread a; dsimp only [instEffectsBase]; simp only [hc, ↓reduceIte]; exact ha
  cases op with
  | vshiftReg _ =>
    dsimp only []
    rw [← evexReadPartialMem_eq_of_agree hp hread']
    cases evexReadPartialMem 16 .b8 mask false src2 insnLen s with
    | error _ => exact ⟨sameNonMem_self_setMem _ _, rfl, rfl⟩
    | ok _ => exact sameNonMem_pure_writeZmmWidth_rip ..
  | _ =>
    all_goals
      dsimp only []
      rw [← evexReadFullMem_eq_of_agree hp hread']
      cases evexReadFullMem w _ mask _ false src2 insnLen s with
      | error _ => exact ⟨sameNonMem_self_setMem _ _, rfl, rfl⟩
      | ok _ => exact sameNonMem_pure_writeZmmWidth_rip ..

private theorem setMem_evexBinImm (op : EvexBinImmOp) (w : VecWidth) (dst : ZmmReg) (src1 : ZmmReg) (src2 : ZmmRm) (imm : BitVec 8) (mask : EvexMask) (insnLen : Nat) (s : State) (m₂ : Memory) (hp : SameMemPerms s.mem m₂)
    (hread : ∀ a, InReadFootprint (instEffectsBase s (execInstPure (.evexBinImm op w dst src1 src2 imm mask) insnLen s).state (.evexBinImm op w dst src1 src2 imm mask) insnLen) a →
      s.mem.read8 a = m₂.read8 a) :
    SameResult (execInstPure (.evexBinImm op w dst src1 src2 imm mask) insnLen s) (execInstPure (.evexBinImm op w dst src1 src2 imm mask) insnLen (s.setMem m₂)) := by
  dsimp only [execInstPure, execInstWithSvc]; dsimp only [evalEvexBinImm]; simp only [setMem_cpu, setMem_rip, setMem_readZmm, setMem_readZmmWidth, setMem_applyEvexMask]
  by_cases hc : evexBinImmEnabled op w s.cpu = true
  · simp only [hc, Bool.not_true, Bool.false_eq_true, ↓reduceIte]
    rw [← evexReadFullMem_eq_of_agree hp (fun a ha =>
      hread a (by dsimp only [instEffectsBase]; simpa only [hc, ↓reduceIte] using ha))]
    cases evexReadFullMem w op.memElem mask op.faultSuppress false src2 insnLen s with
    | error _ => exact ⟨sameNonMem_self_setMem _ _, rfl, rfl⟩
    | ok _ => dsimp only; rw [writeZmmWidth_setMem]; exact ⟨sameNonMem_self_setMem _ _, rfl, rfl⟩
  · have hcF := Bool.eq_false_iff.mpr hc
    simp only [hcF, Bool.not_false, ↓reduceIte]; exact ⟨sameNonMem_self_setMem _ _, rfl, rfl⟩

private theorem setMem_evexTernary (op : EvexTernaryOp) (w : VecWidth) (dst : ZmmReg) (src1 : ZmmReg) (src2 : ZmmRm) (imm : BitVec 8) (mask : EvexMask) (insnLen : Nat) (s : State) (m₂ : Memory) (hp : SameMemPerms s.mem m₂)
    (hread : ∀ a, InReadFootprint (instEffectsBase s (execInstPure (.evexTernary op w dst src1 src2 imm mask) insnLen s).state (.evexTernary op w dst src1 src2 imm mask) insnLen) a →
      s.mem.read8 a = m₂.read8 a) :
    SameResult (execInstPure (.evexTernary op w dst src1 src2 imm mask) insnLen s) (execInstPure (.evexTernary op w dst src1 src2 imm mask) insnLen (s.setMem m₂)) := by
  dsimp only [execInstPure, execInstWithSvc]; dsimp only [evalEvexTernary]; simp only [setMem_cpu, setMem_rip, setMem_readZmm, setMem_readZmmWidth, setMem_applyEvexMask]
  by_cases hc : evexTernaryEnabled op w s.cpu = true
  · simp only [hc, Bool.not_true, Bool.false_eq_true, ↓reduceIte]
    rw [← evexReadFullMem_eq_of_agree hp (fun a ha =>
      hread a (by dsimp only [instEffectsBase]; simpa only [hc, ↓reduceIte] using ha))]
    cases evexReadFullMem w op.maskElem mask op.faultSuppress false src2 insnLen s with
    | error _ => exact ⟨sameNonMem_self_setMem _ _, rfl, rfl⟩
    | ok _ => dsimp only; rw [writeZmmWidth_setMem]; exact ⟨sameNonMem_self_setMem _ _, rfl, rfl⟩
  · have hcF := Bool.eq_false_iff.mpr hc
    simp only [hcF, Bool.not_false, ↓reduceIte]; exact ⟨sameNonMem_self_setMem _ _, rfl, rfl⟩

private theorem setMem_evexCmpMask (kind : EvexCmpKind) (w : VecWidth) (dst : KMaskReg) (src1 : ZmmReg) (src2 : ZmmRm) (mask : EvexMask) (insnLen : Nat) (s : State) (m₂ : Memory) (hp : SameMemPerms s.mem m₂)
    (hread : ∀ a, InReadFootprint (instEffectsBase s (execInstPure (.evexCmpMask kind w dst src1 src2 mask) insnLen s).state (.evexCmpMask kind w dst src1 src2 mask) insnLen) a →
      s.mem.read8 a = m₂.read8 a) :
    SameResult (execInstPure (.evexCmpMask kind w dst src1 src2 mask) insnLen s) (execInstPure (.evexCmpMask kind w dst src1 src2 mask) insnLen (s.setMem m₂)) := by
  dsimp only [execInstPure, execInstWithSvc]; dsimp only [evalEvexCmpMask]; simp only [setMem_cpu, setMem_rip, setMem_readZmmWidth]
  by_cases hc : evexCmpEnabled kind w s.cpu = true
  · simp only [hc, Bool.not_true, Bool.false_eq_true, ↓reduceIte]
    rw [← evexReadFullMem_eq_of_agree hp (fun a ha =>
      hread a (by dsimp only [instEffectsBase]; simpa only [hc, ↓reduceIte] using ha))]
    cases evexReadFullMem w kind.elem mask true false src2 insnLen s with
    | error _ => exact ⟨sameNonMem_self_setMem _ _, rfl, rfl⟩
    | ok v2 =>
      dsimp only
      rw [evalEvexCmpMask_build_setMem kind mask s m₂ (readZmmWidth w src1 s) v2
        (w.bytes / kind.elem.bytes) (w.bytes / kind.elem.bytes) 0 0#64 (Nat.sub_zero _)]
      exact ⟨sameNonMem_self_setMem _ _, rfl, rfl⟩
  · have hcF := Bool.eq_false_iff.mpr hc
    simp only [hcF, Bool.not_false, ↓reduceIte]; exact ⟨sameNonMem_self_setMem _ _, rfl, rfl⟩

private theorem setMem_evexBroadcast (op : EvexBroadcastOp) (w : VecWidth) (dst : ZmmReg) (src : ZmmRm) (mask : EvexMask) (insnLen : Nat) (s : State) (m₂ : Memory) (hp : SameMemPerms s.mem m₂)
    (hread : ∀ a, InReadFootprint (instEffectsBase s (execInstPure (.evexBroadcast op w dst src mask) insnLen s).state (.evexBroadcast op w dst src mask) insnLen) a →
      s.mem.read8 a = m₂.read8 a) :
    SameResult (execInstPure (.evexBroadcast op w dst src mask) insnLen s) (execInstPure (.evexBroadcast op w dst src mask) insnLen (s.setMem m₂)) := by
  dsimp only [execInstPure, execInstWithSvc]; dsimp only [evalEvexBroadcast]; simp only [setMem_cpu, setMem_rip, setMem_readZmm, setMem_applyEvexMask]
  by_cases hc : evexBroadcastEnabled op w s.cpu = true
  · simp only [hc, Bool.not_true, Bool.false_eq_true, ↓reduceIte]
    rw [← evexReadBroadcastMem_eq_of_agree hp (fun a ha =>
      hread a (by dsimp only [instEffectsBase]; simpa only [hc, ↓reduceIte] using ha))]
    cases evexReadBroadcastMem w.bytes op.memBytes op.maskElem mask src insnLen s with
    | error _ => exact ⟨sameNonMem_self_setMem _ _, rfl, rfl⟩
    | ok _ => dsimp only; rw [writeZmmWidth_setMem]; exact ⟨sameNonMem_self_setMem _ _, rfl, rfl⟩
  · have hcF := Bool.eq_false_iff.mpr hc
    simp only [hcF, Bool.not_false, ↓reduceIte]; exact ⟨sameNonMem_self_setMem _ _, rfl, rfl⟩

private theorem setMem_evexLaneXfer (isExt : Bool) (op : EvexLaneXferOp) (w : VecWidth) (dst : ZmmRm) (src1 : ZmmReg) (src2 : ZmmRm) (imm : BitVec 8) (mask : EvexMask) (insnLen : Nat) (s : State) (m₂ : Memory) (hp : SameMemPerms s.mem m₂)
    (hread : ∀ a, InReadFootprint (instEffectsBase s (execInstPure (.evexLaneXfer isExt op w dst src1 src2 imm mask) insnLen s).state (.evexLaneXfer isExt op w dst src1 src2 imm mask) insnLen) a →
      s.mem.read8 a = m₂.read8 a) :
    SameResult (execInstPure (.evexLaneXfer isExt op w dst src1 src2 imm mask) insnLen s) (execInstPure (.evexLaneXfer isExt op w dst src1 src2 imm mask) insnLen (s.setMem m₂)) := by
  dsimp only [execInstPure, execInstWithSvc]; dsimp only [evalEvexLaneXfer]; simp only [setMem_cpu, setMem_rip, setMem_readZmm, setMem_readZmmWidth, setMem_applyEvexMask]
  by_cases hc : evexLaneXferEnabled op w s.cpu = true
  · simp only [hc, Bool.not_true, Bool.false_eq_true, ↓reduceIte]
    cases isExt with
    | true =>
      cases dst with
      | reg dr =>
        simp only [↓reduceIte, writeZmmWidth_setMem]
        exact ⟨sameNonMem_self_setMem _ _, rfl, rfl⟩
      | mem addr =>
        simp only [↓reduceIte, setMem_evalAddr, setMem_mem, canWrite_eq_of_samePerms hp]
        by_cases hcw : (!m₂.canWrite (evalAddr s addr insnLen) op.subBytes) = true
        · simp only [hcw, ↓reduceIte]
          exact ⟨sameNonMem_self_setMem _ _, rfl, rfl⟩
        have hcwF := Bool.eq_false_iff.mpr hcw
        simp only [hcwF, Bool.false_eq_true, ↓reduceIte]
        have hwm := evexWriteMaskedMem_sameNonMem (s := s) (m₂ := m₂) (nBytes := op.subBytes)
          (elem := op.maskElem) (mask := mask) (reqAl := false) (alignMask := 0#64)
          (addr := addr)
          (val := (zmmLane (s.readZmm src1) op.subBits
            (if w.bits / op.subBits == 0 then 0 else imm.toNat % (w.bits / op.subBits))).zeroExtend 512)
          (insnLen := insnLen) hp
        cases h1 : evexWriteMaskedMem op.subBytes op.maskElem mask false 0#64 addr
            ((zmmLane (s.readZmm src1) op.subBits
              (if w.bits / op.subBits == 0 then 0 else imm.toNat % (w.bits / op.subBits))).zeroExtend 512)
            insnLen s with
        | error e1 =>
          cases h2 : evexWriteMaskedMem op.subBytes op.maskElem mask false 0#64 addr
              ((zmmLane (s.readZmm src1) op.subBits
                (if w.bits / op.subBits == 0 then 0 else imm.toNat % (w.bits / op.subBits))).zeroExtend 512)
              insnLen (s.setMem m₂) with
          | error e2 => simp only [h1, h2] at hwm ⊢; subst hwm; exact ⟨sameNonMem_self_setMem _ _, rfl, rfl⟩
          | ok _ => simp only [h1, h2] at hwm
        | ok m1' =>
          cases h2 : evexWriteMaskedMem op.subBytes op.maskElem mask false 0#64 addr
              ((zmmLane (s.readZmm src1) op.subBits
                (if w.bits / op.subBits == 0 then 0 else imm.toNat % (w.bits / op.subBits))).zeroExtend 512)
              insnLen (s.setMem m₂) with
          | error _ => simp only [h1, h2] at hwm
          | ok m2' => exact sameResult_pure_setMem_setRip s m1' m₂ m2' _
    | false =>
      cases dst with
      | mem _ => exact ⟨sameNonMem_self_setMem _ _, rfl, rfl⟩
      | reg dr =>
        simp only [Bool.false_eq_true, ↓reduceIte]
        rw [← evexReadPartialMem_eq_of_agree hp (fun a ha =>
          hread a (by dsimp only [instEffectsBase]; simpa only [hc, Bool.false_eq_true, ↓reduceIte] using ha))]
        cases evexReadPartialMem op.subBytes op.maskElem mask false src2 insnLen s with
        | error _ => exact ⟨sameNonMem_self_setMem _ _, rfl, rfl⟩
        | ok _ => dsimp only; rw [writeZmmWidth_setMem]; exact ⟨sameNonMem_self_setMem _ _, rfl, rfl⟩
  · have hcF := Bool.eq_false_iff.mpr hc
    simp only [hcF, Bool.not_false, ↓reduceIte]; exact ⟨sameNonMem_self_setMem _ _, rfl, rfl⟩

private theorem setMem_evexCompressExpand (isComp : Bool) (sz : SseElemSize) (w : VecWidth) (dst : ZmmRm) (src : ZmmRm) (mask : EvexMask) (insnLen : Nat) (s : State) (m₂ : Memory) (hp : SameMemPerms s.mem m₂)
    (hread : ∀ a, InReadFootprint (instEffectsBase s (execInstPure (.evexCompressExpand isComp sz w dst src mask) insnLen s).state (.evexCompressExpand isComp sz w dst src mask) insnLen) a →
      s.mem.read8 a = m₂.read8 a) :
    SameResult (execInstPure (.evexCompressExpand isComp sz w dst src mask) insnLen s) (execInstPure (.evexCompressExpand isComp sz w dst src mask) insnLen (s.setMem m₂)) := by
  dsimp only [execInstPure, execInstWithSvc]; dsimp only [evalEvexCompressExpand]; simp only [setMem_cpu, setMem_rip, setMem_readZmm, setMem_readZmmWidth, setMem_evexMaskPopcount, setMem_evalAddr, setMem_mem]
  by_cases hc : evexCompressExpandEnabled sz w s.cpu = true
  · simp only [hc, Bool.not_true, Bool.false_eq_true, ↓reduceIte]
    cases isComp with
    | true =>
      cases src with
      | mem _ => exact ⟨sameNonMem_self_setMem _ _, rfl, rfl⟩
      | reg sr =>
        simp only [↓reduceIte]
        rw [evalEvexCompressExpand_gather_setMem mask s m₂ (w.bytes / sz.bytes) sz.bits
          (readZmmWidth w sr s) (w.bytes / sz.bytes) 0 0 0#512 (Nat.sub_zero _)]
        cases dst with
        | reg dr => dsimp only; rw [writeZmmWidth_setMem]; exact ⟨sameNonMem_self_setMem _ _, rfl, rfl⟩
        | mem addr =>
          cases hz : (evexMaskPopcount s mask (w.bytes / sz.bytes) * sz.bytes == 0) with
          | true => simp only [↓reduceIte]; exact ⟨sameNonMem_self_setMem _ _, rfl, rfl⟩
          | false =>
            simp only [Bool.false_eq_true, ↓reduceIte, canWrite_eq_of_samePerms hp]
            cases m₂.canWrite (evalAddr s addr insnLen)
                (evexMaskPopcount s mask (w.bytes / sz.bytes) * sz.bytes) with
            | false => exact ⟨sameNonMem_self_setMem _ _, rfl, rfl⟩
            | true => exact sameResult_pure_setMem_setRip s _ m₂ _ _
    | false =>
      cases dst with
      | mem _ => exact ⟨sameNonMem_self_setMem _ _, rfl, rfl⟩
      | reg dr =>
        simp only [Bool.false_eq_true, ↓reduceIte]
        cases src with
        | reg sr =>
          dsimp only
          rw [evalEvexCompressExpand_scatter_setMem mask s m₂ (w.bytes / sz.bytes) sz.bits
            (readZmmWidth w sr s) (s.readZmm dr) (w.bytes / sz.bytes) 0 0 0#512 (Nat.sub_zero _),
            writeZmmWidth_setMem]
          exact ⟨sameNonMem_self_setMem _ _, rfl, rfl⟩
        | mem addr =>
          dsimp only
          by_cases hz : (evexMaskPopcount s mask (w.bytes / sz.bytes) * sz.bytes == 0) = true
          · simp only [hz, ↓reduceIte]
            rw [evalEvexCompressExpand_scatter_setMem mask s m₂ (w.bytes / sz.bytes) sz.bits
              0#512 (s.readZmm dr) (w.bytes / sz.bytes) 0 0 0#512 (Nat.sub_zero _),
              writeZmmWidth_setMem]
            exact ⟨sameNonMem_self_setMem _ _, rfl, rfl⟩
          · have hzF := Bool.eq_false_iff.mpr hz
            simp only [hzF, Bool.false_eq_true, ↓reduceIte, canRead_eq_of_samePerms hp]
            by_cases hcr2 : m₂.canRead (evalAddr s addr insnLen)
                (evexMaskPopcount s mask (w.bytes / sz.bytes) * sz.bytes) = true
            · have hcr1 : s.mem.canRead (evalAddr s addr insnLen)
                  (evexMaskPopcount s mask (w.bytes / sz.bytes) * sz.bytes) = true :=
                (canRead_eq_of_samePerms hp _ _).trans hcr2
              simp only [hcr2, Bool.not_true, Bool.false_eq_true, ↓reduceIte]
              have hrd := evexCompressExpand_readDense_eq_of_agree (s := s) (m₂ := m₂)
                (sz := sz) (va := evalAddr s addr insnLen)
                (cnt := evexMaskPopcount s mask (w.bytes / sz.bytes)) hp (fun a hsp =>
                  hread a ⟨evalAddr s addr insnLen,
                    evexMaskPopcount s mask (w.bytes / sz.bytes) * sz.bytes,
                    by dsimp only [instEffectsBase]; simp [hc, hzF, memReadEff, hcr1], hsp⟩)
                (evexMaskPopcount s mask (w.bytes / sz.bytes)) 0 0#512 (Nat.sub_zero _)
              rw [← hrd, evalEvexCompressExpand_scatter_setMem mask s m₂ (w.bytes / sz.bytes) sz.bits
                _ (s.readZmm dr) (w.bytes / sz.bytes) 0 0 0#512 (Nat.sub_zero _),
                writeZmmWidth_setMem]
              exact ⟨sameNonMem_self_setMem _ _, rfl, rfl⟩
            · have hcr2F := Bool.eq_false_iff.mpr hcr2
              simp only [hcr2F, Bool.not_false, ↓reduceIte]
              exact ⟨sameNonMem_self_setMem _ _, rfl, rfl⟩
  · have hcF := Bool.eq_false_iff.mpr hc
    simp only [hcF, Bool.not_false, ↓reduceIte]; exact ⟨sameNonMem_self_setMem _ _, rfl, rfl⟩

private theorem setMem_movbeLoad (sz : OpSize) (dst : Reg64) (addr : MemAddr) (insnLen : Nat) (s : State) (m₂ : Memory) (hp : SameMemPerms s.mem m₂)
    (hread : ∀ a, InReadFootprint (instEffectsBase s (execInstPure (.movbeLoad sz dst addr) insnLen s).state (.movbeLoad sz dst addr) insnLen) a →
      s.mem.read8 a = m₂.read8 a) :
    SameResult (execInstPure (.movbeLoad sz dst addr) insnLen s) (execInstPure (.movbeLoad sz dst addr) insnLen (s.setMem m₂)) := by
  dsimp only [execInstPure, execInstWithSvc]; dsimp only [evalMovbeLoad]; simp only [setMem_cpu, setMem_mem, setMem_evalAddr, setMem_rip]
  by_cases hc : s.cpu.movbe = true
  · simp only [hc, Bool.not_true, Bool.false_eq_true, ↓reduceIte]
    have hr : readOpSize s.mem sz (evalAddr s addr insnLen) = readOpSize m₂ sz (evalAddr s addr insnLen) :=
      readOpSize_eq_of_agree hp (fun hcr a hsp => hread a ⟨_, _, by dsimp only [instEffectsBase]; simp [hc, memReadEff, hcr], hsp⟩)
    rw [← hr]
    cases readOpSize s.mem sz (evalAddr s addr insnLen) with
    | none => exact ⟨sameNonMem_self_setMem _ _, rfl, rfl⟩
    | some _ => cases sz <;> exact ⟨⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩, rfl, rfl⟩
  · have hcF : s.cpu.movbe = false := Bool.eq_false_iff.mpr hc
    simp only [hcF, Bool.not_false, ↓reduceIte]; exact ⟨sameNonMem_self_setMem _ _, rfl, rfl⟩

private theorem setMem_lods (sz : OpSize) (pfx : RepPrefix) (insnLen : Nat) (s : State) (m₂ : Memory) (hp : SameMemPerms s.mem m₂)
    (hread : ∀ a, InReadFootprint (instEffectsBase s (execInstPure (.lods sz pfx) insnLen s).state (.lods sz pfx) insnLen) a →
      s.mem.read8 a = m₂.read8 a) :
    SameResult (execInstPure (.lods sz pfx) insnLen s) (execInstPure (.lods sz pfx) insnLen (s.setMem m₂)) := by
  dsimp only [execInstPure, execInstWithSvc, evalLods, setMem_readReg64, setMem_rflags, setMem_rip, setMem_mem]
  by_cases hzero : (pfx != .none && s.readReg64 .rcx == 0#64) = true
  · simp only [hzero, ↓reduceIte]; exact ⟨sameNonMem_self_setMem _ _, rfl, rfl⟩
  · have hzeroF := Bool.eq_false_iff.mpr hzero
    simp only [hzeroF, Bool.false_eq_true, ↓reduceIte]
    have hr : readOpSize s.mem sz (s.readReg64 .rsi) = readOpSize m₂ sz (s.readReg64 .rsi) :=
      readOpSize_eq_of_agree hp (fun hcr a hsp => hread a ⟨_, _, by dsimp only [instEffectsBase]; simp only [hzeroF, Bool.false_eq_true, ↓reduceIte, memReadEff, hcr, List.mem_singleton], hsp⟩)
    rw [← hr]
    cases readOpSize s.mem sz (s.readReg64 .rsi) with
    | none => exact ⟨sameNonMem_self_setMem _ _, rfl, rfl⟩
    | some v =>
      dsimp only []
      have hs1 := snm_writeReg64 (snm_writeRegSize (sameNonMem_self_setMem s m₂) sz .rax v) .rsi
        (s.readReg64 .rsi + stringStepDelta sz s.rflags.df)
      by_cases hpfx : (pfx != .none) = true
      · simp only [hpfx, ↓reduceIte]
        rw [← snm_readReg64 hs1 .rcx]
        exact ⟨snm_setRip (snm_writeReg64 hs1 .rcx _) _, rfl, rfl⟩
      · have hpfxF := Bool.eq_false_iff.mpr hpfx
        simp only [hpfxF, Bool.false_eq_true, ↓reduceIte]
        exact ⟨snm_setRip hs1 _, rfl, rfl⟩

private theorem setMem_mov (sz : OpSize) (dst : RmOperand) (src : Operand) (insnLen : Nat) (s : State) (m₂ : Memory) (hp : SameMemPerms s.mem m₂)
    (hread : ∀ a, InReadFootprint (instEffectsBase s (execInstPure (.mov sz dst src) insnLen s).state (.mov sz dst src) insnLen) a →
      s.mem.read8 a = m₂.read8 a) :
    SameResult (execInstPure (.mov sz dst src) insnLen s) (execInstPure (.mov sz dst src) insnLen (s.setMem m₂)) := by
  have hs : readOperand s sz src insnLen = readOperand (s.setMem m₂) sz src insnLen := by
    apply readOperand_eq_of_agree hp
    intro a ha; apply hread a
    cases src with
    | reg _ | reg8 _ | imm _ => simp [opReadEff, InReadFootprint] at ha
    | mem addr =>
      rcases ha with ⟨ea, n, hmem, hsp⟩
      cases hcr : s.mem.canRead (evalAddr s addr insnLen) sz.bytes with
      | false => simp [opReadEff, memReadEff, hcr] at hmem
      | true =>
        simp only [opReadEff, memReadEff, hcr, ↓reduceIte, List.mem_singleton, AsmCore.Effect.memRead.injEq] at hmem
        rcases hmem with ⟨rfl, rfl⟩
        exact ⟨_, _, by dsimp only [instEffectsBase]; simp [hcr], hsp⟩
  dsimp only [execInstPure, execInstWithSvc]; rw [← hs]
  cases readOperand s sz src insnLen with
  | error _ => exact ⟨sameNonMem_self_setMem _ _, rfl, rfl⟩
  | ok _ => dsimp only; close_writeRm hp, dst, sz

private theorem setMem_cmovcc (cc : CondCode) (sz : OpSize) (dst : Reg64) (src : RmOperand) (insnLen : Nat) (s : State) (m₂ : Memory) (hp : SameMemPerms s.mem m₂)
    (hread : ∀ a, InReadFootprint (instEffectsBase s (execInstPure (.cmovcc cc sz dst src) insnLen s).state (.cmovcc cc sz dst src) insnLen) a →
      s.mem.read8 a = m₂.read8 a) :
    SameResult (execInstPure (.cmovcc cc sz dst src) insnLen s) (execInstPure (.cmovcc cc sz dst src) insnLen (s.setMem m₂)) := by
  have hr := readRmOperand_eq_of_agree (s := s) (m₂ := m₂) (sz := sz) (rm := src) (insnLen := insnLen) hp
    (fun a ha => hread a (by dsimp only [instEffectsBase]; simpa using ha))
  dsimp only [execInstPure, execInstWithSvc]; simp only [setMem_rflags, setMem_rip, setMem_readReg32]; rw [← hr]
  cases readRmOperand s sz src insnLen with
  | error _ => exact ⟨sameNonMem_self_setMem _ _, rfl, rfl⟩
  | ok _ =>
    dsimp only
    by_cases hc : evalCond cc s.rflags = true
    · simp only [hc, ↓reduceIte]
      cases sz <;> exact ⟨⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩, rfl, rfl⟩
    · have hcF : evalCond cc s.rflags = false := Bool.eq_false_iff.mpr hc
      simp only [hcF, Bool.false_eq_true, ↓reduceIte]
      cases (sz == OpSize.D32) <;> exact ⟨⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩, rfl, rfl⟩

private theorem setMem_tzcnt (sz : OpSize) (dst : Reg64) (src : RmOperand) (insnLen : Nat) (s : State) (m₂ : Memory) (hp : SameMemPerms s.mem m₂)
    (hread : ∀ a, InReadFootprint (instEffectsBase s (execInstPure (.tzcnt sz dst src) insnLen s).state (.tzcnt sz dst src) insnLen) a →
      s.mem.read8 a = m₂.read8 a) :
    SameResult (execInstPure (.tzcnt sz dst src) insnLen s) (execInstPure (.tzcnt sz dst src) insnLen (s.setMem m₂)) := by
  have hr := readRmOperand_eq_of_agree (s := s) (m₂ := m₂) (sz := sz) (rm := src) (insnLen := insnLen) hp
    (fun a ha => hread a (by dsimp only [instEffectsBase]; simpa using ha))
  dsimp only [execInstPure, execInstWithSvc]; simp only [setMem_cpu]
  by_cases hc : s.cpu.bmi1 = true
  · dsimp only [evalBitCount]; simp only [hc, ↓reduceIte]; rw [← hr]
    cases readRmOperand s sz src insnLen with
    | error _ => exact ⟨sameNonMem_self_setMem _ _, rfl, rfl⟩
    | ok _ =>
      simp only [setMem_rflags, setMem_rip]
      exact ⟨sameNonMem_writeRegSize_rflags_rip .., rfl, rfl⟩
  · have hcF : s.cpu.bmi1 = false := Bool.eq_false_iff.mpr hc
    dsimp only [evalBitScan]; simp only [hcF, Bool.false_eq_true, ↓reduceIte]; rw [← hr]
    cases readRmOperand s sz src insnLen with
    | error _ => exact ⟨sameNonMem_self_setMem _ _, rfl, rfl⟩
    | ok v =>
      simp only [setMem_rflags, setMem_rip]
      cases lowestSetBitAux v sz.bits sz.bits
      · exact ⟨sameNonMem_self_setMem _ _, rfl, rfl⟩
      · exact ⟨sameNonMem_writeRegSize_rflags_rip .., rfl, rfl⟩

private theorem setMem_lzcnt (sz : OpSize) (dst : Reg64) (src : RmOperand) (insnLen : Nat) (s : State) (m₂ : Memory) (hp : SameMemPerms s.mem m₂)
    (hread : ∀ a, InReadFootprint (instEffectsBase s (execInstPure (.lzcnt sz dst src) insnLen s).state (.lzcnt sz dst src) insnLen) a →
      s.mem.read8 a = m₂.read8 a) :
    SameResult (execInstPure (.lzcnt sz dst src) insnLen s) (execInstPure (.lzcnt sz dst src) insnLen (s.setMem m₂)) := by
  have hr := readRmOperand_eq_of_agree (s := s) (m₂ := m₂) (sz := sz) (rm := src) (insnLen := insnLen) hp
    (fun a ha => hread a (by dsimp only [instEffectsBase]; simpa using ha))
  dsimp only [execInstPure, execInstWithSvc]; simp only [setMem_cpu]
  by_cases hc : s.cpu.lzcnt = true
  · dsimp only [evalBitCount]; simp only [hc, ↓reduceIte]; rw [← hr]
    cases readRmOperand s sz src insnLen with
    | error _ => exact ⟨sameNonMem_self_setMem _ _, rfl, rfl⟩
    | ok _ =>
      simp only [setMem_rflags, setMem_rip]
      exact ⟨sameNonMem_writeRegSize_rflags_rip .., rfl, rfl⟩
  · have hcF : s.cpu.lzcnt = false := Bool.eq_false_iff.mpr hc
    dsimp only [evalBitScan]; simp only [hcF, Bool.false_eq_true, ↓reduceIte]; rw [← hr]
    cases readRmOperand s sz src insnLen with
    | error _ => exact ⟨sameNonMem_self_setMem _ _, rfl, rfl⟩
    | ok v =>
      simp only [setMem_rflags, setMem_rip]
      cases highestSetBitAux v sz.bits
      · exact ⟨sameNonMem_self_setMem _ _, rfl, rfl⟩
      · exact ⟨sameNonMem_writeRegSize_rflags_rip .., rfl, rfl⟩

private theorem setMem_popcnt (sz : OpSize) (dst : Reg64) (src : RmOperand) (insnLen : Nat) (s : State) (m₂ : Memory) (hp : SameMemPerms s.mem m₂)
    (hread : ∀ a, InReadFootprint (instEffectsBase s (execInstPure (.popcnt sz dst src) insnLen s).state (.popcnt sz dst src) insnLen) a →
      s.mem.read8 a = m₂.read8 a) :
    SameResult (execInstPure (.popcnt sz dst src) insnLen s) (execInstPure (.popcnt sz dst src) insnLen (s.setMem m₂)) := by
  dsimp only [execInstPure, execInstWithSvc]; simp only [setMem_cpu]
  by_cases hc : s.cpu.popcnt = true
  · dsimp only [evalPopcnt]; simp only [hc, Bool.not_true, Bool.false_eq_true, ↓reduceIte]
    have hr := readRmOperand_eq_of_agree (s := s) (m₂ := m₂) (sz := sz) (rm := src) (insnLen := insnLen) hp
      (fun a ha => hread a (by dsimp only [instEffectsBase]; simpa [hc] using ha))
    rw [← hr]
    cases readRmOperand s sz src insnLen with
    | error _ => exact ⟨sameNonMem_self_setMem _ _, rfl, rfl⟩
    | ok _ =>
      simp only [setMem_rflags, setMem_rip]
      exact ⟨sameNonMem_writeRegSize_rflags_rip .., rfl, rfl⟩
  · have hcF : s.cpu.popcnt = false := Bool.eq_false_iff.mpr hc
    simp only [hcF, Bool.not_false, ↓reduceIte]; exact ⟨sameNonMem_self_setMem _ _, rfl, rfl⟩

private theorem setMem_bzhi (sz : OpSize) (dst : Reg64) (src : RmOperand) (src2 : Reg64) (insnLen : Nat) (s : State) (m₂ : Memory) (hp : SameMemPerms s.mem m₂)
    (hread : ∀ a, InReadFootprint (instEffectsBase s (execInstPure (.bzhi sz dst src src2) insnLen s).state (.bzhi sz dst src src2) insnLen) a →
      s.mem.read8 a = m₂.read8 a) :
    SameResult (execInstPure (.bzhi sz dst src src2) insnLen s) (execInstPure (.bzhi sz dst src src2) insnLen (s.setMem m₂)) := by
  dsimp only [execInstPure, execInstWithSvc]; dsimp only [evalBzhi]; simp only [setMem_cpu]
  by_cases hc : s.cpu.bmi2 = true
  · simp only [hc, Bool.not_true, Bool.false_eq_true, ↓reduceIte]
    have hr := readRmOperand_eq_of_agree (s := s) (m₂ := m₂) (sz := sz) (rm := src) (insnLen := insnLen) hp
      (fun a ha => hread a (by dsimp only [instEffectsBase]; simpa [hc] using ha))
    rw [← hr]
    cases readRmOperand s sz src insnLen with
    | error _ => exact ⟨sameNonMem_self_setMem _ _, rfl, rfl⟩
    | ok _ =>
      simp only [setMem_readReg64, setMem_rflags, setMem_rip]
      exact ⟨sameNonMem_writeRegSize_rflags_rip .., rfl, rfl⟩
  · have hcF : s.cpu.bmi2 = false := Bool.eq_false_iff.mpr hc
    simp only [hcF, Bool.not_false, ↓reduceIte]; exact ⟨sameNonMem_self_setMem _ _, rfl, rfl⟩

private theorem setMem_mulx (sz : OpSize) (dst : Reg64) (dstLo : Reg64) (src : RmOperand) (insnLen : Nat) (s : State) (m₂ : Memory) (hp : SameMemPerms s.mem m₂)
    (hread : ∀ a, InReadFootprint (instEffectsBase s (execInstPure (.mulx sz dst dstLo src) insnLen s).state (.mulx sz dst dstLo src) insnLen) a →
      s.mem.read8 a = m₂.read8 a) :
    SameResult (execInstPure (.mulx sz dst dstLo src) insnLen s) (execInstPure (.mulx sz dst dstLo src) insnLen (s.setMem m₂)) := by
  dsimp only [execInstPure, execInstWithSvc]; dsimp only [evalMulx]; simp only [setMem_cpu]
  by_cases hc : s.cpu.bmi2 = true
  · simp only [hc, Bool.not_true, Bool.false_eq_true, ↓reduceIte]
    have hr := readRmOperand_eq_of_agree (s := s) (m₂ := m₂) (sz := sz) (rm := src) (insnLen := insnLen) hp
      (fun a ha => hread a (by dsimp only [instEffectsBase]; simpa [hc] using ha))
    rw [← hr]
    cases readRmOperand s sz src insnLen with
    | error _ => exact ⟨sameNonMem_self_setMem _ _, rfl, rfl⟩
    | ok _ =>
      simp only [setMem_readRegSize, setMem_rip]
      exact ⟨sameNonMem_writeRegSize2_rip .., rfl, rfl⟩
  · have hcF : s.cpu.bmi2 = false := Bool.eq_false_iff.mpr hc
    simp only [hcF, Bool.not_false, ↓reduceIte]; exact ⟨sameNonMem_self_setMem _ _, rfl, rfl⟩

private theorem setMem_push (sz : OpSize) (src : Operand) (insnLen : Nat) (s : State) (m₂ : Memory) (hp : SameMemPerms s.mem m₂)
    (hread : ∀ a, InReadFootprint (instEffectsBase s (execInstPure (.push sz src) insnLen s).state (.push sz src) insnLen) a →
      s.mem.read8 a = m₂.read8 a) :
    SameResult (execInstPure (.push sz src) insnLen s) (execInstPure (.push sz src) insnLen (s.setMem m₂)) := by
  have hs : readOperand s sz src insnLen = readOperand (s.setMem m₂) sz src insnLen := by
    apply readOperand_eq_of_agree hp
    intro a ha; apply hread a
    cases src with
    | reg _ | reg8 _ | imm _ => simp [opReadEff, InReadFootprint] at ha
    | mem addr =>
      rcases ha with ⟨ea, n, hmem, hsp⟩
      cases hcr : s.mem.canRead (evalAddr s addr insnLen) sz.bytes with
      | false => simp [opReadEff, memReadEff, hcr] at hmem
      | true =>
        simp only [opReadEff, memReadEff, hcr, ↓reduceIte, List.mem_singleton, AsmCore.Effect.memRead.injEq] at hmem
        rcases hmem with ⟨rfl, rfl⟩
        exact ⟨_, _, by dsimp only [instEffectsBase]; simp [hcr], hsp⟩
  dsimp only [execInstPure, execInstWithSvc]; rw [← hs]
  cases readOperand s sz src insnLen with
  | error _ => exact ⟨sameNonMem_self_setMem _ _, rfl, rfl⟩
  | ok _ => dsimp only; close_writeOpSize hp

private theorem setMem_pop (sz : OpSize) (dst : RmOperand) (insnLen : Nat) (s : State) (m₂ : Memory) (hp : SameMemPerms s.mem m₂)
    (hread : ∀ a, InReadFootprint (instEffectsBase s (execInstPure (.pop sz dst) insnLen s).state (.pop sz dst) insnLen) a →
      s.mem.read8 a = m₂.read8 a) :
    SameResult (execInstPure (.pop sz dst) insnLen s) (execInstPure (.pop sz dst) insnLen (s.setMem m₂)) := by
  have hr : readOpSize s.mem sz (s.readReg64 .rsp) = readOpSize m₂ sz (s.readReg64 .rsp) :=
    readOpSize_eq_of_agree hp (fun hcr a hsp => hread a ⟨_, _, by dsimp only [instEffectsBase]; simp [hcr], hsp⟩)
  dsimp only [execInstPure, execInstWithSvc]; simp only [setMem_mem, setMem_readReg64]; rw [← hr]
  cases readOpSize s.mem sz (s.readReg64 .rsp) with
  | none => exact ⟨sameNonMem_self_setMem _ _, rfl, rfl⟩
  | some _ =>
    dsimp only
    cases dst with
    | reg _ =>
      cases sz <;> exact ⟨⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩, rfl, rfl⟩
    | reg8 _ =>
      exact ⟨⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩, rfl, rfl⟩
    | mem addr =>
      simp only [writeRmOperand_mem_eq_ite, writeReg64_mem, setMem_mem, setMem_rip]
      have hea : evalAddr ((s.setMem m₂).writeReg64 .rsp (s.readReg64 .rsp + BitVec.ofNat 64 sz.bytes)) addr insnLen =
          evalAddr (s.writeReg64 .rsp (s.readReg64 .rsp + BitVec.ofNat 64 sz.bytes)) addr insnLen := rfl
      simp only [hea, canWrite_eq_of_samePerms hp]
      cases m₂.canWrite (evalAddr (s.writeReg64 .rsp (s.readReg64 .rsp + BitVec.ofNat 64 sz.bytes)) addr insnLen) sz.bytes with
      | false => exact ⟨sameNonMem_self_setMem _ _, rfl, rfl⟩
      | true => exact ⟨⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩, rfl, rfl⟩

private theorem setMem_callInd (target : RmOperand) (insnLen : Nat) (s : State) (m₂ : Memory) (hp : SameMemPerms s.mem m₂)
    (hread : ∀ a, InReadFootprint (instEffectsBase s (execInstPure (.callInd target) insnLen s).state (.callInd target) insnLen) a →
      s.mem.read8 a = m₂.read8 a) :
    SameResult (execInstPure (.callInd target) insnLen s) (execInstPure (.callInd target) insnLen (s.setMem m₂)) := by
  have hr : readRmOperand s .Q64 target insnLen = readRmOperand (s.setMem m₂) .Q64 target insnLen := by
    apply readRmOperand_eq_of_agree hp
    intro a ha; apply hread a
    cases target with
    | reg _ | reg8 _ => simp [rmReadEff, InReadFootprint] at ha
    | mem addr =>
      rcases ha with ⟨ea, n, hmem, hsp⟩
      cases hcr : s.mem.canRead (evalAddr s addr insnLen) 8 with
      | false => simp [rmReadEff, memReadEff, hcr] at hmem
      | true =>
        simp only [rmReadEff, memReadEff, hcr, ↓reduceIte, List.mem_singleton, AsmCore.Effect.memRead.injEq] at hmem
        rcases hmem with ⟨rfl, rfl⟩
        exact ⟨_, _, by dsimp only [instEffectsBase]; simp [hcr], hsp⟩
  dsimp only [execInstPure, execInstWithSvc]; rw [← hr]
  cases readRmOperand s .Q64 target insnLen with
  | error _ => exact ⟨sameNonMem_self_setMem _ _, rfl, rfl⟩
  | ok _ => dsimp only; close_writeOpSize hp

private theorem setMem_movs (sz : OpSize) (pfx : RepPrefix) (insnLen : Nat) (s : State) (m₂ : Memory) (hp : SameMemPerms s.mem m₂)
    (hread : ∀ a, InReadFootprint (instEffectsBase s (execInstPure (.movs sz pfx) insnLen s).state (.movs sz pfx) insnLen) a →
      s.mem.read8 a = m₂.read8 a) :
    SameResult (execInstPure (.movs sz pfx) insnLen s) (execInstPure (.movs sz pfx) insnLen (s.setMem m₂)) := by
  dsimp only [execInstPure, execInstWithSvc]; simp only [setMem_readReg64, setMem_rflags, setMem_rip]
  by_cases hzero : (pfx != .none && s.readReg64 .rcx == 0#64) = true
  · simp only [hzero, ↓reduceIte]; exact ⟨sameNonMem_self_setMem _ _, rfl, rfl⟩
  · have hzeroF : (pfx != .none && s.readReg64 .rcx == 0#64) = false := Bool.eq_false_iff.mpr hzero
    simp only [hzeroF, Bool.false_eq_true, ↓reduceIte, setMem_mem]
    have hr : readOpSize s.mem sz (s.readReg64 .rsi) = readOpSize m₂ sz (s.readReg64 .rsi) :=
      readOpSize_eq_of_agree hp (fun hcr a hsp => hread a ⟨_, _, by dsimp only [instEffectsBase]; simp [hzeroF, hcr], hsp⟩)
    rw [← hr]
    cases readOpSize s.mem sz (s.readReg64 .rsi) with
    | none => exact ⟨sameNonMem_self_setMem _ _, rfl, rfl⟩
    | some _ =>
      dsimp only
      by_cases hpfx : (pfx != .none) = true
      · simp only [hpfx, ↓reduceIte]; close_writeOpSize hp
      · have hpfxF : (pfx != .none) = false := Bool.eq_false_iff.mpr hpfx
        simp only [hpfxF, Bool.false_eq_true, ↓reduceIte]; close_writeOpSize hp

private theorem setMem_scas (sz : OpSize) (pfx : RepPrefix) (insnLen : Nat) (s : State) (m₂ : Memory) (hp : SameMemPerms s.mem m₂)
    (hread : ∀ a, InReadFootprint (instEffectsBase s (execInstPure (.scas sz pfx) insnLen s).state (.scas sz pfx) insnLen) a →
      s.mem.read8 a = m₂.read8 a) :
    SameResult (execInstPure (.scas sz pfx) insnLen s) (execInstPure (.scas sz pfx) insnLen (s.setMem m₂)) := by
  dsimp only [execInstPure, execInstWithSvc]; simp only [setMem_readReg64, setMem_readRegSize, setMem_rflags, setMem_rip]
  by_cases hzero : (pfx != .none && s.readReg64 .rcx == 0#64) = true
  · simp only [hzero, ↓reduceIte]; exact ⟨sameNonMem_self_setMem _ _, rfl, rfl⟩
  · have hzeroF : (pfx != .none && s.readReg64 .rcx == 0#64) = false := Bool.eq_false_iff.mpr hzero
    simp only [hzeroF, Bool.false_eq_true, ↓reduceIte, setMem_mem]
    have hr : readOpSize s.mem sz (s.readReg64 .rdi) = readOpSize m₂ sz (s.readReg64 .rdi) :=
      readOpSize_eq_of_agree hp (fun hcr a hsp => hread a ⟨_, _, by dsimp only [instEffectsBase]; simp [hzeroF, memReadEff, hcr], hsp⟩)
    rw [← hr]
    cases readOpSize s.mem sz (s.readReg64 .rdi) with
    | none => exact ⟨sameNonMem_self_setMem _ _, rfl, rfl⟩
    | some _ => dsimp only; cases (pfx != .none) <;> exact ⟨⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩, rfl, rfl⟩

private theorem setMem_cmps (sz : OpSize) (pfx : RepPrefix) (insnLen : Nat) (s : State) (m₂ : Memory) (hp : SameMemPerms s.mem m₂)
    (hread : ∀ a, InReadFootprint (instEffectsBase s (execInstPure (.cmps sz pfx) insnLen s).state (.cmps sz pfx) insnLen) a →
      s.mem.read8 a = m₂.read8 a) :
    SameResult (execInstPure (.cmps sz pfx) insnLen s) (execInstPure (.cmps sz pfx) insnLen (s.setMem m₂)) := by
  dsimp only [execInstPure, execInstWithSvc]; simp only [setMem_readReg64, setMem_rflags, setMem_rip]
  by_cases hzero : (pfx != .none && s.readReg64 .rcx == 0#64) = true
  · simp only [hzero, ↓reduceIte]; exact ⟨sameNonMem_self_setMem _ _, rfl, rfl⟩
  · have hzeroF : (pfx != .none && s.readReg64 .rcx == 0#64) = false := Bool.eq_false_iff.mpr hzero
    simp only [hzeroF, Bool.false_eq_true, ↓reduceIte, setMem_mem]
    have hr1 : readOpSize s.mem sz (s.readReg64 .rsi) = readOpSize m₂ sz (s.readReg64 .rsi) :=
      readOpSize_eq_of_agree hp (fun hcr a hsp => hread a ⟨_, _, by dsimp only [instEffectsBase]; simp [hzeroF, hcr], hsp⟩)
    rw [← hr1]
    cases h1 : readOpSize s.mem sz (s.readReg64 .rsi) with
    | none => exact ⟨sameNonMem_self_setMem _ _, rfl, rfl⟩
    | some _ =>
      have hcr1 := readOpSize_some_canRead h1
      have hr2 : readOpSize s.mem sz (s.readReg64 .rdi) = readOpSize m₂ sz (s.readReg64 .rdi) :=
        readOpSize_eq_of_agree hp (fun hcr2 a hsp =>
          hread a ⟨_, _, by dsimp only [instEffectsBase]; simp [hzeroF, hcr1, memReadEff, hcr2], hsp⟩)
      rw [← hr2]
      cases readOpSize s.mem sz (s.readReg64 .rdi) with
      | none => exact ⟨sameNonMem_self_setMem _ _, rfl, rfl⟩
      | some _ => dsimp only; cases (pfx != .none) <;> exact ⟨⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩, rfl, rfl⟩

private theorem setMem_movss (dst : XmmRm) (src : XmmRm) (insnLen : Nat) (s : State) (m₂ : Memory) (hp : SameMemPerms s.mem m₂)
    (hread : ∀ a, InReadFootprint (instEffectsBase s (execInstPure (.movss dst src) insnLen s).state (.movss dst src) insnLen) a →
      s.mem.read8 a = m₂.read8 a) :
    SameResult (execInstPure (.movss dst src) insnLen s) (execInstPure (.movss dst src) insnLen (s.setMem m₂)) := by
  dsimp only [execInstPure, execInstWithSvc]; dsimp only [evalMovScalar]; simp only [Bool.false_eq_true, ↓reduceIte]
  cases dst <;> cases src
  · exact ⟨sameNonMem_self_setMem _ _, rfl, rfl⟩
  · rename_i d addr
    have hr : readOpSize s.mem .D32 (evalAddr s addr insnLen) =
        readOpSize m₂ .D32 (evalAddr s addr insnLen) :=
      readOpSize_eq_of_agree hp (fun hcr a hsp =>
        hread a ⟨_, _, by dsimp only [instEffectsBase]; simp [xmmReadEff, xmmWriteEff, memReadEff, hcr], hsp⟩)
    simp only [setMem_mem, setMem_evalAddr]
    rw [← hr]
    cases readOpSize s.mem .D32 (evalAddr s addr insnLen) <;> exact ⟨sameNonMem_self_setMem _ _, rfl, rfl⟩
  · rename_i addr r
    close_writeOpSize hp
  · exact ⟨sameNonMem_self_setMem _ _, rfl, rfl⟩

private theorem setMem_movsd (dst : XmmRm) (src : XmmRm) (insnLen : Nat) (s : State) (m₂ : Memory) (hp : SameMemPerms s.mem m₂)
    (hread : ∀ a, InReadFootprint (instEffectsBase s (execInstPure (.movsd dst src) insnLen s).state (.movsd dst src) insnLen) a →
      s.mem.read8 a = m₂.read8 a) :
    SameResult (execInstPure (.movsd dst src) insnLen s) (execInstPure (.movsd dst src) insnLen (s.setMem m₂)) := by
  dsimp only [execInstPure, execInstWithSvc]; dsimp only [evalMovScalar]; simp only [↓reduceIte]
  cases dst <;> cases src
  · exact ⟨sameNonMem_self_setMem _ _, rfl, rfl⟩
  · rename_i d addr
    have hr : readOpSize s.mem .Q64 (evalAddr s addr insnLen) =
        readOpSize m₂ .Q64 (evalAddr s addr insnLen) :=
      readOpSize_eq_of_agree hp (fun hcr a hsp =>
        hread a ⟨_, _, by dsimp only [instEffectsBase]; simp [xmmReadEff, xmmWriteEff, memReadEff, hcr], hsp⟩)
    simp only [setMem_mem, setMem_evalAddr]
    rw [← hr]
    cases readOpSize s.mem .Q64 (evalAddr s addr insnLen) <;> exact ⟨sameNonMem_self_setMem _ _, rfl, rfl⟩
  · rename_i addr r
    close_writeOpSize hp
  · exact ⟨sameNonMem_self_setMem _ _, rfl, rfl⟩

private theorem setMem_movqXmm (dst : XmmRm) (src : XmmRm) (insnLen : Nat) (s : State) (m₂ : Memory) (hp : SameMemPerms s.mem m₂)
    (hread : ∀ a, InReadFootprint (instEffectsBase s (execInstPure (.movqXmm dst src) insnLen s).state (.movqXmm dst src) insnLen) a →
      s.mem.read8 a = m₂.read8 a) :
    SameResult (execInstPure (.movqXmm dst src) insnLen s) (execInstPure (.movqXmm dst src) insnLen (s.setMem m₂)) := by
  cases dst <;> cases src
  · exact ⟨sameNonMem_self_setMem _ _, rfl, rfl⟩
  · rename_i d srcAddr
    have hr : readXmmRm64 s (.mem srcAddr) insnLen = readXmmRm64 (s.setMem m₂) (.mem srcAddr) insnLen := by
      apply readXmmRm64_eq_of_agree hp
      intro a ha; apply hread a
      rcases ha with ⟨ea, n, hmem, hsp⟩
      cases hcr : s.mem.canRead (evalAddr s srcAddr insnLen) 8 with
      | false => simp [xmmReadEff, memReadEff, hcr] at hmem
      | true =>
        simp only [xmmReadEff, Bool.false_and, Bool.false_eq_true, ↓reduceIte, memReadEff, hcr,
          List.mem_singleton, AsmCore.Effect.memRead.injEq] at hmem
        rcases hmem with ⟨rfl, rfl⟩
        exact ⟨_, _, by dsimp only [instEffectsBase]; simp [hcr], hsp⟩
    dsimp only [execInstPure, execInstWithSvc]; dsimp only [evalMovqXmm]; rw [← hr]
    cases readXmmRm64 s (.mem srcAddr) insnLen <;> exact ⟨sameNonMem_self_setMem _ _, rfl, rfl⟩
  · rename_i dstAddr r
    dsimp only [execInstPure, execInstWithSvc]; dsimp only [evalMovqXmm]; simp only [readXmmRm64]
    close_writeOpSize hp
  · exact ⟨sameNonMem_self_setMem _ _, rfl, rfl⟩

private theorem setMem_ldmxcsr (src : MemAddr) (insnLen : Nat) (s : State) (m₂ : Memory) (hp : SameMemPerms s.mem m₂)
    (hread : ∀ a, InReadFootprint (instEffectsBase s (execInstPure (.ldmxcsr src) insnLen s).state (.ldmxcsr src) insnLen) a →
      s.mem.read8 a = m₂.read8 a) :
    SameResult (execInstPure (.ldmxcsr src) insnLen s) (execInstPure (.ldmxcsr src) insnLen (s.setMem m₂)) := by
  have hr : readOpSize s.mem .D32 (evalAddr s src insnLen) =
      readOpSize m₂ .D32 (evalAddr s src insnLen) :=
    readOpSize_eq_of_agree hp (fun hcr a hsp =>
      hread a ⟨_, _, by dsimp only [instEffectsBase]; simp [memReadEff, hcr], hsp⟩)
  dsimp only [execInstPure, execInstWithSvc]; simp only [setMem_mem]
  have hea : evalAddr (s.setMem m₂) src insnLen = evalAddr s src insnLen := rfl
  rw [hea, ← hr]
  cases readOpSize s.mem .D32 (evalAddr s src insnLen) with
  | none => exact ⟨sameNonMem_self_setMem _ _, rfl, rfl⟩
  | some _ =>
    dsimp only
    split; · exact ⟨sameNonMem_self_setMem _ _, rfl, rfl⟩
    split <;> exact ⟨sameNonMem_self_setMem _ _, rfl, rfl⟩

private theorem setMem_vexMovdFromXmm (dst : RmOperand) (src : XmmReg) (insnLen : Nat) (s : State) (m₂ : Memory) (hp : SameMemPerms s.mem m₂) :
    SameResult (execInstPure (.vexMovdFromXmm dst src) insnLen s) (execInstPure (.vexMovdFromXmm dst src) insnLen (s.setMem m₂)) := by
  dsimp only [execInstPure, execInstWithSvc]; dsimp only [evalVexMovdFromXmm]; simp only [setMem_cpu, setMem_readXmm, setMem_rip]
  by_cases hc : s.cpu.avxEnabled = true
  · simp only [hc, Bool.not_true, Bool.false_eq_true, ↓reduceIte]
    have hw := writeRmOperand_sameNonMem (s := s) (m₂ := m₂) (sz := .D32) (rm := dst)
      (v := ((s.readXmm src).extractLsb' 0 32).zeroExtend 64) (insnLen := insnLen) hp
    cases h1 : writeRmOperand s .D32 dst _ insnLen <;>
    cases h2 : writeRmOperand (s.setMem m₂) .D32 dst _ insnLen <;>
    rw [h1, h2] at hw
    · subst hw; exact ⟨sameNonMem_self_setMem _ _, rfl, rfl⟩
    · cases hw
    · cases hw
    · rcases hw.1 with ⟨r1, r2, rv, rk, r3, r4, r5, r6, r7, r8, r9, r10⟩
      exact ⟨⟨r1, r2, rv, rk, rfl, r4, r5, r6, r7, r8, r9, r10⟩, rfl, rfl⟩
  · have hcF := Bool.eq_false_iff.mpr hc
    simp only [hcF, Bool.not_false, ↓reduceIte]; exact ⟨sameNonMem_self_setMem _ _, rfl, rfl⟩

private theorem setMem_vexMovqFromXmm (dst : RmOperand) (src : XmmReg) (insnLen : Nat) (s : State) (m₂ : Memory) (hp : SameMemPerms s.mem m₂) :
    SameResult (execInstPure (.vexMovqFromXmm dst src) insnLen s) (execInstPure (.vexMovqFromXmm dst src) insnLen (s.setMem m₂)) := by
  dsimp only [execInstPure, execInstWithSvc]; dsimp only [evalVexMovqFromXmm]; simp only [setMem_cpu, setMem_readXmm, setMem_rip]
  by_cases hc : s.cpu.avxEnabled = true
  · simp only [hc, Bool.not_true, Bool.false_eq_true, ↓reduceIte]
    have hw := writeRmOperand_sameNonMem (s := s) (m₂ := m₂) (sz := .Q64) (rm := dst)
      (v := (s.readXmm src).extractLsb' 0 64) (insnLen := insnLen) hp
    cases h1 : writeRmOperand s .Q64 dst _ insnLen <;>
    cases h2 : writeRmOperand (s.setMem m₂) .Q64 dst _ insnLen <;>
    rw [h1, h2] at hw
    · subst hw; exact ⟨sameNonMem_self_setMem _ _, rfl, rfl⟩
    · cases hw
    · cases hw
    · rcases hw.1 with ⟨r1, r2, rv, rk, r3, r4, r5, r6, r7, r8, r9, r10⟩
      exact ⟨⟨r1, r2, rv, rk, rfl, r4, r5, r6, r7, r8, r9, r10⟩, rfl, rfl⟩
  · have hcF := Bool.eq_false_iff.mpr hc
    simp only [hcF, Bool.not_false, ↓reduceIte]; exact ⟨sameNonMem_self_setMem _ _, rfl, rfl⟩

private theorem setMem_vexMovScalarLoad (isSd : Bool) (dst : XmmReg) (addr : MemAddr) (insnLen : Nat) (s : State) (m₂ : Memory) (hp : SameMemPerms s.mem m₂)
    (hread : ∀ a, InReadFootprint (instEffectsBase s (execInstPure (.vexMovScalarLoad isSd dst addr) insnLen s).state (.vexMovScalarLoad isSd dst addr) insnLen) a →
      s.mem.read8 a = m₂.read8 a) :
    SameResult (execInstPure (.vexMovScalarLoad isSd dst addr) insnLen s) (execInstPure (.vexMovScalarLoad isSd dst addr) insnLen (s.setMem m₂)) := by
  dsimp only [execInstPure, execInstWithSvc]; dsimp only [evalVexMovScalarLoad]; simp only [setMem_cpu, setMem_mem, setMem_evalAddr, setMem_rip]
  by_cases hc : s.cpu.avxEnabled = true
  · simp only [hc, Bool.not_true, Bool.false_eq_true, ↓reduceIte]
    cases isSd with
    | false =>
      simp only [Bool.false_eq_true, ↓reduceIte]
      have hr := readOpSize_eq_of_agree (m₁ := s.mem) (m₂ := m₂) (sz := .D32) (ea := evalAddr s addr insnLen) hp
        (fun hcr a hsp => hread a ⟨_, _, by dsimp only [instEffectsBase]; simp [hc, memReadEff, hcr], hsp⟩)
      rw [← hr]
      cases readOpSize s.mem .D32 (evalAddr s addr insnLen) <;> exact ⟨sameNonMem_self_setMem _ _, rfl, rfl⟩
    | true =>
      simp only [↓reduceIte]
      have hr := readOpSize_eq_of_agree (m₁ := s.mem) (m₂ := m₂) (sz := .Q64) (ea := evalAddr s addr insnLen) hp
        (fun hcr a hsp => hread a ⟨_, _, by dsimp only [instEffectsBase]; simp [hc, memReadEff, hcr], hsp⟩)
      rw [← hr]
      cases readOpSize s.mem .Q64 (evalAddr s addr insnLen) <;> exact ⟨sameNonMem_self_setMem _ _, rfl, rfl⟩
  · have hcF := Bool.eq_false_iff.mpr hc
    simp only [hcF, Bool.not_false, ↓reduceIte]; exact ⟨sameNonMem_self_setMem _ _, rfl, rfl⟩

private theorem setMem_vexShiftReg (w : VexWidth) (op : SseShiftRegOp) (dst : XmmReg) (src1 : XmmReg) (src2 : XmmRm) (insnLen : Nat) (s : State) (m₂ : Memory) (hp : SameMemPerms s.mem m₂)
    (hread : ∀ a, InReadFootprint (instEffectsBase s (execInstPure (.vexShiftReg w op dst src1 src2) insnLen s).state (.vexShiftReg w op dst src1 src2) insnLen) a →
      s.mem.read8 a = m₂.read8 a) :
    SameResult (execInstPure (.vexShiftReg w op dst src1 src2) insnLen s) (execInstPure (.vexShiftReg w op dst src1 src2) insnLen (s.setMem m₂)) := by
  dsimp only [execInstPure, execInstWithSvc]; dsimp only [evalVexShiftReg]; simp only [setMem_cpu, setMem_rip, setMem_readVexReg]
  by_cases hc : requireAvxForWidth w true s.cpu = true
  · simp only [hc, Bool.not_true, Bool.false_eq_true, ↓reduceIte]
    have hr := readXmmRm128_eq_of_agree (s := s) (m₂ := m₂) (op := src2) (insnLen := insnLen)
      (align16 := false) hp (fun a ha => hread a (by dsimp only [instEffectsBase]; simpa [hc] using ha))
    rw [← hr]
    cases readXmmRm128 s src2 insnLen false with
    | error _ => exact ⟨sameNonMem_self_setMem _ _, rfl, rfl⟩
    | ok _ => simp only [writeVexWidth_setMem]; exact ⟨sameNonMem_self_setMem _ _, rfl, rfl⟩
  · have hcF := Bool.eq_false_iff.mpr hc
    simp only [hcF, Bool.not_false, ↓reduceIte]; exact ⟨sameNonMem_self_setMem _ _, rfl, rfl⟩

private theorem setMem_vexInsertps (dst : XmmReg) (src1 : XmmReg) (src2 : XmmRm) (imm : BitVec 8) (insnLen : Nat) (s : State) (m₂ : Memory) (hp : SameMemPerms s.mem m₂)
    (hread : ∀ a, InReadFootprint (instEffectsBase s (execInstPure (.vexInsertps dst src1 src2 imm) insnLen s).state (.vexInsertps dst src1 src2 imm) insnLen) a →
      s.mem.read8 a = m₂.read8 a) :
    SameResult (execInstPure (.vexInsertps dst src1 src2 imm) insnLen s) (execInstPure (.vexInsertps dst src1 src2 imm) insnLen (s.setMem m₂)) := by
  dsimp only [execInstPure, execInstWithSvc]; dsimp only [evalVexInsertps]; simp only [setMem_cpu, setMem_mem, setMem_evalAddr, setMem_readXmm, setMem_rip]
  by_cases hc : s.cpu.avxEnabled = true
  · simp only [hc, Bool.not_true, Bool.false_eq_true, ↓reduceIte]
    cases src2 with
    | xmm _ => exact ⟨sameNonMem_self_setMem _ _, rfl, rfl⟩
    | mem addr =>
      dsimp only
      have hr := readOpSize_eq_of_agree (m₁ := s.mem) (m₂ := m₂) (sz := .D32) (ea := evalAddr s addr insnLen) hp
        (fun hcr a hsp => hread a ⟨_, _, by dsimp only [instEffectsBase]; simp [hc, xmmReadEff, memReadEff, hcr], hsp⟩)
      rw [← hr]
      cases readOpSize s.mem .D32 (evalAddr s addr insnLen) <;> exact ⟨sameNonMem_self_setMem _ _, rfl, rfl⟩
  · have hcF := Bool.eq_false_iff.mpr hc
    simp only [hcF, Bool.not_false, ↓reduceIte]; exact ⟨sameNonMem_self_setMem _ _, rfl, rfl⟩

private theorem setMem_vexExtractps (dst : RmOperand) (src : XmmReg) (imm : BitVec 8) (insnLen : Nat) (s : State) (m₂ : Memory) (hp : SameMemPerms s.mem m₂) :
    SameResult (execInstPure (.vexExtractps dst src imm) insnLen s) (execInstPure (.vexExtractps dst src imm) insnLen (s.setMem m₂)) := by
  dsimp only [execInstPure, execInstWithSvc]; dsimp only [evalVexExtractps]; simp only [setMem_cpu, setMem_readXmm, setMem_rip]
  by_cases hc : s.cpu.avxEnabled = true
  · simp only [hc, Bool.not_true, Bool.false_eq_true, ↓reduceIte]
    cases dst with
    | reg _ | reg8 _ => exact ⟨sameNonMem_self_setMem _ _, rfl, rfl⟩
    | mem addr =>
      simp only [writePextrDst, writeOpSize, setMem_mem, setMem_evalAddr, canWrite_eq_of_samePerms hp]
      by_cases hcw : m₂.canWrite (evalAddr s addr insnLen) OpSize.D32.bytes = true
      · simp only [hcw, Bool.not_true, Bool.false_eq_true, ↓reduceIte]
        exact sameResult_pure_setMem_setRip s _ m₂ _ _
      · have hcwF := Bool.eq_false_iff.mpr hcw
        simp only [hcwF, Bool.not_false, ↓reduceIte]
        exact ⟨sameNonMem_self_setMem _ _, rfl, rfl⟩
  · have hcF := Bool.eq_false_iff.mpr hc
    simp only [hcF, Bool.not_false, ↓reduceIte]; exact ⟨sameNonMem_self_setMem _ _, rfl, rfl⟩

private theorem setMem_vexUcomi (isSd : Bool) (isComi : Bool) (dst : XmmReg) (src : XmmRm) (insnLen : Nat) (s : State) (m₂ : Memory) (hp : SameMemPerms s.mem m₂)
    (hread : ∀ a, InReadFootprint (instEffectsBase s (execInstPure (.vexUcomi isSd isComi dst src) insnLen s).state (.vexUcomi isSd isComi dst src) insnLen) a →
      s.mem.read8 a = m₂.read8 a) :
    SameResult (execInstPure (.vexUcomi isSd isComi dst src) insnLen s) (execInstPure (.vexUcomi isSd isComi dst src) insnLen (s.setMem m₂)) := by
  dsimp only [execInstPure, execInstWithSvc]; dsimp only [evalVexUcomi]; simp only [setMem_cpu]
  by_cases hc : s.cpu.avxEnabled = true
  · dsimp only [evalSseFpCmp]; simp only [hc, Bool.not_true, Bool.false_eq_true, ↓reduceIte, setMem_mxcsr, setMem_readXmm, setMem_rflags, setMem_rip]
    split_mxcsr_nonmem s
    cases isSd with
    | false =>
      have hr := readXmmRm32_eq_of_agree (s := s) (m₂ := m₂) (op := src) (insnLen := insnLen) hp
        (fun a ha => hread a (by dsimp only [instEffectsBase]; simpa [hc] using inReadFootprint_append_left (e₂ := [.varTime]) ha))
      rw [← hr]
      cases readXmmRm32 s src insnLen <;> exact ⟨sameNonMem_self_setMem _ _, rfl, rfl⟩
    | true =>
      have hr := readXmmRm64_eq_of_agree (s := s) (m₂ := m₂) (op := src) (insnLen := insnLen) hp
        (fun a ha => hread a (by dsimp only [instEffectsBase]; simpa [hc] using inReadFootprint_append_left (e₂ := [.varTime]) ha))
      rw [← hr]
      cases readXmmRm64 s src insnLen <;> exact ⟨sameNonMem_self_setMem _ _, rfl, rfl⟩
  · have hcF := Bool.eq_false_iff.mpr hc
    simp only [hcF, Bool.not_false, ↓reduceIte]; exact ⟨sameNonMem_self_setMem _ _, rfl, rfl⟩

private theorem setMem_vexScalarCvt (op : VexScalarCvtOp) (dst : XmmReg) (src1 : XmmReg) (src2 : XmmRm) (insnLen : Nat) (s : State) (m₂ : Memory) (hp : SameMemPerms s.mem m₂)
    (hread : ∀ a, InReadFootprint (instEffectsBase s (execInstPure (.vexScalarCvt op dst src1 src2) insnLen s).state (.vexScalarCvt op dst src1 src2) insnLen) a →
      s.mem.read8 a = m₂.read8 a) :
    SameResult (execInstPure (.vexScalarCvt op dst src1 src2) insnLen s) (execInstPure (.vexScalarCvt op dst src1 src2) insnLen (s.setMem m₂)) := by
  dsimp only [execInstPure, execInstWithSvc]; dsimp only [evalVexScalarCvt]; simp only [setMem_cpu, setMem_mxcsr, setMem_readXmm, setMem_rip]
  by_cases hc : s.cpu.avxEnabled = true
  · simp only [hc, Bool.not_true, Bool.false_eq_true, ↓reduceIte]
    split_mxcsr_nonmem s
    cases op with
    | cvtss2sd =>
      have hr := readXmmRm32_eq_of_agree (s := s) (m₂ := m₂) (op := src2) (insnLen := insnLen) hp
        (fun a ha => hread a (by dsimp only [instEffectsBase]; simpa [hc] using inReadFootprint_append_left (e₂ := [.varTime]) ha))
      rw [← hr]; cases readXmmRm32 s src2 insnLen <;> exact ⟨sameNonMem_self_setMem _ _, rfl, rfl⟩
    | cvtsd2ss =>
      have hr := readXmmRm64_eq_of_agree (s := s) (m₂ := m₂) (op := src2) (insnLen := insnLen) hp
        (fun a ha => hread a (by dsimp only [instEffectsBase]; simpa [hc] using inReadFootprint_append_left (e₂ := [.varTime]) ha))
      rw [← hr]; cases readXmmRm64 s src2 insnLen <;> exact ⟨sameNonMem_self_setMem _ _, rfl, rfl⟩
  · have hcF := Bool.eq_false_iff.mpr hc
    simp only [hcF, Bool.not_false, ↓reduceIte]; exact ⟨sameNonMem_self_setMem _ _, rfl, rfl⟩

private theorem setMem_vexCvtFpToGp (isSd : Bool) (trunc : Bool) (dstSz : OpSize) (dst : Reg64) (src : XmmRm) (insnLen : Nat) (s : State) (m₂ : Memory) (hp : SameMemPerms s.mem m₂)
    (hread : ∀ a, InReadFootprint (instEffectsBase s (execInstPure (.vexCvtFpToGp isSd trunc dstSz dst src) insnLen s).state (.vexCvtFpToGp isSd trunc dstSz dst src) insnLen) a →
      s.mem.read8 a = m₂.read8 a) :
    SameResult (execInstPure (.vexCvtFpToGp isSd trunc dstSz dst src) insnLen s) (execInstPure (.vexCvtFpToGp isSd trunc dstSz dst src) insnLen (s.setMem m₂)) := by
  dsimp only [execInstPure, execInstWithSvc]; dsimp only [evalVexCvtFpToGp]; simp only [setMem_cpu]
  by_cases hc : s.cpu.avxEnabled = true
  · dsimp only [evalCvtS2Si]; simp only [hc, Bool.not_true, Bool.false_eq_true, ↓reduceIte, setMem_mxcsr, setMem_rip]
    split_mxcsr_nonmem s
    cases isSd with
    | false =>
      have hr := readXmmRm32_eq_of_agree (s := s) (m₂ := m₂) (op := src) (insnLen := insnLen) hp
        (fun a ha => hread a (by dsimp only [instEffectsBase]; simpa [hc] using inReadFootprint_append_left (e₂ := [.varTime]) ha))
      rw [← hr]
      cases readXmmRm32 s src insnLen with
      | error _ => exact ⟨sameNonMem_self_setMem _ _, rfl, rfl⟩
      | ok _ => cases dstSz <;> exact ⟨⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩, rfl, rfl⟩
    | true =>
      have hr := readXmmRm64_eq_of_agree (s := s) (m₂ := m₂) (op := src) (insnLen := insnLen) hp
        (fun a ha => hread a (by dsimp only [instEffectsBase]; simpa [hc] using inReadFootprint_append_left (e₂ := [.varTime]) ha))
      rw [← hr]
      cases readXmmRm64 s src insnLen with
      | error _ => exact ⟨sameNonMem_self_setMem _ _, rfl, rfl⟩
      | ok _ => cases dstSz <;> exact ⟨⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩, rfl, rfl⟩
  · have hcF := Bool.eq_false_iff.mpr hc
    simp only [hcF, Bool.not_false, ↓reduceIte]; exact ⟨sameNonMem_self_setMem _ _, rfl, rfl⟩

private theorem setMem_vexCvtGpToFp (isSd : Bool) (srcSz : OpSize) (dst : XmmReg) (src1 : XmmReg) (src2 : RmOperand) (insnLen : Nat) (s : State) (m₂ : Memory) (hp : SameMemPerms s.mem m₂)
    (hread : ∀ a, InReadFootprint (instEffectsBase s (execInstPure (.vexCvtGpToFp isSd srcSz dst src1 src2) insnLen s).state (.vexCvtGpToFp isSd srcSz dst src1 src2) insnLen) a →
      s.mem.read8 a = m₂.read8 a) :
    SameResult (execInstPure (.vexCvtGpToFp isSd srcSz dst src1 src2) insnLen s) (execInstPure (.vexCvtGpToFp isSd srcSz dst src1 src2) insnLen (s.setMem m₂)) := by
  dsimp only [execInstPure, execInstWithSvc]; dsimp only [evalVexCvtGpToFp]; simp only [setMem_cpu, setMem_mxcsr, setMem_readXmm, setMem_rip]
  by_cases hc : s.cpu.avxEnabled = true
  · simp only [hc, Bool.not_true, Bool.false_eq_true, ↓reduceIte]
    split_mxcsr_nonmem s
    have hr := readRmOperand_eq_of_agree (s := s) (m₂ := m₂) (sz := srcSz) (rm := src2)
      (insnLen := insnLen) hp
      (fun a ha => hread a (by dsimp only [instEffectsBase]; simpa [hc] using inReadFootprint_append_left (e₂ := [.varTime]) ha))
    rw [← hr]
    cases readRmOperand s srcSz src2 insnLen with
    | error _ => exact ⟨sameNonMem_self_setMem _ _, rfl, rfl⟩
    | ok _ => cases isSd <;> exact ⟨sameNonMem_self_setMem _ _, rfl, rfl⟩
  · have hcF := Bool.eq_false_iff.mpr hc
    simp only [hcF, Bool.not_false, ↓reduceIte]; exact ⟨sameNonMem_self_setMem _ _, rfl, rfl⟩

private theorem setMem_vcvtph2ps (w : VexWidth) (dst : XmmReg) (src : XmmRm) (insnLen : Nat) (s : State) (m₂ : Memory) (hp : SameMemPerms s.mem m₂)
    (hread : ∀ a, InReadFootprint (instEffectsBase s (execInstPure (.vcvtph2ps w dst src) insnLen s).state (.vcvtph2ps w dst src) insnLen) a →
      s.mem.read8 a = m₂.read8 a) :
    SameResult (execInstPure (.vcvtph2ps w dst src) insnLen s) (execInstPure (.vcvtph2ps w dst src) insnLen (s.setMem m₂)) := by
  dsimp only [execInstPure, execInstWithSvc]; dsimp only [evalVcvtph2ps]; simp only [setMem_cpu, setMem_mxcsr, setMem_rip]
  by_cases hc : (s.cpu.avxEnabled && s.cpu.f16c) = true
  · simp only [hc, Bool.not_true, Bool.false_eq_true, ↓reduceIte]
    split_mxcsr_nonmem s
    cases w with
    | w128 =>
      have hr := readXmmRm64_eq_of_agree (s := s) (m₂ := m₂) (op := src) (insnLen := insnLen) hp
        (fun a ha => hread a (by dsimp only [instEffectsBase]; simpa [hc] using inReadFootprint_append_left (e₂ := [.varTime]) ha))
      rw [← hr]; cases readXmmRm64 s src insnLen <;> exact ⟨sameNonMem_self_setMem _ _, rfl, rfl⟩
    | w256 =>
      have hr := readXmmRm128_eq_of_agree (s := s) (m₂ := m₂) (op := src) (insnLen := insnLen)
        (align16 := false) hp
        (fun a ha => hread a (by dsimp only [instEffectsBase]; simpa [hc] using inReadFootprint_append_left (e₂ := [.varTime]) ha))
      rw [← hr]; cases readXmmRm128 s src insnLen false <;> exact ⟨sameNonMem_self_setMem _ _, rfl, rfl⟩
  · have hcF := Bool.eq_false_iff.mpr hc
    simp only [hcF, Bool.not_false, ↓reduceIte]; exact ⟨sameNonMem_self_setMem _ _, rfl, rfl⟩

private theorem setMem_vaesRound (w : VexWidth) (op : AesOp) (dst : XmmReg) (src1 : XmmReg) (src2 : XmmRm) (insnLen : Nat) (s : State) (m₂ : Memory) (hp : SameMemPerms s.mem m₂)
    (hread : ∀ a, InReadFootprint (instEffectsBase s (execInstPure (.vaesRound w op dst src1 src2) insnLen s).state (.vaesRound w op dst src1 src2) insnLen) a →
      s.mem.read8 a = m₂.read8 a) :
    SameResult (execInstPure (.vaesRound w op dst src1 src2) insnLen s) (execInstPure (.vaesRound w op dst src1 src2) insnLen (s.setMem m₂)) := by
  dsimp only [execInstPure, execInstWithSvc]; dsimp only [evalVaesRound]; simp only [setMem_cpu, setMem_readVexReg, setMem_rip]
  by_cases hc : vaesRoundEnabled w s.cpu = true
  · simp only [hc, Bool.not_true, Bool.false_eq_true, ↓reduceIte]
    have hw : (w == .w256) = w.is256 := by cases w <;> rfl
    rw [hw]
    have hr := readVecRm_eq_of_agree (s := s) (m₂ := m₂) (w := w) (align := false) (op := src2)
      (insnLen := insnLen) hp (fun a ha => hread a (by dsimp only [instEffectsBase]; simpa [hc] using ha))
    rw [← hr]
    cases readVecRm s w.is256 false src2 insnLen with
    | error _ => exact ⟨sameNonMem_self_setMem _ _, rfl, rfl⟩
    | ok _ => simp only [writeVexWidth_setMem]; exact ⟨sameNonMem_self_setMem _ _, rfl, rfl⟩
  · have hcF := Bool.eq_false_iff.mpr hc
    simp only [hcF, Bool.not_false, ↓reduceIte]; exact ⟨sameNonMem_self_setMem _ _, rfl, rfl⟩

private theorem setMem_vpclmulqdq (w : VexWidth) (dst : XmmReg) (src1 : XmmReg) (src2 : XmmRm) (imm : BitVec 8) (insnLen : Nat) (s : State) (m₂ : Memory) (hp : SameMemPerms s.mem m₂)
    (hread : ∀ a, InReadFootprint (instEffectsBase s (execInstPure (.vpclmulqdq w dst src1 src2 imm) insnLen s).state (.vpclmulqdq w dst src1 src2 imm) insnLen) a →
      s.mem.read8 a = m₂.read8 a) :
    SameResult (execInstPure (.vpclmulqdq w dst src1 src2 imm) insnLen s) (execInstPure (.vpclmulqdq w dst src1 src2 imm) insnLen (s.setMem m₂)) := by
  dsimp only [execInstPure, execInstWithSvc]; dsimp only [evalVpclmulqdq]; simp only [setMem_cpu, setMem_readVexReg, setMem_rip]
  by_cases hc : vpclmulEnabled w s.cpu = true
  · simp only [hc, Bool.not_true, Bool.false_eq_true, ↓reduceIte]
    have hw : (w == .w256) = w.is256 := by cases w <;> rfl
    rw [hw]
    have hr := readVecRm_eq_of_agree (s := s) (m₂ := m₂) (w := w) (align := false) (op := src2)
      (insnLen := insnLen) hp (fun a ha => hread a (by dsimp only [instEffectsBase]; simpa [hc] using ha))
    rw [← hr]
    cases readVecRm s w.is256 false src2 insnLen with
    | error _ => exact ⟨sameNonMem_self_setMem _ _, rfl, rfl⟩
    | ok _ => simp only [writeVexWidth_setMem]; exact ⟨sameNonMem_self_setMem _ _, rfl, rfl⟩
  · have hcF := Bool.eq_false_iff.mpr hc
    simp only [hcF, Bool.not_false, ↓reduceIte]; exact ⟨sameNonMem_self_setMem _ _, rfl, rfl⟩

private theorem setMem_vgf2p8Affine (w : VexWidth) (op : GfniAffineOp) (dst : XmmReg) (src1 : XmmReg) (src2 : XmmRm) (imm : BitVec 8) (insnLen : Nat) (s : State) (m₂ : Memory) (hp : SameMemPerms s.mem m₂)
    (hread : ∀ a, InReadFootprint (instEffectsBase s (execInstPure (.vgf2p8Affine w op dst src1 src2 imm) insnLen s).state (.vgf2p8Affine w op dst src1 src2 imm) insnLen) a →
      s.mem.read8 a = m₂.read8 a) :
    SameResult (execInstPure (.vgf2p8Affine w op dst src1 src2 imm) insnLen s) (execInstPure (.vgf2p8Affine w op dst src1 src2 imm) insnLen (s.setMem m₂)) := by
  dsimp only [execInstPure, execInstWithSvc]; dsimp only [evalVgf2p8Affine]; simp only [setMem_cpu, setMem_readVexReg, setMem_rip]
  by_cases hc : (s.cpu.avxEnabled && s.cpu.gfni) = true
  · simp only [hc, Bool.not_true, Bool.false_eq_true, ↓reduceIte]
    have hw : (w == .w256) = w.is256 := by cases w <;> rfl
    rw [hw]
    have hr := readVecRm_eq_of_agree (s := s) (m₂ := m₂) (w := w) (align := false) (op := src2)
      (insnLen := insnLen) hp (fun a ha => hread a (by dsimp only [instEffectsBase]; simpa [hc] using ha))
    rw [← hr]
    cases readVecRm s w.is256 false src2 insnLen with
    | error _ => exact ⟨sameNonMem_self_setMem _ _, rfl, rfl⟩
    | ok _ => simp only [writeVexWidth_setMem]; exact ⟨sameNonMem_self_setMem _ _, rfl, rfl⟩
  · have hcF := Bool.eq_false_iff.mpr hc
    simp only [hcF, Bool.not_false, ↓reduceIte]; exact ⟨sameNonMem_self_setMem _ _, rfl, rfl⟩

private theorem setMem_vgf2p8Mul (w : VexWidth) (dst : XmmReg) (src1 : XmmReg) (src2 : XmmRm) (insnLen : Nat) (s : State) (m₂ : Memory) (hp : SameMemPerms s.mem m₂)
    (hread : ∀ a, InReadFootprint (instEffectsBase s (execInstPure (.vgf2p8Mul w dst src1 src2) insnLen s).state (.vgf2p8Mul w dst src1 src2) insnLen) a →
      s.mem.read8 a = m₂.read8 a) :
    SameResult (execInstPure (.vgf2p8Mul w dst src1 src2) insnLen s) (execInstPure (.vgf2p8Mul w dst src1 src2) insnLen (s.setMem m₂)) := by
  dsimp only [execInstPure, execInstWithSvc]; dsimp only [evalVgf2p8Mul]; simp only [setMem_cpu, setMem_readVexReg, setMem_rip]
  by_cases hc : (s.cpu.avxEnabled && s.cpu.gfni) = true
  · simp only [hc, Bool.not_true, Bool.false_eq_true, ↓reduceIte]
    have hw : (w == .w256) = w.is256 := by cases w <;> rfl
    rw [hw]
    have hr := readVecRm_eq_of_agree (s := s) (m₂ := m₂) (w := w) (align := false) (op := src2)
      (insnLen := insnLen) hp (fun a ha => hread a (by dsimp only [instEffectsBase]; simpa [hc] using ha))
    rw [← hr]
    cases readVecRm s w.is256 false src2 insnLen with
    | error _ => exact ⟨sameNonMem_self_setMem _ _, rfl, rfl⟩
    | ok _ => simp only [writeVexWidth_setMem]; exact ⟨sameNonMem_self_setMem _ _, rfl, rfl⟩
  · have hcF := Bool.eq_false_iff.mpr hc
    simp only [hcF, Bool.not_false, ↓reduceIte]; exact ⟨sameNonMem_self_setMem _ _, rfl, rfl⟩

private theorem setMem_cacheFlush (kind : CacheFlushKind) (addr : MemAddr) (insnLen : Nat) (s : State) (m₂ : Memory) (hp : SameMemPerms s.mem m₂) :
    SameResult (execInstPure (.cacheFlush kind addr) insnLen s) (execInstPure (.cacheFlush kind addr) insnLen (s.setMem m₂)) := by
  dsimp only [execInstPure, execInstWithSvc]; dsimp only [evalCacheFlush]; simp only [setMem_cpu, setMem_evalAddr, setMem_mem, setMem_rip, canRead_eq_of_samePerms hp]
  by_cases hc : cacheFlushEnabled kind s.cpu = true
  · simp only [hc, Bool.not_true, Bool.false_eq_true, ↓reduceIte]
    by_cases hr : m₂.canRead (evalAddr s addr insnLen) 1 = true
    · simp only [hr, Bool.not_true, Bool.false_eq_true, ↓reduceIte]
      exact ⟨sameNonMem_self_setMem _ _, rfl, rfl⟩
    · have hrF := Bool.eq_false_iff.mpr hr
      simp only [hrF, Bool.not_false, ↓reduceIte]; exact ⟨sameNonMem_self_setMem _ _, rfl, rfl⟩
  · have hcF := Bool.eq_false_iff.mpr hc
    simp only [hcF, Bool.not_false, ↓reduceIte]
    cases kind <;> exact ⟨sameNonMem_self_setMem _ _, rfl, rfl⟩

private theorem instEffectsBase_lockAlu_eq (s s' : State) (op : AluOp) (sz : OpSize)
    (addr : MemAddr) (src : Operand) (insnLen : Nat) :
    instEffectsBase s s' (.lockAlu op sz addr src) insnLen =
      instEffectsBase s s' (.alu op sz (.mem addr) src) insnLen := by
  cases op <;> cases src <;> rfl

private theorem execInstPure_read_footprint_setMem (inst : Instr) (hnot : inst ≠ .syscall)
    (insnLen : Nat) (s : State) (m₂ : Memory) (hp : SameMemPerms s.mem m₂)
    (hread : ∀ a, InReadFootprint (instEffectsBase s (execInstPure inst insnLen s).state inst insnLen) a →
      s.mem.read8 a = m₂.read8 a) :
    SameResult (execInstPure inst insnLen s) (execInstPure inst insnLen (s.setMem m₂)) := by
  cases inst with
  | syscall => exact absurd rfl hnot
  | movabs _ _ | jmpRel _ | jccRel _ _ | hlt | ud2 | int3 | nop | pause | cld | std | fence _
  | prefetch _ _ | prefetchw _
  | pmovmskb _ _ | sseShiftImm _ _ _ | pextrw _ _ _ =>
    all_goals exact ⟨sameNonMem_self_setMem _ _, rfl, rfl⟩
  | cpuid =>
    dsimp only [execInstPure, execInstWithSvc]; dsimp only [evalCpuid]; simp only [setMem_cpu, setMem_readReg32, setMem_rip]
    exact ⟨⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩, rfl, rfl⟩
  | xgetbv =>
    dsimp only [execInstPure, execInstWithSvc]; dsimp only [evalXgetbv]; simp only [setMem_cpu, setMem_readReg32, setMem_rip]
    by_cases h1 : (!(s.cpu.xsave && s.cpu.osxsave)) = true
    · simp only [h1, ↓reduceIte]; exact ⟨sameNonMem_self_setMem _ _, rfl, rfl⟩
    · have h1F := Bool.eq_false_iff.mpr h1
      simp only [h1F, Bool.false_eq_true, ↓reduceIte]
      by_cases h2 : (s.readReg32 .rcx != 0#32) = true
      · simp only [h2, ↓reduceIte]; exact ⟨sameNonMem_self_setMem _ _, rfl, rfl⟩
      · have h2F := Bool.eq_false_iff.mpr h2
        simp only [h2F, Bool.false_eq_true, ↓reduceIte]
        exact ⟨⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩, rfl, rfl⟩
  | lahf =>
    dsimp only [execInstPure, execInstWithSvc]; dsimp only [evalLahf]; simp only [setMem_cpu, setMem_rflags, setMem_rip]
    by_cases h1 : (!s.cpu.lahfLm) = true
    · simp only [h1, ↓reduceIte]; exact ⟨sameNonMem_self_setMem _ _, rfl, rfl⟩
    · have h1F := Bool.eq_false_iff.mpr h1
      simp only [h1F, Bool.false_eq_true, ↓reduceIte]
      exact ⟨⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩, rfl, rfl⟩
  | sahf =>
    dsimp only [execInstPure, execInstWithSvc]; dsimp only [evalSahf]; simp only [setMem_cpu, setMem_readReg8, setMem_rflags, setMem_rip]
    by_cases h1 : (!s.cpu.lahfLm) = true
    · simp only [h1, ↓reduceIte]; exact ⟨sameNonMem_self_setMem _ _, rfl, rfl⟩
    · have h1F := Bool.eq_false_iff.mpr h1
      simp only [h1F, Bool.false_eq_true, ↓reduceIte]
      exact ⟨⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩, rfl, rfl⟩
  | pushf sz =>
    dsimp only [execInstPure, execInstWithSvc]; dsimp only [evalPushf]
    close_writeOpSize hp
  | popf sz =>
    have hr : readOpSize s.mem sz (s.readReg64 .rsp) = readOpSize m₂ sz (s.readReg64 .rsp) :=
      readOpSize_eq_of_agree hp (fun hcr a hsp => hread a ⟨_, _, by dsimp only [instEffectsBase]; simp only [memReadEff, hcr, ↓reduceIte, List.mem_singleton], hsp⟩)
    dsimp only [execInstPure, execInstWithSvc, evalPopf]; simp only [setMem_mem, setMem_readReg64, setMem_rip]; rw [← hr]
    cases readOpSize s.mem sz (s.readReg64 .rsp) with
    | none => exact ⟨sameNonMem_self_setMem _ _, rfl, rfl⟩
    | some v =>
      dsimp only []
      cases ((v &&& BitVec.ofNat 64 0x244100) != BitVec.ofNat 64 0) <;>
        exact ⟨sameNonMem_self_setMem _ _, rfl, rfl⟩
  | movbeLoad sz dst addr => exact setMem_movbeLoad sz dst addr insnLen s m₂ hp hread
  | movbeStore sz addr src =>
    dsimp only [execInstPure, execInstWithSvc, evalMovbeStore]; simp only [setMem_cpu]
    apply sameNonMem_ite_not; intro _; close_writeOpSize hp
  | cmpxchg16b addr | lockCmpxchg16b addr =>
    all_goals exact evalCmpxchg16b_read_footprint addr insnLen s m₂ hp hread
  | lods sz pfx => exact setMem_lods sz pfx insnLen s m₂ hp hread
  | lea sz _ _ => cases sz <;> exact ⟨⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩, rfl, rfl⟩
  | signExt op => cases op <;> exact ⟨⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩, rfl, rfl⟩
  | bswap sz _ => cases sz <;> exact ⟨⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩, rfl, rfl⟩
  | mov sz dst src => exact setMem_mov sz dst src insnLen s m₂ hp hread
  | movzx dstSz srcSz dst src | movsx dstSz srcSz dst src =>
    all_goals
      have hr := readRmOperand_eq_of_agree (s := s) (m₂ := m₂) (sz := srcSz) (rm := src) (insnLen := insnLen) hp
        (fun a ha => hread a ha)
      dsimp only [execInstPure, execInstWithSvc]; rw [← hr]
      cases readRmOperand s srcSz src insnLen with
      | error _ => exact ⟨sameNonMem_self_setMem _ _, rfl, rfl⟩
      | ok _ => cases dstSz <;> exact ⟨⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩, rfl, rfl⟩
  | movsxd dstSz dst src =>
    let srcSz : OpSize := if dstSz == .W16 then .W16 else .D32
    have hr := readRmOperand_eq_of_agree (s := s) (m₂ := m₂) (sz := srcSz) (rm := src) (insnLen := insnLen) hp
      (fun a ha => hread a ha)
    dsimp only [execInstPure, execInstWithSvc]
    rw [show (if dstSz == .W16 then OpSize.W16 else OpSize.D32) = srcSz from rfl, ← hr]
    cases readRmOperand s srcSz src insnLen with
    | error _ => exact ⟨sameNonMem_self_setMem _ _, rfl, rfl⟩
    | ok _ => cases dstSz <;> exact ⟨⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩, rfl, rfl⟩
  | cmovcc cc sz dst src => exact setMem_cmovcc cc sz dst src insnLen s m₂ hp hread
  | imul2 sz dst src =>
    have hr := readRmOperand_eq_of_agree (s := s) (m₂ := m₂) (sz := sz) (rm := src) (insnLen := insnLen) hp
      (fun a ha => hread a ha)
    dsimp only [execInstPure, execInstWithSvc, evalImul2, evalImulBin]; rw [← hr]
    cases readRmOperand s sz src insnLen with
    | error _ => exact ⟨sameNonMem_self_setMem _ _, rfl, rfl⟩
    | ok _ =>
      simp only [setMem_readRegSize, setMem_rflags, setMem_rip]
      exact ⟨sameNonMem_writeRegSize_rflags_rip .., rfl, rfl⟩
  | imul3 sz dst src _ =>
    have hr := readRmOperand_eq_of_agree (s := s) (m₂ := m₂) (sz := sz) (rm := src) (insnLen := insnLen) hp
      (fun a ha => hread a ha)
    dsimp only [execInstPure, execInstWithSvc, evalImul3, evalImulBin]; rw [← hr]
    cases readRmOperand s sz src insnLen with
    | error _ => exact ⟨sameNonMem_self_setMem _ _, rfl, rfl⟩
    | ok _ =>
      simp only [setMem_rflags, setMem_rip]
      exact ⟨sameNonMem_writeRegSize_rflags_rip .., rfl, rfl⟩
  | tzcnt sz dst src => exact setMem_tzcnt sz dst src insnLen s m₂ hp hread
  | lzcnt sz dst src => exact setMem_lzcnt sz dst src insnLen s m₂ hp hread
  | popcnt sz dst src => exact setMem_popcnt sz dst src insnLen s m₂ hp hread
  | andn sz dst _ src =>
    dsimp only [execInstPure, execInstWithSvc, evalAndn]; simp only [setMem_cpu]
    apply sameNonMem_ite_not; intro hc
    have hr := readRmOperand_eq_of_agree (s := s) (m₂ := m₂) (sz := sz) (rm := src) (insnLen := insnLen) hp
      (fun a ha => hread a (by dsimp only [instEffectsBase]; simp only [hc, ↓reduceIte]; exact ha))
    rw [← hr]
    cases readRmOperand s sz src insnLen with
    | error _ => exact ⟨sameNonMem_self_setMem _ _, rfl, rfl⟩
    | ok _ =>
      simp only [setMem_readRegSize, setMem_rflags, setMem_rip]
      exact ⟨sameNonMem_writeRegSize_rflags_rip .., rfl, rfl⟩
  | bextr sz dst src _ =>
    dsimp only [execInstPure, execInstWithSvc, evalBextr]; simp only [setMem_cpu]
    apply sameNonMem_ite_not; intro hc
    have hr := readRmOperand_eq_of_agree (s := s) (m₂ := m₂) (sz := sz) (rm := src) (insnLen := insnLen) hp
      (fun a ha => hread a (by dsimp only [instEffectsBase]; simp only [hc, ↓reduceIte]; exact ha))
    rw [← hr]
    cases readRmOperand s sz src insnLen with
    | error _ => exact ⟨sameNonMem_self_setMem _ _, rfl, rfl⟩
    | ok _ =>
      simp only [setMem_readRegSize, setMem_rflags, setMem_rip]
      exact ⟨sameNonMem_writeRegSize_rflags_rip .., rfl, rfl⟩
  | blsi sz dst src =>
    dsimp only [execInstPure, execInstWithSvc, evalBlsi]; simp only [setMem_cpu]
    apply sameNonMem_ite_not; intro hc
    have hr := readRmOperand_eq_of_agree (s := s) (m₂ := m₂) (sz := sz) (rm := src) (insnLen := insnLen) hp
      (fun a ha => hread a (by dsimp only [instEffectsBase]; simp only [hc, ↓reduceIte]; exact ha))
    rw [← hr]
    cases readRmOperand s sz src insnLen with
    | error _ => exact ⟨sameNonMem_self_setMem _ _, rfl, rfl⟩
    | ok _ =>
      simp only [setMem_rflags, setMem_rip]
      exact ⟨sameNonMem_writeRegSize_rflags_rip .., rfl, rfl⟩
  | blsmsk sz dst src =>
    dsimp only [execInstPure, execInstWithSvc, evalBlsmsk]; simp only [setMem_cpu]
    apply sameNonMem_ite_not; intro hc
    have hr := readRmOperand_eq_of_agree (s := s) (m₂ := m₂) (sz := sz) (rm := src) (insnLen := insnLen) hp
      (fun a ha => hread a (by dsimp only [instEffectsBase]; simp only [hc, ↓reduceIte]; exact ha))
    rw [← hr]
    cases readRmOperand s sz src insnLen with
    | error _ => exact ⟨sameNonMem_self_setMem _ _, rfl, rfl⟩
    | ok _ =>
      simp only [setMem_rflags, setMem_rip]
      exact ⟨sameNonMem_writeRegSize_rflags_rip .., rfl, rfl⟩
  | blsr sz dst src =>
    dsimp only [execInstPure, execInstWithSvc, evalBlsr]; simp only [setMem_cpu]
    apply sameNonMem_ite_not; intro hc
    have hr := readRmOperand_eq_of_agree (s := s) (m₂ := m₂) (sz := sz) (rm := src) (insnLen := insnLen) hp
      (fun a ha => hread a (by dsimp only [instEffectsBase]; simp only [hc, ↓reduceIte]; exact ha))
    rw [← hr]
    cases readRmOperand s sz src insnLen with
    | error _ => exact ⟨sameNonMem_self_setMem _ _, rfl, rfl⟩
    | ok _ =>
      simp only [setMem_rflags, setMem_rip]
      exact ⟨sameNonMem_writeRegSize_rflags_rip .., rfl, rfl⟩
  | bzhi sz dst src src2 => exact setMem_bzhi sz dst src src2 insnLen s m₂ hp hread
  | mulx sz dst dstLo src => exact setMem_mulx sz dst dstLo src insnLen s m₂ hp hread
  | pdep sz dst _ src =>
    dsimp only [execInstPure, execInstWithSvc, evalPdep]; simp only [setMem_cpu]
    apply sameNonMem_ite_not; intro hc
    have hr := readRmOperand_eq_of_agree (s := s) (m₂ := m₂) (sz := sz) (rm := src) (insnLen := insnLen) hp
      (fun a ha => hread a (by dsimp only [instEffectsBase]; simp only [hc, ↓reduceIte]; exact ha))
    rw [← hr]
    cases readRmOperand s sz src insnLen with
    | error _ => exact ⟨sameNonMem_self_setMem _ _, rfl, rfl⟩
    | ok _ =>
      simp only [setMem_readRegSize, setMem_rip]
      exact ⟨sameNonMem_writeRegSize_rip .., rfl, rfl⟩
  | pext sz dst _ src =>
    dsimp only [execInstPure, execInstWithSvc, evalPext]; simp only [setMem_cpu]
    apply sameNonMem_ite_not; intro hc
    have hr := readRmOperand_eq_of_agree (s := s) (m₂ := m₂) (sz := sz) (rm := src) (insnLen := insnLen) hp
      (fun a ha => hread a (by dsimp only [instEffectsBase]; simp only [hc, ↓reduceIte]; exact ha))
    rw [← hr]
    cases readRmOperand s sz src insnLen with
    | error _ => exact ⟨sameNonMem_self_setMem _ _, rfl, rfl⟩
    | ok _ =>
      simp only [setMem_readRegSize, setMem_rip]
      exact ⟨sameNonMem_writeRegSize_rip .., rfl, rfl⟩
  | rorx sz dst src _ =>
    dsimp only [execInstPure, execInstWithSvc, evalRorx]; simp only [setMem_cpu]
    apply sameNonMem_ite_not; intro hc
    have hr := readRmOperand_eq_of_agree (s := s) (m₂ := m₂) (sz := sz) (rm := src) (insnLen := insnLen) hp
      (fun a ha => hread a (by dsimp only [instEffectsBase]; simp only [hc, ↓reduceIte]; exact ha))
    rw [← hr]
    cases readRmOperand s sz src insnLen with
    | error _ => exact ⟨sameNonMem_self_setMem _ _, rfl, rfl⟩
    | ok _ =>
      simp only [setMem_rip]
      exact ⟨sameNonMem_writeRegSize_rip .., rfl, rfl⟩
  | shlx sz dst src _ | shrx sz dst src _ | sarx sz dst src _ =>
    all_goals
      dsimp only [execInstPure, execInstWithSvc, evalShiftX]; simp only [setMem_cpu]
      apply sameNonMem_ite_not; intro hc
      have hr := readRmOperand_eq_of_agree (s := s) (m₂ := m₂) (sz := sz) (rm := src) (insnLen := insnLen) hp
        (fun a ha => hread a (by dsimp only [instEffectsBase]; simp only [hc, ↓reduceIte]; exact ha))
      rw [← hr]
      cases readRmOperand s sz src insnLen with
      | error _ => exact ⟨sameNonMem_self_setMem _ _, rfl, rfl⟩
      | ok _ =>
        simp only [setMem_readReg64, setMem_rip]
        exact ⟨sameNonMem_writeRegSize_rip .., rfl, rfl⟩
  | adcx sz dst src | adox sz dst src =>
    all_goals
      dsimp only [execInstPure, execInstWithSvc, evalAdcxAdox]; simp only [setMem_cpu]
      apply sameNonMem_ite_not; intro hc
      have hr := readRmOperand_eq_of_agree (s := s) (m₂ := m₂) (sz := sz) (rm := src) (insnLen := insnLen) hp
        (fun a ha => hread a (by dsimp only [instEffectsBase]; simp only [hc, ↓reduceIte]; exact ha))
      rw [← hr]
      cases readRmOperand s sz src insnLen with
      | error _ => exact ⟨sameNonMem_self_setMem _ _, rfl, rfl⟩
      | ok _ =>
        simp only [setMem_readRegSize, setMem_rflags, setMem_rip]
        exact ⟨sameNonMem_writeRegSize_rflags_rip .., rfl, rfl⟩
  | bsf sz dst src =>
    have hr := readRmOperand_eq_of_agree (s := s) (m₂ := m₂) (sz := sz) (rm := src) (insnLen := insnLen) hp
      (fun a ha => hread a ha)
    dsimp only [execInstPure, execInstWithSvc, evalBitScan]; rw [← hr]
    cases readRmOperand s sz src insnLen with
    | error _ => exact ⟨sameNonMem_self_setMem _ _, rfl, rfl⟩
    | ok v =>
      simp only [setMem_rflags, setMem_rip, Bool.false_eq_true, ↓reduceIte]
      cases lowestSetBitAux v sz.bits sz.bits with
      | none => exact ⟨sameNonMem_self_setMem _ _, rfl, rfl⟩
      | some _ => exact ⟨sameNonMem_writeRegSize_rflags_rip .., rfl, rfl⟩
  | bsr sz dst src =>
    have hr := readRmOperand_eq_of_agree (s := s) (m₂ := m₂) (sz := sz) (rm := src) (insnLen := insnLen) hp
      (fun a ha => hread a ha)
    dsimp only [execInstPure, execInstWithSvc, evalBitScan]; rw [← hr]
    cases readRmOperand s sz src insnLen with
    | error _ => exact ⟨sameNonMem_self_setMem _ _, rfl, rfl⟩
    | ok v =>
      simp only [setMem_rflags, setMem_rip, ↓reduceIte]
      cases highestSetBitAux v sz.bits with
      | none => exact ⟨sameNonMem_self_setMem _ _, rfl, rfl⟩
      | some _ => exact ⟨sameNonMem_writeRegSize_rflags_rip .., rfl, rfl⟩
  | mulDiv op sz src => exact setMem_mulDiv op sz src insnLen s m₂ hp hread
  | xchg sz dst src => exact setMem_xchg sz dst src insnLen s m₂ hp hread
  | setcc cc dst =>
    dsimp only [execInstPure, execInstWithSvc]
    close_writeRm_const hp, dst
  | push sz src => exact setMem_push sz src insnLen s m₂ hp hread
  | pop sz dst => exact setMem_pop sz dst insnLen s m₂ hp hread
  | alu op sz dst src => exact evalAlu_read_footprint op sz dst src insnLen s m₂ hp hread
  | test sz lhs rhs => exact setMem_test sz lhs rhs insnLen s m₂ hp hread
  | unary op sz dst => exact evalUnary_read_footprint op sz dst insnLen s m₂ hp hread
  | shift op sz dst cnt =>
    exact evalShift_read_footprint op sz dst cnt insnLen s m₂ hp
      (fun a ha => hread a (inReadFootprint_append_left ha))
  | shld sz dst src cnt => exact evalShldShrd_read_footprint true sz dst src cnt insnLen s m₂ hp hread
  | shrd sz dst src cnt => exact evalShldShrd_read_footprint false sz dst src cnt insnLen s m₂ hp hread
  | bitTest op sz dst bit => exact evalBitTest_read_footprint op sz dst bit insnLen s m₂ hp hread
  | cmpxchg sz dst src => exact evalCmpxchg_read_footprint sz dst src insnLen s m₂ hp hread
  | xadd sz dst src => exact evalXadd_read_footprint sz dst src insnLen s m₂ hp hread
  | jmpInd target =>
    have hr := readRmOperand_eq_of_agree (s := s) (m₂ := m₂) (sz := .Q64) (rm := target) (insnLen := insnLen) hp
      (fun a ha => hread a ha)
    dsimp only [execInstPure, execInstWithSvc]; rw [← hr]
    cases readRmOperand s .Q64 target insnLen <;> exact ⟨sameNonMem_self_setMem _ _, rfl, rfl⟩
  | callRel disp =>
    dsimp only [execInstPure, execInstWithSvc]
    close_writeOpSize hp
  | callInd target => exact setMem_callInd target insnLen s m₂ hp hread
  | ret imm16 =>
    have hr : readOpSize s.mem .Q64 (s.readReg64 .rsp) = readOpSize m₂ .Q64 (s.readReg64 .rsp) :=
      readOpSize_eq_of_agree hp (fun hcr a hsp => hread a ⟨_, _, by dsimp only [instEffectsBase]; simp only [memReadEff, hcr, ↓reduceIte, List.mem_singleton], hsp⟩)
    dsimp only [execInstPure, execInstWithSvc]; simp only [setMem_mem, setMem_readReg64]; rw [← hr]
    cases readOpSize s.mem .Q64 (s.readReg64 .rsp) <;> exact ⟨sameNonMem_self_setMem _ _, rfl, rfl⟩
  | movs sz pfx => exact setMem_movs sz pfx insnLen s m₂ hp hread
  | stos sz pfx =>
    dsimp only [execInstPure, execInstWithSvc]; simp only [setMem_readReg64, setMem_readRegSize, setMem_rflags, setMem_rip]
    cases (pfx != .none && s.readReg64 .rcx == 0#64) with
    | true => exact ⟨sameNonMem_self_setMem _ _, rfl, rfl⟩
    | false =>
      simp only [Bool.false_eq_true, ↓reduceIte, setMem_mem]
      cases (pfx != .none) with
      | true => simp only [↓reduceIte]; close_writeOpSize hp
      | false => simp only [Bool.false_eq_true, ↓reduceIte]; close_writeOpSize hp
  | scas sz pfx => exact setMem_scas sz pfx insnLen s m₂ hp hread
  | cmps sz pfx => exact setMem_cmps sz pfx insnLen s m₂ hp hread
  | lockAlu op sz addr src =>
    apply evalAlu_read_footprint op sz (.mem addr) src insnLen s m₂ hp
    intro a ha; apply hread a
    rw [instEffectsBase_lockAlu_eq]; exact ha
  | lockIncDec op sz addr =>
    exact evalUnary_read_footprint op sz (.mem addr) insnLen s m₂ hp
      (fun a ha => hread a ha)
  | lockCmpxchg sz addr src =>
    apply evalCmpxchg_read_footprint sz (.mem addr) src insnLen s m₂ hp
    intro a ha; apply hread a
    cases src <;> exact ha
  | lockXadd sz addr src =>
    apply evalXadd_read_footprint sz (.mem addr) src insnLen s m₂ hp
    intro a ha; apply hread a
    cases src <;> exact ha
  | xchgMem sz addr reg => exact setMem_xchgMem sz addr reg insnLen s m₂ hp hread
  | lockBitTest op sz addr bit =>
    exact evalBitTest_read_footprint op sz (.mem addr) bit insnLen s m₂ hp
      (fun a ha => hread a ha)
  | sseMove128 kind dst src => exact setMem_sseMove128 kind dst src insnLen s m₂ hp hread
  | movss dst src => exact setMem_movss dst src insnLen s m₂ hp hread
  | movsd dst src => exact setMem_movsd dst src insnLen s m₂ hp hread
  | movdToXmm dst src =>
    have hr := readRmOperand_eq_of_agree (s := s) (m₂ := m₂) (sz := .D32) (rm := src) (insnLen := insnLen) hp
      (fun a ha => hread a ha)
    dsimp only [execInstPure, execInstWithSvc]; rw [← hr]
    cases readRmOperand s .D32 src insnLen <;> exact ⟨sameNonMem_self_setMem _ _, rfl, rfl⟩
  | movdFromXmm dst src =>
    dsimp only [execInstPure, execInstWithSvc]
    close_writeRm_const hp, dst
  | movqToXmm dst src =>
    have hr := readRmOperand_eq_of_agree (s := s) (m₂ := m₂) (sz := .Q64) (rm := src) (insnLen := insnLen) hp
      (fun a ha => hread a ha)
    dsimp only [execInstPure, execInstWithSvc]; rw [← hr]
    cases readRmOperand s .Q64 src insnLen <;> exact ⟨sameNonMem_self_setMem _ _, rfl, rfl⟩
  | movqFromXmm dst src =>
    dsimp only [execInstPure, execInstWithSvc]
    close_writeRm_const hp, dst
  | movqXmm dst src => exact setMem_movqXmm dst src insnLen s m₂ hp hread
  | sseBitwise _ _ src =>
    have hr := readXmmRm128_eq_of_agree (s := s) (m₂ := m₂) (op := src) (insnLen := insnLen)
      (align16 := true) hp (fun a ha => hread a ha)
    dsimp only [execInstPure, execInstWithSvc, evalSseBitwise]; rw [← hr]
    cases readXmmRm128 s src insnLen true <;> exact ⟨sameNonMem_self_setMem _ _, rfl, rfl⟩
  | ssePackedInt _ _ src =>
    have hr := readXmmRm128_eq_of_agree (s := s) (m₂ := m₂) (op := src) (insnLen := insnLen)
      (align16 := true) hp (fun a ha => hread a ha)
    dsimp only [execInstPure, execInstWithSvc, evalSsePackedInt]; rw [← hr]
    cases readXmmRm128 s src insnLen true <;> exact ⟨sameNonMem_self_setMem _ _, rfl, rfl⟩
  | sseShuffle _ _ src _ | sseShiftReg _ _ src =>
    all_goals
      have hr := readXmmRm128_eq_of_agree (s := s) (m₂ := m₂) (op := src) (insnLen := insnLen)
        (align16 := true) hp (fun a ha => hread a ha)
      dsimp only [execInstPure, execInstWithSvc]; rw [← hr]
      cases readXmmRm128 s src insnLen true <;> exact ⟨sameNonMem_self_setMem _ _, rfl, rfl⟩
  | pinsrw dst src imm =>
    have hr := readRmOperand_eq_of_agree (s := s) (m₂ := m₂) (sz := .W16) (rm := src) (insnLen := insnLen) hp
      (fun a ha => hread a ha)
    dsimp only [execInstPure, execInstWithSvc, evalPinsrw]; rw [← hr]
    cases readRmOperand s .W16 src insnLen <;> exact ⟨sameNonMem_self_setMem _ _, rfl, rfl⟩
  | sseFpBin _ w _ src =>
    dsimp only [execInstPure, execInstWithSvc, evalSseFpBin, setMem_mxcsr, setMem_readXmm, setMem_rip]
    apply sameNonMem_ite_not; intro _
    cases w with
    | f32 =>
      dsimp only []
      have hr := readXmmRm32_eq_of_agree (s := s) (m₂ := m₂) (op := src) (insnLen := insnLen) hp
        (fun a ha => hread a (inReadFootprint_append_left ha))
      rw [← hr]; cases readXmmRm32 s src insnLen <;> exact ⟨sameNonMem_self_setMem _ _, rfl, rfl⟩
    | f64 =>
      dsimp only []
      have hr := readXmmRm64_eq_of_agree (s := s) (m₂ := m₂) (op := src) (insnLen := insnLen) hp
        (fun a ha => hread a (inReadFootprint_append_left ha))
      rw [← hr]; cases readXmmRm64 s src insnLen <;> exact ⟨sameNonMem_self_setMem _ _, rfl, rfl⟩
  | sseFpSqrt w _ src =>
    dsimp only [execInstPure, execInstWithSvc, evalSseFpSqrt, setMem_mxcsr, setMem_readXmm, setMem_rip]
    apply sameNonMem_ite_not; intro _
    cases w with
    | f32 =>
      dsimp only []
      have hr := readXmmRm32_eq_of_agree (s := s) (m₂ := m₂) (op := src) (insnLen := insnLen) hp
        (fun a ha => hread a (inReadFootprint_append_left ha))
      rw [← hr]; cases readXmmRm32 s src insnLen <;> exact ⟨sameNonMem_self_setMem _ _, rfl, rfl⟩
    | f64 =>
      dsimp only []
      have hr := readXmmRm64_eq_of_agree (s := s) (m₂ := m₂) (op := src) (insnLen := insnLen) hp
        (fun a ha => hread a (inReadFootprint_append_left ha))
      rw [← hr]; cases readXmmRm64 s src insnLen <;> exact ⟨sameNonMem_self_setMem _ _, rfl, rfl⟩
  | sseFpCmp _ w _ src =>
    dsimp only [execInstPure, execInstWithSvc, evalSseFpCmp, setMem_mxcsr, setMem_readXmm, setMem_rflags, setMem_rip]
    apply sameNonMem_ite_not; intro _
    cases w with
    | f32 =>
      dsimp only []
      have hr := readXmmRm32_eq_of_agree (s := s) (m₂ := m₂) (op := src) (insnLen := insnLen) hp
        (fun a ha => hread a (inReadFootprint_append_left ha))
      rw [← hr]; cases readXmmRm32 s src insnLen <;> exact ⟨sameNonMem_self_setMem _ _, rfl, rfl⟩
    | f64 =>
      dsimp only []
      have hr := readXmmRm64_eq_of_agree (s := s) (m₂ := m₂) (op := src) (insnLen := insnLen) hp
        (fun a ha => hread a (inReadFootprint_append_left ha))
      rw [← hr]; cases readXmmRm64 s src insnLen <;> exact ⟨sameNonMem_self_setMem _ _, rfl, rfl⟩
  | cvtts2si w dstSz _ src | cvts2si w dstSz _ src =>
    all_goals
      dsimp only [execInstPure, execInstWithSvc, evalCvtS2Si, setMem_mxcsr, setMem_rip]
      apply sameNonMem_ite_not; intro _
      cases w with
      | f32 =>
        dsimp only []
        have hr := readXmmRm32_eq_of_agree (s := s) (m₂ := m₂) (op := src) (insnLen := insnLen) hp
          (fun a ha => hread a (inReadFootprint_append_left ha))
        rw [← hr]
        cases readXmmRm32 s src insnLen with
        | error _ => exact ⟨sameNonMem_self_setMem _ _, rfl, rfl⟩
        | ok _ => cases dstSz <;> exact ⟨⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩, rfl, rfl⟩
      | f64 =>
        dsimp only []
        have hr := readXmmRm64_eq_of_agree (s := s) (m₂ := m₂) (op := src) (insnLen := insnLen) hp
          (fun a ha => hread a (inReadFootprint_append_left ha))
        rw [← hr]
        cases readXmmRm64 s src insnLen with
        | error _ => exact ⟨sameNonMem_self_setMem _ _, rfl, rfl⟩
        | ok _ => cases dstSz <;> exact ⟨⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩, rfl, rfl⟩
  | cvtsi2s w srcSz dst src =>
    have hr := readRmOperand_eq_of_agree (s := s) (m₂ := m₂) (sz := srcSz) (rm := src) (insnLen := insnLen) hp
      (fun a ha => hread a (inReadFootprint_append_left ha))
    dsimp only [execInstPure, execInstWithSvc, evalCvtSi2S, setMem_mxcsr, setMem_readXmm, setMem_rip]
    apply sameNonMem_ite_not; intro _
    rw [← hr]
    cases readRmOperand s srcSz src insnLen with
    | error _ => exact ⟨sameNonMem_self_setMem _ _, rfl, rfl⟩
    | ok _ => cases w <;> exact ⟨sameNonMem_self_setMem _ _, rfl, rfl⟩
  | cvtss2sd dst src =>
    have hr := readXmmRm32_eq_of_agree (s := s) (m₂ := m₂) (op := src) (insnLen := insnLen) hp
      (fun a ha => hread a (inReadFootprint_append_left ha))
    dsimp only [execInstPure, execInstWithSvc, setMem_mxcsr, setMem_readXmm, setMem_rip]
    apply sameNonMem_ite_not; intro _
    rw [← hr]
    cases readXmmRm32 s src insnLen <;> exact ⟨sameNonMem_self_setMem _ _, rfl, rfl⟩
  | cvtsd2ss dst src =>
    have hr := readXmmRm64_eq_of_agree (s := s) (m₂ := m₂) (op := src) (insnLen := insnLen) hp
      (fun a ha => hread a (inReadFootprint_append_left ha))
    dsimp only [execInstPure, execInstWithSvc, setMem_mxcsr, setMem_readXmm, setMem_rip]
    apply sameNonMem_ite_not; intro _
    rw [← hr]
    cases readXmmRm64 s src insnLen <;> exact ⟨sameNonMem_self_setMem _ _, rfl, rfl⟩
  | stmxcsr dst =>
    dsimp only [execInstPure, execInstWithSvc]
    close_writeOpSize hp
  | ldmxcsr src => exact setMem_ldmxcsr src insnLen s m₂ hp hread
  | ssePackedIntExt op dst src =>
    exact evalSsePackedIntExt_read_footprint op dst src insnLen s m₂ hp hread
  | ssePackedFp op w dst src =>
    have hr := readXmmRm128_eq_of_agree (s := s) (m₂ := m₂) (op := src) (insnLen := insnLen)
      (align16 := true) hp (fun a ha => hread a (inReadFootprint_append_left ha))
    dsimp only [execInstPure, execInstWithSvc, evalSsePackedFp, setMem_mxcsr, setMem_readXmm, setMem_rip]
    apply sameNonMem_ite_not; intro _
    rw [← hr]
    cases readXmmRm128 s src insnLen true <;> exact ⟨sameNonMem_self_setMem _ _, rfl, rfl⟩
  | ssePackedFpCmp w dst src imm =>
    have hr := readXmmRm128_eq_of_agree (s := s) (m₂ := m₂) (op := src) (insnLen := insnLen)
      (align16 := true) hp (fun a ha => hread a (inReadFootprint_append_left ha))
    dsimp only [execInstPure, execInstWithSvc, evalSsePackedFpCmp, setMem_mxcsr, setMem_readXmm, setMem_rip]
    apply sameNonMem_ite_not; intro _
    rw [← hr]
    cases readXmmRm128 s src insnLen true <;> exact ⟨sameNonMem_self_setMem _ _, rfl, rfl⟩
  | sseCvt op dst src =>
    exact evalSseCvt_read_footprint op dst src insnLen s m₂ hp hread
  | sseRound kind dst src imm =>
    exact evalSseRound_read_footprint kind dst src imm insnLen s m₂ hp hread
  | sseShufFp isPd dst src imm =>
    have hr := readXmmRm128_eq_of_agree (s := s) (m₂ := m₂) (op := src) (insnLen := insnLen)
      (align16 := true) hp (fun a ha => hread a ha)
    dsimp only [execInstPure, execInstWithSvc, evalSseShufFp]; simp only [setMem_readXmm, setMem_rip]; rw [← hr]
    cases readXmmRm128 s src insnLen true <;> exact ⟨sameNonMem_self_setMem _ _, rfl, rfl⟩
  | sseFpLane op dst src =>
    exact evalSseFpLane_read_footprint op dst src insnLen s m₂ hp hread
  | sseMovmskFp _ _ _ =>
    exact ⟨sameNonMem_self_setMem _ _, rfl, rfl⟩
  | sseHalfMem op reg addr =>
    exact evalSseHalfMem_read_footprint op reg addr insnLen s m₂ hp hread
  | lddqu dst addr =>
    exact evalLddqu_read_footprint dst addr insnLen s m₂ hp hread
  | palignr dst src imm =>
    exact evalPalignr_read_footprint dst src imm insnLen s m₂ hp hread
  | sseBlendImm op dst src imm =>
    exact evalSseBlendImm_read_footprint op dst src imm insnLen s m₂ hp hread
  | sseBlendVar op dst src =>
    exact evalSseBlendVar_read_footprint op dst src insnLen s m₂ hp hread
  | ptest dst src =>
    exact evalPtest_read_footprint dst src insnLen s m₂ hp hread
  | ssePmovExt op dst src =>
    exact evalSsePmovExt_read_footprint op dst src insnLen s m₂ hp hread
  | pinsr w dst src imm =>
    exact evalPinsr_read_footprint w dst src imm insnLen s m₂ hp hread
  | pextr w dst src imm =>
    exact evalPextr_read_footprint w dst src imm insnLen s m₂ hp
  | pextrw41 dst src imm =>
    exact evalPextrw41_read_footprint dst src imm insnLen s m₂ hp
  | insertps dst src imm =>
    exact evalInsertps_read_footprint dst src imm insnLen s m₂ hp hread
  | extractps dst src imm =>
    exact evalExtractps_read_footprint dst src imm insnLen s m₂ hp
  | movnti sz addr src =>
    exact evalMovnti_read_footprint sz addr src insnLen s m₂ hp
  | movnt128 kind addr src =>
    exact evalMovnt128_read_footprint kind addr src insnLen s m₂ hp
  | movntdqa dst addr =>
    exact evalMovntdqa_read_footprint dst addr insnLen s m₂ hp hread
  | crc32 dstSz srcSz dst src =>
    exact evalCrc32_read_footprint dstSz srcSz dst src insnLen s m₂ hp hread
  | pcmpStr kind dst src imm =>
    exact evalPcmpStr_read_footprint kind dst src imm insnLen s m₂ hp hread
  -- Wave 2B: AVX / AVX2 / F16C / FMA3
  | vzeroupper =>
    dsimp only [execInstPure, execInstWithSvc, evalVzeroupper]; simp only [setMem_cpu, setMem_rip]
    apply sameNonMem_ite_not; intro _; exact ⟨sameNonMem_self_setMem _ _, rfl, rfl⟩
  | vzeroall =>
    dsimp only [execInstPure, execInstWithSvc, evalVzeroall]; simp only [setMem_cpu, setMem_rip]
    apply sameNonMem_ite_not; intro _; exact ⟨sameNonMem_self_setMem _ _, rfl, rfl⟩
  | vexMovScalarReg _ _ _ _ =>
    dsimp only [execInstPure, execInstWithSvc, evalVexMovScalarReg]; simp only [setMem_cpu, setMem_rip, setMem_readXmm]
    apply sameNonMem_ite_not; intro _; exact ⟨sameNonMem_self_setMem _ _, rfl, rfl⟩
  | vexMovmsk w kind _ _ =>
    dsimp only [execInstPure, execInstWithSvc, evalVexMovmsk]; simp only [setMem_cpu, setMem_rip, setMem_readVexReg]
    apply sameNonMem_ite_not; intro _; exact ⟨sameNonMem_self_setMem _ _, rfl, rfl⟩
  | vexShiftImm w _ _ _ _ =>
    dsimp only [execInstPure, execInstWithSvc, evalVexShiftImm]; simp only [setMem_cpu, setMem_rip, setMem_readVexReg, writeVexWidth_setMem]
    apply sameNonMem_ite_not; intro _; exact ⟨sameNonMem_self_setMem _ _, rfl, rfl⟩
  | vexMoveLoad w kind dst src => exact setMem_vexMoveLoad w kind dst src insnLen s m₂ hp hread
  | vexMoveStore w kind addr src => exact setMem_vexMoveStore w kind addr src insnLen s m₂ hp
  | vexMovdToXmm dst src =>
    dsimp only [execInstPure, execInstWithSvc, evalVexMovdToXmm]; simp only [setMem_cpu, setMem_rip]
    apply sameNonMem_ite_not; intro hc
    have hr := readRmOperand_eq_of_agree (s := s) (m₂ := m₂) (sz := .D32) (rm := src)
      (insnLen := insnLen) hp (fun a ha => hread a (by dsimp only [instEffectsBase]; simp only [hc, ↓reduceIte]; exact ha))
    rw [← hr]
    cases readRmOperand s .D32 src insnLen <;> exact ⟨sameNonMem_self_setMem _ _, rfl, rfl⟩
  | vexMovdFromXmm dst src => exact setMem_vexMovdFromXmm dst src insnLen s m₂ hp
  | vexMovqToXmm dst src =>
    dsimp only [execInstPure, execInstWithSvc, evalVexMovqToXmm]; simp only [setMem_cpu, setMem_rip]
    apply sameNonMem_ite_not; intro hc
    have hr := readRmOperand_eq_of_agree (s := s) (m₂ := m₂) (sz := .Q64) (rm := src)
      (insnLen := insnLen) hp (fun a ha => hread a (by dsimp only [instEffectsBase]; simp only [hc, ↓reduceIte]; exact ha))
    rw [← hr]
    cases readRmOperand s .Q64 src insnLen <;> exact ⟨sameNonMem_self_setMem _ _, rfl, rfl⟩
  | vexMovqFromXmm dst src => exact setMem_vexMovqFromXmm dst src insnLen s m₂ hp
  | vexMovqXmm dst src =>
    dsimp only [execInstPure, execInstWithSvc, evalVexMovqXmm]; simp only [setMem_cpu, setMem_rip]
    apply sameNonMem_ite_not; intro hc
    have hr := readXmmRm64_eq_of_agree (s := s) (m₂ := m₂) (op := src) (insnLen := insnLen) hp
      (fun a ha => hread a (by dsimp only [instEffectsBase]; simp only [hc, ↓reduceIte]; exact ha))
    rw [← hr]
    cases readXmmRm64 s src insnLen <;> exact ⟨sameNonMem_self_setMem _ _, rfl, rfl⟩
  | vexMovqStore addr src =>
    dsimp only [execInstPure, execInstWithSvc, evalVexMovqStore]; simp only [setMem_cpu, setMem_readXmm, setMem_rip]
    apply sameNonMem_ite_not; intro _; close_writeOpSize hp
  | vexMovScalarLoad isSd dst addr => exact setMem_vexMovScalarLoad isSd dst addr insnLen s m₂ hp hread
  | vexMovScalarStore isSd addr src =>
    dsimp only [execInstPure, execInstWithSvc, evalVexMovScalarStore]; simp only [setMem_cpu, setMem_readXmm, setMem_rip]
    apply sameNonMem_ite_not; intro _
    cases isSd with
    | false => simp only [Bool.false_eq_true, ↓reduceIte]; close_writeOpSize hp
    | true => simp only [↓reduceIte]; close_writeOpSize hp
  | vexHalfMemLoad op dst src1 addr =>
    dsimp only [execInstPure, execInstWithSvc, evalVexHalfMemLoad]; simp only [setMem_cpu, setMem_mem, setMem_evalAddr, setMem_readXmm, setMem_rip]
    apply sameNonMem_ite_not; intro hc
    have hr := readOpSize_eq_of_agree (m₁ := s.mem) (m₂ := m₂) (sz := .Q64) (ea := evalAddr s addr insnLen) hp
      (fun hcr a hsp => hread a ⟨_, _, by dsimp only [instEffectsBase]; simp only [hc, memReadEff, hcr, ↓reduceIte, List.mem_singleton], hsp⟩)
    rw [← hr]
    cases readOpSize s.mem .Q64 (evalAddr s addr insnLen) <;> exact ⟨sameNonMem_self_setMem _ _, rfl, rfl⟩
  | vexHalfMemStore op addr src =>
    dsimp only [execInstPure, execInstWithSvc, evalVexHalfMemStore]; simp only [setMem_cpu, setMem_readXmm, setMem_rip]
    apply sameNonMem_ite_not; intro _; close_writeOpSize hp
  | vexBitwise w _ isInt _ _ src2 =>
    dsimp only [execInstPure, execInstWithSvc, evalVexBitwise]; simp only [setMem_cpu, setMem_rip, setMem_readVexReg]
    apply sameNonMem_ite_not; intro hc
    have hr := readVecRm_eq_of_agree (s := s) (m₂ := m₂) (w := w) (align := false) (op := src2)
      (insnLen := insnLen) hp (fun a ha => hread a (by dsimp only [instEffectsBase]; simp only [hc, ↓reduceIte]; exact ha))
    rw [← hr]
    cases readVecRm s w.is256 false src2 insnLen with
    | error _ => exact ⟨sameNonMem_self_setMem _ _, rfl, rfl⟩
    | ok _ => simp only [writeVexWidth_setMem]; exact ⟨sameNonMem_self_setMem _ _, rfl, rfl⟩
  | vexTest w _ _ src2 =>
    dsimp only [execInstPure, execInstWithSvc, evalVexTest]; simp only [setMem_cpu, setMem_rip, setMem_rflags, setMem_readVexReg]
    apply sameNonMem_ite_not; intro hc
    have hr := readVecRm_eq_of_agree (s := s) (m₂ := m₂) (w := w) (align := false) (op := src2)
      (insnLen := insnLen) hp (fun a ha => hread a (by dsimp only [instEffectsBase]; simp only [hc, ↓reduceIte]; exact ha))
    rw [← hr]
    cases readVecRm s w.is256 false src2 insnLen <;> exact ⟨sameNonMem_self_setMem _ _, rfl, rfl⟩
  | vexShufFp w _ _ _ src2 _ =>
    dsimp only [execInstPure, execInstWithSvc, evalVexShufFp]; simp only [setMem_cpu, setMem_rip, setMem_readVexReg]
    apply sameNonMem_ite_not; intro hc
    have hr := readVecRm_eq_of_agree (s := s) (m₂ := m₂) (w := w) (align := false) (op := src2)
      (insnLen := insnLen) hp (fun a ha => hread a (by dsimp only [instEffectsBase]; simp only [hc, ↓reduceIte]; exact ha))
    rw [← hr]
    cases readVecRm s w.is256 false src2 insnLen with
    | error _ => exact ⟨sameNonMem_self_setMem _ _, rfl, rfl⟩
    | ok _ => simp only [writeVexWidth_setMem]; exact ⟨sameNonMem_self_setMem _ _, rfl, rfl⟩
  | vexPackedInt w _ _ _ src2 | vexPackedIntExt w _ _ _ src2
  | vexShuffle w _ _ src2 _ | vexPalignr w _ _ src2 _ =>
    all_goals
      dsimp only [execInstPure, execInstWithSvc]
      try dsimp only [evalVexPackedInt]
      try dsimp only [evalVexPackedIntExt]
      try dsimp only [evalVexShuffle]
      try dsimp only [evalVexPalignr]
      simp only [setMem_cpu, setMem_rip, setMem_readVexReg]
      apply sameNonMem_ite_not; intro hc
      have hr := readVecRm_eq_of_agree (s := s) (m₂ := m₂) (w := w) (align := false) (op := src2)
        (insnLen := insnLen) hp (fun a ha => hread a (by dsimp only [instEffectsBase]; simp only [hc, ↓reduceIte]; exact ha))
      rw [← hr]
      cases readVecRm s w.is256 false src2 insnLen with
      | error _ => exact ⟨sameNonMem_self_setMem _ _, rfl, rfl⟩
      | ok _ => simp only [writeVexWidth_setMem]; exact ⟨sameNonMem_self_setMem _ _, rfl, rfl⟩
  | vexVarShift w _ _ _ src2 =>
    dsimp only [execInstPure, execInstWithSvc, evalVexVarShift]; simp only [setMem_cpu, setMem_rip, setMem_readVexReg]
    apply sameNonMem_ite_not; intro hc
    have hr := readVecRm_eq_of_agree (s := s) (m₂ := m₂) (w := w) (align := false) (op := src2)
      (insnLen := insnLen) hp (fun a ha => hread a (by dsimp only [instEffectsBase]; simp only [hc, ↓reduceIte]; exact ha))
    rw [← hr]
    cases readVecRm s w.is256 false src2 insnLen with
    | error _ => exact ⟨sameNonMem_self_setMem _ _, rfl, rfl⟩
    | ok _ => simp only [writeVexWidth_setMem]; exact ⟨sameNonMem_self_setMem _ _, rfl, rfl⟩
  | vexBlendImm w op _ _ src2 _ =>
    dsimp only [execInstPure, execInstWithSvc, evalVexBlendImm]; simp only [setMem_cpu, setMem_rip, setMem_readVexReg]
    apply sameNonMem_ite_not; intro hc
    have hr := readVecRm_eq_of_agree (s := s) (m₂ := m₂) (w := w) (align := false) (op := src2)
      (insnLen := insnLen) hp (fun a ha => hread a (by dsimp only [instEffectsBase]; simp only [hc, ↓reduceIte]; exact ha))
    rw [← hr]
    cases readVecRm s w.is256 false src2 insnLen with
    | error _ => exact ⟨sameNonMem_self_setMem _ _, rfl, rfl⟩
    | ok _ => simp only [writeVexWidth_setMem]; exact ⟨sameNonMem_self_setMem _ _, rfl, rfl⟩
  | vexBlendVar w op _ _ src2 _ =>
    dsimp only [execInstPure, execInstWithSvc, evalVexBlendVar]; simp only [setMem_cpu, setMem_rip, setMem_readVexReg]
    apply sameNonMem_ite_not; intro hc
    have hr := readVecRm_eq_of_agree (s := s) (m₂ := m₂) (w := w) (align := false) (op := src2)
      (insnLen := insnLen) hp (fun a ha => hread a (by dsimp only [instEffectsBase]; simp only [hc, ↓reduceIte]; exact ha))
    rw [← hr]
    cases readVecRm s w.is256 false src2 insnLen with
    | error _ => exact ⟨sameNonMem_self_setMem _ _, rfl, rfl⟩
    | ok _ => simp only [writeVexWidth_setMem]; exact ⟨sameNonMem_self_setMem _ _, rfl, rfl⟩
  | vexPerm w op _ _ src2 _ =>
    dsimp only [execInstPure, execInstWithSvc, evalVexPerm]; simp only [setMem_cpu, setMem_rip, setMem_readVexReg]
    apply sameNonMem_ite_not; intro hc
    have hr := readVecRm_eq_of_agree (s := s) (m₂ := m₂) (w := w) (align := false) (op := src2)
      (insnLen := insnLen) hp (fun a ha => hread a (by dsimp only [instEffectsBase]; simp only [hc, ↓reduceIte]; exact ha))
    rw [← hr]
    cases readVecRm s w.is256 false src2 insnLen with
    | error _ => exact ⟨sameNonMem_self_setMem _ _, rfl, rfl⟩
    | ok _ => simp only [writeVexWidth_setMem]; exact ⟨sameNonMem_self_setMem _ _, rfl, rfl⟩
  | vexShiftReg w op dst src1 src2 => exact setMem_vexShiftReg w op dst src1 src2 insnLen s m₂ hp hread
  | vexPmovExt w op dst src => exact setMem_vexPmovExt w op dst src insnLen s m₂ hp hread
  | vexPinsr w dst src1 src2 imm => exact setMem_vexPinsr w dst src1 src2 imm insnLen s m₂ hp hread
  | vexPextr w dst src imm => exact setMem_vexPextr w dst src imm insnLen s m₂ hp
  | vexInsertps dst src1 src2 imm => exact setMem_vexInsertps dst src1 src2 imm insnLen s m₂ hp hread
  | vexExtractps dst src imm => exact setMem_vexExtractps dst src imm insnLen s m₂ hp
  | vexBroadcast w op dst src => exact setMem_vexBroadcast w op dst src insnLen s m₂ hp hread
  | vexInsert128 isInt dst src1 src2 imm =>
    dsimp only [execInstPure, execInstWithSvc, evalVexInsert128]; simp only [setMem_cpu, setMem_readYmm, setMem_rip]
    apply sameNonMem_ite_not; intro hc
    have hr := readXmmRm128_eq_of_agree (s := s) (m₂ := m₂) (op := src2) (insnLen := insnLen)
      (align16 := false) hp (fun a ha => hread a (by dsimp only [instEffectsBase]; simp only [hc, ↓reduceIte]; exact ha))
    rw [← hr]; cases readXmmRm128 s src2 insnLen false <;> exact ⟨sameNonMem_self_setMem _ _, rfl, rfl⟩
  | vexExtract128 isInt dst src imm => exact setMem_vexExtract128 isInt dst src imm insnLen s m₂ hp
  | vexPerm2x128 isInt dst src1 src2 imm =>
    dsimp only [execInstPure, execInstWithSvc, evalVexPerm2x128]; simp only [setMem_cpu, setMem_readYmm, setMem_rip]
    apply sameNonMem_ite_not; intro hc
    have hr := readXmmRm256_eq_of_agree (s := s) (m₂ := m₂) (op := src2) (insnLen := insnLen)
      (align32 := false) hp (fun a ha => hread a (by dsimp only [instEffectsBase]; simp only [hc, ↓reduceIte]; exact ha))
    rw [← hr]; cases readXmmRm256 s src2 insnLen false <;> exact ⟨sameNonMem_self_setMem _ _, rfl, rfl⟩
  | vexFpLane w op dst src1 src2 => exact setMem_vexFpLane w op dst src1 src2 insnLen s m₂ hp hread
  | vexMaskmovLoad w kind dst mask addr => exact setMem_vexMaskmovLoad w kind dst mask addr insnLen s m₂ hp hread
  | vexMaskmovStore w kind addr mask src => exact setMem_vexMaskmovStore w kind addr mask src insnLen s m₂ hp
  | vexScalarFp _ isSd _ _ src2 =>
    dsimp only [execInstPure, execInstWithSvc, evalVexScalarFp, setMem_cpu, setMem_mxcsr, setMem_readXmm, setMem_rip]
    apply sameNonMem_ite_not; intro hc; apply sameNonMem_ite_not; intro _
    cases isSd with
    | false =>
      simp only [Bool.false_eq_true, ↓reduceIte]
      have hr := readXmmRm32_eq_of_agree (s := s) (m₂ := m₂) (op := src2) (insnLen := insnLen) hp
        (fun a ha => hread a (by dsimp only [instEffectsBase]; simp only [hc, ↓reduceIte]; exact inReadFootprint_append_left (e₂ := [.varTime]) ha))
      rw [← hr]
      cases readXmmRm32 s src2 insnLen <;> exact ⟨sameNonMem_self_setMem _ _, rfl, rfl⟩
    | true =>
      simp only [↓reduceIte]
      have hr := readXmmRm64_eq_of_agree (s := s) (m₂ := m₂) (op := src2) (insnLen := insnLen) hp
        (fun a ha => hread a (by dsimp only [instEffectsBase]; simp only [hc, ↓reduceIte]; exact inReadFootprint_append_left (e₂ := [.varTime]) ha))
      rw [← hr]
      cases readXmmRm64 s src2 insnLen <;> exact ⟨sameNonMem_self_setMem _ _, rfl, rfl⟩
  | vexScalarFpCmp isSd _ _ src2 _ =>
    dsimp only [execInstPure, execInstWithSvc, evalVexScalarFpCmp, setMem_cpu, setMem_mxcsr, setMem_readXmm, setMem_rip]
    apply sameNonMem_ite_not; intro hc; apply sameNonMem_ite_not; intro _
    cases isSd with
    | false =>
      simp only [Bool.false_eq_true, ↓reduceIte]
      have hr := readXmmRm32_eq_of_agree (s := s) (m₂ := m₂) (op := src2) (insnLen := insnLen) hp
        (fun a ha => hread a (by dsimp only [instEffectsBase]; simp only [hc, ↓reduceIte]; exact inReadFootprint_append_left (e₂ := [.varTime]) ha))
      rw [← hr]
      cases readXmmRm32 s src2 insnLen <;> exact ⟨sameNonMem_self_setMem _ _, rfl, rfl⟩
    | true =>
      simp only [↓reduceIte]
      have hr := readXmmRm64_eq_of_agree (s := s) (m₂ := m₂) (op := src2) (insnLen := insnLen) hp
        (fun a ha => hread a (by dsimp only [instEffectsBase]; simp only [hc, ↓reduceIte]; exact inReadFootprint_append_left (e₂ := [.varTime]) ha))
      rw [← hr]
      cases readXmmRm64 s src2 insnLen <;> exact ⟨sameNonMem_self_setMem _ _, rfl, rfl⟩
  | vexUcomi isSd isComi dst src => exact setMem_vexUcomi isSd isComi dst src insnLen s m₂ hp hread
  | vexScalarCvt op dst src1 src2 => exact setMem_vexScalarCvt op dst src1 src2 insnLen s m₂ hp hread
  | vexCvtFpToGp isSd trunc dstSz dst src => exact setMem_vexCvtFpToGp isSd trunc dstSz dst src insnLen s m₂ hp hread
  | vexCvtGpToFp isSd srcSz dst src1 src2 => exact setMem_vexCvtGpToFp isSd srcSz dst src1 src2 insnLen s m₂ hp hread
  | vexPackedFp w _ _ _ _ src2 =>
    dsimp only [execInstPure, execInstWithSvc, evalVexPackedFp, setMem_cpu, setMem_mxcsr, setMem_rip]
    simp only [setMem_readVexReg]
    apply sameNonMem_ite_not; intro hc; apply sameNonMem_ite_not; intro _
    have hr := readVecRm_eq_of_agree (s := s) (m₂ := m₂) (w := w) (align := false) (op := src2)
      (insnLen := insnLen) hp
      (fun a ha => hread a (by dsimp only [instEffectsBase]; simp only [hc, ↓reduceIte]; exact inReadFootprint_append_left (e₂ := [.varTime]) ha))
    rw [← hr]
    cases readVecRm s w.is256 false src2 insnLen with
    | error _ => exact ⟨sameNonMem_self_setMem _ _, rfl, rfl⟩
    | ok _ =>
      cases w with
      | w128 => dsimp only []; exact sameNonMem_writeVexXmm_mxcsr_rip ..
      | w256 => dsimp only []; exact sameNonMem_writeYmm_mxcsr_rip ..
  | vexPackedFpCmp w _ _ _ src2 _ =>
    dsimp only [execInstPure, execInstWithSvc, evalVexPackedFpCmp, setMem_cpu, setMem_mxcsr, setMem_rip]
    simp only [setMem_readVexReg]
    apply sameNonMem_ite_not; intro hc; apply sameNonMem_ite_not; intro _
    have hr := readVecRm_eq_of_agree (s := s) (m₂ := m₂) (w := w) (align := false) (op := src2)
      (insnLen := insnLen) hp
      (fun a ha => hread a (by dsimp only [instEffectsBase]; simp only [hc, ↓reduceIte]; exact inReadFootprint_append_left (e₂ := [.varTime]) ha))
    rw [← hr]
    cases readVecRm s w.is256 false src2 insnLen with
    | error _ => exact ⟨sameNonMem_self_setMem _ _, rfl, rfl⟩
    | ok _ =>
      cases w with
      | w128 => dsimp only []; exact sameNonMem_writeVexXmm_mxcsr_rip ..
      | w256 => dsimp only []; exact sameNonMem_writeYmm_mxcsr_rip ..
  | vexCvt w op dst src => exact setMem_vexCvt w op dst src insnLen s m₂ hp hread
  | vexRound w kind dst src1 src2 imm => exact setMem_vexRound w kind dst src1 src2 imm insnLen s m₂ hp hread
  | vcvtph2ps w dst src => exact setMem_vcvtph2ps w dst src insnLen s m₂ hp hread
  | vcvtps2ph w dst src imm => exact setMem_vcvtps2ph w dst src imm insnLen s m₂ hp
  | vexFma kind order shape dst src1 src2 => exact setMem_vexFma kind order shape dst src1 src2 insnLen s m₂ hp hread
  -- Wave 3A: AES-NI / VAES, PCLMULQDQ / VPCLMULQDQ, SHA-NI, GFNI, Entropy, Timestamps, & Cache Flush
  | aesRound op dst src =>
    dsimp only [execInstPure, execInstWithSvc, evalAesRound]; simp only [setMem_cpu, setMem_readXmm, setMem_rip]
    apply sameNonMem_ite_not; intro hc
    have hr := readXmmRm128_eq_of_agree (s := s) (m₂ := m₂) (op := src) (insnLen := insnLen) (align16 := true) hp
      (fun a ha => hread a (by dsimp only [instEffectsBase]; simp only [hc, ↓reduceIte]; exact ha))
    rw [← hr]; cases readXmmRm128 s src insnLen true <;> exact ⟨sameNonMem_self_setMem _ _, rfl, rfl⟩
  | aesImc dst src =>
    dsimp only [execInstPure, execInstWithSvc, evalAesImc]; simp only [setMem_cpu, setMem_rip]
    apply sameNonMem_ite_not; intro hc
    have hr := readXmmRm128_eq_of_agree (s := s) (m₂ := m₂) (op := src) (insnLen := insnLen) (align16 := true) hp
      (fun a ha => hread a (by dsimp only [instEffectsBase]; simp only [hc, ↓reduceIte]; exact ha))
    rw [← hr]; cases readXmmRm128 s src insnLen true <;> exact ⟨sameNonMem_self_setMem _ _, rfl, rfl⟩
  | aesKeygenAssist dst src imm =>
    dsimp only [execInstPure, execInstWithSvc, evalAesKeygenAssist]; simp only [setMem_cpu, setMem_rip]
    apply sameNonMem_ite_not; intro hc
    have hr := readXmmRm128_eq_of_agree (s := s) (m₂ := m₂) (op := src) (insnLen := insnLen) (align16 := true) hp
      (fun a ha => hread a (by dsimp only [instEffectsBase]; simp only [hc, ↓reduceIte]; exact ha))
    rw [← hr]; cases readXmmRm128 s src insnLen true <;> exact ⟨sameNonMem_self_setMem _ _, rfl, rfl⟩
  | vaesRound w op dst src1 src2 => exact setMem_vaesRound w op dst src1 src2 insnLen s m₂ hp hread
  | vaesImc dst src =>
    dsimp only [execInstPure, execInstWithSvc, evalVaesImc]; simp only [setMem_cpu, setMem_rip]
    apply sameNonMem_ite_not; intro hc
    have hr := readXmmRm128_eq_of_agree (s := s) (m₂ := m₂) (op := src) (insnLen := insnLen) (align16 := false) hp
      (fun a ha => hread a (by dsimp only [instEffectsBase]; simp only [hc, ↓reduceIte]; exact ha))
    rw [← hr]; cases readXmmRm128 s src insnLen false <;> exact ⟨sameNonMem_self_setMem _ _, rfl, rfl⟩
  | vaesKeygenAssist dst src imm =>
    dsimp only [execInstPure, execInstWithSvc, evalVaesKeygenAssist]; simp only [setMem_cpu, setMem_rip]
    apply sameNonMem_ite_not; intro hc
    have hr := readXmmRm128_eq_of_agree (s := s) (m₂ := m₂) (op := src) (insnLen := insnLen) (align16 := false) hp
      (fun a ha => hread a (by dsimp only [instEffectsBase]; simp only [hc, ↓reduceIte]; exact ha))
    rw [← hr]; cases readXmmRm128 s src insnLen false <;> exact ⟨sameNonMem_self_setMem _ _, rfl, rfl⟩
  | pclmulqdq dst src imm =>
    dsimp only [execInstPure, execInstWithSvc, evalPclmulqdq]; simp only [setMem_cpu, setMem_readXmm, setMem_rip]
    apply sameNonMem_ite_not; intro hc
    have hr := readXmmRm128_eq_of_agree (s := s) (m₂ := m₂) (op := src) (insnLen := insnLen) (align16 := true) hp
      (fun a ha => hread a (by dsimp only [instEffectsBase]; simp only [hc, ↓reduceIte]; exact ha))
    rw [← hr]; cases readXmmRm128 s src insnLen true <;> exact ⟨sameNonMem_self_setMem _ _, rfl, rfl⟩
  | vpclmulqdq w dst src1 src2 imm => exact setMem_vpclmulqdq w dst src1 src2 imm insnLen s m₂ hp hread
  | shaOp op dst src =>
    dsimp only [execInstPure, execInstWithSvc, evalShaOp]; simp only [setMem_cpu, setMem_readXmm, setMem_rip]
    apply sameNonMem_ite_not; intro hc
    have hr := readXmmRm128_eq_of_agree (s := s) (m₂ := m₂) (op := src) (insnLen := insnLen) (align16 := true) hp
      (fun a ha => hread a (by dsimp only [instEffectsBase]; simp only [hc, ↓reduceIte]; exact ha))
    rw [← hr]; cases readXmmRm128 s src insnLen true <;> exact ⟨sameNonMem_self_setMem _ _, rfl, rfl⟩
  | sha1Rnds4 dst src imm =>
    dsimp only [execInstPure, execInstWithSvc, evalSha1Rnds4]; simp only [setMem_cpu, setMem_readXmm, setMem_rip]
    apply sameNonMem_ite_not; intro hc
    have hr := readXmmRm128_eq_of_agree (s := s) (m₂ := m₂) (op := src) (insnLen := insnLen) (align16 := true) hp
      (fun a ha => hread a (by dsimp only [instEffectsBase]; simp only [hc, ↓reduceIte]; exact ha))
    rw [← hr]; cases readXmmRm128 s src insnLen true <;> exact ⟨sameNonMem_self_setMem _ _, rfl, rfl⟩
  | gf2p8Affine op dst src imm =>
    dsimp only [execInstPure, execInstWithSvc, evalGf2p8Affine]; simp only [setMem_cpu, setMem_readXmm, setMem_rip]
    apply sameNonMem_ite_not; intro hc
    have hr := readXmmRm128_eq_of_agree (s := s) (m₂ := m₂) (op := src) (insnLen := insnLen) (align16 := true) hp
      (fun a ha => hread a (by dsimp only [instEffectsBase]; simp only [hc, ↓reduceIte]; exact ha))
    rw [← hr]; cases readXmmRm128 s src insnLen true <;> exact ⟨sameNonMem_self_setMem _ _, rfl, rfl⟩
  | gf2p8Mul dst src =>
    dsimp only [execInstPure, execInstWithSvc, evalGf2p8Mul]; simp only [setMem_cpu, setMem_readXmm, setMem_rip]
    apply sameNonMem_ite_not; intro hc
    have hr := readXmmRm128_eq_of_agree (s := s) (m₂ := m₂) (op := src) (insnLen := insnLen) (align16 := true) hp
      (fun a ha => hread a (by dsimp only [instEffectsBase]; simp only [hc, ↓reduceIte]; exact ha))
    rw [← hr]; cases readXmmRm128 s src insnLen true <;> exact ⟨sameNonMem_self_setMem _ _, rfl, rfl⟩
  | vgf2p8Affine w op dst src1 src2 imm => exact setMem_vgf2p8Affine w op dst src1 src2 imm insnLen s m₂ hp hread
  | vgf2p8Mul w dst src1 src2 => exact setMem_vgf2p8Mul w dst src1 src2 insnLen s m₂ hp hread
  | rdrand sz dst =>
    dsimp only [execInstPure, execInstWithSvc, evalRdrand]; simp only [setMem_cpu, setMem_rflags, setMem_rip]
    apply sameNonMem_ite_not; intro _; cases sz <;> exact ⟨sameNonMem_self_setMem _ _, rfl, rfl⟩
  | rdseed sz dst =>
    dsimp only [execInstPure, execInstWithSvc, evalRdseed]; simp only [setMem_cpu, setMem_rflags, setMem_rip]
    apply sameNonMem_ite_not; intro _; cases sz <;> exact ⟨sameNonMem_self_setMem _ _, rfl, rfl⟩
  | rdtsc =>
    dsimp only [execInstPure, execInstWithSvc, evalRdtsc]; simp only [setMem_rip]
    exact ⟨sameNonMem_self_setMem _ _, rfl, rfl⟩
  | rdtscp =>
    dsimp only [execInstPure, execInstWithSvc, evalRdtscp]; simp only [setMem_cpu, setMem_rip]
    apply sameNonMem_ite_not; intro _; exact ⟨sameNonMem_self_setMem _ _, rfl, rfl⟩
  | cacheFlush kind addr => exact setMem_cacheFlush kind addr insnLen s m₂ hp
  -- Wave 3B: VEX opmask & EVEX 128/256/512-bit integer/permute/crypto
  | opmaskBin op sz dst src1 src2 =>
    dsimp only [execInstPure, execInstWithSvc, evalOpmaskBin]; simp only [setMem_cpu, setMem_rip, setMem_readKMask, writeKMask_setMem]
    apply sameNonMem_ite_not; intro _; exact ⟨sameNonMem_self_setMem _ _, rfl, rfl⟩
  | opmaskNot sz dst src =>
    dsimp only [execInstPure, execInstWithSvc, evalOpmaskNot]; simp only [setMem_cpu, setMem_rip, setMem_readKMask, writeKMask_setMem]
    apply sameNonMem_ite_not; intro _; exact ⟨sameNonMem_self_setMem _ _, rfl, rfl⟩
  | opmaskShift op sz dst src imm =>
    dsimp only [execInstPure, execInstWithSvc, evalOpmaskShift]; simp only [setMem_cpu, setMem_rip, setMem_readKMask, writeKMask_setMem]
    apply sameNonMem_ite_not; intro _; exact ⟨sameNonMem_self_setMem _ _, rfl, rfl⟩
  | opmaskTest op sz src1 src2 =>
    dsimp only [execInstPure, execInstWithSvc, evalOpmaskTest]; simp only [setMem_cpu, setMem_rip, setMem_rflags, setMem_readKMask]
    apply sameNonMem_ite_not; intro _; exact ⟨sameNonMem_self_setMem _ _, rfl, rfl⟩
  | evexVecMaskCvt toMask sz w kreg zreg =>
    dsimp only [execInstPure, execInstWithSvc, evalEvexVecMaskCvt]; simp only [setMem_cpu, setMem_rip, setMem_readKMask, setMem_readZmmWidth, writeKMask_setMem, writeZmmWidth_setMem]
    apply sameNonMem_ite_not; intro _; cases toMask <;> exact ⟨sameNonMem_self_setMem _ _, rfl, rfl⟩
  | evexBroadcastGpr sz w dst src mask =>
    dsimp only [execInstPure, execInstWithSvc, evalEvexBroadcastGpr]; simp only [setMem_cpu, setMem_rip, setMem_readReg64, setMem_readZmm, setMem_applyEvexMask, writeZmmWidth_setMem]
    apply sameNonMem_ite_not; intro _; exact ⟨sameNonMem_self_setMem _ _, rfl, rfl⟩
  | opmaskMov sz dst src => exact setMem_opmaskMov sz dst src insnLen s m₂ hp hread
  | evexMove kind w dst src mask => exact setMem_evexMove kind w dst src mask insnLen s m₂ hp hread
  | evexMovGpr toVec isQ zreg rm => exact setMem_evexMovGpr toVec isQ zreg rm insnLen s m₂ hp hread
  | evexMovq dst src => exact setMem_evexMovq dst src insnLen s m₂ hp hread
  | evexUnary op w dst src imm mask => exact setMem_evexUnary op w dst src imm mask insnLen s m₂ hp hread
  | evexBin op w dst src1 src2 mask => exact setMem_evexBin op w dst src1 src2 mask insnLen s m₂ hp hread
  | evexBinImm op w dst src1 src2 imm mask => exact setMem_evexBinImm op w dst src1 src2 imm mask insnLen s m₂ hp hread
  | evexTernary op w dst src1 src2 imm mask => exact setMem_evexTernary op w dst src1 src2 imm mask insnLen s m₂ hp hread
  | evexCmpMask kind w dst src1 src2 mask => exact setMem_evexCmpMask kind w dst src1 src2 mask insnLen s m₂ hp hread
  | evexBroadcast op w dst src mask => exact setMem_evexBroadcast op w dst src mask insnLen s m₂ hp hread
  | evexLaneXfer isExt op w dst src1 src2 imm mask => exact setMem_evexLaneXfer isExt op w dst src1 src2 imm mask insnLen s m₂ hp hread
  | evexCompressExpand isComp sz w dst src mask => exact setMem_evexCompressExpand isComp sz w dst src mask insnLen s m₂ hp hread

private theorem write8_metaReadable (m : Memory) (ea a : BitVec 64) (v : BitVec 8) :
    (m.write8 ea v).metaReadable a = if a = ea then true else m.metaReadable a := by
  by_cases heq : a = ea
  · subst heq
    simp only [AsmCore.Mem.metaReadable, AsmCore.Mem.write8, ↓reduceIte]
    cases hc : m.cells a with
    | none => rfl
    | some c => rcases c with ⟨pv, _⟩; cases pv <;> rfl
  · simp [AsmCore.Mem.metaReadable, AsmCore.Mem.write8, heq]

/-- Two instruction transitions from pre-memories `(m₁, m₂)` agree on memory writes:
    1. Every address whose pre-state cell agreed (`m₁.cells a = m₂.cells a`) retains identical
       post-state cells (`m₁'.cells a = m₂'.cells a`).
    2. Every address modified by either run (`m₁'.cells a ≠ m₁.cells a ∨ m₂'.cells a ≠ m₂.cells a`)
       holds the exact same post-state byte (`m₁'.read8 a = m₂'.read8 a`). -/
@[expose] public def SameWrittenBytes (m₁ m₂ m₁' m₂' : Memory) : Prop :=
  (∀ a, m₁.cells a = m₂.cells a → m₁'.cells a = m₂'.cells a) ∧
  (∀ a, m₁'.cells a ≠ m₁.cells a ∨ m₂'.cells a ≠ m₂.cells a → m₁'.read8 a = m₂'.read8 a)

private theorem swb_refl (m₁ m₂ : Memory) : SameWrittenBytes m₁ m₂ m₁ m₂ :=
  ⟨fun _ h => h, fun _ h => by rcases h with hc | hc <;> exact absurd rfl hc⟩

private theorem swb_trans {m₁ m₂ m₁' m₂' m₁'' m₂'' : Memory}
    (h1 : SameWrittenBytes m₁ m₂ m₁' m₂') (h2 : SameWrittenBytes m₁' m₂' m₁'' m₂'') :
    SameWrittenBytes m₁ m₂ m₁'' m₂'' := by
  refine ⟨fun a h => h2.1 a (h1.1 a h), fun a h => ?_⟩
  by_cases hd2 : m₁''.cells a ≠ m₁'.cells a ∨ m₂''.cells a ≠ m₂'.cells a
  · exact h2.2 a hd2
  · have heq1 : m₁''.cells a = m₁'.cells a := Classical.byContradiction fun hc => hd2 (Or.inl hc)
    have heq2 : m₂''.cells a = m₂'.cells a := Classical.byContradiction fun hc => hd2 (Or.inr hc)
    have hd1 : m₁'.cells a ≠ m₁.cells a ∨ m₂'.cells a ≠ m₂.cells a := by
      rcases h with h | h
      · exact Or.inl (by rwa [← heq1])
      · exact Or.inr (by rwa [← heq2])
    have hr := h1.2 a hd1
    simp only [AsmCore.Mem.read8, heq1, heq2]; exact hr

private theorem write8_swb (m₁ m₂ : Memory) (ea : BitVec 64) (v : BitVec 8) :
    SameWrittenBytes m₁ m₂ (m₁.write8 ea v) (m₂.write8 ea v) := by
  constructor
  · intro a heq
    simp only [AsmCore.Mem.write8]
    split
    · rename_i ha; subst ha; rw [heq]
    · exact heq
  · intro a hdiff
    by_cases ha : a = ea
    · subst ha; simp [AsmCore.Mem.read8, AsmCore.Mem.write8]
    · rcases hdiff with h | h <;> exact absurd (by simp [AsmCore.Mem.write8, ha]) h

/-- Private strengthening of `SameWrittenBytes` carrying single-run `perm` preservation and
    two-run `SameMemPerms` preservation. -/
private def SameMemPost (m₁ m₂ m₁' m₂' : Memory) : Prop :=
  SameWrittenBytes m₁ m₂ m₁' m₂' ∧
  (∀ a, m₁'.perm a = m₁.perm a) ∧
  (∀ a, m₂'.perm a = m₂.perm a) ∧
  (SameMemPerms m₁ m₂ → SameMemPerms m₁' m₂')

private theorem sameMemPost_refl (m₁ m₂ : Memory) : SameMemPost m₁ m₂ m₁ m₂ :=
  ⟨swb_refl m₁ m₂, fun _ => rfl, fun _ => rfl, id⟩

private theorem sameMemPost_of_cells_eq {m₁ m₂ m₁' m₂' : Memory}
    (h1 : ∀ a, m₁'.cells a = m₁.cells a) (h2 : ∀ a, m₂'.cells a = m₂.cells a) :
    SameMemPost m₁ m₂ m₁' m₂' :=
  ⟨⟨fun a h => by rw [h1, h2, h],
    fun a h => Or.elim h (fun hc => absurd (h1 a) hc) (fun hc => absurd (h2 a) hc)⟩,
   fun a => by simp only [AsmCore.Mem.perm, h1],
   fun a => by simp only [AsmCore.Mem.perm, h2],
   fun hp => ⟨fun a => by simp only [AsmCore.Mem.perm, h1, h2]; exact hp.1 a,
              fun a => by simp only [AsmCore.Mem.metaReadable, h1, h2]; exact hp.2 a⟩⟩

private theorem sameMemPost_of_no_write {inst : Instr} {insnLen : Nat} {s : State} {m₂ : Memory}
    (h1 : ∀ a, ¬ InWriteFootprint (instEffectsBase s (execInstPure inst insnLen s).state inst insnLen) a)
    (h2 : ∀ a, ¬ InWriteFootprint (instEffectsBase (s.setMem m₂) (execInstPure inst insnLen (s.setMem m₂)).state inst insnLen) a) :
    SameMemPost s.mem m₂ (execInstPure inst insnLen s).state.mem
      (execInstPure inst insnLen (s.setMem m₂)).state.mem :=
  sameMemPost_of_cells_eq
    (fun a => Classical.byContradiction fun hd => h1 a (execInstPure_write_footprint inst insnLen s a hd))
    (fun a => Classical.byContradiction fun hd => h2 a (execInstPure_write_footprint inst insnLen (s.setMem m₂) a hd))

private theorem sameMemPost_trans {m₁ m₂ m₁' m₂' m₁'' m₂'' : Memory}
    (h1 : SameMemPost m₁ m₂ m₁' m₂') (h2 : SameMemPost m₁' m₂' m₁'' m₂'') :
    SameMemPost m₁ m₂ m₁'' m₂'' :=
  ⟨swb_trans h1.1 h2.1,
   fun a => (h2.2.1 a).trans (h1.2.1 a),
   fun a => (h2.2.2.1 a).trans (h1.2.2.1 a),
   fun hp => h2.2.2.2 (h1.2.2.2 hp)⟩

private theorem write8_sameMemPost (m₁ m₂ : Memory) (ea : BitVec 64) (v : BitVec 8) :
    SameMemPost m₁ m₂ (m₁.write8 ea v) (m₂.write8 ea v) :=
  ⟨write8_swb m₁ m₂ ea v,
   fun a => write8_perm m₁ ea a v,
   fun a => write8_perm m₂ ea a v,
   fun hp => ⟨fun a => by rw [write8_perm, write8_perm, hp.1],
              fun a => by rw [write8_metaReadable, write8_metaReadable, hp.2]⟩⟩

private theorem write16_sameMemPost (m₁ m₂ : Memory) (ea : BitVec 64) (v : BitVec 16) :
    SameMemPost m₁ m₂ (m₁.write16 ea v) (m₂.write16 ea v) :=
  sameMemPost_trans (write8_sameMemPost _ _ _ _) (write8_sameMemPost _ _ _ _)

private theorem write32_sameMemPost (m₁ m₂ : Memory) (ea : BitVec 64) (v : BitVec 32) :
    SameMemPost m₁ m₂ (m₁.write32 ea v) (m₂.write32 ea v) :=
  sameMemPost_trans (write8_sameMemPost _ _ _ _)
    (sameMemPost_trans (write8_sameMemPost _ _ _ _)
      (sameMemPost_trans (write8_sameMemPost _ _ _ _)
        (write8_sameMemPost _ _ _ _)))

private theorem write64_sameMemPost (m₁ m₂ : Memory) (ea : BitVec 64) (v : BitVec 64) :
    SameMemPost m₁ m₂ (m₁.write64 ea v) (m₂.write64 ea v) :=
  sameMemPost_trans (write8_sameMemPost _ _ _ _)
    (sameMemPost_trans (write8_sameMemPost _ _ _ _)
      (sameMemPost_trans (write8_sameMemPost _ _ _ _)
        (sameMemPost_trans (write8_sameMemPost _ _ _ _)
          (sameMemPost_trans (write8_sameMemPost _ _ _ _)
            (sameMemPost_trans (write8_sameMemPost _ _ _ _)
              (sameMemPost_trans (write8_sameMemPost _ _ _ _)
                (write8_sameMemPost _ _ _ _)))))))

private theorem writeOpSize_sameMemPost_gen {m₁ m₂ : Memory} {sz : OpSize}
    {ea v : BitVec 64} (hp : SameMemPerms m₁ m₂) :
    (match writeOpSize m₁ sz ea v, writeOpSize m₂ sz ea v with
     | none, none => True
     | some m₁', some m₂' => SameMemPost m₁ m₂ m₁' m₂'
     | _, _ => False) := by
  dsimp only [writeOpSize]; rw [canWrite_eq_of_samePerms hp]
  cases m₂.canWrite ea sz.bytes with
  | false => trivial
  | true =>
    simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte]
    cases sz with
    | B8 => exact write8_sameMemPost _ _ _ _
    | W16 => exact write16_sameMemPost _ _ _ _
    | D32 => exact write32_sameMemPost _ _ _ _
    | Q64 => exact write64_sameMemPost _ _ _ _

private theorem writeMem128_sameMemPost_gen {m₁ m₂ : Memory} {ea : BitVec 64}
    {v : BitVec 128} {align16 : Bool} (hp : SameMemPerms m₁ m₂) :
    (match writeMem128 m₁ ea v align16, writeMem128 m₂ ea v align16 with
     | .error _, .error _ => True
     | .ok m₁', .ok m₂' => SameMemPost m₁ m₂ m₁' m₂'
     | _, _ => False) := by
  dsimp only [writeMem128]; rw [canWrite_eq_of_samePerms hp]
  cases (align16 && (ea &&& 0xf#64) != 0#64) with
  | true => trivial
  | false =>
    simp only [Bool.false_eq_true, ↓reduceIte]
    cases m₂.canWrite ea 16 with
    | false => trivial
    | true =>
      simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte]
      exact sameMemPost_trans (write64_sameMemPost _ _ _ _) (write64_sameMemPost _ _ _ _)

private theorem writeMem256_sameMemPost_gen {m₁ m₂ : Memory} {ea : BitVec 64}
    {v : BitVec 256} {align32 : Bool} (hp : SameMemPerms m₁ m₂) :
    (match writeMem256 m₁ ea v align32, writeMem256 m₂ ea v align32 with
     | .error _, .error _ => True
     | .ok m₁', .ok m₂' => SameMemPost m₁ m₂ m₁' m₂'
     | _, _ => False) := by
  dsimp only [writeMem256]; rw [canWrite_eq_of_samePerms hp]
  cases (align32 && (ea &&& 0x1f#64) != 0#64) with
  | true => trivial
  | false =>
    simp only [Bool.false_eq_true, ↓reduceIte]
    cases m₂.canWrite ea 32 with
    | false => trivial
    | true =>
      simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte, AsmCore.Mem.write128]
      exact sameMemPost_trans
        (sameMemPost_trans (write64_sameMemPost _ _ _ _) (write64_sameMemPost _ _ _ _))
        (sameMemPost_trans (write64_sameMemPost _ _ _ _) (write64_sameMemPost _ _ _ _))

private theorem writeMem512_sameMemPost_gen {m₁ m₂ : Memory} {ea : BitVec 64}
    {v : BitVec 512} {align64 : Bool} (hp : SameMemPerms m₁ m₂) :
    (match writeMem512 m₁ ea v align64, writeMem512 m₂ ea v align64 with
     | .error _, .error _ => True
     | .ok m₁', .ok m₂' => SameMemPost m₁ m₂ m₁' m₂'
     | _, _ => False) := by
  dsimp only [writeMem512]; rw [canWrite_eq_of_samePerms hp]
  cases (align64 && (ea &&& 0x3f#64) != 0#64) with
  | true => trivial
  | false =>
    simp only [Bool.false_eq_true, ↓reduceIte]
    cases m₂.canWrite ea 64 with
    | false => trivial
    | true =>
      simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte, AsmCore.Mem.write128]
      exact sameMemPost_trans
        (sameMemPost_trans
          (sameMemPost_trans (write64_sameMemPost _ _ _ _) (write64_sameMemPost _ _ _ _))
          (sameMemPost_trans (write64_sameMemPost _ _ _ _) (write64_sameMemPost _ _ _ _)))
        (sameMemPost_trans
          (sameMemPost_trans (write64_sameMemPost _ _ _ _) (write64_sameMemPost _ _ _ _))
          (sameMemPost_trans (write64_sameMemPost _ _ _ _) (write64_sameMemPost _ _ _ _)))

private theorem writeMemContig512_sameMemPost_gen {m₁ m₂ : Memory} {ea : BitVec 64}
    {nBytes : Nat} {v : BitVec 512} (hp : SameMemPerms m₁ m₂) :
    (match writeMemContig512 m₁ ea nBytes v, writeMemContig512 m₂ ea nBytes v with
     | .error _, .error _ => True
     | .ok m₁', .ok m₂' => SameMemPost m₁ m₂ m₁' m₂'
     | _, _ => False) := by
  by_cases h16 : nBytes = 16
  · subst h16; exact writeMem128_sameMemPost_gen hp
  · by_cases h32 : nBytes = 32
    · subst h32; exact writeMem256_sameMemPost_gen hp
    · by_cases h64 : nBytes = 64
      · subst h64; exact writeMem512_sameMemPost_gen hp
      · have hne (m : Memory) : writeMemContig512 m ea nBytes v =
            .error "#UD: invalid EVEX contiguous store width" := by
          dsimp only [writeMemContig512]
          split <;> first | exact absurd rfl h16 | exact absurd rfl h32 | exact absurd rfl h64 | rfl
        rw [hne m₁, hne m₂]; trivial

private theorem evexWriteMaskedMem_sameMemPost {s : State} {m₂ : Memory} {nBytes : Nat}
    {elem : SseElemSize} {mask : EvexMask} {reqAl : Bool} {alignMask : BitVec 64}
    {addr : MemAddr} {val : BitVec 512} {insnLen : Nat} (hp : SameMemPerms s.mem m₂) :
    (match evexWriteMaskedMem nBytes elem mask reqAl alignMask addr val insnLen s,
           evexWriteMaskedMem nBytes elem mask reqAl alignMask addr val insnLen (s.setMem m₂) with
     | .error _, .error _ => True
     | .ok m₁', .ok m₂' => SameMemPost s.mem m₂ m₁' m₂'
     | _, _ => False) := by
  dsimp only [evexWriteMaskedMem]
  simp only [setMem_evalAddr, setMem_mem, setMem_readKMask]
  by_cases ha : (reqAl && (evalAddr s addr insnLen &&& alignMask) != 0#64) = true
  · simp [ha]
  · have haF := Bool.eq_false_iff.mpr ha
    simp only [haF, Bool.false_eq_true, ↓reduceIte]
    by_cases hk0 : (mask.mask == .k0) = true
    · simp only [hk0, ↓reduceIte]; exact writeMemContig512_sameMemPost_gen hp
    · have hk0F := Bool.eq_false_iff.mpr hk0
      simp only [hk0F, Bool.false_eq_true, ↓reduceIte]
      have hgo : ∀ (k i : Nat) (ma mb : Memory),
          nBytes / elem.bytes - i = k →
          SameMemPerms ma mb →
          (match evexWriteMaskedMem.go elem val (evalAddr s addr insnLen) (nBytes / elem.bytes)
              elem.bits (s.readKMask mask.mask) i ma,
                 evexWriteMaskedMem.go elem val (evalAddr s addr insnLen) (nBytes / elem.bytes)
              elem.bits (s.readKMask mask.mask) i mb with
           | .error _, .error _ => True
           | .ok ma', .ok mb' => SameMemPost ma mb ma' mb'
           | _, _ => False) := by
        intro k
        induction k with
        | zero =>
          intro i ma mb hk _
          have hge : ¬ (i < nBytes / elem.bytes) := by omega
          rw [evexWriteMaskedMem.go.eq_def elem val (evalAddr s addr insnLen) (nBytes / elem.bytes)
                elem.bits (s.readKMask mask.mask) i ma,
              evexWriteMaskedMem.go.eq_def elem val (evalAddr s addr insnLen) (nBytes / elem.bytes)
                elem.bits (s.readKMask mask.mask) i mb]
          simp only [hge, ↓reduceDIte]
          exact sameMemPost_refl ma mb
        | succ k ih =>
          intro i ma mb hk hp'
          have hlt : i < nBytes / elem.bytes := by omega
          rw [evexWriteMaskedMem.go.eq_def elem val (evalAddr s addr insnLen) (nBytes / elem.bytes)
                elem.bits (s.readKMask mask.mask) i ma,
              evexWriteMaskedMem.go.eq_def elem val (evalAddr s addr insnLen) (nBytes / elem.bytes)
                elem.bits (s.readKMask mask.mask) i mb]
          simp only [hlt, ↓reduceDIte]
          by_cases hm : (s.readKMask mask.mask).getLsbD i = true
          · simp only [hm, ↓reduceIte]
            have hstep := writeOpSize_sameMemPost_gen (m₁ := ma) (m₂ := mb) (sz := elem.toOpSize)
              (ea := evalAddr s addr insnLen + BitVec.ofNat 64 (i * elem.bytes))
              (v := (zmmLane val elem.bits i).zeroExtend 64) hp'
            cases hw1 : writeOpSize ma elem.toOpSize
                (evalAddr s addr insnLen + BitVec.ofNat 64 (i * elem.bytes))
                ((zmmLane val elem.bits i).zeroExtend 64) with
            | none =>
              cases hw2 : writeOpSize mb elem.toOpSize
                  (evalAddr s addr insnLen + BitVec.ofNat 64 (i * elem.bytes))
                  ((zmmLane val elem.bits i).zeroExtend 64) with
              | none => trivial
              | some _ => simp only [hw1, hw2] at hstep
            | some ma1 =>
              cases hw2 : writeOpSize mb elem.toOpSize
                  (evalAddr s addr insnLen + BitVec.ofNat 64 (i * elem.bytes))
                  ((zmmLane val elem.bits i).zeroExtend 64) with
              | none => simp only [hw1, hw2] at hstep
              | some mb1 =>
                simp only [hw1, hw2] at hstep
                dsimp only
                have hrec := ih (i + 1) ma1 mb1 (by omega) (hstep.2.2.2 hp')
                cases h1 : evexWriteMaskedMem.go elem val (evalAddr s addr insnLen)
                    (nBytes / elem.bytes) elem.bits (s.readKMask mask.mask) (i + 1) ma1 with
                | error _ =>
                  cases h2 : evexWriteMaskedMem.go elem val (evalAddr s addr insnLen)
                      (nBytes / elem.bytes) elem.bits (s.readKMask mask.mask) (i + 1) mb1 with
                  | error _ => trivial
                  | ok _ => simp only [h1, h2] at hrec
                | ok ma' =>
                  cases h2 : evexWriteMaskedMem.go elem val (evalAddr s addr insnLen)
                      (nBytes / elem.bytes) elem.bits (s.readKMask mask.mask) (i + 1) mb1 with
                  | error _ => simp only [h1, h2] at hrec
                  | ok mb' => simp only [h1, h2] at hrec; exact sameMemPost_trans hstep hrec
          · have hmF := Bool.eq_false_iff.mpr hm
            simp only [hmF, Bool.false_eq_true, ↓reduceIte]
            exact ih (i + 1) ma mb (by omega) hp'
      exact hgo (nBytes / elem.bytes) 0 s.mem m₂ (Nat.sub_zero _) hp

private theorem evexCompressExpand_writeDense_sameMemPost (sz : SseElemSize) (va : BitVec 64)
    (dense : BitVec 512) (cnt : Nat) :
    ∀ (rem k : Nat) (ma mb : Memory),
      cnt - k = rem →
      SameMemPerms ma mb →
      SameMemPost ma mb
        (evalEvexCompressExpand.writeDense sz sz.bits cnt dense va k ma)
        (evalEvexCompressExpand.writeDense sz sz.bits cnt dense va k mb) := by
  intro rem
  induction rem with
  | zero =>
    intro k ma mb hk _
    have hge : ¬ (k < cnt) := by omega
    rw [evalEvexCompressExpand.writeDense.eq_def sz sz.bits cnt dense va k ma,
        evalEvexCompressExpand.writeDense.eq_def sz sz.bits cnt dense va k mb]
    simp only [hge, ↓reduceDIte]
    exact sameMemPost_refl ma mb
  | succ rem ih =>
    intro k ma mb hk hp'
    have hlt : k < cnt := by omega
    rw [evalEvexCompressExpand.writeDense.eq_def sz sz.bits cnt dense va k ma,
        evalEvexCompressExpand.writeDense.eq_def sz sz.bits cnt dense va k mb]
    simp only [hlt, ↓reduceDIte]
    have hstep := writeOpSize_sameMemPost_gen (m₁ := ma) (m₂ := mb) (sz := sz.toOpSize)
      (ea := va + BitVec.ofNat 64 (k * sz.bytes))
      (v := (zmmLane dense sz.bits k).zeroExtend 64) hp'
    cases hw1 : writeOpSize ma sz.toOpSize (va + BitVec.ofNat 64 (k * sz.bytes))
        ((zmmLane dense sz.bits k).zeroExtend 64) with
    | none =>
      cases hw2 : writeOpSize mb sz.toOpSize (va + BitVec.ofNat 64 (k * sz.bytes))
          ((zmmLane dense sz.bits k).zeroExtend 64) with
      | none => exact sameMemPost_refl ma mb
      | some _ => simp only [hw1, hw2] at hstep
    | some ma1 =>
      cases hw2 : writeOpSize mb sz.toOpSize (va + BitVec.ofNat 64 (k * sz.bytes))
          ((zmmLane dense sz.bits k).zeroExtend 64) with
      | none => simp only [hw1, hw2] at hstep
      | some mb1 =>
        simp only [hw1, hw2] at hstep
        exact sameMemPost_trans hstep (ih (k + 1) ma1 mb1 (by omega) (hstep.2.2.2 hp'))

private theorem not_inWriteFootprint_evexFullReadEff (s : State) (insnLen : Nat) (w : VecWidth)
    (elem : SseElemSize) (mask : EvexMask) (fs reqAl : Bool) (src : ZmmRm) (a : BitVec 64) :
    ¬ InWriteFootprint (evexFullReadEff s insnLen w elem mask fs reqAl src) a := by
  cases src with
  | reg _ => rintro ⟨_, _, hm, _⟩; cases hm
  | mem addr =>
    dsimp only [evexFullReadEff]
    split
    · rintro ⟨_, _, hm, _⟩; cases hm
    · split
      · split
        · rintro ⟨_, _, hm, _⟩; simp at hm
        · dsimp only [memReadEff]; split <;> (rintro ⟨_, _, hm, _⟩; simp at hm)
      · split
        · dsimp only [memReadEff]; split <;> (rintro ⟨_, _, hm, _⟩; simp at hm)
        · split; · rintro ⟨_, _, hm, _⟩; simp at hm
          have hgo : ∀ (k i : Nat), w.bytes / elem.bytes - i = k →
              ¬ InWriteFootprint
                (evexFullReadEff.go s elem (evalAddr s addr insnLen) (w.bytes / elem.bytes)
                  (s.readKMask mask.mask) i) a := by
            intro k; induction k with
            | zero =>
              intro i hk; have hge : ¬ (i < w.bytes / elem.bytes) := by omega
              rw [evexFullReadEff.go.eq_def]; simp only [hge, ↓reduceDIte]
              rintro ⟨_, _, hm, _⟩; cases hm
            | succ k ih =>
              intro i hk; have hlt : i < w.bytes / elem.bytes := by omega
              rw [evexFullReadEff.go.eq_def]; simp only [hlt, ↓reduceDIte]
              split
              · split
                · rintro ⟨ea, n, hm, hsp⟩
                  rcases List.mem_cons.mp hm with heq | htail
                  · cases heq
                  · exact ih (i + 1) (by omega) ⟨ea, n, htail, hsp⟩
                · rintro ⟨_, _, hm, _⟩; cases hm
              · exact ih (i + 1) (by omega)
          exact hgo (w.bytes / elem.bytes) 0 (Nat.sub_zero _)

private theorem not_inWriteFootprint_ite_evexFullReadEff (c : Bool) (s : State) (insnLen : Nat)
    (w : VecWidth) (elem : SseElemSize) (mask : EvexMask) (fs reqAl : Bool) (src : ZmmRm)
    (a : BitVec 64) :
    ¬ InWriteFootprint (if c then evexFullReadEff s insnLen w elem mask fs reqAl src else []) a := by
  cases c
  · rintro ⟨_, _, hm, _⟩; cases hm
  · exact not_inWriteFootprint_evexFullReadEff s insnLen w elem mask fs reqAl src a

private theorem not_inWriteFootprint_evexPartialReadEff (s : State) (insnLen nBytes : Nat)
    (srcElem : SseElemSize) (mask : EvexMask) (fs : Bool) (src : ZmmRm) (a : BitVec 64) :
    ¬ InWriteFootprint (evexPartialReadEff s insnLen nBytes srcElem mask fs src) a := by
  cases src with
  | reg _ => rintro ⟨_, _, hm, _⟩; cases hm
  | mem addr =>
    dsimp only [evexPartialReadEff]
    split
    · dsimp only [memReadEff]; split <;> (rintro ⟨_, _, hm, _⟩; simp at hm)
    · split; · rintro ⟨_, _, hm, _⟩; simp at hm
      have hgo : ∀ (k i : Nat), nBytes / srcElem.bytes - i = k →
          ¬ InWriteFootprint
            (evexPartialReadEff.go s srcElem (evalAddr s addr insnLen) (nBytes / srcElem.bytes)
              (s.readKMask mask.mask) i) a := by
        intro k; induction k with
        | zero =>
          intro i hk; have hge : ¬ (i < nBytes / srcElem.bytes) := by omega
          rw [evexPartialReadEff.go.eq_def]; simp only [hge, ↓reduceDIte]
          rintro ⟨_, _, hm, _⟩; cases hm
        | succ k ih =>
          intro i hk; have hlt : i < nBytes / srcElem.bytes := by omega
          rw [evexPartialReadEff.go.eq_def]; simp only [hlt, ↓reduceDIte]
          split
          · split
            · rintro ⟨ea, n, hm, hsp⟩
              rcases List.mem_cons.mp hm with heq | htail
              · cases heq
              · exact ih (i + 1) (by omega) ⟨ea, n, htail, hsp⟩
            · rintro ⟨_, _, hm, _⟩; cases hm
          · exact ih (i + 1) (by omega)
      exact hgo (nBytes / srcElem.bytes) 0 (Nat.sub_zero _)

private theorem not_inWriteFootprint_ite_evexPartialReadEff (c : Bool) (s : State)
    (insnLen nBytes : Nat) (srcElem : SseElemSize) (mask : EvexMask) (fs : Bool) (src : ZmmRm)
    (a : BitVec 64) :
    ¬ InWriteFootprint (if c then evexPartialReadEff s insnLen nBytes srcElem mask fs src else []) a := by
  cases c
  · rintro ⟨_, _, hm, _⟩; cases hm
  · exact not_inWriteFootprint_evexPartialReadEff s insnLen nBytes srcElem mask fs src a

private theorem not_inWriteFootprint_evexBroadcastReadEff (s : State)
    (insnLen totalBytes chunkBytes : Nat) (elem : SseElemSize) (mask : EvexMask) (src : ZmmRm)
    (a : BitVec 64) :
    ¬ InWriteFootprint (evexBroadcastReadEff s insnLen totalBytes chunkBytes elem mask src) a := by
  cases src with
  | reg _ => rintro ⟨_, _, hm, _⟩; cases hm
  | mem addr =>
    dsimp only [evexBroadcastReadEff]
    split
    · dsimp only [memReadEff]; split
      · rintro ⟨_, _, hm, _⟩; simp at hm
      · rintro ⟨_, _, hm, _⟩; cases hm
    · split; · rintro ⟨_, _, hm, _⟩; simp at hm
      have hgo : ∀ (k i : Nat), chunkBytes / elem.bytes - i = k →
          ¬ InWriteFootprint
            (evexBroadcastReadEff.go s elem (evalAddr s addr insnLen) (chunkBytes / elem.bytes)
              (totalBytes / chunkBytes) (s.readKMask mask.mask) i) a := by
        intro k
        induction k with
        | zero =>
          intro i hk
          have hge : ¬ (i < chunkBytes / elem.bytes) := by omega
          rw [evexBroadcastReadEff.go.eq_def]; simp only [hge, ↓reduceDIte]
          rintro ⟨_, _, hm, _⟩; cases hm
        | succ k ih =>
          intro i hk
          have hlt : i < chunkBytes / elem.bytes := by omega
          rw [evexBroadcastReadEff.go.eq_def]; simp only [hlt, ↓reduceDIte]
          split
          · split
            · rintro ⟨ea, n, hm, hsp⟩
              rcases List.mem_cons.mp hm with heq | htail
              · cases heq
              · exact ih (i + 1) (by omega) ⟨ea, n, htail, hsp⟩
            · rintro ⟨_, _, hm, _⟩; cases hm
          · exact ih (i + 1) (by omega)
      exact hgo (chunkBytes / elem.bytes) 0 (Nat.sub_zero _)

private theorem not_inWriteFootprint_ite_evexBroadcastReadEff (c : Bool) (s : State)
    (insnLen totalBytes chunkBytes : Nat) (elem : SseElemSize) (mask : EvexMask) (src : ZmmRm)
    (a : BitVec 64) :
    ¬ InWriteFootprint (if c then evexBroadcastReadEff s insnLen totalBytes chunkBytes elem mask src else []) a := by
  cases c
  · rintro ⟨_, _, hm, _⟩; cases hm
  · exact not_inWriteFootprint_evexBroadcastReadEff s insnLen totalBytes chunkBytes elem mask src a

private theorem writeRmOperand_sameMemPost_gen {s₁ s₂ : State} {sz : OpSize} {rm : RmOperand}
    {v : BitVec 64} {insnLen : Nat} (hnm : SameNonMem s₁ s₂)
    (hp : ∀ a, s₁.mem.perm a = s₂.mem.perm a) :
    (match writeRmOperand s₁ sz rm v insnLen, writeRmOperand s₂ sz rm v insnLen with
     | .error _, .error _ => True
     | .ok s₁', .ok s₂' =>
       SameNonMem s₁' s₂' ∧ (∀ a, s₁'.mem.perm a = s₂'.mem.perm a) ∧
       SameMemPost s₁.mem s₂.mem s₁'.mem s₂'.mem
     | _, _ => False) := by
  have hs2 := eq_setMem_of_sameNonMem hnm
  generalize hm2 : s₂.mem = m₂ at hs2 hp
  subst hs2
  cases rm with
  | reg r =>
    exact ⟨sameNonMem_writeRegSize_self_setMem s₁ m₂ sz r v, fun a => by simp [hp],
      by simpa [writeRegSize_mem] using sameMemPost_refl s₁.mem m₂⟩
  | reg8 r =>
    exact ⟨⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩, fun a => by simp [hp],
      sameMemPost_refl s₁.mem m₂⟩
  | mem addr =>
    simp only [writeRmOperand, setMem_mem]
    have hea : evalAddr (s₁.setMem m₂) addr insnLen = evalAddr s₁ addr insnLen := rfl
    rw [hea]
    dsimp only [writeOpSize]
    have hcw : s₁.mem.canWrite (evalAddr s₁ addr insnLen) sz.bytes =
        m₂.canWrite (evalAddr s₁ addr insnLen) sz.bytes := by
      simp only [AsmCore.Mem.canWrite]; exact allPerm_eq_of_perm_eq hp _ _ _
    rw [hcw]
    cases m₂.canWrite (evalAddr s₁ addr insnLen) sz.bytes with
    | false => trivial
    | true =>
      simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte]
      refine ⟨sameNonMem_setMem _ _ _, fun a => ?_, ?_⟩
      · cases sz with
        | B8 => simp [write8_perm, hp]
        | W16 => simp [write16_perm, hp]
        | D32 => simp [write32_perm, hp]
        | Q64 => simp [write64_perm, hp]
      · cases sz with
        | B8 => exact write8_sameMemPost _ _ _ _
        | W16 => exact write16_sameMemPost _ _ _ _
        | D32 => exact write32_sameMemPost _ _ _ _
        | Q64 => exact write64_sameMemPost _ _ _ _

private theorem writeOpSize_eq_ite (m : Memory) (sz : OpSize) (ea v : BitVec 64) :
    writeOpSize m sz ea v =
      if m.canWrite ea sz.bytes then
        some (match sz with
          | .B8 => m.write8 ea (v.truncate 8)
          | .W16 => m.write16 ea (v.truncate 16)
          | .D32 => m.write32 ea (v.truncate 32)
          | .Q64 => m.write64 ea v)
      else none := by
  dsimp only [writeOpSize]; cases m.canWrite ea sz.bytes <;> rfl

private theorem writeOpSize_body_sameMemPost (m₁ m₂ : Memory) (sz : OpSize) (ea v : BitVec 64) :
    SameMemPost m₁ m₂
      (match sz with
        | .B8 => m₁.write8 ea (v.truncate 8)
        | .W16 => m₁.write16 ea (v.truncate 16)
        | .D32 => m₁.write32 ea (v.truncate 32)
        | .Q64 => m₁.write64 ea v)
      (match sz with
        | .B8 => m₂.write8 ea (v.truncate 8)
        | .W16 => m₂.write16 ea (v.truncate 16)
        | .D32 => m₂.write32 ea (v.truncate 32)
        | .Q64 => m₂.write64 ea v) := by
  cases sz
  · exact write8_sameMemPost _ _ _ _
  · exact write16_sameMemPost _ _ _ _
  · exact write32_sameMemPost _ _ _ _
  · exact write64_sameMemPost _ _ _ _

local macro "close_swb_op" hp:ident "," m2:ident "," ea:term "," sz:term : tactic =>
  `(tactic| (
    simp only [writeOpSize_eq_ite, setMem_mem, setMem_rflags, setMem_rip, setMem_regs, setMem_xmms,
      setMem_mxcsr, setMem_readReg64, setMem_readReg32, setMem_readReg16, setMem_readReg8,
      setMem_readRegSize, setMem_readXmm, setMem_evalAddr, setMem_readShiftCount,
      canWrite_eq_of_samePerms $hp]
    by_cases hcw : ($m2).canWrite $ea ($sz).bytes = true
    · simp only [hcw, ↓reduceIte, evalResult_pure_mem, setRip_mem, setRFlags_mem, writeReg64_mem, setMem_mem]
      exact writeOpSize_body_sameMemPost _ _ $sz _ _
    · have hcwF : ($m2).canWrite $ea ($sz).bytes = false := Bool.eq_false_iff.mpr hcw
      simp only [hcwF, Bool.false_eq_true, ↓reduceIte]
      exact sameMemPost_refl _ _))

local macro "close_swb_rm" hp:ident "," st:ident "," m2:ident "," rm:term "," sz:term "," ilen:ident : tactic =>
  `(tactic| (
    try simp only [setMem_mem, setMem_rflags, setMem_rip, setMem_regs, setMem_xmms,
      setMem_mxcsr, setMem_readReg64, setMem_readReg32, setMem_readReg16, setMem_readReg8,
      setMem_readRegSize, setMem_readXmm, setMem_evalAddr, setMem_readShiftCount]
    cases $rm:term with
    | reg _ =>
      simp only [writeRmOperand, evalResult_pure_mem, setRip_mem, setRFlags_mem, writeRegSize_mem, setMem_mem]
      exact sameMemPost_refl _ _
    | reg8 _ =>
      simp only [writeRmOperand, evalResult_pure_mem, setRip_mem, setRFlags_mem, writeReg8_mem, setMem_mem]
      exact sameMemPost_refl _ _
    | mem addr =>
      simp only [writeRmOperand_mem_eq_ite, setMem_mem, setMem_evalAddr, canWrite_eq_of_samePerms $hp]
      by_cases hcw : ($m2).canWrite (evalAddr $st addr $ilen) ($sz).bytes = true
      · simp only [hcw, ↓reduceIte, evalResult_pure_mem, setRip_mem, setRFlags_mem, setMem_mem]
        first
          | exact sameMemPost_refl _ _
          | exact writeOpSize_body_sameMemPost _ _ $sz _ _
      · have hcwF : ($m2).canWrite (evalAddr $st addr $ilen) ($sz).bytes = false := Bool.eq_false_iff.mpr hcw
        simp only [hcwF, Bool.false_eq_true, ↓reduceIte]
        exact sameMemPost_refl _ _))

local macro "close_swb_pair" hp:ident "," st:ident "," m2:ident "," ilen:ident "," sz:term "," rm1:term "," rm2:term "," v1:term "," v2:term : tactic =>
  `(tactic| (
    have hw1 := writeRmOperand_sameMemPost_gen (s₁ := $st) (s₂ := ($st).setMem $m2) (sz := $sz)
      (rm := $rm1) (v := $v1) (insnLen := $ilen) (sameNonMem_self_setMem _ _) ($hp).1
    cases h1a : writeRmOperand $st $sz $rm1 $v1 $ilen <;>
    cases h1b : writeRmOperand (($st).setMem $m2) $sz $rm1 $v1 $ilen <;>
    rw [h1a, h1b] at hw1
    · exact sameMemPost_refl _ _
    · exact False.elim hw1
    · exact False.elim hw1
    · rename_i s1a s1b
      dsimp only
      have hw2 := writeRmOperand_sameMemPost_gen (s₁ := s1a) (s₂ := s1b) (sz := $sz)
        (rm := $rm2) (v := $v2) (insnLen := $ilen) hw1.1 hw1.2.1
      cases h2a : writeRmOperand s1a $sz $rm2 $v2 $ilen <;>
      cases h2b : writeRmOperand s1b $sz $rm2 $v2 $ilen <;>
      rw [h2a, h2b] at hw2
      · exact sameMemPost_refl _ _
      · exact False.elim hw2
      · exact False.elim hw2
      · exact sameMemPost_trans hw1.2.2 hw2.2.2))

private theorem not_inWriteFootprint_memReadEff (s : State) (ea : BitVec 64) (n : Nat) (a : BitVec 64) :
    ¬ InWriteFootprint (memReadEff s ea n) a := by
  rintro ⟨_, _, hm, _⟩; dsimp only [memReadEff] at hm; split at hm <;> simp at hm

private theorem not_inWriteFootprint_rmReadEff (s : State) (insnLen n : Nat) (rm : RmOperand) (a : BitVec 64) :
    ¬ InWriteFootprint (rmReadEff s insnLen n rm) a := by
  cases rm with
  | reg _ | reg8 _ => rintro ⟨_, _, hm, _⟩; cases hm
  | mem _ => exact not_inWriteFootprint_memReadEff _ _ _ _

private theorem not_inWriteFootprint_opReadEff (s : State) (insnLen n : Nat) (op : Operand) (a : BitVec 64) :
    ¬ InWriteFootprint (opReadEff s insnLen n op) a := by
  cases op with
  | reg _ | reg8 _ | imm _ => rintro ⟨_, _, hm, _⟩; cases hm
  | mem _ => exact not_inWriteFootprint_memReadEff _ _ _ _

private theorem not_inWriteFootprint_xmmReadEff (s : State) (insnLen n : Nat) (al : Bool)
    (xr : XmmRm) (a : BitVec 64) :
    ¬ InWriteFootprint (xmmReadEff s insnLen n al xr) a := by
  cases xr with
  | xmm _ => rintro ⟨_, _, hm, _⟩; cases hm
  | mem addr =>
    rintro ⟨ea, m, hm, hsp⟩; dsimp only [xmmReadEff] at hm
    by_cases hmis : (al && (evalAddr s addr insnLen &&& 15#64) != 0#64) = true
    · simp [hmis] at hm
    · have hf : (al && (evalAddr s addr insnLen &&& 15#64) != 0#64) = false := Bool.eq_false_iff.mpr hmis
      simp only [hf, Bool.false_eq_true, ↓reduceIte] at hm
      exact not_inWriteFootprint_memReadEff _ _ _ _ ⟨ea, m, hm, hsp⟩

private theorem not_inWriteFootprint_append {l₁ l₂ : List Effect} {a : BitVec 64}
    (h1 : ¬ InWriteFootprint l₁ a) (h2 : ¬ InWriteFootprint l₂ a) :
    ¬ InWriteFootprint (l₁ ++ l₂) a := by
  rintro ⟨ea, n, hm, hsp⟩
  rcases List.mem_append.mp hm with h | h
  · exact h1 ⟨ea, n, h, hsp⟩
  · exact h2 ⟨ea, n, h, hsp⟩

private theorem evalAlu_read_mem (op : AluOp) (sz : OpSize) (dst : RmOperand)
    (src : Operand) (insnLen : Nat) (s : State) (m₂ : Memory)
    (hp : SameMemPerms s.mem m₂)
    (hread : ∀ a, InReadFootprint (instEffectsBase s (evalAlu op sz dst src insnLen s).state (.alu op sz dst src) insnLen) a →
      s.mem.read8 a = m₂.read8 a) :
    SameMemPost s.mem m₂ (evalAlu op sz dst src insnLen s).state.mem
      (evalAlu op sz dst src insnLen (s.setMem m₂)).state.mem := by
  cases hd1 : readRmOperand s sz dst insnLen with
  | error e₁ =>
    have hd2 := readRmOperand_error_samePerms hp hd1
    dsimp only [evalAlu]; simp only [hd1, hd2]; exact sameMemPost_refl _ _
  | ok va =>
    cases hs1 : readOperand s sz src insnLen with
    | error e₁ =>
      have hs2 := readOperand_error_samePerms hp hs1
      rcases readRmOperand_ok_samePerms hp hd1 with ⟨va', hd2⟩
      dsimp only [evalAlu]; simp only [hd1, hs1, hd2, hs2]; exact sameMemPost_refl _ _
    | ok vb =>
      rcases alu_operands_eq_of_agree hp hd1 hs1 hread with ⟨hd2, hs2⟩
      rw [evalAlu_ok_eq hd1 hs1, evalAlu_ok_eq hd2 hs2]
      simp only [setMem_rflags, setMem_rip]
      by_cases hwb : (evalAluOp op sz va vb s.rflags).2.2.2 = true
      · simp only [hwb, ↓reduceIte]
        close_swb_rm hp, s, m₂, dst, sz, insnLen
      · have hwbF := Bool.eq_false_iff.mpr hwb
        simp only [hwbF, Bool.false_eq_true, ↓reduceIte]
        exact sameMemPost_refl _ _

private theorem evalUnary_read_mem (op : UnaryOp) (sz : OpSize) (dst : RmOperand)
    (insnLen : Nat) (s : State) (m₂ : Memory) (hp : SameMemPerms s.mem m₂)
    (hread : ∀ a, InReadFootprint (rmRmwEff s insnLen sz.bytes dst) a → s.mem.read8 a = m₂.read8 a) :
    SameMemPost s.mem m₂ (evalUnary op sz dst insnLen s).state.mem
      (evalUnary op sz dst insnLen (s.setMem m₂)).state.mem := by
  have hd := readRmOperand_eq_of_agree (s := s) (m₂ := m₂) (sz := sz) (rm := dst) (insnLen := insnLen) hp
    (fun a ha => hread a ((inReadFootprint_rmRmwEff_iff _ _ _ _ _).mpr ha))
  dsimp only [evalUnary]; rw [← hd]
  cases readRmOperand s sz dst insnLen with
  | error _ => exact sameMemPost_refl _ _
  | ok _ => dsimp only; close_swb_rm hp, s, m₂, dst, sz, insnLen

private theorem writeRmOperand_sameMemPost_of_eq {s : State} {m₂ : Memory} {sz : OpSize}
    {rm : RmOperand} {v : BitVec 64} {insnLen : Nat} {r₁ r₂ : Except String State}
    (hp : SameMemPerms s.mem m₂)
    (h1 : writeRmOperand s sz rm v insnLen = r₁)
    (h2 : writeRmOperand (s.setMem m₂) sz rm v insnLen = r₂) :
    match r₁, r₂ with
    | .error _, .error _ => True
    | .ok s₁', .ok s₂' => SameMemPost s.mem m₂ s₁'.mem s₂'.mem
    | _, _ => False := by
  have hw := writeRmOperand_sameMemPost_gen (s₁ := s) (s₂ := s.setMem m₂) (sz := sz) (rm := rm)
    (v := v) (insnLen := insnLen) (sameNonMem_self_setMem _ _) hp.1
  rw [h1, h2] at hw
  cases r₁ <;> cases r₂
  · trivial
  · exact False.elim hw
  · exact False.elim hw
  · exact hw.2.2

local macro "close_swb_rm_fast" hp:ident "," st:ident "," m2:ident "," rm:term "," sz:term "," ilen:ident : tactic =>
  `(tactic| (
    cases h1 : writeRmOperand $st $sz $rm _ $ilen <;>
    cases h2 : writeRmOperand (($st).setMem $m2) $sz $rm _ $ilen
    · exact sameMemPost_refl _ _
    · exact False.elim (writeRmOperand_sameMemPost_of_eq $hp h1 h2)
    · exact False.elim (writeRmOperand_sameMemPost_of_eq $hp h1 h2)
    · exact writeRmOperand_sameMemPost_of_eq $hp h1 h2))

private theorem evalShift_read_mem (op : ShiftOp) (sz : OpSize) (dst : RmOperand)
    (cnt : ShiftCount) (insnLen : Nat) (s : State) (m₂ : Memory) (hp : SameMemPerms s.mem m₂)
    (hread : ∀ a, InReadFootprint (rmRmwEff s insnLen sz.bytes dst) a → s.mem.read8 a = m₂.read8 a) :
    SameMemPost s.mem m₂ (evalShift op sz dst cnt insnLen s).state.mem
      (evalShift op sz dst cnt insnLen (s.setMem m₂)).state.mem := by
  have hd := readRmOperand_eq_of_agree (s := s) (m₂ := m₂) (sz := sz) (rm := dst) (insnLen := insnLen) hp
    (fun a ha => hread a ((inReadFootprint_rmRmwEff_iff _ _ _ _ _).mpr ha))
  dsimp only [evalShift]; rw [← hd]
  cases readRmOperand s sz dst insnLen with
  | error _ => exact sameMemPost_refl _ _
  | ok _ =>
    simp only [setMem_readShiftCount, setMem_rflags, setMem_rip]
    by_cases h0 : ((readShiftCount s cnt &&& (if sz == .Q64 then 63 else 31)) == 0) = true
    · simp only [h0, ↓reduceIte]
      close_swb_rm_fast hp, s, m₂, dst, sz, insnLen
    · have h0F := Bool.eq_false_iff.mpr h0
      simp only [h0F, Bool.false_eq_true, ↓reduceIte]
      close_swb_rm_fast hp, s, m₂, dst, sz, insnLen

private theorem evalShldShrd_read_mem (isLeft : Bool) (sz : OpSize) (dst : RmOperand)
    (src : Reg64) (cnt : ShiftCount) (insnLen : Nat) (s : State) (m₂ : Memory)
    (hp : SameMemPerms s.mem m₂)
    (hread : ∀ a, InReadFootprint (rmRmwEff s insnLen sz.bytes dst) a → s.mem.read8 a = m₂.read8 a) :
    SameMemPost s.mem m₂ (evalShldShrd isLeft sz dst src cnt insnLen s).state.mem
      (evalShldShrd isLeft sz dst src cnt insnLen (s.setMem m₂)).state.mem := by
  have hd := readRmOperand_eq_of_agree (s := s) (m₂ := m₂) (sz := sz) (rm := dst) (insnLen := insnLen) hp
    (fun a ha => hread a ((inReadFootprint_rmRmwEff_iff _ _ _ _ _).mpr ha))
  dsimp only [evalShldShrd]; rw [← hd]
  cases readRmOperand s sz dst insnLen with
  | error _ => exact sameMemPost_refl _ _
  | ok va =>
    simp only [setMem_readShiftCount, setMem_readRegSize, setMem_rflags, setMem_rip]
    by_cases h0 : ((readShiftCount s cnt &&& (if sz == .Q64 then 63 else 31)) == 0) = true
    · simp only [h0, ↓reduceIte]
      close_swb_rm_fast hp, s, m₂, dst, sz, insnLen
    · have h0F := Bool.eq_false_iff.mpr h0
      simp only [h0F, Bool.false_eq_true, ↓reduceIte]
      by_cases hgt : (readShiftCount s cnt &&& (if sz == .Q64 then 63 else 31)) > sz.bits
      · simp only [hgt, ↓reduceIte]
        have hw := writeRmOperand_sameMemPost_gen (s₁ := s) (s₂ := s.setMem m₂) (sz := sz) (rm := dst)
          (v := va) (insnLen := insnLen) (sameNonMem_self_setMem _ _) hp.1
        cases h1 : writeRmOperand s sz dst va insnLen <;>
        cases h2 : writeRmOperand (s.setMem m₂) sz dst va insnLen <;>
        rw [h1, h2] at hw
        · exact sameMemPost_refl _ _
        · exact False.elim hw
        · exact False.elim hw
        · cases dst with
          | reg _ => exact hw.2.2
          | reg8 _ | mem _ => exact sameMemPost_refl _ _
      · simp only [hgt, ↓reduceIte]
        close_swb_rm_fast hp, s, m₂, dst, sz, insnLen

private theorem writeOpSize_sameMemPost_eq {m₁ m₂ : Memory} {sz : OpSize} {ea v : BitVec 64}
    {o₁ o₂ : Option Memory} (hp : SameMemPerms m₁ m₂)
    (h1 : writeOpSize m₁ sz ea v = o₁) (h2 : writeOpSize m₂ sz ea v = o₂) :
    match o₁, o₂ with
    | none, none => True
    | some m₁', some m₂' => SameMemPost m₁ m₂ m₁' m₂'
    | _, _ => False := by
  have h := writeOpSize_sameMemPost_gen (sz := sz) (ea := ea) (v := v) hp
  rw [h1, h2] at h
  cases o₁ <;> cases o₂ <;> exact h

private theorem evalBitTest_read_mem (op : BitTestOp) (sz : OpSize) (dst : RmOperand)
    (bit : Operand) (insnLen : Nat) (s : State) (m₂ : Memory) (hp : SameMemPerms s.mem m₂)
    (hread : ∀ a, InReadFootprint (instEffectsBase s (evalBitTest op sz dst bit insnLen s).state (.bitTest op sz dst bit) insnLen) a →
      s.mem.read8 a = m₂.read8 a) :
    SameMemPost s.mem m₂ (evalBitTest op sz dst bit insnLen s).state.mem
      (evalBitTest op sz dst bit insnLen (s.setMem m₂)).state.mem := by
  cases dst with
  | reg r =>
    have hno : ∀ st : State, (evalBitTest op sz (.reg r) bit insnLen st).state.mem = st.mem := by
      intro st; dsimp only [evalBitTest]
      cases readOperand st sz bit insnLen with
      | error _ => rfl
      | ok _ => dsimp only; split <;> simp [writeRegSize_mem]
    rw [hno s, hno (s.setMem m₂)]; exact sameMemPost_refl _ _
  | reg8 r =>
    have hno : ∀ st : State, (evalBitTest op sz (.reg8 r) bit insnLen st).state.mem = st.mem := by
      intro st; dsimp only [evalBitTest]
      cases readOperand st .B8 bit insnLen with
      | error _ => rfl
      | ok _ => dsimp only; split <;> rfl
    rw [hno s, hno (s.setMem m₂)]; exact sameMemPost_refl _ _
  | mem addr =>
    have hro := bitTest_mem_readOpSize_eq hp hread
    rw [evalBitTest_mem_eq, evalBitTest_mem_eq, bitTestMemAddr_setMem, bitTestBitIdx_setMem]
    simp only [setMem_mem, setMem_rflags, setMem_rip]
    rw [← hro]
    cases readOpSize s.mem sz (bitTestMemAddr s sz addr bit insnLen) with
    | none => exact sameMemPost_refl _ _
    | some _ =>
      dsimp only
      cases hbt : (op == .bt)
      · simp only [Bool.false_eq_true, ↓reduceIte]
        cases hw1 : writeOpSize s.mem sz _ _ with
        | none =>
          cases hw2 : writeOpSize m₂ sz _ _ with
          | none => exact sameMemPost_refl _ _
          | some _ => exact False.elim (writeOpSize_sameMemPost_eq hp hw1 hw2)
        | some _ =>
          cases hw2 : writeOpSize m₂ sz _ _ with
          | none => exact False.elim (writeOpSize_sameMemPost_eq hp hw1 hw2)
          | some _ => exact writeOpSize_sameMemPost_eq hp hw1 hw2
      · simp only [↓reduceIte]; exact sameMemPost_refl _ _

private theorem evalCmpxchg_ok_mem_eq {sz : OpSize} {dst src : RmOperand} {insnLen : Nat} {s : State}
    {dstVal srcVal : BitVec 64}
    (hd : readRmOperand s sz dst insnLen = .ok dstVal)
    (hs : readRmOperand s sz src insnLen = .ok srcVal) :
    (evalCmpxchg sz dst src insnLen s).state.mem =
      if (computeSub sz (s.readRegSize sz .rax) dstVal false s.rflags.df).2.zf then
        match writeRmOperand s sz dst srcVal insnLen with
        | .error _ => s.mem
        | .ok s'   => s'.mem
      else s.mem := by
  dsimp only [evalCmpxchg]; simp only [hd, hs]
  cases (computeSub sz (s.readRegSize sz .rax) dstVal false s.rflags.df).2.zf
  · simp only [Bool.false_eq_true, ↓reduceIte]
    cases dst with
    | reg _ | reg8 _ =>
      simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte, setRip_mem, setRFlags_mem, writeRegSize_mem]
    | mem addr =>
      dsimp only []
      split
      · rfl
      · simp only [setRip_mem, setRFlags_mem, writeRegSize_mem]
  · simp only [↓reduceIte]
    cases writeRmOperand s sz dst srcVal insnLen <;> rfl

private theorem evalCmpxchg_ok_read_mem (sz : OpSize) (dst src : RmOperand)
    (insnLen : Nat) (s : State) (m₂ : Memory) (hp : SameMemPerms s.mem m₂)
    (vd vs : BitVec 64)
    (hd1 : readRmOperand s sz dst insnLen = .ok vd)
    (hs1 : readRmOperand s sz src insnLen = .ok vs)
    (hd2 : readRmOperand (s.setMem m₂) sz dst insnLen = .ok vd)
    (hs2 : readRmOperand (s.setMem m₂) sz src insnLen = .ok vs) :
    SameMemPost s.mem m₂ (evalCmpxchg sz dst src insnLen s).state.mem
      (evalCmpxchg sz dst src insnLen (s.setMem m₂)).state.mem := by
  rw [evalCmpxchg_ok_mem_eq hd1 hs1, evalCmpxchg_ok_mem_eq hd2 hs2]
  simp only [setMem_readRegSize, setMem_rflags, setMem_mem]
  cases (computeSub sz (s.readRegSize sz .rax) vd false s.rflags.df).2.zf
  · exact sameMemPost_refl _ _
  · simp only [↓reduceIte]
    close_swb_rm_fast hp, s, m₂, dst, sz, insnLen

private theorem evalCmpxchg_read_mem (sz : OpSize) (dst src : RmOperand)
    (insnLen : Nat) (s : State) (m₂ : Memory) (hp : SameMemPerms s.mem m₂)
    (hread : ∀ a, InReadFootprint (instEffectsBase s (evalCmpxchg sz dst src insnLen s).state (.cmpxchg sz dst src) insnLen) a →
      s.mem.read8 a = m₂.read8 a) :
    SameMemPost s.mem m₂ (evalCmpxchg sz dst src insnLen s).state.mem
      (evalCmpxchg sz dst src insnLen (s.setMem m₂)).state.mem := by
  cases hd1 : readRmOperand s sz dst insnLen with
  | error _ =>
    have hd2 := readRmOperand_error_samePerms hp hd1
    dsimp only [evalCmpxchg]; rw [hd1, hd2]; exact sameMemPost_refl _ _
  | ok vd =>
    cases hs1 : readRmOperand s sz src insnLen with
    | error _ =>
      have hs2 := readRmOperand_error_samePerms hp hs1
      rcases readRmOperand_ok_samePerms hp hd1 with ⟨vd', hd2⟩
      dsimp only [evalCmpxchg]; rw [hd1, hs1, hd2, hs2]; exact sameMemPost_refl _ _
    | ok vs =>
      have hdstR : readRmOperand s sz dst insnLen = readRmOperand (s.setMem m₂) sz dst insnLen := by
        apply readRmOperand_eq_of_agree hp
        intro a ha; apply hread a
        have hrmw := (inReadFootprint_rmRmwEff_iff s insnLen sz.bytes dst a).mpr ha
        cases src with
        | reg _ | reg8 _ => dsimp only [instEffectsBase]; simpa using hrmw
        | mem srcAddr =>
          have hcr : s.mem.canRead (evalAddr s srcAddr insnLen) sz.bytes = true := readRmOperand_ok_canRead hs1 srcAddr rfl
          dsimp only [instEffectsBase]; simpa [hcr] using inReadFootprint_cons hrmw
      have hsrcR : readRmOperand s sz src insnLen = readRmOperand (s.setMem m₂) sz src insnLen := by
        apply readRmOperand_eq_of_agree hp
        intro a ha; apply hread a
        cases src with
        | reg _ | reg8 _ => simp [rmReadEff, InReadFootprint] at ha
        | mem srcAddr =>
          have hcr : s.mem.canRead (evalAddr s srcAddr insnLen) sz.bytes = true := readRmOperand_ok_canRead hs1 srcAddr rfl
          rcases ha with ⟨ea, n, hmem, hsp⟩
          simp only [rmReadEff, memReadEff, hcr, ↓reduceIte, List.mem_singleton, AsmCore.Effect.memRead.injEq] at hmem
          rcases hmem with ⟨rfl, rfl⟩
          exact ⟨_, _, by dsimp only [instEffectsBase]; simp [hcr], hsp⟩
      exact evalCmpxchg_ok_read_mem sz dst src insnLen s m₂ hp vd vs hd1 hs1
        (hdstR.symm.trans hd1) (hsrcR.symm.trans hs1)

private theorem evalXadd_read_mem (sz : OpSize) (dst src : RmOperand)
    (insnLen : Nat) (s : State) (m₂ : Memory) (hp : SameMemPerms s.mem m₂)
    (hread : ∀ a, InReadFootprint (instEffectsBase s (evalXadd sz dst src insnLen s).state (.xadd sz dst src) insnLen) a →
      s.mem.read8 a = m₂.read8 a) :
    SameMemPost s.mem m₂ (evalXadd sz dst src insnLen s).state.mem
      (evalXadd sz dst src insnLen (s.setMem m₂)).state.mem := by
  cases hd1 : readRmOperand s sz dst insnLen with
  | error _ =>
    have hd2 := readRmOperand_error_samePerms hp hd1
    dsimp only [evalXadd]; simp only [hd1, hd2]; exact sameMemPost_refl _ _
  | ok vd =>
    cases hs1 : readRmOperand s sz src insnLen with
    | error _ =>
      have hs2 := readRmOperand_error_samePerms hp hs1
      rcases readRmOperand_ok_samePerms hp hd1 with ⟨vd', hd2⟩
      dsimp only [evalXadd]; simp only [hd1, hs1, hd2, hs2]; exact sameMemPost_refl _ _
    | ok vs =>
      have hdstR : readRmOperand s sz dst insnLen = readRmOperand (s.setMem m₂) sz dst insnLen := by
        apply readRmOperand_eq_of_agree hp
        intro a ha; apply hread a
        cases dst with
        | reg _ | reg8 _ => simp [rmReadEff, InReadFootprint] at ha
        | mem a1 =>
          have hcr1 : s.mem.canRead (evalAddr s a1 insnLen) sz.bytes = true := readRmOperand_ok_canRead hd1 a1 rfl
          rcases ha with ⟨ea, n, hmem, hsp⟩
          simp only [rmReadEff, memReadEff, hcr1, ↓reduceIte, List.mem_singleton, AsmCore.Effect.memRead.injEq] at hmem
          rcases hmem with ⟨rfl, rfl⟩
          cases src with
          | reg _ | reg8 _ =>
            cases hcw1 : s.mem.canWrite (evalAddr s a1 insnLen) sz.bytes <;>
              exact ⟨_, _, by dsimp only [instEffectsBase]; simp [rmRmwEff, memRmwEff, hcr1, hcw1], hsp⟩
          | mem a2 =>
            have hcr2 : s.mem.canRead (evalAddr s a2 insnLen) sz.bytes = true := readRmOperand_ok_canRead hs1 a2 rfl
            exact ⟨_, _, by dsimp only [instEffectsBase]; simp [hcr1, hcr2], hsp⟩
      have hsrcR : readRmOperand s sz src insnLen = readRmOperand (s.setMem m₂) sz src insnLen := by
        apply readRmOperand_eq_of_agree hp
        intro a ha; apply hread a
        cases src with
        | reg _ | reg8 _ => simp [rmReadEff, InReadFootprint] at ha
        | mem a2 =>
          have hcr2 : s.mem.canRead (evalAddr s a2 insnLen) sz.bytes = true := readRmOperand_ok_canRead hs1 a2 rfl
          rcases ha with ⟨ea, n, hmem, hsp⟩
          simp only [rmReadEff, memReadEff, hcr2, ↓reduceIte, List.mem_singleton, AsmCore.Effect.memRead.injEq] at hmem
          rcases hmem with ⟨rfl, rfl⟩
          cases dst with
          | reg _ | reg8 _ =>
            cases hcw2 : s.mem.canWrite (evalAddr s a2 insnLen) sz.bytes <;>
              exact ⟨_, _, by dsimp only [instEffectsBase]; simp [rmRmwEff, memRmwEff, hcr2, hcw2], hsp⟩
          | mem a1 =>
            have hcr1 : s.mem.canRead (evalAddr s a1 insnLen) sz.bytes = true := readRmOperand_ok_canRead hd1 a1 rfl
            exact ⟨_, _, by dsimp only [instEffectsBase]; simp [hcr1, hcr2], hsp⟩
      rw [hd1] at hdstR; rw [hs1] at hsrcR
      dsimp only [evalXadd]
      simp only [hd1, hs1, ← hdstR, ← hsrcR, setMem_rflags, setMem_rip]
      cases dst with
      | mem a1 =>
        close_swb_pair hp, s, m₂, insnLen, sz, (RmOperand.mem a1), src, (computeAdd sz vd vs false s.rflags.df).1, vd
      | reg r1 =>
        cases src with
        | mem a2 =>
          close_swb_pair hp, s, m₂, insnLen, sz, (RmOperand.mem a2), (RmOperand.reg r1), vd, (computeAdd sz vd vs false s.rflags.df).1
        | reg _ | reg8 _ =>
          all_goals
            simp only [writeRmOperand, evalResult_pure_mem, setRip_mem, setRFlags_mem,
              writeRegSize_mem, writeReg8_mem, setMem_mem]
            exact sameMemPost_refl _ _
      | reg8 r1 =>
        cases src with
        | mem a2 =>
          close_swb_pair hp, s, m₂, insnLen, sz, (RmOperand.mem a2), (RmOperand.reg8 r1), vd, (computeAdd sz vd vs false s.rflags.df).1
        | reg _ | reg8 _ =>
          all_goals
            simp only [writeRmOperand, evalResult_pure_mem, setRip_mem, setRFlags_mem,
              writeRegSize_mem, writeReg8_mem, setMem_mem]
            exact sameMemPost_refl _ _

private theorem not_inWriteFootprint_ite_rmReadEff (c : Bool) (s : State) (insnLen n : Nat)
    (rm : RmOperand) (a : BitVec 64) :
    ¬ InWriteFootprint (if c then rmReadEff s insnLen n rm else []) a := by
  cases c
  · rintro ⟨_, _, hm, _⟩; cases hm
  · exact not_inWriteFootprint_rmReadEff s insnLen n rm a

private theorem not_inWriteFootprint_ite_memReadEff (c : Bool) (s : State) (ea : BitVec 64)
    (n : Nat) (a : BitVec 64) :
    ¬ InWriteFootprint (if c then memReadEff s ea n else []) a := by
  cases c
  · rintro ⟨_, _, hm, _⟩; cases hm
  · exact not_inWriteFootprint_memReadEff s ea n a

private theorem not_inWriteFootprint_ite_xmmReadEff (c : Bool) (s : State) (insnLen n : Nat)
    (al : Bool) (xr : XmmRm) (a : BitVec 64) :
    ¬ InWriteFootprint (if c then xmmReadEff s insnLen n al xr else []) a := by
  cases c
  · rintro ⟨_, _, hm, _⟩; cases hm
  · exact not_inWriteFootprint_xmmReadEff s insnLen n al xr a

private theorem not_inWriteFootprint_vecReadEff (s : State) (insnLen : Nat) (w : VexWidth)
    (al : Bool) (xr : XmmRm) (a : BitVec 64) :
    ¬ InWriteFootprint (vecReadEff s insnLen w al xr) a := by
  cases xr with
  | xmm _ => rintro ⟨_, _, hm, _⟩; cases hm
  | mem addr =>
    cases w <;> (
      simp only [vecReadEff, vexWidth_beq_w256_true, vexWidth_beq_w256_false, ↓reduceIte, Bool.false_eq_true]
      split
      · rintro ⟨_, _, hm, _⟩; cases hm
      · exact not_inWriteFootprint_memReadEff s _ _ a)

private theorem not_inWriteFootprint_ite_vecReadEff (c : Bool) (s : State) (insnLen : Nat)
    (w : VexWidth) (al : Bool) (xr : XmmRm) (a : BitVec 64) :
    ¬ InWriteFootprint (if c then vecReadEff s insnLen w al xr else []) a := by
  cases c
  · rintro ⟨_, _, hm, _⟩; cases hm
  · exact not_inWriteFootprint_vecReadEff s insnLen w al xr a

private theorem not_inWriteFootprint_vexMaskmovLoadEff (s : State) (insnLen : Nat) (w : VexWidth)
    (kind : VexMaskmovKind) (mask : XmmReg) (addr : MemAddr) (a : BitVec 64) :
    ¬ InWriteFootprint (vexMaskmovLoadEff s insnLen w kind mask addr) a := by
  dsimp only [vexMaskmovLoadEff]
  split; · rintro ⟨_, _, hm, _⟩; simp at hm
  have hgo : ∀ (k i : Nat),
      w.bytes / kind.elemBytes - i = k →
      ¬ InWriteFootprint
        (vexMaskmovLoadEff.go s (evalAddr s addr insnLen) (readVexReg w mask s)
          kind.elemBytes (kind.elemBytes * 8) (w.bytes / kind.elemBytes) i) a := by
    intro k
    induction k with
    | zero =>
      intro i hk
      have hge : ¬ (i < w.bytes / kind.elemBytes) := by omega
      rw [vexMaskmovLoadEff.go.eq_def]; simp only [hge, ↓reduceDIte]
      rintro ⟨_, _, hm, _⟩; cases hm
    | succ k ih =>
      intro i hk
      have hlt : i < w.bytes / kind.elemBytes := by omega
      rw [vexMaskmovLoadEff.go.eq_def]; simp only [hlt, ↓reduceDIte]
      split
      · split
        · rintro ⟨_, _, hm, hsp⟩
          rcases List.mem_cons.mp hm with h1 | h2
          · cases h1
          · exact ih (i + 1) (by omega) ⟨_, _, h2, hsp⟩
        · rintro ⟨_, _, hm, _⟩; cases hm
      · exact ih (i + 1) (by omega)
  exact hgo (w.bytes / kind.elemBytes) 0 (Nat.sub_zero _)

private theorem evalCmpxchg16b_body_sameMemPost (s : State) (m₂ : Memory) (ea : BitVec 64)
    (v₁ v₂ : BitVec 128) (hv : v₁ = v₂) (insnLen : Nat) :
    let nextRip := s.rip + BitVec.ofNat 64 insnLen
    let f (st : State) (mv : BitVec 128) : EvalResult AsmCore.LinuxOsState AsmCore.LinuxVmMeta :=
      let memLo := mv.extractLsb' 0 64
      let memHi := mv.extractLsb' 64 64
      if st.readReg64 .rax == memLo && st.readReg64 .rdx == memHi then
        let newVal : BitVec 128 := st.readReg64 .rcx ++ st.readReg64 .rbx
        let m' := st.mem.write128 ea newVal
        let flags := { st.rflags with zf := true }
        EvalResult.pure (((st.setMem m').setRFlags flags).setRip nextRip)
      else
        let flags := { st.rflags with zf := false }
        let s1 := (st.writeReg64 .rax memLo).writeReg64 .rdx memHi
        EvalResult.pure ((s1.setRFlags flags).setRip nextRip)
    SameMemPost s.mem m₂ (f s v₁).state.mem (f (s.setMem m₂) v₂).state.mem := by
  subst hv
  dsimp only
  simp only [setMem_readReg64, setMem_rflags, setMem_mem]
  by_cases heq : (s.readReg64 .rax == v₁.extractLsb' 0 64 &&
                  s.readReg64 .rdx == v₁.extractLsb' 64 64) = true
  · simp only [heq, ↓reduceIte, evalResult_pure_mem, setRip_mem, setRFlags_mem, setMem_mem, AsmCore.Mem.write128]
    exact sameMemPost_trans (write64_sameMemPost _ _ _ _) (write64_sameMemPost _ _ _ _)
  · have heqF := Bool.eq_false_iff.mpr heq
    simp only [heqF, Bool.false_eq_true, ↓reduceIte, evalResult_pure_mem, setRip_mem,
      setRFlags_mem, writeReg64_mem]
    exact sameMemPost_refl _ _

private theorem evalCmpxchg16b_read_mem (addr : MemAddr) (insnLen : Nat)
    (s : State) (m₂ : Memory) (hp : SameMemPerms s.mem m₂)
    (hread : ∀ a,
      let ea := evalAddr s addr insnLen
      InReadFootprint (if s.cpu.cmpxchg16b && (ea &&& 15#64) == 0#64 then memRmwEff s ea 16 else []) a →
      s.mem.read8 a = m₂.read8 a) :
    SameMemPost s.mem m₂ (evalCmpxchg16b addr insnLen s).state.mem
      (evalCmpxchg16b addr insnLen (s.setMem m₂)).state.mem := by
  dsimp only [evalCmpxchg16b]
  simp only [setMem_cpu, setMem_evalAddr, setMem_mem, setMem_readReg64, setMem_rflags, setMem_rip,
    canRead_eq_of_samePerms hp, canWrite_eq_of_samePerms hp]
  by_cases hc : s.cpu.cmpxchg16b = true
  · simp only [hc, Bool.not_true, Bool.false_eq_true, ↓reduceIte]
    by_cases ha : ((evalAddr s addr insnLen &&& 0xf#64) != 0#64) = true
    · simp only [ha, ↓reduceIte]; exact sameMemPost_refl _ _
    · have haF : ((evalAddr s addr insnLen &&& 0xf#64) != 0#64) = false := Bool.eq_false_iff.mpr ha
      have ha15 : ((evalAddr s addr insnLen &&& 15#64) == 0#64) = true := by
        cases h15 : ((evalAddr s addr insnLen &&& 15#64) == 0#64)
        · simp [bne, h15] at haF
        · rfl
      simp only [haF, Bool.false_eq_true, ↓reduceIte]
      by_cases hcr : m₂.canRead (evalAddr s addr insnLen) 16 = true
      · simp only [hcr, Bool.not_true, Bool.false_eq_true, ↓reduceIte]
        have hcr1 : s.mem.canRead (evalAddr s addr insnLen) 16 = true := by
          rw [canRead_eq_of_samePerms hp]; exact hcr
        by_cases hcw : m₂.canWrite (evalAddr s addr insnLen) 16 = true
        · simp only [hcw, Bool.not_true, Bool.false_eq_true, ↓reduceIte]
          have hcw1 : s.mem.canWrite (evalAddr s addr insnLen) 16 = true := by
            rw [canWrite_eq_of_samePerms hp]; exact hcw
          have h128 : s.mem.read128 (evalAddr s addr insnLen) = m₂.read128 (evalAddr s addr insnLen) :=
            read128_eq_of_agree (fun a hsp => hread a ⟨evalAddr s addr insnLen, 16, by
              simp [hc, ha15, memRmwEff, hcr1, hcw1], hsp⟩)
          exact evalCmpxchg16b_body_sameMemPost s m₂ (evalAddr s addr insnLen) _ _ h128 insnLen
        · have hcwF : m₂.canWrite (evalAddr s addr insnLen) 16 = false := Bool.eq_false_iff.mpr hcw
          simp only [hcwF, Bool.not_false, ↓reduceIte]; exact sameMemPost_refl _ _
      · have hcrF : m₂.canRead (evalAddr s addr insnLen) 16 = false := Bool.eq_false_iff.mpr hcr
        simp only [hcrF, Bool.not_false, ↓reduceIte]; exact sameMemPost_refl _ _
  · have hcF : s.cpu.cmpxchg16b = false := Bool.eq_false_iff.mpr hc
    simp only [hcF, Bool.not_false, ↓reduceIte]; exact sameMemPost_refl _ _

private theorem writeMem128_sameMemPost_of_eq {m₁ m₂ : Memory} {ea : BitVec 64} {v : BitVec 128}
    {r₁ r₂ : Except String Memory} (hp : SameMemPerms m₁ m₂)
    (h1 : writeMem128 m₁ ea v false = r₁) (h2 : writeMem128 m₂ ea v false = r₂) :
    match r₁, r₂ with
    | .error _, .error _ => True
    | .ok m₁', .ok m₂' => SameMemPost m₁ m₂ m₁' m₂'
    | _, _ => False := by
  have hwm := writeMem128_sameMemPost_gen (m₁ := m₁) (m₂ := m₂) (ea := ea) (v := v) (align16 := false) hp
  rw [h1, h2] at hwm
  cases r₁ <;> cases r₂ <;> exact hwm

private theorem readMem_mov (sz : OpSize) (dst : RmOperand) (src : Operand) (insnLen : Nat) (s : State) (m₂ : Memory) (hp : SameMemPerms s.mem m₂)
    (hread : ∀ a, InReadFootprint (instEffectsBase s (execInstPure (.mov sz dst src) insnLen s).state (.mov sz dst src) insnLen) a →
      s.mem.read8 a = m₂.read8 a) :
    SameMemPost s.mem m₂ (execInstPure (.mov sz dst src) insnLen s).state.mem
      (execInstPure (.mov sz dst src) insnLen (s.setMem m₂)).state.mem := by
  have hs := readOperand_eq_of_agree (s := s) (m₂ := m₂) (sz := sz) (op := src) (insnLen := insnLen) hp
    (fun a ha => by
      apply hread a; cases src with
      | reg _ | reg8 _ | imm _ => simp [opReadEff, InReadFootprint] at ha
      | mem srcAddr =>
        rcases ha with ⟨ea, n, hmem, hsp⟩
        cases hcr : s.mem.canRead (evalAddr s srcAddr insnLen) sz.bytes with
        | false => simp [opReadEff, memReadEff, hcr] at hmem
        | true =>
          simp only [opReadEff, memReadEff, hcr, ↓reduceIte, List.mem_singleton, AsmCore.Effect.memRead.injEq] at hmem
          rcases hmem with ⟨rfl, rfl⟩
          exact ⟨_, _, by dsimp only [instEffectsBase]; simp [hcr], hsp⟩)
  dsimp only [execInstPure, execInstWithSvc]; rw [← hs]
  cases readOperand s sz src insnLen with
  | error _ => exact sameMemPost_refl _ _
  | ok _ => dsimp only; close_swb_rm hp, s, m₂, dst, sz, insnLen

private theorem readMem_push (sz : OpSize) (src : Operand) (insnLen : Nat) (s : State) (m₂ : Memory) (hp : SameMemPerms s.mem m₂)
    (hread : ∀ a, InReadFootprint (instEffectsBase s (execInstPure (.push sz src) insnLen s).state (.push sz src) insnLen) a →
      s.mem.read8 a = m₂.read8 a) :
    SameMemPost s.mem m₂ (execInstPure (.push sz src) insnLen s).state.mem
      (execInstPure (.push sz src) insnLen (s.setMem m₂)).state.mem := by
  have hs := readOperand_eq_of_agree (s := s) (m₂ := m₂) (sz := sz) (op := src) (insnLen := insnLen) hp
    (fun a ha => by
      apply hread a; cases src with
      | reg _ | reg8 _ | imm _ => simp [opReadEff, InReadFootprint] at ha
      | mem srcAddr =>
        rcases ha with ⟨ea, n, hmem, hsp⟩
        cases hcr : s.mem.canRead (evalAddr s srcAddr insnLen) sz.bytes with
        | false => simp [opReadEff, memReadEff, hcr] at hmem
        | true =>
          simp only [opReadEff, memReadEff, hcr, ↓reduceIte, List.mem_singleton, AsmCore.Effect.memRead.injEq] at hmem
          rcases hmem with ⟨rfl, rfl⟩
          exact ⟨_, _, by dsimp only [instEffectsBase]; simp [hcr], hsp⟩)
  dsimp only [execInstPure, execInstWithSvc]; rw [← hs]
  cases readOperand s sz src insnLen with
  | error _ => exact sameMemPost_refl _ _
  | ok _ => dsimp only; close_swb_op hp, m₂, (s.readReg64 .rsp - BitVec.ofNat 64 sz.bytes), sz

private theorem readMem_pop (sz : OpSize) (dst : RmOperand) (insnLen : Nat) (s : State) (m₂ : Memory) (hp : SameMemPerms s.mem m₂)
    (hread : ∀ a, InReadFootprint (instEffectsBase s (execInstPure (.pop sz dst) insnLen s).state (.pop sz dst) insnLen) a →
      s.mem.read8 a = m₂.read8 a) :
    SameMemPost s.mem m₂ (execInstPure (.pop sz dst) insnLen s).state.mem
      (execInstPure (.pop sz dst) insnLen (s.setMem m₂)).state.mem := by
  have hr : readOpSize s.mem sz (s.readReg64 .rsp) = readOpSize m₂ sz (s.readReg64 .rsp) :=
    readOpSize_eq_of_agree hp (fun hcr a hsp =>
      hread a ⟨_, _, by dsimp only [instEffectsBase]; simp [hcr], hsp⟩)
  dsimp only [execInstPure, execInstWithSvc]; simp only [setMem_mem, setMem_readReg64]; rw [← hr]
  cases readOpSize s.mem sz (s.readReg64 .rsp) with
  | none => exact sameMemPost_refl _ _
  | some v =>
    dsimp only
    have hwr := writeRmOperand_sameMemPost_gen
      (s₁ := s.writeReg64 .rsp (s.readReg64 .rsp + BitVec.ofNat 64 sz.bytes))
      (s₂ := (s.setMem m₂).writeReg64 .rsp (s.readReg64 .rsp + BitVec.ofNat 64 sz.bytes))
      (sz := sz) (rm := dst) (v := v) (insnLen := insnLen)
      ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩ hp.1
    cases h1 : writeRmOperand (s.writeReg64 .rsp (s.readReg64 .rsp + BitVec.ofNat 64 sz.bytes)) sz dst v insnLen <;>
    cases h2 : writeRmOperand ((s.setMem m₂).writeReg64 .rsp (s.readReg64 .rsp + BitVec.ofNat 64 sz.bytes)) sz dst v insnLen <;>
    rw [h1, h2] at hwr
    · exact sameMemPost_refl _ _
    · exact False.elim hwr
    · exact False.elim hwr
    · exact hwr.2.2

private theorem readMem_callInd (target : RmOperand) (insnLen : Nat) (s : State) (m₂ : Memory) (hp : SameMemPerms s.mem m₂)
    (hread : ∀ a, InReadFootprint (instEffectsBase s (execInstPure (.callInd target) insnLen s).state (.callInd target) insnLen) a →
      s.mem.read8 a = m₂.read8 a) :
    SameMemPost s.mem m₂ (execInstPure (.callInd target) insnLen s).state.mem
      (execInstPure (.callInd target) insnLen (s.setMem m₂)).state.mem := by
  have ht := readRmOperand_eq_of_agree (s := s) (m₂ := m₂) (sz := .Q64) (rm := target) (insnLen := insnLen) hp
    (fun a ha => by
      apply hread a; cases target with
      | reg _ | reg8 _ => simp [rmReadEff, InReadFootprint] at ha
      | mem tAddr =>
        rcases ha with ⟨ea, n, hmem, hsp⟩
        cases hcr : s.mem.canRead (evalAddr s tAddr insnLen) 8 with
        | false => simp [rmReadEff, memReadEff, hcr] at hmem
        | true =>
          simp only [rmReadEff, memReadEff, hcr, ↓reduceIte, List.mem_singleton, AsmCore.Effect.memRead.injEq] at hmem
          rcases hmem with ⟨rfl, rfl⟩
          exact ⟨_, _, by dsimp only [instEffectsBase]; simp [hcr], hsp⟩)
  dsimp only [execInstPure, execInstWithSvc]; rw [← ht]
  cases readRmOperand s .Q64 target insnLen with
  | error _ => exact sameMemPost_refl _ _
  | ok _ => dsimp only; close_swb_op hp, m₂, (s.readReg64 .rsp - 8#64), OpSize.Q64

private theorem readMem_xchg (sz : OpSize) (dst : RmOperand) (src : RmOperand) (insnLen : Nat) (s : State) (m₂ : Memory) (hp : SameMemPerms s.mem m₂)
    (hread : ∀ a, InReadFootprint (instEffectsBase s (execInstPure (.xchg sz dst src) insnLen s).state (.xchg sz dst src) insnLen) a →
      s.mem.read8 a = m₂.read8 a) :
    SameMemPost s.mem m₂ (execInstPure (.xchg sz dst src) insnLen s).state.mem
      (execInstPure (.xchg sz dst src) insnLen (s.setMem m₂)).state.mem := by
  cases hd1 : readRmOperand s sz dst insnLen with
  | error _ =>
    have hd2 := readRmOperand_error_samePerms hp hd1
    dsimp only [execInstPure, execInstWithSvc]; simp only [hd1, hd2]; exact sameMemPost_refl _ _
  | ok vd =>
    cases hs1 : readRmOperand s sz src insnLen with
    | error _ =>
      have hs2 := readRmOperand_error_samePerms hp hs1
      rcases readRmOperand_ok_samePerms hp hd1 with ⟨vd', hd2⟩
      dsimp only [execInstPure, execInstWithSvc]; simp only [hd1, hs1, hd2, hs2]; exact sameMemPost_refl _ _
    | ok vs =>
      have hdstR : readRmOperand s sz dst insnLen = readRmOperand (s.setMem m₂) sz dst insnLen := by
        apply readRmOperand_eq_of_agree hp
        intro a ha; apply hread a
        cases dst with
        | reg _ | reg8 _ => simp [rmReadEff, InReadFootprint] at ha
        | mem a1 =>
          have hcr1 : s.mem.canRead (evalAddr s a1 insnLen) sz.bytes = true := readRmOperand_ok_canRead hd1 a1 rfl
          rcases ha with ⟨ea, n, hmem, hsp⟩
          simp only [rmReadEff, memReadEff, hcr1, ↓reduceIte, List.mem_singleton, AsmCore.Effect.memRead.injEq] at hmem
          rcases hmem with ⟨rfl, rfl⟩
          cases src with
          | reg _ | reg8 _ =>
            cases hcw1 : s.mem.canWrite (evalAddr s a1 insnLen) sz.bytes <;>
              exact ⟨_, _, by dsimp only [instEffectsBase]; simp [rmRmwEff, memRmwEff, hcr1, hcw1], hsp⟩
          | mem a2 =>
            have hcr2 : s.mem.canRead (evalAddr s a2 insnLen) sz.bytes = true := readRmOperand_ok_canRead hs1 a2 rfl
            exact ⟨_, _, by dsimp only [instEffectsBase]; simp [hcr1, hcr2], hsp⟩
      have hsrcR : readRmOperand s sz src insnLen = readRmOperand (s.setMem m₂) sz src insnLen := by
        apply readRmOperand_eq_of_agree hp
        intro a ha; apply hread a
        cases src with
        | reg _ | reg8 _ => simp [rmReadEff, InReadFootprint] at ha
        | mem a2 =>
          have hcr2 : s.mem.canRead (evalAddr s a2 insnLen) sz.bytes = true := readRmOperand_ok_canRead hs1 a2 rfl
          rcases ha with ⟨ea, n, hmem, hsp⟩
          simp only [rmReadEff, memReadEff, hcr2, ↓reduceIte, List.mem_singleton, AsmCore.Effect.memRead.injEq] at hmem
          rcases hmem with ⟨rfl, rfl⟩
          cases dst with
          | reg _ | reg8 _ =>
            cases hcw2 : s.mem.canWrite (evalAddr s a2 insnLen) sz.bytes <;>
              exact ⟨_, _, by dsimp only [instEffectsBase]; simp [rmRmwEff, memRmwEff, hcr2, hcw2], hsp⟩
          | mem a1 =>
            have hcr1 : s.mem.canRead (evalAddr s a1 insnLen) sz.bytes = true := readRmOperand_ok_canRead hd1 a1 rfl
            exact ⟨_, _, by dsimp only [instEffectsBase]; simp [hcr1, hcr2], hsp⟩
      rw [hd1] at hdstR; rw [hs1] at hsrcR
      dsimp only [execInstPure, execInstWithSvc]; simp only [hd1, hs1, ← hdstR, ← hsrcR, setMem_rip]
      cases dst with
      | mem a1 =>
        close_swb_pair hp, s, m₂, insnLen, sz, (RmOperand.mem a1), src, vs, vd
      | reg r1 =>
        cases src with
        | mem a2 =>
          close_swb_pair hp, s, m₂, insnLen, sz, (RmOperand.mem a2), (RmOperand.reg r1), vd, vs
        | reg r2 =>
          close_swb_pair hp, s, m₂, insnLen, sz, (RmOperand.reg r1), (RmOperand.reg r2), vs, vd
        | reg8 r2 =>
          close_swb_pair hp, s, m₂, insnLen, sz, (RmOperand.reg r1), (RmOperand.reg8 r2), vs, vd
      | reg8 r1 =>
        cases src with
        | mem a2 =>
          close_swb_pair hp, s, m₂, insnLen, sz, (RmOperand.mem a2), (RmOperand.reg8 r1), vd, vs
        | reg r2 =>
          close_swb_pair hp, s, m₂, insnLen, sz, (RmOperand.reg8 r1), (RmOperand.reg r2), vs, vd
        | reg8 r2 =>
          close_swb_pair hp, s, m₂, insnLen, sz, (RmOperand.reg8 r1), (RmOperand.reg8 r2), vs, vd

private theorem readMem_movs (sz : OpSize) (pfx : RepPrefix) (insnLen : Nat) (s : State) (m₂ : Memory) (hp : SameMemPerms s.mem m₂)
    (hread : ∀ a, InReadFootprint (instEffectsBase s (execInstPure (.movs sz pfx) insnLen s).state (.movs sz pfx) insnLen) a →
      s.mem.read8 a = m₂.read8 a) :
    SameMemPost s.mem m₂ (execInstPure (.movs sz pfx) insnLen s).state.mem
      (execInstPure (.movs sz pfx) insnLen (s.setMem m₂)).state.mem := by
  dsimp only [execInstPure, execInstWithSvc]; simp only [setMem_readReg64, setMem_rflags, setMem_rip, setMem_mem]
  by_cases h0 : (pfx != .none && s.readReg64 .rcx == 0#64) = true
  · simp only [h0, ↓reduceIte]; exact sameMemPost_refl _ _
  · have h0f : (pfx != .none && s.readReg64 .rcx == 0#64) = false := Bool.eq_false_iff.mpr h0
    simp only [h0f, Bool.false_eq_true, ↓reduceIte]
    have hr : readOpSize s.mem sz (s.readReg64 .rsi) = readOpSize m₂ sz (s.readReg64 .rsi) :=
      readOpSize_eq_of_agree hp (fun hcr a hsp =>
        hread a ⟨_, _, by dsimp only [instEffectsBase]; simp [h0f, hcr], hsp⟩)
    rw [← hr]
    cases readOpSize s.mem sz (s.readReg64 .rsi) with
    | none => exact sameMemPost_refl _ _
    | some v =>
      dsimp only
      have hwo := writeOpSize_sameMemPost_gen (m₁ := s.mem) (m₂ := m₂) (sz := sz)
        (ea := s.readReg64 .rdi) (v := v) hp
      cases hw1 : writeOpSize s.mem sz (s.readReg64 .rdi) v <;>
      cases hw2 : writeOpSize m₂ sz (s.readReg64 .rdi) v <;>
      rw [hw1, hw2] at hwo
      · exact sameMemPost_refl _ _
      · cases hwo
      · cases hwo
      · cases (pfx != .none) <;> simpa using hwo

private theorem readMem_xchgMem (sz : OpSize) (addr : MemAddr) (reg : RmOperand) (insnLen : Nat) (s : State) (m₂ : Memory) (hp : SameMemPerms s.mem m₂)
    (hread : ∀ a, InReadFootprint (instEffectsBase s (execInstPure (.xchgMem sz addr reg) insnLen s).state (.xchgMem sz addr reg) insnLen) a →
      s.mem.read8 a = m₂.read8 a) :
    SameMemPost s.mem m₂ (execInstPure (.xchgMem sz addr reg) insnLen s).state.mem
      (execInstPure (.xchgMem sz addr reg) insnLen (s.setMem m₂)).state.mem := by
  cases hd1 : readRmOperand s sz (.mem addr) insnLen with
  | error _ =>
    have hd2 := readRmOperand_error_samePerms hp hd1
    dsimp only [execInstPure, execInstWithSvc]; simp only [hd1, hd2]; exact sameMemPost_refl _ _
  | ok vMem =>
    cases hs1 : readRmOperand s sz reg insnLen with
    | error _ =>
      have hs2 := readRmOperand_error_samePerms hp hs1
      rcases readRmOperand_ok_samePerms hp hd1 with ⟨vMem', hd2⟩
      dsimp only [execInstPure, execInstWithSvc]; simp only [hd1, hs1, hd2, hs2]; exact sameMemPost_refl _ _
    | ok vReg =>
      have hdstR : readRmOperand s sz (.mem addr) insnLen = readRmOperand (s.setMem m₂) sz (.mem addr) insnLen := by
        apply readRmOperand_eq_of_agree hp
        intro a ha; apply hread a
        have hcr1 : s.mem.canRead (evalAddr s addr insnLen) sz.bytes = true := readRmOperand_ok_canRead hd1 addr rfl
        rcases ha with ⟨ea, n, hmem, hsp⟩
        simp only [rmReadEff, memReadEff, hcr1, ↓reduceIte, List.mem_singleton, AsmCore.Effect.memRead.injEq] at hmem
        rcases hmem with ⟨rfl, rfl⟩
        cases reg with
        | reg _ | reg8 _ =>
          cases hcw1 : s.mem.canWrite (evalAddr s addr insnLen) sz.bytes <;>
            exact ⟨_, _, by dsimp only [instEffectsBase]; simp [memRmwEff, hcr1, hcw1], hsp⟩
        | mem a2 =>
          have hcr2 : s.mem.canRead (evalAddr s a2 insnLen) sz.bytes = true := readRmOperand_ok_canRead hs1 a2 rfl
          exact ⟨_, _, by dsimp only [instEffectsBase]; simp [hcr1, hcr2], hsp⟩
      have hsrcR : readRmOperand s sz reg insnLen = readRmOperand (s.setMem m₂) sz reg insnLen := by
        apply readRmOperand_eq_of_agree hp
        intro a ha; apply hread a
        cases reg with
        | reg _ | reg8 _ => simp [rmReadEff, InReadFootprint] at ha
        | mem a2 =>
          have hcr1 : s.mem.canRead (evalAddr s addr insnLen) sz.bytes = true := readRmOperand_ok_canRead hd1 addr rfl
          have hcr2 : s.mem.canRead (evalAddr s a2 insnLen) sz.bytes = true := readRmOperand_ok_canRead hs1 a2 rfl
          rcases ha with ⟨ea, n, hmem, hsp⟩
          simp only [rmReadEff, memReadEff, hcr2, ↓reduceIte, List.mem_singleton, AsmCore.Effect.memRead.injEq] at hmem
          rcases hmem with ⟨rfl, rfl⟩
          exact ⟨_, _, by dsimp only [instEffectsBase]; simp [hcr1, hcr2], hsp⟩
      rw [hd1] at hdstR; rw [hs1] at hsrcR
      dsimp only [execInstPure, execInstWithSvc]; simp only [hd1, hs1, ← hdstR, ← hsrcR, setMem_rip]
      close_swb_pair hp, s, m₂, insnLen, sz, (RmOperand.mem addr), reg, vReg, vMem

private theorem readMem_sseMove128 (kind : SseMoveKind) (dst : XmmRm) (src : XmmRm) (insnLen : Nat) (s : State) (m₂ : Memory) (hp : SameMemPerms s.mem m₂) :
    SameMemPost s.mem m₂ (execInstPure (.sseMove128 kind dst src) insnLen s).state.mem
      (execInstPure (.sseMove128 kind dst src) insnLen (s.setMem m₂)).state.mem := by
  let aligned := kind == .movaps || kind == .movdqa
  cases dst <;> cases src
  · dsimp only [execInstPure, execInstWithSvc]; dsimp only [evalSseMove128]; simp only [readXmmRm128]; exact sameMemPost_refl _ _
  · rename_i d srcAddr
    dsimp only [execInstPure, execInstWithSvc]; dsimp only [evalSseMove128]
    cases readXmmRm128 s (.mem srcAddr) insnLen (kind == .movaps || kind == .movdqa) <;>
    cases readXmmRm128 (s.setMem m₂) (.mem srcAddr) insnLen (kind == .movaps || kind == .movdqa) <;>
      exact sameMemPost_refl _ _
  · rename_i dstAddr r
    dsimp only [execInstPure, execInstWithSvc]; dsimp only [evalSseMove128]; simp only [readXmmRm128, setMem_mem, setMem_evalAddr, setMem_readXmm, setMem_rip]
    have hwm := writeMem128_sameMemPost_gen (m₁ := s.mem) (m₂ := m₂)
      (ea := evalAddr s dstAddr insnLen) (v := s.readXmm r) (align16 := aligned) hp
    cases hw1 : writeMem128 s.mem (evalAddr s dstAddr insnLen) (s.readXmm r) aligned <;>
    cases hw2 : writeMem128 m₂ (evalAddr s dstAddr insnLen) (s.readXmm r) aligned <;>
    rw [hw1, hw2] at hwm
    · exact sameMemPost_refl _ _
    · cases hwm
    · cases hwm
    · exact hwm
  · dsimp only [execInstPure, execInstWithSvc]; dsimp only [evalSseMove128]; exact sameMemPost_refl _ _

private theorem readMem_sseHalfMem (op : SseHalfMemOp) (reg : XmmReg) (addr : MemAddr) (insnLen : Nat) (s : State) (m₂ : Memory) (hp : SameMemPerms s.mem m₂) :
    SameMemPost s.mem m₂ (execInstPure (.sseHalfMem op reg addr) insnLen s).state.mem
      (execInstPure (.sseHalfMem op reg addr) insnLen (s.setMem m₂)).state.mem := by
  dsimp only [execInstPure, execInstWithSvc]; dsimp only [evalSseHalfMem]; simp only [setMem_mem, setMem_evalAddr, setMem_readXmm, setMem_rip]
  cases op with
  | movlpsLoad | movlpdLoad | movhpsLoad | movhpdLoad =>
    all_goals
      cases readOpSize s.mem .Q64 (evalAddr s addr insnLen) <;>
      cases readOpSize m₂ .Q64 (evalAddr s addr insnLen) <;>
        exact sameMemPost_refl _ _
  | movlpsStore | movlpdStore =>
    all_goals
      have hw := writeOpSize_sameMemPost_gen (m₁ := s.mem) (m₂ := m₂) (sz := .Q64)
        (ea := evalAddr s addr insnLen) (v := (s.readXmm reg).extractLsb' 0 64) hp
      cases h1 : writeOpSize s.mem .Q64 (evalAddr s addr insnLen) ((s.readXmm reg).extractLsb' 0 64) <;>
      cases h2 : writeOpSize m₂ .Q64 (evalAddr s addr insnLen) ((s.readXmm reg).extractLsb' 0 64) <;>
      rw [h1, h2] at hw
      · exact sameMemPost_refl _ _
      · cases hw
      · cases hw
      · exact hw
  | movhpsStore | movhpdStore =>
    all_goals
      have hw := writeOpSize_sameMemPost_gen (m₁ := s.mem) (m₂ := m₂) (sz := .Q64)
        (ea := evalAddr s addr insnLen) (v := (s.readXmm reg).extractLsb' 64 64) hp
      cases h1 : writeOpSize s.mem .Q64 (evalAddr s addr insnLen) ((s.readXmm reg).extractLsb' 64 64) <;>
      cases h2 : writeOpSize m₂ .Q64 (evalAddr s addr insnLen) ((s.readXmm reg).extractLsb' 64 64) <;>
      rw [h1, h2] at hw
      · exact sameMemPost_refl _ _
      · cases hw
      · cases hw
      · exact hw

private theorem readMem_pextr (w : SseElemWidth) (dst : RmOperand) (src : XmmReg) (imm : BitVec 8) (insnLen : Nat) (s : State) (m₂ : Memory) (hp : SameMemPerms s.mem m₂) :
    SameMemPost s.mem m₂ (execInstPure (.pextr w dst src imm) insnLen s).state.mem
      (execInstPure (.pextr w dst src imm) insnLen (s.setMem m₂)).state.mem := by
  dsimp only [execInstPure, execInstWithSvc]; dsimp only [evalPextr]; simp only [setMem_cpu, setMem_readXmm, setMem_rip]
  by_cases hc : s.cpu.sse4_1 = true
  · simp only [hc, Bool.not_true, Bool.false_eq_true, ↓reduceIte]
    cases dst with
    | reg _ | reg8 _ => cases w <;> exact sameMemPost_refl _ _
    | mem addr =>
      cases w with
      | b8 =>
        have hw := writeOpSize_sameMemPost_gen (m₁ := s.mem) (m₂ := m₂) (sz := .B8)
          (ea := evalAddr s addr insnLen) (v := (xmmLane (s.readXmm src) 8 (imm &&& 0x0F#8).toNat).zeroExtend 64) hp
        simp only [writePextrDst, setMem_mem, setMem_evalAddr]
        cases h1 : writeOpSize s.mem .B8 (evalAddr s addr insnLen) _ <;>
        cases h2 : writeOpSize m₂ .B8 (evalAddr s addr insnLen) _ <;>
        rw [h1, h2] at hw
        · exact sameMemPost_refl _ _
        · cases hw
        · cases hw
        · exact hw
      | d32 =>
        have hw := writeOpSize_sameMemPost_gen (m₁ := s.mem) (m₂ := m₂) (sz := .D32)
          (ea := evalAddr s addr insnLen) (v := (xmmLane (s.readXmm src) 32 (imm &&& 3#8).toNat).zeroExtend 64) hp
        simp only [writePextrDst, setMem_mem, setMem_evalAddr]
        cases h1 : writeOpSize s.mem .D32 (evalAddr s addr insnLen) _ <;>
        cases h2 : writeOpSize m₂ .D32 (evalAddr s addr insnLen) _ <;>
        rw [h1, h2] at hw
        · exact sameMemPost_refl _ _
        · cases hw
        · cases hw
        · exact hw
      | q64 =>
        have hw := writeOpSize_sameMemPost_gen (m₁ := s.mem) (m₂ := m₂) (sz := .Q64)
          (ea := evalAddr s addr insnLen) (v := xmmLane (s.readXmm src) 64 (imm &&& 1#8).toNat) hp
        simp only [writePextrDst, setMem_mem, setMem_evalAddr]
        cases h1 : writeOpSize s.mem .Q64 (evalAddr s addr insnLen) _ <;>
        cases h2 : writeOpSize m₂ .Q64 (evalAddr s addr insnLen) _ <;>
        rw [h1, h2] at hw
        · exact sameMemPost_refl _ _
        · cases hw
        · cases hw
        · exact hw
  · have hcF : s.cpu.sse4_1 = false := Bool.eq_false_iff.mpr hc
    simp only [hcF, Bool.not_false, ↓reduceIte]; exact sameMemPost_refl _ _

private theorem readMem_vexMoveStore (w : VexWidth) (kind : VexMoveKind) (addr : MemAddr) (src : XmmReg) (insnLen : Nat) (s : State) (m₂ : Memory) (hp : SameMemPerms s.mem m₂) :
    SameMemPost s.mem m₂ (execInstPure (.vexMoveStore w kind addr src) insnLen s).state.mem
      (execInstPure (.vexMoveStore w kind addr src) insnLen (s.setMem m₂)).state.mem := by
  dsimp only [execInstPure, execInstWithSvc]; dsimp only [evalVexMoveStore]; simp only [setMem_cpu, setMem_mem, setMem_evalAddr, setMem_readXmm, setMem_readYmm, setMem_rip]
  by_cases hc : s.cpu.avxEnabled = true
  · simp only [hc, Bool.not_true, Bool.false_eq_true, ↓reduceIte]
    cases w with
    | w128 =>
      have hwm := writeMem128_sameMemPost_gen (m₁ := s.mem) (m₂ := m₂)
        (ea := evalAddr s addr insnLen) (v := s.readXmm src) (align16 := kind.requiresAligned) hp
      cases hw1 : writeMem128 s.mem (evalAddr s addr insnLen) (s.readXmm src) kind.requiresAligned <;>
      cases hw2 : writeMem128 m₂ (evalAddr s addr insnLen) (s.readXmm src) kind.requiresAligned <;>
      rw [hw1, hw2] at hwm
      · exact sameMemPost_refl _ _
      · cases hwm
      · cases hwm
      · exact hwm
    | w256 =>
      have hwm := writeMem256_sameMemPost_gen (m₁ := s.mem) (m₂ := m₂)
        (ea := evalAddr s addr insnLen) (v := s.readYmm src) (align32 := kind.requiresAligned) hp
      cases hw1 : writeMem256 s.mem (evalAddr s addr insnLen) (s.readYmm src) kind.requiresAligned <;>
      cases hw2 : writeMem256 m₂ (evalAddr s addr insnLen) (s.readYmm src) kind.requiresAligned <;>
      rw [hw1, hw2] at hwm
      · exact sameMemPost_refl _ _
      · cases hwm
      · cases hwm
      · exact hwm
  · have hcF := Bool.eq_false_iff.mpr hc
    simp only [hcF, Bool.not_false, ↓reduceIte]; exact sameMemPost_refl _ _

private theorem readMem_vexExtract128 (isInt : Bool) (dst : XmmRm) (src : XmmReg) (imm : BitVec 8) (insnLen : Nat) (s : State) (m₂ : Memory) (hp : SameMemPerms s.mem m₂) :
    SameMemPost s.mem m₂ (execInstPure (.vexExtract128 isInt dst src imm) insnLen s).state.mem
      (execInstPure (.vexExtract128 isInt dst src imm) insnLen (s.setMem m₂)).state.mem := by
  dsimp only [execInstPure, execInstWithSvc]; dsimp only [evalVexExtract128]; simp only [setMem_cpu, setMem_mem, setMem_evalAddr, setMem_readYmm, setMem_rip]
  by_cases hc : (if isInt then s.cpu.avx2Enabled else s.cpu.avxEnabled) = true
  · simp only [hc, Bool.not_true, Bool.false_eq_true, ↓reduceIte]
    cases dst with
    | xmm _ => exact sameMemPost_refl _ _
    | mem addr =>
      dsimp only
      split <;> rename_i h1 <;> split <;> rename_i h2
      · exact sameMemPost_refl _ _
      · exact False.elim (writeMem128_sameMemPost_of_eq hp h1 h2)
      · exact False.elim (writeMem128_sameMemPost_of_eq hp h1 h2)
      · exact writeMem128_sameMemPost_of_eq hp h1 h2
  · have hcF := Bool.eq_false_iff.mpr hc
    simp only [hcF, Bool.not_false, ↓reduceIte]; exact sameMemPost_refl _ _

private theorem readMem_vexMaskmovStore (w : VexWidth) (kind : VexMaskmovKind) (addr : MemAddr) (mask : XmmReg) (src : XmmReg) (insnLen : Nat) (s : State) (m₂ : Memory) (hp : SameMemPerms s.mem m₂) :
    SameMemPost s.mem m₂ (execInstPure (.vexMaskmovStore w kind addr mask src) insnLen s).state.mem
      (execInstPure (.vexMaskmovStore w kind addr mask src) insnLen (s.setMem m₂)).state.mem := by
  dsimp only [execInstPure, execInstWithSvc]; dsimp only [evalVexMaskmovStore]; simp only [setMem_cpu, setMem_evalAddr, setMem_readVexReg, setMem_mem, setMem_rip]
  by_cases hc : vexMaskmovEnabled kind s.cpu = true
  · simp only [hc, Bool.not_true, Bool.false_eq_true, ↓reduceIte]
    have hgo : ∀ (k i : Nat) (m₁ m₂' : Memory),
        w.bytes / kind.elemBytes - i = k →
        SameMemPerms m₁ m₂' →
        (match evalVexMaskmovStore.go (evalAddr s addr insnLen) (readVexReg w mask s)
            (readVexReg w src s) kind.elemBytes (kind.elemBytes * 8)
            (if kind.elemBytes == 4 then .D32 else .Q64) (w.bytes / kind.elemBytes) i m₁,
          evalVexMaskmovStore.go (evalAddr s addr insnLen) (readVexReg w mask s)
            (readVexReg w src s) kind.elemBytes (kind.elemBytes * 8)
            (if kind.elemBytes == 4 then .D32 else .Q64) (w.bytes / kind.elemBytes) i m₂' with
        | .error _, .error _ => True
        | .ok m₁', .ok m₂'' => SameMemPost m₁ m₂' m₁' m₂''
        | _, _ => False) := by
      intro k
      induction k with
      | zero =>
        intro i m₁ m₂' hk _
        have hge : ¬ (i < w.bytes / kind.elemBytes) := by omega
        have hg1 : evalVexMaskmovStore.go (evalAddr s addr insnLen) (readVexReg w mask s)
            (readVexReg w src s) kind.elemBytes (kind.elemBytes * 8)
            (if kind.elemBytes == 4 then .D32 else .Q64) (w.bytes / kind.elemBytes) i m₁ = .ok m₁ := by
          conv => lhs; rw [evalVexMaskmovStore.go.eq_def]
          simp only [hge, ↓reduceDIte]
        have hg2 : evalVexMaskmovStore.go (evalAddr s addr insnLen) (readVexReg w mask s)
            (readVexReg w src s) kind.elemBytes (kind.elemBytes * 8)
            (if kind.elemBytes == 4 then .D32 else .Q64) (w.bytes / kind.elemBytes) i m₂' = .ok m₂' := by
          conv => lhs; rw [evalVexMaskmovStore.go.eq_def]
          simp only [hge, ↓reduceDIte]
        rw [hg1, hg2]
        exact sameMemPost_refl m₁ m₂'
      | succ k ih =>
        intro i m₁ m₂' hk hpm
        have hlt : i < w.bytes / kind.elemBytes := by omega
        have unfoldStep : ∀ (m : Memory),
            evalVexMaskmovStore.go (evalAddr s addr insnLen) (readVexReg w mask s)
              (readVexReg w src s) kind.elemBytes (kind.elemBytes * 8)
              (if kind.elemBytes == 4 then OpSize.D32 else OpSize.Q64) (w.bytes / kind.elemBytes) i m =
            if (readVexReg w mask s).getLsbD (i * (kind.elemBytes * 8) + kind.elemBytes * 8 - 1) then
              match writeOpSize m (if kind.elemBytes == 4 then OpSize.D32 else OpSize.Q64)
                  (evalAddr s addr insnLen + BitVec.ofNat 64 (i * kind.elemBytes))
                  (((readVexReg w src s).extractLsb' (i * (kind.elemBytes * 8)) (kind.elemBytes * 8)).zeroExtend 64) with
              | none => .error "#PF: unwritable memory (vmaskmov store)"
              | some m' =>
                evalVexMaskmovStore.go (evalAddr s addr insnLen) (readVexReg w mask s)
                  (readVexReg w src s) kind.elemBytes (kind.elemBytes * 8)
                  (if kind.elemBytes == 4 then OpSize.D32 else OpSize.Q64) (w.bytes / kind.elemBytes) (i + 1) m'
            else
              evalVexMaskmovStore.go (evalAddr s addr insnLen) (readVexReg w mask s)
                (readVexReg w src s) kind.elemBytes (kind.elemBytes * 8)
                (if kind.elemBytes == 4 then OpSize.D32 else OpSize.Q64) (w.bytes / kind.elemBytes) (i + 1) m := by
          intro m; conv => lhs; rw [evalVexMaskmovStore.go.eq_def]
          simp only [hlt, ↓reduceDIte]
          by_cases hm : (readVexReg w mask s).getLsbD (i * (kind.elemBytes * 8) + kind.elemBytes * 8 - 1) = true
          · simp only [hm, ↓reduceIte]
            cases writeOpSize m (if kind.elemBytes == 4 then OpSize.D32 else OpSize.Q64)
                (evalAddr s addr insnLen + BitVec.ofNat 64 (i * kind.elemBytes))
                (((readVexReg w src s).extractLsb' (i * (kind.elemBytes * 8)) (kind.elemBytes * 8)).zeroExtend 64) <;> rfl
          · have hmF := Bool.eq_false_iff.mpr hm
            simp only [hmF, Bool.false_eq_true, ↓reduceIte]
        rw [unfoldStep m₁, unfoldStep m₂']
        cases (readVexReg w mask s).getLsbD (i * (kind.elemBytes * 8) + kind.elemBytes * 8 - 1) with
        | false => simp only [Bool.false_eq_true, ↓reduceIte]; exact ih (i + 1) m₁ m₂' (by omega) hpm
        | true =>
          simp only [↓reduceIte]
          have hwp := writeOpSize_sameMemPost_gen (m₁ := m₁) (m₂ := m₂')
            (sz := if kind.elemBytes == 4 then OpSize.D32 else OpSize.Q64)
            (ea := evalAddr s addr insnLen + BitVec.ofNat 64 (i * kind.elemBytes))
            (v := ((readVexReg w src s).extractLsb' (i * (kind.elemBytes * 8)) (kind.elemBytes * 8)).zeroExtend 64) hpm
          cases h1 : writeOpSize m₁ (if kind.elemBytes == 4 then OpSize.D32 else OpSize.Q64)
              (evalAddr s addr insnLen + BitVec.ofNat 64 (i * kind.elemBytes))
              (((readVexReg w src s).extractLsb' (i * (kind.elemBytes * 8)) (kind.elemBytes * 8)).zeroExtend 64) <;>
          cases h2 : writeOpSize m₂' (if kind.elemBytes == 4 then OpSize.D32 else OpSize.Q64)
              (evalAddr s addr insnLen + BitVec.ofNat 64 (i * kind.elemBytes))
              (((readVexReg w src s).extractLsb' (i * (kind.elemBytes * 8)) (kind.elemBytes * 8)).zeroExtend 64) <;>
          rw [h1, h2] at hwp
          · trivial
          · cases hwp
          · cases hwp
          · rename_i m1a m2a
            dsimp only
            have hnext := ih (i + 1) m1a m2a (by omega) (hwp.2.2.2 hpm)
            cases hg1 : evalVexMaskmovStore.go (evalAddr s addr insnLen) (readVexReg w mask s)
                (readVexReg w src s) kind.elemBytes (kind.elemBytes * 8)
                (if kind.elemBytes == 4 then OpSize.D32 else OpSize.Q64) (w.bytes / kind.elemBytes) (i + 1) m1a <;>
            cases hg2 : evalVexMaskmovStore.go (evalAddr s addr insnLen) (readVexReg w mask s)
                (readVexReg w src s) kind.elemBytes (kind.elemBytes * 8)
                (if kind.elemBytes == 4 then OpSize.D32 else OpSize.Q64) (w.bytes / kind.elemBytes) (i + 1) m2a <;>
            rw [hg1, hg2] at hnext
            · trivial
            · cases hnext
            · cases hnext
            · exact sameMemPost_trans hwp hnext
    have hres := hgo (w.bytes / kind.elemBytes) 0 s.mem m₂ (Nat.sub_zero _) hp
    cases h1 : evalVexMaskmovStore.go (evalAddr s addr insnLen) (readVexReg w mask s)
        (readVexReg w src s) kind.elemBytes (kind.elemBytes * 8)
        (if kind.elemBytes == 4 then .D32 else .Q64) (w.bytes / kind.elemBytes) 0 s.mem <;>
    cases h2 : evalVexMaskmovStore.go (evalAddr s addr insnLen) (readVexReg w mask s)
        (readVexReg w src s) kind.elemBytes (kind.elemBytes * 8)
        (if kind.elemBytes == 4 then .D32 else .Q64) (w.bytes / kind.elemBytes) 0 m₂ <;>
    rw [h1, h2] at hres
    · exact sameMemPost_refl _ _
    · cases hres
    · cases hres
    · exact hres
  · have hcF := Bool.eq_false_iff.mpr hc
    simp only [hcF, Bool.not_false, ↓reduceIte]; exact sameMemPost_refl _ _

private theorem readMem_vcvtps2ph (w : VexWidth) (dst : XmmRm) (src : XmmReg) (imm : BitVec 8) (insnLen : Nat) (s : State) (m₂ : Memory) (hp : SameMemPerms s.mem m₂) :
    SameMemPost s.mem m₂ (execInstPure (.vcvtps2ph w dst src imm) insnLen s).state.mem
      (execInstPure (.vcvtps2ph w dst src imm) insnLen (s.setMem m₂)).state.mem := by
  dsimp only [execInstPure, execInstWithSvc]; dsimp only [evalVcvtps2ph]; simp only [setMem_cpu, setMem_mxcsr, setMem_readXmm, setMem_readYmm, setMem_mem, setMem_evalAddr, setMem_rip]
  by_cases hc : (s.cpu.avxEnabled && s.cpu.f16c) = true
  · simp only [hc, Bool.not_true, Bool.false_eq_true, ↓reduceIte]
    by_cases hmx : (!mxcsrModeSupported s.mxcsr) = true
    · simp only [hmx, ↓reduceIte]
      exact sameMemPost_refl _ _
    have hmxF := Bool.eq_false_iff.mpr hmx
    simp only [hmxF, Bool.false_eq_true, ↓reduceIte]
    cases w with
    | w128 =>
      cases dst with
      | xmm _ => exact sameMemPost_refl _ _
      | mem addr => close_swb_op hp, m₂, (evalAddr s addr insnLen), OpSize.Q64
    | w256 =>
      cases dst with
      | xmm _ => exact sameMemPost_refl _ _
      | mem addr =>
        dsimp only
        generalize (if imm.getLsbD 2 = true then FpRoundMode.ofMxcsr s.mxcsr else FpRoundMode.ofBits2 (imm.toNat % 4)) = rm
        split <;> rename_i h1 <;> split <;> rename_i h2
        · exact sameMemPost_refl _ _
        · exact False.elim (writeMem128_sameMemPost_of_eq hp h1 h2)
        · exact False.elim (writeMem128_sameMemPost_of_eq hp h1 h2)
        · exact writeMem128_sameMemPost_of_eq hp h1 h2
  · have hcF := Bool.eq_false_iff.mpr hc
    simp only [hcF, Bool.not_false, ↓reduceIte]; exact sameMemPost_refl _ _

private theorem readMem_opmaskMov (sz : OpSize) (dst : KMaskRm) (src : KMaskRm) (insnLen : Nat) (s : State) (m₂ : Memory) (hp : SameMemPerms s.mem m₂)
    (hread : ∀ a, InReadFootprint (instEffectsBase s (execInstPure (.opmaskMov sz dst src) insnLen s).state (.opmaskMov sz dst src) insnLen) a →
      s.mem.read8 a = m₂.read8 a) :
    SameMemPost s.mem m₂ (execInstPure (.opmaskMov sz dst src) insnLen s).state.mem
      (execInstPure (.opmaskMov sz dst src) insnLen (s.setMem m₂)).state.mem := by
  dsimp only [execInstPure, execInstWithSvc]; dsimp only [evalOpmaskMov]; simp only [setMem_cpu, setMem_rip, setMem_readKMask, setMem_readReg64, setMem_evalAddr, setMem_mem]
  by_cases hc : opmaskSizeEnabled sz s.cpu = true
  · simp only [hc, Bool.not_true, Bool.false_eq_true, ↓reduceIte]
    cases src with
    | kreg k =>
      dsimp only
      cases dst with
      | kreg _ =>
        simp only [evalResult_pure_mem, setRip_mem, writeKMask_mem, setMem_mem]
        exact sameMemPost_refl _ _
      | gpr _ =>
        simp only [evalResult_pure_mem, setRip_mem]
        exact sameMemPost_refl _ _
      | mem da =>
        dsimp only
        have hstep := writeOpSize_sameMemPost_gen (m₁ := s.mem) (m₂ := m₂) (sz := sz)
          (ea := evalAddr s da insnLen) (v := s.readKMask k &&& opSizeMask sz) hp
        cases hw1 : writeOpSize s.mem sz (evalAddr s da insnLen) (s.readKMask k &&& opSizeMask sz) with
        | none =>
          cases hw2 : writeOpSize m₂ sz (evalAddr s da insnLen) (s.readKMask k &&& opSizeMask sz) with
          | none => simp only [evalResult_fault_mem, setMem_mem]; exact sameMemPost_refl _ _
          | some _ => simp only [hw1, hw2] at hstep
        | some m1' =>
          cases hw2 : writeOpSize m₂ sz (evalAddr s da insnLen) (s.readKMask k &&& opSizeMask sz) with
          | none => simp only [hw1, hw2] at hstep
          | some m2' =>
            simp only [hw1, hw2] at hstep
            simp only [evalResult_pure_mem, setRip_mem, setMem_mem]
            exact hstep
    | gpr r =>
      dsimp only
      cases dst with
      | kreg _ =>
        simp only [evalResult_pure_mem, setRip_mem, writeKMask_mem, setMem_mem]
        exact sameMemPost_refl _ _
      | gpr _ =>
        simp only [evalResult_pure_mem, setRip_mem]
        exact sameMemPost_refl _ _
      | mem da =>
        dsimp only
        have hstep := writeOpSize_sameMemPost_gen (m₁ := s.mem) (m₂ := m₂) (sz := sz)
          (ea := evalAddr s da insnLen) (v := s.readReg64 r &&& opSizeMask sz) hp
        cases hw1 : writeOpSize s.mem sz (evalAddr s da insnLen) (s.readReg64 r &&& opSizeMask sz) with
        | none =>
          cases hw2 : writeOpSize m₂ sz (evalAddr s da insnLen) (s.readReg64 r &&& opSizeMask sz) with
          | none => simp only [evalResult_fault_mem, setMem_mem]; exact sameMemPost_refl _ _
          | some _ => simp only [hw1, hw2] at hstep
        | some m1' =>
          cases hw2 : writeOpSize m₂ sz (evalAddr s da insnLen) (s.readReg64 r &&& opSizeMask sz) with
          | none => simp only [hw1, hw2] at hstep
          | some m2' =>
            simp only [hw1, hw2] at hstep
            simp only [evalResult_pure_mem, setRip_mem, setMem_mem]
            exact hstep
    | mem addr =>
      dsimp only
      rw [← readOpSize_eq_of_agree hp (fun hcr a hsp =>
        hread a ⟨evalAddr s addr insnLen, sz.bytes, by dsimp only [instEffectsBase]; simp [hc, hcr], hsp⟩)]
      cases readOpSize s.mem sz (evalAddr s addr insnLen) with
      | none => simp only [evalResult_fault_mem, setMem_mem]; exact sameMemPost_refl _ _
      | some v =>
        dsimp only
        cases dst with
        | kreg _ =>
          simp only [evalResult_pure_mem, setRip_mem, writeKMask_mem, setMem_mem]
          exact sameMemPost_refl _ _
        | gpr _ =>
          simp only [evalResult_pure_mem, setRip_mem]
          exact sameMemPost_refl _ _
        | mem da =>
          dsimp only
          have hstep := writeOpSize_sameMemPost_gen (m₁ := s.mem) (m₂ := m₂) (sz := sz)
            (ea := evalAddr s da insnLen) (v := v &&& opSizeMask sz) hp
          cases hw1 : writeOpSize s.mem sz (evalAddr s da insnLen) (v &&& opSizeMask sz) with
          | none =>
            cases hw2 : writeOpSize m₂ sz (evalAddr s da insnLen) (v &&& opSizeMask sz) with
            | none => simp only [evalResult_fault_mem, setMem_mem]; exact sameMemPost_refl _ _
            | some _ => simp only [hw1, hw2] at hstep
          | some m1' =>
            cases hw2 : writeOpSize m₂ sz (evalAddr s da insnLen) (v &&& opSizeMask sz) with
            | none => simp only [hw1, hw2] at hstep
            | some m2' =>
              simp only [hw1, hw2] at hstep
              simp only [evalResult_pure_mem, setRip_mem, setMem_mem]
              exact hstep
  · have hcF := Bool.eq_false_iff.mpr hc
    simp only [hcF, Bool.not_false, ↓reduceIte]; exact sameMemPost_refl _ _

private theorem readMem_evexMove (kind : EvexMoveKind) (w : VecWidth) (dst : ZmmRm) (src : ZmmRm) (mask : EvexMask) (insnLen : Nat) (s : State) (m₂ : Memory) (hp : SameMemPerms s.mem m₂) :
    SameMemPost s.mem m₂ (execInstPure (.evexMove kind w dst src mask) insnLen s).state.mem
      (execInstPure (.evexMove kind w dst src mask) insnLen (s.setMem m₂)).state.mem := by
  dsimp only [execInstPure, execInstWithSvc]; dsimp only [evalEvexMove]; simp only [setMem_cpu, setMem_rip, setMem_readZmm, setMem_readZmmWidth, setMem_applyEvexMask]
  by_cases hc : evexMoveEnabled kind w s.cpu = true
  · simp only [hc, Bool.not_true, Bool.false_eq_true, ↓reduceIte]
    cases dst with
    | reg _ =>
      dsimp only
      cases evexReadFullMem w kind.elem mask true kind.requiresAligned src insnLen s <;>
      cases evexReadFullMem w kind.elem mask true kind.requiresAligned src insnLen (s.setMem m₂) <;>
      (simp only [evalResult_pure_mem, evalResult_fault_mem, setRip_mem, writeZmmWidth_mem, setMem_mem];
       exact sameMemPost_refl _ _)
    | mem addr =>
      cases src with
      | mem _ => exact sameMemPost_refl _ _
      | reg sr =>
        dsimp only
        have hwm := evexWriteMaskedMem_sameMemPost (s := s) (m₂ := m₂) (nBytes := w.bytes)
          (elem := kind.elem) (mask := mask) (reqAl := kind.requiresAligned)
          (alignMask := w.alignMask) (addr := addr) (val := readZmmWidth w sr s)
          (insnLen := insnLen) hp
        cases h1 : evexWriteMaskedMem w.bytes kind.elem mask kind.requiresAligned w.alignMask
            addr (readZmmWidth w sr s) insnLen s with
        | error _ =>
          cases h2 : evexWriteMaskedMem w.bytes kind.elem mask kind.requiresAligned w.alignMask
              addr (readZmmWidth w sr s) insnLen (s.setMem m₂) with
          | error _ => simp only [evalResult_fault_mem, setMem_mem]; exact sameMemPost_refl _ _
          | ok _ => simp only [h1, h2] at hwm
        | ok m1' =>
          cases h2 : evexWriteMaskedMem w.bytes kind.elem mask kind.requiresAligned w.alignMask
              addr (readZmmWidth w sr s) insnLen (s.setMem m₂) with
          | error _ => simp only [h1, h2] at hwm
          | ok m2' =>
            simp only [h1, h2] at hwm
            simp only [evalResult_pure_mem, setRip_mem, setMem_mem]
            exact hwm
  · have hcF := Bool.eq_false_iff.mpr hc
    simp only [hcF, Bool.not_false, ↓reduceIte]; exact sameMemPost_refl _ _

private theorem readMem_evexMovGpr (toVec : Bool) (isQ : Bool) (zreg : ZmmReg) (rm : RmOperand) (insnLen : Nat) (s : State) (m₂ : Memory) (hp : SameMemPerms s.mem m₂) :
    SameMemPost s.mem m₂ (execInstPure (.evexMovGpr toVec isQ zreg rm) insnLen s).state.mem
      (execInstPure (.evexMovGpr toVec isQ zreg rm) insnLen (s.setMem m₂)).state.mem := by
  dsimp only [execInstPure, execInstWithSvc]; dsimp only [evalEvexMovGpr]; simp only [setMem_cpu, setMem_rip, setMem_readZmm]
  by_cases hc : s.cpu.avx512Enabled = true
  · simp only [hc, Bool.not_true, Bool.false_eq_true, ↓reduceIte]
    cases toVec with
    | true =>
      simp only [↓reduceIte]
      cases readRmOperand s (if isQ then .Q64 else .D32) rm insnLen <;>
      cases readRmOperand (s.setMem m₂) (if isQ then .Q64 else .D32) rm insnLen <;>
      (simp only [evalResult_pure_mem, evalResult_fault_mem, setRip_mem, writeZmm_mem, setMem_mem];
       exact sameMemPost_refl _ _)
    | false =>
      simp only [Bool.false_eq_true, ↓reduceIte]
      have hwm := writeRmOperand_sameMemPost_gen (s₁ := s) (s₂ := s.setMem m₂)
        (sz := if isQ then .Q64 else .D32) (rm := rm)
        (v := (s.readZmm zreg).extractLsb' 0 64 &&& opSizeMask (if isQ then .Q64 else .D32))
        (insnLen := insnLen) (sameNonMem_self_setMem s m₂) hp.1
      cases h1 : writeRmOperand s (if isQ then .Q64 else .D32) rm
          ((s.readZmm zreg).extractLsb' 0 64 &&& opSizeMask (if isQ then .Q64 else .D32)) insnLen with
      | error _ =>
        cases h2 : writeRmOperand (s.setMem m₂) (if isQ then .Q64 else .D32) rm
            ((s.readZmm zreg).extractLsb' 0 64 &&& opSizeMask (if isQ then .Q64 else .D32)) insnLen with
        | error _ => simp only [evalResult_fault_mem, setMem_mem]; exact sameMemPost_refl _ _
        | ok _ => simp only [h1, h2] at hwm
      | ok s1' =>
        cases h2 : writeRmOperand (s.setMem m₂) (if isQ then .Q64 else .D32) rm
            ((s.readZmm zreg).extractLsb' 0 64 &&& opSizeMask (if isQ then .Q64 else .D32)) insnLen with
        | error _ => simp only [h1, h2] at hwm
        | ok s2' =>
          simp only [h1, h2] at hwm
          simp only [evalResult_pure_mem, setRip_mem]
          exact hwm.2.2
  · have hcF := Bool.eq_false_iff.mpr hc
    simp only [hcF, Bool.not_false, ↓reduceIte]; exact sameMemPost_refl _ _

private theorem readMem_evexMovq (dst : ZmmRm) (src : ZmmRm) (insnLen : Nat) (s : State) (m₂ : Memory) (hp : SameMemPerms s.mem m₂) :
    SameMemPost s.mem m₂ (execInstPure (.evexMovq dst src) insnLen s).state.mem
      (execInstPure (.evexMovq dst src) insnLen (s.setMem m₂)).state.mem := by
  dsimp only [execInstPure, execInstWithSvc]; dsimp only [evalEvexMovq]; simp only [setMem_cpu, setMem_rip, setMem_readZmm, setMem_evalAddr, setMem_mem]
  by_cases hc : s.cpu.avx512Enabled = true
  · simp only [hc, Bool.not_true, Bool.false_eq_true, ↓reduceIte]
    cases dst with
    | reg _ =>
      cases src with
      | reg _ =>
        dsimp only; simp only [evalResult_pure_mem, setRip_mem, writeZmm_mem, setMem_mem]
        exact sameMemPost_refl _ _
      | mem addr =>
        dsimp only
        cases readOpSize s.mem .Q64 (evalAddr s addr insnLen) <;>
        cases readOpSize m₂ .Q64 (evalAddr s addr insnLen) <;>
        (simp only [evalResult_pure_mem, evalResult_fault_mem, setRip_mem, writeZmm_mem, setMem_mem];
         exact sameMemPost_refl _ _)
    | mem addr =>
      cases src with
      | mem _ => exact sameMemPost_refl _ _
      | reg sr =>
        dsimp only
        have hstep := writeOpSize_sameMemPost_gen (m₁ := s.mem) (m₂ := m₂) (sz := .Q64)
          (ea := evalAddr s addr insnLen) (v := (s.readZmm sr).extractLsb' 0 64) hp
        cases hw1 : writeOpSize s.mem .Q64 (evalAddr s addr insnLen)
            ((s.readZmm sr).extractLsb' 0 64) with
        | none =>
          cases hw2 : writeOpSize m₂ .Q64 (evalAddr s addr insnLen)
              ((s.readZmm sr).extractLsb' 0 64) with
          | none => simp only [evalResult_fault_mem, setMem_mem]; exact sameMemPost_refl _ _
          | some _ => simp only [hw1, hw2] at hstep
        | some m1' =>
          cases hw2 : writeOpSize m₂ .Q64 (evalAddr s addr insnLen)
              ((s.readZmm sr).extractLsb' 0 64) with
          | none => simp only [hw1, hw2] at hstep
          | some m2' =>
            simp only [hw1, hw2] at hstep
            simp only [evalResult_pure_mem, setRip_mem, setMem_mem]
            exact hstep
  · have hcF := Bool.eq_false_iff.mpr hc
    simp only [hcF, Bool.not_false, ↓reduceIte]; exact sameMemPost_refl _ _

private theorem readMem_evexLaneXfer (isExt : Bool) (op : EvexLaneXferOp) (w : VecWidth) (dst : ZmmRm) (src1 : ZmmReg) (src2 : ZmmRm) (imm : BitVec 8) (mask : EvexMask) (insnLen : Nat) (s : State) (m₂ : Memory) (hp : SameMemPerms s.mem m₂) :
    SameMemPost s.mem m₂ (execInstPure (.evexLaneXfer isExt op w dst src1 src2 imm mask) insnLen s).state.mem
      (execInstPure (.evexLaneXfer isExt op w dst src1 src2 imm mask) insnLen (s.setMem m₂)).state.mem := by
  dsimp only [execInstPure, execInstWithSvc]; dsimp only [evalEvexLaneXfer]; simp only [setMem_cpu, setMem_rip, setMem_readZmm, setMem_readZmmWidth, setMem_applyEvexMask]
  by_cases hc : evexLaneXferEnabled op w s.cpu = true
  · simp only [hc, Bool.not_true, Bool.false_eq_true, ↓reduceIte]
    cases isExt with
    | false =>
      simp only [Bool.false_eq_true, ↓reduceIte]
      cases dst with
      | mem _ => simp only [evalResult_fault_mem, setMem_mem]; exact sameMemPost_refl _ _
      | reg _ =>
        dsimp only
        cases evexReadPartialMem op.subBytes op.maskElem mask false src2 insnLen s <;>
        cases evexReadPartialMem op.subBytes op.maskElem mask false src2 insnLen (s.setMem m₂) <;>
        (simp only [evalResult_pure_mem, evalResult_fault_mem, setRip_mem, writeZmmWidth_mem, setMem_mem];
         exact sameMemPost_refl _ _)
    | true =>
      simp only [↓reduceIte]
      cases dst with
      | reg _ =>
        dsimp only; simp only [evalResult_pure_mem, setRip_mem, writeZmmWidth_mem, setMem_mem]
        exact sameMemPost_refl _ _
      | mem addr =>
        dsimp only
        simp only [setMem_evalAddr, setMem_mem, canWrite_eq_of_samePerms hp]
        by_cases hcw : (!m₂.canWrite (evalAddr s addr insnLen) op.subBytes) = true
        · simp only [hcw, ↓reduceIte]
          exact sameMemPost_refl _ _
        have hcwF := Bool.eq_false_iff.mpr hcw
        simp only [hcwF, Bool.false_eq_true, ↓reduceIte]
        have hwm := evexWriteMaskedMem_sameMemPost (s := s) (m₂ := m₂) (nBytes := op.subBytes)
          (elem := op.maskElem) (mask := mask) (reqAl := false) (alignMask := 0#64)
          (addr := addr)
          (val := (zmmLane (s.readZmm src1) op.subBits
            (if w.bits / op.subBits == 0 then 0 else imm.toNat % (w.bits / op.subBits))).zeroExtend 512)
          (insnLen := insnLen) hp
        cases h1 : evexWriteMaskedMem op.subBytes op.maskElem mask false 0#64 addr
            ((zmmLane (s.readZmm src1) op.subBits
              (if w.bits / op.subBits == 0 then 0 else imm.toNat % (w.bits / op.subBits))).zeroExtend 512)
            insnLen s with
        | error _ =>
          cases h2 : evexWriteMaskedMem op.subBytes op.maskElem mask false 0#64 addr
              ((zmmLane (s.readZmm src1) op.subBits
                (if w.bits / op.subBits == 0 then 0 else imm.toNat % (w.bits / op.subBits))).zeroExtend 512)
              insnLen (s.setMem m₂) with
          | error _ => simp only [evalResult_fault_mem, setMem_mem]; exact sameMemPost_refl _ _
          | ok _ => simp only [h1, h2] at hwm
        | ok m1' =>
          cases h2 : evexWriteMaskedMem op.subBytes op.maskElem mask false 0#64 addr
              ((zmmLane (s.readZmm src1) op.subBits
                (if w.bits / op.subBits == 0 then 0 else imm.toNat % (w.bits / op.subBits))).zeroExtend 512)
              insnLen (s.setMem m₂) with
          | error _ => simp only [h1, h2] at hwm
          | ok m2' =>
            simp only [h1, h2] at hwm
            simp only [evalResult_pure_mem, setRip_mem, setMem_mem]
            exact hwm
  · have hcF := Bool.eq_false_iff.mpr hc
    simp only [hcF, Bool.not_false, ↓reduceIte]; exact sameMemPost_refl _ _

private theorem readMem_evexCompressExpand (isComp : Bool) (sz : SseElemSize) (w : VecWidth) (dst : ZmmRm) (src : ZmmRm) (mask : EvexMask) (insnLen : Nat) (s : State) (m₂ : Memory) (hp : SameMemPerms s.mem m₂) :
    SameMemPost s.mem m₂ (execInstPure (.evexCompressExpand isComp sz w dst src mask) insnLen s).state.mem
      (execInstPure (.evexCompressExpand isComp sz w dst src mask) insnLen (s.setMem m₂)).state.mem := by
  dsimp only [execInstPure, execInstWithSvc]; dsimp only [evalEvexCompressExpand]; simp only [setMem_cpu, setMem_rip, setMem_readZmm, setMem_readZmmWidth, setMem_evexMaskPopcount, setMem_evalAddr, setMem_mem]
  by_cases hc : evexCompressExpandEnabled sz w s.cpu = true
  · simp only [hc, Bool.not_true, Bool.false_eq_true, ↓reduceIte]
    cases isComp with
    | false =>
      simp only [Bool.false_eq_true, ↓reduceIte]
      cases dst with
      | mem _ => simp only [evalResult_fault_mem, setMem_mem]; exact sameMemPost_refl _ _
      | reg _ =>
        dsimp only
        split <;> split <;>
        (simp only [evalResult_pure_mem, evalResult_fault_mem, setRip_mem, writeZmmWidth_mem, setMem_mem];
         exact sameMemPost_refl _ _)
    | true =>
      simp only [↓reduceIte]
      cases src with
      | mem _ => simp only [evalResult_fault_mem, setMem_mem]; exact sameMemPost_refl _ _
      | reg sr =>
        dsimp only
        rw [evalEvexCompressExpand_gather_setMem mask s m₂ (w.bytes / sz.bytes) sz.bits
          (readZmmWidth w sr s) (w.bytes / sz.bytes) 0 0 0#512 (Nat.sub_zero _)]
        cases dst with
        | reg _ =>
          dsimp only; simp only [evalResult_pure_mem, setRip_mem, writeZmmWidth_mem, setMem_mem]
          exact sameMemPost_refl _ _
        | mem addr =>
          dsimp only
          cases hz : (evexMaskPopcount s mask (w.bytes / sz.bytes) * sz.bytes == 0) with
          | true =>
            simp only [↓reduceIte, evalResult_pure_mem, setRip_mem, setMem_mem]
            exact sameMemPost_refl _ _
          | false =>
            simp only [Bool.false_eq_true, ↓reduceIte, canWrite_eq_of_samePerms hp]
            cases m₂.canWrite (evalAddr s addr insnLen)
                (evexMaskPopcount s mask (w.bytes / sz.bytes) * sz.bytes) with
            | false =>
              simp only [Bool.not_false, ↓reduceIte, evalResult_fault_mem, setMem_mem]
              exact sameMemPost_refl _ _
            | true =>
              simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte, evalResult_pure_mem,
                setRip_mem, setMem_mem]
              exact evexCompressExpand_writeDense_sameMemPost sz (evalAddr s addr insnLen) _
                (evexMaskPopcount s mask (w.bytes / sz.bytes))
                (evexMaskPopcount s mask (w.bytes / sz.bytes)) 0 s.mem m₂ (Nat.sub_zero _) hp
  · have hcF := Bool.eq_false_iff.mpr hc
    simp only [hcF, Bool.not_false, ↓reduceIte]; exact sameMemPost_refl _ _

private theorem sameMemPost_of_no_write_both {inst : Instr} {insnLen : Nat} {s : State} {m₂ : Memory}
    (h : ∀ st : State, ∀ a, ¬ InWriteFootprint (instEffectsBase st (execInstPure inst insnLen st).state inst insnLen) a) :
    SameMemPost s.mem m₂ (execInstPure inst insnLen s).state.mem
      (execInstPure inst insnLen (s.setMem m₂)).state.mem :=
  sameMemPost_of_no_write (h s) (h (s.setMem m₂))

private theorem not_inWriteFootprint_nil (a : BitVec 64) : ¬ InWriteFootprint [] a :=
  fun ⟨_, _, hm, _⟩ => by cases hm

private theorem not_inWriteFootprint_varTime (a : BitVec 64) : ¬ InWriteFootprint [.varTime] a :=
  fun ⟨_, _, hm, _⟩ => by cases hm with | tail _ h => cases h

private theorem not_inWriteFootprint_ite_nil {c : Bool} {e} {a : BitVec 64}
    (h : ¬ InWriteFootprint e a) :
    ¬ InWriteFootprint (if c then e else []) a := by
  cases c with
  | true => exact h
  | false => exact not_inWriteFootprint_nil a

private theorem execInstPure_read_footprint_mem (inst : Instr) (hnot : inst ≠ .syscall)
    (insnLen : Nat) (s : State) (m₂ : Memory) (hp : SameMemPerms s.mem m₂)
    (hread : ∀ a, InReadFootprint (instEffectsBase s (execInstPure inst insnLen s).state inst insnLen) a →
      s.mem.read8 a = m₂.read8 a) :
    SameMemPost s.mem m₂ (execInstPure inst insnLen s).state.mem
      (execInstPure inst insnLen (s.setMem m₂)).state.mem := by
  cases inst with
  | syscall => exact absurd rfl hnot
  | movabs _ _ | lea _ _ _ | signExt _ | bswap _ _
  | lahf | sahf | cpuid | xgetbv
  | jmpRel _ | hlt | ud2 | int3 | nop | pause | cld | std | fence _
  | pmovmskb _ _ | sseShiftImm _ _ _ | pextrw _ _ _ =>
    all_goals exact sameMemPost_of_no_write_both (fun _ a => not_inWriteFootprint_nil a)
  | prefetch _ _ | prefetchw _ =>
    all_goals exact sameMemPost_of_no_write_both (fun _ a ⟨_, _, hm, _⟩ => by
      dsimp only [instEffectsBase] at hm; cases hm with | tail _ h => cases h)
  | jccRel _ _ =>
    exact sameMemPost_of_no_write_both (fun _ a ⟨_, _, hm, _⟩ => by
      dsimp only [instEffectsBase] at hm; cases hm with | tail _ h => cases h)
  | movzx _ _ _ src | movsx _ _ _ src | movsxd _ _ src | cmovcc _ _ _ src
  | imul2 _ _ src | imul3 _ _ src _
  | bsf _ _ src | bsr _ _ src | tzcnt _ _ src | lzcnt _ _ src
  | jmpInd src | movdToXmm _ src | movqToXmm _ src | pinsrw _ src _ =>
    all_goals exact sameMemPost_of_no_write_both (fun st a => not_inWriteFootprint_rmReadEff st insnLen _ src a)
  | popcnt _ _ src
  | andn _ _ _ src | bextr _ _ src _ | blsi _ _ src | blsmsk _ _ src | blsr _ _ src
  | bzhi _ _ src _ | mulx _ _ _ src | pdep _ _ _ src | pext _ _ _ src
  | rorx _ _ src _ | shlx _ _ src _ | shrx _ _ src _ | sarx _ _ src _
  | adcx _ _ src | adox _ _ src =>
    all_goals exact sameMemPost_of_no_write_both (fun st a => not_inWriteFootprint_ite_rmReadEff _ st insnLen _ src a)
  | popf sz =>
    exact sameMemPost_of_no_write_both (fun st a => not_inWriteFootprint_memReadEff st _ sz.bytes a)
  | movbeLoad sz _ addr =>
    exact sameMemPost_of_no_write_both (fun st a => not_inWriteFootprint_ite_memReadEff _ st _ sz.bytes a)
  | lods sz pfx =>
    exact sameMemPost_of_no_write_both fun st a => by
      dsimp only [instEffectsBase]
      cases (pfx != .none && st.readReg64 .rcx == 0#64)
      · exact not_inWriteFootprint_memReadEff st _ sz.bytes a
      · exact not_inWriteFootprint_nil a
  | pushf sz =>
    dsimp only [execInstPure, execInstWithSvc]; dsimp only [evalPushf]
    close_swb_op hp, m₂, (s.readReg64 .rsp - BitVec.ofNat 64 sz.bytes), sz
  | movbeStore sz addr src =>
    dsimp only [execInstPure, execInstWithSvc]; dsimp only [evalMovbeStore]; simp only [setMem_cpu]
    by_cases hc : s.cpu.movbe = true
    · simp only [hc, Bool.not_true, Bool.false_eq_true, ↓reduceIte]
      close_swb_op hp, m₂, (evalAddr s addr insnLen), sz
    · have hcF : s.cpu.movbe = false := Bool.eq_false_iff.mpr hc
      simp only [hcF, Bool.not_false, ↓reduceIte]; exact sameMemPost_refl _ _
  | cmpxchg16b addr | lockCmpxchg16b addr =>
    all_goals exact evalCmpxchg16b_read_mem addr insnLen s m₂ hp hread
  | ret _ =>
    exact sameMemPost_of_no_write_both (fun st a => not_inWriteFootprint_memReadEff st _ 8 a)
  | sseBitwise _ _ src | ssePackedInt _ _ src | sseShuffle _ _ src _ | sseShiftReg _ _ src =>
    all_goals exact sameMemPost_of_no_write_both (fun st a => not_inWriteFootprint_xmmReadEff st insnLen 16 true src a)
  | sseFpBin _ w _ src | sseFpSqrt w _ src | sseFpCmp _ w _ src
  | cvtts2si w _ _ src | cvts2si w _ _ src =>
    all_goals exact sameMemPost_of_no_write_both (fun st a =>
      not_inWriteFootprint_append (not_inWriteFootprint_xmmReadEff st insnLen (sseScalarBytes w) false src a)
        (not_inWriteFootprint_varTime a))
  | cvtss2sd _ src =>
    exact sameMemPost_of_no_write_both (fun st a =>
      not_inWriteFootprint_append (not_inWriteFootprint_xmmReadEff st insnLen 4 false src a)
        (not_inWriteFootprint_varTime a))
  | cvtsd2ss _ src =>
    exact sameMemPost_of_no_write_both (fun st a =>
      not_inWriteFootprint_append (not_inWriteFootprint_xmmReadEff st insnLen 8 false src a)
        (not_inWriteFootprint_varTime a))
  | cvtsi2s _ srcSz _ src =>
    exact sameMemPost_of_no_write_both (fun st a =>
      not_inWriteFootprint_append (not_inWriteFootprint_rmReadEff st insnLen srcSz.bytes src a)
        (not_inWriteFootprint_varTime a))
  | ldmxcsr src =>
    exact sameMemPost_of_no_write_both (fun st a =>
      not_inWriteFootprint_append (not_inWriteFootprint_memReadEff st _ 4 a)
        (not_inWriteFootprint_varTime a))
  | test sz lhs rhs =>
    have hno : ∀ st : State, ∀ a, ¬ InWriteFootprint (instEffectsBase st (execInstPure (.test sz lhs rhs) insnLen st).state (.test sz lhs rhs) insnLen) a := by
      intro st a; dsimp only [instEffectsBase]
      cases lhs with
      | reg _ | reg8 _ => exact not_inWriteFootprint_opReadEff st insnLen sz.bytes rhs a
      | mem addr =>
        cases hcr : st.mem.canRead (evalAddr st addr insnLen) sz.bytes with
        | false => rintro ⟨_, _, hm, _⟩; simp [hcr] at hm
        | true =>
          rintro ⟨_, _, hm, hsp⟩; simp only [hcr, ↓reduceIte, List.mem_cons] at hm
          rcases hm with hc | hrest
          · cases hc
          · exact not_inWriteFootprint_opReadEff st insnLen sz.bytes rhs a ⟨_, _, hrest, hsp⟩
    exact sameMemPost_of_no_write (hno s) (hno (s.setMem m₂))
  | mulDiv op sz src =>
    have hno : ∀ st : State, ∀ a, ¬ InWriteFootprint (instEffectsBase st (execInstPure (.mulDiv op sz src) insnLen st).state (.mulDiv op sz src) insnLen) a := by
      intro st a; dsimp only [instEffectsBase]
      cases op with
      | mul | imul1 => exact not_inWriteFootprint_rmReadEff st insnLen sz.bytes src a
      | div | idiv =>
        cases readRmOperand st sz src insnLen with
        | error _ => exact not_inWriteFootprint_rmReadEff st insnLen sz.bytes src a
        | ok _ =>
          exact not_inWriteFootprint_append (not_inWriteFootprint_rmReadEff st insnLen sz.bytes src a)
            (fun ⟨_, _, hm, _⟩ => by simp at hm)
    exact sameMemPost_of_no_write (hno s) (hno (s.setMem m₂))
  | scas sz pfx =>
    have hno : ∀ st : State, ∀ a, ¬ InWriteFootprint (instEffectsBase st (execInstPure (.scas sz pfx) insnLen st).state (.scas sz pfx) insnLen) a := by
      intro st a; dsimp only [instEffectsBase]
      split
      · rintro ⟨_, _, hm, _⟩; cases hm
      · exact not_inWriteFootprint_memReadEff st _ sz.bytes a
    exact sameMemPost_of_no_write (hno s) (hno (s.setMem m₂))
  | cmps sz pfx =>
    have hno : ∀ st : State, ∀ a, ¬ InWriteFootprint (instEffectsBase st (execInstPure (.cmps sz pfx) insnLen st).state (.cmps sz pfx) insnLen) a := by
      intro st a; dsimp only [instEffectsBase]
      split
      · rintro ⟨_, _, hm, _⟩; cases hm
      · split
        · rintro ⟨_, _, hm, hsp⟩
          rcases List.mem_cons.mp hm with hc | hrest
          · cases hc
          · exact not_inWriteFootprint_memReadEff st _ sz.bytes a ⟨_, _, hrest, hsp⟩
        · rintro ⟨_, _, hm, _⟩; cases hm
    exact sameMemPost_of_no_write (hno s) (hno (s.setMem m₂))
  -- Memory-writing constructors (30 total)
  | mov sz dst src => exact readMem_mov sz dst src insnLen s m₂ hp hread
  | alu op sz dst src =>
    exact evalAlu_read_mem op sz dst src insnLen s m₂ hp hread
  | unary op sz dst =>
    exact evalUnary_read_mem op sz dst insnLen s m₂ hp
      (fun a ha => hread a (by dsimp only [instEffectsBase]; simpa using ha))
  | shift op sz dst cnt =>
    exact evalShift_read_mem op sz dst cnt insnLen s m₂ hp
      (fun a ha => hread a (by
        dsimp only [instEffectsBase]; cases op <;> try exact ha
        all_goals exact inReadFootprint_append_left ha))
  | shld sz dst src cnt =>
    exact evalShldShrd_read_mem true sz dst src cnt insnLen s m₂ hp
      (fun a ha => hread a (by dsimp only [instEffectsBase]; simpa using ha))
  | shrd sz dst src cnt =>
    exact evalShldShrd_read_mem false sz dst src cnt insnLen s m₂ hp
      (fun a ha => hread a (by dsimp only [instEffectsBase]; simpa using ha))
  | setcc cc dst =>
    dsimp only [execInstPure, execInstWithSvc]
    close_swb_rm hp, s, m₂, dst, OpSize.B8, insnLen
  | bitTest op sz dst bit =>
    exact evalBitTest_read_mem op sz dst bit insnLen s m₂ hp hread
  | push sz src => exact readMem_push sz src insnLen s m₂ hp hread
  | pop sz dst => exact readMem_pop sz dst insnLen s m₂ hp hread
  | callRel disp =>
    dsimp only [execInstPure, execInstWithSvc]
    close_swb_op hp, m₂, (s.readReg64 .rsp - 8#64), OpSize.Q64
  | callInd target => exact readMem_callInd target insnLen s m₂ hp hread
  | xchg sz dst src => exact readMem_xchg sz dst src insnLen s m₂ hp hread
  | xadd sz dst src =>
    exact evalXadd_read_mem sz dst src insnLen s m₂ hp hread
  | cmpxchg sz dst src =>
    exact evalCmpxchg_read_mem sz dst src insnLen s m₂ hp hread
  | movs sz pfx => exact readMem_movs sz pfx insnLen s m₂ hp hread
  | stos sz pfx =>
    dsimp only [execInstPure, execInstWithSvc]; simp only [setMem_readReg64, setMem_readRegSize, setMem_rflags, setMem_rip, setMem_mem]
    by_cases h0 : (pfx != .none && s.readReg64 .rcx == 0#64) = true
    · simp only [h0, ↓reduceIte]; exact sameMemPost_refl _ _
    · have h0f : (pfx != .none && s.readReg64 .rcx == 0#64) = false := Bool.eq_false_iff.mpr h0
      simp only [h0f, Bool.false_eq_true, ↓reduceIte]
      have hwo := writeOpSize_sameMemPost_gen (m₁ := s.mem) (m₂ := m₂) (sz := sz)
        (ea := s.readReg64 .rdi) (v := s.readRegSize sz .rax) hp
      cases hw1 : writeOpSize s.mem sz (s.readReg64 .rdi) (s.readRegSize sz .rax) <;>
      cases hw2 : writeOpSize m₂ sz (s.readReg64 .rdi) (s.readRegSize sz .rax) <;>
      rw [hw1, hw2] at hwo
      · exact sameMemPost_refl _ _
      · cases hwo
      · cases hwo
      · cases (pfx != .none) <;> simpa using hwo
  | lockAlu op sz addr src =>
    exact evalAlu_read_mem op sz (.mem addr) src insnLen s m₂ hp
      (fun a ha => hread a (by rw [instEffectsBase_lockAlu_eq]; exact ha))
  | lockIncDec op sz addr =>
    exact evalUnary_read_mem op sz (.mem addr) insnLen s m₂ hp
      (fun a ha => hread a (by dsimp only [instEffectsBase]; simpa [rmRmwEff] using ha))
  | lockCmpxchg sz addr src =>
    exact evalCmpxchg_read_mem sz (.mem addr) src insnLen s m₂ hp
      (fun a ha => hread a (by cases src <;> (dsimp only [instEffectsBase] at ha ⊢; simpa [rmRmwEff] using ha)))
  | lockXadd sz addr src =>
    exact evalXadd_read_mem sz (.mem addr) src insnLen s m₂ hp
      (fun a ha => hread a (by cases src <;> (dsimp only [instEffectsBase] at ha ⊢; simpa [rmRmwEff] using ha)))
  | xchgMem sz addr reg => exact readMem_xchgMem sz addr reg insnLen s m₂ hp hread
  | lockBitTest op sz addr bit =>
    exact evalBitTest_read_mem op sz (.mem addr) bit insnLen s m₂ hp
      (fun a ha => hread a (by dsimp only [instEffectsBase] at ha ⊢; simpa using ha))
  | sseMove128 kind dst src => exact readMem_sseMove128 kind dst src insnLen s m₂ hp
  | movss dst src =>
    dsimp only [execInstPure, execInstWithSvc]; dsimp only [evalMovScalar]; simp only [Bool.false_eq_true, ↓reduceIte]
    cases dst <;> cases src <;> dsimp only
    · exact sameMemPost_refl _ _
    · rename_i d addr
      simp only [setMem_mem]
      cases readOpSize s.mem .D32 (evalAddr s addr insnLen) <;>
      cases readOpSize m₂ .D32 (evalAddr (s.setMem m₂) addr insnLen) <;>
        exact sameMemPost_refl _ _
    · rename_i addr _
      close_swb_op hp, m₂, (evalAddr s addr insnLen), OpSize.D32
    · exact sameMemPost_refl _ _
  | movsd dst src =>
    dsimp only [execInstPure, execInstWithSvc]; dsimp only [evalMovScalar]; simp only [↓reduceIte]
    cases dst <;> cases src <;> dsimp only
    · exact sameMemPost_refl _ _
    · rename_i d addr
      simp only [setMem_mem]
      cases readOpSize s.mem .Q64 (evalAddr s addr insnLen) <;>
      cases readOpSize m₂ .Q64 (evalAddr (s.setMem m₂) addr insnLen) <;>
        exact sameMemPost_refl _ _
    · rename_i addr _
      close_swb_op hp, m₂, (evalAddr s addr insnLen), OpSize.Q64
    · exact sameMemPost_refl _ _
  | movdFromXmm dst src =>
    dsimp only [execInstPure, execInstWithSvc]
    close_swb_rm hp, s, m₂, dst, OpSize.D32, insnLen
  | movqFromXmm dst src =>
    dsimp only [execInstPure, execInstWithSvc]
    close_swb_rm hp, s, m₂, dst, OpSize.Q64, insnLen
  | movqXmm dst src =>
    cases dst <;> cases src
    · dsimp only [execInstPure, execInstWithSvc]; dsimp only [evalMovqXmm]; simp only [readXmmRm64]; exact sameMemPost_refl _ _
    · rename_i d srcAddr
      dsimp only [execInstPure, execInstWithSvc]; dsimp only [evalMovqXmm]
      cases readXmmRm64 s (.mem srcAddr) insnLen <;>
      cases readXmmRm64 (s.setMem m₂) (.mem srcAddr) insnLen <;>
        exact sameMemPost_refl _ _
    · rename_i dstAddr r
      dsimp only [execInstPure, execInstWithSvc]; dsimp only [evalMovqXmm]; simp only [readXmmRm64]
      close_swb_op hp, m₂, (evalAddr s dstAddr insnLen), OpSize.Q64
    · dsimp only [execInstPure, execInstWithSvc]; dsimp only [evalMovqXmm]; exact sameMemPost_refl _ _
  | stmxcsr dst =>
    dsimp only [execInstPure, execInstWithSvc]
    close_swb_op hp, m₂, (evalAddr s dst insnLen), OpSize.D32
  | sseMovmskFp _ _ _ =>
    exact sameMemPost_of_no_write_both (fun _ a => not_inWriteFootprint_nil a)
  | ssePackedIntExt op _ src | palignr _ src _ | sseBlendImm _ _ src _
  | sseBlendVar _ _ src | ptest _ src | ssePmovExt _ _ src | insertps _ src _ =>
    all_goals exact sameMemPost_of_no_write_both (fun st a =>
      not_inWriteFootprint_ite_xmmReadEff _ st insnLen _ _ src a)
  | sseShufFp _ _ src _ =>
    exact sameMemPost_of_no_write_both (fun st a => not_inWriteFootprint_xmmReadEff st insnLen 16 true src a)
  | ssePackedFp _ _ _ src | ssePackedFpCmp _ _ src _ =>
    all_goals exact sameMemPost_of_no_write_both (fun st a =>
      not_inWriteFootprint_append (not_inWriteFootprint_xmmReadEff st insnLen 16 true src a)
        (not_inWriteFootprint_varTime a))
  | sseCvt op dst src =>
    exact sameMemPost_of_no_write_both (fun st a => by
      dsimp only [instEffectsBase]
      cases op <;> exact not_inWriteFootprint_append (not_inWriteFootprint_xmmReadEff st insnLen _ _ src a)
        (not_inWriteFootprint_varTime a))
  | sseRound kind dst src imm =>
    exact sameMemPost_of_no_write_both (fun st a => by
      dsimp only [instEffectsBase]
      apply not_inWriteFootprint_ite_nil
      cases kind <;> exact not_inWriteFootprint_append (not_inWriteFootprint_xmmReadEff st insnLen _ _ src a)
        (not_inWriteFootprint_varTime a))
  | sseFpLane op dst src =>
    exact sameMemPost_of_no_write_both (fun st a => by
      dsimp only [instEffectsBase]
      cases op with
      | movhlps | movlhps => exact not_inWriteFootprint_nil a
      | unpcklps | unpckhps | unpcklpd | unpckhpd => exact not_inWriteFootprint_xmmReadEff st insnLen 16 true src a
      | movshdup | movsldup | movddup => exact not_inWriteFootprint_ite_xmmReadEff _ st insnLen _ _ src a)
  | lddqu _ addr =>
    exact sameMemPost_of_no_write_both (fun st a => not_inWriteFootprint_ite_memReadEff _ st _ 16 a)
  | movntdqa dst addr =>
    exact sameMemPost_of_no_write_both (fun st a => by
      dsimp only [instEffectsBase]
      exact not_inWriteFootprint_ite_nil (not_inWriteFootprint_ite_memReadEff _ st _ 16 a))
  | pinsr _ _ src _ | crc32 _ _ _ src =>
    all_goals exact sameMemPost_of_no_write_both (fun st a => not_inWriteFootprint_ite_rmReadEff _ st insnLen _ src a)
  | pcmpStr kind dst src imm =>
    exact sameMemPost_of_no_write_both (fun st a => by
      dsimp only [instEffectsBase]
      exact not_inWriteFootprint_ite_nil
        (not_inWriteFootprint_append (not_inWriteFootprint_xmmReadEff st insnLen 16 false src a)
          (not_inWriteFootprint_varTime a)))
  | sseHalfMem op reg addr => exact readMem_sseHalfMem op reg addr insnLen s m₂ hp
  | pextr w dst src imm => exact readMem_pextr w dst src imm insnLen s m₂ hp
  | pextrw41 dst src imm =>
    dsimp only [execInstPure, execInstWithSvc]; dsimp only [evalPextrw41]; simp only [setMem_cpu, setMem_readXmm, setMem_rip]
    by_cases hc : s.cpu.sse4_1 = true
    · simp only [hc, Bool.not_true, Bool.false_eq_true, ↓reduceIte]
      cases dst with
      | reg _ | reg8 _ => exact sameMemPost_refl _ _
      | mem addr =>
        have hw := writeOpSize_sameMemPost_gen (m₁ := s.mem) (m₂ := m₂) (sz := .W16)
          (ea := evalAddr s addr insnLen) (v := (xmmLane (s.readXmm src) 16 (imm &&& 7#8).toNat).zeroExtend 64) hp
        simp only [writePextrDst, setMem_mem, setMem_evalAddr]
        cases h1 : writeOpSize s.mem .W16 (evalAddr s addr insnLen) _ <;>
        cases h2 : writeOpSize m₂ .W16 (evalAddr s addr insnLen) _ <;>
        rw [h1, h2] at hw
        · exact sameMemPost_refl _ _
        · cases hw
        · cases hw
        · exact hw
    · have hcF : s.cpu.sse4_1 = false := Bool.eq_false_iff.mpr hc
      simp only [hcF, Bool.not_false, ↓reduceIte]; exact sameMemPost_refl _ _
  | extractps dst src imm =>
    dsimp only [execInstPure, execInstWithSvc]; dsimp only [evalExtractps]; simp only [setMem_cpu, setMem_readXmm, setMem_rip]
    by_cases hc : s.cpu.sse4_1 = true
    · simp only [hc, Bool.not_true, Bool.false_eq_true, ↓reduceIte]
      cases dst with
      | reg _ | reg8 _ => exact sameMemPost_refl _ _
      | mem addr =>
        have hw := writeOpSize_sameMemPost_gen (m₁ := s.mem) (m₂ := m₂) (sz := .D32)
          (ea := evalAddr s addr insnLen) (v := (xmmLane (s.readXmm src) 32 (imm &&& 3#8).toNat).zeroExtend 64) hp
        simp only [writePextrDst, setMem_mem, setMem_evalAddr]
        cases h1 : writeOpSize s.mem .D32 (evalAddr s addr insnLen) _ <;>
        cases h2 : writeOpSize m₂ .D32 (evalAddr s addr insnLen) _ <;>
        rw [h1, h2] at hw
        · exact sameMemPost_refl _ _
        · cases hw
        · cases hw
        · exact hw
    · have hcF : s.cpu.sse4_1 = false := Bool.eq_false_iff.mpr hc
      simp only [hcF, Bool.not_false, ↓reduceIte]; exact sameMemPost_refl _ _
  | movnti sz addr src =>
    dsimp only [execInstPure, execInstWithSvc]; dsimp only [evalMovnti]; simp only [setMem_readRegSize]
    close_swb_op hp, m₂, (evalAddr s addr insnLen), sz
  | movnt128 kind addr src =>
    dsimp only [execInstPure, execInstWithSvc]; dsimp only [evalMovnt128]; simp only [setMem_mem, setMem_evalAddr, setMem_readXmm, setMem_rip]
    have hwm := writeMem128_sameMemPost_gen (m₁ := s.mem) (m₂ := m₂)
      (ea := evalAddr s addr insnLen) (v := s.readXmm src) (align16 := true) hp
    cases hw1 : writeMem128 s.mem (evalAddr s addr insnLen) (s.readXmm src) true <;>
    cases hw2 : writeMem128 m₂ (evalAddr s addr insnLen) (s.readXmm src) true <;>
    rw [hw1, hw2] at hwm
    · exact sameMemPost_refl _ _
    · cases hwm
    · cases hwm
    · exact hwm
  -- Wave 2B: AVX / AVX2 / F16C / FMA3 (43 read-only + 11 memory-writing)
  | vzeroupper | vzeroall | vexMovScalarReg _ _ _ _ | vexMovmsk _ _ _ _ | vexShiftImm _ _ _ _ _ =>
    all_goals exact sameMemPost_of_no_write_both (fun _ a => not_inWriteFootprint_nil a)
  | vexMoveLoad w kind dst src =>
    exact sameMemPost_of_no_write_both (fun st a => by
      dsimp only [instEffectsBase]
      apply not_inWriteFootprint_ite_nil
      cases kind <;> cases src <;>
        first | exact not_inWriteFootprint_nil a | exact not_inWriteFootprint_vecReadEff st insnLen w _ _ a)
  | vexMovdToXmm _ src | vexMovqToXmm _ src | vexPinsr _ _ _ src _ =>
    all_goals exact sameMemPost_of_no_write_both (fun st a => not_inWriteFootprint_ite_rmReadEff _ st insnLen _ src a)
  | vexMovqXmm _ src | vexShiftReg _ _ _ _ src | vexPmovExt _ _ _ src
  | vexInsertps _ _ src _ | vexBroadcast _ _ _ src | vexInsert128 _ _ _ src _ =>
    all_goals exact sameMemPost_of_no_write_both (fun st a => not_inWriteFootprint_ite_xmmReadEff _ st insnLen _ _ src a)
  | vexMovScalarLoad _ _ addr | vexHalfMemLoad _ _ _ addr =>
    all_goals exact sameMemPost_of_no_write_both (fun st a => not_inWriteFootprint_ite_memReadEff _ st _ _ a)
  | vexBitwise w _ _ _ _ src | vexTest w _ _ src | vexPackedInt w _ _ _ src
  | vexPackedIntExt w _ _ _ src | vexShuffle w _ _ src _ | vexVarShift w _ _ _ src
  | vexPalignr w _ _ src _ | vexBlendImm w _ _ _ src _ | vexBlendVar w _ _ _ src _
  | vexPerm w _ _ _ src _ | vexShufFp w _ _ _ src _ =>
    all_goals exact sameMemPost_of_no_write_both (fun st a => not_inWriteFootprint_ite_vecReadEff _ st insnLen w _ src a)
  | vexPerm2x128 _ _ _ src _ =>
    exact sameMemPost_of_no_write_both (fun st a => not_inWriteFootprint_ite_vecReadEff _ st insnLen .w256 false src a)
  | vexFpLane w op dst src1 src2 =>
    exact sameMemPost_of_no_write_both (fun st a => by
      dsimp only [instEffectsBase]
      apply not_inWriteFootprint_ite_nil
      cases op with
      | movhlps | movlhps => exact not_inWriteFootprint_nil a
      | movddup =>
        cases w with
        | w128 => exact not_inWriteFootprint_xmmReadEff st insnLen 8 false src2 a
        | w256 => exact not_inWriteFootprint_vecReadEff st insnLen .w256 false src2 a
      | unpcklps | unpckhps | unpcklpd | unpckhpd | movshdup | movsldup =>
        exact not_inWriteFootprint_vecReadEff st insnLen w false src2 a)
  | vexMaskmovLoad w kind dst mask addr =>
    exact sameMemPost_of_no_write_both (fun st a => by
      dsimp only [instEffectsBase]
      exact not_inWriteFootprint_ite_nil (not_inWriteFootprint_vexMaskmovLoadEff st insnLen w kind mask addr a))
  | vexScalarFp _ _ _ _ src | vexScalarFpCmp _ _ _ src _ | vexUcomi _ _ _ src
  | vexCvtFpToGp _ _ _ _ src | vexCvt _ _ _ src | vcvtph2ps _ _ src | vexFma _ _ _ _ _ src =>
    all_goals exact sameMemPost_of_no_write_both (fun st a => by
      dsimp only [instEffectsBase]
      exact not_inWriteFootprint_ite_nil
        (not_inWriteFootprint_append (not_inWriteFootprint_xmmReadEff st insnLen _ false src a)
          (not_inWriteFootprint_varTime a)))
  | vexScalarCvt op dst src1 src2 =>
    exact sameMemPost_of_no_write_both (fun st a => by
      dsimp only [instEffectsBase]
      apply not_inWriteFootprint_ite_nil
      cases op <;> exact not_inWriteFootprint_append (not_inWriteFootprint_xmmReadEff st insnLen _ false src2 a)
        (not_inWriteFootprint_varTime a))
  | vexCvtGpToFp isSd srcSz dst src1 src2 =>
    exact sameMemPost_of_no_write_both (fun st a => by
      dsimp only [instEffectsBase]
      exact not_inWriteFootprint_ite_nil
        (not_inWriteFootprint_append (not_inWriteFootprint_rmReadEff st insnLen _ src2 a)
          (not_inWriteFootprint_varTime a)))
  | vexPackedFp w _ _ _ _ src | vexPackedFpCmp w _ _ _ src _ =>
    all_goals exact sameMemPost_of_no_write_both (fun st a => by
      dsimp only [instEffectsBase]
      exact not_inWriteFootprint_ite_nil
        (not_inWriteFootprint_append (not_inWriteFootprint_vecReadEff st insnLen w false src a)
          (not_inWriteFootprint_varTime a)))
  | vexRound w kind dst src1 src2 imm =>
    exact sameMemPost_of_no_write_both (fun st a => by
      dsimp only [instEffectsBase]
      apply not_inWriteFootprint_ite_nil
      cases kind with
      | roundss | roundsd =>
        exact not_inWriteFootprint_append (not_inWriteFootprint_xmmReadEff st insnLen _ false src2 a)
          (not_inWriteFootprint_varTime a)
      | roundps | roundpd =>
        exact not_inWriteFootprint_append (not_inWriteFootprint_vecReadEff st insnLen w false src2 a)
          (not_inWriteFootprint_varTime a))
  -- 11 Wave 2B memory-writing instructions
  | vexMoveStore w kind addr src => exact readMem_vexMoveStore w kind addr src insnLen s m₂ hp
  | vexMovdFromXmm dst src =>
    dsimp only [execInstPure, execInstWithSvc]; dsimp only [evalVexMovdFromXmm]; simp only [setMem_cpu, setMem_readXmm, setMem_rip]
    by_cases hc : s.cpu.avxEnabled = true
    · simp only [hc, Bool.not_true, Bool.false_eq_true, ↓reduceIte]
      close_swb_rm hp, s, m₂, dst, OpSize.D32, insnLen
    · have hcF := Bool.eq_false_iff.mpr hc
      simp only [hcF, Bool.not_false, ↓reduceIte]; exact sameMemPost_refl _ _
  | vexMovqFromXmm dst src =>
    dsimp only [execInstPure, execInstWithSvc]; dsimp only [evalVexMovqFromXmm]; simp only [setMem_cpu, setMem_readXmm, setMem_rip]
    by_cases hc : s.cpu.avxEnabled = true
    · simp only [hc, Bool.not_true, Bool.false_eq_true, ↓reduceIte]
      close_swb_rm hp, s, m₂, dst, OpSize.Q64, insnLen
    · have hcF := Bool.eq_false_iff.mpr hc
      simp only [hcF, Bool.not_false, ↓reduceIte]; exact sameMemPost_refl _ _
  | vexMovqStore addr src =>
    dsimp only [execInstPure, execInstWithSvc]; dsimp only [evalVexMovqStore]; simp only [setMem_cpu, setMem_readXmm, setMem_rip]
    by_cases hc : s.cpu.avxEnabled = true
    · simp only [hc, Bool.not_true, Bool.false_eq_true, ↓reduceIte]
      close_swb_op hp, m₂, (evalAddr s addr insnLen), OpSize.Q64
    · have hcF := Bool.eq_false_iff.mpr hc
      simp only [hcF, Bool.not_false, ↓reduceIte]; exact sameMemPost_refl _ _
  | vexMovScalarStore isSd addr src =>
    dsimp only [execInstPure, execInstWithSvc]; dsimp only [evalVexMovScalarStore]; simp only [setMem_cpu, setMem_readXmm, setMem_rip]
    by_cases hc : s.cpu.avxEnabled = true
    · simp only [hc, Bool.not_true, Bool.false_eq_true, ↓reduceIte]
      cases isSd with
      | false => simp only [Bool.false_eq_true, ↓reduceIte]; close_swb_op hp, m₂, (evalAddr s addr insnLen), OpSize.D32
      | true  => simp only [↓reduceIte]; close_swb_op hp, m₂, (evalAddr s addr insnLen), OpSize.Q64
    · have hcF := Bool.eq_false_iff.mpr hc
      simp only [hcF, Bool.not_false, ↓reduceIte]; exact sameMemPost_refl _ _
  | vexHalfMemStore op addr src =>
    dsimp only [execInstPure, execInstWithSvc]; dsimp only [evalVexHalfMemStore]; simp only [setMem_cpu, setMem_readXmm, setMem_rip]
    by_cases hc : s.cpu.avxEnabled = true
    · simp only [hc, Bool.not_true, Bool.false_eq_true, ↓reduceIte]
      close_swb_op hp, m₂, (evalAddr s addr insnLen), OpSize.Q64
    · have hcF := Bool.eq_false_iff.mpr hc
      simp only [hcF, Bool.not_false, ↓reduceIte]; exact sameMemPost_refl _ _
  | vexPextr w dst src imm =>
    dsimp only [execInstPure, execInstWithSvc]; dsimp only [evalVexPextr]; simp only [setMem_cpu, setMem_readXmm, setMem_rip]
    by_cases hc : s.cpu.avxEnabled = true
    · simp only [hc, Bool.not_true, Bool.false_eq_true, ↓reduceIte]
      cases dst with
      | reg _ | reg8 _ => cases w <;> exact sameMemPost_refl _ _
      | mem addr =>
        cases w with
        | b8  => simp only [writePextrDst]; close_swb_op hp, m₂, (evalAddr s addr insnLen), OpSize.B8
        | w16 => simp only [writePextrDst]; close_swb_op hp, m₂, (evalAddr s addr insnLen), OpSize.W16
        | d32 => simp only [writePextrDst]; close_swb_op hp, m₂, (evalAddr s addr insnLen), OpSize.D32
        | q64 => simp only [writePextrDst]; close_swb_op hp, m₂, (evalAddr s addr insnLen), OpSize.Q64
    · have hcF := Bool.eq_false_iff.mpr hc
      simp only [hcF, Bool.not_false, ↓reduceIte]; exact sameMemPost_refl _ _
  | vexExtractps dst src imm =>
    dsimp only [execInstPure, execInstWithSvc]; dsimp only [evalVexExtractps]; simp only [setMem_cpu, setMem_readXmm, setMem_rip]
    by_cases hc : s.cpu.avxEnabled = true
    · simp only [hc, Bool.not_true, Bool.false_eq_true, ↓reduceIte]
      cases dst with
      | reg _ | reg8 _ => exact sameMemPost_refl _ _
      | mem addr => simp only [writePextrDst]; close_swb_op hp, m₂, (evalAddr s addr insnLen), OpSize.D32
    · have hcF := Bool.eq_false_iff.mpr hc
      simp only [hcF, Bool.not_false, ↓reduceIte]; exact sameMemPost_refl _ _
  | vexExtract128 isInt dst src imm => exact readMem_vexExtract128 isInt dst src imm insnLen s m₂ hp
  | vexMaskmovStore w kind addr mask src => exact readMem_vexMaskmovStore w kind addr mask src insnLen s m₂ hp
  | vcvtps2ph w dst src imm => exact readMem_vcvtps2ph w dst src imm insnLen s m₂ hp
  -- Wave 3A: all 19 constructors perform zero memory writes
  | aesRound _ _ src | aesImc _ src | aesKeygenAssist _ src _
  | vaesImc _ src | vaesKeygenAssist _ src _ | pclmulqdq _ src _
  | shaOp _ _ src | sha1Rnds4 _ src _ | gf2p8Affine _ _ src _ | gf2p8Mul _ src =>
    all_goals exact sameMemPost_of_no_write_both (fun st a =>
      not_inWriteFootprint_ite_xmmReadEff _ st insnLen 16 _ src a)
  | vaesRound w _ _ _ src2 | vpclmulqdq w _ _ src2 _
  | vgf2p8Affine w _ _ _ src2 _ | vgf2p8Mul w _ _ src2 =>
    all_goals exact sameMemPost_of_no_write_both (fun st a =>
      not_inWriteFootprint_ite_vecReadEff _ st insnLen w false src2 a)
  | rdrand _ _ | rdseed _ _ | rdtsc | rdtscp =>
    all_goals exact sameMemPost_of_no_write_both (fun _ a => not_inWriteFootprint_nil a)
  | cacheFlush kind addr =>
    exact sameMemPost_of_no_write_both (fun st a => by
      dsimp only [instEffectsBase]
      exact not_inWriteFootprint_ite_nil (not_inWriteFootprint_ite_nil
        (fun ⟨_, _, hm, _⟩ => by cases hm with | tail _ h => cases h)))
  -- Wave 3B: VEX opmask & EVEX 128/256/512-bit integer/permute/crypto
  | opmaskBin _ _ _ _ _ | opmaskNot _ _ _ | opmaskShift _ _ _ _ _ | opmaskTest _ _ _ _
  | evexVecMaskCvt _ _ _ _ _ | evexBroadcastGpr _ _ _ _ _ =>
    all_goals exact sameMemPost_of_no_write_both (fun _ a => not_inWriteFootprint_nil a)
  | evexUnary op w _ src _ mask =>
    cases op with
    | vpmovExt ext =>
      exact sameMemPost_of_no_write_both (fun st a =>
        not_inWriteFootprint_ite_evexPartialReadEff _ st insnLen _ _ mask true src a)
    | _ =>
      all_goals exact sameMemPost_of_no_write_both (fun st a =>
        not_inWriteFootprint_ite_evexFullReadEff _ st insnLen w _ mask _ false src a)
  | evexBin op w _ _ src2 mask =>
    cases op with
    | vshiftReg _ =>
      exact sameMemPost_of_no_write_both (fun st a =>
        not_inWriteFootprint_ite_evexPartialReadEff _ st insnLen 16 .b8 mask false src2 a)
    | _ =>
      all_goals exact sameMemPost_of_no_write_both (fun st a =>
        not_inWriteFootprint_ite_evexFullReadEff _ st insnLen w _ mask _ false src2 a)
  | evexBinImm op w _ _ src2 _ mask | evexTernary op w _ _ src2 _ mask =>
    all_goals exact sameMemPost_of_no_write_both (fun st a =>
      not_inWriteFootprint_ite_evexFullReadEff _ st insnLen w _ mask _ false src2 a)
  | evexCmpMask kind w _ _ src2 mask =>
    exact sameMemPost_of_no_write_both (fun st a =>
      not_inWriteFootprint_ite_evexFullReadEff _ st insnLen w kind.elem mask true false src2 a)
  | evexBroadcast op w _ src mask =>
    exact sameMemPost_of_no_write_both (fun st a =>
      not_inWriteFootprint_ite_evexBroadcastReadEff _ st insnLen w.bytes op.memBytes op.maskElem mask src a)
  | opmaskMov sz dst src => exact readMem_opmaskMov sz dst src insnLen s m₂ hp hread
  | evexMove kind w dst src mask => exact readMem_evexMove kind w dst src mask insnLen s m₂ hp
  | evexMovGpr toVec isQ zreg rm => exact readMem_evexMovGpr toVec isQ zreg rm insnLen s m₂ hp
  | evexMovq dst src => exact readMem_evexMovq dst src insnLen s m₂ hp
  | evexLaneXfer isExt op w dst src1 src2 imm mask => exact readMem_evexLaneXfer isExt op w dst src1 src2 imm mask insnLen s m₂ hp
  | evexCompressExpand isComp sz w dst src mask => exact readMem_evexCompressExpand isComp sz w dst src mask insnLen s m₂ hp

/-- **Architectural memory-permission preservation:** across ALL 225 `X86.Instr` constructors,
    `execInstPure` never alters architectural memory permissions (`s.mem.perm`). -/
public theorem execInstPure_preserves_mem_perms (inst : Instr) (insnLen : Nat) (s : State)
    (a : BitVec 64) :
    (execInstPure inst insnLen s).state.mem.perm a = s.mem.perm a := by
  by_cases hsys : inst = .syscall
  · subst hsys; rfl
  · exact (execInstPure_read_footprint_mem inst hsys insnLen s s.mem
      ⟨fun _ => rfl, fun _ => rfl⟩ (fun _ _ => rfl)).2.1 a

private def stateMeta (s : State) : CpuProfile :=
  s.cpu

private theorem writeRmOperand_cpu {s s' : State} {sz : OpSize} {rm : RmOperand}
    {v : BitVec 64} {insnLen : Nat} (h : writeRmOperand s sz rm v insnLen = .ok s') :
    stateMeta s' = stateMeta s := by
  cases rm with
  | reg _ => simp only [writeRmOperand, Except.ok.injEq] at h; subst h; cases sz <;> rfl
  | reg8 _ => simp only [writeRmOperand, Except.ok.injEq] at h; subst h; rfl
  | mem addr =>
    simp only [writeRmOperand] at h
    cases hm : writeOpSize s.mem sz (evalAddr s addr insnLen) v with
    | none => simp [hm] at h
    | some m' => simp only [hm, Except.ok.injEq] at h; subst h; rfl

private theorem writePextrDst_meta {s s' : State} {sz : OpSize} {dst : RmOperand}
    {v : BitVec 64} {insnLen : Nat} (h : writePextrDst s sz dst v insnLen = .ok s') :
    stateMeta s' = stateMeta s := by
  cases dst with
  | reg _ | reg8 _ => simp only [writePextrDst, Except.ok.injEq] at h; subst h; rfl
  | mem addr =>
    simp only [writePextrDst] at h
    cases hm : writeOpSize s.mem sz (evalAddr s addr insnLen) v with
    | none => simp [hm] at h
    | some m' => simp only [hm, Except.ok.injEq] at h; subst h; rfl

private theorem evalResult_pure_cpu (s : State) : stateMeta (EvalResult.pure s).state = stateMeta s := rfl
private theorem setRip_cpu (s : State) (v : BitVec 64) : stateMeta (s.setRip v) = stateMeta s := rfl
private theorem setRFlags_cpu (s : State) (f : RFlags) : stateMeta (s.setRFlags f) = stateMeta s := rfl
private theorem writeReg64_cpu (s : State) (r : Reg64) (v : BitVec 64) :
    stateMeta (s.writeReg64 r v) = stateMeta s := rfl
private theorem setMxcsr_cpu (s : State) (m : BitVec 32) : stateMeta (s.setMxcsr m) = stateMeta s := rfl
private theorem writeRegSize_cpu (s : State) (sz : OpSize) (r : Reg64) (v : BitVec 64) :
    stateMeta (s.writeRegSize sz r v) = stateMeta s := by cases sz <;> rfl
private theorem writeZmm_cpu (s : State) (r : ZmmReg) (v : BitVec 512) :
    stateMeta (s.writeZmm r v) = stateMeta s := by
  dsimp only [CpuState.writeZmm]; cases r.toXmm? <;> rfl
private theorem writeZmmWidth_cpu (w : VecWidth) (r : ZmmReg) (v : BitVec 512) (s : State) :
    stateMeta (writeZmmWidth w r v s) = stateMeta s := by
  cases w <;> simp [writeZmmWidth, writeZmm_cpu]

private theorem evalAlu_cpu (op : AluOp) (sz : OpSize) (dst : RmOperand) (src : Operand)
    (insnLen : Nat) (s : State) : stateMeta (evalAlu op sz dst src insnLen s).state = stateMeta s := by
  cases hd : readRmOperand s sz dst insnLen with
  | error _ => dsimp only [evalAlu]; simp only [hd]; rfl
  | ok a =>
    cases hs : readOperand s sz src insnLen with
    | error _ => dsimp only [evalAlu]; simp only [hd, hs]; rfl
    | ok b =>
      rw [evalAlu_ok_eq hd hs]
      by_cases hwb : (evalAluOp op sz a b s.rflags).2.2.2 = true
      · simp only [hwb, ↓reduceIte]
        cases h : writeRmOperand s sz dst _ insnLen
        · rfl
        · dsimp only []; rw [setRip_cpu, setRFlags_cpu]; exact writeRmOperand_cpu h
      · have hwbF := Bool.eq_false_iff.mpr hwb
        simp only [hwbF, Bool.false_eq_true, ↓reduceIte]; rfl

private theorem evalTest_cpu (sz : OpSize) (lhs : RmOperand) (rhs : Operand)
    (insnLen : Nat) (s : State) : stateMeta (evalTest sz lhs rhs insnLen s).state = stateMeta s := by
  dsimp only [evalTest]
  cases readRmOperand s sz lhs insnLen
  · rfl
  cases readOperand s sz rhs insnLen <;> rfl

private theorem evalBitTest_cpu (op : BitTestOp) (sz : OpSize) (dst : RmOperand)
    (bit : Operand) (insnLen : Nat) (s : State) :
    stateMeta (evalBitTest op sz dst bit insnLen s).state = stateMeta s := by
  cases dst with
  | reg r =>
    dsimp only [evalBitTest]
    cases readOperand s sz bit insnLen
    · rfl
    · dsimp only
      by_cases hbt : (op == .bt) = true
      · simp only [hbt, ↓reduceIte]; rfl
      · have hbtF := Bool.eq_false_iff.mpr hbt
        simp only [hbtF, Bool.false_eq_true, ↓reduceIte]; rw [setRip_cpu, setRFlags_cpu, writeRegSize_cpu]
  | reg8 r =>
    dsimp only [evalBitTest]
    cases readOperand s .B8 bit insnLen
    · rfl
    · dsimp only
      by_cases hbt : (op == .bt) = true
      · simp only [hbt, ↓reduceIte]; rfl
      · have hbtF := Bool.eq_false_iff.mpr hbt
        simp only [hbtF, Bool.false_eq_true, ↓reduceIte]; rfl
  | mem addr =>
    rw [evalBitTest_mem_eq]; dsimp only
    cases readOpSize s.mem sz (bitTestMemAddr s sz addr bit insnLen)
    · rfl
    · dsimp only
      by_cases hbt : (op == .bt) = true
      · simp only [hbt, ↓reduceIte]; rfl
      · have hbtF := Bool.eq_false_iff.mpr hbt
        simp only [hbtF, Bool.false_eq_true, ↓reduceIte]
        cases writeOpSize s.mem sz (bitTestMemAddr s sz addr bit insnLen) _ <;> rfl

private theorem evalMulDiv_cpu (op : MulDivOp) (sz : OpSize) (src : RmOperand)
    (insnLen : Nat) (s : State) :
    stateMeta (evalMulDiv op sz src insnLen s).state = stateMeta s := by
  dsimp only [evalMulDiv]
  cases readRmOperand s sz src insnLen with
  | error _ => rfl
  | ok rhs =>
    cases op with
    | mul | imul1 => cases sz <;> rfl
    | div =>
      by_cases hz : (rhs == 0#64) = true
      · simp only [hz, ↓reduceIte]; rfl
      · have hzF := Bool.eq_false_iff.mpr hz
        simp only [hzF, Bool.false_eq_true, ↓reduceIte]
        cases sz <;> (dsimp only; split <;> rfl)
    | idiv =>
      by_cases hz : (sInt sz rhs == 0) = true
      · simp only [hz, ↓reduceIte]; rfl
      · have hzF := Bool.eq_false_iff.mpr hz
        simp only [hzF, Bool.false_eq_true, ↓reduceIte]
        cases sz <;> (dsimp only; split <;> rfl)

private theorem evalSseMove128_cpu (kind : SseMoveKind) (dst src : XmmRm) (insnLen : Nat) (s : State) :
    stateMeta (evalSseMove128 kind dst src insnLen s).state = stateMeta s := by
  dsimp only [evalSseMove128]
  cases dst with
  | xmm _ =>
    cases readXmmRm128 s src insnLen (kind == .movaps || kind == .movdqa) <;> rfl
  | mem addr =>
    cases src with
    | mem _ => rfl
    | xmm _ =>
      cases readXmmRm128 s _ insnLen (kind == .movaps || kind == .movdqa) with
      | error _ => rfl
      | ok v =>
        dsimp only
        cases writeMem128 s.mem (evalAddr s addr insnLen) v (kind == .movaps || kind == .movdqa) <;> rfl

private theorem evalMovScalar_cpu (isF64 : Bool) (dst src : XmmRm) (insnLen : Nat) (s : State) :
    stateMeta (evalMovScalar isF64 dst src insnLen s).state = stateMeta s := by
  dsimp only [evalMovScalar]
  cases dst with
  | xmm _ =>
    cases src with
    | xmm _ => rfl
    | mem addr => dsimp only; cases readOpSize s.mem (if isF64 then .Q64 else .D32) (evalAddr s addr insnLen) <;> rfl
  | mem addr =>
    cases src with
    | mem _ => rfl
    | xmm _ => dsimp only; cases writeOpSize s.mem (if isF64 then .Q64 else .D32) (evalAddr s addr insnLen) _ <;> rfl

private theorem evalMovqXmm_cpu (dst src : XmmRm) (insnLen : Nat) (s : State) :
    stateMeta (evalMovqXmm dst src insnLen s).state = stateMeta s := by
  dsimp only [evalMovqXmm]
  cases dst with
  | xmm _ => cases readXmmRm64 s src insnLen <;> rfl
  | mem addr =>
    cases src with
    | mem _ => rfl
    | xmm _ =>
      cases readXmmRm64 s _ insnLen with
      | error _ => rfl
      | ok v => dsimp only; cases writeOpSize s.mem .Q64 (evalAddr s addr insnLen) v <;> rfl

private theorem evalUnary_cpu (op : UnaryOp) (sz : OpSize) (dst : RmOperand)
    (insnLen : Nat) (s : State) : stateMeta (evalUnary op sz dst insnLen s).state = stateMeta s := by
  dsimp only [evalUnary]
  cases readRmOperand s sz dst insnLen
  · rfl
  dsimp only []
  split
  · rfl
  · rename_i s' h; rw [evalResult_pure_cpu, setRip_cpu, setRFlags_cpu]; exact writeRmOperand_cpu h

private theorem evalShift_cpu (op : ShiftOp) (sz : OpSize) (dst : RmOperand) (cnt : ShiftCount)
    (insnLen : Nat) (s : State) : stateMeta (evalShift op sz dst cnt insnLen s).state = stateMeta s := by
  dsimp only [evalShift]
  cases readRmOperand s sz dst insnLen
  · rfl
  dsimp only []
  by_cases hc : ((readShiftCount s cnt &&& (if sz == .Q64 then 63 else 31)) == 0) = true
  · rw [ite_eq_left hc]
    split
    · rfl
    · rename_i s' h; rw [evalResult_pure_cpu, setRip_cpu]; exact writeRmOperand_cpu h
  · rw [ite_eq_right hc]
    split
    · rfl
    · rename_i s' h; rw [setRip_cpu, setRFlags_cpu]; exact writeRmOperand_cpu h

private theorem evalShldShrd_cpu (isLeft : Bool) (sz : OpSize) (dst : RmOperand) (src : Reg64)
    (cnt : ShiftCount) (insnLen : Nat) (s : State) :
    stateMeta (evalShldShrd isLeft sz dst src cnt insnLen s).state = stateMeta s := by
  dsimp only [evalShldShrd]
  cases readRmOperand s sz dst insnLen
  · rfl
  dsimp only []
  by_cases hc0 : ((readShiftCount s cnt &&& (if sz == .Q64 then 63 else 31)) == 0) = true
  · rw [ite_eq_left hc0]
    split
    · rfl
    · rename_i s' h; rw [evalResult_pure_cpu, setRip_cpu]; exact writeRmOperand_cpu h
  · rw [ite_eq_right hc0]
    by_cases hcw : (readShiftCount s cnt &&& (if sz == .Q64 then 63 else 31)) > sz.bits
    · rw [ite_eq_left hcw]
      split
      · rfl
      · rename_i s' h; change stateMeta s' = stateMeta s; exact writeRmOperand_cpu h
    · rw [ite_eq_right hcw]
      split
      · rfl
      · rename_i s' h; rw [setRip_cpu, setRFlags_cpu]; exact writeRmOperand_cpu h

private theorem evalCmpxchg_cpu (sz : OpSize) (dst : RmOperand) (src : RmOperand)
    (insnLen : Nat) (s : State) : stateMeta (evalCmpxchg sz dst src insnLen s).state = stateMeta s := by
  dsimp only [evalCmpxchg]
  cases readRmOperand s sz dst insnLen
  · rfl
  cases readRmOperand s sz src insnLen
  · rfl
  dsimp only []
  split
  · cases h : writeRmOperand s sz dst _ insnLen
    · rfl
    · dsimp only []; rw [evalResult_pure_cpu, setRip_cpu, setRFlags_cpu]; exact writeRmOperand_cpu h
  · cases dst with
    | reg _ | reg8 _ =>
      all_goals
        simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte]
        rw [setRip_cpu, setRFlags_cpu, writeRegSize_cpu]
    | mem _ =>
      dsimp only []
      split
      · rfl
      · rw [setRip_cpu, setRFlags_cpu, writeRegSize_cpu]

private theorem evalXadd_cpu (sz : OpSize) (dst : RmOperand) (src : RmOperand)
    (insnLen : Nat) (s : State) : stateMeta (evalXadd sz dst src insnLen s).state = stateMeta s := by
  dsimp only [evalXadd]
  cases readRmOperand s sz dst insnLen
  · rfl
  cases readRmOperand s sz src insnLen
  · rfl
  dsimp only []
  cases dst with
  | mem addr =>
    dsimp only []
    cases h1 : writeRmOperand s sz (.mem addr) _ insnLen with
    | error _ => rfl
    | ok s1 =>
      dsimp only []
      cases h2 : writeRmOperand s1 sz src _ insnLen with
      | error _ => rfl
      | ok s2 =>
        dsimp only []; rw [evalResult_pure_cpu, setRip_cpu, setRFlags_cpu]
        exact (writeRmOperand_cpu h2).trans (writeRmOperand_cpu h1)
  | reg r =>
    dsimp only []
    cases h1 : writeRmOperand s sz src _ insnLen with
    | error _ => rfl
    | ok s1 =>
      dsimp only []
      cases h2 : writeRmOperand s1 sz (.reg r) _ insnLen with
      | error _ => rfl
      | ok s2 =>
        dsimp only []; rw [evalResult_pure_cpu, setRip_cpu, setRFlags_cpu]
        exact (writeRmOperand_cpu h2).trans (writeRmOperand_cpu h1)
  | reg8 r =>
    dsimp only []
    cases h1 : writeRmOperand s sz src _ insnLen with
    | error _ => rfl
    | ok s1 =>
      dsimp only []
      cases h2 : writeRmOperand s1 sz (.reg8 r) _ insnLen with
      | error _ => rfl
      | ok s2 =>
        dsimp only []; rw [evalResult_pure_cpu, setRip_cpu, setRFlags_cpu]
        exact (writeRmOperand_cpu h2).trans (writeRmOperand_cpu h1)

private theorem stateMeta_ite_not {c : Bool} {s : State} {msg : String} {r : EvalResult LinuxOsState LinuxVmMeta}
    (h : stateMeta r.state = stateMeta s) :
    stateMeta (if !c then EvalResult.fault s msg else r).state = stateMeta s := by
  cases c with
  | false => rfl
  | true => exact h

private theorem stateMeta_ite {c : Bool} {s : State} {r₁ r₂ : EvalResult LinuxOsState LinuxVmMeta}
    (h₁ : stateMeta r₁.state = stateMeta s) (h₂ : stateMeta r₂.state = stateMeta s) :
    stateMeta (if c then r₁ else r₂).state = stateMeta s := by
  cases c with
  | true => exact h₁
  | false => exact h₂

private theorem execInstPure_preserves_meta (inst : Instr) (insnLen : Nat) (s : State) :
    stateMeta (execInstPure inst insnLen s).state = stateMeta s := by
  cases inst with
  | movabs _ _ | jmpRel _ | jccRel _ _ | syscall | hlt | ud2 | int3 | nop | pause
  | cld | std | fence _ | prefetch _ _ | prefetchw _
  | pmovmskb _ _ | sseShiftImm _ _ _ | pextrw _ _ _ | cpuid =>
    all_goals rfl
  | lea sz _ _ | bswap sz _ => all_goals cases sz <;> rfl
  | signExt op => cases op <;> rfl
  | alu op sz dst src => exact evalAlu_cpu op sz dst src insnLen s
  | lockAlu op sz addr src => exact evalAlu_cpu op sz (.mem addr) src insnLen s
  | unary op sz dst => exact evalUnary_cpu op sz dst insnLen s
  | lockIncDec op sz addr => exact evalUnary_cpu op sz (.mem addr) insnLen s
  | shift op sz dst cnt => exact evalShift_cpu op sz dst cnt insnLen s
  | shld sz dst src cnt => exact evalShldShrd_cpu true sz dst src cnt insnLen s
  | shrd sz dst src cnt => exact evalShldShrd_cpu false sz dst src cnt insnLen s
  | cmpxchg sz dst src => exact evalCmpxchg_cpu sz dst src insnLen s
  | lockCmpxchg sz addr src => exact evalCmpxchg_cpu sz (.mem addr) src insnLen s
  | xadd sz dst src => exact evalXadd_cpu sz dst src insnLen s
  | lockXadd sz addr src => exact evalXadd_cpu sz (.mem addr) src insnLen s
  | mov sz dst src =>
    dsimp only [execInstPure, execInstWithSvc]
    cases readOperand s sz src insnLen
    · rfl
    · dsimp only []
      cases h : writeRmOperand s sz dst _ insnLen
      · rfl
      · dsimp only []; rw [evalResult_pure_cpu, setRip_cpu]; exact writeRmOperand_cpu h
  | setcc _ dst =>
    dsimp only [execInstPure, execInstWithSvc]
    cases h : writeRmOperand s .B8 dst _ insnLen
    · rfl
    · dsimp only []; rw [evalResult_pure_cpu, setRip_cpu]; exact writeRmOperand_cpu h
  | pop sz dst =>
    dsimp only [execInstPure, execInstWithSvc]
    cases readOpSize s.mem sz (s.readReg64 .rsp)
    · rfl
    · dsimp only []
      cases h : writeRmOperand (s.writeReg64 .rsp _) sz dst _ insnLen
      · rfl
      · dsimp only []; rw [evalResult_pure_cpu, setRip_cpu]
        exact (writeRmOperand_cpu h).trans (writeReg64_cpu ..)
  | movdFromXmm dst _ =>
    dsimp only [execInstPure, execInstWithSvc]
    cases h : writeRmOperand s .D32 dst _ insnLen
    · rfl
    · dsimp only []; rw [evalResult_pure_cpu, setRip_cpu]; exact writeRmOperand_cpu h
  | movqFromXmm dst _ =>
    dsimp only [execInstPure, execInstWithSvc]
    cases h : writeRmOperand s .Q64 dst _ insnLen
    · rfl
    · dsimp only []; rw [evalResult_pure_cpu, setRip_cpu]; exact writeRmOperand_cpu h
  | xchg sz dst src =>
    dsimp only [execInstPure, execInstWithSvc]
    cases readRmOperand s sz dst insnLen
    · rfl
    cases readRmOperand s sz src insnLen
    · rfl
    dsimp only []
    cases dst <;> cases src <;> dsimp only [] <;>
      (cases h1 : writeRmOperand s sz _ _ insnLen with
       | error _ => rfl
       | ok s1 =>
         dsimp only []
         cases h2 : writeRmOperand s1 sz _ _ insnLen with
         | error _ => rfl
         | ok s2 =>
           dsimp only []; rw [evalResult_pure_cpu, setRip_cpu]
           exact (writeRmOperand_cpu h2).trans (writeRmOperand_cpu h1))
  | xchgMem sz addr reg =>
    dsimp only [execInstPure, execInstWithSvc]
    cases readRmOperand s sz (.mem addr) insnLen
    · rfl
    cases readRmOperand s sz reg insnLen
    · rfl
    dsimp only []
    cases h1 : writeRmOperand s sz (.mem addr) _ insnLen with
    | error _ => rfl
    | ok s1 =>
      dsimp only []
      cases h2 : writeRmOperand s1 sz reg _ insnLen with
      | error _ => rfl
      | ok s2 =>
        dsimp only []; rw [evalResult_pure_cpu, setRip_cpu]
        exact (writeRmOperand_cpu h2).trans (writeRmOperand_cpu h1)
  | movzx dstSz srcSz _ src | movsx dstSz srcSz _ src =>
    all_goals
      dsimp only [execInstPure, execInstWithSvc]
      cases readRmOperand s srcSz src insnLen with
      | error _ => rfl
      | ok _ => exact writeRegSize_cpu ..
  | movsxd dstSz _ src =>
    dsimp only [execInstPure, execInstWithSvc]
    cases readRmOperand s (if dstSz == .W16 then .W16 else .D32) src insnLen with
    | error _ => rfl
    | ok _ => exact writeRegSize_cpu ..
  | cmovcc cc sz _ src =>
    dsimp only [execInstPure, execInstWithSvc]
    cases readRmOperand s sz src insnLen with
    | error _ => rfl
    | ok _ =>
      dsimp only []
      cases evalCond cc s.rflags with
      | true => simp only [↓reduceIte]; exact writeRegSize_cpu ..
      | false => simp only [Bool.false_eq_true, ↓reduceIte]; cases sz <;> rfl
  | cmpxchg16b addr | lockCmpxchg16b addr =>
    all_goals
      dsimp only [execInstPure, execInstWithSvc, evalCmpxchg16b]
      apply stateMeta_ite_not; apply stateMeta_ite_not; apply stateMeta_ite_not; apply stateMeta_ite_not
      apply stateMeta_ite <;> rfl
  | pushf sz =>
    dsimp only [execInstPure, execInstWithSvc, evalPushf]
    cases writeOpSize s.mem sz (s.readReg64 .rsp - BitVec.ofNat 64 sz.bytes) s.rflags.toBitVec64 <;> rfl
  | popf sz =>
    dsimp only [execInstPure, execInstWithSvc, evalPopf]
    cases readOpSize s.mem sz (s.readReg64 .rsp) with
    | none => rfl
    | some _ => apply stateMeta_ite <;> rfl
  | movbeStore sz addr src =>
    dsimp only [execInstPure, execInstWithSvc, evalMovbeStore]
    apply stateMeta_ite_not
    cases writeOpSize s.mem sz (evalAddr s addr insnLen) (bswapOpSize sz (s.readRegSize sz src)) <;> rfl
  | test sz lhs rhs => exact evalTest_cpu sz lhs rhs insnLen s
  | push sz src =>
    dsimp only [execInstPure, execInstWithSvc]
    cases readOperand s sz src insnLen with
    | error _ => rfl
    | ok v => dsimp only []; cases writeOpSize s.mem sz (s.readReg64 .rsp - BitVec.ofNat 64 sz.bytes) v <;> rfl
  | lahf => dsimp only [execInstPure, execInstWithSvc, evalLahf]; apply stateMeta_ite_not; rfl
  | sahf => dsimp only [execInstPure, execInstWithSvc, evalSahf]; apply stateMeta_ite_not; rfl
  | xgetbv => dsimp only [execInstPure, execInstWithSvc, evalXgetbv]; apply stateMeta_ite_not; apply stateMeta_ite <;> rfl
  | jmpInd target =>
    dsimp only [execInstPure, execInstWithSvc]
    cases readRmOperand s .Q64 target insnLen <;> rfl
  | callRel _ =>
    dsimp only [execInstPure, execInstWithSvc]
    cases writeOpSize s.mem .Q64 (s.readReg64 .rsp - 8#64) (s.rip + BitVec.ofNat 64 insnLen) <;> rfl
  | callInd target =>
    dsimp only [execInstPure, execInstWithSvc]
    cases readRmOperand s .Q64 target insnLen with
    | error _ => rfl
    | ok _ => cases writeOpSize s.mem .Q64 (s.readReg64 .rsp - 8#64) (s.rip + BitVec.ofNat 64 insnLen) <;> rfl
  | ret _ =>
    dsimp only [execInstPure, execInstWithSvc]
    cases readOpSize s.mem .Q64 (s.readReg64 .rsp) <;> rfl
  | movs sz _ =>
    dsimp only [execInstPure, execInstWithSvc]
    apply stateMeta_ite; · rfl
    cases readOpSize s.mem sz (s.readReg64 .rsi) with
    | none => rfl
    | some v => dsimp only []; cases writeOpSize s.mem sz (s.readReg64 .rdi) v with | none => rfl | some _ => dsimp only []; apply stateMeta_ite <;> rfl
  | stos sz _ =>
    dsimp only [execInstPure, execInstWithSvc]
    apply stateMeta_ite; · rfl
    cases writeOpSize s.mem sz (s.readReg64 .rdi) (s.readRegSize sz .rax) with
    | none => rfl
    | some _ => apply stateMeta_ite <;> rfl
  | scas sz _ =>
    dsimp only [execInstPure, execInstWithSvc]
    apply stateMeta_ite; · rfl
    cases readOpSize s.mem sz (s.readReg64 .rdi) with
    | none => rfl
    | some _ => apply stateMeta_ite <;> rfl
  | cmps sz _ =>
    dsimp only [execInstPure, execInstWithSvc]
    apply stateMeta_ite; · rfl
    cases readOpSize s.mem sz (s.readReg64 .rsi) with
    | none => rfl
    | some _ => cases readOpSize s.mem sz (s.readReg64 .rdi) with | none => rfl | some _ => apply stateMeta_ite <;> rfl
  | movbeLoad sz dst addr =>
    dsimp only [execInstPure, execInstWithSvc, evalMovbeLoad]
    apply stateMeta_ite_not
    cases readOpSize s.mem sz (evalAddr s addr insnLen)
    · rfl
    · dsimp only []; rw [evalResult_pure_cpu, setRip_cpu, writeRegSize_cpu]
  | lods sz pfx =>
    dsimp only [execInstPure, execInstWithSvc, evalLods]
    apply stateMeta_ite; · rfl
    cases readOpSize s.mem sz (s.readReg64 .rsi)
    · rfl
    · dsimp only []; apply stateMeta_ite
      · rw [evalResult_pure_cpu, setRip_cpu, writeReg64_cpu, writeReg64_cpu, writeRegSize_cpu]
      · rw [evalResult_pure_cpu, setRip_cpu, writeReg64_cpu, writeRegSize_cpu]
  | imul2 sz _ src =>
    dsimp only [execInstPure, execInstWithSvc, evalImul2, evalImulBin]
    cases readRmOperand s sz src insnLen
    · rfl
    · dsimp only []; rw [setRip_cpu, setRFlags_cpu, writeRegSize_cpu]
  | imul3 sz _ src _ =>
    dsimp only [execInstPure, execInstWithSvc, evalImul3, evalImulBin]
    cases readRmOperand s sz src insnLen
    · rfl
    · dsimp only []; rw [setRip_cpu, setRFlags_cpu, writeRegSize_cpu]
  | bsf sz _ src | bsr sz _ src =>
    all_goals
      dsimp only [execInstPure, execInstWithSvc, evalBitScan]
      cases readRmOperand s sz src insnLen
      · rfl
      · dsimp only []; split
        · rfl
        · rw [setRip_cpu, setRFlags_cpu, writeRegSize_cpu]
  | tzcnt sz _ src | lzcnt sz _ src =>
    all_goals
      dsimp only [execInstPure, execInstWithSvc]
      apply stateMeta_ite
      · dsimp only [evalBitCount]
        cases readRmOperand s sz src insnLen
        · rfl
        · dsimp only []; rw [setRip_cpu, setRFlags_cpu, writeRegSize_cpu]
      · dsimp only [evalBitScan]
        cases readRmOperand s sz src insnLen
        · rfl
        · dsimp only []; split
          · rfl
          · rw [setRip_cpu, setRFlags_cpu, writeRegSize_cpu]
  | popcnt sz _ src =>
    dsimp only [execInstPure, execInstWithSvc]
    apply stateMeta_ite_not
    dsimp only [evalPopcnt]
    cases readRmOperand s sz src insnLen
    · rfl
    · dsimp only []; rw [evalResult_pure_cpu, setRip_cpu, setRFlags_cpu, writeRegSize_cpu]
  | andn sz _ _ src =>
    dsimp only [execInstPure, execInstWithSvc, evalAndn]; apply stateMeta_ite_not
    cases readRmOperand s sz src insnLen with | error _ => rfl | ok _ => exact writeRegSize_cpu ..
  | bextr sz _ src _ =>
    dsimp only [execInstPure, execInstWithSvc, evalBextr]; apply stateMeta_ite_not
    cases readRmOperand s sz src insnLen with | error _ => rfl | ok _ => exact writeRegSize_cpu ..
  | blsi sz _ src =>
    dsimp only [execInstPure, execInstWithSvc, evalBlsi]; apply stateMeta_ite_not
    cases readRmOperand s sz src insnLen with | error _ => rfl | ok _ => exact writeRegSize_cpu ..
  | blsmsk sz _ src =>
    dsimp only [execInstPure, execInstWithSvc, evalBlsmsk]; apply stateMeta_ite_not
    cases readRmOperand s sz src insnLen with | error _ => rfl | ok _ => exact writeRegSize_cpu ..
  | blsr sz _ src =>
    dsimp only [execInstPure, execInstWithSvc, evalBlsr]; apply stateMeta_ite_not
    cases readRmOperand s sz src insnLen with | error _ => rfl | ok _ => exact writeRegSize_cpu ..
  | bzhi sz _ src _ =>
    dsimp only [execInstPure, execInstWithSvc, evalBzhi]; apply stateMeta_ite_not
    cases readRmOperand s sz src insnLen with | error _ => rfl | ok _ => exact writeRegSize_cpu ..
  | mulx sz _ _ src =>
    dsimp only [execInstPure, execInstWithSvc, evalMulx]; apply stateMeta_ite_not
    cases readRmOperand s sz src insnLen with
    | error _ => rfl
    | ok _ => rw [evalResult_pure_cpu, setRip_cpu, writeRegSize_cpu, writeRegSize_cpu]
  | pdep sz _ _ src =>
    dsimp only [execInstPure, execInstWithSvc, evalPdep]; apply stateMeta_ite_not
    cases readRmOperand s sz src insnLen with | error _ => rfl | ok _ => exact writeRegSize_cpu ..
  | pext sz _ _ src =>
    dsimp only [execInstPure, execInstWithSvc, evalPext]; apply stateMeta_ite_not
    cases readRmOperand s sz src insnLen with | error _ => rfl | ok _ => exact writeRegSize_cpu ..
  | rorx sz _ src _ =>
    dsimp only [execInstPure, execInstWithSvc, evalRorx]; apply stateMeta_ite_not
    cases readRmOperand s sz src insnLen with | error _ => rfl | ok _ => exact writeRegSize_cpu ..
  | shlx sz _ src _ | shrx sz _ src _ | sarx sz _ src _ =>
    all_goals
      dsimp only [execInstPure, execInstWithSvc, evalShiftX]; apply stateMeta_ite_not
      cases readRmOperand s sz src insnLen with | error _ => rfl | ok _ => exact writeRegSize_cpu ..
  | adcx sz _ src | adox sz _ src =>
    all_goals
      dsimp only [execInstPure, execInstWithSvc, evalAdcxAdox]; apply stateMeta_ite_not
      cases readRmOperand s sz src insnLen with | error _ => rfl | ok _ => exact writeRegSize_cpu ..
  | mulDiv op sz src => exact evalMulDiv_cpu op sz src insnLen s
  | bitTest op sz dst bit => exact evalBitTest_cpu op sz dst bit insnLen s
  | lockBitTest op sz addr bit => exact evalBitTest_cpu op sz (.mem addr) bit insnLen s
  | movdToXmm _ src =>
    dsimp only [execInstPure, execInstWithSvc]
    cases readRmOperand s .D32 src insnLen <;> rfl
  | movqToXmm _ src =>
    dsimp only [execInstPure, execInstWithSvc]
    cases readRmOperand s .Q64 src insnLen <;> rfl
  | sseBitwise _ _ src =>
    dsimp only [execInstPure, execInstWithSvc, evalSseBitwise]
    cases readXmmRm128 s src insnLen true <;> rfl
  | ssePackedInt _ _ src =>
    dsimp only [execInstPure, execInstWithSvc, evalSsePackedInt]
    cases readXmmRm128 s src insnLen true <;> rfl
  | sseShuffle _ _ src _ | sseShiftReg _ _ src =>
    all_goals
      dsimp only [execInstPure, execInstWithSvc]
      cases readXmmRm128 s src insnLen true <;> rfl
  | pinsrw _ src _ =>
    dsimp only [execInstPure, execInstWithSvc, evalPinsrw]
    cases readRmOperand s .W16 src insnLen <;> rfl
  | cvtss2sd _ src =>
    dsimp only [execInstPure, execInstWithSvc]; apply stateMeta_ite_not
    cases readXmmRm32 s src insnLen <;> rfl
  | cvtsd2ss _ src =>
    dsimp only [execInstPure, execInstWithSvc]; apply stateMeta_ite_not
    cases readXmmRm64 s src insnLen <;> rfl
  | stmxcsr dst =>
    dsimp only [execInstPure, execInstWithSvc]
    cases writeOpSize s.mem .D32 (evalAddr s dst insnLen) _ <;> rfl
  | ldmxcsr src =>
    dsimp only [execInstPure, execInstWithSvc]
    cases readOpSize s.mem .D32 (evalAddr s src insnLen) with
    | none => rfl
    | some _ =>
      dsimp only []
      apply stateMeta_ite
      · rfl
      · apply stateMeta_ite_not; rfl
  | sseMove128 kind dst src => exact evalSseMove128_cpu kind dst src insnLen s
  | movss dst src => exact evalMovScalar_cpu false dst src insnLen s
  | movsd dst src => exact evalMovScalar_cpu true dst src insnLen s
  | movqXmm dst src => exact evalMovqXmm_cpu dst src insnLen s
  | sseFpBin _ w _ src =>
    dsimp only [execInstPure, execInstWithSvc, evalSseFpBin]; apply stateMeta_ite_not
    cases w with | f32 => dsimp only []; cases readXmmRm32 s src insnLen <;> rfl | f64 => dsimp only []; cases readXmmRm64 s src insnLen <;> rfl
  | sseFpSqrt w _ src =>
    dsimp only [execInstPure, execInstWithSvc, evalSseFpSqrt]; apply stateMeta_ite_not
    cases w with | f32 => dsimp only []; cases readXmmRm32 s src insnLen <;> rfl | f64 => dsimp only []; cases readXmmRm64 s src insnLen <;> rfl
  | sseFpCmp _ w _ src =>
    dsimp only [execInstPure, execInstWithSvc, evalSseFpCmp]; apply stateMeta_ite_not
    cases w with | f32 => dsimp only []; cases readXmmRm32 s src insnLen <;> rfl | f64 => dsimp only []; cases readXmmRm64 s src insnLen <;> rfl
  | cvtsi2s w srcSz _ src =>
    dsimp only [execInstPure, execInstWithSvc, evalCvtSi2S]; apply stateMeta_ite_not
    cases readRmOperand s srcSz src insnLen with | error _ => rfl | ok _ => cases w <;> rfl
  | cvtts2si w _ _ src | cvts2si w _ _ src =>
    all_goals
      dsimp only [execInstPure, execInstWithSvc, evalCvtS2Si]; apply stateMeta_ite_not
      cases w with
      | f32 => dsimp only []; cases readXmmRm32 s src insnLen with | error _ => rfl | ok _ => exact writeRegSize_cpu ..
      | f64 => dsimp only []; cases readXmmRm64 s src insnLen with | error _ => rfl | ok _ => exact writeRegSize_cpu ..
  | sseMovmskFp _ _ _ => rfl
  | ssePackedIntExt _ _ src =>
    dsimp only [execInstPure, execInstWithSvc, evalSsePackedIntExt]; apply stateMeta_ite_not
    cases readXmmRm128 s src insnLen true <;> rfl
  | ssePackedFp _ _ _ src =>
    dsimp only [execInstPure, execInstWithSvc, evalSsePackedFp]; apply stateMeta_ite_not
    cases readXmmRm128 s src insnLen true <;> rfl
  | ssePackedFpCmp _ _ src _ =>
    dsimp only [execInstPure, execInstWithSvc, evalSsePackedFpCmp]; apply stateMeta_ite_not
    cases readXmmRm128 s src insnLen true <;> rfl
  | sseShufFp _ _ src _ =>
    dsimp only [execInstPure, execInstWithSvc, evalSseShufFp]
    cases readXmmRm128 s src insnLen true <;> rfl
  | lddqu _ addr =>
    dsimp only [execInstPure, execInstWithSvc, evalLddqu]; apply stateMeta_ite_not
    cases readMem128 s.mem (evalAddr s addr insnLen) false <;> rfl
  | palignr _ src _ =>
    dsimp only [execInstPure, execInstWithSvc, evalPalignr]; apply stateMeta_ite_not
    cases readXmmRm128 s src insnLen true <;> rfl
  | sseBlendImm _ _ src _ =>
    dsimp only [execInstPure, execInstWithSvc, evalSseBlendImm]; apply stateMeta_ite_not
    cases readXmmRm128 s src insnLen true <;> rfl
  | sseBlendVar _ _ src =>
    dsimp only [execInstPure, execInstWithSvc, evalSseBlendVar]; apply stateMeta_ite_not
    cases readXmmRm128 s src insnLen true <;> rfl
  | ptest _ src =>
    dsimp only [execInstPure, execInstWithSvc, evalPtest]; apply stateMeta_ite_not
    cases readXmmRm128 s src insnLen true <;> rfl
  | ssePmovExt _ _ src =>
    dsimp only [execInstPure, execInstWithSvc, evalSsePmovExt]; apply stateMeta_ite_not
    split <;> rfl
  | movnt128 _ addr src =>
    dsimp only [execInstPure, execInstWithSvc, evalMovnt128]
    cases writeMem128 s.mem (evalAddr s addr insnLen) (s.readXmm src) true <;> rfl
  | movntdqa _ addr =>
    dsimp only [execInstPure, execInstWithSvc, evalMovntdqa]; apply stateMeta_ite_not
    cases readMem128 s.mem (evalAddr s addr insnLen) true <;> rfl
  | crc32 _ srcSz _ src =>
    dsimp only [execInstPure, execInstWithSvc, evalCrc32]; apply stateMeta_ite_not
    cases readRmOperand s srcSz src insnLen <;> rfl
  | movnti sz addr src =>
    dsimp only [execInstPure, execInstWithSvc, evalMovnti]
    cases writeOpSize s.mem sz (evalAddr s addr insnLen) (s.readRegSize sz src) <;> rfl
  | pinsr w _ src _ =>
    dsimp only [execInstPure, execInstWithSvc, evalPinsr]; apply stateMeta_ite_not
    cases w <;> (dsimp only []; cases readRmOperand s _ src insnLen <;> rfl)
  | insertps _ src _ =>
    dsimp only [execInstPure, execInstWithSvc, evalInsertps]; apply stateMeta_ite_not
    cases src with
    | xmm _ => rfl
    | mem addr => dsimp only []; cases readOpSize s.mem .D32 (evalAddr s addr insnLen) <;> rfl
  | sseCvt op _ src =>
    dsimp only [execInstPure, execInstWithSvc, evalSseCvt]; apply stateMeta_ite_not
    cases op with
    | cvtps2pd | cvtdq2pd => all_goals dsimp only []; cases readXmmRm64 s src insnLen <;> rfl
    | cvtpd2ps | cvtdq2ps | cvtps2dq | cvttps2dq | cvtpd2dq | cvttpd2dq => all_goals dsimp only []; cases readXmmRm128 s src insnLen true <;> rfl
  | sseRound kind _ src _ =>
    dsimp only [execInstPure, execInstWithSvc, evalSseRound]; apply stateMeta_ite_not; apply stateMeta_ite_not
    cases kind with
    | roundss => dsimp only []; cases readXmmRm32 s src insnLen <;> rfl
    | roundsd => dsimp only []; cases readXmmRm64 s src insnLen <;> rfl
    | roundps | roundpd => all_goals dsimp only []; cases readXmmRm128 s src insnLen true <;> rfl
  | sseFpLane op _ src =>
    dsimp only [execInstPure, execInstWithSvc, evalSseFpLane]
    cases op with
    | movhlps | movlhps => cases src <;> rfl
    | unpcklps | unpckhps | unpcklpd | unpckhpd => cases readXmmRm128 s src insnLen true <;> rfl
    | movshdup | movsldup => apply stateMeta_ite_not; cases readXmmRm128 s src insnLen true <;> rfl
    | movddup => apply stateMeta_ite_not; cases readXmmRm64 s src insnLen <;> rfl
  | sseHalfMem op _ _ =>
    dsimp only [execInstPure, execInstWithSvc, evalSseHalfMem]
    cases op <;> (dsimp only []; split <;> rfl)
  | pextr w dst _ _ =>
    dsimp only [execInstPure, execInstWithSvc, evalPextr]; apply stateMeta_ite_not
    cases w <;> (
      cases h : writePextrDst s _ dst _ insnLen
      · rfl
      · rw [evalResult_pure_cpu, setRip_cpu]; exact writePextrDst_meta h)
  | pextrw41 dst _ _ =>
    dsimp only [execInstPure, execInstWithSvc, evalPextrw41]; apply stateMeta_ite_not
    cases h : writePextrDst s .W16 dst _ insnLen
    · rfl
    · rw [evalResult_pure_cpu, setRip_cpu]; exact writePextrDst_meta h
  | extractps dst _ _ =>
    dsimp only [execInstPure, execInstWithSvc, evalExtractps]; apply stateMeta_ite_not
    cases h : writePextrDst s .D32 dst _ insnLen
    · rfl
    · rw [evalResult_pure_cpu, setRip_cpu]; exact writePextrDst_meta h
  | pcmpStr kind _ src _ =>
    dsimp only [execInstPure, execInstWithSvc, evalPcmpStr]; apply stateMeta_ite_not
    cases readXmmRm128 s src insnLen false
    · rfl
    · cases kind <;> rfl
  -- Wave 2B: AVX / AVX2 / F16C / FMA3 (preserves cpu and kmasks; may update vecHi)
  | vzeroupper => dsimp only [execInstPure, execInstWithSvc, evalVzeroupper]; apply stateMeta_ite_not; rfl
  | vzeroall => dsimp only [execInstPure, execInstWithSvc, evalVzeroall]; apply stateMeta_ite_not; rfl
  | vexMovScalarReg _ _ _ _ => dsimp only [execInstPure, execInstWithSvc, evalVexMovScalarReg]; apply stateMeta_ite_not; rfl
  | vexMovmsk _ _ _ _ => dsimp only [execInstPure, execInstWithSvc, evalVexMovmsk]; apply stateMeta_ite_not; rfl
  | vexShiftImm w _ _ _ _ =>
    dsimp only [execInstPure, execInstWithSvc, evalVexShiftImm]; apply stateMeta_ite_not; cases w <;> rfl
  | vexMoveLoad w kind _ src =>
    dsimp only [execInstPure, execInstWithSvc, evalVexMoveLoad]; apply stateMeta_ite_not
    cases kind <;> cases src <;> dsimp only <;> try rfl
    all_goals cases readVecRm s w.is256 _ _ insnLen <;> cases w <;> rfl
  | vexMoveStore w kind addr src =>
    dsimp only [execInstPure, execInstWithSvc, evalVexMoveStore]; apply stateMeta_ite_not
    cases w with
    | w128 => dsimp only; cases writeMem128 s.mem (evalAddr s addr insnLen) (s.readXmm src) kind.requiresAligned <;> rfl
    | w256 => dsimp only; cases writeMem256 s.mem (evalAddr s addr insnLen) (s.readYmm src) kind.requiresAligned <;> rfl
  | vexMovdToXmm _ src =>
    dsimp only [execInstPure, execInstWithSvc, evalVexMovdToXmm]; apply stateMeta_ite_not
    cases readRmOperand s .D32 src insnLen <;> rfl
  | vexMovdFromXmm dst src =>
    dsimp only [execInstPure, execInstWithSvc, evalVexMovdFromXmm]; apply stateMeta_ite_not
    cases h : writeRmOperand s .D32 dst (((s.readXmm src).extractLsb' 0 32).zeroExtend 64) insnLen
    · rfl
    · rw [evalResult_pure_cpu, setRip_cpu]; exact writeRmOperand_cpu h
  | vexMovqToXmm _ src =>
    dsimp only [execInstPure, execInstWithSvc, evalVexMovqToXmm]; apply stateMeta_ite_not
    cases readRmOperand s .Q64 src insnLen <;> rfl
  | vexMovqFromXmm dst src =>
    dsimp only [execInstPure, execInstWithSvc, evalVexMovqFromXmm]; apply stateMeta_ite_not
    cases h : writeRmOperand s .Q64 dst ((s.readXmm src).extractLsb' 0 64) insnLen
    · rfl
    · rw [evalResult_pure_cpu, setRip_cpu]; exact writeRmOperand_cpu h
  | vexMovqXmm _ src =>
    dsimp only [execInstPure, execInstWithSvc, evalVexMovqXmm]; apply stateMeta_ite_not
    cases readXmmRm64 s src insnLen <;> rfl
  | vexMovqStore addr src =>
    dsimp only [execInstPure, execInstWithSvc, evalVexMovqStore]; apply stateMeta_ite_not
    cases writeOpSize s.mem .Q64 (evalAddr s addr insnLen) ((s.readXmm src).extractLsb' 0 64) <;> rfl
  | vexMovScalarLoad isSd _ addr =>
    dsimp only [execInstPure, execInstWithSvc, evalVexMovScalarLoad]; apply stateMeta_ite_not
    cases isSd with
    | false => simp only [Bool.false_eq_true, ↓reduceIte]; cases readOpSize s.mem .D32 (evalAddr s addr insnLen) <;> rfl
    | true  => simp only [↓reduceIte]; cases readOpSize s.mem .Q64 (evalAddr s addr insnLen) <;> rfl
  | vexMovScalarStore isSd addr _ =>
    dsimp only [execInstPure, execInstWithSvc, evalVexMovScalarStore]; apply stateMeta_ite_not
    cases isSd with
    | false => simp only [Bool.false_eq_true, ↓reduceIte]; cases writeOpSize s.mem .D32 (evalAddr s addr insnLen) _ <;> rfl
    | true  => simp only [↓reduceIte]; cases writeOpSize s.mem .Q64 (evalAddr s addr insnLen) _ <;> rfl
  | vexHalfMemLoad _ _ _ addr =>
    dsimp only [execInstPure, execInstWithSvc, evalVexHalfMemLoad]; apply stateMeta_ite_not
    cases readOpSize s.mem .Q64 (evalAddr s addr insnLen) <;> rfl
  | vexHalfMemStore _ addr _ =>
    dsimp only [execInstPure, execInstWithSvc, evalVexHalfMemStore]; apply stateMeta_ite_not
    cases writeOpSize s.mem .Q64 (evalAddr s addr insnLen) _ <;> rfl
  | vexBitwise w _ _ _ _ src2 =>
    dsimp only [execInstPure, execInstWithSvc, evalVexBitwise]; apply stateMeta_ite_not
    cases readVecRm s w.is256 false src2 insnLen <;> cases w <;> rfl
  | vexPackedInt w _ _ _ src2 =>
    dsimp only [execInstPure, execInstWithSvc, evalVexPackedInt]; apply stateMeta_ite_not
    cases readVecRm s w.is256 false src2 insnLen <;> cases w <;> rfl
  | vexPackedIntExt w _ _ _ src2 =>
    dsimp only [execInstPure, execInstWithSvc, evalVexPackedIntExt]; apply stateMeta_ite_not
    cases readVecRm s w.is256 false src2 insnLen <;> cases w <;> rfl
  | vexShuffle w _ _ src2 _ =>
    dsimp only [execInstPure, execInstWithSvc, evalVexShuffle]; apply stateMeta_ite_not
    cases readVecRm s w.is256 false src2 insnLen <;> cases w <;> rfl
  | vexVarShift w _ _ _ src2 =>
    dsimp only [execInstPure, execInstWithSvc, evalVexVarShift]; apply stateMeta_ite_not
    cases readVecRm s w.is256 false src2 insnLen <;> cases w <;> rfl
  | vexPalignr w _ _ src2 _ =>
    dsimp only [execInstPure, execInstWithSvc, evalVexPalignr]; apply stateMeta_ite_not
    cases readVecRm s w.is256 false src2 insnLen <;> cases w <;> rfl
  | vexBlendImm w _ _ _ src2 _ =>
    dsimp only [execInstPure, execInstWithSvc, evalVexBlendImm]; apply stateMeta_ite_not
    cases readVecRm s w.is256 false src2 insnLen <;> cases w <;> rfl
  | vexBlendVar w _ _ _ src2 _ =>
    dsimp only [execInstPure, execInstWithSvc, evalVexBlendVar]; apply stateMeta_ite_not
    cases readVecRm s w.is256 false src2 insnLen <;> cases w <;> rfl
  | vexPerm w _ _ _ src2 _ =>
    dsimp only [execInstPure, execInstWithSvc, evalVexPerm]; apply stateMeta_ite_not
    cases readVecRm s w.is256 false src2 insnLen <;> cases w <;> rfl
  | vexShufFp w _ _ _ src2 _ =>
    dsimp only [execInstPure, execInstWithSvc, evalVexShufFp]; apply stateMeta_ite_not
    cases readVecRm s w.is256 false src2 insnLen <;> cases w <;> rfl
  | vexTest w _ _ src =>
    dsimp only [execInstPure, execInstWithSvc, evalVexTest]; apply stateMeta_ite_not
    cases readVecRm s w.is256 false src insnLen <;> rfl
  | vexShiftReg w _ _ _ src2 =>
    dsimp only [execInstPure, execInstWithSvc, evalVexShiftReg]; apply stateMeta_ite_not
    cases readXmmRm128 s src2 insnLen false <;> cases w <;> rfl
  | vexPmovExt w _ _ _ =>
    dsimp only [execInstPure, execInstWithSvc, evalVexPmovExt]; apply stateMeta_ite_not
    split
    · rfl
    · cases w <;> rfl
  | vexPinsr w _ _ src2 _ =>
    dsimp only [execInstPure, execInstWithSvc, evalVexPinsr]; apply stateMeta_ite_not
    cases w <;> cases readRmOperand s _ src2 insnLen <;> rfl
  | vexPextr w dst _ _ =>
    dsimp only [execInstPure, execInstWithSvc, evalVexPextr]; apply stateMeta_ite_not
    cases w <;> (
      cases h : writePextrDst s _ dst _ insnLen
      · rfl
      · rw [evalResult_pure_cpu, setRip_cpu]; exact writePextrDst_meta h)
  | vexInsertps _ _ src2 _ =>
    dsimp only [execInstPure, execInstWithSvc, evalVexInsertps]; apply stateMeta_ite_not
    cases src2 with
    | xmm _ => rfl
    | mem addr => dsimp only; cases readOpSize s.mem .D32 (evalAddr s addr insnLen) <;> rfl
  | vexExtractps dst _ _ =>
    dsimp only [execInstPure, execInstWithSvc, evalVexExtractps]; apply stateMeta_ite_not
    cases h : writePextrDst s .D32 dst _ insnLen
    · rfl
    · rw [evalResult_pure_cpu, setRip_cpu]; exact writePextrDst_meta h
  | vexBroadcast w op _ src =>
    dsimp only [execInstPure, execInstWithSvc, evalVexBroadcast]; apply stateMeta_ite_not
    cases op <;> dsimp only
    · cases readXmmRm32 s src insnLen <;> cases w <;> rfl
    · cases readXmmRm64 s src insnLen <;> cases w <;> rfl
    · cases src with | xmm _ => rfl | mem addr => dsimp only; cases readMem128 s.mem (evalAddr s addr insnLen) false <;> rfl
    · cases src with | xmm _ => rfl | mem addr => dsimp only; cases readMem128 s.mem (evalAddr s addr insnLen) false <;> rfl
    · cases readXmmRm8 s src insnLen <;> cases w <;> rfl
    · cases readXmmRm16 s src insnLen <;> cases w <;> rfl
    · cases readXmmRm32 s src insnLen <;> cases w <;> rfl
    · cases readXmmRm64 s src insnLen <;> cases w <;> rfl
  | vexInsert128 _ _ _ src2 _ =>
    dsimp only [execInstPure, execInstWithSvc, evalVexInsert128]; apply stateMeta_ite_not
    cases readXmmRm128 s src2 insnLen false <;> rfl
  | vexExtract128 _ dst _ _ =>
    dsimp only [execInstPure, execInstWithSvc, evalVexExtract128]; apply stateMeta_ite_not
    cases dst with
    | xmm _ => rfl
    | mem addr => dsimp only; cases writeMem128 s.mem (evalAddr s addr insnLen) _ false <;> rfl
  | vexPerm2x128 _ _ _ src2 _ =>
    dsimp only [execInstPure, execInstWithSvc, evalVexPerm2x128]; apply stateMeta_ite_not
    cases readXmmRm256 s src2 insnLen false <;> rfl
  | vexFpLane w op _ _ src2 =>
    dsimp only [execInstPure, execInstWithSvc, evalVexFpLane]; apply stateMeta_ite_not
    cases op with
    | movhlps | movlhps => cases src2 <;> rfl
    | movddup =>
      cases w with
      | w128 => cases readXmmRm64 s src2 insnLen <;> rfl
      | w256 => cases readXmmRm256 s src2 insnLen false <;> rfl
    | movshdup | movsldup | unpcklps | unpckhps | unpcklpd | unpckhpd =>
      cases readVecRm s w.is256 false src2 insnLen <;> cases w <;> rfl
  | vexMaskmovLoad w _ _ _ _ =>
    dsimp only [execInstPure, execInstWithSvc, evalVexMaskmovLoad]; apply stateMeta_ite_not
    split
    · rfl
    · cases w <;> rfl
  | vexMaskmovStore _ _ _ _ _ =>
    dsimp only [execInstPure, execInstWithSvc, evalVexMaskmovStore]; apply stateMeta_ite_not
    split <;> rfl
  | vexScalarFp _ isSd _ _ src2 =>
    dsimp only [execInstPure, execInstWithSvc, evalVexScalarFp]; apply stateMeta_ite_not; apply stateMeta_ite_not
    cases isSd with
    | false => simp only [Bool.false_eq_true, ↓reduceIte]; cases readXmmRm32 s src2 insnLen <;> rfl
    | true  => simp only [↓reduceIte]; cases readXmmRm64 s src2 insnLen <;> rfl
  | vexScalarFpCmp isSd _ _ src2 _ =>
    dsimp only [execInstPure, execInstWithSvc, evalVexScalarFpCmp]; apply stateMeta_ite_not; apply stateMeta_ite_not
    cases isSd with
    | false => simp only [Bool.false_eq_true, ↓reduceIte]; cases readXmmRm32 s src2 insnLen <;> rfl
    | true  => simp only [↓reduceIte]; cases readXmmRm64 s src2 insnLen <;> rfl
  | vexUcomi isSd _ _ src =>
    dsimp only [execInstPure, execInstWithSvc, evalVexUcomi, evalSseFpCmp]; apply stateMeta_ite_not; apply stateMeta_ite_not
    cases isSd with
    | false => simp only [Bool.false_eq_true, ↓reduceIte]; cases readXmmRm32 s src insnLen <;> rfl
    | true  => simp only [↓reduceIte]; cases readXmmRm64 s src insnLen <;> rfl
  | vexScalarCvt op _ _ src2 =>
    dsimp only [execInstPure, execInstWithSvc, evalVexScalarCvt]; apply stateMeta_ite_not; apply stateMeta_ite_not
    cases op with
    | cvtss2sd => dsimp only []; cases readXmmRm32 s src2 insnLen <;> rfl
    | cvtsd2ss => dsimp only []; cases readXmmRm64 s src2 insnLen <;> rfl
  | vexCvtFpToGp isSd _ _ _ src =>
    dsimp only [execInstPure, execInstWithSvc, evalVexCvtFpToGp, evalCvtS2Si]; apply stateMeta_ite_not; apply stateMeta_ite_not
    cases isSd with
    | false => simp only [Bool.false_eq_true, ↓reduceIte]; cases readXmmRm32 s src insnLen with | error _ => rfl | ok _ => exact writeRegSize_cpu ..
    | true  => simp only [↓reduceIte]; cases readXmmRm64 s src insnLen with | error _ => rfl | ok _ => exact writeRegSize_cpu ..
  | vexCvtGpToFp isSd srcSz _ _ src2 =>
    dsimp only [execInstPure, execInstWithSvc, evalVexCvtGpToFp]; apply stateMeta_ite_not; apply stateMeta_ite_not
    cases readRmOperand s srcSz src2 insnLen
    · rfl
    · cases isSd <;> rfl
  | vexPackedFp w _ _ _ _ src2 =>
    dsimp only [execInstPure, execInstWithSvc, evalVexPackedFp]; apply stateMeta_ite_not; apply stateMeta_ite_not
    cases readVecRm s w.is256 false src2 insnLen <;> cases w <;> rfl
  | vexPackedFpCmp w _ _ _ src2 _ =>
    dsimp only [execInstPure, execInstWithSvc, evalVexPackedFpCmp]; apply stateMeta_ite_not; apply stateMeta_ite_not
    cases readVecRm s w.is256 false src2 insnLen <;> cases w <;> rfl
  | vexCvt w op _ src =>
    dsimp only [execInstPure, execInstWithSvc, evalVexCvt]; apply stateMeta_ite_not; apply stateMeta_ite_not
    cases op with
    | cvtps2pd | cvtdq2pd =>
      all_goals
        cases w with
        | w128 => dsimp only []; cases readXmmRm64 s src insnLen <;> rfl
        | w256 => dsimp only []; cases readXmmRm128 s src insnLen false <;> rfl
    | cvtpd2ps | cvtpd2dq | cvttpd2dq | cvtdq2ps | cvtps2dq | cvttps2dq =>
      all_goals dsimp only []; cases readVecRm s w.is256 false src insnLen <;> cases w <;> rfl
  | vexRound w kind _ _ src2 _ =>
    dsimp only [execInstPure, execInstWithSvc, evalVexRound]; apply stateMeta_ite_not; apply stateMeta_ite_not
    cases kind with
    | roundss => dsimp only []; cases readXmmRm32 s src2 insnLen <;> rfl
    | roundsd => dsimp only []; cases readXmmRm64 s src2 insnLen <;> rfl
    | roundps | roundpd => all_goals dsimp only []; cases readVecRm s w.is256 false src2 insnLen <;> cases w <;> rfl
  | vcvtph2ps w _ src =>
    dsimp only [execInstPure, execInstWithSvc, evalVcvtph2ps]; apply stateMeta_ite_not; apply stateMeta_ite_not
    cases w with
    | w128 => dsimp only []; cases readXmmRm64 s src insnLen <;> rfl
    | w256 => dsimp only []; cases readXmmRm128 s src insnLen false <;> rfl
  | vcvtps2ph w dst _ _ =>
    dsimp only [execInstPure, execInstWithSvc, evalVcvtps2ph]; apply stateMeta_ite_not; apply stateMeta_ite_not
    cases w with
    | w128 =>
      dsimp only []
      cases dst with
      | xmm _ => rfl
      | mem addr => dsimp only []; cases writeOpSize s.mem .Q64 (evalAddr s addr insnLen) _ <;> rfl
    | w256 =>
      dsimp only []
      cases dst with
      | xmm _ => rfl
      | mem addr => dsimp only []; cases writeMem128 s.mem (evalAddr s addr insnLen) _ false <;> rfl
  | vexFma _ _ shape _ _ src2 =>
    dsimp only [execInstPure, execInstWithSvc, evalVexFma]; apply stateMeta_ite_not; apply stateMeta_ite_not
    cases shape with
    | ss => dsimp only []; cases readXmmRm32 s src2 insnLen <;> rfl
    | sd => dsimp only []; cases readXmmRm64 s src2 insnLen <;> rfl
    | ps128 | pd128 => all_goals dsimp only []; cases readXmmRm128 s src2 insnLen false <;> rfl
    | ps256 | pd256 => all_goals dsimp only []; cases readXmmRm256 s src2 insnLen false <;> rfl
  -- Wave 3A
  | aesRound _ _ src =>
    dsimp only [execInstPure, execInstWithSvc, evalAesRound]; apply stateMeta_ite_not
    cases readXmmRm128 s src insnLen true <;> rfl
  | aesImc _ src =>
    dsimp only [execInstPure, execInstWithSvc, evalAesImc]; apply stateMeta_ite_not
    cases readXmmRm128 s src insnLen true <;> rfl
  | aesKeygenAssist _ src _ =>
    dsimp only [execInstPure, execInstWithSvc, evalAesKeygenAssist]; apply stateMeta_ite_not
    cases readXmmRm128 s src insnLen true <;> rfl
  | vaesRound w _ _ _ src2 =>
    dsimp only [execInstPure, execInstWithSvc, evalVaesRound]; apply stateMeta_ite_not
    cases readVecRm s (w == .w256) false src2 insnLen <;> cases w <;> rfl
  | vaesImc _ src =>
    dsimp only [execInstPure, execInstWithSvc, evalVaesImc]; apply stateMeta_ite_not
    cases readXmmRm128 s src insnLen false <;> rfl
  | vaesKeygenAssist _ src _ =>
    dsimp only [execInstPure, execInstWithSvc, evalVaesKeygenAssist]; apply stateMeta_ite_not
    cases readXmmRm128 s src insnLen false <;> rfl
  | pclmulqdq _ src _ =>
    dsimp only [execInstPure, execInstWithSvc, evalPclmulqdq]; apply stateMeta_ite_not
    cases readXmmRm128 s src insnLen true <;> rfl
  | vpclmulqdq w _ _ src2 _ =>
    dsimp only [execInstPure, execInstWithSvc, evalVpclmulqdq]; apply stateMeta_ite_not
    cases readVecRm s (w == .w256) false src2 insnLen <;> cases w <;> rfl
  | shaOp _ _ src =>
    dsimp only [execInstPure, execInstWithSvc, evalShaOp]; apply stateMeta_ite_not
    cases readXmmRm128 s src insnLen true <;> rfl
  | sha1Rnds4 _ src _ =>
    dsimp only [execInstPure, execInstWithSvc, evalSha1Rnds4]; apply stateMeta_ite_not
    cases readXmmRm128 s src insnLen true <;> rfl
  | gf2p8Affine _ _ src _ =>
    dsimp only [execInstPure, execInstWithSvc, evalGf2p8Affine]; apply stateMeta_ite_not
    cases readXmmRm128 s src insnLen true <;> rfl
  | gf2p8Mul _ src =>
    dsimp only [execInstPure, execInstWithSvc, evalGf2p8Mul]; apply stateMeta_ite_not
    cases readXmmRm128 s src insnLen true <;> rfl
  | vgf2p8Affine w _ _ _ src2 _ =>
    dsimp only [execInstPure, execInstWithSvc, evalVgf2p8Affine]; apply stateMeta_ite_not
    cases readVecRm s (w == .w256) false src2 insnLen <;> cases w <;> rfl
  | vgf2p8Mul w _ _ src2 =>
    dsimp only [execInstPure, execInstWithSvc, evalVgf2p8Mul]; apply stateMeta_ite_not
    cases readVecRm s (w == .w256) false src2 insnLen <;> cases w <;> rfl
  | rdrand sz _ =>
    dsimp only [execInstPure, execInstWithSvc, evalRdrand]; apply stateMeta_ite_not; exact writeRegSize_cpu ..
  | rdseed sz _ =>
    dsimp only [execInstPure, execInstWithSvc, evalRdseed]; apply stateMeta_ite_not; exact writeRegSize_cpu ..
  | rdtsc => rfl
  | rdtscp => dsimp only [execInstPure, execInstWithSvc, evalRdtscp]; apply stateMeta_ite_not; rfl
  | cacheFlush kind _ =>
    dsimp only [execInstPure, execInstWithSvc, evalCacheFlush]
    apply stateMeta_ite
    · cases kind <;> rfl
    · apply stateMeta_ite_not; rfl
  -- Wave 3B
  | opmaskBin _ _ _ _ _ => dsimp only [execInstPure, execInstWithSvc, evalOpmaskBin]; apply stateMeta_ite_not; rfl
  | opmaskNot _ _ _ => dsimp only [execInstPure, execInstWithSvc, evalOpmaskNot]; apply stateMeta_ite_not; rfl
  | opmaskShift _ _ _ _ _ => dsimp only [execInstPure, execInstWithSvc, evalOpmaskShift]; apply stateMeta_ite_not; rfl
  | opmaskTest _ _ _ _ => dsimp only [execInstPure, execInstWithSvc, evalOpmaskTest]; apply stateMeta_ite_not; rfl
  | opmaskMov sz dst src =>
    dsimp only [execInstPure, execInstWithSvc, evalOpmaskMov]; apply stateMeta_ite_not
    cases src with
    | kreg _ | gpr _ =>
      all_goals
        cases dst with
        | kreg _ | gpr _ => rfl
        | mem _ => dsimp only; split <;> rfl
    | mem _ =>
      dsimp only
      cases readOpSize s.mem sz _ with
      | none => rfl
      | some _ =>
        cases dst with
        | kreg _ | gpr _ => rfl
        | mem _ => dsimp only; split <;> rfl
  | evexMove kind w dst src mask =>
    dsimp only [execInstPure, execInstWithSvc, evalEvexMove]; apply stateMeta_ite_not
    cases dst with
    | reg _ =>
      dsimp only
      cases evexReadFullMem w kind.elem mask true kind.requiresAligned src insnLen s with
      | error _ => rfl
      | ok _ => exact writeZmmWidth_cpu ..
    | mem _ =>
      cases src with
      | mem _ => rfl
      | reg _ => dsimp only; split <;> rfl
  | evexMovGpr toVec isQ zreg rm =>
    dsimp only [execInstPure, execInstWithSvc, evalEvexMovGpr]; apply stateMeta_ite_not
    cases toVec with
    | true =>
      simp only [↓reduceIte]
      cases readRmOperand s (if isQ then .Q64 else .D32) rm insnLen with
      | error _ => rfl
      | ok _ => exact writeZmm_cpu ..
    | false =>
      simp only [Bool.false_eq_true, ↓reduceIte]
      cases hw : writeRmOperand s (if isQ then .Q64 else .D32) rm
          ((s.readZmm zreg).extractLsb' 0 64 &&& opSizeMask (if isQ then .Q64 else .D32)) insnLen with
      | error _ => rfl
      | ok s' => rw [evalResult_pure_cpu, setRip_cpu]; exact writeRmOperand_cpu hw
  | evexMovq dst src =>
    dsimp only [execInstPure, execInstWithSvc, evalEvexMovq]; apply stateMeta_ite_not
    cases dst with
    | reg dr =>
      cases src with
      | reg _ => dsimp only; exact writeZmm_cpu ..
      | mem _ =>
        dsimp only
        cases readOpSize s.mem .Q64 _ with
        | none => rfl
        | some _ => exact writeZmm_cpu ..
    | mem _ =>
      cases src with
      | mem _ => rfl
      | reg _ => dsimp only; split <;> rfl
  | evexUnary _ w dst _ _ _ =>
    dsimp only [execInstPure, execInstWithSvc, evalEvexUnary]; apply stateMeta_ite_not
    split; · rfl
    exact writeZmmWidth_cpu ..
  | evexBin _ w dst _ _ _ =>
    dsimp only [execInstPure, execInstWithSvc, evalEvexBin]; apply stateMeta_ite_not
    split; · rfl
    exact writeZmmWidth_cpu ..
  | evexBinImm _ w dst _ _ _ _ =>
    dsimp only [execInstPure, execInstWithSvc, evalEvexBinImm]; apply stateMeta_ite_not
    split; · rfl
    exact writeZmmWidth_cpu ..
  | evexTernary _ w dst _ _ _ _ =>
    dsimp only [execInstPure, execInstWithSvc, evalEvexTernary]; apply stateMeta_ite_not
    split; · rfl
    exact writeZmmWidth_cpu ..
  | evexBroadcast _ w dst _ _ =>
    dsimp only [execInstPure, execInstWithSvc, evalEvexBroadcast]; apply stateMeta_ite_not
    split; · rfl
    exact writeZmmWidth_cpu ..
  | evexCmpMask _ _ _ _ _ _ =>
    dsimp only [execInstPure, execInstWithSvc, evalEvexCmpMask]; apply stateMeta_ite_not
    split <;> rfl
  | evexVecMaskCvt toMask _ w _ zreg =>
    dsimp only [execInstPure, execInstWithSvc, evalEvexVecMaskCvt]; apply stateMeta_ite_not
    cases toMask with
    | true => simp only [↓reduceIte]; rfl
    | false => simp only [Bool.false_eq_true, ↓reduceIte]; exact writeZmmWidth_cpu ..
  | evexBroadcastGpr _ w dst _ _ =>
    dsimp only [execInstPure, execInstWithSvc, evalEvexBroadcastGpr]; apply stateMeta_ite_not
    exact writeZmmWidth_cpu ..
  | evexLaneXfer isExt op w dst _ _ _ _ =>
    dsimp only [execInstPure, execInstWithSvc, evalEvexLaneXfer]; apply stateMeta_ite_not
    cases isExt with
    | true =>
      simp only [↓reduceIte]
      cases dst with
      | reg _ => dsimp only; exact writeZmmWidth_cpu ..
      | mem _ =>
        dsimp only; split
        · rfl
        · split <;> rfl
    | false =>
      simp only [Bool.false_eq_true, ↓reduceIte]
      cases dst with
      | mem _ => rfl
      | reg _ =>
        dsimp only; split; · rfl
        exact writeZmmWidth_cpu ..
  | evexCompressExpand isComp _ w dst src _ =>
    dsimp only [execInstPure, execInstWithSvc, evalEvexCompressExpand]; apply stateMeta_ite_not
    cases isComp with
    | true =>
      simp only [↓reduceIte]
      cases src with
      | mem _ => rfl
      | reg _ =>
        dsimp only
        cases dst with
        | reg _ => dsimp only; exact writeZmmWidth_cpu ..
        | mem _ =>
          dsimp only; split
          · rfl
          · split <;> rfl
    | false =>
      simp only [Bool.false_eq_true, ↓reduceIte]
      cases dst with
      | mem _ => rfl
      | reg _ =>
        dsimp only; split; · rfl
        exact writeZmmWidth_cpu ..

/-- **Architectural CPU feature-profile preservation:** across ALL 225 `X86.Instr` constructors,
    `execInstPure` never mutates `CpuState.cpu`. -/
public theorem execInstPure_preserves_cpu (inst : Instr) (insnLen : Nat) (s : State) :
    (execInstPure inst insnLen s).state.cpu = s.cpu :=
  execInstPure_preserves_meta inst insnLen s

/-- **Read-footprint completeness (`instEffectsBase`):** across ALL 224 non-`syscall` `X86.Instr`
    constructors, if two states agree on all non-memory fields (`SameNonMem`), share memory
    permissions and `metaReadable` (`SameMemPerms`), and agree on every byte in
    `InReadFootprint (instEffectsBase ...)`, then `execInstPure` produces identical non-memory
    post-state (`SameNonMem`), preserved post-state `SameMemPerms`, identical written memory bytes
    (`SameWrittenBytes`), `undefFlags`, and `undefGpr`. -/
public theorem execInstPure_read_footprint (inst : Instr) (hnot : inst ≠ .syscall) (insnLen : Nat)
    (s₁ s₂ : State) (hnm : SameNonMem s₁ s₂) (hp : SameMemPerms s₁.mem s₂.mem)
    (hread : ∀ a, InReadFootprint (instEffectsBase s₁ (execInstPure inst insnLen s₁).state inst insnLen) a →
      s₁.mem.read8 a = s₂.mem.read8 a) :
    SameNonMem (execInstPure inst insnLen s₁).state (execInstPure inst insnLen s₂).state ∧
    SameMemPerms (execInstPure inst insnLen s₁).state.mem (execInstPure inst insnLen s₂).state.mem ∧
    SameWrittenBytes s₁.mem s₂.mem (execInstPure inst insnLen s₁).state.mem
      (execInstPure inst insnLen s₂).state.mem ∧
    (execInstPure inst insnLen s₁).undefFlags = (execInstPure inst insnLen s₂).undefFlags ∧
    (execInstPure inst insnLen s₁).undefGpr = (execInstPure inst insnLen s₂).undefGpr := by
  have hs2 := eq_setMem_of_sameNonMem hnm
  generalize hm2 : s₂.mem = m₂ at hs2 hp hread
  subst hs2
  have hnon := execInstPure_read_footprint_setMem inst hnot insnLen s₁ m₂ hp hread
  have hmem := execInstPure_read_footprint_mem inst hnot insnLen s₁ m₂ hp hread
  exact ⟨hnon.nonMem, hmem.2.2.2 hp, hmem.1, hnon.undefFlags, hnon.undefGpr⟩

/-! ## 5. Conditional-Branch Alignment & Footprint Fix Regression Theorems -/

/-- `instEffectsBase` for `.jccRel cc disp` emits `[.branch taken]` where `taken` matches the exact
    branch decision of `execInstPure`. -/
public theorem jccRel_branch_sound (cc : CondCode) (disp : BitVec 64) (insnLen : Nat) (s : State) :
    let res := execInstPure (.jccRel cc disp) insnLen s
    let taken := evalCond cc s.rflags
    instEffectsBase s res.state (.jccRel cc disp) insnLen = [.branch taken] ∧
    res.state.rip = if taken then s.rip + BitVec.ofNat 64 insnLen + disp
                    else s.rip + BitVec.ofNat 64 insnLen := by
  dsimp only [instEffectsBase, execInstPure, execInstWithSvc]; simp [EvalResult.pure, CpuState.setRip]

/-- Register-dest `.bitTest` with `.reg8 r` reads `1` byte (matching `evalBitTest`), not `sz.bytes`. -/
theorem bitTest_reg8_read_width_one (op : BitTestOp) (sz : OpSize) (r : Reg8) (addr : MemAddr)
    (insnLen : Nat) (s s' : State) (hcr : s.mem.canRead (evalAddr s addr insnLen) 1 = true) :
    instEffectsBase s s' (.bitTest op sz (.reg8 r) (.mem addr)) insnLen =
      [.memRead (evalAddr s addr insnLen) 1] := by
  dsimp only [instEffectsBase]; simp [opReadEff, memReadEff, hcr]

/-- Register-dest `.bitTest` with `.reg r` reads `sz.bytes` bytes (matching `evalBitTest`). -/
theorem bitTest_reg_read_width_sz (op : BitTestOp) (sz : OpSize) (r : Reg64) (addr : MemAddr)
    (insnLen : Nat) (s s' : State) (hcr : s.mem.canRead (evalAddr s addr insnLen) sz.bytes = true) :
    instEffectsBase s s' (.bitTest op sz (.reg r) (.mem addr)) insnLen =
      [.memRead (evalAddr s addr insnLen) sz.bytes] := by
  dsimp only [instEffectsBase]; simp [opReadEff, memReadEff, hcr]

/-- Mem-mem `.xadd`, `.lockXadd`, and `.xchgMem` emit `.memWrite` to BOTH memory operands. -/
theorem mem_mem_atomic_emits_both_writes (sz : OpSize) (a1 a2 : MemAddr) (insnLen : Nat)
    (s s' : State)
    (hr1 : s.mem.canRead (evalAddr s a1 insnLen) sz.bytes = true)
    (hr2 : s.mem.canRead (evalAddr s a2 insnLen) sz.bytes = true)
    (hw1 : s.mem.canWrite (evalAddr s a1 insnLen) sz.bytes = true)
    (hw2 : s.mem.canWrite (evalAddr s a2 insnLen) sz.bytes = true) :
    let ea1 := evalAddr s a1 insnLen
    let ea2 := evalAddr s a2 insnLen
    let expected := [.memRead ea1 sz.bytes, .memRead ea2 sz.bytes,
                     .memWrite ea1 sz.bytes, .memWrite ea2 sz.bytes]
    instEffectsBase s s' (.xadd sz (.mem a1) (.mem a2)) insnLen = expected ∧
    instEffectsBase s s' (.lockXadd sz a1 (.mem a2)) insnLen = expected ∧
    instEffectsBase s s' (.xchgMem sz a1 (.mem a2)) insnLen = expected := by
  dsimp only [instEffectsBase]; simp [memWriteEff, hr1, hr2, hw1, hw2]

/-- `.lockAlu .cmp` never emits any `.memWrite` event (matching `evalAlu .cmp` `writeBack = false`). -/
theorem lockAlu_cmp_emits_no_memWrite (sz : OpSize) (addr : MemAddr) (src : Operand)
    (insnLen : Nat) (s s' : State) (a : BitVec 64) :
    ¬ InWriteFootprint (instEffectsBase s s' (.lockAlu .cmp sz addr src) insnLen) a := by
  rintro ⟨ea, n, hmem, _⟩
  dsimp only [instEffectsBase] at hmem
  cases hcr : s.mem.canRead (evalAddr s addr insnLen) sz.bytes with
  | false => simp [hcr] at hmem
  | true =>
    simp only [hcr, ↓reduceIte, List.mem_cons, reduceCtorEq, false_or] at hmem
    cases src with
    | reg _ | reg8 _ | imm _ => simp [opReadEff] at hmem
    | mem srcAddr =>
      simp only [opReadEff, memReadEff] at hmem
      cases s.mem.canRead (evalAddr s srcAddr insnLen) sz.bytes <;> simp at hmem

end X86.Testing.Effects.FootprintSoundness
