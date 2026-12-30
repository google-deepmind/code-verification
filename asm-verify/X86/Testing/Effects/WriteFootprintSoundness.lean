/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import X86.Trusted.Linux.Effects

/-!
# Mechanized x86-64 Write-Footprint Consistency Proofs (`X86.Testing.Effects.WriteFootprintSoundness`)

Links `X86.Trusted.Linux.Effects` (`instEffectsBase`, `instEffects`) directly to
`X86.execInstPure` across **all 225** `X86.Instr` constructors so future edits to `Eval.lean`,
`EvalAlu.lean`, `EvalSse.lean`, `EvalSseExt.lean`, `EvalSseFp.lean`, `EvalBmi.lean`,
`EvalAvx.lean`, `EvalAvxFp.lean`, `EvalCrypto.lean`, `EvalOpmask.lean`, `EvalEvex.lean`,
`EvalEvexInt.lean`, or `EvalEvexPerm.lean` cannot silently diverge from `Effects.lean`:
1. **Write-footprint completeness** (`execInstPure_write_footprint`,
   `execInstPure_write_in_instEffects`, `execInstPure_step_write_footprint`): every memory cell
   modified by `execInstPure inst insnLen s` lies inside some `.memWrite ea n` emitted by
   `instEffectsBase` (and `instEffects`).
2. **Shared byte-span, non-memory agreement, & primitive memory helpers** used by
   `X86.Testing.Effects.FootprintSoundness` (read-footprint completeness, permission/CPU
   preservation, and branch-alignment proofs), `ClassicCtLeakSoundness`, and
   `SyscallEffectsSoundness`.
-/

set_option autoImplicit false


namespace X86.Testing.Effects.FootprintSoundness

open X86

/-! ## 1. Byte-Span & Footprint Predicates -/

/-- Address `a` lies in the wrapping `n`-byte span `[ea, ea + n)`. -/
@[expose] public def InSpan (ea : BitVec 64) (n : Nat) (a : BitVec 64) : Prop :=
  ∃ i : Nat, i < n ∧ a = ea + BitVec.ofNat 64 i

/-- Address `a` is covered by some `.memWrite ea n` event in `effs`. -/
@[expose] public def InWriteFootprint (effs : List Effect) (a : BitVec 64) : Prop :=
  ∃ ea n, Effect.memWrite ea n ∈ effs ∧ InSpan ea n a

/-- Address `a` is covered by some `.memRead ea n` event in `effs`. -/
@[expose] public def InReadFootprint (effs : List Effect) (a : BitVec 64) : Prop :=
  ∃ ea n, Effect.memRead ea n ∈ effs ∧ InSpan ea n a

/-- Two memories have identical per-byte permissions and `metaReadable` flags. -/
@[expose] public def SameMemPerms (m₁ m₂ : Memory) : Prop :=
  (∀ a, m₁.perm a = m₂.perm a) ∧ (∀ a, m₁.metaReadable a = m₂.metaReadable a)

/-- Two x86-64 states agree on all non-memory fields. -/
@[expose] public def SameNonMem (s₁ s₂ : State) : Prop :=
  s₁.regs = s₂.regs ∧ s₁.xmms = s₂.xmms ∧ s₁.vecHi = s₂.vecHi ∧ s₁.kmasks = s₂.kmasks ∧
  s₁.rip = s₂.rip ∧ s₁.rflags = s₂.rflags ∧
  s₁.mxcsr = s₂.mxcsr ∧ s₁.fsBase = s₂.fsBase ∧ s₁.gsBase = s₂.gsBase ∧
  s₁.status = s₂.status ∧ s₁.cpu = s₂.cpu ∧ s₁.os = s₂.os

public theorem sameNonMem_self_setMem (s : State) (m : Memory) :
    SameNonMem s (s.setMem m) :=
  ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

public theorem sameNonMem_setMem (s : State) (m₁ m₂ : Memory) :
    SameNonMem (s.setMem m₁) (s.setMem m₂) :=
  ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

public theorem sameNonMem_pure_setMem_setRip (s : State) (m₁ m₂ m₃ : Memory) (rip : BitVec 64) :
    SameNonMem (EvalResult.pure ((s.setMem m₁).setRip rip)).state
               (EvalResult.pure (((s.setMem m₂).setMem m₃).setRip rip)).state ∧
    (EvalResult.pure ((s.setMem m₁).setRip rip)).undefFlags =
      (EvalResult.pure (((s.setMem m₂).setMem m₃).setRip rip)).undefFlags ∧
    (EvalResult.pure ((s.setMem m₁).setRip rip)).undefGpr =
      (EvalResult.pure (((s.setMem m₂).setMem m₃).setRip rip)).undefGpr :=
  ⟨⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩, rfl, rfl⟩

public theorem sameNonMem_pure_setMem_setMxcsr_setRip (s : State) (m₁ m₂ m₃ : Memory)
    (mx : BitVec 32) (rip : BitVec 64) :
    SameNonMem (EvalResult.pure (((s.setMem m₁).setMxcsr mx).setRip rip)).state
               (EvalResult.pure ((((s.setMem m₂).setMem m₃).setMxcsr mx).setRip rip)).state ∧
    (EvalResult.pure (((s.setMem m₁).setMxcsr mx).setRip rip)).undefFlags =
      (EvalResult.pure ((((s.setMem m₂).setMem m₃).setMxcsr mx).setRip rip)).undefFlags ∧
    (EvalResult.pure (((s.setMem m₁).setMxcsr mx).setRip rip)).undefGpr =
      (EvalResult.pure ((((s.setMem m₂).setMem m₃).setMxcsr mx).setRip rip)).undefGpr :=
  ⟨⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩, rfl, rfl⟩

public theorem sameNonMem_writeRegSize_self_setMem (s : State) (m : Memory)
    (sz : OpSize) (r : Reg64) (v : BitVec 64) :
    SameNonMem (s.writeRegSize sz r v) ((s.setMem m).writeRegSize sz r v) := by
  cases sz <;> exact ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

public theorem sameNonMem_writeRegSize_rip (s : State) (m : Memory)
    (sz : OpSize) (r : Reg64) (v rip' : BitVec 64) :
    SameNonMem ((s.writeRegSize sz r v).setRip rip')
      (((s.setMem m).writeRegSize sz r v).setRip rip') := by
  cases sz <;> exact ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

public theorem sameNonMem_writeRegSize_rflags_rip (s : State) (m : Memory)
    (sz : OpSize) (r : Reg64) (v : BitVec 64) (f : RFlags) (rip' : BitVec 64) :
    SameNonMem (((s.writeRegSize sz r v).setRFlags f).setRip rip')
      ((((s.setMem m).writeRegSize sz r v).setRFlags f).setRip rip') := by
  cases sz <;> exact ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

public theorem sameNonMem_writeRegSize2_rip (s : State) (m : Memory)
    (sz : OpSize) (r1 r2 : Reg64) (v1 v2 rip' : BitVec 64) :
    SameNonMem (((s.writeRegSize sz r1 v1).writeRegSize sz r2 v2).setRip rip')
      ((((s.setMem m).writeRegSize sz r1 v1).writeRegSize sz r2 v2).setRip rip') := by
  cases sz <;> exact ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

public theorem eq_setMem_of_sameNonMem {s₁ s₂ : State} (h : SameNonMem s₁ s₂) :
    s₂ = s₁.setMem s₂.mem := by
  rcases h with ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12⟩
  cases s₁; cases s₂
  dsimp only [CpuState.setMem] at *
  subst_vars; rfl

@[local simp] public theorem writeRegSize_mem (s : State) (sz : OpSize) (r : Reg64) (v : BitVec 64) :
    (s.writeRegSize sz r v).mem = s.mem := by
  cases sz <;> rfl

@[local simp] public theorem writeReg64_mem (s : State) (r : Reg64) (v : BitVec 64) :
    (s.writeReg64 r v).mem = s.mem := rfl

@[local simp] public theorem writeReg32_mem (s : State) (r : Reg64) (v : BitVec 32) :
    (s.writeReg32 r v).mem = s.mem := rfl

@[local simp] public theorem writeReg16_mem (s : State) (r : Reg64) (v : BitVec 16) :
    (s.writeReg16 r v).mem = s.mem := rfl

@[local simp] public theorem writeReg8_mem (s : State) (r : Reg8) (v : BitVec 8) :
    (s.writeReg8 r v).mem = s.mem := rfl

@[local simp] public theorem writeXmm_mem (s : State) (r : XmmReg) (v : BitVec 128) :
    (s.writeXmm r v).mem = s.mem := rfl

@[local simp] public theorem setRip_mem (s : State) (v : BitVec 64) :
    (s.setRip v).mem = s.mem := rfl

@[local simp] public theorem setRFlags_mem (s : State) (f : RFlags) :
    (s.setRFlags f).mem = s.mem := rfl

@[local simp] public theorem setMxcsr_mem (s : State) (v : BitVec 32) :
    (s.setMxcsr v).mem = s.mem := rfl

@[local simp] public theorem setStatus_mem (s : State) (st : AsmCore.ExecStatus) :
    (s.setStatus st).mem = s.mem := rfl

@[local simp] public theorem fault_mem (s : State) (msg : String) :
    (s.fault msg).mem = s.mem := rfl

@[local simp] public theorem setMem_mem (s : State) (m : Memory) :
    (s.setMem m).mem = m := rfl

@[local simp] public theorem setMem_rflags (s : State) (m : Memory) :
    (s.setMem m).rflags = s.rflags := rfl

@[local simp] public theorem setMem_rip (s : State) (m : Memory) :
    (s.setMem m).rip = s.rip := rfl

@[local simp] public theorem setMem_regs (s : State) (m : Memory) :
    (s.setMem m).regs = s.regs := rfl

@[local simp] public theorem setMem_xmms (s : State) (m : Memory) :
    (s.setMem m).xmms = s.xmms := rfl

@[local simp] public theorem setMem_mxcsr (s : State) (m : Memory) :
    (s.setMem m).mxcsr = s.mxcsr := rfl

@[local simp] public theorem setMem_cpu (s : State) (m : Memory) :
    (s.setMem m).cpu = s.cpu := rfl

@[local simp] public theorem setMem_readReg64 (s : State) (m : Memory) (r : Reg64) :
    (s.setMem m).readReg64 r = s.readReg64 r := rfl

@[local simp] public theorem setMem_readReg32 (s : State) (m : Memory) (r : Reg64) :
    (s.setMem m).readReg32 r = s.readReg32 r := rfl

@[local simp] public theorem setMem_readReg16 (s : State) (m : Memory) (r : Reg64) :
    (s.setMem m).readReg16 r = s.readReg16 r := rfl

@[local simp] public theorem setMem_readReg8 (s : State) (m : Memory) (r : Reg8) :
    (s.setMem m).readReg8 r = s.readReg8 r := rfl

@[local simp] public theorem setMem_readRegSize (s : State) (m : Memory) (sz : OpSize) (r : Reg64) :
    (s.setMem m).readRegSize sz r = s.readRegSize sz r := by cases sz <;> rfl

@[local simp] public theorem setMem_readXmm (s : State) (m : Memory) (r : XmmReg) :
    (s.setMem m).readXmm r = s.readXmm r := rfl

@[local simp] public theorem setMem_readYmm (s : State) (m : Memory) (r : XmmReg) :
    (s.setMem m).readYmm r = s.readYmm r := rfl

@[local simp] public theorem setMem_readVexReg (w : VexWidth) (r : XmmReg) (s : State) (m : Memory) :
    readVexReg w r (s.setMem m) = readVexReg w r s := by cases w <;> rfl

@[local simp] public theorem writeVexWidth_mem (w : VexWidth) (r : XmmReg) (v : BitVec 256) (s : State) :
    (writeVexWidth w r v s).mem = s.mem := by cases w <;> rfl

@[local simp] public theorem writeVexWidth_setMem (w : VexWidth) (r : XmmReg) (v : BitVec 256)
    (s : State) (m : Memory) :
    writeVexWidth w r v (s.setMem m) = (writeVexWidth w r v s).setMem m := by cases w <;> rfl

@[local simp] public theorem writeVexXmm_mem (s : State) (r : XmmReg) (v : BitVec 128) :
    (s.writeVexXmm r v).mem = s.mem := rfl

@[local simp] public theorem writeYmm_mem (s : State) (r : XmmReg) (v : BitVec 256) :
    (s.writeYmm r v).mem = s.mem := rfl

@[local simp] public theorem setMem_readZmm (s : State) (m : Memory) (r : ZmmReg) :
    (s.setMem m).readZmm r = s.readZmm r := by
  dsimp only [CpuState.readZmm]; cases r.toXmm? <;> rfl

@[local simp] public theorem setMem_readKMask (s : State) (m : Memory) (k : KMaskReg) :
    (s.setMem m).readKMask k = s.readKMask k := rfl

@[local simp] public theorem setMem_readZmmWidth (w : VecWidth) (r : ZmmReg) (s : State) (m : Memory) :
    readZmmWidth w r (s.setMem m) = readZmmWidth w r s := by
  dsimp only [readZmmWidth]; rw [setMem_readZmm]

@[local simp] public theorem setMem_evexMaskBit (s : State) (m : Memory) (mask : EvexMask) (i : Nat) :
    evexMaskBit (s.setMem m) mask i = evexMaskBit s mask i := rfl

@[local simp] public theorem setMem_evexAnyActiveMask (s : State) (m : Memory) (mask : EvexMask) (n : Nat) :
    evexAnyActiveMask (s.setMem m) mask n = evexAnyActiveMask s mask n := rfl

@[local simp] public theorem setMem_evexMaskPopcount (s : State) (m : Memory) (mask : EvexMask) (n : Nat) :
    evexMaskPopcount (s.setMem m) mask n = evexMaskPopcount s mask n := rfl

@[local simp] public theorem setMem_applyEvexMask (w : VecWidth) (elem : SseElemSize) (mask : EvexMask)
    (mb comp : BitVec 512) (s : State) (m : Memory) :
    applyEvexMask w elem mask mb comp (s.setMem m) = applyEvexMask w elem mask mb comp s := rfl

@[local simp] public theorem writeZmm_mem (s : State) (r : ZmmReg) (v : BitVec 512) :
    (s.writeZmm r v).mem = s.mem := by
  dsimp only [CpuState.writeZmm]; cases r.toXmm? <;> rfl

@[local simp] public theorem writeZmmWidth_mem (w : VecWidth) (r : ZmmReg) (v : BitVec 512) (s : State) :
    (writeZmmWidth w r v s).mem = s.mem := by
  cases w <;> simp [writeZmmWidth]

@[local simp] public theorem writeKMask_mem (s : State) (k : KMaskReg) (v : BitVec 64) :
    (s.writeKMask k v).mem = s.mem := rfl

@[local simp] public theorem writeZmm_setMem (s : State) (m : Memory) (r : ZmmReg) (v : BitVec 512) :
    (s.setMem m).writeZmm r v = (s.writeZmm r v).setMem m := by
  dsimp only [CpuState.writeZmm]; cases r.toXmm? <;> rfl

@[local simp] public theorem writeZmmWidth_setMem (w : VecWidth) (r : ZmmReg) (v : BitVec 512)
    (s : State) (m : Memory) :
    writeZmmWidth w r v (s.setMem m) = (writeZmmWidth w r v s).setMem m := by
  cases w <;> simp [writeZmmWidth]

@[local simp] public theorem writeKMask_setMem (s : State) (m : Memory) (k : KMaskReg) (v : BitVec 64) :
    (s.setMem m).writeKMask k v = (s.writeKMask k v).setMem m := rfl

@[local simp] public theorem sseElemSize_toOpSize_bytes (e : SseElemSize) :
    e.toOpSize.bytes = e.bytes := by cases e <;> rfl

@[local simp] public theorem vexWidth_beq_w256_true : (VexWidth.w256 == .w256) = true := rfl

@[local simp] public theorem vexWidth_beq_w256_false : (VexWidth.w128 == .w256) = false := rfl

@[local simp] public theorem setMem_evalAddr (s : State) (m : Memory) (addr : MemAddr) (insnLen : Nat) :
    evalAddr (s.setMem m) addr insnLen = evalAddr s addr insnLen := rfl

@[local simp] public theorem setMem_readShiftCount (s : State) (m : Memory) (cnt : ShiftCount) :
    readShiftCount (s.setMem m) cnt = readShiftCount s cnt := by cases cnt <;> rfl

@[local simp] public theorem evalResult_pure_mem (s : State) :
    (EvalResult.pure s).state.mem = s.mem := rfl

@[local simp] public theorem evalResult_fault_mem (s : State) (msg : String) :
    (EvalResult.fault s msg).state.mem = s.mem := rfl

@[local simp] public theorem evalResult_fault_sameNonMem (s : State) (m : Memory) (msg : String) :
    SameNonMem (EvalResult.fault s msg).state (EvalResult.fault (s.setMem m) msg).state :=
  ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

@[local simp] public theorem evalResult_fault_undefFlags (s : State) (msg : String) :
    (EvalResult.fault s msg).undefFlags = RFlagsMask.none := rfl

@[local simp] public theorem evalResult_fault_undefGpr (s : State) (msg : String) :
    (EvalResult.fault s msg).undefGpr = 0#16 := rfl

public theorem inSpan_mono {ea a : BitVec 64} {m n : Nat} (hle : m ≤ n)
    (h : InSpan ea m a) : InSpan ea n a := by
  rcases h with ⟨i, hi, rfl⟩
  exact ⟨i, by omega, rfl⟩

public theorem inSpan_shift {ea a : BitVec 64} {off m n : Nat} (hle : off + m ≤ n)
    (h : InSpan (ea + BitVec.ofNat 64 off) m a) : InSpan ea n a := by
  rcases h with ⟨i, hi, rfl⟩
  refine ⟨off + i, by omega, ?_⟩
  rw [BitVec.add_assoc, ← BitVec.ofNat_add]

private theorem ne_of_not_inSpan {ea a : BitVec 64} {n i : Nat} (hi : i < n)
    (h : ¬ InSpan ea n a) : a ≠ ea + BitVec.ofNat 64 i :=
  fun heq => h ⟨i, hi, heq⟩

private theorem ne_base_of_not_inSpan {ea a : BitVec 64} {n : Nat} (hn : 0 < n)
    (h : ¬ InSpan ea n a) : a ≠ ea := by
  intro heq; apply h; exact ⟨0, hn, by simpa using heq⟩

private theorem inWriteFootprint_append_left {e₁ e₂ : List Effect} {a : BitVec 64}
    (h : InWriteFootprint e₁ a) : InWriteFootprint (e₁ ++ e₂) a := by
  rcases h with ⟨ea, n, hmem, hspan⟩
  exact ⟨ea, n, List.mem_append_left _ hmem, hspan⟩

private theorem inWriteFootprint_cons {e : Effect} {es : List Effect} {a : BitVec 64}
    (h : InWriteFootprint es a) : InWriteFootprint (e :: es) a := by
  rcases h with ⟨ea, n, hmem, hspan⟩
  exact ⟨ea, n, List.mem_cons_of_mem _ hmem, hspan⟩

public theorem inReadFootprint_cons {e : Effect} {es : List Effect} {a : BitVec 64}
    (h : InReadFootprint es a) : InReadFootprint (e :: es) a := by
  rcases h with ⟨ea, n, hmem, hspan⟩
  exact ⟨ea, n, List.mem_cons_of_mem _ hmem, hspan⟩

public theorem inReadFootprint_append_left {e₁ e₂ : List Effect} {a : BitVec 64}
    (h : InReadFootprint e₁ a) : InReadFootprint (e₁ ++ e₂) a := by
  rcases h with ⟨ea, n, hmem, hspan⟩
  exact ⟨ea, n, List.mem_append_left _ hmem, hspan⟩

/-! ## 2. Primitive Write-Footprint & Permission-Preservation Lemmas -/

private theorem write8_cells_ne (m : Memory) (ea a : BitVec 64) (v : BitVec 8)
    (hne : a ≠ ea) : (m.write8 ea v).cells a = m.cells a := by
  simp [AsmCore.Mem.write8, hne]

private theorem write16_cells_outside (m : Memory) (ea a : BitVec 64) (v : BitVec 16)
    (h : ¬ InSpan ea 2 a) : (m.write16 ea v).cells a = m.cells a := by
  simp only [AsmCore.Mem.write16]
  rw [write8_cells_ne _ _ _ _ (ne_of_not_inSpan (i := 1) (by omega) h),
      write8_cells_ne _ _ _ _ (ne_of_not_inSpan (i := 0) (by omega) h)]

private theorem write32_cells_outside (m : Memory) (ea a : BitVec 64) (v : BitVec 32)
    (h : ¬ InSpan ea 4 a) : (m.write32 ea v).cells a = m.cells a := by
  simp only [AsmCore.Mem.write32]
  rw [write8_cells_ne _ _ _ _ (ne_of_not_inSpan (i := 3) (by omega) h),
      write8_cells_ne _ _ _ _ (ne_of_not_inSpan (i := 2) (by omega) h),
      write8_cells_ne _ _ _ _ (ne_of_not_inSpan (i := 1) (by omega) h),
      write8_cells_ne _ _ _ _ (ne_of_not_inSpan (i := 0) (by omega) h)]

private theorem write64_cells_outside (m : Memory) (ea a : BitVec 64) (v : BitVec 64)
    (h : ¬ InSpan ea 8 a) : (m.write64 ea v).cells a = m.cells a := by
  simp only [AsmCore.Mem.write64]
  rw [write8_cells_ne _ _ _ _ (ne_of_not_inSpan (i := 7) (by omega) h),
      write8_cells_ne _ _ _ _ (ne_of_not_inSpan (i := 6) (by omega) h),
      write8_cells_ne _ _ _ _ (ne_of_not_inSpan (i := 5) (by omega) h),
      write8_cells_ne _ _ _ _ (ne_of_not_inSpan (i := 4) (by omega) h),
      write8_cells_ne _ _ _ _ (ne_of_not_inSpan (i := 3) (by omega) h),
      write8_cells_ne _ _ _ _ (ne_of_not_inSpan (i := 2) (by omega) h),
      write8_cells_ne _ _ _ _ (ne_of_not_inSpan (i := 1) (by omega) h),
      write8_cells_ne _ _ _ _ (ne_of_not_inSpan (i := 0) (by omega) h)]

private theorem write128_cells_outside (m : Memory) (ea a : BitVec 64) (v : BitVec 128)
    (h : ¬ InSpan ea 16 a) : (m.write128 ea v).cells a = m.cells a := by
  simp only [AsmCore.Mem.write128]
  rw [write64_cells_outside _ _ _ _ (fun hs => h (inSpan_shift (off := 8) (by omega) hs)),
      write64_cells_outside _ _ _ _ (fun hs => h (inSpan_mono (by omega) hs))]

public theorem writeOpSize_some_canWrite {m m' : Memory} {sz : OpSize} {ea v : BitVec 64}
    (h : writeOpSize m sz ea v = some m') : m.canWrite ea sz.bytes = true := by
  dsimp only [writeOpSize] at h
  cases hw : m.canWrite ea sz.bytes with
  | false => simp [hw] at h
  | true => rfl

private theorem writeOpSize_cells_diff {m m' : Memory} {sz : OpSize} {ea a v : BitVec 64}
    (h : writeOpSize m sz ea v = some m') (hdiff : m'.cells a ≠ m.cells a) :
    InSpan ea sz.bytes a := by
  have hw := writeOpSize_some_canWrite h
  dsimp only [writeOpSize] at h
  simp only [hw, Bool.not_true, Bool.false_eq_true, ↓reduceIte, Option.some.injEq] at h
  subst h
  apply Classical.byContradiction
  intro hnot; apply hdiff
  cases sz with
  | B8 => exact write8_cells_ne m ea a _ (ne_base_of_not_inSpan (by decide) hnot)
  | W16 => exact write16_cells_outside m ea a _ hnot
  | D32 => exact write32_cells_outside m ea a _ hnot
  | Q64 => exact write64_cells_outside m ea a _ hnot

private theorem writeMem128_ok_spec {m m' : Memory} {ea : BitVec 64} {v : BitVec 128}
    {align16 : Bool} (h : writeMem128 m ea v align16 = .ok m') :
    (align16 && (ea &&& 15#64) != 0#64) = false ∧ m.canWrite ea 16 = true ∧
      m' = m.write128 ea v := by
  dsimp only [writeMem128] at h
  cases ha : (align16 && (ea &&& 0xf#64) != 0#64) with
  | true => simp [ha] at h
  | false =>
    simp only [ha, Bool.false_eq_true, ↓reduceIte] at h
    cases hw : m.canWrite ea 16 with
    | false => simp [hw] at h
    | true =>
      simp only [hw, Bool.not_true, Bool.false_eq_true, ↓reduceIte, Except.ok.injEq] at h
      exact ⟨rfl, rfl, h.symm⟩

private theorem writeMem128_cells_diff {m m' : Memory} {ea a : BitVec 64} {v : BitVec 128}
    {align16 : Bool} (h : writeMem128 m ea v align16 = .ok m') (hdiff : m'.cells a ≠ m.cells a) :
    InSpan ea 16 a := by
  rcases writeMem128_ok_spec h with ⟨_, _, rfl⟩
  exact Classical.byContradiction fun hnot => hdiff (write128_cells_outside m ea a v hnot)

private theorem writeMem256_ok_spec {m m' : Memory} {ea : BitVec 64} {v : BitVec 256}
    {align32 : Bool} (h : writeMem256 m ea v align32 = .ok m') :
    (align32 && (ea &&& 31#64) != 0#64) = false ∧ m.canWrite ea 32 = true ∧
      m' = (m.write128 ea (v.extractLsb' 0 128)).write128 (ea + 16#64) (v.extractLsb' 128 128) := by
  dsimp only [writeMem256] at h
  cases ha : (align32 && (ea &&& 0x1f#64) != 0#64) with
  | true => simp [ha] at h
  | false =>
    simp only [ha, Bool.false_eq_true, ↓reduceIte] at h
    cases hw : m.canWrite ea 32 with
    | false => simp [hw] at h
    | true =>
      simp only [hw, Bool.not_true, Bool.false_eq_true, ↓reduceIte, Except.ok.injEq] at h
      exact ⟨rfl, rfl, h.symm⟩

private theorem writeMem256_cells_diff {m m' : Memory} {ea a : BitVec 64} {v : BitVec 256}
    {align32 : Bool} (h : writeMem256 m ea v align32 = .ok m') (hdiff : m'.cells a ≠ m.cells a) :
    InSpan ea 32 a := by
  rcases writeMem256_ok_spec h with ⟨_, _, rfl⟩
  apply Classical.byContradiction
  intro hnot
  have h1 := write128_cells_outside (m.write128 ea (v.extractLsb' 0 128)) (ea + 16#64) a
    (v.extractLsb' 128 128) (fun hs => hnot (inSpan_shift (off := 16) (by omega) hs))
  have h0 := write128_cells_outside m ea a (v.extractLsb' 0 128)
    (fun hs => hnot (inSpan_mono (by omega) hs))
  exact hdiff (h1.trans h0)

private theorem writeMem512_ok_spec {m m' : Memory} {ea : BitVec 64} {v : BitVec 512}
    {align64 : Bool} (h : writeMem512 m ea v align64 = .ok m') :
    (align64 && (ea &&& 63#64) != 0#64) = false ∧ m.canWrite ea 64 = true ∧
      m' = (((m.write128 ea (v.extractLsb' 0 128)).write128 (ea + 16#64) (v.extractLsb' 128 128)).write128
        (ea + 32#64) (v.extractLsb' 256 128)).write128 (ea + 48#64) (v.extractLsb' 384 128) := by
  dsimp only [writeMem512] at h
  cases ha : (align64 && (ea &&& 0x3f#64) != 0#64) with
  | true => simp [ha] at h
  | false =>
    simp only [ha, Bool.false_eq_true, ↓reduceIte] at h
    cases hw : m.canWrite ea 64 with
    | false => simp [hw] at h
    | true =>
      simp only [hw, Bool.not_true, Bool.false_eq_true, ↓reduceIte, Except.ok.injEq] at h
      exact ⟨rfl, rfl, h.symm⟩

private theorem writeMem512_cells_diff {m m' : Memory} {ea a : BitVec 64} {v : BitVec 512}
    {align64 : Bool} (h : writeMem512 m ea v align64 = .ok m') (hdiff : m'.cells a ≠ m.cells a) :
    InSpan ea 64 a := by
  rcases writeMem512_ok_spec h with ⟨_, _, rfl⟩
  apply Classical.byContradiction
  intro hnot
  let m1 := m.write128 ea (v.extractLsb' 0 128)
  let m2 := m1.write128 (ea + 16#64) (v.extractLsb' 128 128)
  let m3 := m2.write128 (ea + 32#64) (v.extractLsb' 256 128)
  have h3 := write128_cells_outside m3 (ea + 48#64) a (v.extractLsb' 384 128)
    (fun hs => hnot (inSpan_shift (off := 48) (by omega) hs))
  have h2 := write128_cells_outside m2 (ea + 32#64) a (v.extractLsb' 256 128)
    (fun hs => hnot (inSpan_shift (off := 32) (by omega) hs))
  have h1 := write128_cells_outside m1 (ea + 16#64) a (v.extractLsb' 128 128)
    (fun hs => hnot (inSpan_shift (off := 16) (by omega) hs))
  have h0 := write128_cells_outside m ea a (v.extractLsb' 0 128)
    (fun hs => hnot (inSpan_mono (by omega) hs))
  exact hdiff (h3.trans (h2.trans (h1.trans h0)))

private theorem writeMemContig512_cells_diff {m m' : Memory} {ea a : BitVec 64} {nBytes : Nat}
    {v : BitVec 512} (h : writeMemContig512 m ea nBytes v = .ok m')
    (hdiff : m'.cells a ≠ m.cells a) :
    m.canWrite ea nBytes = true ∧ InSpan ea nBytes a := by
  dsimp only [writeMemContig512] at h
  split at h
  · exact ⟨(writeMem128_ok_spec h).2.1, writeMem128_cells_diff h hdiff⟩
  · exact ⟨(writeMem256_ok_spec h).2.1, writeMem256_cells_diff h hdiff⟩
  · exact ⟨(writeMem512_ok_spec h).2.1, writeMem512_cells_diff h hdiff⟩
  · simp at h

public theorem write8_perm (m : Memory) (ea a : BitVec 64) (v : BitVec 8) :
    (m.write8 ea v).perm a = m.perm a := by
  by_cases heq : a = ea
  · subst heq
    simp only [AsmCore.Mem.perm, AsmCore.Mem.write8, ↓reduceIte]
    cases hc : m.cells a with
    | none => rfl
    | some c => rcases c with ⟨pv, _⟩; cases pv <;> rfl
  · simp [AsmCore.Mem.perm, AsmCore.Mem.write8, heq]

public theorem write16_perm (m : Memory) (ea a : BitVec 64) (v : BitVec 16) :
    (m.write16 ea v).perm a = m.perm a := by
  simp [AsmCore.Mem.write16, write8_perm]

public theorem write32_perm (m : Memory) (ea a : BitVec 64) (v : BitVec 32) :
    (m.write32 ea v).perm a = m.perm a := by
  simp [AsmCore.Mem.write32, write8_perm]

public theorem write64_perm (m : Memory) (ea a : BitVec 64) (v : BitVec 64) :
    (m.write64 ea v).perm a = m.perm a := by
  simp [AsmCore.Mem.write64, write8_perm]

public theorem writeOpSize_perm {m m' : Memory} {sz : OpSize} {ea v : BitVec 64}
    (h : writeOpSize m sz ea v = some m') (a : BitVec 64) :
    m'.perm a = m.perm a := by
  have hw := writeOpSize_some_canWrite h
  dsimp only [writeOpSize] at h
  simp only [hw, Bool.not_true, Bool.false_eq_true, ↓reduceIte, Option.some.injEq] at h
  subst h
  cases sz with
  | B8 => exact write8_perm m ea a _
  | W16 => exact write16_perm m ea a _
  | D32 => exact write32_perm m ea a _
  | Q64 => exact write64_perm m ea a _

public theorem allPerm_eq_of_perm_eq {m₁ m₂ : Memory} (hp : ∀ a, m₁.perm a = m₂.perm a)
    (p : Option AsmCore.Perm → Bool) (addr : BitVec 64) (n : Nat) :
    m₁.allPerm p addr n = m₂.allPerm p addr n := by
  induction n generalizing addr with
  | zero => rfl
  | succ k ih => simp only [AsmCore.Mem.allPerm, hp addr, ih (addr + 1#64)]

private theorem writeOpSize_canWrite {m m' : Memory} {sz : OpSize} {ea v addr : BitVec 64} {n : Nat}
    (h : writeOpSize m sz ea v = some m') :
    m'.canWrite addr n = m.canWrite addr n := by
  simp only [AsmCore.Mem.canWrite]
  exact allPerm_eq_of_perm_eq (writeOpSize_perm h) _ addr n

private theorem evexWriteMaskedMem_go_write_footprint (elem : SseElemSize) (s : State)
    (va : BitVec 64) (val : BitVec 512) (nLanes : Nat) (kVal : BitVec 64) (a : BitVec 64) :
    ∀ (k i : Nat) (m m' : Memory),
      nLanes - i = k →
      (∀ p, m.perm p = s.mem.perm p) →
      evexWriteMaskedMem.go elem val va nLanes elem.bits kVal i m = .ok m' →
      m'.cells a ≠ m.cells a →
      InWriteFootprint (evexMaskedWriteEff.go s elem va nLanes kVal i) a := by
  intro k
  induction k with
  | zero =>
    intro i m m' hk _ hgo hdiff
    have hge : ¬ (i < nLanes) := by omega
    rw [evexWriteMaskedMem.go.eq_def] at hgo
    simp only [hge, ↓reduceDIte, Except.ok.injEq] at hgo
    exact absurd (congrArg (fun mem => mem.cells a) hgo.symm) hdiff
  | succ k ih =>
    intro i m m' hk hperm hgo hdiff
    have hlt : i < nLanes := by omega
    rw [evexWriteMaskedMem.go.eq_def] at hgo
    rw [evexMaskedWriteEff.go.eq_def]
    simp only [hlt, ↓reduceDIte] at hgo ⊢
    by_cases hm : kVal.getLsbD i = true
    · simp only [hm, ↓reduceIte] at hgo ⊢
      cases hw : writeOpSize m elem.toOpSize (va + BitVec.ofNat 64 (i * elem.bytes))
          ((zmmLane val elem.bits i).zeroExtend 64) with
      | none => simp [hw] at hgo
      | some m1 =>
        simp only [hw] at hgo
        have hcwM : m.canWrite (va + BitVec.ofNat 64 (i * elem.bytes)) elem.bytes = true := by
          simpa only [sseElemSize_toOpSize_bytes] using writeOpSize_some_canWrite hw
        have hcwS : s.mem.canWrite (va + BitVec.ofNat 64 (i * elem.bytes)) elem.bytes = true := by
          have hceq : m.canWrite (va + BitVec.ofNat 64 (i * elem.bytes)) elem.bytes =
              s.mem.canWrite (va + BitVec.ofNat 64 (i * elem.bytes)) elem.bytes := by
            simp only [AsmCore.Mem.canWrite]; exact allPerm_eq_of_perm_eq hperm _ _ _
          exact hceq ▸ hcwM
        simp only [hcwS, ↓reduceIte]
        by_cases hmid : m'.cells a = m1.cells a
        · rw [hmid] at hdiff
          refine ⟨va + BitVec.ofNat 64 (i * elem.bytes), elem.bytes, List.mem_cons_self, ?_⟩
          simpa only [sseElemSize_toOpSize_bytes] using writeOpSize_cells_diff hw hdiff
        · exact inWriteFootprint_cons
            (ih (i + 1) m1 m' (by omega)
              (fun p => (writeOpSize_perm hw p).trans (hperm p)) hgo hmid)
    · have hmF := Bool.eq_false_iff.mpr hm
      simp only [hmF, Bool.false_eq_true, ↓reduceIte] at hgo ⊢
      exact ih (i + 1) m m' (by omega) hperm hgo hdiff

private theorem evexWriteMaskedMem_write_footprint (nBytes : Nat) (elem : SseElemSize)
    (mask : EvexMask) (reqAlign : Bool) (alignMask : BitVec 64) (addr : MemAddr)
    (val : BitVec 512) (insnLen : Nat) (s : State) {m' : Memory} (a : BitVec 64)
    (hw : evexWriteMaskedMem nBytes elem mask reqAlign alignMask addr val insnLen s = .ok m')
    (hdiff : m'.cells a ≠ s.mem.cells a) :
    InWriteFootprint (evexMaskedWriteEff s insnLen nBytes elem mask reqAlign alignMask addr) a := by
  dsimp only [evexWriteMaskedMem] at hw
  dsimp only [evexMaskedWriteEff]
  by_cases ha : (reqAlign && (evalAddr s addr insnLen &&& alignMask) != 0#64) = true
  · simp [ha] at hw
  · have haF := Bool.eq_false_iff.mpr ha
    simp only [haF, Bool.false_eq_true, ↓reduceIte] at hw ⊢
    by_cases hk0 : (mask.mask == .k0) = true
    · simp only [hk0, ↓reduceIte] at hw ⊢
      rcases writeMemContig512_cells_diff hw hdiff with ⟨hcw, hsp⟩
      exact ⟨evalAddr s addr insnLen, nBytes, by simp [memWriteEff, hcw], hsp⟩
    · have hk0F := Bool.eq_false_iff.mpr hk0
      simp only [hk0F, Bool.false_eq_true, ↓reduceIte] at hw ⊢
      by_cases hact : evexAnyActiveMask s mask (nBytes / elem.bytes) = true
      · simp only [hact, Bool.not_true, Bool.false_eq_true, ↓reduceIte]
        exact evexWriteMaskedMem_go_write_footprint elem s (evalAddr s addr insnLen) val
          (nBytes / elem.bytes) (s.readKMask mask.mask) a (nBytes / elem.bytes) 0 s.mem m'
          (Nat.sub_zero _) (fun _ => rfl) hw hdiff
      · have hactF := Bool.eq_false_iff.mpr hact
        have hzero : ∀ j, j < nBytes / elem.bytes → (s.readKMask mask.mask).getLsbD j = false := by
          unfold evexAnyActiveMask at hactF
          simp only [hk0F, Bool.false_eq_true, ↓reduceIte, List.any_eq_false, List.mem_range] at hactF
          intro j hj
          have h := hactF j hj
          cases hbit : (s.readKMask mask.mask).getLsbD j <;> simp_all
        have hnoop : ∀ (k i : Nat) (m : Memory),
            nBytes / elem.bytes - i = k →
            evexWriteMaskedMem.go elem val (evalAddr s addr insnLen) (nBytes / elem.bytes)
              elem.bits (s.readKMask mask.mask) i m = .ok m := by
          intro k; induction k with
          | zero =>
            intro i m hk; have hge : ¬ (i < nBytes / elem.bytes) := by omega
            rw [evexWriteMaskedMem.go.eq_def]; simp [hge]
          | succ k ih =>
            intro i m hk; have hlt : i < nBytes / elem.bytes := by omega
            rw [evexWriteMaskedMem.go.eq_def]; simp [hlt, hzero i hlt]
            exact ih (i + 1) m (by omega)
        rw [hnoop (nBytes / elem.bytes) 0 s.mem (Nat.sub_zero _)] at hw
        injection hw with hm; exact absurd (congrArg (fun mem => mem.cells a) hm.symm) hdiff

private theorem evexCompressExpand_writeDense_cells_diff (sz : SseElemSize) (va : BitVec 64)
    (dense : BitVec 512) (cnt : Nat) (a : BitVec 64) :
    ∀ (rem k : Nat) (m : Memory),
      cnt - k = rem →
      (evalEvexCompressExpand.writeDense sz sz.bits cnt dense va k m).cells a ≠ m.cells a →
      InSpan va (cnt * sz.bytes) a := by
  intro rem
  induction rem with
  | zero =>
    intro k m hrem hdiff
    have hge : ¬ (k < cnt) := by omega
    rw [evalEvexCompressExpand.writeDense.eq_def] at hdiff
    simp only [hge, ↓reduceDIte] at hdiff
    exact absurd rfl hdiff
  | succ rem ih =>
    intro k m hrem hdiff
    have hlt : k < cnt := by omega
    rw [evalEvexCompressExpand.writeDense.eq_def] at hdiff
    simp only [hlt, ↓reduceDIte] at hdiff
    cases hw : writeOpSize m sz.toOpSize (va + BitVec.ofNat 64 (k * sz.bytes))
        ((zmmLane dense sz.bits k).zeroExtend 64) with
    | none => simp [hw] at hdiff
    | some m1 =>
      simp only [hw] at hdiff
      by_cases hmid : (evalEvexCompressExpand.writeDense sz sz.bits cnt dense va (k + 1) m1).cells a = m1.cells a
      · rw [hmid] at hdiff
        have hsp : InSpan (va + BitVec.ofNat 64 (k * sz.bytes)) sz.bytes a := by
          simpa only [sseElemSize_toOpSize_bytes] using writeOpSize_cells_diff hw hdiff
        have hle : k * sz.bytes + sz.bytes ≤ cnt * sz.bytes := by
          simpa [Nat.add_mul, Nat.one_mul] using Nat.mul_le_mul_right sz.bytes (by omega : k + 1 ≤ cnt)
        exact inSpan_shift hle hsp
      · exact ih (k + 1) m1 (by omega) hmid

private theorem writeRmOperand_cells_diff {s s' : State} {sz : OpSize} {rm : RmOperand}
    {v a : BitVec 64} {insnLen : Nat}
    (h : writeRmOperand s sz rm v insnLen = .ok s') (hdiff : s'.mem.cells a ≠ s.mem.cells a) :
    InWriteFootprint (rmWriteEff s insnLen sz.bytes rm) a := by
  cases rm with
  | reg r => simp [writeRmOperand] at h; subst h; simp at hdiff
  | reg8 r => simp [writeRmOperand] at h; subst h; exact absurd rfl hdiff
  | mem addr =>
    simp only [writeRmOperand] at h
    cases hw : writeOpSize s.mem sz (evalAddr s addr insnLen) v with
    | none => simp [hw] at h
    | some m' =>
      simp only [hw, Except.ok.injEq] at h; subst h
      refine ⟨evalAddr s addr insnLen, sz.bytes, ?_, writeOpSize_cells_diff hw hdiff⟩
      simp [rmWriteEff, memWriteEff, writeOpSize_some_canWrite hw]

private theorem writeRmOperand_mem_in_rmRmwEff {s s' : State} {sz : OpSize} {rm : RmOperand}
    {v a : BitVec 64} {insnLen : Nat}
    (hread : ∀ addr, rm = .mem addr → s.mem.canRead (evalAddr s addr insnLen) sz.bytes = true)
    (h : writeRmOperand s sz rm v insnLen = .ok s') (hdiff : s'.mem.cells a ≠ s.mem.cells a) :
    InWriteFootprint (rmRmwEff s insnLen sz.bytes rm) a := by
  cases rm with
  | reg r => simp [writeRmOperand] at h; subst h; simp at hdiff
  | reg8 r => simp [writeRmOperand] at h; subst h; exact absurd rfl hdiff
  | mem addr =>
    simp only [writeRmOperand] at h
    cases hw : writeOpSize s.mem sz (evalAddr s addr insnLen) v with
    | none => simp [hw] at h
    | some m' =>
      simp only [hw, Except.ok.injEq] at h; subst h
      refine ⟨evalAddr s addr insnLen, sz.bytes, ?_, writeOpSize_cells_diff hw hdiff⟩
      simp [rmRmwEff, memRmwEff, hread addr rfl, writeOpSize_some_canWrite hw]

public theorem readOpSize_some_canRead {m : Memory} {sz : OpSize} {ea v : BitVec 64}
    (h : readOpSize m sz ea = some v) : m.canRead ea sz.bytes = true := by
  dsimp only [readOpSize] at h
  cases hr : m.canRead ea sz.bytes with
  | false => simp [hr] at h
  | true => rfl

public theorem readRmOperand_ok_canRead {s : State} {sz : OpSize} {rm : RmOperand}
    {insnLen : Nat} {v : BitVec 64} (h : readRmOperand s sz rm insnLen = .ok v) :
    ∀ addr, rm = .mem addr → s.mem.canRead (evalAddr s addr insnLen) sz.bytes = true := by
  rintro addr rfl
  simp only [readRmOperand] at h
  cases hr : readOpSize s.mem sz (evalAddr s addr insnLen) with
  | none => simp [hr] at h
  | some _ => exact readOpSize_some_canRead hr

public theorem readOperand_ok_canRead {s : State} {sz : OpSize} {op : Operand}
    {insnLen : Nat} {v : BitVec 64} (h : readOperand s sz op insnLen = .ok v) :
    ∀ addr, op = .mem addr → s.mem.canRead (evalAddr s addr insnLen) sz.bytes = true := by
  rintro addr rfl
  simp only [readOperand] at h
  cases hr : readOpSize s.mem sz (evalAddr s addr insnLen) with
  | none => simp [hr] at h
  | some _ => exact readOpSize_some_canRead hr

private theorem readXmmRm128_ok_spec {s : State} {op : XmmRm} {insnLen : Nat} {align16 : Bool}
    {v : BitVec 128} (h : readXmmRm128 s op insnLen align16 = .ok v) :
    match op with
    | .mem addr =>
      let ea := evalAddr s addr insnLen
      (!align16 || (ea &&& 15#64) == 0#64) = true ∧ s.mem.canRead ea 16 = true
    | .xmm _ => True := by
  cases op with
  | xmm _ => trivial
  | mem addr =>
    simp only [readXmmRm128, readMem128] at h
    cases ha : (align16 && (evalAddr s addr insnLen &&& 0xf#64) != 0#64) with
    | true => simp [ha] at h
    | false =>
      simp only [ha, Bool.false_eq_true, ↓reduceIte] at h
      cases hr : s.mem.canRead (evalAddr s addr insnLen) 16 with
      | false => simp [hr] at h
      | true => refine ⟨?_, hr⟩; cases align16 <;> simp_all

/-! ## 3. Universal Write-Footprint Completeness (All 81 `X86.Instr` Constructors) -/

-- Fast non-memory-modifying helpers so large evaluators never unfold arithmetic/FP functions.
private theorem evalTest_mem (sz : OpSize) (lhs : RmOperand) (rhs : Operand) (insnLen : Nat) (s : State) :
    (evalTest sz lhs rhs insnLen s).state.mem = s.mem := by
  dsimp only [evalTest]; cases readRmOperand s sz lhs insnLen <;> cases readOperand s sz rhs insnLen <;> rfl

private theorem evalImulBin_mem (sz : OpSize) (dst : Reg64) (a b : BitVec 64) (insnLen : Nat) (s : State) :
    (evalImulBin sz dst a b insnLen s).state.mem = s.mem := by
  dsimp only [evalImulBin]; simp

private theorem evalImul2_mem (sz : OpSize) (dst : Reg64) (src : RmOperand) (insnLen : Nat) (s : State) :
    (evalImul2 sz dst src insnLen s).state.mem = s.mem := by
  dsimp only [evalImul2]; cases readRmOperand s sz src insnLen <;> simp [evalImulBin_mem]

private theorem evalImul3_mem (sz : OpSize) (dst : Reg64) (src : RmOperand) (imm : BitVec 64)
    (insnLen : Nat) (s : State) : (evalImul3 sz dst src imm insnLen s).state.mem = s.mem := by
  dsimp only [evalImul3]; cases readRmOperand s sz src insnLen <;> simp [evalImulBin_mem]

private theorem evalMulDiv_mem (op : MulDivOp) (sz : OpSize) (src : RmOperand) (insnLen : Nat) (s : State) :
    (evalMulDiv op sz src insnLen s).state.mem = s.mem := by
  dsimp only [evalMulDiv]
  cases readRmOperand s sz src insnLen with
  | error _ => rfl
  | ok _ =>
    cases op with
    | mul | imul1 => cases sz <;> rfl
    | div | idiv =>
      cases sz <;> (dsimp only; split <;> first | rfl | (split <;> first | rfl | (split <;> rfl)))

private theorem evalBitScan_mem (rev : Bool) (sz : OpSize) (dst : Reg64) (src : RmOperand)
    (insnLen : Nat) (s : State) : (evalBitScan rev sz dst src insnLen s).state.mem = s.mem := by
  dsimp only [evalBitScan]
  cases readRmOperand s sz src insnLen with
  | error _ => rfl
  | ok _ => dsimp only; split <;> simp

private theorem evalBitCount_mem (lead : Bool) (sz : OpSize) (dst : Reg64) (src : RmOperand)
    (insnLen : Nat) (s : State) : (evalBitCount lead sz dst src insnLen s).state.mem = s.mem := by
  dsimp only [evalBitCount]; cases readRmOperand s sz src insnLen <;> simp

private theorem evalPopcnt_mem (sz : OpSize) (dst : Reg64) (src : RmOperand)
    (insnLen : Nat) (s : State) : (evalPopcnt sz dst src insnLen s).state.mem = s.mem := by
  dsimp only [evalPopcnt]; cases readRmOperand s sz src insnLen <;> simp

private theorem evalCpuid_mem (insnLen : Nat) (s : State) :
    (evalCpuid insnLen s).state.mem = s.mem := rfl

private theorem evalXgetbv_mem (insnLen : Nat) (s : State) :
    (evalXgetbv insnLen s).state.mem = s.mem := by
  dsimp only [evalXgetbv]; split; · rfl
  split <;> rfl

private theorem evalLahf_mem (insnLen : Nat) (s : State) :
    (evalLahf insnLen s).state.mem = s.mem := by
  dsimp only [evalLahf]; split <;> rfl

private theorem evalSahf_mem (insnLen : Nat) (s : State) :
    (evalSahf insnLen s).state.mem = s.mem := by
  dsimp only [evalSahf]; split <;> rfl

private theorem evalPopf_mem (sz : OpSize) (insnLen : Nat) (s : State) :
    (evalPopf sz insnLen s).state.mem = s.mem := by
  dsimp only [evalPopf]; split <;> (try split) <;> rfl

private theorem evalMovbeLoad_mem (sz : OpSize) (dst : Reg64) (addr : MemAddr)
    (insnLen : Nat) (s : State) : (evalMovbeLoad sz dst addr insnLen s).state.mem = s.mem := by
  dsimp only [evalMovbeLoad]; split; · rfl
  cases readOpSize s.mem sz (evalAddr s addr insnLen) <;> simp

private theorem evalAndn_mem (sz : OpSize) (dst src1 : Reg64) (src2 : RmOperand)
    (insnLen : Nat) (s : State) : (evalAndn sz dst src1 src2 insnLen s).state.mem = s.mem := by
  dsimp only [evalAndn]; split; · rfl
  cases readRmOperand s sz src2 insnLen <;> simp

private theorem evalBextr_mem (sz : OpSize) (dst : Reg64) (src1 : RmOperand) (src2 : Reg64)
    (insnLen : Nat) (s : State) : (evalBextr sz dst src1 src2 insnLen s).state.mem = s.mem := by
  dsimp only [evalBextr]; split; · rfl
  cases readRmOperand s sz src1 insnLen <;> simp

private theorem evalBlsi_mem (sz : OpSize) (dst : Reg64) (src : RmOperand)
    (insnLen : Nat) (s : State) : (evalBlsi sz dst src insnLen s).state.mem = s.mem := by
  dsimp only [evalBlsi]; split; · rfl
  cases readRmOperand s sz src insnLen <;> simp

private theorem evalBlsmsk_mem (sz : OpSize) (dst : Reg64) (src : RmOperand)
    (insnLen : Nat) (s : State) : (evalBlsmsk sz dst src insnLen s).state.mem = s.mem := by
  dsimp only [evalBlsmsk]; split; · rfl
  cases readRmOperand s sz src insnLen <;> simp

private theorem evalBlsr_mem (sz : OpSize) (dst : Reg64) (src : RmOperand)
    (insnLen : Nat) (s : State) : (evalBlsr sz dst src insnLen s).state.mem = s.mem := by
  dsimp only [evalBlsr]; split; · rfl
  cases readRmOperand s sz src insnLen <;> simp

private theorem evalBzhi_mem (sz : OpSize) (dst : Reg64) (src1 : RmOperand) (src2 : Reg64)
    (insnLen : Nat) (s : State) : (evalBzhi sz dst src1 src2 insnLen s).state.mem = s.mem := by
  dsimp only [evalBzhi]; split; · rfl
  cases readRmOperand s sz src1 insnLen <;> simp

private theorem evalMulx_mem (sz : OpSize) (dstHi dstLo : Reg64) (src : RmOperand)
    (insnLen : Nat) (s : State) : (evalMulx sz dstHi dstLo src insnLen s).state.mem = s.mem := by
  dsimp only [evalMulx]; split; · rfl
  cases readRmOperand s sz src insnLen <;> simp

private theorem evalPdep_mem (sz : OpSize) (dst src : Reg64) (mask : RmOperand)
    (insnLen : Nat) (s : State) : (evalPdep sz dst src mask insnLen s).state.mem = s.mem := by
  dsimp only [evalPdep]; split; · rfl
  cases readRmOperand s sz mask insnLen <;> simp

private theorem evalPext_mem (sz : OpSize) (dst src : Reg64) (mask : RmOperand)
    (insnLen : Nat) (s : State) : (evalPext sz dst src mask insnLen s).state.mem = s.mem := by
  dsimp only [evalPext]; split; · rfl
  cases readRmOperand s sz mask insnLen <;> simp

private theorem evalRorx_mem (sz : OpSize) (dst : Reg64) (src : RmOperand) (imm : BitVec 8)
    (insnLen : Nat) (s : State) : (evalRorx sz dst src imm insnLen s).state.mem = s.mem := by
  dsimp only [evalRorx]; split; · rfl
  cases readRmOperand s sz src insnLen <;> simp

private theorem evalShiftX_mem (op : ShiftOp) (sz : OpSize) (dst : Reg64) (src : RmOperand)
    (cnt : Reg64) (insnLen : Nat) (s : State) :
    (evalShiftX op sz dst src cnt insnLen s).state.mem = s.mem := by
  dsimp only [evalShiftX]; split; · rfl
  cases readRmOperand s sz src insnLen <;> simp

private theorem evalAdcxAdox_mem (isOvf : Bool) (sz : OpSize) (dst : Reg64) (src : RmOperand)
    (insnLen : Nat) (s : State) : (evalAdcxAdox isOvf sz dst src insnLen s).state.mem = s.mem := by
  dsimp only [evalAdcxAdox]; split; · rfl
  cases readRmOperand s sz src insnLen <;> simp

private theorem evalLods_mem (sz : OpSize) (pfx : RepPrefix) (insnLen : Nat) (s : State) :
    (evalLods sz pfx insnLen s).state.mem = s.mem := by
  dsimp only [evalLods]; split; · rfl
  cases readOpSize s.mem sz (s.readReg64 .rsi) with
  | none => rfl
  | some _ => dsimp only; split <;> simp

private theorem evalCmpxchg16b_write_footprint (addr : MemAddr) (insnLen : Nat) (s : State)
    (a : BitVec 64) (hdiff : (evalCmpxchg16b addr insnLen s).state.mem.cells a ≠ s.mem.cells a) :
    let ea := evalAddr s addr insnLen
    InWriteFootprint (if s.cpu.cmpxchg16b && (ea &&& 15#64) == 0#64 then memRmwEff s ea 16 else []) a := by
  dsimp only [evalCmpxchg16b] at hdiff
  dsimp only
  cases hc : s.cpu.cmpxchg16b with
  | false => simp [hc] at hdiff
  | true =>
    simp only [hc, Bool.not_true, Bool.false_eq_true, ↓reduceIte, Bool.true_and] at hdiff ⊢
    cases ha : ((evalAddr s addr insnLen &&& 15#64) == 0#64) with
    | false =>
      have ha' : ((evalAddr s addr insnLen &&& 0xf#64) != 0#64) = true := by
        simp only [bne, ha]; rfl
      simp [ha'] at hdiff
    | true =>
      have ha' : ((evalAddr s addr insnLen &&& 0xf#64) != 0#64) = false := by
        simp only [bne, ha]; rfl
      simp only [ha', Bool.false_eq_true, ↓reduceIte] at hdiff
      simp only [↓reduceIte]
      cases hcr : s.mem.canRead (evalAddr s addr insnLen) 16 with
      | false => simp [hcr] at hdiff
      | true =>
        simp only [hcr, Bool.not_true, Bool.false_eq_true, ↓reduceIte] at hdiff
        cases hcw : s.mem.canWrite (evalAddr s addr insnLen) 16 with
        | false => simp [hcw] at hdiff
        | true =>
          simp only [hcw, Bool.not_true, Bool.false_eq_true, ↓reduceIte] at hdiff
          split at hdiff
          · simp only [evalResult_pure_mem, setRip_mem, setRFlags_mem, setMem_mem] at hdiff
            have hsp : InSpan (evalAddr s addr insnLen) 16 a :=
              Classical.byContradiction fun hnot => hdiff (write128_cells_outside s.mem _ a _ hnot)
            refine ⟨evalAddr s addr insnLen, 16, ?_, hsp⟩
            simp [memRmwEff, hcr, hcw]
          · simp at hdiff

private theorem evalSseBitwise_mem (op : SseBitOp) (dst : XmmReg) (src : XmmRm)
    (insnLen : Nat) (s : State) : (evalSseBitwise op dst src insnLen s).state.mem = s.mem := by
  dsimp only [evalSseBitwise]; cases readXmmRm128 s src insnLen true <;> rfl

private theorem evalSsePackedInt_mem (op : SsePackedIntOp) (dst : XmmReg) (src : XmmRm)
    (insnLen : Nat) (s : State) : (evalSsePackedInt op dst src insnLen s).state.mem = s.mem := by
  dsimp only [evalSsePackedInt]; cases readXmmRm128 s src insnLen true <;> rfl

private theorem evalPinsrw_mem (dst : XmmReg) (src : RmOperand) (imm : BitVec 8)
    (insnLen : Nat) (s : State) : (evalPinsrw dst src imm insnLen s).state.mem = s.mem := by
  dsimp only [evalPinsrw]; cases readRmOperand s .W16 src insnLen <;> rfl

private theorem evalSseFpBin_mem (op : SseFpBinOp) (w : SseScalarWidth) (dst : XmmReg) (src : XmmRm)
    (insnLen : Nat) (s : State) : (evalSseFpBin op w dst src insnLen s).state.mem = s.mem := by
  dsimp only [evalSseFpBin]; split; · rfl
  cases w with
  | f32 => cases readXmmRm32 s src insnLen <;> rfl
  | f64 => cases readXmmRm64 s src insnLen <;> rfl

private theorem evalSseFpSqrt_mem (w : SseScalarWidth) (dst : XmmReg) (src : XmmRm)
    (insnLen : Nat) (s : State) : (evalSseFpSqrt w dst src insnLen s).state.mem = s.mem := by
  dsimp only [evalSseFpSqrt]; split; · rfl
  cases w with
  | f32 => cases readXmmRm32 s src insnLen <;> rfl
  | f64 => cases readXmmRm64 s src insnLen <;> rfl

private theorem evalSseFpCmp_mem (ord : Bool) (w : SseScalarWidth) (lhs : XmmReg) (rhs : XmmRm)
    (insnLen : Nat) (s : State) : (evalSseFpCmp ord w lhs rhs insnLen s).state.mem = s.mem := by
  dsimp only [evalSseFpCmp]; split; · rfl
  cases w with
  | f32 => dsimp only; cases readXmmRm32 s rhs insnLen <;> rfl
  | f64 => dsimp only; cases readXmmRm64 s rhs insnLen <;> rfl

private theorem evalCvtSi2S_mem (w : SseScalarWidth) (srcSz : OpSize) (dst : XmmReg)
    (src : RmOperand) (insnLen : Nat) (s : State) :
    (evalCvtSi2S w srcSz dst src insnLen s).state.mem = s.mem := by
  dsimp only [evalCvtSi2S]; split; · rfl
  cases readRmOperand s srcSz src insnLen <;> (try cases w) <;> rfl

private theorem evalCvtS2Si_mem (tr : Bool) (w : SseScalarWidth) (dstSz : OpSize) (dst : Reg64)
    (src : XmmRm) (insnLen : Nat) (s : State) :
    (evalCvtS2Si tr w dstSz dst src insnLen s).state.mem = s.mem := by
  dsimp only [evalCvtS2Si]; split; · rfl
  cases w with
  | f32 => cases readXmmRm32 s src insnLen <;> simp
  | f64 => cases readXmmRm64 s src insnLen <;> simp

private theorem evalSsePackedIntExt_mem (op : SsePackedIntExtOp) (dst : XmmReg) (src : XmmRm)
    (insnLen : Nat) (s : State) : (evalSsePackedIntExt op dst src insnLen s).state.mem = s.mem := by
  dsimp only [evalSsePackedIntExt]; split; · rfl
  cases readXmmRm128 s src insnLen true <;> rfl

private theorem evalSsePackedFp_mem (op : SsePackedFpOp) (w : SsePackedFpWidth) (dst : XmmReg)
    (src : XmmRm) (insnLen : Nat) (s : State) :
    (evalSsePackedFp op w dst src insnLen s).state.mem = s.mem := by
  dsimp only [evalSsePackedFp]; split; · rfl
  cases readXmmRm128 s src insnLen true <;> rfl

private theorem evalSsePackedFpCmp_mem (w : SsePackedFpWidth) (dst : XmmReg) (src : XmmRm)
    (imm : BitVec 8) (insnLen : Nat) (s : State) :
    (evalSsePackedFpCmp w dst src imm insnLen s).state.mem = s.mem := by
  dsimp only [evalSsePackedFpCmp]; split; · rfl
  cases readXmmRm128 s src insnLen true <;> rfl

private theorem evalSseCvt_mem (op : SseCvtOp) (dst : XmmReg) (src : XmmRm) (insnLen : Nat)
    (s : State) : (evalSseCvt op dst src insnLen s).state.mem = s.mem := by
  dsimp only [evalSseCvt]; split; · rfl
  cases op <;> (dsimp only; split <;> rfl)

private theorem evalSseRound_mem (kind : SseRoundKind) (dst : XmmReg) (src : XmmRm) (imm : BitVec 8)
    (insnLen : Nat) (s : State) : (evalSseRound kind dst src imm insnLen s).state.mem = s.mem := by
  dsimp only [evalSseRound]; split; · rfl
  split; · rfl
  cases kind <;> (dsimp only; split <;> rfl)

private theorem evalSseShufFp_mem (isPd : Bool) (dst : XmmReg) (src : XmmRm) (imm : BitVec 8)
    (insnLen : Nat) (s : State) : (evalSseShufFp isPd dst src imm insnLen s).state.mem = s.mem := by
  dsimp only [evalSseShufFp]; cases readXmmRm128 s src insnLen true <;> rfl

private theorem evalSseFpLane_mem (op : SseFpLaneOp) (dst : XmmReg) (src : XmmRm) (insnLen : Nat)
    (s : State) : (evalSseFpLane op dst src insnLen s).state.mem = s.mem := by
  dsimp only [evalSseFpLane]; cases op <;> repeat (first | rfl | split)

private theorem evalLddqu_mem (dst : XmmReg) (addr : MemAddr) (insnLen : Nat) (s : State) :
    (evalLddqu dst addr insnLen s).state.mem = s.mem := by
  dsimp only [evalLddqu]; split; · rfl
  cases readMem128 s.mem (evalAddr s addr insnLen) false <;> rfl

private theorem evalPalignr_mem (dst : XmmReg) (src : XmmRm) (imm : BitVec 8) (insnLen : Nat)
    (s : State) : (evalPalignr dst src imm insnLen s).state.mem = s.mem := by
  dsimp only [evalPalignr]; split; · rfl
  cases readXmmRm128 s src insnLen true <;> rfl

private theorem evalSseBlendImm_mem (op : SseBlendImmOp) (dst : XmmReg) (src : XmmRm)
    (imm : BitVec 8) (insnLen : Nat) (s : State) :
    (evalSseBlendImm op dst src imm insnLen s).state.mem = s.mem := by
  dsimp only [evalSseBlendImm]; split; · rfl
  cases readXmmRm128 s src insnLen true <;> rfl

private theorem evalSseBlendVar_mem (op : SseBlendVarOp) (dst : XmmReg) (src : XmmRm)
    (insnLen : Nat) (s : State) : (evalSseBlendVar op dst src insnLen s).state.mem = s.mem := by
  dsimp only [evalSseBlendVar]; split; · rfl
  cases readXmmRm128 s src insnLen true <;> rfl

private theorem evalPtest_mem (dst : XmmReg) (src : XmmRm) (insnLen : Nat) (s : State) :
    (evalPtest dst src insnLen s).state.mem = s.mem := by
  dsimp only [evalPtest]; split; · rfl
  cases readXmmRm128 s src insnLen true <;> rfl

private theorem evalSsePmovExt_mem (op : SsePmovExtOp) (dst : XmmReg) (src : XmmRm) (insnLen : Nat)
    (s : State) : (evalSsePmovExt op dst src insnLen s).state.mem = s.mem := by
  dsimp only [evalSsePmovExt]; split; · rfl
  cases readPmovExtSrc s op src insnLen <;> rfl

private theorem evalPinsr_mem (w : SseElemWidth) (dst : XmmReg) (src : RmOperand) (imm : BitVec 8)
    (insnLen : Nat) (s : State) : (evalPinsr w dst src imm insnLen s).state.mem = s.mem := by
  dsimp only [evalPinsr]; split; · rfl
  split <;> rfl

private theorem evalInsertps_mem (dst : XmmReg) (src : XmmRm) (imm : BitVec 8) (insnLen : Nat)
    (s : State) : (evalInsertps dst src imm insnLen s).state.mem = s.mem := by
  dsimp only [evalInsertps]; split; · rfl
  split <;> rfl

private theorem evalMovntdqa_mem (dst : XmmReg) (addr : MemAddr) (insnLen : Nat) (s : State) :
    (evalMovntdqa dst addr insnLen s).state.mem = s.mem := by
  dsimp only [evalMovntdqa]; split; · rfl
  cases readMem128 s.mem (evalAddr s addr insnLen) true <;> rfl

private theorem evalCrc32_mem (dstSz srcSz : OpSize) (dst : Reg64) (src : RmOperand) (insnLen : Nat)
    (s : State) : (evalCrc32 dstSz srcSz dst src insnLen s).state.mem = s.mem := by
  dsimp only [evalCrc32]; split; · rfl
  cases readRmOperand s srcSz src insnLen <;> rfl

private theorem evalPcmpStr_mem (kind : PcmpStrKind) (dst : XmmReg) (src : XmmRm) (imm : BitVec 8)
    (insnLen : Nat) (s : State) : (evalPcmpStr kind dst src imm insnLen s).state.mem = s.mem := by
  dsimp only [evalPcmpStr]; split; · rfl
  cases readXmmRm128 s src insnLen false with
  | error _ => rfl
  | ok _ => cases kind <;> rfl

-- Fast Wave 2B non-memory-modifying helpers
private theorem evalVzeroupper_mem (insnLen : Nat) (s : State) :
    (evalVzeroupper insnLen s).state.mem = s.mem := by
  dsimp only [evalVzeroupper]; split <;> rfl

private theorem evalVzeroall_mem (insnLen : Nat) (s : State) :
    (evalVzeroall insnLen s).state.mem = s.mem := by
  dsimp only [evalVzeroall]; split <;> rfl

private theorem evalVexMoveLoad_mem (w : VexWidth) (kind : VexMoveKind) (dst : XmmReg)
    (src : XmmRm) (insnLen : Nat) (s : State) :
    (evalVexMoveLoad w kind dst src insnLen s).state.mem = s.mem := by
  dsimp only [evalVexMoveLoad]; split; · rfl
  cases kind <;> cases src <;> dsimp only <;> try rfl
  all_goals cases readVecRm s w.is256 _ _ insnLen <;> simp [writeVexWidth_mem]

private theorem evalVexMovdToXmm_mem (dst : XmmReg) (src : RmOperand) (insnLen : Nat) (s : State) :
    (evalVexMovdToXmm dst src insnLen s).state.mem = s.mem := by
  dsimp only [evalVexMovdToXmm]; split; · rfl
  cases readRmOperand s .D32 src insnLen <;> rfl

private theorem evalVexMovqToXmm_mem (dst : XmmReg) (src : RmOperand) (insnLen : Nat) (s : State) :
    (evalVexMovqToXmm dst src insnLen s).state.mem = s.mem := by
  dsimp only [evalVexMovqToXmm]; split; · rfl
  cases readRmOperand s .Q64 src insnLen <;> rfl

private theorem evalVexMovqXmm_mem (dst : XmmReg) (src : XmmRm) (insnLen : Nat) (s : State) :
    (evalVexMovqXmm dst src insnLen s).state.mem = s.mem := by
  dsimp only [evalVexMovqXmm]; split; · rfl
  cases readXmmRm64 s src insnLen <;> rfl

private theorem evalVexMovScalarLoad_mem (isSd : Bool) (dst : XmmReg) (addr : MemAddr)
    (insnLen : Nat) (s : State) :
    (evalVexMovScalarLoad isSd dst addr insnLen s).state.mem = s.mem := by
  dsimp only [evalVexMovScalarLoad]; split; · rfl
  cases isSd <;> cases readOpSize s.mem _ (evalAddr s addr insnLen) <;> rfl

private theorem evalVexMovScalarReg_mem (isSd : Bool) (dst src1 src2 : XmmReg) (insnLen : Nat)
    (s : State) : (evalVexMovScalarReg isSd dst src1 src2 insnLen s).state.mem = s.mem := by
  dsimp only [evalVexMovScalarReg]; split <;> rfl

private theorem evalVexHalfMemLoad_mem (op : SseHalfMemOp) (dst src1 : XmmReg) (addr : MemAddr)
    (insnLen : Nat) (s : State) :
    (evalVexHalfMemLoad op dst src1 addr insnLen s).state.mem = s.mem := by
  dsimp only [evalVexHalfMemLoad]; split; · rfl
  cases readOpSize s.mem .Q64 (evalAddr s addr insnLen) <;> rfl

private theorem evalVexBitwise_mem (w : VexWidth) (op : SseBitOp) (isInt : Bool)
    (dst src1 : XmmReg) (src2 : XmmRm) (insnLen : Nat) (s : State) :
    (evalVexBitwise w op isInt dst src1 src2 insnLen s).state.mem = s.mem := by
  dsimp only [evalVexBitwise]; split; · rfl
  cases readVecRm s w.is256 false src2 insnLen <;> simp [writeVexWidth_mem]

private theorem evalVexTest_mem (w : VexWidth) (kind : VexTestKind) (dst : XmmReg)
    (src : XmmRm) (insnLen : Nat) (s : State) :
    (evalVexTest w kind dst src insnLen s).state.mem = s.mem := by
  dsimp only [evalVexTest]; split; · rfl
  cases readVecRm s w.is256 false src insnLen <;> rfl

private theorem evalVexMovmsk_mem (w : VexWidth) (kind : VexMovmskKind) (dst : Reg64)
    (src : XmmReg) (insnLen : Nat) (s : State) :
    (evalVexMovmsk w kind dst src insnLen s).state.mem = s.mem := by
  dsimp only [evalVexMovmsk]; split <;> rfl

private theorem evalVexPackedInt_mem (w : VexWidth) (op : SsePackedIntOp) (dst src1 : XmmReg)
    (src2 : XmmRm) (insnLen : Nat) (s : State) :
    (evalVexPackedInt w op dst src1 src2 insnLen s).state.mem = s.mem := by
  dsimp only [evalVexPackedInt]; split; · rfl
  cases readVecRm s w.is256 false src2 insnLen <;> simp [writeVexWidth_mem]

private theorem evalVexPackedIntExt_mem (w : VexWidth) (op : SsePackedIntExtOp) (dst src1 : XmmReg)
    (src2 : XmmRm) (insnLen : Nat) (s : State) :
    (evalVexPackedIntExt w op dst src1 src2 insnLen s).state.mem = s.mem := by
  dsimp only [evalVexPackedIntExt]; split; · rfl
  cases readVecRm s w.is256 false src2 insnLen <;> simp [writeVexWidth_mem]

private theorem evalVexShuffle_mem (w : VexWidth) (op : SseShuffleOp) (dst : XmmReg)
    (src : XmmRm) (imm : BitVec 8) (insnLen : Nat) (s : State) :
    (evalVexShuffle w op dst src imm insnLen s).state.mem = s.mem := by
  dsimp only [evalVexShuffle]; split; · rfl
  cases readVecRm s w.is256 false src insnLen <;> simp [writeVexWidth_mem]

private theorem evalVexShiftImm_mem (w : VexWidth) (op : SseShiftImmOp) (dst src : XmmReg)
    (imm : BitVec 8) (insnLen : Nat) (s : State) :
    (evalVexShiftImm w op dst src imm insnLen s).state.mem = s.mem := by
  dsimp only [evalVexShiftImm]; split; · rfl
  simp [writeVexWidth_mem]

private theorem evalVexShiftReg_mem (w : VexWidth) (op : SseShiftRegOp) (dst src1 : XmmReg)
    (src2 : XmmRm) (insnLen : Nat) (s : State) :
    (evalVexShiftReg w op dst src1 src2 insnLen s).state.mem = s.mem := by
  dsimp only [evalVexShiftReg]; split; · rfl
  cases readXmmRm128 s src2 insnLen false <;> simp [writeVexWidth_mem]

private theorem evalVexVarShift_mem (w : VexWidth) (op : VexVarShiftOp) (dst src1 : XmmReg)
    (src2 : XmmRm) (insnLen : Nat) (s : State) :
    (evalVexVarShift w op dst src1 src2 insnLen s).state.mem = s.mem := by
  dsimp only [evalVexVarShift]; split; · rfl
  cases readVecRm s w.is256 false src2 insnLen <;> simp [writeVexWidth_mem]

private theorem evalVexPalignr_mem (w : VexWidth) (dst src1 : XmmReg) (src2 : XmmRm)
    (imm : BitVec 8) (insnLen : Nat) (s : State) :
    (evalVexPalignr w dst src1 src2 imm insnLen s).state.mem = s.mem := by
  dsimp only [evalVexPalignr]; split; · rfl
  cases readVecRm s w.is256 false src2 insnLen <;> simp [writeVexWidth_mem]

private theorem evalVexBlendImm_mem (w : VexWidth) (op : VexBlendImmOp) (dst src1 : XmmReg)
    (src2 : XmmRm) (imm : BitVec 8) (insnLen : Nat) (s : State) :
    (evalVexBlendImm w op dst src1 src2 imm insnLen s).state.mem = s.mem := by
  dsimp only [evalVexBlendImm]; split; · rfl
  cases readVecRm s w.is256 false src2 insnLen <;> simp [writeVexWidth_mem]

private theorem evalVexBlendVar_mem (w : VexWidth) (op : VexBlendVarOp) (dst src1 : XmmReg)
    (src2 : XmmRm) (mask : XmmReg) (insnLen : Nat) (s : State) :
    (evalVexBlendVar w op dst src1 src2 mask insnLen s).state.mem = s.mem := by
  dsimp only [evalVexBlendVar]; split; · rfl
  cases readVecRm s w.is256 false src2 insnLen <;> simp [writeVexWidth_mem]

private theorem evalVexPmovExt_mem (w : VexWidth) (op : SsePmovExtOp) (dst : XmmReg)
    (src : XmmRm) (insnLen : Nat) (s : State) :
    (evalVexPmovExt w op dst src insnLen s).state.mem = s.mem := by
  dsimp only [evalVexPmovExt]; split; · rfl
  split; · rfl
  cases w <;> rfl

private theorem evalVexPinsr_mem (w : SseElemSize) (dst src1 : XmmReg) (src2 : RmOperand)
    (imm : BitVec 8) (insnLen : Nat) (s : State) :
    (evalVexPinsr w dst src1 src2 imm insnLen s).state.mem = s.mem := by
  dsimp only [evalVexPinsr]; split; · rfl
  split <;> rfl

private theorem evalVexInsertps_mem (dst src1 : XmmReg) (src2 : XmmRm) (imm : BitVec 8)
    (insnLen : Nat) (s : State) :
    (evalVexInsertps dst src1 src2 imm insnLen s).state.mem = s.mem := by
  dsimp only [evalVexInsertps]; split; · rfl
  split <;> rfl

private theorem evalVexBroadcast_mem (w : VexWidth) (op : VexBroadcastOp) (dst : XmmReg)
    (src : XmmRm) (insnLen : Nat) (s : State) :
    (evalVexBroadcast w op dst src insnLen s).state.mem = s.mem := by
  dsimp only [evalVexBroadcast]; split; · rfl
  cases op <;> dsimp only
  · cases readXmmRm32 s src insnLen <;> simp [writeVexWidth_mem]
  · cases readXmmRm64 s src insnLen <;> simp [writeVexWidth_mem]
  · cases src with | xmm _ => rfl | mem addr => dsimp only; cases readMem128 s.mem (evalAddr s addr insnLen) false <;> rfl
  · cases src with | xmm _ => rfl | mem addr => dsimp only; cases readMem128 s.mem (evalAddr s addr insnLen) false <;> rfl
  · cases readXmmRm8 s src insnLen <;> simp [writeVexWidth_mem]
  · cases readXmmRm16 s src insnLen <;> simp [writeVexWidth_mem]
  · cases readXmmRm32 s src insnLen <;> simp [writeVexWidth_mem]
  · cases readXmmRm64 s src insnLen <;> simp [writeVexWidth_mem]

private theorem evalVexInsert128_mem (isInt : Bool) (dst src1 : XmmReg) (src2 : XmmRm)
    (imm : BitVec 8) (insnLen : Nat) (s : State) :
    (evalVexInsert128 isInt dst src1 src2 imm insnLen s).state.mem = s.mem := by
  dsimp only [evalVexInsert128]
  cases isInt with
  | false =>
    simp only [Bool.false_eq_true, ↓reduceIte]
    split
    · rfl
    · cases readXmmRm128 s src2 insnLen false <;> rfl
  | true =>
    simp only [↓reduceIte]
    split
    · rfl
    · cases readXmmRm128 s src2 insnLen false <;> rfl

private theorem evalVexPerm2x128_mem (isInt : Bool) (dst src1 : XmmReg) (src2 : XmmRm)
    (imm : BitVec 8) (insnLen : Nat) (s : State) :
    (evalVexPerm2x128 isInt dst src1 src2 imm insnLen s).state.mem = s.mem := by
  dsimp only [evalVexPerm2x128]
  cases isInt with
  | false =>
    simp only [Bool.false_eq_true, ↓reduceIte]
    split
    · rfl
    · cases readXmmRm256 s src2 insnLen false <;> rfl
  | true =>
    simp only [↓reduceIte]
    split
    · rfl
    · cases readXmmRm256 s src2 insnLen false <;> rfl

private theorem evalVexPerm_mem (w : VexWidth) (op : VexPermOp) (dst src1 : XmmReg)
    (src2 : XmmRm) (imm : BitVec 8) (insnLen : Nat) (s : State) :
    (evalVexPerm w op dst src1 src2 imm insnLen s).state.mem = s.mem := by
  dsimp only [evalVexPerm]; split; · rfl
  cases readVecRm s w.is256 false src2 insnLen <;> simp [writeVexWidth_mem]

private theorem evalVexShufFp_mem (w : VexWidth) (isPd : Bool) (dst src1 : XmmReg)
    (src2 : XmmRm) (imm : BitVec 8) (insnLen : Nat) (s : State) :
    (evalVexShufFp w isPd dst src1 src2 imm insnLen s).state.mem = s.mem := by
  dsimp only [evalVexShufFp]; split; · rfl
  cases readVecRm s w.is256 false src2 insnLen <;> simp [writeVexWidth_mem]

private theorem evalVexFpLane_mem (w : VexWidth) (op : SseFpLaneOp) (dst src1 : XmmReg)
    (src2 : XmmRm) (insnLen : Nat) (s : State) :
    (evalVexFpLane w op dst src1 src2 insnLen s).state.mem = s.mem := by
  dsimp only [evalVexFpLane]; split; · rfl
  cases op with
  | movhlps | movlhps => cases src2 <;> rfl
  | movddup =>
    cases w with
    | w128 => cases readXmmRm64 s src2 insnLen <;> rfl
    | w256 => cases readXmmRm256 s src2 insnLen false <;> rfl
  | movshdup | movsldup | unpcklps | unpckhps | unpcklpd | unpckhpd =>
    cases readVecRm s w.is256 false src2 insnLen <;> simp [writeVexWidth_mem]

private theorem evalVexMaskmovLoad_mem (w : VexWidth) (kind : VexMaskmovKind)
    (dst mask : XmmReg) (addr : MemAddr) (insnLen : Nat) (s : State) :
    (evalVexMaskmovLoad w kind dst mask addr insnLen s).state.mem = s.mem := by
  dsimp only [evalVexMaskmovLoad]; split; · rfl
  split; · rfl
  simp [writeVexWidth_mem]

private theorem evalVexScalarFp_mem (op : SseScalarFpOp) (isSd : Bool) (dst src1 : XmmReg)
    (src2 : XmmRm) (insnLen : Nat) (s : State) :
    (evalVexScalarFp op isSd dst src1 src2 insnLen s).state.mem = s.mem := by
  dsimp only [evalVexScalarFp]; split; · rfl
  split; · rfl
  cases isSd
  · cases readXmmRm32 s src2 insnLen <;> rfl
  · cases readXmmRm64 s src2 insnLen <;> rfl

private theorem evalVexScalarFpCmp_mem (isSd : Bool) (dst src1 : XmmReg) (src2 : XmmRm)
    (imm : BitVec 8) (insnLen : Nat) (s : State) :
    (evalVexScalarFpCmp isSd dst src1 src2 imm insnLen s).state.mem = s.mem := by
  dsimp only [evalVexScalarFpCmp]; split; · rfl
  split; · rfl
  cases isSd
  · cases readXmmRm32 s src2 insnLen <;> rfl
  · cases readXmmRm64 s src2 insnLen <;> rfl

private theorem evalVexUcomi_mem (isSd isComi : Bool) (dst : XmmReg) (src : XmmRm)
    (insnLen : Nat) (s : State) :
    (evalVexUcomi isSd isComi dst src insnLen s).state.mem = s.mem := by
  dsimp only [evalVexUcomi]; split; · rfl
  exact evalSseFpCmp_mem isComi _ dst src insnLen s

private theorem evalVexScalarCvt_mem (op : VexScalarCvtOp) (dst src1 : XmmReg) (src2 : XmmRm)
    (insnLen : Nat) (s : State) :
    (evalVexScalarCvt op dst src1 src2 insnLen s).state.mem = s.mem := by
  dsimp only [evalVexScalarCvt]; split; · rfl
  split; · rfl
  cases op with
  | cvtss2sd => cases readXmmRm32 s src2 insnLen <;> rfl
  | cvtsd2ss => cases readXmmRm64 s src2 insnLen <;> rfl

private theorem evalVexCvtFpToGp_mem (isSd trunc : Bool) (dstSz : OpSize) (dst : Reg64)
    (src : XmmRm) (insnLen : Nat) (s : State) :
    (evalVexCvtFpToGp isSd trunc dstSz dst src insnLen s).state.mem = s.mem := by
  dsimp only [evalVexCvtFpToGp]; split; · rfl
  exact evalCvtS2Si_mem trunc _ dstSz dst src insnLen s

private theorem evalVexCvtGpToFp_mem (isSd : Bool) (srcSz : OpSize) (dst src1 : XmmReg)
    (src2 : RmOperand) (insnLen : Nat) (s : State) :
    (evalVexCvtGpToFp isSd srcSz dst src1 src2 insnLen s).state.mem = s.mem := by
  dsimp only [evalVexCvtGpToFp]; split; · rfl
  split; · rfl
  cases readRmOperand s srcSz src2 insnLen
  · rfl
  · cases isSd <;> rfl

private theorem evalVexPackedFp_mem (w : VexWidth) (op : SsePackedFpOp) (fpW : SsePackedFpWidth)
    (dst src1 : XmmReg) (src2 : XmmRm) (insnLen : Nat) (s : State) :
    (evalVexPackedFp w op fpW dst src1 src2 insnLen s).state.mem = s.mem := by
  dsimp only [evalVexPackedFp]; split; · rfl
  split; · rfl
  cases readVecRm s w.is256 false src2 insnLen
  · rfl
  · cases w <;> rfl

private theorem evalVexPackedFpCmp_mem (w : VexWidth) (fpW : SsePackedFpWidth) (dst src1 : XmmReg)
    (src2 : XmmRm) (imm : BitVec 8) (insnLen : Nat) (s : State) :
    (evalVexPackedFpCmp w fpW dst src1 src2 imm insnLen s).state.mem = s.mem := by
  dsimp only [evalVexPackedFpCmp]; split; · rfl
  split; · rfl
  cases readVecRm s w.is256 false src2 insnLen
  · rfl
  · cases w <;> rfl

private theorem evalVexCvt_mem (w : VexWidth) (op : SseCvtOp) (dst : XmmReg) (src : XmmRm)
    (insnLen : Nat) (s : State) :
    (evalVexCvt w op dst src insnLen s).state.mem = s.mem := by
  dsimp only [evalVexCvt]; split; · rfl
  split; · rfl
  cases op with
  | cvtps2pd | cvtdq2pd =>
    cases w with
    | w128 => cases readXmmRm64 s src insnLen <;> rfl
    | w256 => cases readXmmRm128 s src insnLen false <;> rfl
  | cvtpd2ps | cvtpd2dq | cvttpd2dq | cvtdq2ps | cvtps2dq | cvttps2dq =>
    cases readVecRm s w.is256 false src insnLen
    · rfl
    · cases w <;> rfl

private theorem evalVexRound_mem (w : VexWidth) (kind : SseRoundKind) (dst src1 : XmmReg)
    (src2 : XmmRm) (imm : BitVec 8) (insnLen : Nat) (s : State) :
    (evalVexRound w kind dst src1 src2 imm insnLen s).state.mem = s.mem := by
  dsimp only [evalVexRound]; split; · rfl
  split; · rfl
  cases kind with
  | roundss => cases readXmmRm32 s src2 insnLen <;> rfl
  | roundsd => cases readXmmRm64 s src2 insnLen <;> rfl
  | roundps | roundpd =>
    cases readVecRm s w.is256 false src2 insnLen
    · rfl
    · cases w <;> rfl

private theorem evalVcvtph2ps_mem (w : VexWidth) (dst : XmmReg) (src : XmmRm) (insnLen : Nat)
    (s : State) : (evalVcvtph2ps w dst src insnLen s).state.mem = s.mem := by
  dsimp only [evalVcvtph2ps]; split; · rfl
  split; · rfl
  cases w with
  | w128 => cases readXmmRm64 s src insnLen <;> rfl
  | w256 => cases readXmmRm128 s src insnLen false <;> rfl

private theorem evalVexFma_mem (kind : FmaKind) (order : FmaOrder) (shape : FmaShape)
    (dst src1 : XmmReg) (src2 : XmmRm) (insnLen : Nat) (s : State) :
    (evalVexFma kind order shape dst src1 src2 insnLen s).state.mem = s.mem := by
  dsimp only [evalVexFma]; split; · rfl
  split; · rfl
  cases shape with
  | ss => cases readXmmRm32 s src2 insnLen <;> rfl
  | sd => cases readXmmRm64 s src2 insnLen <;> rfl
  | ps128 | pd128 => cases readXmmRm128 s src2 insnLen false <;> rfl
  | ps256 | pd256 => cases readXmmRm256 s src2 insnLen false <;> rfl

private theorem evalAesRound_mem (op : AesOp) (dst : XmmReg) (src : XmmRm) (insnLen : Nat)
    (s : State) : (evalAesRound op dst src insnLen s).state.mem = s.mem := by
  dsimp only [evalAesRound]; split; · rfl
  cases readXmmRm128 s src insnLen true <;> rfl

private theorem evalAesImc_mem (dst : XmmReg) (src : XmmRm) (insnLen : Nat) (s : State) :
    (evalAesImc dst src insnLen s).state.mem = s.mem := by
  dsimp only [evalAesImc]; split; · rfl
  cases readXmmRm128 s src insnLen true <;> rfl

private theorem evalAesKeygenAssist_mem (dst : XmmReg) (src : XmmRm) (imm : BitVec 8)
    (insnLen : Nat) (s : State) :
    (evalAesKeygenAssist dst src imm insnLen s).state.mem = s.mem := by
  dsimp only [evalAesKeygenAssist]; split; · rfl
  cases readXmmRm128 s src insnLen true <;> rfl

private theorem evalVaesRound_mem (w : VexWidth) (op : AesOp) (dst src1 : XmmReg) (src2 : XmmRm)
    (insnLen : Nat) (s : State) :
    (evalVaesRound w op dst src1 src2 insnLen s).state.mem = s.mem := by
  dsimp only [evalVaesRound]; split; · rfl
  cases readVecRm s (w == .w256) false src2 insnLen <;> cases w <;> rfl

private theorem evalVaesImc_mem (dst : XmmReg) (src : XmmRm) (insnLen : Nat) (s : State) :
    (evalVaesImc dst src insnLen s).state.mem = s.mem := by
  dsimp only [evalVaesImc]; split; · rfl
  cases readXmmRm128 s src insnLen false <;> rfl

private theorem evalVaesKeygenAssist_mem (dst : XmmReg) (src : XmmRm) (imm : BitVec 8)
    (insnLen : Nat) (s : State) :
    (evalVaesKeygenAssist dst src imm insnLen s).state.mem = s.mem := by
  dsimp only [evalVaesKeygenAssist]; split; · rfl
  cases readXmmRm128 s src insnLen false <;> rfl

private theorem evalPclmulqdq_mem (dst : XmmReg) (src : XmmRm) (imm : BitVec 8) (insnLen : Nat)
    (s : State) : (evalPclmulqdq dst src imm insnLen s).state.mem = s.mem := by
  dsimp only [evalPclmulqdq]; split; · rfl
  cases readXmmRm128 s src insnLen true <;> rfl

private theorem evalVpclmulqdq_mem (w : VexWidth) (dst src1 : XmmReg) (src2 : XmmRm)
    (imm : BitVec 8) (insnLen : Nat) (s : State) :
    (evalVpclmulqdq w dst src1 src2 imm insnLen s).state.mem = s.mem := by
  dsimp only [evalVpclmulqdq]; split; · rfl
  cases readVecRm s (w == .w256) false src2 insnLen <;> cases w <;> rfl

private theorem evalShaOp_mem (op : ShaOp) (dst : XmmReg) (src : XmmRm) (insnLen : Nat)
    (s : State) : (evalShaOp op dst src insnLen s).state.mem = s.mem := by
  dsimp only [evalShaOp]; split; · rfl
  cases readXmmRm128 s src insnLen true <;> rfl

private theorem evalSha1Rnds4_mem (dst : XmmReg) (src : XmmRm) (imm : BitVec 8) (insnLen : Nat)
    (s : State) : (evalSha1Rnds4 dst src imm insnLen s).state.mem = s.mem := by
  dsimp only [evalSha1Rnds4]; split; · rfl
  cases readXmmRm128 s src insnLen true <;> rfl

private theorem evalGf2p8Affine_mem (op : GfniAffineOp) (dst : XmmReg) (src : XmmRm)
    (imm : BitVec 8) (insnLen : Nat) (s : State) :
    (evalGf2p8Affine op dst src imm insnLen s).state.mem = s.mem := by
  dsimp only [evalGf2p8Affine]; split; · rfl
  cases readXmmRm128 s src insnLen true <;> rfl

private theorem evalGf2p8Mul_mem (dst : XmmReg) (src : XmmRm) (insnLen : Nat) (s : State) :
    (evalGf2p8Mul dst src insnLen s).state.mem = s.mem := by
  dsimp only [evalGf2p8Mul]; split; · rfl
  cases readXmmRm128 s src insnLen true <;> rfl

private theorem evalVgf2p8Affine_mem (w : VexWidth) (op : GfniAffineOp) (dst src1 : XmmReg)
    (src2 : XmmRm) (imm : BitVec 8) (insnLen : Nat) (s : State) :
    (evalVgf2p8Affine w op dst src1 src2 imm insnLen s).state.mem = s.mem := by
  dsimp only [evalVgf2p8Affine]; split; · rfl
  cases readVecRm s (w == .w256) false src2 insnLen <;> cases w <;> rfl

private theorem evalVgf2p8Mul_mem (w : VexWidth) (dst src1 : XmmReg) (src2 : XmmRm) (insnLen : Nat)
    (s : State) : (evalVgf2p8Mul w dst src1 src2 insnLen s).state.mem = s.mem := by
  dsimp only [evalVgf2p8Mul]; split; · rfl
  cases readVecRm s (w == .w256) false src2 insnLen <;> cases w <;> rfl

private theorem evalRdrand_mem (sz : OpSize) (dst : Reg64) (insnLen : Nat) (s : State) :
    (evalRdrand sz dst insnLen s).state.mem = s.mem := by
  dsimp only [evalRdrand]; split; · rfl
  simp only [evalResult_pure_mem, setRip_mem, setRFlags_mem, writeRegSize_mem]

private theorem evalRdseed_mem (sz : OpSize) (dst : Reg64) (insnLen : Nat) (s : State) :
    (evalRdseed sz dst insnLen s).state.mem = s.mem := by
  dsimp only [evalRdseed]; split; · rfl
  simp only [evalResult_pure_mem, setRip_mem, setRFlags_mem, writeRegSize_mem]

private theorem evalRdtsc_mem (insnLen : Nat) (s : State) :
    (evalRdtsc insnLen s).state.mem = s.mem := rfl

private theorem evalRdtscp_mem (insnLen : Nat) (s : State) :
    (evalRdtscp insnLen s).state.mem = s.mem := by
  dsimp only [evalRdtscp]; split <;> rfl

private theorem evalCacheFlush_mem (kind : CacheFlushKind) (addr : MemAddr) (insnLen : Nat)
    (s : State) : (evalCacheFlush kind addr insnLen s).state.mem = s.mem := by
  dsimp only [evalCacheFlush]; split
  · cases kind <;> rfl
  · split <;> rfl

public theorem vexMaskmovKind_sz_bytes (kind : VexMaskmovKind) :
    (if kind.elemBytes == 4 then OpSize.D32 else OpSize.Q64).bytes = kind.elemBytes := by
  cases kind <;> rfl

private theorem evalVexMaskmovStore_go_write_footprint (w : VexWidth) (kind : VexMaskmovKind)
    (s : State) (va : BitVec 64) (mVal srcVal : BitVec 256) (a : BitVec 64) :
    ∀ (k i : Nat) (m m' : Memory),
      w.bytes / kind.elemBytes - i = k →
      (∀ p, m.perm p = s.mem.perm p) →
      evalVexMaskmovStore.go va mVal srcVal kind.elemBytes (kind.elemBytes * 8)
        (if kind.elemBytes == 4 then .D32 else .Q64) (w.bytes / kind.elemBytes) i m = .ok m' →
      m'.cells a ≠ m.cells a →
      InWriteFootprint
        (vexMaskmovStoreEff.go s va mVal kind.elemBytes (kind.elemBytes * 8)
          (w.bytes / kind.elemBytes) i) a := by
  cases kind with
  | ps | d =>
    all_goals
      intro k
      induction k with
      | zero =>
        intro i m m' hk _ hgo hdiff
        have hge : ¬ (i < w.bytes / 4) := by
          dsimp only [VexMaskmovKind.elemBytes] at hk; omega
        rw [evalVexMaskmovStore.go.eq_def] at hgo
        simp only [VexMaskmovKind.elemBytes, hge, ↓reduceDIte, Except.ok.injEq] at hgo
        exact absurd (congrArg (fun mem => mem.cells a) hgo.symm) hdiff
      | succ k ih =>
        intro i m m' hk hperm hgo hdiff
        have hlt : i < w.bytes / 4 := by
          dsimp only [VexMaskmovKind.elemBytes] at hk; omega
        rw [evalVexMaskmovStore.go.eq_def] at hgo
        rw [vexMaskmovStoreEff.go.eq_def]
        simp only [VexMaskmovKind.elemBytes, hlt, ↓reduceDIte] at hgo ⊢
        by_cases hm : mVal.getLsbD (i * (4 * 8) + 4 * 8 - 1) = true
        · simp only [hm, ↓reduceIte] at hgo ⊢
          have hcond : ((4 == 4) : Bool) = true := rfl
          simp only [hcond, ↓reduceIte] at hgo
          cases hw : writeOpSize m .D32 (va + BitVec.ofNat 64 (i * 4))
              ((srcVal.extractLsb' (i * (4 * 8)) (4 * 8)).zeroExtend 64) with
          | none => simp [hw] at hgo
          | some m1 =>
            simp only [hw] at hgo
            have hcwM : m.canWrite (va + BitVec.ofNat 64 (i * 4)) 4 = true :=
              writeOpSize_some_canWrite hw
            have hcwS : s.mem.canWrite (va + BitVec.ofNat 64 (i * 4)) 4 = true := by
              have hceq : m.canWrite (va + BitVec.ofNat 64 (i * 4)) 4 =
                  s.mem.canWrite (va + BitVec.ofNat 64 (i * 4)) 4 := by
                simp only [AsmCore.Mem.canWrite]; exact allPerm_eq_of_perm_eq hperm _ _ _
              exact hceq ▸ hcwM
            simp only [hcwS, ↓reduceIte]
            by_cases hmid : m'.cells a = m1.cells a
            · rw [hmid] at hdiff
              exact ⟨va + BitVec.ofNat 64 (i * 4), 4, List.mem_cons_self,
                writeOpSize_cells_diff hw hdiff⟩
            · exact inWriteFootprint_cons
                (ih (i + 1) m1 m' (by dsimp only [VexMaskmovKind.elemBytes] at hk ⊢; omega)
                  (fun p => (writeOpSize_perm hw p).trans (hperm p)) hgo hmid)
        · have hmF := Bool.eq_false_iff.mpr hm
          simp only [hmF, Bool.false_eq_true, ↓reduceIte] at hgo ⊢
          exact ih (i + 1) m m' (by dsimp only [VexMaskmovKind.elemBytes] at hk ⊢; omega) hperm hgo hdiff
  | pd | q =>
    all_goals
      intro k
      induction k with
      | zero =>
        intro i m m' hk _ hgo hdiff
        have hge : ¬ (i < w.bytes / 8) := by
          dsimp only [VexMaskmovKind.elemBytes] at hk; omega
        rw [evalVexMaskmovStore.go.eq_def] at hgo
        simp only [VexMaskmovKind.elemBytes, hge, ↓reduceDIte, Except.ok.injEq] at hgo
        exact absurd (congrArg (fun mem => mem.cells a) hgo.symm) hdiff
      | succ k ih =>
        intro i m m' hk hperm hgo hdiff
        have hlt : i < w.bytes / 8 := by
          dsimp only [VexMaskmovKind.elemBytes] at hk; omega
        rw [evalVexMaskmovStore.go.eq_def] at hgo
        rw [vexMaskmovStoreEff.go.eq_def]
        simp only [VexMaskmovKind.elemBytes, hlt, ↓reduceDIte] at hgo ⊢
        by_cases hm : mVal.getLsbD (i * (8 * 8) + 8 * 8 - 1) = true
        · simp only [hm, ↓reduceIte] at hgo ⊢
          have hcond : ((8 == 4) : Bool) = false := rfl
          simp only [hcond, Bool.false_eq_true, ↓reduceIte] at hgo
          cases hw : writeOpSize m .Q64 (va + BitVec.ofNat 64 (i * 8))
              ((srcVal.extractLsb' (i * (8 * 8)) (8 * 8)).zeroExtend 64) with
          | none => simp only [hw, reduceCtorEq] at hgo
          | some m1 =>
            simp only [hw] at hgo
            have hcwM : m.canWrite (va + BitVec.ofNat 64 (i * 8)) 8 = true :=
              writeOpSize_some_canWrite hw
            have hcwS : s.mem.canWrite (va + BitVec.ofNat 64 (i * 8)) 8 = true := by
              have hceq : m.canWrite (va + BitVec.ofNat 64 (i * 8)) 8 =
                  s.mem.canWrite (va + BitVec.ofNat 64 (i * 8)) 8 := by
                simp only [AsmCore.Mem.canWrite]; exact allPerm_eq_of_perm_eq hperm _ _ _
              exact hceq ▸ hcwM
            simp only [hcwS, ↓reduceIte]
            by_cases hmid : m'.cells a = m1.cells a
            · rw [hmid] at hdiff
              exact ⟨va + BitVec.ofNat 64 (i * 8), 8, List.mem_cons_self,
                writeOpSize_cells_diff hw hdiff⟩
            · exact inWriteFootprint_cons
                (ih (i + 1) m1 m' (by dsimp only [VexMaskmovKind.elemBytes] at hk ⊢; omega)
                  (fun p => (writeOpSize_perm hw p).trans (hperm p)) hgo hmid)
        · have hmF := Bool.eq_false_iff.mpr hm
          simp only [hmF, Bool.false_eq_true, ↓reduceIte] at hgo ⊢
          exact ih (i + 1) m m' (by dsimp only [VexMaskmovKind.elemBytes] at hk ⊢; omega) hperm hgo hdiff

private theorem writePextrDst_cells_diff {s s' : State} {sz : OpSize} {dst : RmOperand}
    {val64 : BitVec 64} {insnLen : Nat} {a : BitVec 64}
    (hw : writePextrDst s sz dst val64 insnLen = .ok s')
    (hdiff : s'.mem.cells a ≠ s.mem.cells a) :
    InWriteFootprint (rmWriteEff s insnLen sz.bytes dst) a := by
  cases dst with
  | reg _ | reg8 _ =>
    simp only [writePextrDst, Except.ok.injEq] at hw; subst hw; exact absurd rfl hdiff
  | mem addr =>
    simp only [writePextrDst] at hw
    cases hm : writeOpSize s.mem sz (evalAddr s addr insnLen) val64 with
    | none => simp [hm] at hw
    | some m' =>
      simp only [hm, Except.ok.injEq] at hw; subst hw
      refine ⟨evalAddr s addr insnLen, sz.bytes, ?_, writeOpSize_cells_diff hm hdiff⟩
      simp [rmWriteEff, memWriteEff, writeOpSize_some_canWrite hm]

private theorem evalAlu_write_footprint (op : AluOp) (sz : OpSize) (dst : RmOperand)
    (src : Operand) (insnLen : Nat) (s : State) (a : BitVec 64)
    (hdiff : (evalAlu op sz dst src insnLen s).state.mem.cells a ≠ s.mem.cells a) :
    InWriteFootprint (instEffectsBase s (evalAlu op sz dst src insnLen s).state (.alu op sz dst src) insnLen) a := by
  dsimp only [evalAlu] at hdiff
  cases hd : readRmOperand s sz dst insnLen with
  | error msg => simp [hd] at hdiff
  | ok va =>
    cases hs : readOperand s sz src insnLen with
    | error msg => simp [hd, hs] at hdiff
    | ok vb =>
      simp only [hd, hs] at hdiff
      cases op with
      | cmp => simp at hdiff
      | add | adc | sub | sbb | and | or | xor =>
        all_goals
          simp only [↓reduceIte] at hdiff
          split at hdiff; · simp at hdiff
          rename_i s' hw
          simp only [setRip_mem, setRFlags_mem] at hdiff
          have hrmw := writeRmOperand_mem_in_rmRmwEff (readRmOperand_ok_canRead hd) hw hdiff
          cases src with
          | reg _ | reg8 _ | imm _ => dsimp only [instEffectsBase]; simpa using hrmw
          | mem srcAddr =>
            have hsrcR : s.mem.canRead (evalAddr s srcAddr insnLen) sz.bytes = true :=
              readOperand_ok_canRead hs srcAddr rfl
            dsimp only [instEffectsBase]; simpa [hsrcR] using inWriteFootprint_cons hrmw

private theorem evalUnary_write_footprint (op : UnaryOp) (sz : OpSize) (dst : RmOperand)
    (insnLen : Nat) (s : State) (a : BitVec 64)
    (hdiff : (evalUnary op sz dst insnLen s).state.mem.cells a ≠ s.mem.cells a) :
    InWriteFootprint (rmRmwEff s insnLen sz.bytes dst) a := by
  dsimp only [evalUnary] at hdiff
  cases hd : readRmOperand s sz dst insnLen with
  | error msg => simp [hd] at hdiff
  | ok va =>
    simp only [hd] at hdiff
    split at hdiff; · simp at hdiff
    rename_i s' hw
    simp only [evalResult_pure_mem, setRip_mem, setRFlags_mem] at hdiff
    exact writeRmOperand_mem_in_rmRmwEff (readRmOperand_ok_canRead hd) hw hdiff

private theorem evalShift_write_footprint (op : ShiftOp) (sz : OpSize) (dst : RmOperand)
    (cnt : ShiftCount) (insnLen : Nat) (s : State) (a : BitVec 64)
    (hdiff : (evalShift op sz dst cnt insnLen s).state.mem.cells a ≠ s.mem.cells a) :
    InWriteFootprint (rmRmwEff s insnLen sz.bytes dst) a := by
  dsimp only [evalShift] at hdiff
  cases hd : readRmOperand s sz dst insnLen with
  | error msg => simp [hd] at hdiff
  | ok va =>
    simp only [hd] at hdiff
    generalize hcnt : (readShiftCount s cnt &&& (if sz == .Q64 then 63 else 31)) = count at hdiff
    split at hdiff
    · split at hdiff; · simp at hdiff
      rename_i s' hw
      simp only [evalResult_pure_mem, setRip_mem] at hdiff
      exact writeRmOperand_mem_in_rmRmwEff (readRmOperand_ok_canRead hd) hw hdiff
    · split at hdiff; · simp at hdiff
      rename_i s' hw
      simp only [setRip_mem, setRFlags_mem] at hdiff
      exact writeRmOperand_mem_in_rmRmwEff (readRmOperand_ok_canRead hd) hw hdiff

private theorem evalShldShrd_write_footprint (isLeft : Bool) (sz : OpSize) (dst : RmOperand)
    (src : Reg64) (cnt : ShiftCount) (insnLen : Nat) (s : State) (a : BitVec 64)
    (hdiff : (evalShldShrd isLeft sz dst src cnt insnLen s).state.mem.cells a ≠ s.mem.cells a) :
    InWriteFootprint (rmRmwEff s insnLen sz.bytes dst) a := by
  dsimp only [evalShldShrd] at hdiff
  cases hd : readRmOperand s sz dst insnLen with
  | error msg => simp [hd] at hdiff
  | ok va =>
    simp only [hd] at hdiff
    generalize hcnt : (readShiftCount s cnt &&& (if sz == .Q64 then 63 else 31)) = count at hdiff
    split at hdiff
    · split at hdiff; · simp at hdiff
      rename_i s' hw
      simp only [evalResult_pure_mem, setRip_mem] at hdiff
      exact writeRmOperand_mem_in_rmRmwEff (readRmOperand_ok_canRead hd) hw hdiff
    · split at hdiff
      · cases hw : writeRmOperand s sz dst va insnLen with
        | error msg => simp [hw] at hdiff
        | ok s' =>
          simp only [hw] at hdiff
          cases dst with
          | reg r => simp [writeRmOperand] at hw; subst hw; simp at hdiff
          | reg8 _ | mem _ => simp at hdiff
      · split at hdiff; · simp at hdiff
        rename_i s' hw
        simp only [setRip_mem, setRFlags_mem] at hdiff
        exact writeRmOperand_mem_in_rmRmwEff (readRmOperand_ok_canRead hd) hw hdiff

private theorem evalBitTest_write_footprint (op : BitTestOp) (sz : OpSize) (dst : RmOperand)
    (bit : Operand) (insnLen : Nat) (s : State) (a : BitVec 64)
    (hdiff : (evalBitTest op sz dst bit insnLen s).state.mem.cells a ≠ s.mem.cells a) :
    InWriteFootprint (instEffectsBase s (evalBitTest op sz dst bit insnLen s).state (.bitTest op sz dst bit) insnLen) a := by
  dsimp only [evalBitTest] at hdiff
  cases dst with
  | reg r =>
    cases hr : readOperand s sz bit insnLen with
    | error msg => simp [hr] at hdiff
    | ok _ => simp only [hr] at hdiff; split at hdiff <;> simp at hdiff
  | reg8 r =>
    cases hr : readOperand s .B8 bit insnLen with
    | error msg => simp [hr] at hdiff
    | ok _ => simp only [hr] at hdiff; split at hdiff <;> simp at hdiff
  | mem addr =>
    cases hseg : addr.seg <;> cases bit <;>
    · dsimp only at hdiff
      simp only [hseg] at hdiff
      split at hdiff; · simp at hdiff
      rename_i oldVal hr
      cases op with
      | bt =>
        have hbt : (BitTestOp.bt == BitTestOp.bt) = true := rfl
        simp only [hbt, ↓reduceIte, setRip_mem, setRFlags_mem] at hdiff
        exact absurd rfl hdiff
      | bts | btr | btc =>
        all_goals
          have hne : (BitTestOp.bts == BitTestOp.bt) = false ∧ (BitTestOp.btr == BitTestOp.bt) = false ∧
              (BitTestOp.btc == BitTestOp.bt) = false := by decide
          simp only [hne.1, hne.2.1, hne.2.2, Bool.false_eq_true, ↓reduceIte] at hdiff
          split at hdiff; · simp at hdiff
          rename_i m' hw_eq
          simp only [setMem_mem, setRFlags_mem, setRip_mem] at hdiff
          refine ⟨_, sz.bytes, ?_, writeOpSize_cells_diff hw_eq hdiff⟩
          have hcr := readOpSize_some_canRead hr
          have hcw := writeOpSize_some_canWrite hw_eq
          dsimp only [instEffectsBase]; simp only [bitTestMemAddr, hseg, memRmwEff, hcr, hcw, ↓reduceIte, List.mem_cons, true_or, or_true]

private theorem evalCmpxchg_write_footprint (sz : OpSize) (dst src : RmOperand)
    (insnLen : Nat) (s : State) (a : BitVec 64)
    (hdiff : (evalCmpxchg sz dst src insnLen s).state.mem.cells a ≠ s.mem.cells a) :
    InWriteFootprint (instEffectsBase s (evalCmpxchg sz dst src insnLen s).state (.cmpxchg sz dst src) insnLen) a := by
  dsimp only [evalCmpxchg] at hdiff
  cases hd : readRmOperand s sz dst insnLen with
  | error msg => simp [hd] at hdiff
  | ok vd =>
    cases hs : readRmOperand s sz src insnLen with
    | error msg => simp [hd, hs] at hdiff
    | ok vs =>
      simp only [hd, hs] at hdiff
      split at hdiff
      · split at hdiff; · simp at hdiff
        rename_i s' hw
        simp only [evalResult_pure_mem, setRip_mem, setRFlags_mem] at hdiff
        have hrmw := writeRmOperand_mem_in_rmRmwEff (readRmOperand_ok_canRead hd) hw hdiff
        cases src with
        | reg _ | reg8 _ => dsimp only [instEffectsBase]; simpa using hrmw
        | mem srcAddr =>
          have hsrcR : s.mem.canRead (evalAddr s srcAddr insnLen) sz.bytes = true :=
            readRmOperand_ok_canRead hs srcAddr rfl
          dsimp only [instEffectsBase]; simpa [hsrcR] using inWriteFootprint_cons hrmw
      · split at hdiff
        · split at hdiff <;> simp at hdiff
        · simp at hdiff

private theorem evalXadd_write_footprint (sz : OpSize) (dst src : RmOperand)
    (insnLen : Nat) (s : State) (a : BitVec 64)
    (hdiff : (evalXadd sz dst src insnLen s).state.mem.cells a ≠ s.mem.cells a) :
    InWriteFootprint (instEffectsBase s (evalXadd sz dst src insnLen s).state (.xadd sz dst src) insnLen) a := by
  dsimp only [evalXadd] at hdiff
  cases hd : readRmOperand s sz dst insnLen with
  | error msg => simp [hd] at hdiff
  | ok vd =>
    cases hs : readRmOperand s sz src insnLen with
    | error msg => simp [hd, hs] at hdiff
    | ok vs =>
      simp only [hd, hs] at hdiff
      cases dst with
      | mem a1 =>
        dsimp only at hdiff
        generalize hw1_eq : writeRmOperand s sz (.mem a1) (computeAdd sz vd vs false s.rflags.df).1 insnLen = r1 at hdiff
        cases r1 with
        | error msg => simp at hdiff
        | ok s1 =>
          simp only at hdiff
          split at hdiff; · simp at hdiff
          rename_i s2 hw2
          simp only [evalResult_pure_mem, setRip_mem, setRFlags_mem] at hdiff
          have hdiff2 := hdiff
          simp only [writeRmOperand] at hw1_eq
          cases hm1 : writeOpSize s.mem sz (evalAddr s a1 insnLen) (computeAdd sz vd vs false s.rflags.df).1 with
          | none => simp [hm1] at hw1_eq
          | some m1 =>
            simp only [hm1, Except.ok.injEq] at hw1_eq; subst hw1_eq
            have hcr1 : s.mem.canRead (evalAddr s a1 insnLen) sz.bytes = true := readRmOperand_ok_canRead hd a1 rfl
            have hcw1 : s.mem.canWrite (evalAddr s a1 insnLen) sz.bytes = true := writeOpSize_some_canWrite hm1
            cases src with
            | reg _ | reg8 _ =>
              simp only [writeRmOperand, Except.ok.injEq] at hw2; subst hw2
              simp only [writeRegSize_mem, writeReg8_mem, setMem_mem] at hdiff2
              refine ⟨evalAddr s a1 insnLen, sz.bytes, ?_, writeOpSize_cells_diff hm1 hdiff2⟩
              dsimp only [instEffectsBase]; simp [rmRmwEff, memRmwEff, hcr1, hcw1]
            | mem a2 =>
              have hcr2 : s.mem.canRead (evalAddr s a2 insnLen) sz.bytes = true := readRmOperand_ok_canRead hs a2 rfl
              simp only [writeRmOperand, setMem_mem] at hw2
              have hea2 : evalAddr (s.setMem m1) a2 insnLen = evalAddr s a2 insnLen := rfl
              rw [hea2] at hw2
              cases hm2 : writeOpSize m1 sz (evalAddr s a2 insnLen) vd with
              | none => simp [hm2] at hw2
              | some m2 =>
                simp only [hm2, Except.ok.injEq] at hw2; subst hw2
                simp only [setMem_mem] at hdiff2
                have hcw2 : s.mem.canWrite (evalAddr s a2 insnLen) sz.bytes = true := by
                  rw [← writeOpSize_canWrite hm1]; exact writeOpSize_some_canWrite hm2
                by_cases hmid : m2.cells a = m1.cells a
                · rw [hmid] at hdiff2
                  refine ⟨evalAddr s a1 insnLen, sz.bytes, ?_, writeOpSize_cells_diff hm1 hdiff2⟩
                  dsimp only [instEffectsBase]; simp [hcr1, hcr2, hcw1, memWriteEff, hcw2]
                · refine ⟨evalAddr s a2 insnLen, sz.bytes, ?_, writeOpSize_cells_diff hm2 hmid⟩
                  dsimp only [instEffectsBase]; simp [hcr1, hcr2, hcw1, memWriteEff, hcw2]
      | reg r | reg8 r =>
        all_goals
          dsimp only at hdiff
          cases hw1 : writeRmOperand s sz src vd insnLen with
          | error msg => simp [hw1] at hdiff
          | ok s1 =>
            simp only [hw1] at hdiff
            split at hdiff; · simp at hdiff
            rename_i s2 hw2
            simp only [evalResult_pure_mem, setRip_mem, setRFlags_mem] at hdiff
            have hdiff2 := hdiff
            simp only [writeRmOperand, Except.ok.injEq] at hw2; subst hw2
            simp only [writeRegSize_mem, writeReg8_mem] at hdiff2
            have hrmw := writeRmOperand_mem_in_rmRmwEff (readRmOperand_ok_canRead hs) hw1 hdiff2
            cases src with
            | reg _ | reg8 _ => simp [writeRmOperand] at hw1; subst hw1; simp at hdiff2
            | mem _ => dsimp only [instEffectsBase]; simpa using hrmw

/-- **Write-footprint completeness (`instEffectsBase`):** across ALL 207 `X86.Instr` constructors,
    every memory cell modified by `execInstPure inst insnLen s` lies inside some
    `Effect.memWrite ea n` emitted by `instEffectsBase`. -/
public theorem execInstPure_write_footprint (inst : Instr) (insnLen : Nat) (s : State) (a : BitVec 64)
    (hdiff : (execInstPure inst insnLen s).state.mem.cells a ≠ s.mem.cells a) :
    InWriteFootprint (instEffectsBase s (execInstPure inst insnLen s).state inst insnLen) a := by
  cases inst with
  | mov sz dst src =>
    dsimp only [execInstPure, execInstWithSvc] at hdiff
    cases hs : readOperand s sz src insnLen with
    | error msg => simp [hs] at hdiff
    | ok v =>
      simp only [hs] at hdiff
      split at hdiff; · simp at hdiff
      rename_i s' hw
      simp only [evalResult_pure_mem, setRip_mem] at hdiff
      have hwf := writeRmOperand_cells_diff hw hdiff
      cases src with
      | reg _ | reg8 _ | imm _ => dsimp only [instEffectsBase]; simpa using hwf
      | mem addr =>
        have hcr : s.mem.canRead (evalAddr s addr insnLen) sz.bytes = true := readOperand_ok_canRead hs addr rfl
        dsimp only [instEffectsBase]; simpa [hcr] using inWriteFootprint_cons hwf
  | movabs _ _ | lea _ _ _
  | jmpRel _ | jccRel _ _ | hlt | ud2 | int3 | nop | pause | cld | std | fence _
  | prefetch _ _ | prefetchw _
  | pmovmskb _ _ | sseShiftImm _ _ _ | pextrw _ _ _ =>
    all_goals (dsimp only [execInstPure, execInstWithSvc] at hdiff; simp at hdiff)
  | bswap sz _ =>
    cases sz <;> (dsimp only [execInstPure, execInstWithSvc] at hdiff; simp at hdiff)
  | signExt op =>
    cases op <;> (dsimp only [execInstPure, execInstWithSvc] at hdiff; simp at hdiff)
  | movzx _ _ _ _ | movsx _ _ _ _ | movsxd _ _ _ | jmpInd _ | ret _
  | movdToXmm _ _ | movqToXmm _ _ | sseShuffle _ _ _ _ | sseShiftReg _ _ _ =>
    all_goals
      dsimp only [execInstPure, execInstWithSvc] at hdiff
      split at hdiff <;> simp at hdiff
  | cvtss2sd _ _ | cvtsd2ss _ _ =>
    all_goals
      dsimp only [execInstPure, execInstWithSvc] at hdiff
      split at hdiff; · simp at hdiff
      split at hdiff <;> simp at hdiff
  | cmovcc _ _ _ _ =>
    dsimp only [execInstPure, execInstWithSvc] at hdiff
    split at hdiff; · simp at hdiff
    split at hdiff; · simp at hdiff
    split at hdiff <;> simp at hdiff
  | ldmxcsr _ =>
    dsimp only [execInstPure, execInstWithSvc] at hdiff
    split at hdiff; · simp at hdiff
    split at hdiff; · simp at hdiff
    split at hdiff <;> simp at hdiff
  | test _ _ _ => exact absurd (congrArg (fun m => m.cells a) (evalTest_mem _ _ _ _ _)) hdiff
  | imul2 _ _ _ => exact absurd (congrArg (fun m => m.cells a) (evalImul2_mem _ _ _ _ _)) hdiff
  | imul3 _ _ _ _ => exact absurd (congrArg (fun m => m.cells a) (evalImul3_mem _ _ _ _ _ _)) hdiff
  | mulDiv _ _ _ => exact absurd (congrArg (fun m => m.cells a) (evalMulDiv_mem _ _ _ _ _)) hdiff
  | bsf _ _ _ => exact absurd (congrArg (fun m => m.cells a) (evalBitScan_mem false _ _ _ _ _)) hdiff
  | bsr _ _ _ => exact absurd (congrArg (fun m => m.cells a) (evalBitScan_mem true _ _ _ _ _)) hdiff
  | tzcnt _ _ _ =>
    cases h : s.cpu.bmi1
    · dsimp only [execInstPure, execInstWithSvc] at hdiff; simp only [h, Bool.false_eq_true, ↓reduceIte] at hdiff
      exact absurd (congrArg (fun m => m.cells a) (evalBitScan_mem false _ _ _ _ _)) hdiff
    · dsimp only [execInstPure, execInstWithSvc] at hdiff; simp only [h, ↓reduceIte] at hdiff
      exact absurd (congrArg (fun m => m.cells a) (evalBitCount_mem false _ _ _ _ _)) hdiff
  | lzcnt _ _ _ =>
    cases h : s.cpu.lzcnt
    · dsimp only [execInstPure, execInstWithSvc] at hdiff; simp only [h, Bool.false_eq_true, ↓reduceIte] at hdiff
      exact absurd (congrArg (fun m => m.cells a) (evalBitScan_mem true _ _ _ _ _)) hdiff
    · dsimp only [execInstPure, execInstWithSvc] at hdiff; simp only [h, ↓reduceIte] at hdiff
      exact absurd (congrArg (fun m => m.cells a) (evalBitCount_mem true _ _ _ _ _)) hdiff
  | popcnt _ _ _ =>
    cases h : s.cpu.popcnt
    · dsimp only [execInstPure, execInstWithSvc] at hdiff; simp [h] at hdiff
    · dsimp only [execInstPure, execInstWithSvc] at hdiff; simp only [h, Bool.not_true, Bool.false_eq_true, ↓reduceIte] at hdiff
      exact absurd (congrArg (fun m => m.cells a) (evalPopcnt_mem _ _ _ _ _)) hdiff
  | cpuid => exact absurd (congrArg (fun m => m.cells a) (evalCpuid_mem _ _)) hdiff
  | xgetbv => exact absurd (congrArg (fun m => m.cells a) (evalXgetbv_mem _ _)) hdiff
  | lahf => exact absurd (congrArg (fun m => m.cells a) (evalLahf_mem _ _)) hdiff
  | sahf => exact absurd (congrArg (fun m => m.cells a) (evalSahf_mem _ _)) hdiff
  | popf _ => exact absurd (congrArg (fun m => m.cells a) (evalPopf_mem _ _ _)) hdiff
  | movbeLoad _ _ _ => exact absurd (congrArg (fun m => m.cells a) (evalMovbeLoad_mem _ _ _ _ _)) hdiff
  | andn _ _ _ _ => exact absurd (congrArg (fun m => m.cells a) (evalAndn_mem _ _ _ _ _ _)) hdiff
  | bextr _ _ _ _ => exact absurd (congrArg (fun m => m.cells a) (evalBextr_mem _ _ _ _ _ _)) hdiff
  | blsi _ _ _ => exact absurd (congrArg (fun m => m.cells a) (evalBlsi_mem _ _ _ _ _)) hdiff
  | blsmsk _ _ _ => exact absurd (congrArg (fun m => m.cells a) (evalBlsmsk_mem _ _ _ _ _)) hdiff
  | blsr _ _ _ => exact absurd (congrArg (fun m => m.cells a) (evalBlsr_mem _ _ _ _ _)) hdiff
  | bzhi _ _ _ _ => exact absurd (congrArg (fun m => m.cells a) (evalBzhi_mem _ _ _ _ _ _)) hdiff
  | mulx _ _ _ _ => exact absurd (congrArg (fun m => m.cells a) (evalMulx_mem _ _ _ _ _ _)) hdiff
  | pdep _ _ _ _ => exact absurd (congrArg (fun m => m.cells a) (evalPdep_mem _ _ _ _ _ _)) hdiff
  | pext _ _ _ _ => exact absurd (congrArg (fun m => m.cells a) (evalPext_mem _ _ _ _ _ _)) hdiff
  | rorx _ _ _ _ => exact absurd (congrArg (fun m => m.cells a) (evalRorx_mem _ _ _ _ _ _)) hdiff
  | shlx _ _ _ _ => exact absurd (congrArg (fun m => m.cells a) (evalShiftX_mem .shl _ _ _ _ _ _)) hdiff
  | shrx _ _ _ _ => exact absurd (congrArg (fun m => m.cells a) (evalShiftX_mem .shr _ _ _ _ _ _)) hdiff
  | sarx _ _ _ _ => exact absurd (congrArg (fun m => m.cells a) (evalShiftX_mem .sar _ _ _ _ _ _)) hdiff
  | adcx _ _ _ => exact absurd (congrArg (fun m => m.cells a) (evalAdcxAdox_mem false _ _ _ _ _)) hdiff
  | adox _ _ _ => exact absurd (congrArg (fun m => m.cells a) (evalAdcxAdox_mem true _ _ _ _ _)) hdiff
  | lods _ _ => exact absurd (congrArg (fun m => m.cells a) (evalLods_mem _ _ _ _)) hdiff
  | pushf sz =>
    dsimp only [execInstPure, execInstWithSvc, evalPushf] at hdiff
    cases hw : writeOpSize s.mem sz (s.readReg64 .rsp - BitVec.ofNat 64 sz.bytes) s.rflags.toBitVec64 with
    | none => simp [hw] at hdiff
    | some m' =>
      simp only [hw, evalResult_pure_mem, setRip_mem, writeReg64_mem, setMem_mem] at hdiff
      refine ⟨s.readReg64 .rsp - BitVec.ofNat 64 sz.bytes, sz.bytes, ?_, writeOpSize_cells_diff hw hdiff⟩
      dsimp only [instEffectsBase]; simp [memWriteEff, writeOpSize_some_canWrite hw]
  | movbeStore sz addr src =>
    dsimp only [execInstPure, execInstWithSvc, evalMovbeStore] at hdiff
    cases h : s.cpu.movbe with
    | false => simp [h] at hdiff
    | true =>
      simp only [h, Bool.not_true, Bool.false_eq_true, ↓reduceIte] at hdiff
      cases hw : writeOpSize s.mem sz (evalAddr s addr insnLen) (bswapOpSize sz (s.readRegSize sz src)) with
      | none => simp [hw] at hdiff
      | some m' =>
        simp only [hw, evalResult_pure_mem, setRip_mem, setMem_mem] at hdiff
        refine ⟨evalAddr s addr insnLen, sz.bytes, ?_, writeOpSize_cells_diff hw hdiff⟩
        dsimp only [instEffectsBase]; simp [h, memWriteEff, writeOpSize_some_canWrite hw]
  | cmpxchg16b addr | lockCmpxchg16b addr =>
    all_goals exact evalCmpxchg16b_write_footprint addr insnLen s a hdiff
  | sseBitwise _ _ _ => exact absurd (congrArg (fun m => m.cells a) (evalSseBitwise_mem _ _ _ _ _)) hdiff
  | ssePackedInt _ _ _ => exact absurd (congrArg (fun m => m.cells a) (evalSsePackedInt_mem _ _ _ _ _)) hdiff
  | pinsrw _ _ _ => exact absurd (congrArg (fun m => m.cells a) (evalPinsrw_mem _ _ _ _ _)) hdiff
  | sseFpBin _ _ _ _ => exact absurd (congrArg (fun m => m.cells a) (evalSseFpBin_mem _ _ _ _ _ _)) hdiff
  | sseFpSqrt _ _ _ => exact absurd (congrArg (fun m => m.cells a) (evalSseFpSqrt_mem _ _ _ _ _)) hdiff
  | sseFpCmp _ _ _ _ => exact absurd (congrArg (fun m => m.cells a) (evalSseFpCmp_mem _ _ _ _ _ _)) hdiff
  | cvtsi2s _ _ _ _ => exact absurd (congrArg (fun m => m.cells a) (evalCvtSi2S_mem _ _ _ _ _ _)) hdiff
  | cvtts2si _ _ _ _ => exact absurd (congrArg (fun m => m.cells a) (evalCvtS2Si_mem true _ _ _ _ _ _)) hdiff
  | cvts2si _ _ _ _ => exact absurd (congrArg (fun m => m.cells a) (evalCvtS2Si_mem false _ _ _ _ _ _)) hdiff
  | ssePackedIntExt _ _ _ => exact absurd (congrArg (fun m => m.cells a) (evalSsePackedIntExt_mem _ _ _ _ _)) hdiff
  | ssePackedFp _ _ _ _ => exact absurd (congrArg (fun m => m.cells a) (evalSsePackedFp_mem _ _ _ _ _ _)) hdiff
  | ssePackedFpCmp _ _ _ _ => exact absurd (congrArg (fun m => m.cells a) (evalSsePackedFpCmp_mem _ _ _ _ _ _)) hdiff
  | sseCvt _ _ _ => exact absurd (congrArg (fun m => m.cells a) (evalSseCvt_mem _ _ _ _ _)) hdiff
  | sseRound _ _ _ _ => exact absurd (congrArg (fun m => m.cells a) (evalSseRound_mem _ _ _ _ _ _)) hdiff
  | sseShufFp _ _ _ _ => exact absurd (congrArg (fun m => m.cells a) (evalSseShufFp_mem _ _ _ _ _ _)) hdiff
  | sseFpLane _ _ _ => exact absurd (congrArg (fun m => m.cells a) (evalSseFpLane_mem _ _ _ _ _)) hdiff
  | sseMovmskFp _ _ _ => dsimp only [execInstPure, execInstWithSvc, evalSseMovmskFp] at hdiff; simp at hdiff
  | lddqu _ _ => exact absurd (congrArg (fun m => m.cells a) (evalLddqu_mem _ _ _ _)) hdiff
  | palignr _ _ _ => exact absurd (congrArg (fun m => m.cells a) (evalPalignr_mem _ _ _ _ _)) hdiff
  | sseBlendImm _ _ _ _ => exact absurd (congrArg (fun m => m.cells a) (evalSseBlendImm_mem _ _ _ _ _ _)) hdiff
  | sseBlendVar _ _ _ => exact absurd (congrArg (fun m => m.cells a) (evalSseBlendVar_mem _ _ _ _ _)) hdiff
  | ptest _ _ => exact absurd (congrArg (fun m => m.cells a) (evalPtest_mem _ _ _ _)) hdiff
  | ssePmovExt _ _ _ => exact absurd (congrArg (fun m => m.cells a) (evalSsePmovExt_mem _ _ _ _ _)) hdiff
  | pinsr _ _ _ _ => exact absurd (congrArg (fun m => m.cells a) (evalPinsr_mem _ _ _ _ _ _)) hdiff
  | insertps _ _ _ => exact absurd (congrArg (fun m => m.cells a) (evalInsertps_mem _ _ _ _ _)) hdiff
  | movntdqa _ _ => exact absurd (congrArg (fun m => m.cells a) (evalMovntdqa_mem _ _ _ _)) hdiff
  | crc32 dstSz _ _ _ => exact absurd (congrArg (fun m => m.cells a) (evalCrc32_mem dstSz _ _ _ _ _)) hdiff
  | pcmpStr _ _ _ _ => exact absurd (congrArg (fun m => m.cells a) (evalPcmpStr_mem _ _ _ _ _ _)) hdiff
  | syscall => dsimp only [execInstPure, execInstWithSvc] at hdiff; simp [noSyscalls] at hdiff
  | xchg sz dst src =>
    dsimp only [execInstPure, execInstWithSvc] at hdiff
    cases hd : readRmOperand s sz dst insnLen with
    | error msg => simp [hd] at hdiff
    | ok vDst =>
      cases hs : readRmOperand s sz src insnLen with
      | error msg => simp [hd, hs] at hdiff
      | ok vSrc =>
        simp only [hd, hs] at hdiff
        cases dst with
        | mem a1 =>
          dsimp only at hdiff
          cases hw1 : writeRmOperand s sz (.mem a1) vSrc insnLen with
          | error msg => simp [hw1] at hdiff
          | ok s1 =>
            simp only [hw1] at hdiff
            split at hdiff; · simp at hdiff
            rename_i s2 hw2
            simp only [evalResult_pure_mem, setRip_mem] at hdiff
            have hdiff2 := hdiff
            simp only [writeRmOperand] at hw1
            cases hm1 : writeOpSize s.mem sz (evalAddr s a1 insnLen) vSrc with
            | none => simp [hm1] at hw1
            | some m1 =>
              simp only [hm1, Except.ok.injEq] at hw1; subst hw1
              have hcr1 : s.mem.canRead (evalAddr s a1 insnLen) sz.bytes = true := readRmOperand_ok_canRead hd a1 rfl
              have hcw1 : s.mem.canWrite (evalAddr s a1 insnLen) sz.bytes = true := writeOpSize_some_canWrite hm1
              cases src with
              | reg _ | reg8 _ =>
                simp only [writeRmOperand, Except.ok.injEq] at hw2; subst hw2
                simp only [writeRegSize_mem, writeReg8_mem, setMem_mem] at hdiff2
                refine ⟨evalAddr s a1 insnLen, sz.bytes, ?_, writeOpSize_cells_diff hm1 hdiff2⟩
                dsimp only [instEffectsBase]; simp [rmRmwEff, memRmwEff, hcr1, hcw1]
              | mem a2 =>
                have hcr2 : s.mem.canRead (evalAddr s a2 insnLen) sz.bytes = true := readRmOperand_ok_canRead hs a2 rfl
                simp only [writeRmOperand, setMem_mem] at hw2
                have hea2 : evalAddr (s.setMem m1) a2 insnLen = evalAddr s a2 insnLen := rfl
                rw [hea2] at hw2
                cases hm2 : writeOpSize m1 sz (evalAddr s a2 insnLen) vDst with
                | none => simp [hm2] at hw2
                | some m2 =>
                  simp only [hm2, Except.ok.injEq] at hw2; subst hw2
                  simp only [setMem_mem] at hdiff2
                  have hcw2 : s.mem.canWrite (evalAddr s a2 insnLen) sz.bytes = true := by
                    rw [← writeOpSize_canWrite hm1]; exact writeOpSize_some_canWrite hm2
                  by_cases hmid : m2.cells a = m1.cells a
                  · rw [hmid] at hdiff2
                    refine ⟨evalAddr s a1 insnLen, sz.bytes, ?_, writeOpSize_cells_diff hm1 hdiff2⟩
                    dsimp only [instEffectsBase]; simp [hcr1, hcr2, hcw1, memWriteEff, hcw2]
                  · refine ⟨evalAddr s a2 insnLen, sz.bytes, ?_, writeOpSize_cells_diff hm2 hmid⟩
                    dsimp only [instEffectsBase]; simp [hcr1, hcr2, hcw1, memWriteEff, hcw2]
        | reg _ | reg8 _ =>
          all_goals
            cases src with
            | reg _ | reg8 _ => simp [writeRmOperand] at hdiff
            | mem a2 =>
              dsimp only at hdiff
              cases hw1 : writeRmOperand s sz (.mem a2) vDst insnLen with
              | error msg => simp [hw1] at hdiff
              | ok s1 =>
                simp only [hw1] at hdiff
                split at hdiff; · simp at hdiff
                rename_i s2 hw2
                simp only [evalResult_pure_mem, setRip_mem] at hdiff
                have hdiff2 := hdiff
                simp only [writeRmOperand, Except.ok.injEq] at hw2; subst hw2
                simp only [writeRegSize_mem, writeReg8_mem] at hdiff2
                dsimp only [instEffectsBase]; simpa using writeRmOperand_mem_in_rmRmwEff (readRmOperand_ok_canRead hs) hw1 hdiff2
  | setcc cc dst =>
    dsimp only [execInstPure, execInstWithSvc] at hdiff
    split at hdiff; · simp at hdiff
    rename_i s' hw
    simp only [evalResult_pure_mem, setRip_mem] at hdiff
    dsimp only [instEffectsBase]; simpa using writeRmOperand_cells_diff hw hdiff
  | push sz src =>
    dsimp only [execInstPure, execInstWithSvc] at hdiff
    cases hs : readOperand s sz src insnLen with
    | error msg => simp [hs] at hdiff
    | ok v =>
      simp only [hs] at hdiff
      cases hw : writeOpSize s.mem sz (s.readReg64 .rsp - BitVec.ofNat 64 sz.bytes) v with
      | none => simp [hw] at hdiff
      | some m' =>
        simp only [hw, evalResult_pure_mem, setRip_mem, writeReg64_mem, setMem_mem] at hdiff
        have hcw := writeOpSize_some_canWrite hw
        have hsp := writeOpSize_cells_diff hw hdiff
        cases src with
        | reg _ | reg8 _ | imm _ =>
          refine ⟨_, sz.bytes, ?_, hsp⟩; dsimp only [instEffectsBase]; simp [memWriteEff, hcw]
        | mem addr =>
          have hcr : s.mem.canRead (evalAddr s addr insnLen) sz.bytes = true := readOperand_ok_canRead hs addr rfl
          refine ⟨_, sz.bytes, ?_, hsp⟩; dsimp only [instEffectsBase]; simp [hcr, memWriteEff, hcw]
  | pop sz dst =>
    dsimp only [execInstPure, execInstWithSvc] at hdiff
    cases hr : readOpSize s.mem sz (s.readReg64 .rsp) with
    | none => simp [hr] at hdiff
    | some v =>
      simp only [hr] at hdiff
      let s1 := s.writeReg64 .rsp (s.readReg64 .rsp + BitVec.ofNat 64 sz.bytes)
      split at hdiff; · simp at hdiff
      rename_i s2 hw
      simp only [evalResult_pure_mem, setRip_mem] at hdiff
      have hwf := writeRmOperand_cells_diff (s := s1) hw hdiff
      dsimp only [instEffectsBase]; simpa [readOpSize_some_canRead hr, s1] using inWriteFootprint_cons hwf
  | alu op sz dst src => exact evalAlu_write_footprint op sz dst src insnLen s a hdiff
  | unary op sz dst => exact evalUnary_write_footprint op sz dst insnLen s a hdiff
  | shift op sz dst cnt =>
    exact inWriteFootprint_append_left (evalShift_write_footprint op sz dst cnt insnLen s a hdiff)
  | shld sz dst src cnt => exact evalShldShrd_write_footprint true sz dst src cnt insnLen s a hdiff
  | shrd sz dst src cnt => exact evalShldShrd_write_footprint false sz dst src cnt insnLen s a hdiff
  | bitTest op sz dst bit => exact evalBitTest_write_footprint op sz dst bit insnLen s a hdiff
  | cmpxchg sz dst src => exact evalCmpxchg_write_footprint sz dst src insnLen s a hdiff
  | xadd sz dst src => exact evalXadd_write_footprint sz dst src insnLen s a hdiff
  | callRel disp =>
    dsimp only [execInstPure, execInstWithSvc] at hdiff
    cases hw : writeOpSize s.mem .Q64 (s.readReg64 .rsp - 8#64) (s.rip + BitVec.ofNat 64 insnLen) with
    | none => simp [hw] at hdiff
    | some m' =>
      simp only [hw, evalResult_pure_mem, setRip_mem, writeReg64_mem, setMem_mem] at hdiff
      refine ⟨s.readReg64 .rsp - 8#64, 8, ?_, writeOpSize_cells_diff hw hdiff⟩
      dsimp only [instEffectsBase]; simp [memWriteEff, writeOpSize_some_canWrite hw]
  | callInd target =>
    dsimp only [execInstPure, execInstWithSvc] at hdiff
    cases hr : readRmOperand s .Q64 target insnLen with
    | error msg => simp [hr] at hdiff
    | ok tgt =>
      simp only [hr] at hdiff
      cases hw : writeOpSize s.mem .Q64 (s.readReg64 .rsp - 8#64) (s.rip + BitVec.ofNat 64 insnLen) with
      | none => simp [hw] at hdiff
      | some m' =>
        simp only [hw, evalResult_pure_mem, setRip_mem, writeReg64_mem, setMem_mem] at hdiff
        have hcw := writeOpSize_some_canWrite hw
        have hsp := writeOpSize_cells_diff hw hdiff
        cases target with
        | reg _ | reg8 _ => refine ⟨_, 8, ?_, hsp⟩; dsimp only [instEffectsBase]; simp [memWriteEff, hcw]
        | mem addr =>
          have hcr : s.mem.canRead (evalAddr s addr insnLen) 8 = true := readRmOperand_ok_canRead hr addr rfl
          refine ⟨_, 8, ?_, hsp⟩; dsimp only [instEffectsBase]; simp [hcr, memWriteEff, hcw]
  | movs sz pfx =>
    dsimp only [execInstPure, execInstWithSvc] at hdiff
    cases hzero : (pfx != .none && s.readReg64 .rcx == 0#64) with
    | true => simp [hzero] at hdiff
    | false =>
      simp only [hzero, Bool.false_eq_true, ↓reduceIte] at hdiff
      cases hr : readOpSize s.mem sz (s.readReg64 .rsi) with
      | none => simp [hr] at hdiff
      | some v =>
        simp only [hr] at hdiff
        cases hw : writeOpSize s.mem sz (s.readReg64 .rdi) v with
        | none => simp [hw] at hdiff
        | some m' =>
          simp only [hw] at hdiff
          have hdiff' : m'.cells a ≠ s.mem.cells a := by split at hdiff <;> simpa using hdiff
          refine ⟨s.readReg64 .rdi, sz.bytes, ?_, writeOpSize_cells_diff hw hdiff'⟩
          dsimp only [instEffectsBase]; simp [hzero, readOpSize_some_canRead hr, memWriteEff, writeOpSize_some_canWrite hw]
  | stos sz pfx =>
    dsimp only [execInstPure, execInstWithSvc] at hdiff
    cases hzero : (pfx != .none && s.readReg64 .rcx == 0#64) with
    | true => simp [hzero] at hdiff
    | false =>
      simp only [hzero, Bool.false_eq_true, ↓reduceIte] at hdiff
      cases hw : writeOpSize s.mem sz (s.readReg64 .rdi) (s.readRegSize sz .rax) with
      | none => simp [hw] at hdiff
      | some m' =>
        simp only [hw] at hdiff
        have hdiff' : m'.cells a ≠ s.mem.cells a := by split at hdiff <;> simpa using hdiff
        refine ⟨s.readReg64 .rdi, sz.bytes, ?_, writeOpSize_cells_diff hw hdiff'⟩
        dsimp only [instEffectsBase]; simp [hzero, memWriteEff, writeOpSize_some_canWrite hw]
  | scas sz pfx =>
    dsimp only [execInstPure, execInstWithSvc] at hdiff
    split at hdiff; · simp at hdiff
    split at hdiff; · simp at hdiff
    split at hdiff <;> simp at hdiff
  | cmps sz pfx =>
    dsimp only [execInstPure, execInstWithSvc] at hdiff
    split at hdiff; · simp at hdiff
    split at hdiff
    · simp at hdiff
    · simp at hdiff
    · split at hdiff <;> simp at hdiff
  | lockAlu op sz addr src =>
    have h := evalAlu_write_footprint op sz (.mem addr) src insnLen s a hdiff
    cases op <;> cases src <;> (dsimp only [instEffectsBase] at h ⊢; simpa [rmRmwEff] using h)
  | lockIncDec op sz addr =>
    dsimp only [instEffectsBase]; simpa [rmRmwEff] using evalUnary_write_footprint op sz (.mem addr) insnLen s a hdiff
  | lockCmpxchg sz addr src =>
    have h := evalCmpxchg_write_footprint sz (.mem addr) src insnLen s a hdiff
    cases src <;> (dsimp only [instEffectsBase] at h ⊢; simpa [rmRmwEff] using h)
  | lockXadd sz addr src =>
    have h := evalXadd_write_footprint sz (.mem addr) src insnLen s a hdiff
    cases src <;> (dsimp only [instEffectsBase] at h ⊢; simpa [rmRmwEff] using h)
  | xchgMem sz addr reg =>
    dsimp only [execInstPure, execInstWithSvc] at hdiff
    cases hd : readRmOperand s sz (.mem addr) insnLen with
    | error msg => simp [hd] at hdiff
    | ok vMem =>
      cases hs : readRmOperand s sz reg insnLen with
      | error msg => simp [hd, hs] at hdiff
      | ok vReg =>
        simp only [hd, hs] at hdiff
        cases hw1 : writeRmOperand s sz (.mem addr) vReg insnLen with
        | error msg => simp [hw1] at hdiff
        | ok s1 =>
          simp only [hw1] at hdiff
          split at hdiff; · simp at hdiff
          rename_i s2 hw2
          simp only [evalResult_pure_mem, setRip_mem] at hdiff
          have hdiff2 := hdiff
          simp only [writeRmOperand] at hw1
          cases hm1 : writeOpSize s.mem sz (evalAddr s addr insnLen) vReg with
          | none => simp [hm1] at hw1
          | some m1 =>
            simp only [hm1, Except.ok.injEq] at hw1; subst hw1
            have hcr1 : s.mem.canRead (evalAddr s addr insnLen) sz.bytes = true := readRmOperand_ok_canRead hd addr rfl
            have hcw1 : s.mem.canWrite (evalAddr s addr insnLen) sz.bytes = true := writeOpSize_some_canWrite hm1
            cases reg with
            | reg _ | reg8 _ =>
              simp only [writeRmOperand, Except.ok.injEq] at hw2; subst hw2
              simp only [writeRegSize_mem, writeReg8_mem, setMem_mem] at hdiff2
              refine ⟨evalAddr s addr insnLen, sz.bytes, ?_, writeOpSize_cells_diff hm1 hdiff2⟩
              dsimp only [instEffectsBase]; simp [memRmwEff, hcr1, hcw1]
            | mem regAddr =>
              have hcr2 : s.mem.canRead (evalAddr s regAddr insnLen) sz.bytes = true := readRmOperand_ok_canRead hs regAddr rfl
              simp only [writeRmOperand, setMem_mem] at hw2
              have hea2 : evalAddr (s.setMem m1) regAddr insnLen = evalAddr s regAddr insnLen := rfl
              rw [hea2] at hw2
              cases hm2 : writeOpSize m1 sz (evalAddr s regAddr insnLen) vMem with
              | none => simp [hm2] at hw2
              | some m2 =>
                simp only [hm2, Except.ok.injEq] at hw2; subst hw2
                simp only [setMem_mem] at hdiff2
                have hcw2 : s.mem.canWrite (evalAddr s regAddr insnLen) sz.bytes = true := by
                  rw [← writeOpSize_canWrite hm1]; exact writeOpSize_some_canWrite hm2
                by_cases hmid : m2.cells a = m1.cells a
                · rw [hmid] at hdiff2
                  refine ⟨evalAddr s addr insnLen, sz.bytes, ?_, writeOpSize_cells_diff hm1 hdiff2⟩
                  dsimp only [instEffectsBase]; simp [hcr1, hcr2, hcw1, memWriteEff, hcw2]
                · refine ⟨evalAddr s regAddr insnLen, sz.bytes, ?_, writeOpSize_cells_diff hm2 hmid⟩
                  dsimp only [instEffectsBase]; simp [hcr1, hcr2, hcw1, memWriteEff, hcw2]
  | lockBitTest op sz addr bit =>
    have h := evalBitTest_write_footprint op sz (.mem addr) bit insnLen s a hdiff
    dsimp only [instEffectsBase] at h ⊢; simpa using h
  | sseMove128 kind dst src =>
    dsimp only [execInstPure, execInstWithSvc, evalSseMove128] at hdiff
    cases dst <;> cases src
    · simp [readXmmRm128] at hdiff
    · rename_i d srcAddr
      cases hr : readXmmRm128 s (.mem srcAddr) insnLen (kind == .movaps || kind == .movdqa) <;> simp [hr] at hdiff
    · rename_i dstAddr r
      simp only [readXmmRm128] at hdiff
      cases hw : writeMem128 s.mem (evalAddr s dstAddr insnLen) (s.readXmm r) (kind == .movaps || kind == .movdqa) with
      | error msg => simp [hw] at hdiff
      | ok m' =>
        simp only [hw, evalResult_pure_mem, setRip_mem, setMem_mem] at hdiff
        rcases writeMem128_ok_spec hw with ⟨hnotMis, hcw, _⟩
        refine ⟨evalAddr s dstAddr insnLen, 16, ?_, writeMem128_cells_diff hw hdiff⟩
        dsimp only [instEffectsBase]; simp [xmmWriteEff, memWriteEff, hnotMis, hcw]
    · simp at hdiff
  | movss dst src =>
    cases dst <;> cases src <;> (dsimp only [execInstPure, execInstWithSvc, evalMovScalar] at hdiff)
    · simp at hdiff
    · split at hdiff <;> simp at hdiff
    · split at hdiff; · simp at hdiff
      rename_i m' hw_eq
      simp only [Bool.false_eq_true, ↓reduceIte] at hw_eq
      simp only [evalResult_pure_mem, setRip_mem, setMem_mem] at hdiff
      refine ⟨_, 4, ?_, writeOpSize_cells_diff hw_eq hdiff⟩
      dsimp only [instEffectsBase]; simp [xmmReadEff, xmmWriteEff, memWriteEff, writeOpSize_some_canWrite hw_eq]
    · simp at hdiff
  | movsd dst src =>
    cases dst <;> cases src <;> (dsimp only [execInstPure, execInstWithSvc, evalMovScalar] at hdiff)
    · simp at hdiff
    · split at hdiff <;> simp at hdiff
    · split at hdiff; · simp at hdiff
      rename_i m' hw_eq
      simp only [↓reduceIte] at hw_eq
      simp only [evalResult_pure_mem, setRip_mem, setMem_mem] at hdiff
      refine ⟨_, 8, ?_, writeOpSize_cells_diff hw_eq hdiff⟩
      dsimp only [instEffectsBase]; simp [xmmReadEff, xmmWriteEff, memWriteEff, writeOpSize_some_canWrite hw_eq]
    · simp at hdiff
  | movdFromXmm dst src =>
    dsimp only [execInstPure, execInstWithSvc] at hdiff
    split at hdiff; · simp at hdiff
    rename_i s' hw
    simp only [evalResult_pure_mem, setRip_mem] at hdiff
    dsimp only [instEffectsBase]; simpa using writeRmOperand_cells_diff hw hdiff
  | movqFromXmm dst src =>
    dsimp only [execInstPure, execInstWithSvc] at hdiff
    split at hdiff; · simp at hdiff
    rename_i s' hw
    simp only [evalResult_pure_mem, setRip_mem] at hdiff
    dsimp only [instEffectsBase]; simpa using writeRmOperand_cells_diff hw hdiff
  | movqXmm dst src =>
    dsimp only [execInstPure, execInstWithSvc, evalMovqXmm] at hdiff
    cases dst <;> cases src
    · simp [readXmmRm64] at hdiff
    · rename_i d srcAddr
      cases hr : readXmmRm64 s (.mem srcAddr) insnLen <;> simp [hr] at hdiff
    · rename_i dstAddr r
      simp only [readXmmRm64] at hdiff
      cases hw : writeOpSize s.mem .Q64 (evalAddr s dstAddr insnLen) ((s.readXmm r).extractLsb' 0 64) with
      | none => simp [hw] at hdiff
      | some m' =>
        simp only [hw, evalResult_pure_mem, setRip_mem, setMem_mem] at hdiff
        refine ⟨evalAddr s dstAddr insnLen, 8, ?_, writeOpSize_cells_diff hw hdiff⟩
        dsimp only [instEffectsBase]; simp [xmmWriteEff, memWriteEff, writeOpSize_some_canWrite hw]
    · simp at hdiff
  | stmxcsr dst =>
    dsimp only [execInstPure, execInstWithSvc] at hdiff
    split at hdiff; · simp at hdiff
    rename_i m' hw
    simp only [evalResult_pure_mem, setRip_mem, setMem_mem] at hdiff
    refine ⟨evalAddr s dst insnLen, 4, ?_, writeOpSize_cells_diff hw hdiff⟩
    dsimp only [instEffectsBase]; simp [memWriteEff, writeOpSize_some_canWrite hw]
  | sseHalfMem op reg addr =>
    dsimp only [execInstPure, execInstWithSvc, evalSseHalfMem] at hdiff
    cases op with
    | movlpsLoad | movlpdLoad | movhpsLoad | movhpdLoad =>
      all_goals cases hr : readOpSize s.mem .Q64 (evalAddr s addr insnLen) <;> simp [hr] at hdiff
    | movlpsStore | movlpdStore | movhpsStore | movhpdStore =>
      all_goals
        dsimp only at hdiff
        split at hdiff; · simp at hdiff
        rename_i m' hw
        simp only [evalResult_pure_mem, setRip_mem, setMem_mem] at hdiff
        refine ⟨evalAddr s addr insnLen, 8, ?_, writeOpSize_cells_diff hw hdiff⟩
        dsimp only [instEffectsBase]; simp [memWriteEff, writeOpSize_some_canWrite hw]
  | pextr w dst src imm =>
    dsimp only [execInstPure, execInstWithSvc, evalPextr] at hdiff
    cases h : s.cpu.sse4_1 with
    | false => simp [h] at hdiff
    | true =>
      simp only [h, Bool.not_true, Bool.false_eq_true, ↓reduceIte] at hdiff
      cases w <;>
        (dsimp only at hdiff
         split at hdiff; · simp at hdiff
         rename_i s' hw
         simp only [evalResult_pure_mem, setRip_mem] at hdiff
         dsimp only [instEffectsBase]; simpa [h, SseElemWidth.bytes] using writePextrDst_cells_diff hw hdiff)
  | pextrw41 dst src imm =>
    dsimp only [execInstPure, execInstWithSvc, evalPextrw41] at hdiff
    cases h : s.cpu.sse4_1 with
    | false => simp [h] at hdiff
    | true =>
      simp only [h, Bool.not_true, Bool.false_eq_true, ↓reduceIte] at hdiff
      split at hdiff; · simp at hdiff
      rename_i s' hw
      simp only [evalResult_pure_mem, setRip_mem] at hdiff
      dsimp only [instEffectsBase]; simpa [h] using writePextrDst_cells_diff hw hdiff
  | extractps dst src imm =>
    dsimp only [execInstPure, execInstWithSvc, evalExtractps] at hdiff
    cases h : s.cpu.sse4_1 with
    | false => simp [h] at hdiff
    | true =>
      simp only [h, Bool.not_true, Bool.false_eq_true, ↓reduceIte] at hdiff
      split at hdiff; · simp at hdiff
      rename_i s' hw
      simp only [evalResult_pure_mem, setRip_mem] at hdiff
      dsimp only [instEffectsBase]; simpa [h] using writePextrDst_cells_diff hw hdiff
  | movnti sz addr src =>
    dsimp only [execInstPure, execInstWithSvc, evalMovnti] at hdiff
    cases hw : writeOpSize s.mem sz (evalAddr s addr insnLen) (s.readRegSize sz src) with
    | none => simp [hw] at hdiff
    | some m' =>
      simp only [hw, evalResult_pure_mem, setRip_mem, setMem_mem] at hdiff
      refine ⟨evalAddr s addr insnLen, sz.bytes, ?_, writeOpSize_cells_diff hw hdiff⟩
      dsimp only [instEffectsBase]; simp [memWriteEff, writeOpSize_some_canWrite hw]
  | movnt128 kind addr src =>
    dsimp only [execInstPure, execInstWithSvc, evalMovnt128] at hdiff
    cases hw : writeMem128 s.mem (evalAddr s addr insnLen) (s.readXmm src) true with
    | error _ => simp [hw] at hdiff
    | ok m' =>
      simp only [hw, evalResult_pure_mem, setRip_mem, setMem_mem] at hdiff
      rcases writeMem128_ok_spec hw with ⟨hnotMis, hcw, _⟩
      have hal : ((evalAddr s addr insnLen &&& 15#64) == 0#64) = true := by
        simp only [Bool.true_and, bne, Bool.not_eq_false'] at hnotMis
        exact hnotMis
      refine ⟨evalAddr s addr insnLen, 16, ?_, writeMem128_cells_diff hw hdiff⟩
      dsimp only [instEffectsBase]; simp [hal, memWriteEff, hcw]
  -- Wave 2B: AVX / AVX2 / F16C / FMA3
  | vzeroupper => exact absurd (congrArg (fun m => m.cells a) (evalVzeroupper_mem _ _)) hdiff
  | vzeroall => exact absurd (congrArg (fun m => m.cells a) (evalVzeroall_mem _ _)) hdiff
  | vexMoveLoad _ _ _ _ => exact absurd (congrArg (fun m => m.cells a) (evalVexMoveLoad_mem _ _ _ _ _ _)) hdiff
  | vexMovdToXmm _ _ => exact absurd (congrArg (fun m => m.cells a) (evalVexMovdToXmm_mem _ _ _ _)) hdiff
  | vexMovqToXmm _ _ => exact absurd (congrArg (fun m => m.cells a) (evalVexMovqToXmm_mem _ _ _ _)) hdiff
  | vexMovqXmm _ _ => exact absurd (congrArg (fun m => m.cells a) (evalVexMovqXmm_mem _ _ _ _)) hdiff
  | vexMovScalarLoad _ _ _ => exact absurd (congrArg (fun m => m.cells a) (evalVexMovScalarLoad_mem _ _ _ _ _)) hdiff
  | vexMovScalarReg _ _ _ _ => exact absurd (congrArg (fun m => m.cells a) (evalVexMovScalarReg_mem _ _ _ _ _ _)) hdiff
  | vexHalfMemLoad _ _ _ _ => exact absurd (congrArg (fun m => m.cells a) (evalVexHalfMemLoad_mem _ _ _ _ _ _)) hdiff
  | vexBitwise _ _ _ _ _ _ => exact absurd (congrArg (fun m => m.cells a) (evalVexBitwise_mem _ _ _ _ _ _ _ _)) hdiff
  | vexTest _ _ _ _ => exact absurd (congrArg (fun m => m.cells a) (evalVexTest_mem _ _ _ _ _ _)) hdiff
  | vexMovmsk _ _ _ _ => exact absurd (congrArg (fun m => m.cells a) (evalVexMovmsk_mem _ _ _ _ _ _)) hdiff
  | vexPackedInt _ _ _ _ _ => exact absurd (congrArg (fun m => m.cells a) (evalVexPackedInt_mem _ _ _ _ _ _ _)) hdiff
  | vexPackedIntExt _ _ _ _ _ => exact absurd (congrArg (fun m => m.cells a) (evalVexPackedIntExt_mem _ _ _ _ _ _ _)) hdiff
  | vexShuffle _ _ _ _ _ => exact absurd (congrArg (fun m => m.cells a) (evalVexShuffle_mem _ _ _ _ _ _ _)) hdiff
  | vexShiftImm _ _ _ _ _ => exact absurd (congrArg (fun m => m.cells a) (evalVexShiftImm_mem _ _ _ _ _ _ _)) hdiff
  | vexShiftReg _ _ _ _ _ => exact absurd (congrArg (fun m => m.cells a) (evalVexShiftReg_mem _ _ _ _ _ _ _)) hdiff
  | vexVarShift _ _ _ _ _ => exact absurd (congrArg (fun m => m.cells a) (evalVexVarShift_mem _ _ _ _ _ _ _)) hdiff
  | vexPalignr _ _ _ _ _ => exact absurd (congrArg (fun m => m.cells a) (evalVexPalignr_mem _ _ _ _ _ _ _)) hdiff
  | vexBlendImm _ _ _ _ _ _ => exact absurd (congrArg (fun m => m.cells a) (evalVexBlendImm_mem _ _ _ _ _ _ _ _)) hdiff
  | vexBlendVar _ _ _ _ _ _ => exact absurd (congrArg (fun m => m.cells a) (evalVexBlendVar_mem _ _ _ _ _ _ _ _)) hdiff
  | vexPmovExt _ _ _ _ => exact absurd (congrArg (fun m => m.cells a) (evalVexPmovExt_mem _ _ _ _ _ _)) hdiff
  | vexPinsr _ _ _ _ _ => exact absurd (congrArg (fun m => m.cells a) (evalVexPinsr_mem _ _ _ _ _ _ _)) hdiff
  | vexInsertps _ _ _ _ => exact absurd (congrArg (fun m => m.cells a) (evalVexInsertps_mem _ _ _ _ _ _)) hdiff
  | vexBroadcast _ _ _ _ => exact absurd (congrArg (fun m => m.cells a) (evalVexBroadcast_mem _ _ _ _ _ _)) hdiff
  | vexInsert128 _ _ _ _ _ => exact absurd (congrArg (fun m => m.cells a) (evalVexInsert128_mem _ _ _ _ _ _ _)) hdiff
  | vexPerm2x128 _ _ _ _ _ => exact absurd (congrArg (fun m => m.cells a) (evalVexPerm2x128_mem _ _ _ _ _ _ _)) hdiff
  | vexPerm _ _ _ _ _ _ => exact absurd (congrArg (fun m => m.cells a) (evalVexPerm_mem _ _ _ _ _ _ _ _)) hdiff
  | vexShufFp _ _ _ _ _ _ => exact absurd (congrArg (fun m => m.cells a) (evalVexShufFp_mem _ _ _ _ _ _ _ _)) hdiff
  | vexFpLane _ _ _ _ _ => exact absurd (congrArg (fun m => m.cells a) (evalVexFpLane_mem _ _ _ _ _ _ _)) hdiff
  | vexMaskmovLoad _ _ _ _ _ => exact absurd (congrArg (fun m => m.cells a) (evalVexMaskmovLoad_mem _ _ _ _ _ _ _)) hdiff
  | vexScalarFp _ _ _ _ _ => exact absurd (congrArg (fun m => m.cells a) (evalVexScalarFp_mem _ _ _ _ _ _ _)) hdiff
  | vexScalarFpCmp _ _ _ _ _ => exact absurd (congrArg (fun m => m.cells a) (evalVexScalarFpCmp_mem _ _ _ _ _ _ _)) hdiff
  | vexUcomi _ _ _ _ => exact absurd (congrArg (fun m => m.cells a) (evalVexUcomi_mem _ _ _ _ _ _)) hdiff
  | vexScalarCvt _ _ _ _ => exact absurd (congrArg (fun m => m.cells a) (evalVexScalarCvt_mem _ _ _ _ _ _)) hdiff
  | vexCvtFpToGp _ _ _ _ _ => exact absurd (congrArg (fun m => m.cells a) (evalVexCvtFpToGp_mem _ _ _ _ _ _ _)) hdiff
  | vexCvtGpToFp _ _ _ _ _ => exact absurd (congrArg (fun m => m.cells a) (evalVexCvtGpToFp_mem _ _ _ _ _ _ _)) hdiff
  | vexPackedFp _ _ _ _ _ _ => exact absurd (congrArg (fun m => m.cells a) (evalVexPackedFp_mem _ _ _ _ _ _ _ _)) hdiff
  | vexPackedFpCmp _ _ _ _ _ _ => exact absurd (congrArg (fun m => m.cells a) (evalVexPackedFpCmp_mem _ _ _ _ _ _ _ _)) hdiff
  | vexCvt _ _ _ _ => exact absurd (congrArg (fun m => m.cells a) (evalVexCvt_mem _ _ _ _ _ _)) hdiff
  | vexRound _ _ _ _ _ _ => exact absurd (congrArg (fun m => m.cells a) (evalVexRound_mem _ _ _ _ _ _ _ _)) hdiff
  | vcvtph2ps _ _ _ => exact absurd (congrArg (fun m => m.cells a) (evalVcvtph2ps_mem _ _ _ _ _)) hdiff
  | vexFma _ _ _ _ _ _ => exact absurd (congrArg (fun m => m.cells a) (evalVexFma_mem _ _ _ _ _ _ _ _)) hdiff
  -- Wave 3A: all 19 constructors are memory-read-only
  | aesRound _ _ _ => exact absurd (congrArg (fun m => m.cells a) (evalAesRound_mem _ _ _ _ _)) hdiff
  | aesImc _ _ => exact absurd (congrArg (fun m => m.cells a) (evalAesImc_mem _ _ _ _)) hdiff
  | aesKeygenAssist _ _ _ => exact absurd (congrArg (fun m => m.cells a) (evalAesKeygenAssist_mem _ _ _ _ _)) hdiff
  | vaesRound _ _ _ _ _ => exact absurd (congrArg (fun m => m.cells a) (evalVaesRound_mem _ _ _ _ _ _ _)) hdiff
  | vaesImc _ _ => exact absurd (congrArg (fun m => m.cells a) (evalVaesImc_mem _ _ _ _)) hdiff
  | vaesKeygenAssist _ _ _ => exact absurd (congrArg (fun m => m.cells a) (evalVaesKeygenAssist_mem _ _ _ _ _)) hdiff
  | pclmulqdq _ _ _ => exact absurd (congrArg (fun m => m.cells a) (evalPclmulqdq_mem _ _ _ _ _)) hdiff
  | vpclmulqdq _ _ _ _ _ => exact absurd (congrArg (fun m => m.cells a) (evalVpclmulqdq_mem _ _ _ _ _ _ _)) hdiff
  | shaOp _ _ _ => exact absurd (congrArg (fun m => m.cells a) (evalShaOp_mem _ _ _ _ _)) hdiff
  | sha1Rnds4 _ _ _ => exact absurd (congrArg (fun m => m.cells a) (evalSha1Rnds4_mem _ _ _ _ _)) hdiff
  | gf2p8Affine _ _ _ _ => exact absurd (congrArg (fun m => m.cells a) (evalGf2p8Affine_mem _ _ _ _ _ _)) hdiff
  | gf2p8Mul _ _ => exact absurd (congrArg (fun m => m.cells a) (evalGf2p8Mul_mem _ _ _ _)) hdiff
  | vgf2p8Affine _ _ _ _ _ _ => exact absurd (congrArg (fun m => m.cells a) (evalVgf2p8Affine_mem _ _ _ _ _ _ _ _)) hdiff
  | vgf2p8Mul _ _ _ _ => exact absurd (congrArg (fun m => m.cells a) (evalVgf2p8Mul_mem _ _ _ _ _ _)) hdiff
  | rdrand _ _ => exact absurd (congrArg (fun m => m.cells a) (evalRdrand_mem _ _ _ _)) hdiff
  | rdseed _ _ => exact absurd (congrArg (fun m => m.cells a) (evalRdseed_mem _ _ _ _)) hdiff
  | rdtsc => exact absurd (congrArg (fun m => m.cells a) (evalRdtsc_mem _ _)) hdiff
  | rdtscp => exact absurd (congrArg (fun m => m.cells a) (evalRdtscp_mem _ _)) hdiff
  | cacheFlush _ _ => exact absurd (congrArg (fun m => m.cells a) (evalCacheFlush_mem _ _ _ _)) hdiff
  | vexMoveStore w kind addr src =>
    dsimp only [execInstPure, execInstWithSvc, evalVexMoveStore] at hdiff
    cases hc : s.cpu.avxEnabled with
    | false => simp [hc] at hdiff
    | true =>
      simp only [hc, Bool.not_true, Bool.false_eq_true, ↓reduceIte] at hdiff
      cases w with
      | w128 =>
        cases hw : writeMem128 s.mem (evalAddr s addr insnLen) (s.readXmm src) kind.requiresAligned with
        | error _ => simp [hw] at hdiff
        | ok m' =>
          simp only [hw, evalResult_pure_mem, setRip_mem, setMem_mem] at hdiff
          rcases writeMem128_ok_spec hw with ⟨hnotMis, hcw, _⟩
          refine ⟨evalAddr s addr insnLen, 16, ?_, writeMem128_cells_diff hw hdiff⟩
          dsimp only [instEffectsBase]; simp [hc, vecWriteEff, hnotMis, memWriteEff, hcw]
      | w256 =>
        cases hw : writeMem256 s.mem (evalAddr s addr insnLen) (s.readYmm src) kind.requiresAligned with
        | error _ => simp [hw] at hdiff
        | ok m' =>
          simp only [hw, evalResult_pure_mem, setRip_mem, setMem_mem] at hdiff
          rcases writeMem256_ok_spec hw with ⟨hnotMis, hcw, _⟩
          refine ⟨evalAddr s addr insnLen, 32, ?_, writeMem256_cells_diff hw hdiff⟩
          dsimp only [instEffectsBase]; simp [hc, vecWriteEff, hnotMis, memWriteEff, hcw]
  | vexMovdFromXmm dst src =>
    dsimp only [execInstPure, execInstWithSvc, evalVexMovdFromXmm] at hdiff
    cases hc : s.cpu.avxEnabled with
    | false => simp [hc] at hdiff
    | true =>
      simp only [hc, Bool.not_true, Bool.false_eq_true, ↓reduceIte] at hdiff
      split at hdiff; · simp at hdiff
      rename_i s' hw
      simp only [evalResult_pure_mem, setRip_mem] at hdiff
      dsimp only [instEffectsBase]; simpa [hc] using writeRmOperand_cells_diff hw hdiff
  | vexMovqFromXmm dst src =>
    dsimp only [execInstPure, execInstWithSvc, evalVexMovqFromXmm] at hdiff
    cases hc : s.cpu.avxEnabled with
    | false => simp [hc] at hdiff
    | true =>
      simp only [hc, Bool.not_true, Bool.false_eq_true, ↓reduceIte] at hdiff
      split at hdiff; · simp at hdiff
      rename_i s' hw
      simp only [evalResult_pure_mem, setRip_mem] at hdiff
      dsimp only [instEffectsBase]; simpa [hc] using writeRmOperand_cells_diff hw hdiff
  | vexMovqStore addr src =>
    dsimp only [execInstPure, execInstWithSvc, evalVexMovqStore] at hdiff
    cases hc : s.cpu.avxEnabled with
    | false => simp [hc] at hdiff
    | true =>
      simp only [hc, Bool.not_true, Bool.false_eq_true, ↓reduceIte] at hdiff
      cases hw : writeOpSize s.mem .Q64 (evalAddr s addr insnLen) ((s.readXmm src).extractLsb' 0 64) with
      | none => simp [hw] at hdiff
      | some m' =>
        simp only [hw, evalResult_pure_mem, setRip_mem, setMem_mem] at hdiff
        refine ⟨evalAddr s addr insnLen, 8, ?_, writeOpSize_cells_diff hw hdiff⟩
        dsimp only [instEffectsBase]; simp [hc, memWriteEff, writeOpSize_some_canWrite hw]
  | vexMovScalarStore isSd addr src =>
    dsimp only [execInstPure, execInstWithSvc, evalVexMovScalarStore] at hdiff
    cases hc : s.cpu.avxEnabled with
    | false => simp [hc] at hdiff
    | true =>
      simp only [hc, Bool.not_true, Bool.false_eq_true, ↓reduceIte] at hdiff
      cases isSd <;>
        (simp only [↓reduceIte, Bool.false_eq_true] at hdiff
         split at hdiff; · simp at hdiff
         rename_i m' hw
         simp only [evalResult_pure_mem, setRip_mem, setMem_mem] at hdiff
         refine ⟨evalAddr s addr insnLen, _, ?_, writeOpSize_cells_diff hw hdiff⟩
         dsimp only [instEffectsBase]; simp [hc, memWriteEff, writeOpSize_some_canWrite hw])
  | vexHalfMemStore op addr src =>
    dsimp only [execInstPure, execInstWithSvc, evalVexHalfMemStore] at hdiff
    cases hc : s.cpu.avxEnabled with
    | false => simp [hc] at hdiff
    | true =>
      simp only [hc, Bool.not_true, Bool.false_eq_true, ↓reduceIte] at hdiff
      split at hdiff; · simp at hdiff
      rename_i m' hw
      simp only [evalResult_pure_mem, setRip_mem, setMem_mem] at hdiff
      refine ⟨evalAddr s addr insnLen, 8, ?_, writeOpSize_cells_diff hw hdiff⟩
      dsimp only [instEffectsBase]; simp [hc, memWriteEff, writeOpSize_some_canWrite hw]
  | vexPextr w dst src imm =>
    dsimp only [execInstPure, execInstWithSvc, evalVexPextr] at hdiff
    cases hc : s.cpu.avxEnabled with
    | false => simp [hc] at hdiff
    | true =>
      simp only [hc, Bool.not_true, Bool.false_eq_true, ↓reduceIte] at hdiff
      cases w <;>
        (dsimp only at hdiff
         split at hdiff; · simp at hdiff
         rename_i s' hw
         simp only [evalResult_pure_mem, setRip_mem] at hdiff
         dsimp only [instEffectsBase]; simpa [hc, sseElemSizeBytes] using writePextrDst_cells_diff hw hdiff)
  | vexExtractps dst src imm =>
    dsimp only [execInstPure, execInstWithSvc, evalVexExtractps] at hdiff
    cases hc : s.cpu.avxEnabled with
    | false => simp [hc] at hdiff
    | true =>
      simp only [hc, Bool.not_true, Bool.false_eq_true, ↓reduceIte] at hdiff
      split at hdiff; · simp at hdiff
      rename_i s' hw
      simp only [evalResult_pure_mem, setRip_mem] at hdiff
      dsimp only [instEffectsBase]; simpa [hc] using writePextrDst_cells_diff hw hdiff
  | vexExtract128 isInt dst src imm =>
    dsimp only [execInstPure, execInstWithSvc, evalVexExtract128] at hdiff
    cases hc : (if isInt then s.cpu.avx2Enabled else s.cpu.avxEnabled) with
    | false => simp [hc] at hdiff
    | true =>
      simp only [hc, Bool.not_true, Bool.false_eq_true, ↓reduceIte] at hdiff
      cases dst with
      | xmm _ => simp at hdiff
      | mem addr =>
        dsimp only at hdiff
        split at hdiff; · simp at hdiff
        rename_i m' hw
        simp only [evalResult_pure_mem, setRip_mem, setMem_mem] at hdiff
        rcases writeMem128_ok_spec hw with ⟨_, hcw, _⟩
        refine ⟨evalAddr s addr insnLen, 16, ?_, writeMem128_cells_diff hw hdiff⟩
        dsimp only [instEffectsBase]; simp [hc, xmmWriteEff, memWriteEff, hcw]
  | vexMaskmovStore w kind addr mask src =>
    dsimp only [execInstPure, execInstWithSvc, evalVexMaskmovStore] at hdiff
    cases hc : vexMaskmovEnabled kind s.cpu with
    | false => simp [hc] at hdiff
    | true =>
      simp only [hc, Bool.not_true, Bool.false_eq_true, ↓reduceIte] at hdiff
      split at hdiff; · simp at hdiff
      rename_i m' hgo
      simp only [evalResult_pure_mem, setRip_mem, setMem_mem] at hdiff
      dsimp only [instEffectsBase]; simp only [hc, ↓reduceIte, vexMaskmovStoreEff]
      by_cases hact : vexMaskmovAnyActive (readVexReg w mask s) (kind.elemBytes * 8)
          (w.bytes / kind.elemBytes) = true
      · simp only [hact, Bool.not_true, Bool.false_eq_true, ↓reduceIte]
        exact evalVexMaskmovStore_go_write_footprint w kind s (evalAddr s addr insnLen)
          (readVexReg w mask s) (readVexReg w src s) a (w.bytes / kind.elemBytes) 0 s.mem m'
          (Nat.sub_zero _) (fun _ => rfl) hgo hdiff
      · have hactF := Bool.eq_false_iff.mpr hact
        have hzero : ∀ j, j < w.bytes / kind.elemBytes →
            (readVexReg w mask s).getLsbD (j * (kind.elemBytes * 8) + kind.elemBytes * 8 - 1) = false := by
          unfold vexMaskmovAnyActive at hactF
          simp only [List.any_eq_false, List.mem_range] at hactF
          intro j hj
          have h := hactF j hj
          cases hbit : (readVexReg w mask s).getLsbD (j * (kind.elemBytes * 8) + kind.elemBytes * 8 - 1) <;> simp_all
        have hnoop : ∀ (k i : Nat) (m : Memory),
            w.bytes / kind.elemBytes - i = k →
            evalVexMaskmovStore.go (evalAddr s addr insnLen) (readVexReg w mask s)
              (readVexReg w src s) kind.elemBytes (kind.elemBytes * 8)
              (if kind.elemBytes == 4 then .D32 else .Q64)
              (w.bytes / kind.elemBytes) i m = .ok m := by
          intro k; induction k with
          | zero =>
            intro i m hk; have hge : ¬ (i < w.bytes / kind.elemBytes) := by omega
            rw [evalVexMaskmovStore.go.eq_def]; simp [hge]
          | succ k ih =>
            intro i m hk; have hlt : i < w.bytes / kind.elemBytes := by omega
            rw [evalVexMaskmovStore.go.eq_def]
            simp only [hlt, ↓reduceDIte, hzero i hlt, Bool.false_eq_true, ↓reduceIte]
            exact ih (i + 1) m (by omega)
        rw [hnoop (w.bytes / kind.elemBytes) 0 s.mem (Nat.sub_zero _)] at hgo
        injection hgo with hm; exact absurd (congrArg (fun mem => mem.cells a) hm.symm) hdiff
  | vcvtps2ph w dst src imm =>
    dsimp only [execInstPure, execInstWithSvc, evalVcvtps2ph] at hdiff
    cases hc : (s.cpu.avxEnabled && s.cpu.f16c) with
    | false => simp [hc] at hdiff
    | true =>
      simp only [hc, Bool.not_true, Bool.false_eq_true, ↓reduceIte] at hdiff
      split at hdiff; · simp at hdiff
      cases w with
      | w128 =>
        cases dst with
        | xmm _ => simp at hdiff
        | mem addr =>
          dsimp only at hdiff
          split at hdiff; · simp at hdiff
          rename_i m' hw
          simp only [evalResult_pure_mem, setRip_mem, setMxcsr_mem, setMem_mem] at hdiff
          refine ⟨evalAddr s addr insnLen, 8, ?_, writeOpSize_cells_diff hw hdiff⟩
          dsimp only [instEffectsBase]; simp [hc, xmmWriteEff, memWriteEff, writeOpSize_some_canWrite hw]
      | w256 =>
        cases dst with
        | xmm _ => simp at hdiff
        | mem addr =>
          dsimp only at hdiff
          split at hdiff; · simp at hdiff
          rename_i m' hw
          simp only [evalResult_pure_mem, setRip_mem, setMxcsr_mem, setMem_mem] at hdiff
          rcases writeMem128_ok_spec hw with ⟨_, hcw, _⟩
          refine ⟨evalAddr s addr insnLen, 16, ?_, writeMem128_cells_diff hw hdiff⟩
          dsimp only [instEffectsBase]; simp [hc, xmmWriteEff, memWriteEff, hcw]
  -- Wave 3B: VEX opmask & EVEX 128/256/512-bit integer/permute/crypto
  | opmaskBin _ _ _ _ _ | opmaskNot _ _ _ | opmaskShift _ _ _ _ _ | opmaskTest _ _ _ _
  | evexVecMaskCvt _ _ _ _ _ | evexBroadcastGpr _ _ _ _ _ =>
    all_goals
      dsimp only [execInstPure, execInstWithSvc] at hdiff
      dsimp only [evalOpmaskBin, evalOpmaskNot, evalOpmaskShift, evalOpmaskTest,
        evalEvexVecMaskCvt, evalEvexBroadcastGpr] at hdiff
      split at hdiff
      · simp at hdiff
      · (try split at hdiff) <;> simp at hdiff
  | evexUnary _ _ _ _ _ _ | evexBin _ _ _ _ _ _ | evexBinImm _ _ _ _ _ _ _
  | evexTernary _ _ _ _ _ _ _ | evexCmpMask _ _ _ _ _ _ | evexBroadcast _ _ _ _ _ =>
    all_goals
      dsimp only [execInstPure, execInstWithSvc] at hdiff
      dsimp only [evalEvexUnary, evalEvexBin, evalEvexBinImm, evalEvexTernary,
        evalEvexCmpMask, evalEvexBroadcast] at hdiff
      split at hdiff
      · simp at hdiff
      · split at hdiff <;> simp at hdiff
  | opmaskMov sz dst src =>
    dsimp only [execInstPure, execInstWithSvc, evalOpmaskMov] at hdiff
    cases hc : opmaskSizeEnabled sz s.cpu with
    | false => simp [hc] at hdiff
    | true =>
      simp only [hc, Bool.not_true, Bool.false_eq_true, ↓reduceIte] at hdiff
      cases src with
      | kreg _ | gpr _ =>
        all_goals
          cases dst with
          | kreg _ | gpr _ => simp at hdiff
          | mem da =>
            dsimp only at hdiff
            split at hdiff
            · rename_i m' hw
              simp only [evalResult_pure_mem, setRip_mem, setMem_mem] at hdiff
              refine ⟨evalAddr s da insnLen, sz.bytes, ?_, writeOpSize_cells_diff hw hdiff⟩
              dsimp only [instEffectsBase]; simp [hc, memWriteEff, writeOpSize_some_canWrite hw]
            · simp at hdiff
      | mem sa =>
        dsimp only at hdiff
        cases hr : readOpSize s.mem sz (evalAddr s sa insnLen) with
        | none => simp [hr] at hdiff
        | some v =>
          simp only [hr] at hdiff
          cases dst with
          | kreg _ | gpr _ => simp at hdiff
          | mem da =>
            dsimp only at hdiff
            split at hdiff
            · rename_i m' hw
              simp only [evalResult_pure_mem, setRip_mem, setMem_mem] at hdiff
              refine ⟨evalAddr s da insnLen, sz.bytes, ?_, writeOpSize_cells_diff hw hdiff⟩
              dsimp only [instEffectsBase]; simp [hc, readOpSize_some_canRead hr, memWriteEff, writeOpSize_some_canWrite hw]
            · simp at hdiff
  | evexMove kind w dst src mask =>
    dsimp only [execInstPure, execInstWithSvc, evalEvexMove] at hdiff
    cases hc : evexMoveEnabled kind w s.cpu with
    | false => simp [hc] at hdiff
    | true =>
      simp only [hc, Bool.not_true, Bool.false_eq_true, ↓reduceIte] at hdiff
      cases dst with
      | reg _ =>
        dsimp only at hdiff
        split at hdiff <;> simp at hdiff
      | mem addr =>
        cases src with
        | mem _ => simp at hdiff
        | reg sr =>
          dsimp only at hdiff
          cases hw : evexWriteMaskedMem w.bytes kind.elem mask kind.requiresAligned w.alignMask
              addr (readZmmWidth w sr s) insnLen s with
          | error _ => simp [hw] at hdiff
          | ok m' =>
            simp only [hw, evalResult_pure_mem, setRip_mem, setMem_mem] at hdiff
            dsimp only [instEffectsBase]; simpa only [hc, ↓reduceIte] using
              evexWriteMaskedMem_write_footprint w.bytes kind.elem mask kind.requiresAligned
                w.alignMask addr (readZmmWidth w sr s) insnLen s a hw hdiff
  | evexMovGpr toVec isQ zreg rm =>
    dsimp only [execInstPure, execInstWithSvc, evalEvexMovGpr] at hdiff
    cases hc : s.cpu.avx512Enabled with
    | false => simp [hc] at hdiff
    | true =>
      simp only [hc, Bool.not_true, Bool.false_eq_true, ↓reduceIte] at hdiff
      cases toVec with
      | true =>
        simp only [↓reduceIte] at hdiff
        split at hdiff <;> simp at hdiff
      | false =>
        simp only [Bool.false_eq_true, ↓reduceIte] at hdiff
        split at hdiff; · simp at hdiff
        rename_i s' hw
        simp only [evalResult_pure_mem, setRip_mem] at hdiff
        have hwf := writeRmOperand_cells_diff hw hdiff
        cases isQ <;> (dsimp only [instEffectsBase]; simpa [hc] using hwf)
  | evexMovq dst src =>
    dsimp only [execInstPure, execInstWithSvc, evalEvexMovq] at hdiff
    cases hc : s.cpu.avx512Enabled with
    | false => simp [hc] at hdiff
    | true =>
      simp only [hc, Bool.not_true, Bool.false_eq_true, ↓reduceIte] at hdiff
      cases dst with
      | reg _ =>
        cases src with
        | reg _ => simp at hdiff
        | mem _ => dsimp only at hdiff; split at hdiff <;> simp at hdiff
      | mem addr =>
        cases src with
        | mem _ => simp at hdiff
        | reg sr =>
          dsimp only at hdiff
          split at hdiff
          · rename_i m' hw
            simp only [evalResult_pure_mem, setRip_mem, setMem_mem] at hdiff
            refine ⟨evalAddr s addr insnLen, 8, ?_, writeOpSize_cells_diff hw hdiff⟩
            dsimp only [instEffectsBase]; simp [hc, memWriteEff, writeOpSize_some_canWrite hw]
          · simp at hdiff
  | evexLaneXfer isExt op w dst src1 src2 imm mask =>
    dsimp only [execInstPure, execInstWithSvc, evalEvexLaneXfer] at hdiff
    cases hc : evexLaneXferEnabled op w s.cpu with
    | false => simp [hc] at hdiff
    | true =>
      simp only [hc, Bool.not_true, Bool.false_eq_true, ↓reduceIte] at hdiff
      cases isExt with
      | false =>
        simp only [Bool.false_eq_true, ↓reduceIte] at hdiff
        cases dst with
        | mem _ => simp at hdiff
        | reg _ => dsimp only at hdiff; split at hdiff <;> simp at hdiff
      | true =>
        simp only [↓reduceIte] at hdiff
        cases dst with
        | reg _ => simp at hdiff
        | mem addr =>
          dsimp only at hdiff
          cases hcw : s.mem.canWrite (evalAddr s addr insnLen) op.subBytes with
          | false => simp [hcw] at hdiff
          | true =>
            simp only [hcw, Bool.not_true, Bool.false_eq_true, ↓reduceIte] at hdiff
            split at hdiff
            · simp at hdiff
            · rename_i m' hw
              simp only [evalResult_pure_mem, setRip_mem, setMem_mem] at hdiff
              dsimp only [instEffectsBase]; simpa only [hc, hcw, ↓reduceIte] using
                evexWriteMaskedMem_write_footprint op.subBytes op.maskElem mask false 0#64
                  addr _ insnLen s a hw hdiff
  | evexCompressExpand isComp sz w dst src mask =>
    dsimp only [execInstPure, execInstWithSvc, evalEvexCompressExpand] at hdiff
    cases hc : evexCompressExpandEnabled sz w s.cpu with
    | false => simp [hc] at hdiff
    | true =>
      simp only [hc, Bool.not_true, Bool.false_eq_true, ↓reduceIte] at hdiff
      cases isComp with
      | false =>
        simp only [Bool.false_eq_true, ↓reduceIte] at hdiff
        cases dst with
        | mem _ => simp at hdiff
        | reg _ => dsimp only at hdiff; split at hdiff <;> simp at hdiff
      | true =>
        simp only [↓reduceIte] at hdiff
        cases src with
        | mem _ => simp at hdiff
        | reg sr =>
          cases dst with
          | reg _ => simp at hdiff
          | mem addr =>
            dsimp only at hdiff
            cases hz : (evexMaskPopcount s mask (w.bytes / sz.bytes) * sz.bytes == 0) with
            | true => simp [hz] at hdiff
            | false =>
              simp only [hz, Bool.false_eq_true, ↓reduceIte] at hdiff
              cases hcw : s.mem.canWrite (evalAddr s addr insnLen)
                  (evexMaskPopcount s mask (w.bytes / sz.bytes) * sz.bytes) with
              | false => simp [hcw] at hdiff
              | true =>
                simp only [hcw, Bool.not_true, Bool.false_eq_true, ↓reduceIte,
                  evalResult_pure_mem, setRip_mem, setMem_mem] at hdiff
                refine ⟨evalAddr s addr insnLen,
                  evexMaskPopcount s mask (w.bytes / sz.bytes) * sz.bytes, ?_, ?_⟩
                · dsimp only [instEffectsBase]; simp [hc, hz, memWriteEff, hcw]
                · exact evexCompressExpand_writeDense_cells_diff sz (evalAddr s addr insnLen) _
                    (evexMaskPopcount s mask (w.bytes / sz.bytes)) a
                    (evexMaskPopcount s mask (w.bytes / sz.bytes)) 0 s.mem (Nat.sub_zero _) hdiff

/-- **Write-footprint completeness (`instEffects`):** every memory cell modified by
    `execInstPure inst insnLen s` lies inside some `.memWrite ea n` of `instEffects`. -/
public theorem execInstPure_write_in_instEffects (inst : Instr) (insnLen : Nat) (s : State) (a : BitVec 64)
    (hdiff : (execInstPure inst insnLen s).state.mem.cells a ≠ s.mem.cells a) :
    InWriteFootprint (instEffects s (execInstPure inst insnLen s).state inst insnLen) a := by
  have hbase := execInstPure_write_footprint inst insnLen s a hdiff
  dsimp only [instEffects]
  cases classicCtLeakVals s inst insnLen with
  | nil => exact hbase
  | cons _ _ => exact inWriteFootprint_append_left hbase

/-- **Relational write-footprint completeness:** for any post-state `s'` agreeing with
    `execInstPure inst insnLen s` (`EvalResult.Agrees`, e.g., any `Step.exec` step), every
    modified memory cell lies inside `instEffects s s' inst insnLen`. -/
public theorem execInstPure_step_write_footprint (inst : Instr) (insnLen : Nat) (s s' : State)
    (hag : (execInstPure inst insnLen s).Agrees s') (a : BitVec 64)
    (hdiff : s'.mem.cells a ≠ s.mem.cells a) :
    InWriteFootprint (instEffects s s' inst insnLen) a := by
  have hmem : s'.mem = (execInstPure inst insnLen s).state.mem := hag.2.2.2.2.2.2.2.2.2.1
  rw [hmem] at hdiff
  have hbase := execInstPure_write_footprint inst insnLen s a hdiff
  have hbaseEq : instEffectsBase s s' inst insnLen =
      instEffectsBase s (execInstPure inst insnLen s).state inst insnLen := by
    cases inst <;> try rfl
    dsimp only [execInstPure, execInstWithSvc] at hdiff; simp [noSyscalls] at hdiff
  dsimp only [instEffects]
  rw [hbaseEq]
  cases classicCtLeakVals s inst insnLen with
  | nil => exact hbase
  | cons _ _ => exact inWriteFootprint_append_left hbase

/-- Every relational `NondetHwStep` transition (`RDRAND`, `RDSEED`, `RDTSC`, `RDTSCP`) leaves
    memory, `cpu`, and `kmasks` completely unchanged. -/
public theorem nondetHwStep_preserves_mem_cpu_kmasks (inst : Instr) (insnLen : Nat) (s s' : State)
    (h : NondetHwStep inst insnLen s s') :
    s'.mem = s.mem ∧ s'.cpu = s.cpu ∧ s'.kmasks = s.kmasks := by
  cases inst with
  | rdrand sz dst | rdseed sz dst =>
    all_goals
      rcases h with ⟨_, h0 | ⟨v, h1⟩⟩
      · subst h0; exact ⟨by simp [writeRegSize_mem], by cases sz <;> rfl, by cases sz <;> rfl⟩
      · subst h1; exact ⟨by simp [writeRegSize_mem], by cases sz <;> rfl, by cases sz <;> rfl⟩
  | rdtsc =>
    rcases h with ⟨lo, hi, rfl⟩
    exact ⟨rfl, rfl, rfl⟩
  | rdtscp =>
    rcases h with ⟨_, lo, hi, aux, rfl⟩
    exact ⟨rfl, rfl, rfl⟩
  | cpuid =>
    rcases h with ⟨eax, ebx, ecx, edx, _, rfl⟩
    exact ⟨rfl, rfl, rfl⟩
  | xgetbv =>
    rcases h with ⟨_, _, _, xcr0, _, rfl⟩
    exact ⟨rfl, rfl, rfl⟩
  | _ => cases h

/-- Any `Step.exec_nondet` transition has empty write footprint (never mutates memory). -/
public theorem nondetHwStep_write_footprint (inst : Instr) (insnLen : Nat) (s s' : State)
    (h : NondetHwStep inst insnLen s s') (a : BitVec 64)
    (hdiff : s'.mem.cells a ≠ s.mem.cells a) :
    InWriteFootprint (instEffects s s' inst insnLen) a :=
  absurd (congrArg (fun m => m.cells a) (nondetHwStep_preserves_mem_cpu_kmasks inst insnLen s s' h).1) hdiff

end X86.Testing.Effects.FootprintSoundness
