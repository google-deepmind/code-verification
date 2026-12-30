/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import X86.Trusted.Linux.State
import Std.Tactic.BVDecide

/-!
# Architectural x86-64 Register Bank (`ProofLib.X86.Core.Regs`)

- **Layer / Role**: Untrusted verification infrastructure (`ProofLib.X86:Proof`, zero `Iris` imports).
- **Purpose**: Bundles the non-`RIP` architectural x86-64 CPU register state (`regs`, `xmms`,
  `rflags`, `mxcsr`) into a compact `X86Regs` record with projection from `X86.State` and
  undefined-output agreement (`X86Regs.agreeExcept`) matching `X86.EvalResult.Agrees`.
-/

public section

set_option autoImplicit false

namespace X86

/-- Architectural x86-64 register bank excluding `rip`, `fsBase`, and `gsBase`. -/
@[ext]
structure X86Regs where
  regs   : RegFile := RegFile.empty
  xmms   : XmmRegFile := XmmRegFile.empty
  rflags : RFlags := RFlags.zero
  mxcsr  : BitVec 32 := 0x00001F80#32
  vecHi  : VecHiFile := VecHiFile.empty
  deriving DecidableEq, Repr, Inhabited, BEq

namespace X86Regs

/-- Extract the architectural register bank from an `X86.State`. -/
@[expose, inline] def ofState (s : State) : X86Regs where
  regs   := s.regs
  xmms   := s.xmms
  rflags := s.rflags
  mxcsr  := s.mxcsr
  vecHi  := s.vecHi

/-- Build a minimal `X86.State` with register bank `rb` and instruction pointer `rip`. -/
@[expose, inline] def withState (rb : X86Regs) (s : State) : State :=
  { s with regs := rb.regs, xmms := rb.xmms, rflags := rb.rflags, mxcsr := rb.mxcsr, vecHi := rb.vecHi }

/-- Read a 64-bit general-purpose register from `rb`. -/
@[expose, inline] def readReg64 (rb : X86Regs) (r : Reg64) : BitVec 64 :=
  rb.regs.get r

/-- Write a 64-bit general-purpose register in `rb`. -/
@[expose, inline] def writeReg64 (rb : X86Regs) (r : Reg64) (v : BitVec 64) : X86Regs :=
  { rb with regs := rb.regs.set r v }

/-- Read the low 32 bits of general-purpose register `r` from `rb`. -/
@[expose, inline] def readReg32 (rb : X86Regs) (r : Reg64) : BitVec 32 :=
  (rb.regs.get r).truncate 32

/-- Write a 32-bit value to `r` in `rb`, zero-extending bits `[63:32]` per x86-64 semantics. -/
@[expose, inline] def writeReg32 (rb : X86Regs) (r : Reg64) (v : BitVec 32) : X86Regs :=
  { rb with regs := rb.regs.set r (v.zeroExtend 64) }

/-- Read an 8-bit partial register (`al..r15b` or `ah..bh`) from `rb`. -/
@[expose, inline] def readReg8 (rb : X86Regs) (r : Reg8) : BitVec 8 :=
  let full := rb.regs.get r.toReg64
  if r.isHigh then full.extractLsb' 8 8 else full.extractLsb' 0 8

/-- Write an 8-bit partial register in `rb`, preserving all other bits of the enclosing 64-bit
    register (`[63:8]` for low-byte registers, `[63:16]` and `[7:0]` for `ah..bh`). -/
@[expose, inline] def writeReg8 (rb : X86Regs) (r : Reg8) (v : BitVec 8) : X86Regs :=
  let full := rb.regs.get r.toReg64
  let merged :=
    if r.isHigh then
      (full &&& 0xffffffffffff00ff#64) ||| ((v.zeroExtend 64) <<< 8)
    else
      (full &&& 0xffffffffffffff00#64) ||| v.zeroExtend 64
  { rb with regs := rb.regs.set r.toReg64 merged }

/-- Read a 128-bit XMM register from `rb`. -/
@[expose, inline] def readXmm (rb : X86Regs) (r : XmmReg) : BitVec 128 :=
  rb.xmms.get r

/-- Write a 128-bit XMM register in `rb`. -/
@[expose, inline] def writeXmm (rb : X86Regs) (r : XmmReg) (v : BitVec 128) : X86Regs :=
  { rb with xmms := rb.xmms.set r v }

/-- Read the upper 128-bit YMM lane (`[255:128]`) of `ymm0..ymm15` from `rb`. -/
@[expose, inline] def readYmmHi (rb : X86Regs) (x : XmmReg) : BitVec 128 :=
  (rb.vecHi.getHi16 x).extractLsb' 0 128

/-- Write the upper 128-bit YMM lane (`[255:128]`) of `ymm0..ymm15` in `rb`, zeroing `[511:256]`. -/
@[expose, inline] def writeYmmHi (rb : X86Regs) (x : XmmReg) (v : BitVec 128) : X86Regs :=
  { rb with vecHi := rb.vecHi.setHi16 x (v.zeroExtend 384) }

/-- Read a 256-bit YMM register (`ymm0..ymm15`) from `rb`, combining `[255:128]` with `[127:0]`. -/
@[expose, inline] def readYmm (rb : X86Regs) (x : XmmReg) : BitVec 256 :=
  rb.readYmmHi x ++ rb.xmms.get x

/-- Write a 256-bit YMM result to `x` in `rb`, zeroing `[511:256]`. -/
@[expose, inline] def writeYmm (rb : X86Regs) (x : XmmReg) (v : BitVec 256) : X86Regs :=
  { rb with
    xmms  := rb.xmms.set x (v.extractLsb' 0 128)
    vecHi := rb.vecHi.setHi16 x ((v.extractLsb' 128 128).zeroExtend 384) }

/-- Write a 128-bit VEX/EVEX XMM result to `x` in `rb`, zeroing `[511:128]`. -/
@[expose, inline] def writeVexXmm (rb : X86Regs) (x : XmmReg) (v : BitVec 128) : X86Regs :=
  { rb with xmms := rb.xmms.set x v, vecHi := rb.vecHi.setHi16 x 0#384 }

/-- Zero bits `[511:128]` of `zmm0..zmm15` while preserving `xmm0..xmm15` and `zmm16..zmm31` (`VZEROUPPER`). -/
@[expose, inline] def zeroUpperAll (rb : X86Regs) : X86Regs :=
  { rb with vecHi := rb.vecHi.zeroUpper0_15 }

/-- Replace `rflags` in `rb`. -/
@[expose, inline] def setRFlags (rb : X86Regs) (f : RFlags) : X86Regs :=
  { rb with rflags := f }

/-- Two register banks agree everywhere except on general-purpose registers selected by `undefGpr`
    and status flags selected by `undefFlags`. -/
@[expose] def agreeExcept (undefGpr : BitVec 16) (undefFlags : RFlagsMask) (rb1 rb2 : X86Regs) : Prop :=
  RegFile.agreeExcept undefGpr rb1.regs rb2.regs ∧
  rb2.xmms = rb1.xmms ∧
  RFlags.agreeExcept undefFlags rb1.rflags rb2.rflags ∧
  rb2.mxcsr = rb1.mxcsr ∧
  rb2.vecHi = rb1.vecHi

theorem agreeExcept_refl (undefGpr : BitVec 16) (undefFlags : RFlagsMask) (rb : X86Regs) :
    agreeExcept undefGpr undefFlags rb rb := by
  refine ⟨fun _ _ => rfl, rfl, ⟨fun _ => rfl, fun _ => rfl, fun _ => rfl,
    fun _ => rfl, fun _ => rfl, fun _ => rfl, rfl⟩, rfl, rfl⟩

theorem agreeExcept_zero_iff {rb1 rb2 : X86Regs} :
    agreeExcept 0#16 RFlagsMask.none rb1 rb2 ↔ rb2 = rb1 := by
  constructor
  · rintro ⟨hr, hxm, hf, hmx, hvh⟩
    apply X86Regs.ext
    · apply RegFile.ext
      all_goals
        first
        | exact (hr .rax rfl).symm | exact (hr .rcx rfl).symm | exact (hr .rdx rfl).symm
        | exact (hr .rbx rfl).symm | exact (hr .rsp rfl).symm | exact (hr .rbp rfl).symm
        | exact (hr .rsi rfl).symm | exact (hr .rdi rfl).symm | exact (hr .r8  rfl).symm
        | exact (hr .r9  rfl).symm | exact (hr .r10 rfl).symm | exact (hr .r11 rfl).symm
        | exact (hr .r12 rfl).symm | exact (hr .r13 rfl).symm | exact (hr .r14 rfl).symm
        | exact (hr .r15 rfl).symm
    · exact hxm
    · rcases hf with ⟨hcf, hpf, haf, hzf, hsf, hof, hdf⟩
      exact RFlags.ext (hcf rfl).symm (hpf rfl).symm (haf rfl).symm
        (hzf rfl).symm (hsf rfl).symm (hof rfl).symm hdf.symm
    · exact hmx
    · exact hvh
  · intro h; subst h; exact agreeExcept_refl _ _ _

@[simp] theorem ofState_withState (rb : X86Regs) (s : State) :
    ofState (rb.withState s) = rb := rfl

/-- Two register banks agree everywhere except on full GPRs selected by `undefGpr`, upper 32 bits
    `[63:32]` of GPRs selected by `undefGprHi32` (preserving `[31:0]`), and status flags selected
    by `undefFlags`. -/
@[expose] def agreeExceptMask (undefGpr undefGprHi32 : BitVec 16) (undefFlags : RFlagsMask)
    (rb1 rb2 : X86Regs) : Prop :=
  RegFile.agreeExceptMask undefGpr undefGprHi32 rb1.regs rb2.regs ∧
  rb2.xmms = rb1.xmms ∧
  RFlags.agreeExcept undefFlags rb1.rflags rb2.rflags ∧
  rb2.mxcsr = rb1.mxcsr ∧
  rb2.vecHi = rb1.vecHi

theorem agreeExceptMask_refl (undefGpr undefGprHi32 : BitVec 16) (undefFlags : RFlagsMask)
    (rb : X86Regs) :
    agreeExceptMask undefGpr undefGprHi32 undefFlags rb rb := by
  refine ⟨fun _ _ => by split <;> rfl, rfl, ⟨fun _ => rfl, fun _ => rfl, fun _ => rfl,
    fun _ => rfl, fun _ => rfl, fun _ => rfl, rfl⟩, rfl, rfl⟩

theorem agreeExcept_of_agreeExceptMask_zero {ug : BitVec 16} {uf : RFlagsMask} {rb1 rb2 : X86Regs}
    (h : agreeExceptMask ug 0#16 uf rb1 rb2) :
    agreeExcept ug uf rb1 rb2 := by
  refine ⟨fun r hr => ?_, h.2.1, h.2.2.1, h.2.2.2.1, h.2.2.2.2⟩
  have hzero : (0#16 : BitVec 16).getLsbD r.toNat = false := by simp
  simpa [hzero] using h.1 r hr

theorem agreeExcept_or_of_agreeExceptMask {ug ugHi32 : BitVec 16} {uf : RFlagsMask}
    {rb1 rb2 : X86Regs} (h : agreeExceptMask ug ugHi32 uf rb1 rb2) :
    agreeExcept (ug ||| ugHi32) uf rb1 rb2 := by
  refine ⟨fun r hr => ?_, h.2.1, h.2.2.1, h.2.2.2.1, h.2.2.2.2⟩
  rw [BitVec.getLsbD_or, Bool.or_eq_false_iff] at hr
  simpa [hr.2] using h.1 r hr.1

end X86Regs

theorem RegFile.agreeExceptMask_refl (fullMask hi32Mask : BitVec 16) (r : RegFile) :
    RegFile.agreeExceptMask fullMask hi32Mask r r := by
  intro _ _; split <;> rfl

theorem RegFile.agreeExcept_of_agreeExceptMask_zero {ug : BitVec 16} {r1 r2 : RegFile}
    (h : RegFile.agreeExceptMask ug 0#16 r1 r2) :
    RegFile.agreeExcept ug r1 r2 := by
  intro r hr
  have hzero : (0#16 : BitVec 16).getLsbD r.toNat = false := by simp
  simpa [hzero] using h r hr

theorem RegFile.agreeExceptMask_zero_iff {ug : BitVec 16} {r1 r2 : RegFile} :
    RegFile.agreeExceptMask ug 0#16 r1 r2 ↔ RegFile.agreeExcept ug r1 r2 := by
  constructor
  · exact RegFile.agreeExcept_of_agreeExceptMask_zero
  · intro h r hr
    have hzero : (0#16 : BitVec 16).getLsbD r.toNat = false := by simp
    simpa [hzero] using h r hr

theorem RegFile.agreeExcept_or_of_agreeExceptMask {ug ugHi32 : BitVec 16} {r1 r2 : RegFile}
    (h : RegFile.agreeExceptMask ug ugHi32 r1 r2) :
    RegFile.agreeExcept (ug ||| ugHi32) r1 r2 := by
  intro r hr
  rw [BitVec.getLsbD_or, Bool.or_eq_false_iff] at hr
  simpa [hr.2] using h r hr.1

/-- True for instructions whose `EvalResult.undefGprHi32` may be non-zero (32-bit `BSF`/`BSR` and
    their `TZCNT`/`LZCNT` fallbacks on `src = 0`, and 32-bit register `CMPXCHG` mismatch). -/
@[expose] def Instr.mayUndefGprHi32 : Instr → Bool
  | .bsf .D32 _ _ => true
  | .bsr .D32 _ _ => true
  | .tzcnt .D32 _ _ => true
  | .lzcnt .D32 _ _ => true
  | .cmpxchg .D32 (.reg _) _ => true
  | _ => false

/-- Pre-synthesize `enumToBitVec` once centrally in `ProofLib.X86.Core.Regs` for core x86-64
    enums so independent leaf modules invoking `bv_solve` / `bv_normalize` never synthesize
    colliding `.olean` declarations. -/
theorem reg64_bv_normalize_anchor (r1 r2 : Reg64) (h : r1 = r2) : r2 = r1 := by
  bv_normalize; simp_all

theorem xmmReg_bv_normalize_anchor (r1 r2 : XmmReg) (h : r1 = r2) : r2 = r1 := by
  bv_normalize; simp_all

theorem opSize_bv_normalize_anchor (s1 s2 : OpSize) (h : s1 = s2) : s2 = s1 := by
  bv_normalize; simp_all

theorem condCode_bv_normalize_anchor (c1 c2 : CondCode) (h : c1 = c2) : c2 = c1 := by
  bv_normalize; simp_all

end X86
