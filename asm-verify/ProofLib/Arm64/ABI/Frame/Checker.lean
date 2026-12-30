/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import Arm64.Trusted.ISA.Decode
public import Arm64.Trusted.ISA.Semantics
public import ProofLib.Arm64.BV.EvalPure
public import ProofLib.Arm64.BV.FastDecodeWord
public import ProofLib.Arm64.BV.MemEval
public import ProofLib.Arm64.Object.Types

/-!
# Certified ABI Frame & Stack-Bound Inference Checker (`ProofLib.Arm64.ABI.Frame.Checker`)

- **Layer / Role**: Untrusted AArch64 ISA-level metatheory (`ProofLib`, `Role::Proof`, `0` TCB).
- **Purpose**: Defines the decidable syntactic analyzers and certificate types for AAPCS64
  stack-frame layout, callee-saved register preservation (`X19..X30`, `X18`, `D8..D15`/`Q8..Q15`),
  and exact `SP` / return-address restoration over decoded AArch64 instructions:
  1. `SavedReg`, `AbiRegMask` (`BitVec 24`), `RegsMatchMask`, and total write-mask `instrWriteMask`.
  2. `FrameChunk`, `PrologueOp`, `EpilogueOp`, `EpiloguePlan`, and `AbiFrameCert`, with automatic
     prologue/epilogue inference (`inferAbiFrameWords`, `inferAbiFrameAtom`) and decidable
     certificate checkers (`checkAbiFrameWords`, `checkAbiFrameAtom`).
  3. Whole-function CFG Kildall fixpoint stack-bound & callee-saved analyzer (`AbsRegStatus`,
     `AbsFrameState`, `CfgAbiCert`, `inferCfgAbi`, `checkCfgAbi`, `checkCfgAbiAtom`).
-/

set_option autoImplicit false

@[expose] public section

namespace ProofLib.Arm64.ABI.Frame

open _root_.Arm64
open AtomSep
open AtomSep.ObjLink

/-! ## 1. Tracked Callee-Saved Registers & 24-Bit Register Mask -/

/-- A callee-saved (or link) register slot saved in an AArch64 stack frame. -/
inductive SavedReg where
  /-- 64-bit general-purpose register `X<idx>` (`idx ∈ 18..30`). -/
  | gpr (idx : BitVec 5)
  /-- Low 64 bits of FP/SIMD register `D<idx>` (`idx ∈ 8..15`). -/
  | dreg (idx : BitVec 5)
  /-- Full 128-bit FP/SIMD register `Q<idx>` (`idx ∈ 8..15`). -/
  | qreg (idx : BitVec 5)
  deriving DecidableEq, Repr, Inhabited, BEq

namespace SavedReg

/-- Byte width of a saved register slot (`8` for `X`/`D`, `16` for `Q`). -/
@[inline] def byteWidth : SavedReg → Nat
  | .gpr _ => 8
  | .dreg _ => 8
  | .qreg _ => 16

/-- True when `r` is a valid tracked callee-saved (or link) register under `flavor`. -/
def isValidFor (flavor : AbiFlavor) : SavedReg → Bool
  | .gpr idx =>
    let n := idx.toNat
    match flavor with
    | .sysv => 19 ≤ n && n ≤ 30
    | .fixedX18 => 18 ≤ n && n ≤ 30
    | .goInternal => n == 28 || n == 29 || n == 30
  | .dreg idx | .qreg idx =>
    let n := idx.toNat
    match flavor with
    | .sysv | .fixedX18 => 8 ≤ n && n ≤ 15
    | .goInternal => false

/-- Bit index (`0..21`) of a tracked ABI register in `AbiRegMask`:
    - `0..10`: `x19..x29`
    - `11`: `x30` (LR)
    - `12`: `sp`
    - `13`: `x18`
    - `14..21`: `v8..v15` (`d8..d15`). -/
def bitIdx? : SavedReg → Option Nat
  | .gpr idx =>
    let n := idx.toNat
    if 19 ≤ n && n ≤ 30 then some (n - 19)
    else if n == 18 then some 13
    else none
  | .dreg idx | .qreg idx =>
    let n := idx.toNat
    if 8 ≤ n && n ≤ 15 then some (14 + (n - 8))
    else none

/-- Singleton 24-bit register mask for `r`. -/
def mask (r : SavedReg) : BitVec 24 :=
  Option.casesOn (bitIdx? r) 0#24 (fun b => 1#24 <<< b)

/-- Little-endian byte encoding of `r` read from `rb : MachineRegs`. -/
def readBytes (rb : MachineRegs) : SavedReg → List (BitVec 8)
  | .gpr idx => leBytes64 (rb.readGpr idx)
  | .dreg idx => leBytes64 ((rb.readVReg128 idx).truncate 64)
  | .qreg idx => leBytes128 (rb.readVReg128 idx)

/-- Write a restored `SavedReg` value (encoded as little-endian bytes `bs`) into `rb`. -/
def writeBytes (rb : MachineRegs) (bs : List (BitVec 8)) : SavedReg → MachineRegs
  | .gpr idx => rb.writeGpr idx (word64OfBytesLE bs 0)
  | .dreg idx => rb.writeVReg128 idx ((word64OfBytesLE bs 0).zeroExtend 128)
  | .qreg idx => rb.writeVReg128 idx (word128OfBytesLE bs 0)

/-- Restore `r` in `rb` directly from its entry value in `rb0` (matching hardware `LDR`/`LDP`
    semantics, where `LDR Dt` zero-extends the low 64 bits to 128 bits). -/
def restoreFrom (rb rb0 : MachineRegs) : SavedReg → MachineRegs
  | .gpr idx => rb.writeGpr idx (rb0.readGpr idx)
  | .dreg idx => rb.writeVReg128 idx ((rb0.readVReg128 idx).truncate 64 |>.zeroExtend 128)
  | .qreg idx => rb.writeVReg128 idx (rb0.readVReg128 idx)

@[simp] theorem length_readBytes (rb : MachineRegs) (r : SavedReg) :
    (r.readBytes rb).length = r.byteWidth := by
  cases r <;> simp [readBytes, byteWidth]

@[simp] theorem writeBytes_readBytes (rb rb0 : MachineRegs) (r : SavedReg) :
    r.writeBytes rb (r.readBytes rb0) = r.restoreFrom rb rb0 := by
  cases r <;> simp [writeBytes, readBytes, restoreFrom,
    word64OfBytesLE_leBytes64, word128OfBytesLE_leBytes128]

end SavedReg

/-- 24-bit mask over the 22 tracked ABI registers (`x19..x30`, `sp`, `x18`, `d8..d15`). -/
abbrev AbiRegMask := BitVec 24

/-- Single-bit mask for a `Nat` bit index `b < 24`. -/
@[inline] def bitMask (b : Nat) : AbiRegMask := 1#24 <<< b

/-- Tracked mask bit for an AArch64 `Reg`. -/
def regMask : Reg → AbiRegMask
  | .sp => bitMask 12
  | .xzr => 0#24
  | .gpr idx =>
    let n := idx.toNat
    if 19 ≤ n && n ≤ 30 then bitMask (n - 19)
    else if n == 18 then bitMask 13
    else 0#24

/-- Tracked mask bit for an AArch64 `VReg` (`v8..v15`). -/
def vregMask (idx : VReg) : AbiRegMask :=
  let n := idx.toNat
  if 8 ≤ n && n ≤ 15 then bitMask (14 + (n - 8)) else 0#24

/-- Bitmask of all 22 tracked ABI registers (`0x3fffff`). -/
def allAbiMask : AbiRegMask := 0x3fffff#24

/-- Bitmask of `x30` (link register, bit 11). -/
def lrMask : AbiRegMask := bitMask 11

/-- Bitmask of `sp` (stack pointer, bit 12). -/
def spMask : AbiRegMask := bitMask 12

/-- Bitmask of all registers required by `CalleeSavedPreservedFor flavor` (including `sp`,
    excluding `x30` which is checked separately as the return target). -/
def flavorRequiredMask : AbiFlavor → AbiRegMask
  | .sysv => 0x3fd7ff#24       -- bits 0..10 (x19..x29), 12 (sp), 14..21 (d8..d15)
  | .fixedX18 => 0x3fffff#24 &&& (~~~lrMask) -- + bit 13 (x18)
  | .goInternal => bitMask 9 ||| bitMask 10 ||| bitMask 12 -- x28, x29, sp

/-- Bitmask of `flavorRequiredMask flavor` excluding `sp` (the non-SP callee-saved registers). -/
def flavorCalleeSavedNoSpMask (flavor : AbiFlavor) : AbiRegMask :=
  flavorRequiredMask flavor &&& (~~~spMask)

/-- Bitmask of `flavorRequiredMask flavor` plus `x30` (all registers that must match `rb0`
    at a `RET` instruction). -/
def flavorRetMask (flavor : AbiFlavor) : AbiRegMask :=
  flavorRequiredMask flavor ||| lrMask

/-- Check whether `rb` agrees with `rb0` on bit `b` of `AbiRegMask`. -/
def RegMatchesBit (b : Nat) (rb0 rb : MachineRegs) : Prop :=
  match b with
  | 0  => rb.x19 = rb0.x19
  | 1  => rb.x20 = rb0.x20
  | 2  => rb.x21 = rb0.x21
  | 3  => rb.x22 = rb0.x22
  | 4  => rb.x23 = rb0.x23
  | 5  => rb.x24 = rb0.x24
  | 6  => rb.x25 = rb0.x25
  | 7  => rb.x26 = rb0.x26
  | 8  => rb.x27 = rb0.x27
  | 9  => rb.x28 = rb0.x28
  | 10 => rb.x29 = rb0.x29
  | 11 => rb.x30 = rb0.x30
  | 12 => rb.sp  = rb0.sp
  | 13 => rb.x18 = rb0.x18
  | 14 => rb.simd.v8.truncate 64  = rb0.simd.v8.truncate 64
  | 15 => rb.simd.v9.truncate 64  = rb0.simd.v9.truncate 64
  | 16 => rb.simd.v10.truncate 64 = rb0.simd.v10.truncate 64
  | 17 => rb.simd.v11.truncate 64 = rb0.simd.v11.truncate 64
  | 18 => rb.simd.v12.truncate 64 = rb0.simd.v12.truncate 64
  | 19 => rb.simd.v13.truncate 64 = rb0.simd.v13.truncate 64
  | 20 => rb.simd.v14.truncate 64 = rb0.simd.v14.truncate 64
  | 21 => rb.simd.v15.truncate 64 = rb0.simd.v15.truncate 64
  | _  => True

/-- `rb` agrees with `rb0` on every tracked ABI register whose bit is set in `mask`. -/
def RegsMatchMask (mask : AbiRegMask) (rb0 rb : MachineRegs) : Prop :=
  ∀ b : Nat, b < 22 → mask.getLsbD b = true → RegMatchesBit b rb0 rb

theorem regsMatchMask_refl (mask : AbiRegMask) (rb : MachineRegs) :
    RegsMatchMask mask rb rb := by
  intro b hb _
  match b with
  | 0 | 1 | 2 | 3 | 4 | 5 | 6 | 7 | 8 | 9 | 10
  | 11 | 12 | 13 | 14 | 15 | 16 | 17 | 18 | 19 | 20 | 21 => rfl
  | b + 22 => omega

theorem regsMatchMask_trans {mask : AbiRegMask} {r1 r2 r3 : MachineRegs}
    (h12 : RegsMatchMask mask r1 r2) (h23 : RegsMatchMask mask r2 r3) :
    RegsMatchMask mask r1 r3 := by
  intro b hb hm
  have a := h12 b hb hm
  have c := h23 b hb hm
  match b with
  | 0 | 1 | 2 | 3 | 4 | 5 | 6 | 7 | 8 | 9 | 10
  | 11 | 12 | 13 | 14 | 15 | 16 | 17 | 18 | 19 | 20 | 21 => exact c.trans a
  | b + 22 => omega

theorem regsMatchMask_mono {m1 m2 : AbiRegMask} {rb0 rb : MachineRegs}
    (hsub : (m1 &&& m2) = m1) (h : RegsMatchMask m2 rb0 rb) :
    RegsMatchMask m1 rb0 rb := by
  intro b hb hm1
  have hm2 : m2.getLsbD b = true := by
    have hbit := congrArg (fun x => x.getLsbD b) hsub
    rw [BitVec.getLsbD_and, hm1] at hbit
    cases h2 : m2.getLsbD b
    · simp [h2] at hbit
    · rfl
  exact h b hb hm2

theorem regsMatchMask_or_intro {m1 m2 : AbiRegMask} {rb0 rb : MachineRegs}
    (h1 : RegsMatchMask m1 rb0 rb) (h2 : RegsMatchMask m2 rb0 rb) :
    RegsMatchMask (m1 ||| m2) rb0 rb := by
  intro b hb hm
  rw [BitVec.getLsbD_or, Bool.or_eq_true] at hm
  rcases hm with hm1 | hm2
  · exact h1 b hb hm1
  · exact h2 b hb hm2

theorem regsMatchMask_zero (rb0 rb : MachineRegs) :
    RegsMatchMask 0#24 rb0 rb := by
  intro b _ hm
  simp at hm

/-- Convert `RegsMatchMask (flavorRequiredMask flavor)` directly into
    `CalleeSavedPreservedFor flavor`. -/
theorem calleeSavedPreservedFor_of_regsMatchMask {flavor : AbiFlavor} {rb0 rb : MachineRegs}
    (h : RegsMatchMask (flavorRequiredMask flavor) rb0 rb) :
    CalleeSavedPreservedFor flavor rb0 rb := by
  cases flavor with
  | sysv =>
    exact ⟨h 0 (by omega) (by decide), h 1 (by omega) (by decide), h 2 (by omega) (by decide),
      h 3 (by omega) (by decide), h 4 (by omega) (by decide), h 5 (by omega) (by decide),
      h 6 (by omega) (by decide), h 7 (by omega) (by decide), h 8 (by omega) (by decide),
      h 9 (by omega) (by decide), h 10 (by omega) (by decide), h 12 (by omega) (by decide),
      h 14 (by omega) (by decide), h 15 (by omega) (by decide), h 16 (by omega) (by decide),
      h 17 (by omega) (by decide), h 18 (by omega) (by decide), h 19 (by omega) (by decide),
      h 20 (by omega) (by decide), h 21 (by omega) (by decide)⟩
  | fixedX18 =>
    exact ⟨⟨h 0 (by omega) (by decide), h 1 (by omega) (by decide), h 2 (by omega) (by decide),
      h 3 (by omega) (by decide), h 4 (by omega) (by decide), h 5 (by omega) (by decide),
      h 6 (by omega) (by decide), h 7 (by omega) (by decide), h 8 (by omega) (by decide),
      h 9 (by omega) (by decide), h 10 (by omega) (by decide), h 12 (by omega) (by decide),
      h 14 (by omega) (by decide), h 15 (by omega) (by decide), h 16 (by omega) (by decide),
      h 17 (by omega) (by decide), h 18 (by omega) (by decide), h 19 (by omega) (by decide),
      h 20 (by omega) (by decide), h 21 (by omega) (by decide)⟩,
      h 13 (by omega) (by decide)⟩
  | goInternal =>
    exact ⟨h 9 (by omega) (by decide), h 10 (by omega) (by decide), h 12 (by omega) (by decide)⟩

/-- Convert `CalleeSavedPreservedFor flavor` into `RegsMatchMask (flavorRequiredMask flavor)`. -/
theorem regsMatchMask_of_calleeSavedPreservedFor {flavor : AbiFlavor} {rb0 rb : MachineRegs}
    (h : CalleeSavedPreservedFor flavor rb0 rb) :
    RegsMatchMask (flavorRequiredMask flavor) rb0 rb := by
  cases flavor with
  | sysv =>
    rcases h with ⟨h0, h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h12,
      h14, h15, h16, h17, h18, h19, h20, h21⟩
    intro b hb hm
    match b with
    | 0 => exact h0 | 1 => exact h1 | 2 => exact h2 | 3 => exact h3 | 4 => exact h4
    | 5 => exact h5 | 6 => exact h6 | 7 => exact h7 | 8 => exact h8 | 9 => exact h9
    | 10 => exact h10 | 11 => simp [flavorRequiredMask] at hm | 12 => exact h12
    | 13 => simp [flavorRequiredMask] at hm | 14 => exact h14 | 15 => exact h15
    | 16 => exact h16 | 17 => exact h17 | 18 => exact h18 | 19 => exact h19
    | 20 => exact h20 | 21 => exact h21 | _ + 22 => omega
  | fixedX18 =>
    rcases h with ⟨⟨h0, h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h12,
      h14, h15, h16, h17, h18, h19, h20, h21⟩, h13⟩
    intro b hb hm
    match b with
    | 0 => exact h0 | 1 => exact h1 | 2 => exact h2 | 3 => exact h3 | 4 => exact h4
    | 5 => exact h5 | 6 => exact h6 | 7 => exact h7 | 8 => exact h8 | 9 => exact h9
    | 10 => exact h10 | 11 => simp [flavorRequiredMask, lrMask, bitMask] at hm | 12 => exact h12
    | 13 => exact h13 | 14 => exact h14 | 15 => exact h15 | 16 => exact h16
    | 17 => exact h17 | 18 => exact h18 | 19 => exact h19 | 20 => exact h20
    | 21 => exact h21 | _ + 22 => omega
  | goInternal =>
    rcases h with ⟨h9, h10, h12⟩
    intro b hb hm
    match b with
    | 9 => exact h9 | 10 => exact h10 | 12 => exact h12
    | 0 | 1 | 2 | 3 | 4 | 5 | 6 | 7 | 8 | 11 | 13
    | 14 | 15 | 16 | 17 | 18 | 19 | 20 | 21 => simp [flavorRequiredMask, bitMask] at hm
    | _ + 22 => omega

/-! ## 2. Total Over-Approximating Write Mask for Decoded AArch64 Instructions -/

/-- Writeback register mask for an `AddrMode` (`PreIndex` / `PostIndex` write `base`). -/
def addrWritebackMask : AddrMode → AbiRegMask
  | .PreIndex base _ => regMask base
  | .PostIndex base _ => regMask base
  | _ => 0#24

/-- Register mask of `k` consecutive SIMD registers starting at `vt` (wrapping mod 32). -/
def vregRangeMask (vt : VReg) : Nat → AbiRegMask
  | 0 => 0#24
  | k + 1 => vregMask vt ||| vregRangeMask (vt + 1#5) k

/-- Over-approximation of the tracked ABI registers (`x19..x30`, `sp`, `x18`, `v8..v15`) that
    instruction `inst` may modify. Conservatively returns `allAbiMask` for SVE/system traps. -/
def instrWriteMask : Instr → AbiRegMask
  -- Data processing (immediate)
  | .adr _ rd _ => regMask rd
  | .addSubImm _ _ rd _ _ _ => regMask rd
  | .logicalImm _ _ rd _ _ => regMask rd
  | .moveWide _ _ rd _ _ => regMask rd
  | .bitfield _ _ rd _ _ _ => regMask rd
  | .extr _ rd _ _ _ => regMask rd
  -- Branches & System
  | .b _ | .bCond _ _ | .cbz _ _ _ _ | .tbz _ _ _ _ _ | .br _ | .ret _ => 0#24
  | .bl _ | .blr _ => lrMask
  | .nop | .hint _ | .barrier _ _ | .msrDitImm _ => 0#24
  | .dcZva _ | .dcCvau _ | .icIvau _ => 0#24
  | .sysReg true _ rt => regMask rt
  | .sysReg false _ _ => 0#24
  | .system _ _ | .udf _ => allAbiMask
  -- Data processing (register)
  | .logicalShift _ _ rd _ _ _ _ => regMask rd
  | .addSubShift _ _ rd _ _ _ _ => regMask rd
  | .addSubExt _ _ rd _ _ _ _ => regMask rd
  | .addSubCarry _ _ rd _ _ => regMask rd
  | .condCompareReg _ _ _ _ _ _ | .condCompareImm _ _ _ _ _ _ => 0#24
  | .condSelect _ _ rd _ _ _ => regMask rd
  | .dataProc1 _ _ rd _ => regMask rd
  | .dataProc2 _ _ rd _ _ => regMask rd
  | .dataProc3 _ _ rd _ _ _ => regMask rd
  | .crc32 _ _ rd _ _ => regMask rd
  -- General-purpose loads & stores
  | .ldr _ _ _ rt addr => regMask rt ||| addrWritebackMask addr
  | .ldrLit _ _ rt _ => regMask rt
  | .str _ _ addr => addrWritebackMask addr
  | .ldp _ _ rt1 rt2 addr => regMask rt1 ||| regMask rt2 ||| addrWritebackMask addr
  | .stp _ _ _ addr => addrWritebackMask addr
  | .ldnp _ _ rt rt2 _ => regMask rt ||| regMask rt2
  | .stnp _ _ _ _ _ => 0#24
  -- Atomics & Prefetch
  | .ldarStlr _ true _ rt => regMask rt
  | .ldarStlr _ false _ _ => 0#24
  | .ldxr _ _ _ rt => regMask rt
  | .stxr _ _ rs _ _ => regMask rs
  | .ldxp _ _ _ rt rt2 => regMask rt ||| regMask rt2
  | .stxp _ _ rs _ _ _ => regMask rs
  | .cas _ _ _ rs _ _ => regMask rs
  | .casp _ _ _ rs rs2 _ _ _ => regMask rs ||| regMask rs2
  | .atomicRmw _ _ _ _ _ _ rt => regMask rt
  | .ldapr _ _ rt => regMask rt
  | .ldapurStlur _ opc _ rt _ => if opc == 0#2 then 0#24 else regMask rt
  | .prfm _ _ | .prfmLit _ _ => 0#24
  -- SIMD/FP loads & stores
  | .ldrSimd _ vt addr => vregMask vt ||| addrWritebackMask addr
  | .ldrSimdLit _ vt _ => vregMask vt
  | .strSimd _ _ addr => addrWritebackMask addr
  | .ldpSimd _ vt1 vt2 addr => vregMask vt1 ||| vregMask vt2 ||| addrWritebackMask addr
  | .stpSimd _ _ _ addr => addrWritebackMask addr
  | .ldnpSimd _ vt1 vt2 _ _ => vregMask vt1 ||| vregMask vt2
  | .stnpSimd _ _ _ _ _ => 0#24
  | .st1SinglePost _ _ _ _ _ rn _ => regMask rn
  | .simdLdSt1Single isLoad _ postIdx _ _ _ _ rn vt =>
    (if isLoad then vregMask vt else 0#24) ||| (if postIdx then regMask rn else 0#24)
  | .simdLdStSingle isLoad _ postIdx selem _ _ _ _ rn vt =>
    (if isLoad then vregRangeMask vt selem else 0#24) ||| (if postIdx then regMask rn else 0#24)
  | .simdLdSt1Multi isLoad _ _ nregs rn postIdx _ vt =>
    (if isLoad then vregRangeMask vt nregs else 0#24) ||| (if postIdx then regMask rn else 0#24)
  | .simdLdStMulti isLoad _ _ selem rn postIdx _ vt =>
    (if isLoad then vregRangeMask vt selem else 0#24) ||| (if postIdx then regMask rn else 0#24)
  | .simdLd1r _ _ rn postIdx _ vt => vregMask vt ||| (if postIdx then regMask rn else 0#24)
  | .simdLd2r _ _ rn postIdx _ vt => vregRangeMask vt 2 ||| (if postIdx then regMask rn else 0#24)
  | .simdLd3r _ _ rn postIdx _ vt => vregRangeMask vt 3 ||| (if postIdx then regMask rn else 0#24)
  | .simdLd4r _ _ rn postIdx _ vt => vregRangeMask vt 4 ||| (if postIdx then regMask rn else 0#24)
  -- Scalar FP
  | .fmovGprVec _ _ _ opcode _ rd =>
    -- Opcodes 0, 2, 4, 6 write a GPR (`FCVT*`, `FMOV Xd/Wd, Dn/Sn`); odd / others write VReg.
    -- Conservatively cover both GPR(rd) and VReg(rd) since rd is a 5-bit register number.
    if opcode == 0#3 || opcode == 6#3 then
      regMask (Reg.fromZRBits rd) ||| vregMask rd
    else
      regMask (Reg.fromZRBits rd) ||| vregMask rd
  | .fpDataProc1 _ _ _ rd => vregMask rd
  | .fpDataProc2 _ _ _ _ rd => vregMask rd
  | .fpCompare _ _ _ _ _ | .fpCondCompare _ _ _ _ _ _ => 0#24
  | .fpImm _ _ rd => vregMask rd
  | .fpCondSelect _ _ _ _ rd => vregMask rd
  | .fpDataProc3 _ _ _ _ _ _ rd => vregMask rd
  | .fpFixedConv _ _ _ _ _ _ rd => regMask (Reg.fromZRBits rd) ||| vregMask rd
  -- AdvSIMD & Crypto
  | .simdImmShift _ _ _ _ _ _ rd => vregMask rd
  | .simdInsDup _ _ _ _ _ rd => regMask (Reg.fromZRBits rd) ||| vregMask rd
  | .simdThreeSame _ _ _ _ _ _ rd => vregMask rd
  | .simdTwoRegMisc _ _ _ _ _ rd => vregMask rd
  | .simdAcrossLanes _ _ _ _ _ rd => vregMask rd
  | .simdPermute _ _ _ _ _ rd => vregMask rd
  | .simdExt _ _ _ _ rd => vregMask rd
  | .simdTbl _ _ _ _ _ rd => vregMask rd
  | .simdAddpScalar _ rd => vregMask rd
  | .simdDupScalar _ _ rd => vregMask rd
  | .simdShlScalar _ _ rd => vregMask rd
  | .simdPmull _ _ _ _ rd => vregMask rd
  | .simdThreeDiff _ _ _ _ _ _ rd => vregMask rd
  | .aes _ rd _ => vregMask rd
  | .cryptoSha2Reg _ _ rd => vregMask rd
  | .cryptoSha3Reg _ _ _ rd => vregMask rd
  | .cryptoSha512Reg2 _ rd => vregMask rd
  | .cryptoSha512Reg3 _ _ _ rd => vregMask rd
  | .cryptoSha3FourReg _ _ _ _ rd => vregMask rd
  | .cryptoXar _ _ _ rd => vregMask rd
  | .simdFabdScalar _ _ _ rd => vregMask rd
  | .simdIntToFpScalar _ _ _ rd => vregMask rd
  | .simdFpToIntScalar _ _ _ rd => vregMask rd
  | .simdFmulElem2s _ _ _ rd => vregMask rd
  | .simdFaddpScalar _ _ rd => vregMask rd
  | .simdElem op => vregMask op.regs.2.2
  | .simdScalar op => vregMask op.regs.2.2
  | .sve _ => allAbiMask

/-! ## 3. Prologue & Epilogue Operations, Frame Chunk Partition, & `AbiFrameCert` -/

/-- A contiguous piece of the `[sp0 - frameSize, sp0)` stack frame:
    - `.local len`: uninitialized local stack bytes handed to the function body,
    - `.saved reg`: a callee-saved register save slot owned and framed out by the metatheorem. -/
inductive FrameChunk where
  | local (len : Nat)
  | saved (reg : SavedReg)
  deriving DecidableEq, Repr, Inhabited, BEq

namespace FrameChunk

/-- Byte width of a `FrameChunk`. -/
@[inline] def size : FrameChunk → Nat
  | .local len => len
  | .saved reg => reg.byteWidth

/-- Total byte size of a chunk list. -/
def totalSize : List FrameChunk → Nat
  | [] => 0
  | c :: cs => c.size + totalSize cs

/-- Mask of all registers saved across `chunks`. -/
def savedMask : List FrameChunk → AbiRegMask
  | [] => 0#24
  | .local _ :: cs => savedMask cs
  | .saved r :: cs => r.mask ||| savedMask cs

/-- True when every `.local` chunk has positive size and every `.saved` chunk is a valid distinct
    callee-saved register for `flavor`. -/
def wellFormedAux (flavor : AbiFlavor) (seen : AbiRegMask) : List FrameChunk → Bool
  | [] => true
  | .local len :: cs => (0 < len) && wellFormedAux flavor seen cs
  | .saved r :: cs =>
    let m := r.mask
    r.isValidFor flavor && (m != 0#24) && ((seen &&& m) == 0#24) &&
      wellFormedAux flavor (seen ||| m) cs

/-- Find the unique `.saved r` chunk at byte offset `targetOff` from `frameBase`. -/
def hasSavedAtAux (curOff targetOff : Nat) (r : SavedReg) : List FrameChunk → Bool
  | [] => false
  | .local len :: cs => hasSavedAtAux (curOff + len) targetOff r cs
  | .saved r' :: cs =>
    if curOff == targetOff then decide (r' = r)
    else hasSavedAtAux (curOff + r'.byteWidth) targetOff r cs

end FrameChunk

/-- Decoded immediate value of `addSubImm` (`imm12` shifted left by 12 when `shift12 = true`). -/
@[inline] def addSubImmVal (imm12 : BitVec 12) (shift12 : Bool) : Nat :=
  if shift12 then imm12.toNat * 4096 else imm12.toNat

/-- Decoded signed 64-bit immediate of a negative SP pre-index offset (`-k` with `0 < k ≤ 4096`,
    `k % 16 = 0`). -/
def decodeNegSpImm? (off : BitVec 64) : Option Nat :=
  let neg := (-off).toNat
  if 0 < neg && neg ≤ 4096 && neg % 16 == 0 && off == -BitVec.ofNat 64 neg then
    some neg
  else
    none

/-- Decoded non-negative stack offset (`0 ≤ k ≤ 65536`, `off == BitVec.ofNat 64 k`). -/
def decodePosOff? (off : BitVec 64) : Option Nat :=
  let k := off.toNat
  if k ≤ 65536 && off == BitVec.ofNat 64 k then some k else none

/-- Decoded non-negative 16-byte-aligned SP post-index increment (`0 < k ≤ 4096`, `k % 16 = 0`). -/
def decodePosSpImm? (off : BitVec 64) : Option Nat :=
  let k := off.toNat
  if 0 < k && k ≤ 4096 && k % 16 == 0 && off == BitVec.ofNat 64 k then some k else none

/-- True when `inst` is a PC-independent pure non-branch instruction (safe to interleave in a
    prologue or epilogue without changing control flow or `SP`). -/
def isPcIndepPureNoSp : Instr → Bool
  | .addSubImm _ _ rd _ _ _ => rd != .sp
  | .logicalImm _ _ rd _ _ => rd != .sp
  | .moveWide _ _ rd _ _ => rd != .sp
  | .bitfield _ _ rd _ _ _ => rd != .sp
  | .extr _ rd _ _ _ => rd != .sp
  | .logicalShift _ _ rd _ _ _ _ => rd != .sp
  | .addSubShift _ _ rd _ _ _ _ => rd != .sp
  | .addSubExt _ _ rd _ _ _ _ => rd != .sp
  | .addSubCarry _ _ rd _ _ => rd != .sp
  | .condCompareReg _ _ _ _ _ _ | .condCompareImm _ _ _ _ _ _ => true
  | .condSelect _ _ rd _ _ _ => rd != .sp
  | .dataProc1 _ _ rd _ => rd != .sp
  | .dataProc2 _ op rd _ _ => op != .UDIV && op != .SDIV && rd != .sp
  | .dataProc3 _ _ rd _ _ _ => rd != .sp
  | .nop => true
  | _ => false

/-- Classified prologue instruction kind. -/
inductive PrologueOp where
  | subSp (imm : Nat)
  | stpPre (r1 r2 : SavedReg) (imm : Nat)
  | strPre (r : SavedReg) (imm : Nat)
  | stpOff (r1 r2 : SavedReg) (off : Nat)
  | strOff (r : SavedReg) (off : Nat)
  | pureInstr (inst : Instr)
  deriving DecidableEq, Repr, Inhabited

/-- Classify a decoded AArch64 instruction as a valid `PrologueOp`. -/
def classifyPrologueInstr : Instr → Option PrologueOp
  | .addSubImm .W64 .SUB .sp .sp imm12 shift12 =>
    let k := addSubImmVal imm12 shift12
    if 0 < k && k % 16 == 0 then some (.subSp k) else none
  | .stp .W64 (.gpr i1) (.gpr i2) (.PreIndex .sp off) =>
    if i1 == i2 then none
    else Option.casesOn (decodeNegSpImm? off) none (fun k => some (.stpPre (.gpr i1) (.gpr i2) k))
  | .stp .W64 (.gpr i1) (.gpr i2) (.Offset .sp off) =>
    if i1 == i2 then none
    else Option.casesOn (decodePosOff? off) none (fun k => some (.stpOff (.gpr i1) (.gpr i2) k))
  | .str .X64 (.gpr i1) (.PreIndex .sp off) =>
    Option.casesOn (decodeNegSpImm? off) none (fun k => some (.strPre (.gpr i1) k))
  | .str .X64 (.gpr i1) (.Offset .sp off) =>
    Option.casesOn (decodePosOff? off) none (fun k => some (.strOff (.gpr i1) k))
  | .str .X64 (.gpr i1) (.UnscaledOffset .sp off) =>
    Option.casesOn (decodePosOff? off) none (fun k => some (.strOff (.gpr i1) k))
  | .stpSimd .D64 v1 v2 (.PreIndex .sp off) =>
    if v1 == v2 then none
    else Option.casesOn (decodeNegSpImm? off) none (fun k => some (.stpPre (.dreg v1) (.dreg v2) k))
  | .stpSimd .D64 v1 v2 (.Offset .sp off) =>
    if v1 == v2 then none
    else Option.casesOn (decodePosOff? off) none (fun k => some (.stpOff (.dreg v1) (.dreg v2) k))
  | .stpSimd .Q128 v1 v2 (.PreIndex .sp off) =>
    if v1 == v2 then none
    else Option.casesOn (decodeNegSpImm? off) none (fun k => some (.stpPre (.qreg v1) (.qreg v2) k))
  | .stpSimd .Q128 v1 v2 (.Offset .sp off) =>
    if v1 == v2 then none
    else Option.casesOn (decodePosOff? off) none (fun k => some (.stpOff (.qreg v1) (.qreg v2) k))
  | .strSimd .D64 v1 (.PreIndex .sp off) =>
    Option.casesOn (decodeNegSpImm? off) none (fun k => some (.strPre (.dreg v1) k))
  | .strSimd .D64 v1 (.Offset .sp off) =>
    Option.casesOn (decodePosOff? off) none (fun k => some (.strOff (.dreg v1) k))
  | .strSimd .Q128 v1 (.PreIndex .sp off) =>
    Option.casesOn (decodeNegSpImm? off) none (fun k => some (.strPre (.qreg v1) k))
  | .strSimd .Q128 v1 (.Offset .sp off) =>
    Option.casesOn (decodePosOff? off) none (fun k => some (.strOff (.qreg v1) k))
  | inst =>
    if isPcIndepPureNoSp inst then some (.pureInstr inst) else none

/-- Classified epilogue instruction kind (preceding the terminating `RET`). -/
inductive EpilogueOp where
  | addSp (imm : Nat)
  | ldpPost (r1 r2 : SavedReg) (imm : Nat)
  | ldrPost (r : SavedReg) (imm : Nat)
  | ldpOff (r1 r2 : SavedReg) (off : Nat)
  | ldrOff (r : SavedReg) (off : Nat)
  | pureInstr (inst : Instr)
  deriving DecidableEq, Repr, Inhabited

/-- Classify a decoded AArch64 instruction as a valid `EpilogueOp` (non-`RET`). -/
def classifyEpilogueInstr : Instr → Option EpilogueOp
  | .addSubImm .W64 .ADD .sp .sp imm12 shift12 =>
    let k := addSubImmVal imm12 shift12
    if 0 < k && k % 16 == 0 then some (.addSp k) else none
  | .ldp .W64 false (.gpr i1) (.gpr i2) (.PostIndex .sp off) =>
    if i1 == i2 then none
    else Option.casesOn (decodePosSpImm? off) none (fun k => some (.ldpPost (.gpr i1) (.gpr i2) k))
  | .ldp .W64 false (.gpr i1) (.gpr i2) (.Offset .sp off) =>
    if i1 == i2 then none
    else Option.casesOn (decodePosOff? off) none (fun k => some (.ldpOff (.gpr i1) (.gpr i2) k))
  | .ldr .W64 .X64 false (.gpr i1) (.PostIndex .sp off) =>
    Option.casesOn (decodePosSpImm? off) none (fun k => some (.ldrPost (.gpr i1) k))
  | .ldr .W64 .X64 false (.gpr i1) (.Offset .sp off) =>
    Option.casesOn (decodePosOff? off) none (fun k => some (.ldrOff (.gpr i1) k))
  | .ldr .W64 .X64 false (.gpr i1) (.UnscaledOffset .sp off) =>
    Option.casesOn (decodePosOff? off) none (fun k => some (.ldrOff (.gpr i1) k))
  | .ldpSimd .D64 v1 v2 (.PostIndex .sp off) =>
    if v1 == v2 then none
    else Option.casesOn (decodePosSpImm? off) none (fun k => some (.ldpPost (.dreg v1) (.dreg v2) k))
  | .ldpSimd .D64 v1 v2 (.Offset .sp off) =>
    if v1 == v2 then none
    else Option.casesOn (decodePosOff? off) none (fun k => some (.ldpOff (.dreg v1) (.dreg v2) k))
  | .ldpSimd .Q128 v1 v2 (.PostIndex .sp off) =>
    if v1 == v2 then none
    else Option.casesOn (decodePosSpImm? off) none (fun k => some (.ldpPost (.qreg v1) (.qreg v2) k))
  | .ldpSimd .Q128 v1 v2 (.Offset .sp off) =>
    if v1 == v2 then none
    else Option.casesOn (decodePosOff? off) none (fun k => some (.ldpOff (.qreg v1) (.qreg v2) k))
  | .ldrSimd .D64 v1 (.PostIndex .sp off) =>
    Option.casesOn (decodePosSpImm? off) none (fun k => some (.ldrPost (.dreg v1) k))
  | .ldrSimd .D64 v1 (.Offset .sp off) =>
    Option.casesOn (decodePosOff? off) none (fun k => some (.ldrOff (.dreg v1) k))
  | .ldrSimd .Q128 v1 (.PostIndex .sp off) =>
    Option.casesOn (decodePosSpImm? off) none (fun k => some (.ldrPost (.qreg v1) k))
  | .ldrSimd .Q128 v1 (.Offset .sp off) =>
    Option.casesOn (decodePosOff? off) none (fun k => some (.ldrOff (.qreg v1) k))
  | inst =>
    if isPcIndepPureNoSp inst then some (.pureInstr inst) else none

/-- Register-bank transformer for a single `PrologueOp` (independent of PC). -/
def applyPrologueOpRegs (op : PrologueOp) (rb : MachineRegs) : MachineRegs :=
  match op with
  | .subSp k | .stpPre _ _ k | .strPre _ k => { rb with sp := rb.sp - BitVec.ofNat 64 k }
  | .stpOff _ _ _ | .strOff _ _ => rb
  | .pureInstr inst =>
    Option.casesOn (evalPureInstr? 0#64 inst rb) rb (fun p => p.2)

/-- Register-bank transformer for a list of `PrologueOp`s. -/
def applyPrologueOpsRegs (ops : List PrologueOp) (rb : MachineRegs) : MachineRegs :=
  ops.foldl (fun acc op => applyPrologueOpRegs op acc) rb

/-- Register-bank transformer for a single `EpilogueOp` given the original entry register bank `rb0`. -/
def applyEpilogueOpRegs (rb0 : MachineRegs) (op : EpilogueOp) (rb : MachineRegs) :
    MachineRegs :=
  match op with
  | .addSp k => { rb with sp := rb.sp + BitVec.ofNat 64 k }
  | .ldpPost r1 r2 k =>
    let rb1 := { rb with sp := rb.sp + BitVec.ofNat 64 k }
    r2.restoreFrom (r1.restoreFrom rb1 rb0) rb0
  | .ldrPost r k =>
    let rb1 := { rb with sp := rb.sp + BitVec.ofNat 64 k }
    r.restoreFrom rb1 rb0
  | .ldpOff r1 r2 _ => r2.restoreFrom (r1.restoreFrom rb rb0) rb0
  | .ldrOff r _ => r.restoreFrom rb rb0
  | .pureInstr inst =>
    Option.casesOn (evalPureInstr? 0#64 inst rb) rb (fun p => p.2)

/-- Register-bank transformer for a list of `EpilogueOp`s given entry `rb0`. -/
def applyEpilogueOpsRegs (rb0 : MachineRegs) (ops : List EpilogueOp) (rb : MachineRegs) :
    MachineRegs :=
  ops.foldl (fun acc op => applyEpilogueOpRegs rb0 op acc) rb

/-- One verified epilogue in a function (`entryOff .. retOff`, ending with `RET` at `retOff`). -/
structure EpiloguePlan where
  entryOff : Nat
  retOff : Nat
  ops : List EpilogueOp
  deriving DecidableEq, Repr, Inhabited

/-- True iff `op` is a pure stack/callee-saved restore that never modifies caller-saved return
    registers (`x0..x17`, `v0..v7`). -/
def EpilogueOp.isRestoreOnly : EpilogueOp → Bool
  | .addSp _ => true
  | .ldpPost r1 r2 _ | .ldpOff r1 r2 _ => r1.bitIdx?.isSome && r2.bitIdx?.isSome
  | .ldrPost r _ | .ldrOff r _ => r.bitIdx?.isSome
  | .pureInstr _ => false

/-- True iff executing `epi` leaves all caller-saved return registers (`x0..x17`, `v0..v7`)
    syntactically untouched. -/
def EpiloguePlan.preservesCallerRets (epi : EpiloguePlan) : Bool :=
  epi.ops.all EpilogueOp.isRestoreOnly

/-- Complete certified prologue/epilogue ABI frame plan for a function. -/
structure AbiFrameCert where
  frameSize : Nat
  bodyEntry : Nat
  chunks : List FrameChunk
  prologueOps : List PrologueOp
  epilogues : List EpiloguePlan
  deriving DecidableEq, Repr, Inhabited

namespace AbiFrameCert

/-- Mask of all callee-saved (and link) registers saved in the prologue. -/
def savedMask (cert : AbiFrameCert) : AbiRegMask :=
  FrameChunk.savedMask cert.chunks

/-- Mask of required ABI registers that the body must preserve untouched (everything required by
    `flavor` + `x30` that is NOT saved in `cert.chunks`, excluding `sp` which is checked explicitly
    as `rb1.sp = rb0.sp - cert.frameSize`). -/
def bodyPreservedMask (cert : AbiFrameCert) (flavor : AbiFlavor) : AbiRegMask :=
  (flavorRetMask flavor &&& (~~~spMask)) &&& (~~~cert.savedMask)

/-- Symbolic register state right at `cert.bodyEntry` after executing the prologue from `rb0`. -/
def prologueRegs (cert : AbiFrameCert) (rb0 : MachineRegs) : MachineRegs :=
  applyPrologueOpsRegs cert.prologueOps rb0

/-- Symbolic register state right after executing epilogue `epi` from body-exit register bank `rb1`
    with original entry register bank `rb0`. -/
def epilogueRegs (epi : EpiloguePlan) (rb0 rb1 : MachineRegs) : MachineRegs :=
  applyEpilogueOpsRegs rb0 epi.ops rb1

/-- Exact condition required on the body-exit register bank `rb1` when entering any epilogue of
    `cert`: `sp` is at the frame base and every unsaved required ABI register still matches `rb0`. -/
def BodyExitRegsOk (cert : AbiFrameCert) (flavor : AbiFlavor)
    (rb0 rb1 : MachineRegs) : Prop :=
  rb1.sp = rb0.sp - BitVec.ofNat 64 cert.frameSize ∧
  RegsMatchMask (cert.bodyPreservedMask flavor) rb0 rb1

end AbiFrameCert

/-! ## 4. Decidable Prologue & Epilogue Checkers over Decoded Words and `CodeAtom`s -/

/-- Decode a 32-bit little-endian instruction word from `bytes` at byte offset `off` using
    the kernel-fast verified `FastDecode.decodeFastBytes4` decoder. -/
def decodeAtBytes (bytes : List (BitVec 8)) (off : Nat) : Option Instr :=
  if off % 4 == 0 && off + 4 ≤ bytes.length then
    AtomSep.FastDecode.decodeFastBytes4
      (bytes.getD off 0#8) (bytes.getD (off + 1) 0#8)
      (bytes.getD (off + 2) 0#8) (bytes.getD (off + 3) 0#8)
  else
    none

/-- Verify a prologue sequence `[off, off + 4 * ops.length)` against `bytes` (and optional
    no-reloc predicate `noReloc`), tracking:
    - `curSp`: current stack depth below `sp0` (starts at `0`, must end at `frameSize`),
    - `saved`: bitmask of registers already saved into their `chunks` slots (must end at `chunks.savedMask`),
    - `clobbered`: bitmask of tracked registers modified so far (cannot save an already-clobbered reg). -/
def checkPrologueSteps (bytes : List (BitVec 8)) (noReloc : Nat → Bool)
    (frameSize : Nat) (chunks : List FrameChunk) :
    Nat → Nat → AbiRegMask → AbiRegMask → List PrologueOp → Bool
  | _, curSp, saved, _, [] =>
    curSp == frameSize && saved == FrameChunk.savedMask chunks
  | off, curSp, saved, clobbered, op :: rest =>
    if !noReloc off then false
    else
      Option.casesOn (decodeAtBytes bytes off) false fun inst =>
        if classifyPrologueInstr inst != some op then false
        else
          match op with
          | .subSp k =>
            let curSp' := curSp + k
            (curSp' ≤ frameSize) && (k % 16 == 0) &&
              checkPrologueSteps bytes noReloc frameSize chunks (off + 4) curSp' saved clobbered rest
          | .stpPre r1 r2 k =>
            let curSp' := curSp + k
            let slotOff := frameSize - curSp'
            let w := r1.byteWidth
            let m1 := r1.mask
            let m2 := r2.mask
            (curSp' ≤ frameSize) && (k % 16 == 0) && (r1.byteWidth == r2.byteWidth) &&
            (m1 != 0#24) && (m2 != 0#24) && (m1 != m2) &&
            ((saved &&& m1) == 0#24) && ((saved &&& m2) == 0#24) &&
            ((clobbered &&& m1) == 0#24) && ((clobbered &&& m2) == 0#24) &&
            FrameChunk.hasSavedAtAux 0 slotOff r1 chunks &&
            FrameChunk.hasSavedAtAux 0 (slotOff + w) r2 chunks &&
              checkPrologueSteps bytes noReloc frameSize chunks (off + 4) curSp'
                (saved ||| m1 ||| m2) clobbered rest
          | .strPre r k =>
            let curSp' := curSp + k
            let slotOff := frameSize - curSp'
            let m := r.mask
            (curSp' ≤ frameSize) && (k % 16 == 0) && (m != 0#24) &&
            ((saved &&& m) == 0#24) && ((clobbered &&& m) == 0#24) &&
            FrameChunk.hasSavedAtAux 0 slotOff r chunks &&
              checkPrologueSteps bytes noReloc frameSize chunks (off + 4) curSp'
                (saved ||| m) clobbered rest
          | .stpOff r1 r2 so =>
            let slotOff := (frameSize - curSp) + so
            let w := r1.byteWidth
            let m1 := r1.mask
            let m2 := r2.mask
            (curSp ≤ frameSize) && (r1.byteWidth == r2.byteWidth) &&
            (m1 != 0#24) && (m2 != 0#24) && (m1 != m2) &&
            ((saved &&& m1) == 0#24) && ((saved &&& m2) == 0#24) &&
            ((clobbered &&& m1) == 0#24) && ((clobbered &&& m2) == 0#24) &&
            FrameChunk.hasSavedAtAux 0 slotOff r1 chunks &&
            FrameChunk.hasSavedAtAux 0 (slotOff + w) r2 chunks &&
              checkPrologueSteps bytes noReloc frameSize chunks (off + 4) curSp
                (saved ||| m1 ||| m2) clobbered rest
          | .strOff r so =>
            let slotOff := (frameSize - curSp) + so
            let m := r.mask
            (curSp ≤ frameSize) && (m != 0#24) &&
            ((saved &&& m) == 0#24) && ((clobbered &&& m) == 0#24) &&
            FrameChunk.hasSavedAtAux 0 slotOff r chunks &&
              checkPrologueSteps bytes noReloc frameSize chunks (off + 4) curSp
                (saved ||| m) clobbered rest
          | .pureInstr pinst =>
            let wm := instrWriteMask pinst
            -- Must be a pure step that never clobbers `sp` and is only allowed to write
            -- caller-saved registers OR callee-saved registers that are ALREADY saved.
            ((wm &&& spMask) == 0#24) &&
            ((wm &&& (~~~saved)) == 0#24) &&
              checkPrologueSteps bytes noReloc frameSize chunks (off + 4) curSp
                saved (clobbered ||| wm) rest

/-- Verify one epilogue sequence `[epi.entryOff, epi.retOff]` ending with `RET` (`x30`):
    - starts with `curSp = frameSize` and `restored = bodyPreservedMask`,
    - every load reads a verified `.saved r` slot in `chunks` at `frameSize - curSp + so` and adds
      `r.mask` to `restored`,
    - pure interleaved instructions never modify `sp` or any register in `restored`,
    - ends with `curSp = 0`, `flavorRetMask flavor` subset of `restored`, and `RET x30` at `retOff`. -/
def checkEpilogueSteps (bytes : List (BitVec 8)) (noReloc : Nat → Bool)
    (flavor : AbiFlavor) (frameSize : Nat) (chunks : List FrameChunk) (retOff : Nat) :
    Nat → Nat → AbiRegMask → List EpilogueOp → Bool
  | off, curSp, restored, [] =>
    let req := flavorRetMask flavor &&& (~~~spMask)
    (off == retOff) && (curSp == 0) && ((req &&& restored) == req) &&
    noReloc off && (decodeAtBytes bytes off == some (.ret (.gpr 30#5)))
  | off, curSp, restored, op :: rest =>
    if !noReloc off then false
    else
      Option.casesOn (decodeAtBytes bytes off) false fun inst =>
        if classifyEpilogueInstr inst != some op then false
        else
          match op with
          | .addSp k =>
            (k ≤ curSp) && (k % 16 == 0) &&
              checkEpilogueSteps bytes noReloc flavor frameSize chunks retOff
                (off + 4) (curSp - k) restored rest
          | .ldpPost r1 r2 k =>
            let slotOff := frameSize - curSp
            let w := r1.byteWidth
            let m1 := r1.mask
            let m2 := r2.mask
            (curSp ≤ frameSize) && (k ≤ curSp) && (k % 16 == 0) &&
            (r1.byteWidth == r2.byteWidth) && (m1 != 0#24) && (m2 != 0#24) && (m1 != m2) &&
            FrameChunk.hasSavedAtAux 0 slotOff r1 chunks &&
            FrameChunk.hasSavedAtAux 0 (slotOff + w) r2 chunks &&
              checkEpilogueSteps bytes noReloc flavor frameSize chunks retOff
                (off + 4) (curSp - k) (restored ||| m1 ||| m2) rest
          | .ldrPost r k =>
            let slotOff := frameSize - curSp
            let m := r.mask
            (curSp ≤ frameSize) && (k ≤ curSp) && (k % 16 == 0) && (m != 0#24) &&
            FrameChunk.hasSavedAtAux 0 slotOff r chunks &&
              checkEpilogueSteps bytes noReloc flavor frameSize chunks retOff
                (off + 4) (curSp - k) (restored ||| m) rest
          | .ldpOff r1 r2 so =>
            let slotOff := (frameSize - curSp) + so
            let w := r1.byteWidth
            let m1 := r1.mask
            let m2 := r2.mask
            (curSp ≤ frameSize) && (r1.byteWidth == r2.byteWidth) &&
            (m1 != 0#24) && (m2 != 0#24) && (m1 != m2) &&
            FrameChunk.hasSavedAtAux 0 slotOff r1 chunks &&
            FrameChunk.hasSavedAtAux 0 (slotOff + w) r2 chunks &&
              checkEpilogueSteps bytes noReloc flavor frameSize chunks retOff
                (off + 4) curSp (restored ||| m1 ||| m2) rest
          | .ldrOff r so =>
            let slotOff := (frameSize - curSp) + so
            let m := r.mask
            (curSp ≤ frameSize) && (m != 0#24) &&
            FrameChunk.hasSavedAtAux 0 slotOff r chunks &&
              checkEpilogueSteps bytes noReloc flavor frameSize chunks retOff
                (off + 4) curSp (restored ||| m) rest
          | .pureInstr pinst =>
            let wm := instrWriteMask pinst
            ((wm &&& spMask) == 0#24) &&
            ((wm &&& restored) == 0#24) &&
              checkEpilogueSteps bytes noReloc flavor frameSize chunks retOff
                (off + 4) curSp restored rest

/-- Verify an entire `AbiFrameCert` against raw code bytes `bytes` and no-reloc predicate `noReloc`. -/
def checkAbiFrameBytes (bytes : List (BitVec 8)) (noReloc : Nat → Bool)
    (flavor : AbiFlavor) (cert : AbiFrameCert) : Bool :=
  (cert.frameSize % 16 == 0) &&
  (cert.frameSize < 2 ^ 48) &&
  (FrameChunk.totalSize cert.chunks == cert.frameSize) &&
  FrameChunk.wellFormedAux flavor 0#24 cert.chunks &&
  (cert.bodyEntry == 4 * cert.prologueOps.length) &&
  checkPrologueSteps bytes noReloc cert.frameSize cert.chunks 0 0 0#24 0#24 cert.prologueOps &&
  cert.epilogues.all (fun epi =>
    (epi.entryOff % 4 == 0) &&
    (epi.retOff == epi.entryOff + 4 * epi.ops.length) &&
    checkEpilogueSteps bytes noReloc flavor cert.frameSize cert.chunks epi.retOff
      epi.entryOff cert.frameSize (cert.bodyPreservedMask flavor) epi.ops)

/-- Verify an `AbiFrameCert` against a `CodeAtom` (checking non-relocated prologue/epilogue words
    and 4-byte atom alignment). -/
def checkAbiFrameAtom (atom : CodeAtom) (flavor : AbiFlavor)
    (cert : AbiFrameCert) : Bool :=
  (Nat.max atom.align 4 % 4 == 0) &&
  checkAbiFrameBytes atom.bytes (fun off => (relocSiteAt atom.relocs off).isNone) flavor cert

/-! ## 5. Automatic Decidable Prologue/Epilogue Inference (`inferAbiFrameBytes`, `inferAbiFrameAtom`) -/

/-- Insert `(off, reg)` into a sorted list of save slots (sorted ascending by `off`). -/
def insertSaveSlot (off : Nat) (r : SavedReg) : List (Nat × SavedReg) → List (Nat × SavedReg)
  | [] => [(off, r)]
  | (o, r') :: rest =>
    if off ≤ o then (off, r) :: (o, r') :: rest
    else (o, r') :: insertSaveSlot off r rest

/-- Build a contiguous `List FrameChunk` covering `[cur, frameSize)` from sorted save slots. -/
def buildChunksAux (cur frameSize : Nat) : List (Nat × SavedReg) → Option (List FrameChunk)
  | [] =>
    if cur == frameSize then some []
    else if cur < frameSize then some [.local (frameSize - cur)]
    else none
  | (off, r) :: rest =>
    if off < cur then none
    else if off + r.byteWidth > frameSize then none
    else
      Option.casesOn (buildChunksAux (off + r.byteWidth) frameSize rest) none fun tail =>
        if off == cur then some (.saved r :: tail)
        else some (.local (off - cur) :: .saved r :: tail)

/-- Scan forward from offset `0` collecting raw prologue ops, total `frameSize`, and
    `(negOffsetFromSp0, SavedReg)` pairs. Stops at the first non-prologue instruction and trims
    trailing pure instructions that do not precede any SP adjustment or register save. -/
def scanPrologueAux (bytes : List (BitVec 8)) (noReloc : Nat → Bool)
    (flavor : AbiFlavor) (fuel : Nat) (off curSp : Nat) (saved clobbered : AbiRegMask)
    (accOps : List PrologueOp) (accSaves : List (Nat × SavedReg))
    (best : Nat × Nat × List PrologueOp × List (Nat × SavedReg)) :
    Nat × Nat × List PrologueOp × List (Nat × SavedReg) :=
  match fuel with
  | 0 => best
  | fuel' + 1 =>
    if !noReloc off then best
    else
      Option.casesOn (decodeAtBytes bytes off) best fun inst =>
        Option.casesOn (classifyPrologueInstr inst) best fun op =>
          match op with
          | .subSp k =>
            let curSp' := curSp + k
            let ops' := accOps ++ [op]
            let best' := (off + 4, curSp', ops', accSaves)
            scanPrologueAux bytes noReloc flavor fuel' (off + 4) curSp' saved clobbered
              ops' accSaves best'
          | .stpPre r1 r2 k =>
            let curSp' := curSp + k
            let m1 := r1.mask
            let m2 := r2.mask
            if r1.isValidFor flavor && r2.isValidFor flavor &&
               (m1 != 0#24) && (m2 != 0#24) && (m1 != m2) &&
               ((saved &&& m1) == 0#24) && ((saved &&& m2) == 0#24) &&
               ((clobbered &&& m1) == 0#24) && ((clobbered &&& m2) == 0#24) &&
               r1.byteWidth + r2.byteWidth ≤ curSp' then
              let saves' := accSaves ++ [(curSp', r1), (curSp' - r1.byteWidth, r2)]
              let ops' := accOps ++ [op]
              let best' := (off + 4, curSp', ops', saves')
              scanPrologueAux bytes noReloc flavor fuel' (off + 4) curSp'
                (saved ||| m1 ||| m2) clobbered ops' saves' best'
            else best
          | .strPre r k =>
            let curSp' := curSp + k
            let m := r.mask
            if r.isValidFor flavor && (m != 0#24) &&
               ((saved &&& m) == 0#24) && ((clobbered &&& m) == 0#24) &&
               r.byteWidth ≤ curSp' then
              let saves' := accSaves ++ [(curSp', r)]
              let ops' := accOps ++ [op]
              let best' := (off + 4, curSp', ops', saves')
              scanPrologueAux bytes noReloc flavor fuel' (off + 4) curSp'
                (saved ||| m) clobbered ops' saves' best'
            else best
          | .stpOff r1 r2 so =>
            let m1 := r1.mask
            let m2 := r2.mask
            if r1.isValidFor flavor && r2.isValidFor flavor &&
               (m1 != 0#24) && (m2 != 0#24) && (m1 != m2) &&
               ((saved &&& m1) == 0#24) && ((saved &&& m2) == 0#24) &&
               ((clobbered &&& m1) == 0#24) && ((clobbered &&& m2) == 0#24) &&
               so + r1.byteWidth + r2.byteWidth ≤ curSp then
              let saves' := accSaves ++ [(curSp - so, r1), (curSp - so - r1.byteWidth, r2)]
              let ops' := accOps ++ [op]
              let best' := (off + 4, curSp, ops', saves')
              scanPrologueAux bytes noReloc flavor fuel' (off + 4) curSp
                (saved ||| m1 ||| m2) clobbered ops' saves' best'
            else best
          | .strOff r so =>
            let m := r.mask
            if r.isValidFor flavor && (m != 0#24) &&
               ((saved &&& m) == 0#24) && ((clobbered &&& m) == 0#24) &&
               so + r.byteWidth ≤ curSp then
              let saves' := accSaves ++ [(curSp - so, r)]
              let ops' := accOps ++ [op]
              let best' := (off + 4, curSp, ops', saves')
              scanPrologueAux bytes noReloc flavor fuel' (off + 4) curSp
                (saved ||| m) clobbered ops' saves' best'
            else best
          | .pureInstr pinst =>
            let wm := instrWriteMask pinst
            if ((wm &&& spMask) == 0#24) && ((wm &&& (~~~saved)) == 0#24) then
              -- Keep `add x29, sp, #imm` (`mov x29, sp`) as part of best if it sets FP
              let ops' := accOps ++ [op]
              let isFpSetup :=
                match pinst with
                | .addSubImm .W64 .ADD (.gpr 29#5) .sp _ _ => true
                | _ => false
              let best' := if isFpSetup && 0 < curSp then (off + 4, curSp, ops', accSaves) else best
              scanPrologueAux bytes noReloc flavor fuel' (off + 4) curSp
                saved (clobbered ||| wm) ops' accSaves best'
            else best

/-- Walk backward from a `RET` at `retOff` to infer the minimal valid epilogue restoring
    `frameSize` and every saved register in `chunks`. -/
def scanEpilogueBackAux (bytes : List (BitVec 8)) (noReloc : Nat → Bool)
    (flavor : AbiFlavor) (frameSize : Nat) (chunks : List FrameChunk) (retOff : Nat)
    (fuel : Nat) (curOff : Nat) (opsAcc : List EpilogueOp) : Option EpiloguePlan :=
  if checkEpilogueSteps bytes noReloc flavor frameSize chunks retOff
      curOff frameSize ( (flavorRetMask flavor &&& (~~~spMask)) &&& (~~~FrameChunk.savedMask chunks))
      opsAcc then
    some { entryOff := curOff, retOff := retOff, ops := opsAcc }
  else
    match fuel with
    | 0 => none
    | fuel' + 1 =>
      if curOff < 4 then none
      else
        let prevOff := curOff - 4
        if !noReloc prevOff then none
        else
          Option.casesOn (decodeAtBytes bytes prevOff) none fun inst =>
            Option.casesOn (classifyEpilogueInstr inst) none fun op =>
              scanEpilogueBackAux bytes noReloc flavor frameSize chunks retOff
                fuel' prevOff (op :: opsAcc)

/-- Find all `RET x30` offsets in `bytes` at or after `minOff`. -/
def findRetOffsetsAux (bytes : List (BitVec 8)) (noReloc : Nat → Bool)
    (off : Nat) (fuel : Nat) : List Nat :=
  match fuel with
  | 0 => []
  | fuel' + 1 =>
    let rest := findRetOffsetsAux bytes noReloc (off + 4) fuel'
    if noReloc off && (decodeAtBytes bytes off == some (.ret (.gpr 30#5))) then
      off :: rest
    else
      rest

/-- Automatically infer an `AbiFrameCert` from raw code bytes `bytes` and a no-reloc predicate
    (returns `some cert` only when `checkAbiFrameBytes bytes noReloc flavor cert = true`). -/
def inferAbiFrameBytes (bytes : List (BitVec 8)) (noReloc : Nat → Bool)
    (flavor : AbiFlavor := .sysv) : Option AbiFrameCert :=
  let maxInsns := bytes.length / 4
  let (bodyEntry, frameSize, proOps, rawSaves) :=
    scanPrologueAux bytes noReloc flavor (Nat.min maxInsns 64) 0 0 0#24 0#24 [] [] (0, 0, [], [])
  let sortedSlots := rawSaves.foldl (fun acc (negOff, r) =>
    insertSaveSlot (frameSize - negOff) r acc) []
  Option.casesOn (buildChunksAux 0 frameSize sortedSlots) none fun chunks =>
    let retOffs := findRetOffsetsAux bytes noReloc bodyEntry (maxInsns - bodyEntry / 4 + 1)
    let epis := retOffs.filterMap (fun rOff =>
      scanEpilogueBackAux bytes noReloc flavor frameSize chunks rOff 32 rOff [])
    if !retOffs.isEmpty && epis.length != retOffs.length then none
    else
      let cert : AbiFrameCert :=
        { frameSize := frameSize
          bodyEntry := bodyEntry
          chunks := chunks
          prologueOps := proOps
          epilogues := epis }
      if checkAbiFrameBytes bytes noReloc flavor cert then some cert else none

/-- Automatically infer an `AbiFrameCert` from a `CodeAtom`. -/
def inferAbiFrameAtom (atom : CodeAtom) (flavor : AbiFlavor := .sysv) :
    Option AbiFrameCert :=
  if Nat.max atom.align 4 % 4 != 0 then none
  else inferAbiFrameBytes atom.bytes (fun off => (relocSiteAt atom.relocs off).isNone) flavor

/-! ## 6. Whole-Function CFG Abstract Stack-Bound & Callee-Saved Analyzer (Kildall Fixpoint) -/

/-- Abstract provenance of a single tracked callee-saved register at a program point. -/
inductive AbsRegStatus where
  /-- Register still holds its exact entry value `rb0.read r`. -/
  | orig
  /-- Entry value is saved at stack offset `sp0 - negOff` (register itself may be modified). -/
  | savedAt (negOff : Nat)
  /-- Register holds its entry value AND is also saved at `sp0 - negOff`. -/
  | both (negOff : Nat)
  /-- Register was overwritten without being saved (invalid if required at `RET`). -/
  | clobbered
  deriving DecidableEq, Repr, Inhabited, BEq

namespace AbsRegStatus

/-- Lattice join of two `AbsRegStatus` values at a CFG control-flow merge point. -/
def join : AbsRegStatus → AbsRegStatus → AbsRegStatus
  | .orig, .orig => .orig
  | .orig, .both _ => .orig
  | .both _, .orig => .orig
  | .both o1, .both o2 => if o1 == o2 then .both o1 else .orig
  | .savedAt o1, .savedAt o2 => if o1 == o2 then .savedAt o1 else .clobbered
  | .savedAt o1, .both o2 => if o1 == o2 then .savedAt o1 else .clobbered
  | .both o1, .savedAt o2 => if o1 == o2 then .savedAt o1 else .clobbered
  | _, _ => .clobbered

/-- Lattice partial order `a ⊑ b` (true when `b` is at least as coarse as `a`). -/
def le (a b : AbsRegStatus) : Bool :=
  decide (join a b = b)

/-- True when `st` guarantees the register currently equals its entry value `rb0.read r`. -/
def isOrig : AbsRegStatus → Bool
  | .orig | .both _ => true
  | _ => false

/-- Optional stack offset `negOff` (meaning `sp0 - negOff`) where the entry value is saved. -/
def savedNegOff? : AbsRegStatus → Option Nat
  | .savedAt o | .both o => some o
  | _ => none

end AbsRegStatus

/-- Abstract per-PC ABI frame state tracked by the whole-function CFG analyzer:
    - `spDelta`: exact bytes subtracted from entry `sp0` (`s.sp = sp0 - spDelta`),
    - `regs`: list of 22 `AbsRegStatus` entries indexed by `AbiRegMask` bit `0..21`. -/
structure AbsFrameState where
  spDelta : Nat
  regs : List AbsRegStatus
  deriving DecidableEq, Repr, Inhabited, BEq

namespace AbsFrameState

/-- Initial abstract state at function entry (`spDelta = 0`, all 22 tracked regs `.orig`). -/
def entry : AbsFrameState :=
  { spDelta := 0, regs := List.replicate 22 .orig }

/-- Lookup status of register bit `b`. -/
def getBit (st : AbsFrameState) (b : Nat) : AbsRegStatus :=
  st.regs.getD b .clobbered

/-- Update status of register bit `b`. -/
def setBit (st : AbsFrameState) (b : Nat) (v : AbsRegStatus) : AbsFrameState :=
  { st with regs := st.regs.set b v }

/-- Clobber every register whose bit is set in `mask` (`.orig ↦ .clobbered`, `.both o ↦ .savedAt o`). -/
def clobberMask (st : AbsFrameState) (mask : AbiRegMask) : AbsFrameState :=
  { st with
    regs := st.regs.mapIdx fun b status =>
      if mask.getLsbD b then
        match status with
        | .both o => .savedAt o
        | .savedAt o => .savedAt o
        | _ => .clobbered
      else status }

/-- Record a save of register bit `b` at `sp0 - negOff` (valid only if `b` is currently `.orig` or
    `.both _`, and `negOff` does not collide with another register's live save slot). -/
def recordSave (st : AbsFrameState) (b negOff : Nat) : AbsFrameState :=
  let status := st.getBit b
  if status.isOrig then st.setBit b (.both negOff) else st

/-- Record a restore of register bit `b` from `sp0 - negOff` (if `b` is `.savedAt negOff` or
    `.both negOff`, upgrades to `.both negOff`; otherwise clobbers `b`). -/
def recordRestore (st : AbsFrameState) (b negOff : Nat) : AbsFrameState :=
  match st.getBit b with
  | .savedAt o => if o == negOff then st.setBit b (.both o) else st.setBit b .clobbered
  | .both o => if o == negOff then st.setBit b (.both o) else st.setBit b (.savedAt o)
  | _ => st.setBit b .clobbered

/-- Invalidate any saved slot whose 8-byte window overlaps `[negOff - width, negOff)` (used if the
    body writes to an SP-relative stack slot). -/
def invalidateSlotRange (st : AbsFrameState) (negOff width : Nat) : AbsFrameState :=
  { st with
    regs := st.regs.map fun status =>
      match status with
      | .savedAt o =>
        -- Saved slot occupies `[o - 8, o)` below `sp0`; written range is `[negOff - width, negOff)`.
        if o ≤ negOff - width || negOff ≤ o - 8 then .savedAt o else .clobbered
      | .both o =>
        if o ≤ negOff - width || negOff ≤ o - 8 then .both o else .orig
      | s => s }

/-- Lattice join of two `AbsFrameState`s (requires identical `spDelta` at CFG join points). -/
def join? (a b : AbsFrameState) : Option AbsFrameState :=
  if a.spDelta == b.spDelta && a.regs.length == 22 && b.regs.length == 22 then
    some { spDelta := a.spDelta, regs := List.zipWith AbsRegStatus.join a.regs b.regs }
  else
    none

/-- Lattice order `a ⊑ b`. -/
def le (a b : AbsFrameState) : Bool :=
  a.spDelta == b.spDelta && a.regs.length == 22 && b.regs.length == 22 &&
  (List.zipWith AbsRegStatus.le a.regs b.regs).all id

/-- True when `st` satisfies the `RET` ABI obligations for `flavor`: `spDelta = 0` and every
    required callee-saved register plus `x30` is `.orig` or `.both _`. -/
def retOk (flavor : AbiFlavor) (st : AbsFrameState) : Bool :=
  let req := flavorRetMask flavor &&& (~~~spMask)
  (st.spDelta == 0) && (st.regs.length == 22) &&
  (List.range 22).all fun b =>
    !req.getLsbD b || (st.getBit b).isOrig

end AbsFrameState

/-- Base register of an `AddrMode`. -/
def addrBaseReg : AddrMode → Reg
  | .Offset base _ => base
  | .UnscaledOffset base _ => base
  | .PreIndex base _ => base
  | .PostIndex base _ => base
  | .RegOffset base _ _ _ => base

/-- True when `inst` is a non-SP memory-writing instruction supported by `cfgTransferInstr`
    (whose memory writes must be disjoint from the current function's active stack frame). -/
def cfgIsNonSpMemWrite : Instr → Bool
  | .str _ _ addr | .stp _ _ _ addr | .strSimd _ _ addr | .stpSimd _ _ _ addr =>
    addrBaseReg addr != .sp
  | .stnp _ rn _ _ _ | .stnpSimd _ _ _ rn _ =>
    rn != .sp
  | _ => false

/-- True when `inst` is a pure register/system-nop or memory-load instruction (zero memory writes,
    advances `pc` by `4`, modifies only registers in `instrWriteMask inst`) supported in the
    general fallback arm of `cfgTransferInstr`. -/
def cfgIsPureOrLoadFallback : Instr → Bool
  | .adr _ _ _ | .addSubImm _ _ _ _ _ _ | .logicalImm _ _ _ _ _ | .moveWide _ _ _ _ _
  | .bitfield _ _ _ _ _ _ | .extr _ _ _ _ _
  | .logicalShift _ _ _ _ _ _ _ | .addSubShift _ _ _ _ _ _ _ | .addSubExt _ _ _ _ _ _ _
  | .addSubCarry _ _ _ _ _ | .condCompareReg _ _ _ _ _ _ | .condCompareImm _ _ _ _ _ _
  | .condSelect _ _ _ _ _ _ | .dataProc1 _ _ _ _ | .dataProc2 _ _ _ _ _ | .dataProc3 _ _ _ _ _ _
  | .crc32 _ _ _ _ _
  | .nop | .hint _ | .barrier _ _ | .msrDitImm _ | .sysReg _ _ _
  | .prfm _ _ | .prfmLit _ _ | .dcCvau _ | .icIvau _
  | .ldr _ _ _ _ _ | .ldrLit _ _ _ _ | .ldp _ _ _ _ _ | .ldnp _ _ _ _ _
  | .ldrSimd _ _ _ | .ldrSimdLit _ _ _ | .ldpSimd _ _ _ _ | .ldnpSimd _ _ _ _ _ => true
  | _ => false

/-- Fallback CFG transfer for non-SP-mutating instructions: checks `SP` non-modification and
    successor bounds, enforces in-frame bounds and slot invalidation on SP-relative stores, and
    rejects all unmodeled instructions (fail-closed). -/
def cfgTransferFallback (codeLen off : Nat) (inst : Instr) (st : AbsFrameState) :
    Option (AbsFrameState × List Nat × Bool) :=
  let nextOff := off + 4
  let inBounds (t : Nat) : Bool := t % 4 == 0 && t < codeLen
  let wm := instrWriteMask inst
  if ((wm &&& spMask) != 0#24) || !inBounds nextOff then none
  else
    -- Any SP-relative non-save store must stay inside `[0, st.spDelta)` and invalidates
    -- overlapping save slots; non-SP stores are assumed disjoint from the active frame.
    match inst with
    | .str sz _ (.Offset .sp disp) | .str sz _ (.UnscaledOffset .sp disp) =>
      Option.casesOn (decodePosOff? disp) none fun so =>
        if so + sz.bytes > st.spDelta then none
        else some ((st.invalidateSlotRange (st.spDelta - so) sz.bytes).clobberMask wm, [nextOff], false)
    | .stp w _ _ (.Offset .sp disp) =>
      let bw := match w with | .W32 => 8 | .W64 => 16
      Option.casesOn (decodePosOff? disp) none fun so =>
        if so + bw > st.spDelta then none
        else some ((st.invalidateSlotRange (st.spDelta - so) bw).clobberMask wm, [nextOff], false)
    | .strSimd sz _ (.Offset .sp disp) | .strSimd sz _ (.UnscaledOffset .sp disp) =>
      Option.casesOn (decodePosOff? disp) none fun so =>
        if so + sz.bytes > st.spDelta then none
        else some ((st.invalidateSlotRange (st.spDelta - so) sz.bytes).clobberMask wm, [nextOff], false)
    | .stpSimd sz _ _ (.Offset .sp disp) =>
      let bw := sz.bytes + sz.bytes
      Option.casesOn (decodePosOff? disp) none fun so =>
        if so + bw > st.spDelta then none
        else some ((st.invalidateSlotRange (st.spDelta - so) bw).clobberMask wm, [nextOff], false)
    | _ =>
      if cfgIsNonSpMemWrite inst || cfgIsPureOrLoadFallback inst then
        some (st.clobberMask wm, [nextOff], false)
      else
        none

/-- Abstract transfer of a single decoded instruction `inst` at byte offset `off` inside a function
    of byte length `codeLen`, returning `(nextState, successorOffsets, isCall)` or `none` if
    rejected (e.g., unaligned SP access, unknown SP mutation, or out-of-range branch). -/
def cfgTransferInstr (flavor : AbiFlavor) (codeLen off : Nat) (inst : Instr)
    (st : AbsFrameState) : Option (AbsFrameState × List Nat × Bool) :=
  let nextOff := off + 4
  let inBounds (t : Nat) : Bool := t % 4 == 0 && t < codeLen
  let branchTarget? (delta : BitVec 64) : Option Nat :=
    let t := (BitVec.ofNat 64 off + delta).toNat
    if inBounds t then some t else none
  match inst with
  -- SP adjustment: `SUB sp, sp, #k` / `ADD sp, sp, #k`
  | .addSubImm .W64 .SUB .sp .sp imm12 shift12 =>
    let k := addSubImmVal imm12 shift12
    if k % 16 == 0 && inBounds nextOff then
      some ({ st with spDelta := st.spDelta + k }, [nextOff], false)
    else none
  | .addSubImm .W64 .ADD .sp .sp imm12 shift12 =>
    let k := addSubImmVal imm12 shift12
    if k % 16 == 0 && k ≤ st.spDelta && inBounds nextOff then
      let st' := { st with spDelta := st.spDelta - k }
      -- Invalidate any save slot that just went below the new `spDelta`
      let st'' := { st' with
        regs := st'.regs.map fun s =>
          match s with
          | .savedAt o => if o ≤ st'.spDelta then .savedAt o else .clobbered
          | .both o => if o ≤ st'.spDelta then .both o else .orig
          | x => x }
      some (st'', [nextOff], false)
    else none
  -- `STP X64` with SP base (pre-index or offset)
  | .stp .W64 (.gpr i1) (.gpr i2) (.PreIndex .sp disp) =>
    Option.casesOn (decodeNegSpImm? disp) none fun k =>
      if !inBounds nextOff then none
      else
        let sp' := st.spDelta + k
        let st1 := { st with spDelta := sp' }
        let st2 := match SavedReg.bitIdx? (.gpr i1) with
          | some b1 => st1.recordSave b1 sp'
          | none => st1
        let st3 := match SavedReg.bitIdx? (.gpr i2) with
          | some b2 => if sp' ≥ 8 then st2.recordSave b2 (sp' - 8) else st2
          | none => st2
        some (st3, [nextOff], false)
  | .stp .W64 (.gpr i1) (.gpr i2) (.Offset .sp disp) =>
    Option.casesOn (decodePosOff? disp) none fun so =>
      if !inBounds nextOff || so + 16 > st.spDelta then none
      else
        let neg1 := st.spDelta - so
        let st1 := st.invalidateSlotRange neg1 16
        let st2 := match SavedReg.bitIdx? (.gpr i1) with
          | some b1 => st1.recordSave b1 neg1
          | none => st1
        let st3 := match SavedReg.bitIdx? (.gpr i2) with
          | some b2 => st2.recordSave b2 (neg1 - 8)
          | none => st2
        some (st3, [nextOff], false)
  | .str .X64 (.gpr i1) (.Offset .sp disp) =>
    Option.casesOn (decodePosOff? disp) none fun so =>
      if !inBounds nextOff || so + 8 > st.spDelta then none
      else
        let neg1 := st.spDelta - so
        let st1 := st.invalidateSlotRange neg1 8
        let st2 := match SavedReg.bitIdx? (.gpr i1) with
          | some b1 => st1.recordSave b1 neg1
          | none => st1
        some (st2, [nextOff], false)
  | .stpSimd .D64 v1 v2 (.Offset .sp disp) =>
    Option.casesOn (decodePosOff? disp) none fun so =>
      if !inBounds nextOff || so + 16 > st.spDelta then none
      else
        let neg1 := st.spDelta - so
        let st1 := st.invalidateSlotRange neg1 16
        let st2 := match SavedReg.bitIdx? (.dreg v1) with
          | some b1 => st1.recordSave b1 neg1
          | none => st1
        let st3 := match SavedReg.bitIdx? (.dreg v2) with
          | some b2 => st2.recordSave b2 (neg1 - 8)
          | none => st2
        some (st3, [nextOff], false)
  -- `LDP X64` / `LDR X64` / `LDP D64` with SP base (offset or post-index)
  | .ldp .W64 false (.gpr i1) (.gpr i2) (.PostIndex .sp disp) =>
    Option.casesOn (decodePosSpImm? disp) none fun k =>
      if !inBounds nextOff || k > st.spDelta || 16 > st.spDelta then none
      else
        let neg1 := st.spDelta
        let st1 := match SavedReg.bitIdx? (.gpr i1) with
          | some b1 => st.recordRestore b1 neg1
          | none => st
        let st2 := match SavedReg.bitIdx? (.gpr i2) with
          | some b2 => st1.recordRestore b2 (neg1 - 8)
          | none => st1
        let sp' := st.spDelta - k
        let st3 := { st2 with
          spDelta := sp'
          regs := st2.regs.map fun s =>
            match s with
            | .savedAt o => if o ≤ sp' then .savedAt o else .clobbered
            | .both o => if o ≤ sp' then .both o else .orig
            | x => x }
        some (st3, [nextOff], false)
  | .ldp .W64 false (.gpr i1) (.gpr i2) (.Offset .sp disp) =>
    Option.casesOn (decodePosOff? disp) none fun so =>
      if !inBounds nextOff || so + 16 > st.spDelta then none
      else
        let neg1 := st.spDelta - so
        let st1 := match SavedReg.bitIdx? (.gpr i1) with
          | some b1 => st.recordRestore b1 neg1
          | none => st
        let st2 := match SavedReg.bitIdx? (.gpr i2) with
          | some b2 => st1.recordRestore b2 (neg1 - 8)
          | none => st1
        some (st2, [nextOff], false)
  | .ldr .W64 .X64 false (.gpr i1) (.Offset .sp disp) =>
    Option.casesOn (decodePosOff? disp) none fun so =>
      if !inBounds nextOff || so + 8 > st.spDelta then none
      else
        let neg1 := st.spDelta - so
        let st1 := match SavedReg.bitIdx? (.gpr i1) with
          | some b1 => st.recordRestore b1 neg1
          | none => st
        some (st1, [nextOff], false)
  | .ldpSimd .D64 v1 v2 (.Offset .sp disp) =>
    Option.casesOn (decodePosOff? disp) none fun so =>
      if !inBounds nextOff || so + 16 > st.spDelta then none
      else
        let neg1 := st.spDelta - so
        let st1 := match SavedReg.bitIdx? (.dreg v1) with
          | some b1 => st.recordRestore b1 neg1
          | none => st
        let st2 := match SavedReg.bitIdx? (.dreg v2) with
          | some b2 => st1.recordRestore b2 (neg1 - 8)
          | none => st1
        some (st2, [nextOff], false)
  -- Control flow
  | .ret (.gpr 30#5) =>
    if st.retOk flavor then some (st, [], false) else none
  | .b disp =>
    Option.casesOn (branchTarget? disp) none fun t => some (st, [t], false)
  | .bCond _ disp | .cbz _ _ _ disp | .tbz _ _ _ _ disp =>
    Option.casesOn (branchTarget? disp) none fun t =>
      if inBounds nextOff then some (st, [nextOff, t], false) else none
  | .bl _ | .blr _ =>
    -- AAPCS64 call: requires 16-byte aligned SP, preserves only `flavorRequiredMask flavor`,
    -- and clobbers `x30` plus every register not preserved by `CalleeSavedPreservedFor flavor`.
    if st.spDelta % 16 == 0 && inBounds nextOff then
      some (st.clobberMask (~~~flavorRequiredMask flavor), [nextOff], true)
    else none
  | .br _ | .ret _ => none
  -- General non-SP-mutating instruction (fail-closed: reject any SP write or unhandled store/op)
  | _ => cfgTransferFallback codeLen off inst st

/-- Whole-function CFG ABI certificate produced by Kildall fixpoint inference:
    - `states`: array indexed by instruction index `i = off / 4`, storing `some st` for every
      reachable PC,
    - `maxLocalStack`: exact maximum `spDelta` across all reachable PCs,
    - `maxCallSpDelta`: exact maximum `spDelta` at any `BL`/`BLR` call site (so total stack bound
      is `Nat.max maxLocalStack (maxCallSpDelta + maxCalleeStack)`). -/
structure CfgAbiCert where
  states : Array (Option AbsFrameState)
  maxLocalStack : Nat
  maxCallSpDelta : Nat
  hasCalls : Bool
  deriving Repr, Inhabited

/-- Verify a `CfgAbiCert` in one linear O(N) pass over all reachable instructions of `bytes`. -/
def checkCfgAbiBytes (bytes : List (BitVec 8)) (flavor : AbiFlavor)
    (cert : CfgAbiCert) : Bool :=
  let n := bytes.length / 4
  (bytes.length % 4 == 0) &&
  (bytes.length < 2 ^ 48) &&
  (cert.maxLocalStack < 2 ^ 48) &&
  (cert.states.size == n) &&
  (0 < n) &&
  (match cert.states[0]? with
   | some (some st0) => AbsFrameState.le AbsFrameState.entry st0
   | _ => false) &&
  (List.range n).all fun i =>
    match cert.states[i]? with
    | some (some st) =>
      (st.spDelta ≤ cert.maxLocalStack) &&
      (st.spDelta % 16 == 0) &&
      Option.casesOn (decodeAtBytes bytes (4 * i)) false fun inst =>
        Option.casesOn (cfgTransferInstr flavor bytes.length (4 * i) inst st) false
          fun (st', succs, isCall) =>
            (!isCall || (cert.hasCalls && st.spDelta ≤ cert.maxCallSpDelta)) &&
            succs.all fun sOff =>
              match cert.states[sOff / 4]? with
              | some (some stSucc) => AbsFrameState.le st' stSucc
              | _ => false
    | some none => true
    | none => false

/-- Worklist Kildall fixpoint inferring `CfgAbiCert` over decoded AArch64 code bytes. -/
def inferCfgAbiLoop (bytes : List (BitVec 8)) (flavor : AbiFlavor) :
    Nat → List Nat → Array (Option AbsFrameState) → Option (Array (Option AbsFrameState))
  | 0, _, _ => none
  | _ + 1, [], states => some states
  | fuel + 1, off :: wl, states =>
    let idx := off / 4
    match states[idx]? with
    | some (some st) =>
      Option.casesOn (decodeAtBytes bytes off) none fun inst =>
        Option.casesOn (cfgTransferInstr flavor bytes.length off inst st) none
          fun (st', succs, _) =>
            let rec pushSuccs (ss : List Nat) (curStates : Array (Option AbsFrameState))
                (curWl : List Nat) : Option (Array (Option AbsFrameState) × List Nat) :=
              match ss with
              | [] => some (curStates, curWl)
              | sOff :: rest =>
                let sIdx := sOff / 4
                match curStates[sIdx]? with
                | some none =>
                  pushSuccs rest (curStates.set! sIdx (some st')) (sOff :: curWl)
                | some (some oldSt) =>
                  if AbsFrameState.le st' oldSt then
                    pushSuccs rest curStates curWl
                  else
                    Option.casesOn (AbsFrameState.join? oldSt st') none fun joined =>
                      pushSuccs rest (curStates.set! sIdx (some joined)) (sOff :: curWl)
                | none => none
            Option.casesOn (pushSuccs succs states wl) none fun (states', wl') =>
              inferCfgAbiLoop bytes flavor fuel wl' states'
    | _ => none

/-- Infer and self-verify a `CfgAbiCert` for raw AArch64 code bytes `bytes`. -/
def inferCfgAbiBytes (bytes : List (BitVec 8)) (flavor : AbiFlavor := .sysv) :
    Option CfgAbiCert :=
  let n := bytes.length / 4
  if bytes.length % 4 != 0 || n == 0 then none
  else
    let init := (Array.replicate n none).set! 0 (some AbsFrameState.entry)
    Option.casesOn (inferCfgAbiLoop bytes flavor (n * 16 + 32) [0] init) none fun states =>
      let (maxLoc, maxCall, hasCalls) :=
        (List.range n).foldl (fun (ml, mc, hc) i =>
          match states[i]? with
          | some (some st) =>
            let ml' := Nat.max ml st.spDelta
            let isCall := match decodeAtBytes bytes (4 * i) with
              | some (.bl _) | some (.blr _) => true
              | _ => false
            if isCall then (ml', Nat.max mc st.spDelta, true)
            else (ml', mc, hc)
          | _ => (ml, mc, hc)) (0, 0, false)
      let cert : CfgAbiCert :=
        { states := states
          maxLocalStack := maxLoc
          maxCallSpDelta := maxCall
          hasCalls := hasCalls }
      if checkCfgAbiBytes bytes flavor cert then some cert else none

/-- Total stack-depth upper bound inferred from `cert` given `maxCalleeStack` for callees. -/
def CfgAbiCert.totalStackBound (cert : CfgAbiCert) (maxCalleeStack : Nat) : Nat :=
  if cert.hasCalls then
    Nat.max cert.maxLocalStack (cert.maxCallSpDelta + maxCalleeStack)
  else
    cert.maxLocalStack

end ProofLib.Arm64.ABI.Frame
