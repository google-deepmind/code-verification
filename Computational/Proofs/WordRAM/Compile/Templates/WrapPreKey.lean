/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import Computational.Proofs.WordRAM.Compile.Templates.SpqrAssemble -- proof-setup: allow-public-import
public import Computational.Proofs.WordRAM.Compile.Templates.BytesOps -- proof-setup: allow-public-import
meta import Computational.Proofs.WordRAM.Compile.Templates.AutoTemplatesTac
import Computational.Proofs.WordRAM.Compile.Templates.AutoTemplatesCore
import Computational.Proofs.WordRAM.Compile.Templates.AutoTemplatesIte
import Computational.Proofs.WordRAM.Compile.Templates.AutoTemplatesTac

/-!
# Macro-free `wrapPreKeyWire` finisher (`wrapPreKeyFin`, lane L1c), RAM level

Untrusted. Modular stream-builder combinators on `OutSt w fp hp m0 q0 bs` (`SegSt` with header `0`
and cursor `xP = 9 |bs|`) and the complete 8-field `PreKeySignalMessage` wire assembler
`wrapPreKeyFin w C dst o` (`64 ≤ w`):

* Stream combinators (all `SmallP N` at `64 ≤ w ≤ N` except the single `C` constant in `closeClamp`):
  `openOut`, pointer-walk steps `ldArg` / `step0` / `step1` / `maskLoad32` / `lenBlob`,
  literal byte appenders `emit1`..`emit4`, arbitrary-`ℕ` LEB128 varint appender `emitVar`,
  full-blob appender `copyAll`, fixed-width pad/truncate appender `copyPad`, and clamped terminator
  `closeClamp C dst` (clears remainder bits `≥ P' % w` and writes `mem[hp] := P' + 1`).
* `wrapPreKey_det`: returns `[]` when `inner = []`, otherwise clamps the full wire message
  `3#8 :: 0x44#8 :: field₁ ++ ... ++ field₈` to `C` bytes in `≤ wrapPreKeyExtra inner.length` steps.
-/

public section

set_option autoImplicit false

namespace Computational.Proofs.WordRAM.Compile.Templates.WrapPreKey

open OracleComp OracleSpec
open _root_.MainSecurity (BitCodec RAMMacros RAMProgram RAMCfg RAMData RAMInstr RAMBinOp RAMCond
  Fits wordsFor unpackWords)
open Computational.Proofs.WordRAM.RamLib.Spec (BlockAt)
open Computational.Proofs.WordRAM.RamLib.Instr (goto condHolds)
open Computational.Proofs.WordRAM.Compile.Interface (numRegs regHp regFp BlobAt)
open Computational.Proofs.WordRAM.Compile.Prims (exec execs Safe SafeAll execs_cons execs_nil
  execs_queries)
open Computational.Proofs.WordRAM.Compile.MacroExtDet (DetB det_straight det_seq det_vac)
open Computational.Proofs.WordRAM.Compile.MacroWord.LoopV (det_loopK)
open Computational.Proofs.WordRAM.Compile.MacroWord.Nav (fits_mono set_regs set_mem)
open Computational.Proofs.WordRAM.Compile.MacroWord.Ser (det_param DetB.len_eq)
open Computational.Proofs.WordRAM.Compile.Templates.BlobEqW (and_two_pow_sub_one
  and_two_pow_sub_one_lt shift_one_lt)
open Computational.Proofs.WordRAM.Compile.Templates.BitStream (sb memW memW_other sb_memW_lt
  sb_memW_field memW_inv unpackWords_eq_iff_sb testBit_false_of_lt_pow)
open Computational.Proofs.WordRAM.Compile.Templates.BitCopy (xW xMask xD xP xA xS xE xB xF u1 u2
  u3 u4 u5 wrCode stepCode copyLoop wr_det wrCode_length stepCode_length copyLoop_length)
open Computational.Proofs.WordRAM.Compile.Templates.BlobCopy (fl fl_nil fl_cons fl_append fl_length
  fl_take encode_eq_fl enc8_length wordsFor_eq setupCode finCode SegSt setup_det fin_det seg_loop
  setupCode_length finCode_length)
open Computational.Proofs.WordRAM.Compile.Templates.BytesFin (ldArg ProPre TailPost)
open Computational.Proofs.WordRAM.Compile.Templates.BytesOps (enc_len enc_gD_fl enc_gD_last
  sb_blob_fl cons_lit gD_app_l gD_app_r gD_take blob_facts)
open Computational.Proofs.WordRAM.Compile.Templates.Varint (vbyte div_pow_succ vbyte_lt)
open Computational.Proofs.WordRAM.Compile.Templates.SpqrAssemble (iteCode fits_64 shl_32
  loopT_const ite_true_det ite_false_det)
open Computational.Proofs.WordRAM.Compile.Templates.AutoTemplatesCore
  (RegOnlyAvoid execs_noStore execs_avoidRegs blkSplit loopParts detSeqEx detLiftEx detMonoEx
   detParamWit detVacEx writesReg isStore NoStore AvoidRegs)
open Computational.Proofs.WordRAM.Compile.Templates.AutoTemplatesIte
  (iteArms iteTrue iteFalse iteTrueNil)

/-! ## 1. Stream-builder code blocks -/

/-- Open fresh output stream at `hp + 1` with `mem[hp] = 0`, `xP = 0` (14 instructions). -/
@[expose] def openOut (w : Nat) : List (RAMInstr numRegs) :=
  [.const u3 0] ++ setupCode w

/-- Pointer-walk step `.fst`: `u1 := mem[u1]` (1 instruction). -/
@[expose] def step0 : List (RAMInstr numRegs) :=
  [.load u1 u1]

/-- Pointer-walk step `.snd`: `u1 := mem[u1 + 1]` (3 instructions). -/
@[expose] def step1 : List (RAMInstr numRegs) :=
  [.const u5 1, .bin .add u1 u1 u5, .load u1 u1]

/-- Load low 32 bits of scalar blob `u1` into `xA` (7 instructions). -/
@[expose] def maskLoad32 : List (RAMInstr numRegs) :=
  [.const u5 1, .bin .add u1 u1 u5, .load xA u1,
   .const u3 32, .bin .shiftLeft u3 u5 u3, .bin .sub u3 u3 u5, .bin .and xA xA u3]

/-- Load byte-length `(mem[u1] - 1) / 9` of byte-list blob `u1` into `xA` (5 instructions). -/
@[expose] def lenBlob : List (RAMInstr numRegs) :=
  [.load u2 u1, .const u4 1, .bin .sub u2 u2 u4, .const u5 9, .bin .div xA u2 u5]

/-- Prepare framed 9-bit byte `1 + 2 * b.toNat` in `u3` using constants `< 64` (8 instructions). -/
@[expose] def emit1Pre (b : BitVec 8) : List (RAMInstr numRegs) :=
  [.const u3 (b.toNat % 64), .const u5 (b.toNat / 64), .const u4 6,
   .bin .shiftLeft u5 u5 u4, .bin .add u3 u3 u5,
   .bin .add u3 u3 u3, .const u5 1, .bin .add u3 u3 u5]

/-- Append one literal byte `b` (24 instructions, 0 wide bits at `64 ≤ w ≤ N`). -/
@[expose] def emit1 (b : BitVec 8) : List (RAMInstr numRegs) :=
  emit1Pre b ++ wrCode ++ [.const u5 9, .bin .add xP xP u5]

@[expose] def emit2 (b1 b2 : BitVec 8) : List (RAMInstr numRegs) := emit1 b1 ++ emit1 b2
@[expose] def emit3 (b1 b2 b3 : BitVec 8) : List (RAMInstr numRegs) := emit1 b1 ++ emit2 b2 b3
@[expose] def emit4 (b1 b2 b3 b4 : BitVec 8) : List (RAMInstr numRegs) :=
  emit2 b1 b2 ++ emit2 b3 b4

/-- Varint frame computation from `xA`: `u3 := 2 * vbyte xA 0 + 1`, `xA := xA / 128` (11 instrs). -/
@[expose] def varCalc : List (RAMInstr numRegs) :=
  [.const u1 64, .bin .add u1 u1 u1,
   .bin .mod u3 xA u1, .bin .div xA xA u1,
   .const u5 1, .bin .sub u2 u5 xA, .bin .sub u2 u5 u2,
   .bin .mul u2 u2 u1, .bin .add u3 u3 u2,
   .bin .add u3 u3 u3, .bin .add u3 u3 u5]

/-- Varint cursor advance (3 instructions). -/
@[expose] def varAdv : List (RAMInstr numRegs) :=
  [.const u5 9, .bin .add xP xP u5, .copy xS xA]

/-- Varint loop body (28 instructions). -/
@[expose] def varBody : List (RAMInstr numRegs) := varCalc ++ wrCode ++ varAdv

/-- Varint loop (30 instructions): exit when `xS = xE` (`= 0`). -/
@[expose] def varLoop (oL : Nat) : List (RAMInstr numRegs) :=
  .branch (.eq xS xE) (oL + 28 + 2) :: (varBody ++ [.jump oL])

/-- Append LEB128 varint of `xA` (32 instructions, 0 wide bits at `64 ≤ w ≤ N`). -/
@[expose] def emitVar (oV : Nat) : List (RAMInstr numRegs) :=
  [.const xS 1, .const xE 0] ++ varLoop (oV + 2)

/-- Prepare full-blob copy from `u1` (6 instructions). -/
@[expose] def prepAll : List (RAMInstr numRegs) :=
  [.load u2 u1, .const u4 1, .bin .sub xE u2 u4, .const xS 0, .bin .add xA u1 u4, .const xF 0]

/-- Copy all bytes of blob `u1` (44 instructions). -/
@[expose] def copyAll (oC : Nat) : List (RAMInstr numRegs) :=
  prepAll ++ copyLoop (oC + 6)

/-- Prepare clamped copy of `min (k1 * k2) |src|` bytes from `u1` (14 instructions). -/
@[expose] def prepClamp (k1 k2 : Nat) : List (RAMInstr numRegs) :=
  [.load u2 u1, .const u4 1, .bin .sub u2 u2 u4,
   .const u5 9, .bin .div u3 u2 u5,
   .const xS k1, .const u2 k2, .bin .mul xS xS u2,
   .bin .sub u2 xS u3, .bin .sub xS xS u2,
   .bin .mul xE xS u5, .copy xF xE, .const xS 0, .bin .add xA u1 u4]

/-- Prepare zero-padding window `[xF, 9 * k1 * k2)` (6 instructions). -/
@[expose] def prepZero (k1 k2 : Nat) : List (RAMInstr numRegs) :=
  [.copy xS xF, .const xE k1, .const u2 k2, .bin .mul xE xE u2, .const u5 9, .bin .mul xE xE u5]

/-- Zero-byte append body (`1 + 2 * 0 = 1`, 18 instructions). -/
@[expose] def zeroBody : List (RAMInstr numRegs) :=
  [.const u3 1] ++ wrCode ++ stepCode

/-- Zero-padding loop (20 instructions): exit when `xS = xE`. -/
@[expose] def zeroLoop (oZ : Nat) : List (RAMInstr numRegs) :=
  .branch (.eq xS xE) (oZ + 18 + 2) :: (zeroBody ++ [.jump oZ])

/-- Copy `src.take (k1 * k2)` and pad with `0#8` to `k1 * k2` bytes (78 instructions). -/
@[expose] def copyPad (k1 k2 oC : Nat) : List (RAMInstr numRegs) :=
  prepClamp k1 k2 ++ copyLoop (oC + 14) ++ prepZero k1 k2 ++ zeroLoop (oC + 58)

/-- Clamp byte count to `C`, clear remainder bits `≥ P' % w`, write header `P' + 1` (17 instrs). -/
@[expose] def clampClear (C : Nat) : List (RAMInstr numRegs) :=
  [.const u5 9, .bin .div u3 xP u5, .const u2 C, .bin .sub u4 u2 u3, .bin .sub u2 u2 u4,
   .bin .mul xP u2 u5, .bin .div u1 xP xW, .bin .mod u2 xP xW, .bin .add u1 xD u1,
   .const u4 1, .bin .shiftLeft u3 u4 u2, .bin .sub u3 u3 u4,
   .load u5 u1, .bin .and u5 u5 u3, .store u1 u5,
   .bin .add u3 xP u4, .store regHp u3]

/-- Clamp stream to `C` bytes and close blob into `fp + dst` (27 instructions). -/
@[expose] def closeClamp (C dst : Nat) : List (RAMInstr numRegs) :=
  clampClear C ++ finCode dst

/-- Empty-output arm (`[]`, 9 instructions) when `inner` is empty. -/
@[expose] def emptyPreKey (dst : Nat) : List (RAMInstr numRegs) :=
  [.const u5 1, .store regHp u5, .bin .add xD regHp u5, .const u4 0, .store xD u4,
   .const u3 dst, .bin .add u3 regFp u3, .store u3 regHp, .bin .add regHp xD u5]

/-! ## 2. Pointer walks and the 9 `PreKeySignalMessage` segments -/

/-- Guard prologue (11 instructions): `u2 := mem[pInner]`, `u5 := 1`. -/
@[expose] def guardPre (dst : Nat) : List (RAMInstr numRegs) :=
  ldArg dst ++ step1 ++ step1 ++ [.load u2 u1, .const u5 1]

/-- Walk to `pOpkOpt` (`v.snd.fst.snd.snd.snd.fst`, 18 instructions) and set `u4 := 0`. -/
@[expose] def walkOpkOpt (dst : Nat) : List (RAMInstr numRegs) :=
  ldArg dst ++ step1 ++ step0 ++ step1 ++ step1 ++ step1 ++ step0 ++ [.const u4 0]

/-- `some opkId` arm (64 instructions): `0x08#8` + `varint opkId`. -/
@[expose] def someOpkArm (oS : Nat) : List (RAMInstr numRegs) :=
  (step0 ++ maskLoad32 ++ emit1 0x08#8) ++ emitVar (oS + 32)

/-- Segment 1 (`preKeyId?`, 84 instructions). -/
@[expose] def segOpk (dst o1 : Nat) : List (RAMInstr numRegs) :=
  walkOpkOpt dst ++ iteCode (.eq u1 u4) (someOpkArm (o1 + 19)) [] (o1 + 18)

/-- Walk to `pEk` (`v.snd.fst.snd.fst`, 11 instructions). -/
@[expose] def walkEk (dst : Nat) : List (RAMInstr numRegs) :=
  ldArg dst ++ step1 ++ step0 ++ step1 ++ step0

/-- Segment 2 (`baseKey`, 161 instructions): `[0x12, 0x21, 0x05]` + 32-byte `ekAPk`. -/
@[expose] def segEk (dst o2 : Nat) : List (RAMInstr numRegs) :=
  emit3 0x12#8 0x21#8 0x05#8 ++ walkEk dst ++ copyPad 32 1 (o2 + 83)

/-- Walk to `pIk` (`v.snd.fst.fst`, 8 instructions). -/
@[expose] def walkIk (dst : Nat) : List (RAMInstr numRegs) :=
  ldArg dst ++ step1 ++ step0 ++ step0

/-- Segment 3 (`identityKey`, 158 instructions): `[0x1a, 0x21, 0x05]` + 32-byte `ikAPk`. -/
@[expose] def segIk (dst o3 : Nat) : List (RAMInstr numRegs) :=
  emit3 0x1a#8 0x21#8 0x05#8 ++ walkIk dst ++ copyPad 32 1 (o3 + 80)

/-- Walk to `pInner` (`v.snd.snd`, 9 instructions). -/
@[expose] def walkInner (dst : Nat) : List (RAMInstr numRegs) :=
  ldArg dst ++ step1 ++ step1

/-- Segment 4 (`message`, 123 instructions): `0x22#8` + `varint |inner|` + `inner`. -/
@[expose] def segInner (dst o4 : Nat) : List (RAMInstr numRegs) :=
  emit1 0x22#8 ++ (walkInner dst ++ lenBlob) ++ emitVar (o4 + 38) ++
    walkInner dst ++ copyAll (o4 + 79)

/-- Load masked `regIdA` (`v.fst`, 11 instructions). -/
@[expose] def walkRegId (dst : Nat) : List (RAMInstr numRegs) :=
  ldArg dst ++ step0 ++ maskLoad32

/-- Segment 5 (`registrationId`, 67 instructions). -/
@[expose] def segRegId (dst o5 : Nat) : List (RAMInstr numRegs) :=
  emit1 0x28#8 ++ walkRegId dst ++ emitVar (o5 + 35)

/-- Load masked `spkId` (`v.snd.fst.snd.snd.fst`, 21 instructions). -/
@[expose] def walkSpk (dst : Nat) : List (RAMInstr numRegs) :=
  ldArg dst ++ step1 ++ step0 ++ step1 ++ step1 ++ step0 ++ maskLoad32

/-- Segment 6 (`signedPreKeyId`, 77 instructions). -/
@[expose] def segSpk (dst o6 : Nat) : List (RAMInstr numRegs) :=
  emit1 0x30#8 ++ walkSpk dst ++ emitVar (o6 + 45)

/-- Load masked `pqspkId` (`v.snd.fst.snd.snd.snd.snd.fst`, 27 instructions). -/
@[expose] def walkPqspk (dst : Nat) : List (RAMInstr numRegs) :=
  ldArg dst ++ step1 ++ step0 ++ step1 ++ step1 ++ step1 ++ step1 ++ step0 ++ maskLoad32

/-- Segment 7 (`kyberPreKeyId`, 83 instructions). -/
@[expose] def segPqspk (dst o7 : Nat) : List (RAMInstr numRegs) :=
  emit1 0x38#8 ++ walkPqspk dst ++ emitVar (o7 + 51)

/-- Walk to `pKemCt` (`v.snd.fst.snd.snd.snd.snd.snd`, 22 instructions). -/
@[expose] def walkKemCt (dst : Nat) : List (RAMInstr numRegs) :=
  ldArg dst ++ step1 ++ step0 ++ step1 ++ step1 ++ step1 ++ step1 ++ step1

/-- Segment 8 (`kyberCiphertext`, 196 instructions): `[0x42, 0xa1, 0x0c, 0x08]` + 1568-byte `kemCt`. -/
@[expose] def segKemCt (dst o8 : Nat) : List (RAMInstr numRegs) :=
  emit4 0x42#8 0xa1#8 0x0c#8 0x08#8 ++ walkKemCt dst ++ copyPad 49 32 (o8 + 118)

/-- Non-empty `inner` arm (1038 instructions). -/
@[expose] def nonEmptyPreKey (w C dst oN : Nat) : List (RAMInstr numRegs) :=
  openOut w ++
  emit2 3#8 0x44#8 ++
  segOpk dst (oN + 62) ++
  segEk dst (oN + 146) ++
  segIk dst (oN + 307) ++
  segInner dst (oN + 465) ++
  segRegId dst (oN + 588) ++
  segSpk dst (oN + 655) ++
  segPqspk dst (oN + 732) ++
  segKemCt dst (oN + 815) ++
  closeClamp C dst

/-- Complete `wrapPreKeyWire` finisher (1060 instructions). -/
@[expose] def wrapPreKeyFin (w C dst o : Nat) : List (RAMInstr numRegs) :=
  guardPre dst ++
    iteCode (.eq u2 u5) (nonEmptyPreKey w C dst (o + 12)) (emptyPreKey dst) (o + 11)

/-- Worst-case step bound on `n = inner.length` (`66000 + 38 n + 32 (n / 128)`). -/
@[expose] def wrapPreKeyExtra (n : Nat) : Nat :=
  38 * n + 32 * (n / 128) + 66000

@[simp] theorem openOut_length (w : Nat) : (openOut w).length = 14 := rfl
@[simp] theorem step0_length : step0.length = 1 := rfl
@[simp] theorem step1_length : step1.length = 3 := rfl
@[simp] theorem maskLoad32_length : maskLoad32.length = 7 := rfl
@[simp] theorem lenBlob_length : lenBlob.length = 5 := rfl
@[simp] theorem emit1Pre_length (b : BitVec 8) : (emit1Pre b).length = 8 := rfl
@[simp] theorem emit1_length (b : BitVec 8) : (emit1 b).length = 24 := rfl
@[simp] theorem emit2_length (b1 b2 : BitVec 8) : (emit2 b1 b2).length = 48 := by simp [emit2]
@[simp] theorem emit3_length (b1 b2 b3 : BitVec 8) : (emit3 b1 b2 b3).length = 72 := by simp [emit3]
@[simp] theorem emit4_length (b1 b2 b3 b4 : BitVec 8) : (emit4 b1 b2 b3 b4).length = 96 := by
  simp [emit4]
@[simp] theorem varCalc_length : varCalc.length = 11 := rfl
@[simp] theorem varAdv_length : varAdv.length = 3 := rfl
@[simp] theorem varBody_length : varBody.length = 28 := by simp [varBody]
@[simp] theorem varLoop_length (oL : Nat) : (varLoop oL).length = 30 := by simp [varLoop]
@[simp] theorem emitVar_length (oV : Nat) : (emitVar oV).length = 32 := by simp [emitVar]
@[simp] theorem prepAll_length : prepAll.length = 6 := rfl
@[simp] theorem copyAll_length (oC : Nat) : (copyAll oC).length = 44 := by simp [copyAll]
@[simp] theorem prepClamp_length (k1 k2 : Nat) : (prepClamp k1 k2).length = 14 := rfl
@[simp] theorem prepZero_length (k1 k2 : Nat) : (prepZero k1 k2).length = 6 := rfl
@[simp] theorem zeroBody_length : zeroBody.length = 18 := rfl
@[simp] theorem zeroLoop_length (oZ : Nat) : (zeroLoop oZ).length = 20 := rfl
@[simp] theorem copyPad_length (k1 k2 oC : Nat) : (copyPad k1 k2 oC).length = 78 := by simp [copyPad]
@[simp] theorem clampClear_length (C : Nat) : (clampClear C).length = 17 := rfl
@[simp] theorem closeClamp_length (C dst : Nat) : (closeClamp C dst).length = 27 := by
  simp [closeClamp]
@[simp] theorem emptyPreKey_length (dst : Nat) : (emptyPreKey dst).length = 9 := rfl
@[simp] theorem guardPre_length (dst : Nat) : (guardPre dst).length = 11 := rfl
@[simp] theorem walkOpkOpt_length (dst : Nat) : (walkOpkOpt dst).length = 18 := rfl
@[simp] theorem someOpkArm_length (oS : Nat) : (someOpkArm oS).length = 64 := by simp [someOpkArm]
@[simp] theorem segOpk_length (dst o1 : Nat) : (segOpk dst o1).length = 84 := by
  simp [segOpk, iteCode]
@[simp] theorem walkEk_length (dst : Nat) : (walkEk dst).length = 11 := rfl
@[simp] theorem segEk_length (dst o2 : Nat) : (segEk dst o2).length = 161 := by simp [segEk]
@[simp] theorem walkIk_length (dst : Nat) : (walkIk dst).length = 8 := rfl
@[simp] theorem segIk_length (dst o3 : Nat) : (segIk dst o3).length = 158 := by simp [segIk]
@[simp] theorem walkInner_length (dst : Nat) : (walkInner dst).length = 9 := rfl
@[simp] theorem segInner_length (dst o4 : Nat) : (segInner dst o4).length = 123 := by simp [segInner]
@[simp] theorem walkRegId_length (dst : Nat) : (walkRegId dst).length = 11 := rfl
@[simp] theorem segRegId_length (dst o5 : Nat) : (segRegId dst o5).length = 67 := by simp [segRegId]
@[simp] theorem walkSpk_length (dst : Nat) : (walkSpk dst).length = 21 := rfl
@[simp] theorem segSpk_length (dst o6 : Nat) : (segSpk dst o6).length = 77 := by simp [segSpk]
@[simp] theorem walkPqspk_length (dst : Nat) : (walkPqspk dst).length = 27 := rfl
@[simp] theorem segPqspk_length (dst o7 : Nat) : (segPqspk dst o7).length = 83 := by simp [segPqspk]
@[simp] theorem walkKemCt_length (dst : Nat) : (walkKemCt dst).length = 22 := rfl
@[simp] theorem segKemCt_length (dst o8 : Nat) : (segKemCt dst o8).length = 196 := by simp [segKemCt]
@[simp] theorem nonEmptyPreKey_length (w C dst oN : Nat) :
    (nonEmptyPreKey w C dst oN).length = 1038 := by simp [nonEmptyPreKey]
@[simp] theorem wrapPreKeyFin_length (w C dst o : Nat) :
    (wrapPreKeyFin w C dst o).length = 1060 := by simp [wrapPreKeyFin, iteCode]

/-! ## 3. Stream-builder proofs -/

section Combinators

variable {ι : Type} {spec : OracleSpec ι} [BitCodec spec.Domain]
  [BitCodec (Σ q : spec.Domain, spec.Range q)] {w : Nat} {M : RAMMacros}
  {p : RAMProgram numRegs}

/-- Active output-stream state at `hp + 1` holding `fl bs` (`xP = 9 |bs|`, `mem[hp] = 0`). -/
@[expose] def OutSt (w fp hp : Nat) (m0 : Nat → Nat) (q0 : Nat) (bs : List (BitVec 8))
    (c : RAMCfg numRegs) : Prop :=
  SegSt w fp hp 0 m0 q0 (fun i => (fl bs).getD i false) (9 * bs.length) c

theorem outSt_goto {fp hp : Nat} {m0 : Nat → Nat} {q0 : Nat} {bs : List (BitVec 8)}
    (c : RAMCfg numRegs) (pc' : Nat) (h : OutSt w fp hp m0 q0 bs c) :
    OutSt w fp hp m0 q0 bs (goto c pc') := by
  simpa [OutSt, SegSt] using h

theorem segSt_congr {fp hp L : Nat} {m0 : Nat → Nat} {q0 : Nat} {c1 c2 : Nat → Bool} {P : Nat}
    {c : RAMCfg numRegs} (h : SegSt w fp hp L m0 q0 c1 P c) (heq : ∀ i, i < P → c1 i = c2 i) :
    SegSt w fp hp L m0 q0 c2 P c := by
  obtain ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12⟩ := h
  exact ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, fun i hi => by rw [h11 i hi, heq i hi], h12⟩

private abbrev outCoreRegs : List (Fin numRegs) := [regFp, regHp, xW, xMask, xB, xD, xP]

private theorem outSt_regOnly {code : List (RAMInstr numRegs)} {fp hp : Nat} {m0 : Nat → Nat}
    {q0 : Nat} {bs : List (BitVec 8)} {c : RAMCfg numRegs}
    (h : OutSt w fp hp m0 q0 bs c) (hR : RegOnlyAvoid outCoreRegs code = true) :
    OutSt w fp hp m0 q0 bs (execs code c) := by
  have hm := execs_noStore code c (Bool.and_eq_true _ _ |>.mp hR).1
  have hr := execs_avoidRegs outCoreRegs code c (Bool.and_eq_true _ _ |>.mp hR).2
  exact ⟨(execs_queries code c).trans h.1, (hr regFp (by decide)).trans h.2.1,
    (hr regHp (by decide)).trans h.2.2.1, (hr xW (by decide)).trans h.2.2.2.1,
    (hr xMask (by decide)).trans h.2.2.2.2.1, (hr xB (by decide)).trans h.2.2.2.2.2.1,
    (hr xD (by decide)).trans h.2.2.2.2.2.2.1, (hr xP (by decide)).trans h.2.2.2.2.2.2.2.1,
    hm.symm ▸ h.2.2.2.2.2.2.2.2.1, hm.symm ▸ h.2.2.2.2.2.2.2.2.2.1,
    hm.symm ▸ h.2.2.2.2.2.2.2.2.2.2.1, hm.symm ▸ h.2.2.2.2.2.2.2.2.2.2.2⟩

theorem openOut_det (o : Nat) (hb : BlockAt p o (openOut w))
    (fp hp : Nat) (m0 : Nat → Nat) (q0 f0 : Nat) (hw : 64 ≤ w) (hfh : Fits w (hp + 1)) :
    ∃ g, DetB (spec := spec) w M p o 14 (ProPre fp hp m0 q0 f0) g
      (fun _ c' => OutSt w fp hp m0 q0 [] c') 14 :=
  detParamWit (fun c => (c.data.regs xA, c.data.regs xS, c.data.regs xE)) fun ⟨rA, rS, rE⟩ _ => by
    have h1 : ∃ g, DetB (spec := spec) w M p o 1
        (fun c => ProPre fp hp m0 q0 f0 c ∧ (c.data.regs xA, c.data.regs xS, c.data.regs xE) = (rA, rS, rE)) g
        (fun _ c' => c'.queries = q0 ∧ c'.data.regs regFp = fp ∧ c'.data.regs regHp = hp ∧
          c'.data.mem = m0 ∧ c'.data.regs u3 = 0 ∧ c'.data.regs xA = rA ∧ c'.data.regs xS = rS ∧
          c'.data.regs xE = rE ∧ c'.data.regs xF = f0) 1 :=
      ⟨_, (det_straight (spec := spec) (w := w) (M := M) (p := p) [.const u3 0] o hb.left).mono'
        (fun _ _ => ⟨fits_64 hw (by decide), trivial⟩)
        (fun _ _ ⟨⟨hq, hF, hH, hm, hFf⟩, hR⟩ _ => by
          rcases Prod.mk.inj hR with ⟨hA, hSE⟩; rcases Prod.mk.inj hSE with ⟨hS, hE⟩
          refine ⟨hq, ?_, ?_, hm, rfl, ?_, ?_, ?_, ?_⟩ <;> det_simp [hF, hH, hA, hS, hE, hFf]) le_rfl⟩
    have h2 : ∃ g, DetB (spec := spec) w M p (o + 1) 13
        (fun c => c.queries = q0 ∧ c.data.regs regFp = fp ∧ c.data.regs regHp = hp ∧
          c.data.mem = m0 ∧ c.data.regs u3 = 0 ∧ c.data.regs xA = rA ∧ c.data.regs xS = rS ∧
          c.data.regs xE = rE ∧ c.data.regs xF = f0) g
        (fun _ c' => OutSt w fp hp m0 q0 [] c') 13 :=
      ⟨_, (setup_det (spec := spec) (M := M) (o + 1) hb.right fp hp 0 rA rS rE f0 m0 q0
        (fun i => (fl ([] : List (BitVec 8))).getD i false) (by omega) hfh).mono'
        (fun _ h => h) (fun _ _ _ h => h.1) le_rfl⟩
    exact detSeqEx h1 h2 rfl rfl le_rfl

/-! ### Pointer-walk combinators -/

theorem ldSlot1_det (dst o : Nat) (hb : BlockAt p o (ldArg dst))
    (fp hp : Nat) (m0 : Nat → Nat) (q0 : Nat) (bs : List (BitVec 8))
    (hd1 : fp + (dst + 1) < hp) (hfp : Fits w hp) :
    DetB (spec := spec) w M p o 3 (OutSt w fp hp m0 q0 bs) (execs (ldArg dst))
      (fun _ c' => OutSt w fp hp m0 q0 bs c' ∧ c'.data.regs u1 = m0 (fp + (dst + 1))) 3 :=
  (det_straight (spec := spec) (w := w) (M := M) (p := p) (ldArg dst) o hb).mono'
    (fun _ hc => by det_simp [ldArg, hc.2.1]; exact ⟨fits_mono hfp (by omega), fits_mono hfp (by omega)⟩)
    (fun _ _ hc _ => ⟨outSt_regOnly hc (by simp only [ldArg, RegOnlyAvoid, NoStore, AvoidRegs, isStore, writesReg]; decide),
      by det_simp [ldArg, hc.2.1, hc.2.2.2.2.2.2.2.2.1 _ hd1]⟩) le_rfl

theorem step0_det (o : Nat) (hb : BlockAt p o step0)
    (fp hp ptr : Nat) (m0 : Nat → Nat) (q0 : Nat) (bs : List (BitVec 8)) (hptr : ptr < hp) :
    DetB (spec := spec) w M p o 1
      (fun c => OutSt w fp hp m0 q0 bs c ∧ c.data.regs u1 = ptr) (execs step0)
      (fun _ c' => OutSt w fp hp m0 q0 bs c' ∧ c'.data.regs u1 = m0 ptr) 1 :=
  (det_straight (spec := spec) (w := w) (M := M) (p := p) step0 o hb).mono'
    (fun _ _ => ⟨trivial, trivial⟩)
    (fun _ _ ⟨hc, hu1⟩ _ => ⟨outSt_regOnly hc (by decide), by det_simp [step0, hu1, hc.2.2.2.2.2.2.2.2.1 _ hptr]⟩) le_rfl

theorem step1_det (o : Nat) (hb : BlockAt p o step1)
    (fp hp ptr : Nat) (m0 : Nat → Nat) (q0 : Nat) (bs : List (BitVec 8))
    (hw : 64 ≤ w) (hptr : ptr + 1 < hp) (hfp : Fits w hp) :
    DetB (spec := spec) w M p o 3
      (fun c => OutSt w fp hp m0 q0 bs c ∧ c.data.regs u1 = ptr) (execs step1)
      (fun _ c' => OutSt w fp hp m0 q0 bs c' ∧ c'.data.regs u1 = m0 (ptr + 1)) 3 :=
  (det_straight (spec := spec) (w := w) (M := M) (p := p) step1 o hb).mono'
    (fun _ ⟨_, hu1⟩ => by det_simp [step1, hu1]; exact ⟨fits_64 hw (by decide), fits_mono hfp (by omega)⟩)
    (fun _ _ ⟨hc, hu1⟩ _ => ⟨outSt_regOnly hc (by decide), by det_simp [step1, hu1, hc.2.2.2.2.2.2.2.2.1 _ hptr]⟩) le_rfl

theorem walk_step0 {o l t : Nat} {Pre : RAMCfg numRegs → Prop} {g : RAMCfg numRegs → RAMCfg numRegs}
    {fp hp ptr : Nat} {m0 : Nat → Nat} {q0 : Nat} {bs : List (BitVec 8)}
    (h1 : DetB (spec := spec) w M p o l Pre g
      (fun _ c' => OutSt w fp hp m0 q0 bs c' ∧ c'.data.regs u1 = ptr) t)
    (hb : BlockAt p (o + l) step0) (hptr : ptr < hp) :
    DetB (spec := spec) w M p o (l + 1) Pre (fun c => execs step0 (g c))
      (fun _ c' => OutSt w fp hp m0 q0 bs c' ∧ c'.data.regs u1 = m0 ptr) (t + 1) :=
  (det_seq h1 (step0_det (o + l) hb fp hp ptr m0 q0 bs hptr) (fun _ _ _ hq => hq)).mono'
    (fun _ h => h) (fun _ _ _ hq => hq.2) le_rfl

theorem walk_step1 {o l t : Nat} {Pre : RAMCfg numRegs → Prop} {g : RAMCfg numRegs → RAMCfg numRegs}
    {fp hp ptr : Nat} {m0 : Nat → Nat} {q0 : Nat} {bs : List (BitVec 8)}
    (h1 : DetB (spec := spec) w M p o l Pre g
      (fun _ c' => OutSt w fp hp m0 q0 bs c' ∧ c'.data.regs u1 = ptr) t)
    (hb : BlockAt p (o + l) step1) (hw : 64 ≤ w) (hptr : ptr + 1 < hp) (hfp : Fits w hp) :
    DetB (spec := spec) w M p o (l + 3) Pre (fun c => execs step1 (g c))
      (fun _ c' => OutSt w fp hp m0 q0 bs c' ∧ c'.data.regs u1 = m0 (ptr + 1)) (t + 3) :=
  (det_seq h1 (step1_det (o + l) hb fp hp ptr m0 q0 bs hw hptr hfp) (fun _ _ _ hq => hq)).mono'
    (fun _ h => h) (fun _ _ _ hq => hq.2) le_rfl

theorem maskLoad32_det (o : Nat) (hb : BlockAt p o maskLoad32)
    (fp hp ptr n : Nat) (m0 : Nat → Nat) (q0 : Nat) (bs : List (BitVec 8))
    (hw : 64 ≤ w) (hptr : ptr + 1 < hp) (hn : n = m0 (ptr + 1) % 2 ^ 32) (hfp : Fits w hp) :
    DetB (spec := spec) w M p o 7
      (fun c => OutSt w fp hp m0 q0 bs c ∧ c.data.regs u1 = ptr) (execs maskLoad32)
      (fun _ c' => OutSt w fp hp m0 q0 bs c' ∧ c'.data.regs xA = n) 7 := by
  have hm32 : m0 (ptr + 1) &&& (2 ^ 32 - 1) = n := by rw [and_two_pow_sub_one, hn]
  have hn_lt : n < 2 ^ 32 := by rw [hn]; exact Nat.mod_lt _ (by decide)
  exact (det_straight (spec := spec) (w := w) (M := M) (p := p) maskLoad32 o hb).mono'
    (fun _ ⟨hc, hu1⟩ => by
      det_simp [maskLoad32, hu1, hc.2.2.2.2.2.2.2.2.1 _ hptr, shl_32, hm32]
      exact ⟨fits_64 hw (by decide), fits_mono hfp (by omega), fits_64 hw (by decide),
        fits_64 hw (by decide), fits_64 hw (by decide), fits_64 hw (by omega)⟩)
    (fun _ _ ⟨hc, hu1⟩ _ => ⟨outSt_regOnly hc (by decide),
      by det_simp [maskLoad32, hu1, hc.2.2.2.2.2.2.2.2.1 _ hptr, shl_32, hm32]⟩) le_rfl

theorem lenBlob_det (o : Nat) (hb : BlockAt p o lenBlob)
    (fp hp ptr n : Nat) (m0 : Nat → Nat) (q0 : Nat) (bs : List (BitVec 8))
    (hw : 64 ≤ w) (hptr : ptr < hp) (hLv : m0 ptr = 9 * n + 1) (hfL : Fits w (9 * n + 1)) :
    DetB (spec := spec) w M p o 5
      (fun c => OutSt w fp hp m0 q0 bs c ∧ c.data.regs u1 = ptr) (execs lenBlob)
      (fun _ c' => OutSt w fp hp m0 q0 bs c' ∧ c'.data.regs xA = n) 5 := by
  have hdiv : (9 * n + 1 - 1) / 9 = n := by omega
  exact (det_straight (spec := spec) (w := w) (M := M) (p := p) lenBlob o hb).mono'
    (fun _ ⟨hc, hu1⟩ => by
      det_simp [lenBlob, hu1, (hc.2.2.2.2.2.2.2.2.1 _ hptr).trans hLv, hdiv]
      exact ⟨fits_64 hw (by decide), fits_mono hfL (by omega), fits_64 hw (by decide), fits_mono hfL (by omega)⟩)
    (fun _ _ ⟨hc, hu1⟩ _ => ⟨outSt_regOnly hc (by decide),
      by det_simp [lenBlob, hu1, (hc.2.2.2.2.2.2.2.2.1 _ hptr).trans hLv, hdiv]⟩) le_rfl

/-! ### Core 9-bit append helper (`wrCode` + `xP += 9`) -/

private theorem fl_append_singleton (bs : List (BitVec 8)) (b : BitVec 8) :
    fl (bs ++ [b]) = fl bs ++ (true :: BitCodec.encode b) := by
  rw [fl_append, fl_cons, fl_nil, List.append_nil]

private theorem byte_frame_getD (b : BitVec 8) (t : Nat) (ht : t < 9) :
    (1 + 2 * b.toNat).testBit t = (true :: BitCodec.encode b).getD t false := by
  have hc := cons_lit b [] t ht
  rw [encode_eq_fl, fl_cons, fl_nil, List.append_nil] at hc
  rwa [gD_app_l (by rw [List.length_cons, enc8_length]; exact ht)] at hc

/-- Append a single byte `b` when `u3` holds `1 + 2 * b.toNat`, preserving `xA, xS, xE` and
setting `u5 = 9`. -/
theorem wrStep9_det (o : Nat) (hb : BlockAt p o (wrCode ++ [.const u5 9, .bin .add xP xP u5]))
    (fp hp : Nat) (m0 : Nat → Nat) (q0 : Nat) (bs : List (BitVec 8)) (b : BitVec 8)
    (hw : 64 ≤ w) (hfP : Fits w (9 * (bs.length + 1)))
    (hfd : Fits w (hp + 1 + 9 * bs.length / w + 1)) :
    ∃ g, DetB (spec := spec) w M p o 16
      (fun c => OutSt w fp hp m0 q0 bs c ∧ c.data.regs u3 = 1 + 2 * b.toNat) g
      (fun c c' => OutSt w fp hp m0 q0 (bs ++ [b]) c' ∧
        c'.data.regs xA = c.data.regs xA ∧ c'.data.regs xS = c.data.regs xS ∧
        c'.data.regs xE = c.data.regs xE ∧ c'.data.regs u5 = 9) 16 := by
  have hw0 : 0 < w := by omega
  have hg : 1 + 2 * b.toNat < 2 ^ 9 := by have := b.isLt; omega
  refine AutoTemplatesCore.detParamEx' _ (fun c => (c.data.mem, c.data.regs xA, c.data.regs xS, c.data.regs xE))
    (fun v c => (OutSt w fp hp m0 q0 bs c ∧ c.data.regs u3 = 1 + 2 * b.toNat) ∧
      (c.data.mem, c.data.regs xA, c.data.regs xS, c.data.regs xE) = v)
    _ (fun _ h => ⟨h, rfl⟩) fun ⟨m, rA, rS, rE⟩ => ?_
  by_cases hne : ∃ c, (OutSt w fp hp m0 q0 bs c ∧ c.data.regs u3 = 1 + 2 * b.toNat) ∧
      (c.data.mem, c.data.regs xA, c.data.regs xS, c.data.regs xE) = (m, rA, rS, rE)
  swap
  · exact detVacEx fun c hc => hne ⟨c, hc⟩
  obtain ⟨c0, ⟨hc0, _⟩, hP0⟩ := hne
  rcases Prod.mk.inj hP0 with ⟨hm0, hR0⟩
  let Mid : RAMCfg numRegs → Prop := fun c' =>
    c'.queries = q0 ∧ c'.data.mem = memW w m (hp + 1) (9 * bs.length) (1 + 2 * b.toNat) ∧
    c'.data.regs regFp = fp ∧ c'.data.regs regHp = hp ∧ c'.data.regs xW = w ∧
    c'.data.regs xMask = 2 ^ w - 1 ∧ c'.data.regs xB = 511 ∧ c'.data.regs xD = hp + 1 ∧
    c'.data.regs xP = 9 * bs.length ∧ c'.data.regs xA = rA ∧ c'.data.regs xS = rS ∧ c'.data.regs xE = rE
  have hW := detLiftEx
    (Pre' := fun c => (OutSt w fp hp m0 q0 bs c ∧ c.data.regs u3 = 1 + 2 * b.toNat) ∧
      (c.data.mem, c.data.regs xA, c.data.regs xS, c.data.regs xE) = (m, rA, rS, rE))
    (Post := fun c' => Mid c')
    (wr_det (spec := spec) (M := M) o hb.left (hp + 1) (9 * bs.length) (1 + 2 * b.toNat)
      (by omega) hg hfd (fits_mono hfP (by omega)))
    (fun _ ⟨⟨hc, hu3⟩, _⟩ => ⟨hc.2.2.2.1, hc.2.2.2.2.2.2.1, hc.2.2.2.2.2.2.2.1, hu3, hc.2.2.2.2.2.2.2.2.2.2.2⟩)
    (fun _ _ ⟨⟨⟨hq0, hF, hH, hW', hMk, hB', hD', hP', _⟩, _⟩, hR⟩ ⟨hq, hmw, hkeep⟩ => by
      rcases Prod.mk.inj hR with ⟨hm, hR'⟩; rcases Prod.mk.inj hR' with ⟨hA', hSE⟩; rcases Prod.mk.inj hSE with ⟨hS', hE'⟩
      exact ⟨hq.trans hq0, hmw.trans (by rw [hm]), (hkeep regFp (by decide)).trans hF,
        (hkeep regHp (by decide)).trans hH, (hkeep xW (by decide)).trans hW',
        (hkeep xMask (by decide)).trans hMk, (hkeep xB (by decide)).trans hB',
        (hkeep xD (by decide)).trans hD', (hkeep xP (by decide)).trans hP',
        (hkeep xA (by decide)).trans hA', (hkeep xS (by decide)).trans hS', (hkeep xE (by decide)).trans hE'⟩)
  have hA : ∃ g, DetB (spec := spec) w M p (o + 14) 2 Mid g
      (fun _ c' => OutSt w fp hp m0 q0 (bs ++ [b]) c' ∧
        c'.data.regs xA = rA ∧ c'.data.regs xS = rS ∧ c'.data.regs xE = rE ∧ c'.data.regs u5 = 9) 2 :=
    ⟨_, (det_straight (spec := spec) (w := w) (M := M) (p := p) [.const u5 9, .bin .add xP xP u5] (o + 14) hb.right).mono'
      (fun _ ⟨_, _, _, _, _, _, _, _, hP', _⟩ => by det_simp [hP']; exact ⟨fits_64 hw (by decide), fits_mono hfP (by omega)⟩)
      (fun c' _ ⟨hq, hm', hF, hH, hW', hMk, hB', hD', hP', hA', hS', hE'⟩ _ => by
        obtain ⟨_, _, _, _, _, _, _, _, hlow0, hhd0, hcp0, hinv0⟩ := hc0
        rw [hm0] at hlow0 hhd0 hcp0 hinv0
        have hzd := Nat.zero_le (9 * bs.length / w)
        have hmemA : (execs [.const u5 9, .bin .add xP xP u5] c').data.mem = c'.data.mem := by det_simp []
        refine ⟨?_, by det_simp [hA'], by det_simp [hS'], by det_simp [hE'], by det_simp []⟩
        show SegSt w fp hp 0 m0 q0 (fun i => (fl (bs ++ [b])).getD i false) (9 * (bs ++ [b]).length) _
        rw [List.length_append, List.length_singleton]
        refine ⟨hq, by det_simp [hF], by det_simp [hH], by det_simp [hW'], by det_simp [hMk],
          by det_simp [hB'], by det_simp [hD'], by det_simp [hP']; omega,
          fun x hx => by rw [hmemA, hm', memW_other (w := w) m (hp + 1) (9 * bs.length) _ x (by omega) (by omega)]; exact hlow0 x hx,
          by rw [hmemA, hm', memW_other (w := w) m (hp + 1) (9 * bs.length) _ hp (by omega) (by omega)]; exact hhd0,
          fun i hi => by
            dsimp only; rw [hmemA, hm', fl_append_singleton]
            by_cases hiP : i < 9 * bs.length
            · rw [sb_memW_lt hw0 _ _ _ _ _ hiP, gD_app_l (by rw [fl_length]; exact hiP)]; exact hcp0 i hiP
            · obtain ⟨t, rfl⟩ : ∃ t, i = 9 * bs.length + t := ⟨i - 9 * bs.length, by omega⟩
              rw [sb_memW_field hw0 _ _ _ _ _ (by omega) hinv0, gD_app_r (by rw [fl_length]; omega), fl_length,
                show 9 * bs.length + t - 9 * bs.length = t by omega]; exact byte_frame_getD b t (by omega),
          by rw [hmemA, hm', show 9 * (bs.length + 1) = 9 * bs.length + 9 by omega]
             exact memW_inv hw0 m (hp + 1) (9 * bs.length) (1 + 2 * b.toNat) 9 (by omega) hg hinv0⟩) le_rfl⟩
  obtain ⟨gS, hS⟩ := detSeqEx hW hA rfl rfl le_rfl
  exact ⟨gS, hS.mono' (fun _ h => h) (fun _ _ ⟨_, hR⟩ ⟨ho, h1, h2, h3, h5⟩ => by
    rcases Prod.mk.inj hR with ⟨_, hR'⟩; rcases Prod.mk.inj hR' with ⟨hA0, hSE⟩; rcases Prod.mk.inj hSE with ⟨hS0, hE0⟩
    exact ⟨ho, h1.trans hA0.symm, h2.trans hS0.symm, h3.trans hE0.symm, h5⟩) le_rfl⟩

/-! ### `emit1`..`emit4` -/

theorem emit1_det (b : BitVec 8) (o : Nat) (hb : BlockAt p o (emit1 b))
    (fp hp : Nat) (m0 : Nat → Nat) (q0 : Nat) (bs : List (BitVec 8))
    (hw : 64 ≤ w) (hfP : Fits w (9 * (bs.length + 1)))
    (hfd : Fits w (hp + 1 + 9 * bs.length / w + 1)) :
    ∃ g, DetB (spec := spec) w M p o 24 (OutSt w fp hp m0 q0 bs) g
      (fun c c' => OutSt w fp hp m0 q0 (bs ++ [b]) c' ∧ c'.data.regs xA = c.data.regs xA) 24 := by
  obtain ⟨hb1, hb2⟩ := blkSplit (oB := o + 8) (by simpa [emit1, List.append_assoc] using hb :
    BlockAt p o (emit1Pre b ++ (wrCode ++ [.const u5 9, .bin .add xP xP u5]))) rfl
  have hb_eq : (b.toNat % 64 + ((b.toNat / 64) <<< 6)) +
      (b.toNat % 64 + ((b.toNat / 64) <<< 6)) + 1 = 1 + 2 * b.toNat := by
    rw [Nat.shiftLeft_eq]; have : 2 ^ 6 = 64 := rfl; omega
  have h1 : DetB (spec := spec) w M p o 8 (OutSt w fp hp m0 q0 bs) (execs (emit1Pre b))
      (fun c c' => (OutSt w fp hp m0 q0 bs c' ∧ c'.data.regs u3 = 1 + 2 * b.toNat) ∧
        c'.data.regs xA = c.data.regs xA) 8 :=
    (det_straight (spec := spec) (w := w) (M := M) (p := p) (emit1Pre b) o hb1).mono'
      (fun _ _ => by
        have hblt := b.isLt; det_simp [emit1Pre]; rw [Nat.shiftLeft_eq]
        exact ⟨fits_64 hw (by omega), fits_64 hw (by omega), fits_64 hw (by decide), fits_64 hw (by omega),
          fits_64 hw (by omega), fits_64 hw (by omega), fits_64 hw (by decide), fits_64 hw (by omega)⟩)
      (fun _ _ hc _ => ⟨⟨outSt_regOnly hc (by simp only [emit1Pre, RegOnlyAvoid, NoStore, AvoidRegs, isStore, writesReg]; decide),
        by det_simp [emit1Pre, hb_eq]⟩, by det_simp [emit1Pre]⟩) le_rfl
  obtain ⟨g2, h2⟩ := wrStep9_det (spec := spec) (o + 8) hb2 fp hp m0 q0 bs b hw hfP hfd
  exact ⟨_, (det_seq h1 h2 (fun _ _ _ hq => hq.1)).mono' (fun _ h => h)
    (fun _ _ _ hq => ⟨hq.2.1, hq.2.2.1.trans hq.1.2⟩) le_rfl⟩

private theorem emit1_det' (b : BitVec 8) (o : Nat) (hb : BlockAt p o (emit1 b))
    (fp hp : Nat) (m0 : Nat → Nat) (q0 : Nat) (bs : List (BitVec 8))
    (hw : 64 ≤ w) (hfP : Fits w (9 * (bs.length + 1)))
    (hfd : Fits w (hp + 1 + 9 * bs.length / w + 1)) :
    ∃ g, DetB (spec := spec) w M p o 24 (OutSt w fp hp m0 q0 bs) g
      (fun _ c' => OutSt w fp hp m0 q0 (bs ++ [b]) c') 24 :=
  let ⟨g, h⟩ := emit1_det (spec := spec) (M := M) b o hb fp hp m0 q0 bs hw hfP hfd
  ⟨g, h.mono' (fun _ h => h) (fun _ _ _ h => h.1) le_rfl⟩

theorem emit2_det (b1 b2 : BitVec 8) (o : Nat) (hb : BlockAt p o (emit2 b1 b2))
    (fp hp : Nat) (m0 : Nat → Nat) (q0 : Nat) (bs : List (BitVec 8))
    (hw : 64 ≤ w) (hfP : Fits w (9 * (bs.length + 2)))
    (hfd : Fits w (hp + 1 + 9 * (bs.length + 1) / w + 1)) :
    ∃ g, DetB (spec := spec) w M p o 48 (OutSt w fp hp m0 q0 bs) g
      (fun _ c' => OutSt w fp hp m0 q0 (bs ++ [b1, b2]) c') 48 := by
  have hd0 : 9 * bs.length / w ≤ 9 * (bs.length + 1) / w := Nat.div_le_div_right (by omega)
  have h1 := emit1_det' (spec := spec) (M := M) b1 o hb.left fp hp m0 q0 bs hw
    (fits_mono hfP (by omega)) (fits_mono hfd (by omega))
  have h2 := detMonoEx (emit1_det' (spec := spec) (M := M) b2 (o + 24) hb.right fp hp m0 q0 (bs ++ [b1]) hw
    (by simp; exact fits_mono hfP (by omega)) (by simpa using hfd)) (fun _ h => h)
    (fun _ _ _ h => by simpa [List.append_assoc] using h) le_rfl
  exact detSeqEx h1 h2 rfl rfl le_rfl

theorem emit3_det (b1 b2 b3 : BitVec 8) (o : Nat) (hb : BlockAt p o (emit3 b1 b2 b3))
    (fp hp : Nat) (m0 : Nat → Nat) (q0 : Nat) (bs : List (BitVec 8))
    (hw : 64 ≤ w) (hfP : Fits w (9 * (bs.length + 3)))
    (hfd : Fits w (hp + 1 + 9 * (bs.length + 2) / w + 1)) :
    ∃ g, DetB (spec := spec) w M p o 72 (OutSt w fp hp m0 q0 bs) g
      (fun _ c' => OutSt w fp hp m0 q0 (bs ++ [b1, b2, b3]) c') 72 := by
  have hd0 : 9 * bs.length / w ≤ 9 * (bs.length + 2) / w := Nat.div_le_div_right (by omega)
  have h1 := emit1_det' (spec := spec) (M := M) b1 o hb.left fp hp m0 q0 bs hw
    (fits_mono hfP (by omega)) (fits_mono hfd (by omega))
  have h2 := detMonoEx (emit2_det (spec := spec) (M := M) b2 b3 (o + 24) hb.right fp hp m0 q0 (bs ++ [b1]) hw
    (by simp; exact fits_mono hfP (by omega)) (by simpa [Nat.add_assoc] using hfd))
    (fun _ h => h) (fun _ _ _ h => by simpa [List.append_assoc] using h) le_rfl
  exact detSeqEx h1 h2 rfl rfl le_rfl

theorem emit4_det (b1 b2 b3 b4 : BitVec 8) (o : Nat) (hb : BlockAt p o (emit4 b1 b2 b3 b4))
    (fp hp : Nat) (m0 : Nat → Nat) (q0 : Nat) (bs : List (BitVec 8))
    (hw : 64 ≤ w) (hfP : Fits w (9 * (bs.length + 4)))
    (hfd : Fits w (hp + 1 + 9 * (bs.length + 3) / w + 1)) :
    ∃ g, DetB (spec := spec) w M p o 96 (OutSt w fp hp m0 q0 bs) g
      (fun _ c' => OutSt w fp hp m0 q0 (bs ++ [b1, b2, b3, b4]) c') 96 := by
  have hd0 : 9 * (bs.length + 1) / w ≤ 9 * (bs.length + 3) / w := Nat.div_le_div_right (by omega)
  obtain ⟨hb1, hb2⟩ := blkSplit (oB := o + 48) hb (by simp)
  have h1 := emit2_det (spec := spec) (M := M) b1 b2 o hb1 fp hp m0 q0 bs hw
    (fits_mono hfP (by omega)) (fits_mono hfd (by omega))
  have h2 := detMonoEx (emit2_det (spec := spec) (M := M) b3 b4 (o + 48) hb2 fp hp m0 q0 (bs ++ [b1, b2]) hw
    (by simp; exact fits_mono hfP (by omega)) (by simpa [Nat.add_assoc] using hfd))
    (fun _ h => h) (fun _ _ _ h => by simpa [List.append_assoc] using h) le_rfl
  exact detSeqEx h1 h2 rfl rfl le_rfl

/-! ### `emitVar` (arbitrary-`ℕ` LEB128 varint appender) -/

@[expose] def VarEmitInv (w fp hp n : Nat) (m0 : Nat → Nat) (q0 : Nat) (bs vs : List (BitVec 8))
    (k : Nat) (c : RAMCfg numRegs) : Prop :=
  let N := vs.length
  k ≤ N ∧
  OutSt w fp hp m0 q0 (bs ++ vs.take (N - k)) c ∧
  c.data.regs xA = n / 128 ^ (N - k) ∧
  c.data.regs xE = 0 ∧
  (c.data.regs xS = 0 ↔ k = 0)

theorem varEmitInv_goto {fp hp n : Nat} {m0 : Nat → Nat} {q0 : Nat} {bs vs : List (BitVec 8)}
    {k : Nat} (c : RAMCfg numRegs) (pc' : Nat)
    (h : VarEmitInv w fp hp n m0 q0 bs vs k c) :
    VarEmitInv w fp hp n m0 q0 bs vs k (goto c pc') :=
  ⟨h.1, outSt_goto c pc' h.2.1, h.2.2.1, h.2.2.2.1, h.2.2.2.2⟩

theorem varBody_det (oB : Nat) (hb : BlockAt p oB varBody)
    (fp hp n : Nat) (m0 : Nat → Nat) (q0 : Nat) (bs vs : List (BitVec 8)) (k : Nat)
    (hw : 64 ≤ w) (hfn : Fits w n)
    (hv_bytes : ∀ j (hj : j < vs.length), (vs[j]'hj).toNat = vbyte n j)
    (hv_last : n / 128 ^ (vs.length - 1) < 128)
    (hv_cont : ∀ i, i + 1 < vs.length → 128 ≤ n / 128 ^ i)
    (hfP : Fits w (9 * (bs.length + vs.length)))
    (hfd : Fits w (hp + 1 + 9 * (bs.length + vs.length) / w + 1)) :
    ∃ fn, DetB (spec := spec) w M p oB 28 (VarEmitInv w fp hp n m0 q0 bs vs (k + 1)) fn
      (fun _ c' => VarEmitInv w fp hp n m0 q0 bs vs k c') 28 := by
  let N := vs.length
  by_cases hk : k < N
  swap
  · exact detVacEx fun _ hc => by have := hc.1; omega
  let d := N - (k + 1)
  have hd_lt : d < N := by omega
  have hd1 : d + 1 = N - k := by omega
  let b : BitVec 8 := vs[d]'hd_lt
  have hb_nat : b.toNat = vbyte n d := hv_bytes d hd_lt
  have hcur_len : (bs ++ vs.take d).length = bs.length + d := by
    rw [List.length_append, List.length_take, Nat.min_eq_left (by omega)]
  have htk_succ : bs ++ vs.take (N - k) = (bs ++ vs.take d) ++ [b] := by
    rw [← hd1, List.take_add_one, List.getElem?_eq_getElem hd_lt, Option.toList_some, List.append_assoc]
  obtain ⟨hb1, hb23⟩ := blkSplit (oB := oB + 11) (by simpa [varBody, varAdv, List.append_assoc] using hb :
    BlockAt p oB (varCalc ++ ((wrCode ++ [.const u5 9, .bin .add xP xP u5]) ++ [.copy xS xA]))) rfl
  obtain ⟨hb2, hb3⟩ := blkSplit (oB := oB + 27) hb23 rfl
  have hc1 : ∃ g, DetB (spec := spec) w M p oB 11 (VarEmitInv w fp hp n m0 q0 bs vs (k + 1)) g
      (fun _ c' => (OutSt w fp hp m0 q0 (bs ++ vs.take d) c' ∧ c'.data.regs u3 = 1 + 2 * b.toNat) ∧
        c'.data.regs xA = n / 128 ^ (d + 1) ∧ c'.data.regs xE = 0) 11 :=
    ⟨_, (det_straight (spec := spec) (w := w) (M := M) (p := p) varCalc oB hb1).mono'
      (fun _ hc => by
        have hA := hc.2.2.1; have hv_lt : vbyte n d < 256 := vbyte_lt n d
        have hdiv_fit : Fits w (n / 128 ^ d / (64 + 64)) :=
          fits_mono hfn (le_trans (Nat.div_le_self _ _) (Nat.div_le_self _ _))
        have hmod_lt : n / 128 ^ d % (64 + 64) < 128 := Nat.mod_lt _ (by decide)
        det_simp [varCalc, hA]
        exact ⟨fits_64 hw (by decide), fits_64 hw (by decide), fits_64 hw (by omega), hdiv_fit,
          fits_64 hw (by decide), fits_64 hw (by omega), fits_64 hw (by omega), fits_64 hw (by omega),
          fits_64 hw (by omega), fits_64 hw (by omega), fits_64 hw (by omega)⟩)
      (fun _ _ ⟨_, hout, hA, hE, _⟩ _ => by
        have hvb_eq : (n / 128 ^ d % (64 + 64) + (1 - (1 - n / 128 ^ d / (64 + 64))) * (64 + 64)) +
            (n / 128 ^ d % (64 + 64) + (1 - (1 - n / 128 ^ d / (64 + 64))) * (64 + 64)) + 1 = 1 + 2 * b.toNat := by
          rw [hb_nat, show 64 + 64 = 128 from rfl]; unfold vbyte; rw [div_pow_succ]; omega
        dsimp only [d, N] at hvb_eq
        exact ⟨⟨outSt_regOnly hout (by decide), by det_simp [varCalc, hA, hvb_eq]⟩,
          by det_simp [varCalc, hA]; rw [div_pow_succ], by det_simp [varCalc, hE]⟩) le_rfl⟩
  have hd_div : 9 * (bs ++ vs.take d).length / w ≤ 9 * (bs.length + vs.length) / w :=
    Nat.div_le_div_right (by rw [hcur_len]; dsimp only [N] at hd_lt; omega)
  have h2 := detLiftEx
    (Pre' := fun c => (OutSt w fp hp m0 q0 (bs ++ vs.take d) c ∧ c.data.regs u3 = 1 + 2 * b.toNat) ∧
      c.data.regs xA = n / 128 ^ (d + 1) ∧ c.data.regs xE = 0)
    (Post := fun c' => OutSt w fp hp m0 q0 ((bs ++ vs.take d) ++ [b]) c' ∧
      c'.data.regs xA = n / 128 ^ (d + 1) ∧ c'.data.regs xE = 0)
    (wrStep9_det (spec := spec) (M := M) (oB + 11) hb2 fp hp m0 q0 (bs ++ vs.take d) b hw
      (by rw [hcur_len]; exact fits_mono hfP (by dsimp only [N] at hd_lt; omega)) (fits_mono hfd (by omega))).choose_spec
    (fun _ h => h.1) (fun _ _ ⟨_, hA, hE⟩ ⟨ho, hA', _, hE', _⟩ => ⟨ho, hA'.trans hA, hE'.trans hE⟩)
  have hc3 : ∃ g, DetB (spec := spec) w M p (oB + 27) 1
      (fun c => OutSt w fp hp m0 q0 ((bs ++ vs.take d) ++ [b]) c ∧
        c.data.regs xA = n / 128 ^ (d + 1) ∧ c.data.regs xE = 0) g
      (fun _ c' => VarEmitInv w fp hp n m0 q0 bs vs k c') 1 :=
    ⟨_, (det_straight (spec := spec) (w := w) (M := M) (p := p) [.copy xS xA] (oB + 27) hb3).mono'
      (fun _ _ => ⟨trivial, trivial⟩)
      (fun _ _ ⟨hout, hA, hE⟩ _ => by
        have hzero_iff : n / 128 ^ (d + 1) = 0 ↔ k = 0 := by
          rcases Nat.eq_zero_or_pos k with rfl | hkpos
          · simp only [iff_true]; rw [div_pow_succ]; exact Nat.div_eq_of_lt hv_last
          · simp only [show k ≠ 0 by omega, iff_false]
            have := hv_cont d (by dsimp only [d, N] at *; omega); rw [div_pow_succ]; omega
        refine ⟨by omega, htk_succ.symm ▸ outSt_regOnly hout (by decide),
          by det_simp [hA]; dsimp only [N] at hd1; rw [hd1], by det_simp [hE], by det_simp [hA, hzero_iff]⟩) le_rfl⟩
  exact detSeqEx (detSeqEx hc1 h2 rfl rfl le_rfl) hc3 rfl rfl le_rfl

theorem emitVar_det (oV : Nat) (hb : BlockAt p oV (emitVar oV))
    (fp hp n : Nat) (m0 : Nat → Nat) (q0 : Nat) (bs vs : List (BitVec 8))
    (hw : 64 ≤ w) (hfn : Fits w n) (hN1 : 1 ≤ vs.length)
    (hv_bytes : ∀ j (hj : j < vs.length), (vs[j]'hj).toNat = vbyte n j)
    (hv_last : n / 128 ^ (vs.length - 1) < 128)
    (hv_cont : ∀ i, i + 1 < vs.length → 128 ≤ n / 128 ^ i)
    (hfP : Fits w (9 * (bs.length + vs.length)))
    (hfd : Fits w (hp + 1 + 9 * (bs.length + vs.length) / w + 1)) :
    ∃ g, DetB (spec := spec) w M p oV 32
      (fun c => OutSt w fp hp m0 q0 bs c ∧ c.data.regs xA = n) g
      (fun _ c' => OutSt w fp hp m0 q0 (bs ++ vs) c') (30 * vs.length + 3) := by
  have hInit : ∃ g, DetB (spec := spec) w M p oV 2
      (fun c => OutSt w fp hp m0 q0 bs c ∧ c.data.regs xA = n) g
      (fun _ c' => VarEmitInv w fp hp n m0 q0 bs vs vs.length c') 2 :=
    ⟨_, (det_straight (spec := spec) (w := w) (M := M) (p := p) [.const xS 1, .const xE 0] oV hb.left).mono'
      (fun _ _ => ⟨fits_64 hw (by decide), fits_64 hw (by decide), trivial⟩)
      (fun _ _ ⟨hout, hA⟩ _ => by
        simp only [VarEmitInv, Nat.sub_self, List.take_zero, List.append_nil, pow_zero, Nat.div_one]
        exact ⟨le_rfl, outSt_regOnly hout (by decide), by det_simp [hA], by det_simp [], by det_simp []; simp [show vs.length ≠ 0 by omega]⟩) le_rfl⟩
  obtain ⟨hbr, hbody, hj⟩ := loopParts 28 hb.right
  have hL := detMonoEx (t' := 30 * vs.length + 1) (det_loopK (spec := spec) (w := w) (M := M) (p := p) (fun _ => 28)
    (.eq xS xE) (VarEmitInv w fp hp n m0 q0 bs vs) (fun c => (9 * (bs.length + vs.length) - c.data.regs xP) / 9)
    hbr hj (fun _ c pc' h => varEmitInv_goto c pc' h)
    (fun _ _ hc => by simp [condHolds, hc.2.2.2.1, hc.2.2.2.2.2 rfl])
    (fun k _ _ hc => by have hS : _ ≠ 0 := fun h0 => by have := hc.2.2.2.2.1 h0; omega
                        simp [condHolds, hS, hc.2.2.2.1])
    (fun k c hc => by
      have hk := hc.1; have hP := hc.2.1.2.2.2.2.2.2.2.1
      rw [hP, List.length_append, List.length_take, Nat.min_eq_left (by omega)]; omega)
    (fun k => varBody_det (oV + 2 + 1) hbody fp hp n m0 q0 bs vs k hw hfn hv_bytes hv_last hv_cont hfP hfd) vs.length)
    (fun _ h => h) (fun _ _ _ hq => by simpa [Nat.sub_zero, List.take_length] using hq.2.1)
    (by rw [loopT_const])
  exact detSeqEx hInit hL rfl rfl (by omega)

/-! ### `copyAll` and `copyPad` -/

theorem copyAll_det (oC : Nat) (hb : BlockAt p oC (copyAll oC))
    (fp hp hb0 pSrc : Nat) (m0 : Nat → Nat) (q0 : Nat) (bs src : List (BitVec 8))
    (hw : 64 ≤ w) (hblob : BlobAt w m0 hb0 hp pSrc (BitCodec.encode src))
    (hfS : Fits w (9 * src.length + 1))
    (hfP : Fits w (9 * (bs.length + src.length)))
    (hfd : Fits w (hp + 1 + 9 * (bs.length + src.length) / w + 1)) :
    ∃ g, DetB (spec := spec) w M p oC 44
      (fun c => OutSt w fp hp m0 q0 bs c ∧ c.data.regs u1 = pSrc) g
      (fun _ c' => OutSt w fp hp m0 q0 (bs ++ src) c') (38 * src.length + 7) := by
  have hw0 : 0 < w := by omega
  obtain ⟨hLv, _, hsh⟩ := blob_facts hw0 hblob
  have hzS := Nat.zero_le (9 * src.length / w)
  have hfp : Fits w hp := fits_mono hfd (by have := Nat.zero_le (9 * (bs.length + src.length) / w); omega)
  have h1 : ∃ g, DetB (spec := spec) w M p oC 6
      (fun c => OutSt w fp hp m0 q0 bs c ∧ c.data.regs u1 = pSrc) g
      (fun _ c' => SegSt w fp hp 0 m0 q0 (fun i => (fl bs).getD i false) (9 * bs.length) c' ∧
        c'.data.regs xA = pSrc + 1 ∧ c'.data.regs xS = 0 ∧ c'.data.regs xE = 0 + 9 * src.length ∧ c'.data.regs xF = 0) 6 :=
    ⟨_, (det_straight (spec := spec) (w := w) (M := M) (p := p) prepAll oC hb.left).mono'
      (fun _ ⟨hc, hu1⟩ => by
        det_simp [prepAll, hu1, (hc.2.2.2.2.2.2.2.2.1 _ (by omega)).trans hLv]
        exact ⟨fits_64 hw (by decide), fits_mono hfS (by omega), fits_64 hw (by decide),
          fits_mono hfp (by omega), fits_64 hw (by decide)⟩)
      (fun _ _ ⟨hc, hu1⟩ _ => ⟨outSt_regOnly hc (by decide), by det_simp [prepAll, hu1], by det_simp [prepAll],
        by det_simp [prepAll, hu1, (hc.2.2.2.2.2.2.2.2.1 _ (by omega)).trans hLv]; omega, by det_simp [prepAll]⟩) le_rfl⟩
  have h2 := detMonoEx (seg_loop (spec := spec) (w := w) (M := M) (oC + 6) hb.right fp hp 0 m0 q0
    (fun i => (fl bs).getD i false) (9 * bs.length) (pSrc + 1) 0 src.length 0 (by omega)
    (by rw [Nat.zero_add]; exact fits_mono hfS (by omega)) (by rw [Nat.zero_add]; exact fits_mono hfp (by omega))
    (by rwa [show 9 * bs.length + 9 * src.length = 9 * (bs.length + src.length) by omega])
    (by rwa [show 9 * bs.length + 9 * src.length = 9 * (bs.length + src.length) by omega])
    (fun i hi => by have : i / w ≤ 9 * src.length / w := Nat.div_le_div_right (by omega); omega))
    (fun _ h => h) (fun _ _ _ ⟨hseg, _⟩ => by
      rw [show 9 * bs.length + 9 * src.length = 9 * (bs ++ src).length by rw [List.length_append]; omega] at hseg
      refine segSt_congr (c2 := fun i => (fl (bs ++ src)).getD i false) hseg fun i hi => ?_
      rw [List.length_append] at hi; rw [fl_append]; split
      · rw [gD_app_l (by rw [fl_length]; omega)]
      · rw [Nat.zero_add, sb_blob_fl hw0 hblob (i - 9 * bs.length) (by omega),
          gD_app_r (by rw [fl_length]; omega), fl_length]) le_rfl
  exact detSeqEx h1 h2 rfl rfl (by omega)

@[expose] def ZeroInv (w fp hp S0 pad : Nat) (m0 : Nat → Nat) (q0 : Nat) (bs0 : List (BitVec 8))
    (k : Nat) (c : RAMCfg numRegs) : Prop :=
  k ≤ pad ∧
  OutSt w fp hp m0 q0 (bs0 ++ List.replicate (pad - k) 0#8) c ∧
  c.data.regs xS = S0 + 9 * (pad - k) ∧
  c.data.regs xE = S0 + 9 * pad

theorem zeroInv_goto {fp hp S0 pad : Nat} {m0 : Nat → Nat} {q0 : Nat} {bs0 : List (BitVec 8)}
    {k : Nat} (c : RAMCfg numRegs) (pc' : Nat)
    (h : ZeroInv w fp hp S0 pad m0 q0 bs0 k c) :
    ZeroInv w fp hp S0 pad m0 q0 bs0 k (goto c pc') :=
  ⟨h.1, outSt_goto c pc' h.2.1, h.2.2.1, h.2.2.2⟩

theorem zeroLoop_det (oZ : Nat) (hb : BlockAt p oZ (zeroLoop oZ))
    (fp hp S0 pad : Nat) (m0 : Nat → Nat) (q0 : Nat) (bs0 : List (BitVec 8))
    (hw : 64 ≤ w) (hfE : Fits w (S0 + 9 * pad))
    (hfP : Fits w (9 * (bs0.length + pad)))
    (hfd : Fits w (hp + 1 + 9 * (bs0.length + pad) / w + 1)) :
    ∃ g, DetB (spec := spec) w M p oZ 20 (ZeroInv w fp hp S0 pad m0 q0 bs0 pad) g
      (fun _ c' => OutSt w fp hp m0 q0 (bs0 ++ List.replicate pad 0#8) c') (20 * pad + 1) := by
  obtain ⟨hbr, hbody, hj⟩ := loopParts 18 hb
  have hBody : ∀ k, ∃ fn, DetB (spec := spec) w M p (oZ + 1) 18
      (ZeroInv w fp hp S0 pad m0 q0 bs0 (k + 1)) fn (fun _ c' => ZeroInv w fp hp S0 pad m0 q0 bs0 k c') 18 := fun k => by
    by_cases hk : k < pad
    swap
    · exact detVacEx fun _ hc => by have := hc.1; omega
    let d := pad - (k + 1)
    have hd1 : d + 1 = pad - k := by omega
    have hcur_len : (bs0 ++ List.replicate d 0#8).length = bs0.length + d := by rw [List.length_append, List.length_replicate]
    have hrep_succ : bs0 ++ List.replicate (pad - k) 0#8 = (bs0 ++ List.replicate d 0#8) ++ [0#8] := by
      rw [← hd1, List.replicate_succ', List.append_assoc]
    obtain ⟨hb1, hb23⟩ := blkSplit (oB := oZ + 2) (by simpa [zeroBody, stepCode, List.append_assoc] using hbody :
      BlockAt p (oZ + 1) ([RAMInstr.const u3 1] ++ ((wrCode ++ [.const u5 9, .bin .add xP xP u5]) ++ [.bin .add xS xS u5]))) rfl
    obtain ⟨hb2, hb3⟩ := blkSplit (oB := oZ + 18) hb23 rfl
    have hc1 : ∃ g, DetB (spec := spec) w M p (oZ + 1) 1 (ZeroInv w fp hp S0 pad m0 q0 bs0 (k + 1)) g
        (fun _ c' => (OutSt w fp hp m0 q0 (bs0 ++ List.replicate d 0#8) c' ∧ c'.data.regs u3 = 1 + 2 * (0#8 : BitVec 8).toNat) ∧
          c'.data.regs xS = S0 + 9 * d ∧ c'.data.regs xE = S0 + 9 * pad) 1 :=
      ⟨_, (det_straight (spec := spec) (w := w) (M := M) (p := p) [.const u3 1] (oZ + 1) hb1).mono'
        (fun _ _ => ⟨fits_64 hw (by decide), trivial⟩)
        (fun _ _ ⟨_, hout, hS, hE⟩ _ => ⟨⟨outSt_regOnly hout (by decide), by det_simp []⟩, by det_simp [hS]; rfl, by det_simp [hE]⟩) le_rfl⟩
    have hd_div : 9 * (bs0 ++ List.replicate d 0#8).length / w ≤ 9 * (bs0.length + pad) / w :=
      Nat.div_le_div_right (by rw [hcur_len]; omega)
    have h2 := detLiftEx
      (Pre' := fun c => (OutSt w fp hp m0 q0 (bs0 ++ List.replicate d 0#8) c ∧ c.data.regs u3 = 1 + 2 * (0#8 : BitVec 8).toNat) ∧
        c.data.regs xS = S0 + 9 * d ∧ c.data.regs xE = S0 + 9 * pad)
      (Post := fun c' => OutSt w fp hp m0 q0 ((bs0 ++ List.replicate d 0#8) ++ [0#8]) c' ∧
        c'.data.regs xS = S0 + 9 * d ∧ c'.data.regs xE = S0 + 9 * pad ∧ c'.data.regs u5 = 9)
      (wrStep9_det (spec := spec) (M := M) (oZ + 2) hb2 fp hp m0 q0 (bs0 ++ List.replicate d 0#8) 0#8 hw
        (by rw [hcur_len]; exact fits_mono hfP (by omega)) (fits_mono hfd (by omega))).choose_spec
      (fun _ h => h.1) (fun _ _ ⟨_, hS, hE⟩ ⟨ho, _, hS', hE', hu5⟩ => ⟨ho, hS'.trans hS, hE'.trans hE, hu5⟩)
    have hc3 : ∃ g, DetB (spec := spec) w M p (oZ + 18) 1
        (fun c => OutSt w fp hp m0 q0 ((bs0 ++ List.replicate d 0#8) ++ [0#8]) c ∧
          c.data.regs xS = S0 + 9 * d ∧ c.data.regs xE = S0 + 9 * pad ∧ c.data.regs u5 = 9) g
        (fun _ c' => ZeroInv w fp hp S0 pad m0 q0 bs0 k c') 1 :=
      ⟨_, (det_straight (spec := spec) (w := w) (M := M) (p := p) [.bin .add xS xS u5] (oZ + 18) hb3).mono'
        (fun _ ⟨_, hS, _, hu5⟩ => by det_simp [hS, hu5]; exact fits_mono hfE (by omega))
        (fun _ _ ⟨hout, hS, hE, hu5⟩ _ => ⟨by omega, hrep_succ.symm ▸ outSt_regOnly hout (by decide),
          by det_simp [hS, hu5]; omega, by det_simp [hE]⟩) le_rfl⟩
    exact detSeqEx (detSeqEx hc1 h2 rfl rfl le_rfl) hc3 rfl rfl le_rfl
  exact detMonoEx (det_loopK (spec := spec) (w := w) (M := M) (p := p) (fun _ => 18)
    (.eq xS xE) (ZeroInv w fp hp S0 pad m0 q0 bs0) (fun c => (S0 + 9 * pad - c.data.regs xS) / 9)
    hbr hj (fun _ c pc' h => zeroInv_goto c pc' h)
    (fun _ _ hc => by simp [condHolds, hc.2.2.1, hc.2.2.2])
    (fun k c _ hc => by have hne : c.data.regs xS ≠ c.data.regs xE := by rw [hc.2.2.1, hc.2.2.2]; have := hc.1; omega
                        simp [condHolds, hne])
    (fun k c hc => by have := hc.1; rw [hc.2.2.1]; omega) hBody pad)
    (fun _ h => h) (fun _ _ _ hq => by simpa [Nat.sub_zero] using hq.2.1) (by rw [loopT_const])

theorem copyPad_det (k1 k2 oC : Nat) (hb : BlockAt p oC (copyPad k1 k2 oC))
    (fp hp hb0 pSrc : Nat) (m0 : Nat → Nat) (q0 : Nat) (bs src : List (BitVec 8))
    (hw : 64 ≤ w) (hk1 : k1 < 64) (hk2 : k2 < 64)
    (hblob : BlobAt w m0 hb0 hp pSrc (BitCodec.encode src))
    (hfS : Fits w (9 * src.length + 1))
    (hfP : Fits w (9 * (bs.length + k1 * k2)))
    (hfd : Fits w (hp + 1 + 9 * (bs.length + k1 * k2) / w + 1)) :
    let K := k1 * k2
    ∃ g, DetB (spec := spec) w M p oC 78
      (fun c => OutSt w fp hp m0 q0 bs c ∧ c.data.regs u1 = pSrc) g
      (fun _ c' => OutSt w fp hp m0 q0 (bs ++ (src.take K ++ List.replicate (K - src.length) 0#8))
        c') (38 * K + 22) := by
  intro K
  have hK_lt : 9 * (k1 * k2) < 2 ^ 64 := by have := Nat.mul_lt_mul'' hk1 hk2; omega
  have hw0 : 0 < w := by omega
  obtain ⟨hLv, _, hsh⟩ := blob_facts hw0 hblob
  have hzS := Nat.zero_le (9 * src.length / w)
  have hfp : Fits w hp := fits_mono hfd (by have := Nat.zero_le (9 * (bs.length + k1 * k2) / w); omega)
  let n₁ := K - (K - src.length)
  have hpad_eq : K - n₁ = K - src.length := by omega
  have htk_len : (src.take K).length = n₁ := by rw [List.length_take]; dsimp only [n₁]; omega
  have h1 : ∃ g, DetB (spec := spec) w M p oC 14
      (fun c => OutSt w fp hp m0 q0 bs c ∧ c.data.regs u1 = pSrc) g
      (fun _ c' => SegSt w fp hp 0 m0 q0 (fun i => (fl bs).getD i false) (9 * bs.length) c' ∧
        c'.data.regs xA = pSrc + 1 ∧ c'.data.regs xS = 0 ∧ c'.data.regs xE = 0 + 9 * n₁ ∧ c'.data.regs xF = 9 * n₁) 14 := by
    have hdiv9 : (9 * src.length + 1 - 1) / 9 = src.length := by omega
    exact ⟨_, (det_straight (spec := spec) (w := w) (M := M) (p := p) (prepClamp k1 k2) oC hb.left.left.left).mono'
      (fun _ ⟨hc, hu1⟩ => by
        det_simp [prepClamp, hu1, (hc.2.2.2.2.2.2.2.2.1 _ (by omega)).trans hLv, hdiv9]
        exact ⟨fits_64 hw (by decide), fits_mono hfS (by omega), fits_64 hw (by decide),
          fits_mono hfS (by omega), fits_64 hw (by omega), fits_64 hw (by omega), fits_64 hw (by omega),
          fits_64 hw (by omega), fits_64 hw (by omega), fits_64 hw (by omega), fits_64 hw (by decide), fits_mono hfp (by omega)⟩)
      (fun _ _ ⟨hc, hu1⟩ _ =>
        ⟨outSt_regOnly hc (by simp only [prepClamp, RegOnlyAvoid, NoStore, AvoidRegs, isStore, writesReg]; decide),
         by det_simp [prepClamp, hu1], by det_simp [prepClamp],
         by det_simp [prepClamp, hu1, (hc.2.2.2.2.2.2.2.2.1 _ (by omega)).trans hLv, hdiv9]; dsimp only [n₁, K]; omega,
         by det_simp [prepClamp, hu1, (hc.2.2.2.2.2.2.2.2.1 _ (by omega)).trans hLv, hdiv9]; dsimp only [n₁, K]; omega⟩) le_rfl⟩
  have hd_n1 : 9 * (bs.length + n₁) / w ≤ 9 * (bs.length + K) / w := Nat.div_le_div_right (by omega)
  have h2 := detMonoEx (Post' := fun c' => OutSt w fp hp m0 q0 (bs ++ src.take K) c' ∧ c'.data.regs xF = 9 * n₁)
    (seg_loop (spec := spec) (w := w) (M := M) (oC + 14) hb.left.left.right fp hp 0 m0 q0
    (fun i => (fl bs).getD i false) (9 * bs.length) (pSrc + 1) 0 n₁ (9 * n₁) (by omega)
    (by rw [Nat.zero_add]; exact fits_64 hw (by dsimp only [n₁, K]; omega))
    (by rw [Nat.zero_add]; exact fits_mono hfp (by have : 9 * n₁ / w ≤ 9 * src.length / w := Nat.div_le_div_right (by omega); omega))
    (fits_mono hfP (by dsimp only [n₁, K]; omega))
    (by rw [show 9 * bs.length + 9 * n₁ = 9 * (bs.length + n₁) by omega]; exact fits_mono hfd (by dsimp only [K] at hd_n1; omega))
    (fun i hi => by have : i / w ≤ 9 * src.length / w := Nat.div_le_div_right (by omega); omega))
    (fun _ h => h) (fun _ _ _ ⟨hseg, hFf⟩ => ⟨by
      rw [show 9 * bs.length + 9 * n₁ = 9 * (bs ++ src.take K).length by rw [List.length_append, htk_len]; omega] at hseg
      refine segSt_congr (c2 := fun i => (fl (bs ++ src.take K)).getD i false) hseg fun i hi => ?_
      rw [List.length_append, htk_len] at hi; rw [fl_append]; split
      · rw [gD_app_l (by rw [fl_length]; omega)]
      · rw [Nat.zero_add, sb_blob_fl hw0 hblob (i - 9 * bs.length) (by omega),
          gD_app_r (by rw [fl_length]; omega), fl_length, fl_take, gD_take (by dsimp only [n₁] at hi; omega)], hFf⟩) le_rfl
  have h3 : ∃ g, DetB (spec := spec) w M p (oC + 52) 6
      (fun c => OutSt w fp hp m0 q0 (bs ++ src.take K) c ∧ c.data.regs xF = 9 * n₁) g
      (fun _ c' => ZeroInv w fp hp (9 * n₁) (K - n₁) m0 q0 (bs ++ src.take K) (K - n₁) c') 6 :=
    ⟨_, (det_straight (spec := spec) (w := w) (M := M) (p := p) (prepZero k1 k2) (oC + 52) hb.left.right).mono'
      (fun _ _ => by det_simp [prepZero]; exact ⟨fits_64 hw (by omega), fits_64 hw (by omega),
        fits_64 hw (by omega), fits_64 hw (by decide), fits_64 hw (by omega)⟩)
      (fun _ _ ⟨hout, hFf⟩ _ => by
        simp only [ZeroInv, Nat.sub_self, List.replicate_zero, List.append_nil, Nat.mul_zero, Nat.add_zero]
        exact ⟨le_rfl, outSt_regOnly hout (by simp only [prepZero, RegOnlyAvoid, NoStore, AvoidRegs, isStore, writesReg]; decide),
          by det_simp [prepZero, hFf], by det_simp [prepZero]; dsimp only [K]; omega⟩) le_rfl⟩
  have hcur_len : (bs ++ src.take K).length + (K - n₁) = bs.length + K := by rw [List.length_append, htk_len]; omega
  have h4 := detMonoEx (zeroLoop_det (spec := spec) (M := M) (oC + 58) hb.right fp hp (9 * n₁) (K - n₁) m0 q0
    (bs ++ src.take K) hw (fits_64 hw (by dsimp only [n₁, K]; omega))
    (by rw [hcur_len]; exact hfP) (by rw [hcur_len]; exact hfd))
    (fun _ h => h) (fun _ _ _ ho => by rwa [List.append_assoc, hpad_eq] at ho) le_rfl
  exact detSeqEx (detSeqEx (detSeqEx h1 h2 rfl rfl le_rfl) h3 rfl rfl le_rfl) h4 rfl rfl (by omega)

/-! ### `closeClamp` and `emptyPreKey` -/

theorem closeClamp_det (C dst o : Nat) (hb : BlockAt p o (closeClamp C dst))
    (fp hp hb0 : Nat) (m0 : Nat → Nat) (q0 : Nat) (bs : List (BitVec 8))
    (hw : 64 ≤ w) (hdst : fp + dst < hb0) (hhb : hb0 ≤ hp)
    (hfC : Fits w C) (hfL : Fits w (9 * bs.length + 1))
    (hfh : Fits w (hp + 9 * bs.length / w + 2)) :
    ∃ g, DetB (spec := spec) w M p o 27 (OutSt w fp hp m0 q0 bs) g
      (fun _ c' => TailPost w fp hp hb0 dst m0 q0 (9 * (bs.take C).length + 1)
        (BitCodec.encode (bs.take C)) c') 27 := by
  have hw0 : 0 < w := by omega
  let n' := C - (C - bs.length)
  let P' := 9 * n'
  let L' := P' + 1
  have htk_len : (bs.take C).length = n' := by rw [List.length_take]; dsimp only [n']; omega
  have hdiv_le : P' / w ≤ 9 * bs.length / w := Nat.div_le_div_right (by dsimp only [P', n']; omega)
  have hzP := Nat.zero_le (P' / w)
  have hfp : Fits w (fp + dst) := fits_mono hfh (by have := Nat.zero_le (9 * bs.length / w); omega)
  let ClearPost (c' : RAMCfg numRegs) : Prop :=
    c'.queries = q0 ∧ c'.data.regs regFp = fp ∧ c'.data.regs regHp = hp ∧
    c'.data.regs xW = w ∧ c'.data.mem hp = L' ∧
    (∀ x, x < hp → c'.data.mem x = m0 x) ∧
    (∀ i, i < P' → sb w c'.data.mem (hp + 1) i = (fl (bs.take C)).getD i false) ∧
    c'.data.mem (hp + 1 + P' / w) < 2 ^ (P' % w)
  have h1 : ∃ g, DetB (spec := spec) w M p o 17 (OutSt w fp hp m0 q0 bs) g (fun _ c' => ClearPost c') 17 := by
    have hpdiv9 : (9 * bs.length) / 9 = bs.length := by omega
    have hmul9 : (C - (C - bs.length)) * 9 = P' := by dsimp only [P', n']; omega
    have hshl : 1 <<< (P' % w) = 2 ^ (P' % w) := by rw [Nat.shiftLeft_eq, Nat.one_mul]
    exact ⟨_, (det_straight (spec := spec) (w := w) (M := M) (p := p) (clampClear C) o hb.left).mono'
      (fun _ ⟨_, _, _, hW, _, _, hD, hP, _⟩ => by
        det_simp [clampClear, hW, hD, hP, hpdiv9, hmul9, hshl]
        exact ⟨fits_64 hw (by decide), fits_mono hfL (by omega), hfC, fits_mono hfC (by omega),
          fits_mono hfC (by omega), fits_mono hfL (by dsimp only [P', n']; omega),
          fits_mono hfL (le_trans (Nat.div_le_self _ _) (by dsimp only [P', n']; omega)),
          lt_trans (Nat.mod_lt P' hw0) Nat.lt_two_pow_self, fits_mono hfh (by omega),
          fits_64 hw (by decide), hshl ▸ shift_one_lt (Nat.mod_lt P' hw0),
          fits_mono (hshl ▸ shift_one_lt (w := w) (r := P' % w) (Nat.mod_lt P' hw0)) (Nat.sub_le _ _),
          and_two_pow_sub_one_lt (le_of_lt (Nat.mod_lt P' hw0)), fits_mono hfL (by dsimp only [P', n']; omega)⟩)
      (fun c _ ⟨hq, hF, hH, hW, _, _, hD, hP, hlow, _, hbits, _⟩ _ => by
        dsimp only at hbits
        have hm1 : (execs (clampClear C) c).data.mem =
            Function.update (Function.update c.data.mem (hp + 1 + P' / w)
              (c.data.mem (hp + 1 + P' / w) &&& (2 ^ (P' % w) - 1))) hp L' := by
          det_simp [clampClear, hH, hW, hD, hP, hpdiv9, hmul9, hshl]; rfl
        refine ⟨by simp [clampClear, hq], by det_simp [clampClear, hF], by det_simp [clampClear, hH],
          by det_simp [clampClear, hW], by rw [hm1]; exact Function.update_self ..,
          fun x hx => by rw [hm1, Function.update_of_ne (by omega), Function.update_of_ne (by omega)]; exact hlow x hx,
          fun i hi => by
            rw [hm1, fl_take, gD_take (by dsimp only [P', n'] at hi; omega), ← hbits i (by dsimp only [P', n'] at hi; omega)]
            unfold sb; have hzi := Nat.zero_le (i / w)
            rw [Function.update_of_ne (by omega)]
            by_cases hq_eq : i / w = P' / w
            · have hr_lt : i % w < P' % w := by have := Nat.div_add_mod i w; have := Nat.div_add_mod P' w; rw [hq_eq] at *; omega
              rw [hq_eq, Function.update_self, Nat.testBit_and, Nat.testBit_two_pow_sub_one, decide_eq_true hr_lt, Bool.and_true]
            · rw [Function.update_of_ne (by omega)],
          by rw [hm1, Function.update_of_ne (by omega), Function.update_self, and_two_pow_sub_one]
             exact Nat.mod_lt _ (Nat.two_pow_pos _)⟩) le_rfl⟩
  have h2 := detLiftEx (Pre' := ClearPost)
    (Post := fun c' => TailPost w fp hp hb0 dst m0 q0 L' (BitCodec.encode (bs.take C)) c')
    (fin_det (spec := spec) (w := w) (M := M) (o + 17) dst hb.right fp hp L' (by omega)
      (by dsimp only [L']; omega) (fits_mono hfL (by dsimp only [L', P', n']; omega)) hfp
      (fits_mono hfh (by have hLP : L' - 1 = P' := rfl; rw [hLP]; omega)))
    (fun _ hc => ⟨hc.2.1, hc.2.2.1, hc.2.2.2.1, hc.2.2.2.2.1⟩)
    (fun c c' ⟨hq, _, _, _, hmL, hlow, hcp, hinv⟩ ⟨hq', hF', hH', hm'⟩ => by
      have hL_enc : (BitCodec.encode (bs.take C)).length = L' := by rw [enc_len, htk_len]
      refine ⟨hq'.trans hq, hF', hH', fun x hx hne => by rw [hm', Function.update_of_ne hne]; exact hlow x hx,
        by rw [hm', Function.update_self],
        ⟨by rw [hm', Function.update_of_ne (by omega), hmL, hL_enc], hhb, by rw [hL_enc], by
          rw [unpackWords_eq_iff_sb hw0]; intro i hi; have hzi := Nat.zero_le (i / w)
          have hsbm : sb w c'.data.mem (hp + 1) i = sb w c.data.mem (hp + 1) i := by
            rw [hm']; unfold sb; rw [Function.update_of_ne (by omega)]
          rw [hsbm, show (BitCodec.encode (bs.take C))[i] = (BitCodec.encode (bs.take C)).getD i false by
            simp [List.getD, List.getElem?_eq_getElem hi]]
          rw [hL_enc] at hi
          by_cases hiP : i < P'
          · rw [hcp i hiP, enc_gD_fl (bs.take C) (by rw [htk_len]; exact hiP)]
          · obtain rfl : i = P' := by dsimp only [L'] at hi; omega
            have hlast := enc_gD_last (bs.take C); rw [htk_len] at hlast
            rw [show P' = 9 * n' from rfl, hlast]; exact testBit_false_of_lt_pow hinv le_rfl⟩⟩)
  rw [htk_len]; exact detSeqEx h1 h2 rfl rfl le_rfl

theorem emptyPreKey_det (dst o : Nat) (hb : BlockAt p o (emptyPreKey dst))
    (fp hp hb0 : Nat) (m0 : Nat → Nat) (q0 f0 : Nat)
    (hw : 64 ≤ w) (hdst : fp + dst < hb0) (hhb : hb0 ≤ hp) (hfh : Fits w (hp + 2)) :
    DetB (spec := spec) w M p o 9 (ProPre fp hp m0 q0 f0) (execs (emptyPreKey dst))
      (fun _ c' => TailPost w fp hp hb0 dst m0 q0 1 (BitCodec.encode ([] : List (BitVec 8))) c')
      9 := by
  have hw0 : 0 < w := by omega
  have hfp : Fits w (fp + dst) := fits_mono hfh (by omega)
  exact (det_straight (spec := spec) (w := w) (M := M) (p := p) (emptyPreKey dst) o hb).mono'
    (fun _ ⟨_, hF, hH, _, _⟩ => by
      det_simp [emptyPreKey, hF, hH]
      exact ⟨fits_64 hw (by decide), fits_mono hfh (by omega), fits_64 hw (by decide), fits_mono hfp (by omega), hfp, hfh⟩)
    (fun c _ ⟨hq, hF, hH, hm, _⟩ _ => by
      have hwf1 : wordsFor w 1 = 1 := by rw [wordsFor_eq hw0 (by omega), Nat.sub_self, Nat.zero_div]
      have henc0 : BitCodec.encode ([] : List (BitVec 8)) = [false] := by rw [encode_eq_fl, fl_nil, List.nil_append]
      have hm' : (execs (emptyPreKey dst) c).data.mem =
          Function.update (Function.update (Function.update m0 hp 1) (hp + 1) 0) (fp + dst) hp := by
        det_simp [emptyPreKey, hF, hH, hm]
      refine ⟨by simp [emptyPreKey, hq], by det_simp [emptyPreKey, hF], by det_simp [emptyPreKey, hH, hwf1],
        fun x hx hne => by rw [hm', Function.update_of_ne hne, Function.update_of_ne (by omega), Function.update_of_ne (by omega)],
        by rw [hm', Function.update_self], by
          rw [henc0]; refine ⟨by rw [hm', Function.update_of_ne (by omega), Function.update_of_ne (by omega), Function.update_self]; rfl,
            hhb, by rw [List.length_singleton, hwf1], by
              rw [unpackWords_eq_iff_sb hw0]; intro i hi; simp only [List.length_singleton] at hi
              obtain rfl : i = 0 := by omega
              rw [hm']; unfold sb; rw [Nat.zero_div, Nat.add_zero, Nat.zero_mod,
                Function.update_of_ne (by omega), Function.update_self]; rfl⟩⟩) le_rfl

end Combinators

/-! ## 4. The 8 `PreKeySignalMessage` segment proofs and `wrapPreKey_det` -/

section Segments

variable {ι : Type} {spec : OracleSpec ι} [BitCodec spec.Domain]
  [BitCodec (Σ q : spec.Domain, spec.Range q)] {w : Nat} {M : RAMMacros}
  {p : RAMProgram numRegs}

abbrev ptrV (m0 : Nat → Nat) (fp dst : Nat) : Nat := m0 (fp + (dst + 1))
abbrev ptrReg (m0 : Nat → Nat) (fp dst : Nat) : Nat := m0 (ptrV m0 fp dst)
abbrev ptrQ (m0 : Nat → Nat) (fp dst : Nat) : Nat := m0 (ptrV m0 fp dst + 1)
abbrev ptrH0 (m0 : Nat → Nat) (fp dst : Nat) : Nat := m0 (ptrQ m0 fp dst)
abbrev ptrInner (m0 : Nat → Nat) (fp dst : Nat) : Nat := m0 (ptrQ m0 fp dst + 1)
abbrev ptrIk (m0 : Nat → Nat) (fp dst : Nat) : Nat := m0 (ptrH0 m0 fp dst)
abbrev ptrH1 (m0 : Nat → Nat) (fp dst : Nat) : Nat := m0 (ptrH0 m0 fp dst + 1)
abbrev ptrEk (m0 : Nat → Nat) (fp dst : Nat) : Nat := m0 (ptrH1 m0 fp dst)
abbrev ptrH2 (m0 : Nat → Nat) (fp dst : Nat) : Nat := m0 (ptrH1 m0 fp dst + 1)
abbrev ptrSpk (m0 : Nat → Nat) (fp dst : Nat) : Nat := m0 (ptrH2 m0 fp dst)
abbrev ptrH3 (m0 : Nat → Nat) (fp dst : Nat) : Nat := m0 (ptrH2 m0 fp dst + 1)
abbrev ptrOpkOpt (m0 : Nat → Nat) (fp dst : Nat) : Nat := m0 (ptrH3 m0 fp dst)
abbrev ptrH4 (m0 : Nat → Nat) (fp dst : Nat) : Nat := m0 (ptrH3 m0 fp dst + 1)
abbrev ptrPqspk (m0 : Nat → Nat) (fp dst : Nat) : Nat := m0 (ptrH4 m0 fp dst)
abbrev ptrKem (m0 : Nat → Nat) (fp dst : Nat) : Nat := m0 (ptrH4 m0 fp dst + 1)

/-- Input heap pointer invariant for `(regIdA, ((ik, (ek, (spk, (opk?, (pqspk, kem))))), inner))`
at `v = m0 (fp + (dst + 1))`. -/
structure PreKeyLayout (w fp hp hb0 dst : Nat) (m0 : Nat → Nat)
    (regId spkId pqspkId : Nat) (opkId? : Option Nat)
    (ik ek kem inner : List (BitVec 8)) : Prop where
  hdst : fp + (dst + 1) < hb0
  hhb : hb0 ≤ hp
  hv : ptrV m0 fp dst + 2 ≤ hp
  hq : ptrQ m0 fp dst + 2 ≤ hp
  hh0 : ptrH0 m0 fp dst + 2 ≤ hp
  hh1 : ptrH1 m0 fp dst + 2 ≤ hp
  hh2 : ptrH2 m0 fp dst + 2 ≤ hp
  hh3 : ptrH3 m0 fp dst + 2 ≤ hp
  hh4 : ptrH4 m0 fp dst + 2 ≤ hp
  pReg : ptrReg m0 fp dst + 2 ≤ hp
  vReg : regId = m0 (ptrReg m0 fp dst + 1) % 2 ^ 32
  pSpk : ptrSpk m0 fp dst + 2 ≤ hp
  vSpk : spkId = m0 (ptrSpk m0 fp dst + 1) % 2 ^ 32
  pPqspk : ptrPqspk m0 fp dst + 2 ≤ hp
  vPqspk : pqspkId = m0 (ptrPqspk m0 fp dst + 1) % 2 ^ 32
  opkNone : opkId? = none → ptrOpkOpt m0 fp dst = 0
  opkSome : ∀ u, opkId? = some u →
    let cOpt := ptrOpkOpt m0 fp dst
    0 < cOpt ∧ cOpt + 1 ≤ hp ∧ m0 cOpt + 2 ≤ hp ∧ u = m0 (m0 cOpt + 1) % 2 ^ 32
  bIk : BlobAt w m0 hb0 hp (ptrIk m0 fp dst) (BitCodec.encode ik)
  fIk : Fits w (9 * ik.length + 1)
  bEk : BlobAt w m0 hb0 hp (ptrEk m0 fp dst) (BitCodec.encode ek)
  fEk : Fits w (9 * ek.length + 1)
  bKem : BlobAt w m0 hb0 hp (ptrKem m0 fp dst) (BitCodec.encode kem)
  fKem : Fits w (9 * kem.length + 1)
  bInner : BlobAt w m0 hb0 hp (ptrInner m0 fp dst) (BitCodec.encode inner)
  fInner : Fits w (9 * inner.length + 1)

/-- Varint byte-list witness `VSpec n vs`. -/
structure VSpec (n : Nat) (vs : List (BitVec 8)) : Prop where
  len_pos : 1 ≤ vs.length
  bytes : ∀ j (hj : j < vs.length), (vs[j]'hj).toNat = vbyte n j
  last_lt : n / 128 ^ (vs.length - 1) < 128
  cont_ge : ∀ i, i + 1 < vs.length → 128 ≤ n / 128 ^ i

private theorem lt1_of_le2 {x hp : Nat} (h : x + 2 ≤ hp) : x + 1 < hp := h
private theorem lt0_of_le2 {x hp : Nat} (h : x + 2 ≤ hp) : x < hp := by omega

private theorem walkInner_det (dst o : Nat) (hb : BlockAt p o (walkInner dst))
    (fp hp hb0 : Nat) (m0 : Nat → Nat) (q0 : Nat) (bs : List (BitVec 8))
    {r s pq : Nat} {op : Option Nat} {ik ek kem inner : List (BitVec 8)}
    (L : PreKeyLayout w fp hp hb0 dst m0 r s pq op ik ek kem inner)
    (hw : 64 ≤ w) (hfp : Fits w hp) :
    ∃ g, DetB (spec := spec) w M p o 9 (OutSt w fp hp m0 q0 bs) g
      (fun _ c' => OutSt w fp hp m0 q0 bs c' ∧ c'.data.regs u1 = ptrInner m0 fp dst) 9 := by
  have h0 := ldSlot1_det (spec := spec) (M := M) dst o hb.left.left fp hp m0 q0 bs
    (by have := L.hdst; have := L.hhb; omega) hfp
  have h1 := walk_step1 h0 hb.left.right hw (lt1_of_le2 L.hv) hfp
  have h2 := walk_step1 h1 hb.right hw (lt1_of_le2 L.hq) hfp
  exact ⟨_, h2⟩

private theorem walkEk_det (dst o : Nat) (hb : BlockAt p o (walkEk dst))
    (fp hp hb0 : Nat) (m0 : Nat → Nat) (q0 : Nat) (bs : List (BitVec 8))
    {r s pq : Nat} {op : Option Nat} {ik ek kem inner : List (BitVec 8)}
    (L : PreKeyLayout w fp hp hb0 dst m0 r s pq op ik ek kem inner)
    (hw : 64 ≤ w) (hfp : Fits w hp) :
    ∃ g, DetB (spec := spec) w M p o 11 (OutSt w fp hp m0 q0 bs) g
      (fun _ c' => OutSt w fp hp m0 q0 bs c' ∧ c'.data.regs u1 = ptrEk m0 fp dst) 11 := by
  have h0 := ldSlot1_det (spec := spec) (M := M) dst o hb.left.left.left.left fp hp m0 q0 bs
    (by have := L.hdst; have := L.hhb; omega) hfp
  have h1 := walk_step1 h0 hb.left.left.left.right hw (lt1_of_le2 L.hv) hfp
  have h2 := walk_step0 h1 hb.left.left.right (lt0_of_le2 L.hq)
  have h3 := walk_step1 h2 hb.left.right hw (lt1_of_le2 L.hh0) hfp
  have h4 := walk_step0 h3 hb.right (lt0_of_le2 L.hh1)
  exact ⟨_, h4⟩

private theorem walkIk_det (dst o : Nat) (hb : BlockAt p o (walkIk dst))
    (fp hp hb0 : Nat) (m0 : Nat → Nat) (q0 : Nat) (bs : List (BitVec 8))
    {r s pq : Nat} {op : Option Nat} {ik ek kem inner : List (BitVec 8)}
    (L : PreKeyLayout w fp hp hb0 dst m0 r s pq op ik ek kem inner)
    (hw : 64 ≤ w) (hfp : Fits w hp) :
    ∃ g, DetB (spec := spec) w M p o 8 (OutSt w fp hp m0 q0 bs) g
      (fun _ c' => OutSt w fp hp m0 q0 bs c' ∧ c'.data.regs u1 = ptrIk m0 fp dst) 8 := by
  have h0 := ldSlot1_det (spec := spec) (M := M) dst o hb.left.left.left fp hp m0 q0 bs
    (by have := L.hdst; have := L.hhb; omega) hfp
  have h1 := walk_step1 h0 hb.left.left.right hw (lt1_of_le2 L.hv) hfp
  have h2 := walk_step0 h1 hb.left.right (lt0_of_le2 L.hq)
  have h3 := walk_step0 h2 hb.right (lt0_of_le2 L.hh0)
  exact ⟨_, h3⟩

private theorem walkRegId_det (dst o : Nat) (hb : BlockAt p o (walkRegId dst))
    (fp hp hb0 : Nat) (m0 : Nat → Nat) (q0 : Nat) (bs : List (BitVec 8))
    {r s pq : Nat} {op : Option Nat} {ik ek kem inner : List (BitVec 8)}
    (L : PreKeyLayout w fp hp hb0 dst m0 r s pq op ik ek kem inner)
    (hw : 64 ≤ w) (hfp : Fits w hp) :
    ∃ g, DetB (spec := spec) w M p o 11 (OutSt w fp hp m0 q0 bs) g
      (fun _ c' => OutSt w fp hp m0 q0 bs c' ∧ c'.data.regs xA = r) 11 := by
  have h0 := ldSlot1_det (spec := spec) (M := M) dst o hb.left.left fp hp m0 q0 bs
    (by have := L.hdst; have := L.hhb; omega) hfp
  have h1 := walk_step0 h0 hb.left.right (lt0_of_le2 L.hv)
  have h2 := maskLoad32_det (spec := spec) (M := M) (o + 4) hb.right fp hp _ r m0 q0 bs hw
    (lt1_of_le2 L.pReg) L.vReg hfp
  exact ⟨_, (det_seq h1 h2 (fun _ _ _ hq => hq)).mono' (fun _ h => h) (fun _ _ _ hq => hq.2) le_rfl⟩

private theorem walkSpk_det (dst o : Nat) (hb : BlockAt p o (walkSpk dst))
    (fp hp hb0 : Nat) (m0 : Nat → Nat) (q0 : Nat) (bs : List (BitVec 8))
    {r s pq : Nat} {op : Option Nat} {ik ek kem inner : List (BitVec 8)}
    (L : PreKeyLayout w fp hp hb0 dst m0 r s pq op ik ek kem inner)
    (hw : 64 ≤ w) (hfp : Fits w hp) :
    ∃ g, DetB (spec := spec) w M p o 21 (OutSt w fp hp m0 q0 bs) g
      (fun _ c' => OutSt w fp hp m0 q0 bs c' ∧ c'.data.regs xA = s) 21 := by
  have h0 := ldSlot1_det (spec := spec) (M := M) dst o hb.left.left.left.left.left.left fp hp m0 q0
    bs (by have := L.hdst; have := L.hhb; omega) hfp
  have h1 := walk_step1 h0 hb.left.left.left.left.left.right hw (lt1_of_le2 L.hv) hfp
  have h2 := walk_step0 h1 hb.left.left.left.left.right (lt0_of_le2 L.hq)
  have h3 := walk_step1 h2 hb.left.left.left.right hw (lt1_of_le2 L.hh0) hfp
  have h4 := walk_step1 h3 hb.left.left.right hw (lt1_of_le2 L.hh1) hfp
  have h5 := walk_step0 h4 hb.left.right (lt0_of_le2 L.hh2)
  have h6 := maskLoad32_det (spec := spec) (M := M) (o + 14) hb.right fp hp _ s m0 q0 bs hw
    (lt1_of_le2 L.pSpk) L.vSpk hfp
  exact ⟨_, (det_seq h5 h6 (fun _ _ _ hq => hq)).mono' (fun _ h => h) (fun _ _ _ hq => hq.2) le_rfl⟩

private theorem walkPqspk_det (dst o : Nat) (hb : BlockAt p o (walkPqspk dst))
    (fp hp hb0 : Nat) (m0 : Nat → Nat) (q0 : Nat) (bs : List (BitVec 8))
    {r s pq : Nat} {op : Option Nat} {ik ek kem inner : List (BitVec 8)}
    (L : PreKeyLayout w fp hp hb0 dst m0 r s pq op ik ek kem inner)
    (hw : 64 ≤ w) (hfp : Fits w hp) :
    ∃ g, DetB (spec := spec) w M p o 27 (OutSt w fp hp m0 q0 bs) g
      (fun _ c' => OutSt w fp hp m0 q0 bs c' ∧ c'.data.regs xA = pq) 27 := by
  have h0 := ldSlot1_det (spec := spec) (M := M) dst o hb.left.left.left.left.left.left.left.left fp
    hp m0 q0 bs (by have := L.hdst; have := L.hhb; omega) hfp
  have h1 := walk_step1 h0 hb.left.left.left.left.left.left.left.right hw (lt1_of_le2 L.hv) hfp
  have h2 := walk_step0 h1 hb.left.left.left.left.left.left.right (lt0_of_le2 L.hq)
  have h3 := walk_step1 h2 hb.left.left.left.left.left.right hw (lt1_of_le2 L.hh0) hfp
  have h4 := walk_step1 h3 hb.left.left.left.left.right hw (lt1_of_le2 L.hh1) hfp
  have h5 := walk_step1 h4 hb.left.left.left.right hw (lt1_of_le2 L.hh2) hfp
  have h6 := walk_step1 h5 hb.left.left.right hw (lt1_of_le2 L.hh3) hfp
  have h7 := walk_step0 h6 hb.left.right (lt0_of_le2 L.hh4)
  have h8 := maskLoad32_det (spec := spec) (M := M) (o + 20) hb.right fp hp _ pq m0 q0 bs hw
    (lt1_of_le2 L.pPqspk) L.vPqspk hfp
  exact ⟨_, (det_seq h7 h8 (fun _ _ _ hq => hq)).mono' (fun _ h => h) (fun _ _ _ hq => hq.2) le_rfl⟩

private theorem walkKemCt_det (dst o : Nat) (hb : BlockAt p o (walkKemCt dst))
    (fp hp hb0 : Nat) (m0 : Nat → Nat) (q0 : Nat) (bs : List (BitVec 8))
    {r s pq : Nat} {op : Option Nat} {ik ek kem inner : List (BitVec 8)}
    (L : PreKeyLayout w fp hp hb0 dst m0 r s pq op ik ek kem inner)
    (hw : 64 ≤ w) (hfp : Fits w hp) :
    ∃ g, DetB (spec := spec) w M p o 22 (OutSt w fp hp m0 q0 bs) g
      (fun _ c' => OutSt w fp hp m0 q0 bs c' ∧ c'.data.regs u1 = ptrKem m0 fp dst) 22 := by
  have h0 := ldSlot1_det (spec := spec) (M := M) dst o hb.left.left.left.left.left.left.left fp hp
    m0 q0 bs (by have := L.hdst; have := L.hhb; omega) hfp
  have h1 := walk_step1 h0 hb.left.left.left.left.left.left.right hw (lt1_of_le2 L.hv) hfp
  have h2 := walk_step0 h1 hb.left.left.left.left.left.right (lt0_of_le2 L.hq)
  have h3 := walk_step1 h2 hb.left.left.left.left.right hw (lt1_of_le2 L.hh0) hfp
  have h4 := walk_step1 h3 hb.left.left.left.right hw (lt1_of_le2 L.hh1) hfp
  have h5 := walk_step1 h4 hb.left.left.right hw (lt1_of_le2 L.hh2) hfp
  have h6 := walk_step1 h5 hb.left.right hw (lt1_of_le2 L.hh3) hfp
  have h7 := walk_step1 h6 hb.right hw (lt1_of_le2 L.hh4) hfp
  exact ⟨_, h7⟩

private theorem segOpk_det (dst o1 : Nat) (hb : BlockAt p o1 (segOpk dst o1))
    (fp hp hb0 : Nat) (m0 : Nat → Nat) (q0 : Nat) (bs : List (BitVec 8))
    {r s pq : Nat} {op : Option Nat} {ik ek kem inner : List (BitVec 8)}
    (L : PreKeyLayout w fp hp hb0 dst m0 r s pq op ik ek kem inner)
    (vOpk : Nat → List (BitVec 8))
    (hvOpk : ∀ u, op = some u → VSpec u (vOpk u) ∧ (vOpk u).length ≤ 5)
    (hw : 64 ≤ w) (hfp : Fits w hp)
    (hfP : Fits w (9 * (bs.length + 6)))
    (hfd : Fits w (hp + 1 + 9 * (bs.length + 6) / w + 1)) :
    let f1 := op.elim [] (fun u => 0x08#8 :: vOpk u)
    ∃ g, DetB (spec := spec) w M p o1 84 (OutSt w fp hp m0 q0 bs) g
      (fun _ c' => OutSt w fp hp m0 q0 (bs ++ f1) c') 218 := by
  intro f1
  obtain ⟨hbW, hbI⟩ := blkSplit (oB := o1 + 18) hb (by rw [walkOpkOpt_length])
  let cOpt := ptrOpkOpt m0 fp dst
  have h6 := walk_step0 (walk_step1 (walk_step1 (walk_step1 (walk_step0 (walk_step1
    (ldSlot1_det (spec := spec) (M := M) dst o1 hbW.left.left.left.left.left.left.left fp hp m0 q0 bs
      (by have := L.hdst; have := L.hhb; omega) hfp)
    hbW.left.left.left.left.left.left.right hw (lt1_of_le2 L.hv) hfp)
    hbW.left.left.left.left.left.right (lt0_of_le2 L.hq))
    hbW.left.left.left.left.right hw (lt1_of_le2 L.hh0) hfp)
    hbW.left.left.left.right hw (lt1_of_le2 L.hh1) hfp)
    hbW.left.left.right hw (lt1_of_le2 L.hh2) hfp)
    hbW.left.right (lt0_of_le2 L.hh3)
  have h7 : ∃ g, DetB (spec := spec) w M p (o1 + 17) 1
      (fun c => OutSt w fp hp m0 q0 bs c ∧ c.data.regs u1 = cOpt) g
      (fun _ c' => OutSt w fp hp m0 q0 bs c' ∧ c'.data.regs u1 = cOpt ∧ c'.data.regs u4 = 0) 1 :=
    ⟨_, (det_straight (spec := spec) (w := w) (M := M) (p := p) [.const u4 0] (o1 + 17) hbW.right).mono'
      (fun _ _ => ⟨fits_64 hw (by decide), trivial⟩)
      (fun _ _ ⟨hout, hu1⟩ _ => ⟨outSt_regOnly hout (by decide), by det_simp [hu1], by det_simp []⟩) le_rfl⟩
  have hW := detSeqEx ⟨_, h6⟩ h7 rfl rfl le_rfl
  obtain ⟨hbS, _⟩ := iteArms (o1 + 19) (o1 + 18 + 64 + 2) hbI (by omega) (by simp)
  cases op with
  | none =>
    have hc0 : cOpt = 0 := L.opkNone rfl
    have hI := iteTrueNil (spec := spec) (w := w) (M := M) (L := 66)
      (Pre := fun c => OutSt w fp hp m0 q0 bs c ∧ c.data.regs u1 = cOpt ∧ c.data.regs u4 = 0)
      (Post := fun c' => OutSt w fp hp m0 q0 (bs ++ []) c') hbI
      (fun _ _ ⟨_, hu1, hu4⟩ => by simp [condHolds, hu1, hu4, hc0])
      (fun c _ ⟨hout, _, _⟩ => by simpa using outSt_goto c _ hout) (by simp)
    exact detSeqEx hW hI rfl (by omega) (by omega)
  | some u =>
    obtain ⟨hc_pos, hc_hp, hpOpk, hvU⟩ := L.opkSome u rfl
    obtain ⟨hvS, hvLen⟩ := hvOpk u rfl
    obtain ⟨hbS1, hbSV⟩ := blkSplit (oB := o1 + 51) hbS (by simp)
    have hs01 := detSeqEx
      ⟨_, step0_det (spec := spec) (w := w) (M := M) (o1 + 19) hbS1.left.left fp hp cOpt m0 q0 bs (by omega)⟩
      ⟨_, maskLoad32_det (spec := spec) (M := M) (o1 + 20) hbS1.left.right fp hp (m0 cOpt) u m0 q0 bs hw
        (lt1_of_le2 hpOpk) hvU hfp⟩ rfl rfl le_rfl
    have hd0 : 9 * bs.length / w ≤ 9 * (bs.length + 6) / w := Nat.div_le_div_right (by omega)
    have he := detLiftEx
      (Pre' := fun c => OutSt w fp hp m0 q0 bs c ∧ c.data.regs xA = u)
      (Post := fun c' => OutSt w fp hp m0 q0 (bs ++ [0x08#8]) c' ∧ c'.data.regs xA = u)
      (emit1_det (spec := spec) (M := M) 0x08#8 (o1 + 27) hbS1.right fp hp m0 q0 bs hw
        (fits_mono hfP (by omega)) (fits_mono hfd (by omega))).choose_spec
      (fun _ h => h.1) (fun _ _ ⟨_, hu⟩ ⟨ho, hxA⟩ => ⟨ho, hxA.trans hu⟩)
    have hd1 : 9 * ((bs ++ [0x08#8]).length + (vOpk u).length) / w ≤ 9 * (bs.length + 6) / w :=
      Nat.div_le_div_right (by simp; omega)
    have hu_lt : u < 2 ^ 32 := by rw [hvU]; exact Nat.mod_lt _ (by decide)
    have hv := detMonoEx (emitVar_det (spec := spec) (M := M) (o1 + 51) hbSV fp hp u m0 q0 (bs ++ [0x08#8])
      (vOpk u) hw (fits_64 hw (by omega)) hvS.len_pos hvS.bytes hvS.last_lt hvS.cont_ge
      (by simp; exact fits_mono hfP (by omega)) (fits_mono hfd (by omega)))
      (fun _ h => h) (fun _ _ _ h => by simpa [List.append_assoc] using h) le_rfl
    have hsAll := detSeqEx (detSeqEx hs01 he rfl rfl le_rfl) hv rfl (l := 64) (by omega) (t := 190) (by omega)
    have hI := iteFalse (L := 66)
      (Pre := fun c => OutSt w fp hp m0 q0 bs c ∧ c.data.regs u1 = cOpt ∧ c.data.regs u4 = 0) hbI
      (fun c pc' h => outSt_goto c pc' h) hsAll
      (fun _ _ ⟨_, hu1, hu4⟩ => by simp [condHolds, hu1, hu4, show cOpt ≠ 0 by omega])
      (fun c _ ⟨hout, hu1, _⟩ => ⟨outSt_goto c _ hout, hu1⟩) (by omega) (by simp) (by simp)
    exact detSeqEx hW hI rfl (by omega) (by omega)

private theorem segPad_helper (o lEmit lWalk k1 k2 tBound : Nat)
    (emitC walkC : List (RAMInstr numRegs)) (pfx : List (BitVec 8))
    (hb : BlockAt p o (emitC ++ walkC ++ copyPad k1 k2 (o + (lEmit + lWalk))))
    (hlE : emitC.length = lEmit) (hlW : walkC.length = lWalk)
    (fp hp hb0 pSrc : Nat) (m0 : Nat → Nat) (q0 : Nat) (bs src : List (BitVec 8))
    (hw : 64 ≤ w) (hk1 : k1 < 64) (hk2 : k2 < 64)
    (hblob : BlobAt w m0 hb0 hp pSrc (BitCodec.encode src)) (hfS : Fits w (9 * src.length + 1))
    (hEmit : BlockAt p o emitC →
      ∃ g, DetB (spec := spec) w M p o lEmit (OutSt w fp hp m0 q0 bs) g
        (fun _ c' => OutSt w fp hp m0 q0 (bs ++ pfx) c') lEmit)
    (hWalk : BlockAt p (o + lEmit) walkC →
      ∃ g, DetB (spec := spec) w M p (o + lEmit) lWalk (OutSt w fp hp m0 q0 (bs ++ pfx)) g
        (fun _ c' => OutSt w fp hp m0 q0 (bs ++ pfx) c' ∧ c'.data.regs u1 = pSrc) lWalk)
    (hfP : Fits w (9 * (bs.length + (pfx.length + k1 * k2))))
    (hfd : Fits w (hp + 1 + 9 * (bs.length + (pfx.length + k1 * k2)) / w + 1))
    (ht : lEmit + lWalk + (38 * (k1 * k2) + 22) ≤ tBound) :
    ∃ g, DetB (spec := spec) w M p o (lEmit + lWalk + 78) (OutSt w fp hp m0 q0 bs) g
      (fun _ c' => OutSt w fp hp m0 q0
        (bs ++ (pfx ++ (src.take (k1 * k2) ++ List.replicate (k1 * k2 - src.length) 0#8))) c') tBound := by
  obtain ⟨hbEW, hbP⟩ := blkSplit (oB := o + (lEmit + lWalk)) hb (by simp [hlE, hlW])
  obtain ⟨hbE, hbW⟩ := blkSplit (oB := o + lEmit) hbEW (by rw [hlE])
  have hP := detMonoEx (copyPad_det (spec := spec) (M := M) k1 k2 (o + (lEmit + lWalk)) hbP fp hp hb0 pSrc
    m0 q0 (bs ++ pfx) src hw hk1 hk2 hblob hfS
    (by simpa [List.length_append, Nat.add_assoc] using hfP)
    (by simpa [List.length_append, Nat.add_assoc] using hfd))
    (fun _ h => h) (fun _ _ _ h => by simpa only [List.append_assoc] using h) le_rfl
  exact detSeqEx (detSeqEx (hEmit hbE) (hWalk hbW) rfl rfl le_rfl) hP rfl rfl (by omega)

private theorem segEk_det (dst o2 : Nat) (hb : BlockAt p o2 (segEk dst o2))
    (fp hp hb0 : Nat) (m0 : Nat → Nat) (q0 : Nat) (bs : List (BitVec 8))
    {r s pq : Nat} {op : Option Nat} {ik ek kem inner : List (BitVec 8)}
    (L : PreKeyLayout w fp hp hb0 dst m0 r s pq op ik ek kem inner)
    (hw : 64 ≤ w) (hfp : Fits w hp)
    (hfP : Fits w (9 * (bs.length + 35)))
    (hfd : Fits w (hp + 1 + 9 * (bs.length + 35) / w + 1)) :
    let fEk := [0x12#8, 0x21#8, 0x05#8] ++ (ek.take 32 ++ List.replicate (32 - ek.length) 0#8)
    ∃ g, DetB (spec := spec) w M p o2 161 (OutSt w fp hp m0 q0 bs) g
      (fun _ c' => OutSt w fp hp m0 q0 (bs ++ fEk) c') 1321 := by
  have hd2 : 9 * (bs.length + 2) / w ≤ 9 * (bs.length + 35) / w := Nat.div_le_div_right (by omega)
  exact segPad_helper o2 72 11 32 1 1321 (emit3 0x12#8 0x21#8 0x05#8) (walkEk dst) [0x12#8, 0x21#8, 0x05#8]
    hb (by simp) (by simp) fp hp hb0 _ m0 q0 bs ek hw (by decide) (by decide) L.bEk L.fEk
    (fun h => emit3_det 0x12#8 0x21#8 0x05#8 o2 h fp hp m0 q0 bs hw (fits_mono hfP (by omega)) (fits_mono hfd (by omega)))
    (fun h => walkEk_det dst (o2 + 72) h fp hp hb0 m0 q0 _ L hw hfp) hfP hfd (by omega)

private theorem segIk_det (dst o3 : Nat) (hb : BlockAt p o3 (segIk dst o3))
    (fp hp hb0 : Nat) (m0 : Nat → Nat) (q0 : Nat) (bs : List (BitVec 8))
    {r s pq : Nat} {op : Option Nat} {ik ek kem inner : List (BitVec 8)}
    (L : PreKeyLayout w fp hp hb0 dst m0 r s pq op ik ek kem inner)
    (hw : 64 ≤ w) (hfp : Fits w hp)
    (hfP : Fits w (9 * (bs.length + 35)))
    (hfd : Fits w (hp + 1 + 9 * (bs.length + 35) / w + 1)) :
    let fIk := [0x1a#8, 0x21#8, 0x05#8] ++ (ik.take 32 ++ List.replicate (32 - ik.length) 0#8)
    ∃ g, DetB (spec := spec) w M p o3 158 (OutSt w fp hp m0 q0 bs) g
      (fun _ c' => OutSt w fp hp m0 q0 (bs ++ fIk) c') 1318 := by
  have hd2 : 9 * (bs.length + 2) / w ≤ 9 * (bs.length + 35) / w := Nat.div_le_div_right (by omega)
  exact segPad_helper o3 72 8 32 1 1318 (emit3 0x1a#8 0x21#8 0x05#8) (walkIk dst) [0x1a#8, 0x21#8, 0x05#8]
    hb (by simp) (by simp) fp hp hb0 _ m0 q0 bs ik hw (by decide) (by decide) L.bIk L.fIk
    (fun h => emit3_det 0x1a#8 0x21#8 0x05#8 o3 h fp hp m0 q0 bs hw (fits_mono hfP (by omega)) (fits_mono hfd (by omega)))
    (fun h => walkIk_det dst (o3 + 72) h fp hp hb0 m0 q0 _ L hw hfp) hfP hfd (by omega)

private theorem segInner_det (dst o4 : Nat) (hb : BlockAt p o4 (segInner dst o4))
    (fp hp hb0 : Nat) (m0 : Nat → Nat) (q0 : Nat) (bs vInner : List (BitVec 8))
    {r s pq : Nat} {op : Option Nat} {ik ek kem inner : List (BitVec 8)}
    (L : PreKeyLayout w fp hp hb0 dst m0 r s pq op ik ek kem inner)
    (hvInner : VSpec inner.length vInner ∧ vInner.length ≤ inner.length / 128 + 2)
    (hw : 64 ≤ w) (hfp : Fits w hp)
    (hfP : Fits w (9 * (bs.length + 1 + vInner.length + inner.length)))
    (hfd : Fits w (hp + 1 + 9 * (bs.length + 1 + vInner.length + inner.length) / w + 1)) :
    ∃ g, DetB (spec := spec) w M p o4 123 (OutSt w fp hp m0 q0 bs) g
      (fun _ c' => OutSt w fp hp m0 q0 (bs ++ ((0x22#8 :: vInner) ++ inner)) c')
      (38 * inner.length + 30 * (inner.length / 128) + 120) := by
  have hw0 : 0 < w := by omega
  obtain ⟨hLinner, _, hIn_end⟩ := blob_facts hw0 L.bInner
  let pIn := ptrInner m0 fp dst
  have hpIn_lt : pIn < hp := by have := Nat.zero_le (9 * inner.length / w); dsimp only [pIn]; omega
  obtain ⟨b4, hbC⟩ := blkSplit (oB := o4 + 79) (by simpa only [segInner] using hb) (by simp)
  obtain ⟨b3, hbW2⟩ := blkSplit (oB := o4 + 70) b4 (by simp)
  obtain ⟨b2, hbV⟩ := blkSplit (oB := o4 + 38) b3 (by simp)
  obtain ⟨hbE, hbWL⟩ := blkSplit (oB := o4 + 24) b2 (by simp)
  obtain ⟨hbW1, hbLen⟩ := blkSplit (oB := o4 + 33) hbWL (by simp)
  have hd0 : 9 * bs.length / w ≤ 9 * (bs.length + 1 + vInner.length + inner.length) / w := Nat.div_le_div_right (by omega)
  have hd1 : 9 * ((bs ++ [0x22#8]).length + vInner.length) / w ≤ 9 * (bs.length + 1 + vInner.length + inner.length) / w :=
    Nat.div_le_div_right (by simp)
  have s5e := emit1_det' (spec := spec) (M := M) 0x22#8 o4 hbE fp hp m0 q0 bs hw
    (fits_mono hfP (by omega)) (fits_mono hfd (by omega))
  have s5w1 := walkInner_det (spec := spec) (M := M) dst (o4 + 24) hbW1 fp hp hb0 m0 q0 (bs ++ [0x22#8]) L hw hfp
  have s5len : ∃ g, DetB (spec := spec) w M p (o4 + 33) 5
      (fun c => OutSt w fp hp m0 q0 (bs ++ [0x22#8]) c ∧ c.data.regs u1 = pIn) g
      (fun _ c' => OutSt w fp hp m0 q0 (bs ++ [0x22#8]) c' ∧ c'.data.regs xA = inner.length) 5 :=
    ⟨_, lenBlob_det (spec := spec) (M := M) (o4 + 33) hbLen fp hp pIn inner.length m0 q0 (bs ++ [0x22#8]) hw hpIn_lt hLinner L.fInner⟩
  have s5v := emitVar_det (spec := spec) (M := M) (o4 + 38) hbV fp hp inner.length m0 q0 (bs ++ [0x22#8]) vInner hw
    (fits_mono L.fInner (by omega)) hvInner.1.len_pos hvInner.1.bytes hvInner.1.last_lt hvInner.1.cont_ge
    (by simp; exact fits_mono hfP (by omega)) (fits_mono hfd (by omega))
  have s5w2 := walkInner_det (spec := spec) (M := M) dst (o4 + 70) hbW2 fp hp hb0 m0 q0 ((bs ++ [0x22#8]) ++ vInner) L hw hfp
  have s5c := detMonoEx (copyAll_det (spec := spec) (M := M) (o4 + 79) hbC fp hp hb0 pIn m0 q0
    ((bs ++ [0x22#8]) ++ vInner) inner hw L.bInner L.fInner
    (by simpa [List.length_append, Nat.add_assoc, Nat.add_comm, Nat.add_left_comm] using hfP)
    (by simpa [List.length_append, Nat.add_assoc, Nat.add_comm, Nat.add_left_comm] using hfd))
    (fun _ h => h) (fun _ _ _ h => by simpa only [List.append_assoc, List.singleton_append] using h) le_rfl
  have := hvInner.2
  exact detSeqEx (detSeqEx (detSeqEx (detSeqEx (detSeqEx s5e s5w1 rfl rfl le_rfl) s5len rfl rfl le_rfl)
    s5v rfl rfl le_rfl) s5w2 rfl rfl le_rfl) s5c rfl rfl (by omega)

private theorem segVar_helper (o lw oV : Nat) (walk : List (RAMInstr numRegs))
    (tag : BitVec 8) (hoV : oV = o + (24 + lw))
    (hb : BlockAt p o (emit1 tag ++ walk ++ emitVar oV))
    (hw_len : walk.length = lw)
    (fp hp n : Nat) (m0 : Nat → Nat) (q0 : Nat) (bs vs : List (BitVec 8))
    (hw : 64 ≤ w) (hn_lt : n < 2 ^ 32) (hvS : VSpec n vs) (hvLen : vs.length ≤ 5)
    (hWalk : BlockAt p (o + 24) walk →
      ∃ gw, DetB (spec := spec) w M p (o + 24) lw (OutSt w fp hp m0 q0 (bs ++ [tag])) gw
        (fun _ c' => OutSt w fp hp m0 q0 (bs ++ [tag]) c' ∧ c'.data.regs xA = n) lw)
    (hfP : Fits w (9 * (bs.length + 6)))
    (hfd : Fits w (hp + 1 + 9 * (bs.length + 6) / w + 1)) :
    ∃ g, DetB (spec := spec) w M p o (24 + lw + 32) (OutSt w fp hp m0 q0 bs) g
      (fun _ c' => OutSt w fp hp m0 q0 (bs ++ (tag :: vs)) c') (lw + 180) := by
  subst hoV
  obtain ⟨hbEW, hbV⟩ := blkSplit (oB := o + (24 + lw)) hb (by simp [hw_len])
  obtain ⟨hbE, hbW⟩ := blkSplit (oB := o + 24) hbEW (by rw [emit1_length])
  have hd0 : 9 * bs.length / w ≤ 9 * (bs.length + 6) / w := Nat.div_le_div_right (by omega)
  have hd1 : 9 * ((bs ++ [tag]).length + vs.length) / w ≤ 9 * (bs.length + 6) / w := Nat.div_le_div_right (by simp; omega)
  have he := emit1_det' (spec := spec) (M := M) tag o hbE fp hp m0 q0 bs hw
    (fits_mono hfP (by omega)) (fits_mono hfd (by omega))
  have hv := detMonoEx (emitVar_det (spec := spec) (M := M) (o + (24 + lw)) hbV fp hp n m0 q0 (bs ++ [tag]) vs
    hw (fits_64 hw (by omega)) hvS.len_pos hvS.bytes hvS.last_lt hvS.cont_ge
    (by simp; exact fits_mono hfP (by omega)) (fits_mono hfd (by omega)))
    (fun _ h => h) (fun _ _ _ h => by simpa only [List.append_assoc, List.singleton_append] using h) le_rfl
  exact detSeqEx (detSeqEx he (hWalk hbW) rfl rfl le_rfl) hv rfl rfl (by omega)

private theorem segRegId_det (dst o5 : Nat) (hb : BlockAt p o5 (segRegId dst o5))
    (fp hp hb0 : Nat) (m0 : Nat → Nat) (q0 : Nat) (bs vReg : List (BitVec 8))
    {r s pq : Nat} {op : Option Nat} {ik ek kem inner : List (BitVec 8)}
    (L : PreKeyLayout w fp hp hb0 dst m0 r s pq op ik ek kem inner)
    (hvReg : VSpec r vReg ∧ vReg.length ≤ 5) (hw : 64 ≤ w) (hfp : Fits w hp)
    (hfP : Fits w (9 * (bs.length + 6))) (hfd : Fits w (hp + 1 + 9 * (bs.length + 6) / w + 1)) :
    ∃ g, DetB (spec := spec) w M p o5 67 (OutSt w fp hp m0 q0 bs) g
      (fun _ c' => OutSt w fp hp m0 q0 (bs ++ (0x28#8 :: vReg)) c') 191 :=
  segVar_helper o5 11 (o5 + 35) (walkRegId dst) 0x28#8 (by omega) hb (walkRegId_length dst) fp hp r m0 q0 bs vReg hw
    (by rw [L.vReg]; exact Nat.mod_lt _ (by decide)) hvReg.1 hvReg.2
    (fun h => walkRegId_det dst (o5 + 24) h fp hp hb0 m0 q0 _ L hw hfp) hfP hfd

private theorem segSpk_det (dst o6 : Nat) (hb : BlockAt p o6 (segSpk dst o6))
    (fp hp hb0 : Nat) (m0 : Nat → Nat) (q0 : Nat) (bs vSpk : List (BitVec 8))
    {r s pq : Nat} {op : Option Nat} {ik ek kem inner : List (BitVec 8)}
    (L : PreKeyLayout w fp hp hb0 dst m0 r s pq op ik ek kem inner)
    (hvSpk : VSpec s vSpk ∧ vSpk.length ≤ 5) (hw : 64 ≤ w) (hfp : Fits w hp)
    (hfP : Fits w (9 * (bs.length + 6))) (hfd : Fits w (hp + 1 + 9 * (bs.length + 6) / w + 1)) :
    ∃ g, DetB (spec := spec) w M p o6 77 (OutSt w fp hp m0 q0 bs) g
      (fun _ c' => OutSt w fp hp m0 q0 (bs ++ (0x30#8 :: vSpk)) c') 201 :=
  segVar_helper o6 21 (o6 + 45) (walkSpk dst) 0x30#8 (by omega) hb (walkSpk_length dst) fp hp s m0 q0 bs vSpk hw
    (by rw [L.vSpk]; exact Nat.mod_lt _ (by decide)) hvSpk.1 hvSpk.2
    (fun h => walkSpk_det dst (o6 + 24) h fp hp hb0 m0 q0 _ L hw hfp) hfP hfd

private theorem segPqspk_det (dst o7 : Nat) (hb : BlockAt p o7 (segPqspk dst o7))
    (fp hp hb0 : Nat) (m0 : Nat → Nat) (q0 : Nat) (bs vPqspk : List (BitVec 8))
    {r s pq : Nat} {op : Option Nat} {ik ek kem inner : List (BitVec 8)}
    (L : PreKeyLayout w fp hp hb0 dst m0 r s pq op ik ek kem inner)
    (hvPqspk : VSpec pq vPqspk ∧ vPqspk.length ≤ 5) (hw : 64 ≤ w) (hfp : Fits w hp)
    (hfP : Fits w (9 * (bs.length + 6))) (hfd : Fits w (hp + 1 + 9 * (bs.length + 6) / w + 1)) :
    ∃ g, DetB (spec := spec) w M p o7 83 (OutSt w fp hp m0 q0 bs) g
      (fun _ c' => OutSt w fp hp m0 q0 (bs ++ (0x38#8 :: vPqspk)) c') 207 :=
  segVar_helper o7 27 (o7 + 51) (walkPqspk dst) 0x38#8 (by omega) hb (walkPqspk_length dst) fp hp pq m0 q0 bs vPqspk hw
    (by rw [L.vPqspk]; exact Nat.mod_lt _ (by decide)) hvPqspk.1 hvPqspk.2
    (fun h => walkPqspk_det dst (o7 + 24) h fp hp hb0 m0 q0 _ L hw hfp) hfP hfd

private theorem segKemCt_det (dst o8 : Nat) (hb : BlockAt p o8 (segKemCt dst o8))
    (fp hp hb0 : Nat) (m0 : Nat → Nat) (q0 : Nat) (bs : List (BitVec 8))
    {r s pq : Nat} {op : Option Nat} {ik ek kem inner : List (BitVec 8)}
    (L : PreKeyLayout w fp hp hb0 dst m0 r s pq op ik ek kem inner)
    (hw : 64 ≤ w) (hfp : Fits w hp)
    (hfP : Fits w (9 * (bs.length + 1572)))
    (hfd : Fits w (hp + 1 + 9 * (bs.length + 1572) / w + 1)) :
    let fKem := [0x42#8, 0xa1#8, 0x0c#8, 0x08#8] ++
      (kem.take 1568 ++ List.replicate (1568 - kem.length) 0#8)
    ∃ g, DetB (spec := spec) w M p o8 196 (OutSt w fp hp m0 q0 bs) g
      (fun _ c' => OutSt w fp hp m0 q0 (bs ++ fKem) c') 59724 := by
  have hd3 : 9 * (bs.length + 3) / w ≤ 9 * (bs.length + 1572) / w := Nat.div_le_div_right (by omega)
  exact segPad_helper o8 96 22 49 32 59724 (emit4 0x42#8 0xa1#8 0x0c#8 0x08#8) (walkKemCt dst)
    [0x42#8, 0xa1#8, 0x0c#8, 0x08#8] hb (by simp) (by simp) fp hp hb0 _ m0 q0 bs kem hw (by decide) (by decide)
    L.bKem L.fKem
    (fun h => emit4_det 0x42#8 0xa1#8 0x0c#8 0x08#8 o8 h fp hp m0 q0 bs hw (fits_mono hfP (by omega)) (fits_mono hfd (by omega)))
    (fun h => walkKemCt_det dst (o8 + 96) h fp hp hb0 m0 q0 _ L hw hfp) hfP hfd (by omega)

/-- **Complete `wrapPreKeyWire` finisher theorem.** -/
theorem wrapPreKey_det (C dst o : Nat) (hb : BlockAt p o (wrapPreKeyFin w C dst o))
    (fp hp hb0 : Nat) (m0 : Nat → Nat) (q0 f0 : Nat)
    (regId spkId pqspkId : Nat) (opkId? : Option Nat)
    (ik ek kem inner : List (BitVec 8))
    (vOpk : Nat → List (BitVec 8)) (vInner vReg vSpk vPqspk : List (BitVec 8))
    (hw : 64 ≤ w)
    (L : PreKeyLayout w fp hp hb0 dst m0 regId spkId pqspkId opkId? ik ek kem inner)
    (hfC : Fits w C)
    (hfit : Fits w (hp + wrapPreKeyExtra inner.length))
    (hvOpk : ∀ u, opkId? = some u → VSpec u (vOpk u) ∧ (vOpk u).length ≤ 5)
    (hvInner : VSpec inner.length vInner ∧ vInner.length ≤ inner.length / 128 + 2)
    (hvReg : VSpec regId vReg ∧ vReg.length ≤ 5)
    (hvSpk : VSpec spkId vSpk ∧ vSpk.length ≤ 5)
    (hvPqspk : VSpec pqspkId vPqspk ∧ vPqspk.length ≤ 5) :
    let full :=
      [3#8, 0x44#8] ++
      opkId?.elim [] (fun u => 0x08#8 :: vOpk u) ++
      ([0x12#8, 0x21#8, 0x05#8] ++ (ek.take 32 ++ List.replicate (32 - ek.length) 0#8)) ++
      ([0x1a#8, 0x21#8, 0x05#8] ++ (ik.take 32 ++ List.replicate (32 - ik.length) 0#8)) ++
      (0x22#8 :: vInner ++ inner) ++
      (0x28#8 :: vReg) ++
      (0x30#8 :: vSpk) ++
      (0x38#8 :: vPqspk) ++
      ([0x42#8, 0xa1#8, 0x0c#8, 0x08#8] ++
        (kem.take 1568 ++ List.replicate (1568 - kem.length) 0#8))
    let out := if inner.isEmpty then [] else full.take C
    ∃ g, DetB (spec := spec) w M p o 1060 (ProPre fp hp m0 q0 f0) g
      (fun _ c' => TailPost w fp hp hb0 dst m0 q0 (9 * out.length + 1) (BitCodec.encode out) c')
      (wrapPreKeyExtra inner.length) := by
  intro full out
  have hw0 : 0 < w := by omega
  obtain ⟨hLinner, _, _⟩ := blob_facts hw0 L.bInner
  have hfp : Fits w hp := fits_mono hfit (by unfold wrapPreKeyExtra; omega)
  obtain ⟨hbG, hbI⟩ := blkSplit (oB := o + 11) (by simpa only [wrapPreKeyFin] using hb) (by rw [guardPre_length])
  obtain ⟨hbN, hbE⟩ := iteArms (o + 12) (o + 11 + 1038 + 2) hbI (by omega) (by simp)
  have hLinner' : m0 (m0 (m0 (m0 (fp + (dst + 1)) + 1) + 1)) = 9 * inner.length + 1 := hLinner
  have hG : ∃ g, DetB (spec := spec) w M p o 11 (ProPre fp hp m0 q0 f0) g
      (fun _ c' => ProPre fp hp m0 q0 f0 c' ∧ c'.data.regs u2 = 9 * inner.length + 1 ∧ c'.data.regs u5 = 1) 11 :=
    ⟨_, (det_straight (spec := spec) (w := w) (M := M) (p := p) (guardPre dst) o hbG).mono'
      (fun _ ⟨_, hF, _, hm, _⟩ => by
        det_simp [guardPre, ldArg, step1, hF, hm]
        exact ⟨fits_mono hfp (by have := L.hdst; have := L.hhb; omega),
          fits_mono hfp (by have := L.hdst; have := L.hhb; omega), fits_64 hw (by decide),
          fits_mono hfp (by have := L.hv; unfold ptrV at this; omega), fits_64 hw (by decide),
          fits_mono hfp (by have := L.hq; unfold ptrQ ptrV at this; omega), fits_64 hw (by decide)⟩)
      (fun _ _ ⟨hq, hF, hH, hm, hFf⟩ _ =>
        ⟨⟨by simp [guardPre, ldArg, step1, hq], by det_simp [guardPre, ldArg, step1, hF],
          by det_simp [guardPre, ldArg, step1, hH], hm, by det_simp [guardPre, ldArg, step1, hFf]⟩,
         by det_simp [guardPre, ldArg, step1, hF, hm, hLinner'], by det_simp [guardPre, ldArg, step1]⟩) le_rfl⟩
  cases hIn : inner with
  | nil =>
    rw [hIn] at hG
    have hE : ∃ g, DetB (spec := spec) w M p (o + 11 + 1038 + 2) 9 (ProPre fp hp m0 q0 f0) g
        (fun _ c' => TailPost w fp hp hb0 dst m0 q0 1 (BitCodec.encode ([] : List (BitVec 8))) c') 9 :=
      ⟨_, emptyPreKey_det (spec := spec) (M := M) dst (o + 11 + 1038 + 2) hbE fp hp hb0 m0 q0 f0 hw
        (by have := L.hdst; omega) L.hhb (fits_mono hfit (by unfold wrapPreKeyExtra; omega))⟩
    have hI := iteTrue (L := 1049)
      (Pre := fun c => ProPre fp hp m0 q0 f0 c ∧ c.data.regs u2 = 9 * ([] : List (BitVec 8)).length + 1 ∧ c.data.regs u5 = 1)
      hbI hE (fun _ _ ⟨_, hu2, hu5⟩ => by simp [condHolds, hu2, hu5])
      (fun _ _ ⟨hp0, _, _⟩ => by simpa [ProPre] using hp0) (by simp) (by simp) (by simp)
    rw [show out = [] by simp [out, hIn]]
    exact detSeqEx hG hI rfl (by omega) (by unfold wrapPreKeyExtra; omega)
  | cons b0 tl =>
    rw [← hIn]
    let fOpk := opkId?.elim ([] : List (BitVec 8)) (fun u => 0x08#8 :: vOpk u)
    let fEk := [0x12#8, 0x21#8, 0x05#8] ++ (ek.take 32 ++ List.replicate (32 - ek.length) 0#8)
    let fIk := [0x1a#8, 0x21#8, 0x05#8] ++ (ik.take 32 ++ List.replicate (32 - ik.length) 0#8)
    let fIn := (0x22#8 :: vInner) ++ inner
    let fReg := 0x28#8 :: vReg; let fSpk := 0x30#8 :: vSpk; let fPq := 0x38#8 :: vPqspk
    let fKem := [0x42#8, 0xa1#8, 0x0c#8, 0x08#8] ++ (kem.take 1568 ++ List.replicate (1568 - kem.length) 0#8)
    have hfOpk_len : fOpk.length ≤ 6 := by
      dsimp only [fOpk]; cases hOp : opkId? with
      | none => simp | some u => simp only [Option.elim, List.length_cons]; have := (hvOpk u hOp).2; omega
    have hfEk_len : fEk.length = 35 := by simp [fEk]; omega
    have hfIk_len : fIk.length = 35 := by simp [fIk]; omega
    have hfIn_len : fIn.length = 1 + vInner.length + inner.length := by simp [fIn]; omega
    have hfReg_len : fReg.length ≤ 6 := by simp only [fReg, List.length_cons]; have := hvReg.2; omega
    have hfSpk_len : fSpk.length ≤ 6 := by simp only [fSpk, List.length_cons]; have := hvSpk.2; omega
    have hfPq_len : fPq.length ≤ 6 := by simp only [fPq, List.length_cons]; have := hvPqspk.2; omega
    have hfKem_len : fKem.length = 1572 := by simp [fKem]; omega
    let Mmax := inner.length + inner.length / 128 + 1680
    have hM_fit : Fits w (9 * Mmax + 1) := fits_mono hfit (by dsimp only [Mmax]; unfold wrapPreKeyExtra; omega)
    have hM_hd : Fits w (hp + 1 + 9 * Mmax / w + 1) :=
      fits_mono hfit (by have := Nat.div_le_self (9 * Mmax) w; dsimp only [Mmax] at *; unfold wrapPreKeyExtra; omega)
    have fitP : ∀ m, m ≤ Mmax → Fits w (9 * m) := fun m hm => fits_mono hM_fit (by omega)
    have fitD : ∀ m, m ≤ Mmax → Fits w (hp + 1 + 9 * m / w + 1) := fun m hm =>
      fits_mono hM_hd (by have := Nat.div_le_div_right (c := w) (show 9 * m ≤ 9 * Mmax by omega); omega)
    let oN := o + 12
    obtain ⟨sp9', hb10⟩ := blkSplit (oB := oN + 1011) (by simpa only [nonEmptyPreKey] using hbN) (by simp; try omega)
    obtain ⟨sp8', hb9⟩ := blkSplit (oB := oN + 815) sp9' (by simp; try omega)
    obtain ⟨sp7', hb8⟩ := blkSplit (oB := oN + 732) sp8' (by simp; try omega)
    obtain ⟨sp6', hb7⟩ := blkSplit (oB := oN + 655) sp7' (by simp; try omega)
    obtain ⟨sp5', hb6⟩ := blkSplit (oB := oN + 588) sp6' (by simp; try omega)
    obtain ⟨sp4', hb5⟩ := blkSplit (oB := oN + 465) sp5' (by simp; try omega)
    obtain ⟨sp3', hb4⟩ := blkSplit (oB := oN + 307) sp4' (by simp; try omega)
    obtain ⟨sp2', hb3⟩ := blkSplit (oB := oN + 146) sp3' (by simp; try omega)
    obtain ⟨sp1', hb2⟩ := blkSplit (oB := oN + 62) sp2' (by simp; try omega)
    obtain ⟨hb0', hb1⟩ := blkSplit (oB := oN + 14) sp1' (by rw [openOut_length])
    have s0 := openOut_det (spec := spec) (M := M) oN hb0' fp hp m0 q0 f0 hw (fits_mono hfit (by unfold wrapPreKeyExtra; omega))
    have s1 := emit2_det (spec := spec) (M := M) 3#8 0x44#8 (oN + 14) hb1 fp hp m0 q0 [] hw
      (fitP 2 (by dsimp only [Mmax]; omega)) (fitD 1 (by dsimp only [Mmax]; omega))
    rw [List.nil_append] at s1
    set acc1 : List (BitVec 8) := [3#8, 0x44#8]
    have s2 := segOpk_det (spec := spec) (M := M) dst (oN + 62) hb2 fp hp hb0 m0 q0 acc1 L vOpk hvOpk hw hfp
      (fitP (acc1.length + 6) (by simp [acc1, Mmax])) (fitD (acc1.length + 6) (by simp [acc1, Mmax]))
    set acc2 := acc1 ++ fOpk; have hacc2 : acc2.length ≤ 8 := by simp [acc2, acc1]; omega
    have s3 := segEk_det (spec := spec) (M := M) dst (oN + 146) hb3 fp hp hb0 m0 q0 acc2 L hw hfp
      (fitP (acc2.length + 35) (by dsimp only [Mmax]; omega)) (fitD (acc2.length + 35) (by dsimp only [Mmax]; omega))
    set acc3 := acc2 ++ fEk; have hacc3 : acc3.length ≤ 43 := by simp [acc3, hfEk_len]; omega
    have s4 := segIk_det (spec := spec) (M := M) dst (oN + 307) hb4 fp hp hb0 m0 q0 acc3 L hw hfp
      (fitP (acc3.length + 35) (by dsimp only [Mmax]; omega)) (fitD (acc3.length + 35) (by dsimp only [Mmax]; omega))
    set acc4 := acc3 ++ fIk; have hacc4 : acc4.length ≤ 78 := by simp [acc4, hfIk_len]; omega
    have s5 := segInner_det (spec := spec) (M := M) dst (oN + 465) hb5 fp hp hb0 m0 q0 acc4 vInner L hvInner hw hfp
      (fitP (acc4.length + 1 + vInner.length + inner.length) (by have := hvInner.2; dsimp only [Mmax]; omega))
      (fitD (acc4.length + 1 + vInner.length + inner.length) (by have := hvInner.2; dsimp only [Mmax]; omega))
    set acc5 := acc4 ++ fIn; have hacc5 : acc5.length ≤ 81 + inner.length / 128 + inner.length := by
      simp [acc5, hfIn_len]; have := hvInner.2; omega
    have s6 := segRegId_det (spec := spec) (M := M) dst (oN + 588) hb6 fp hp hb0 m0 q0 acc5 vReg L hvReg hw hfp
      (fitP (acc5.length + 6) (by dsimp only [Mmax]; omega)) (fitD (acc5.length + 6) (by dsimp only [Mmax]; omega))
    set acc6 := acc5 ++ fReg; have hacc6 : acc6.length ≤ 87 + inner.length / 128 + inner.length := by simp [acc6]; omega
    have s7 := segSpk_det (spec := spec) (M := M) dst (oN + 655) hb7 fp hp hb0 m0 q0 acc6 vSpk L hvSpk hw hfp
      (fitP (acc6.length + 6) (by dsimp only [Mmax]; omega)) (fitD (acc6.length + 6) (by dsimp only [Mmax]; omega))
    set acc7 := acc6 ++ fSpk; have hacc7 : acc7.length ≤ 93 + inner.length / 128 + inner.length := by simp [acc7]; omega
    have s8 := segPqspk_det (spec := spec) (M := M) dst (oN + 732) hb8 fp hp hb0 m0 q0 acc7 vPqspk L hvPqspk hw hfp
      (fitP (acc7.length + 6) (by dsimp only [Mmax]; omega)) (fitD (acc7.length + 6) (by dsimp only [Mmax]; omega))
    set acc8 := acc7 ++ fPq; have hacc8 : acc8.length ≤ 99 + inner.length / 128 + inner.length := by simp [acc8]; omega
    have s9 := segKemCt_det (spec := spec) (M := M) dst (oN + 815) hb9 fp hp hb0 m0 q0 acc8 L hw hfp
      (fitP (acc8.length + 1572) (by dsimp only [Mmax]; omega)) (fitD (acc8.length + 1572) (by dsimp only [Mmax]; omega))
    have hfull_eq : acc8 ++ fKem = full := by
      simp only [acc8, acc7, acc6, acc5, acc4, acc3, acc2, acc1, fOpk, fEk, fIk, fIn, fReg, fSpk,
        fPq, fKem, full, List.append_assoc, List.cons_append, List.nil_append]
    dsimp only at s9; rw [hfull_eq] at s9
    have hfull_len : full.length ≤ Mmax := by rw [← hfull_eq, List.length_append, hfKem_len]; dsimp only [Mmax]; omega
    have s10 := closeClamp_det (spec := spec) (M := M) C dst (oN + 1011) hb10 fp hp hb0 m0 q0 full hw
      (by have := L.hdst; omega) L.hhb hfC (fits_mono hM_fit (by omega))
      (fits_mono hM_hd (by have := Nat.div_le_div_right (c := w) (show 9 * full.length ≤ 9 * Mmax by omega); omega))
    have c10 := detSeqEx (detSeqEx (detSeqEx (detSeqEx (detSeqEx (detSeqEx (detSeqEx (detSeqEx (detSeqEx (detSeqEx
      s0 s1 rfl rfl le_rfl) s2 rfl rfl le_rfl) s3 rfl rfl le_rfl) s4 rfl rfl le_rfl)
      s5 rfl rfl le_rfl) s6 rfl rfl le_rfl) s7 rfl rfl le_rfl) s8 rfl rfl le_rfl)
      s9 rfl rfl le_rfl) s10 rfl rfl (t := 38 * inner.length + 32 * (inner.length / 128) + 65900) (by omega)
    have hI := iteFalse (L := 1049)
      (Pre := fun c => ProPre fp hp m0 q0 f0 c ∧ c.data.regs u2 = 9 * inner.length + 1 ∧ c.data.regs u5 = 1)
      hbI (fun _ _ h => by simpa [TailPost, BlobAt] using h) c10
      (fun _ _ ⟨_, hu2, hu5⟩ => by simp [condHolds, hu2, hu5, hIn])
      (fun _ _ ⟨hp0, _, _⟩ => by simpa [ProPre] using hp0) (by omega) (by simp) (by simp)
    rw [show out = full.take C by simp [out, hIn]]
    exact detSeqEx hG hI rfl (by omega) (by unfold wrapPreKeyExtra; omega)

end Segments

end Computational.Proofs.WordRAM.Compile.Templates.WrapPreKey
