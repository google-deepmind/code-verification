/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import BugInjection.Proofs.Spec.CliExec.FastState
public import BugInjection.Proofs.Spec.CliExec.FastEvalAes
public import BugInjection.Proofs.Spec.CliExec.FastEvalAlu
public import BugInjection.Proofs.Spec.CliExec.FastEvalScalar
public import BugInjection.Proofs.Spec.CliExec.FastEvalSimd

/-!
# Closure-Free LSE Atomics, Hardware AES/SHA, and Extended NEON Evaluators

Implements `FastState` evaluators and `Arm64.execInstWithSvc` soundness proofs for:
- LSE atomics (`cas`, `atomicRmw`) and `ldapr` / literal loads;
- Hardware AES (`aes`: `AESE`, `AESD`, `AESMC`, `AESIMC`);
- Hardware SHA-1/SHA-256/SHA-512/SHA-3 (`cryptoSha2Reg`, `cryptoSha3Reg`, `cryptoSha512Reg2`,
  `cryptoSha512Reg3`, `cryptoSha3FourReg`, `cryptoXar`);
- NEON `simdExt`, `simdTbl`, `simdPermute`, `simdThreeDiff`, `simdLdSt1Single`, `simdLdSt1Multi`,
  `simdLdStMulti`, `simdLd1r`, and scalar SIMD `simdAddpScalar`, `simdDupScalar`, `simdShlScalar`;
- Closure-free extensions `fastEvalSimdThreeSameExt` and `fastEvalSimdTwoRegMiscExt`.
-/

@[expose] public section

set_option autoImplicit false

namespace Symbolic.BugInjection.Proofs.CliExec.FastEval

open Arm64 Arm64.Mem
open Symbolic.BugInjection.Proofs.CliExec.RadixMem
open Symbolic.BugInjection.Proofs.CliExec.FastState
open Symbolic.BugInjection.Proofs.CliExec.FastEvalAes (fastEvalAesOp fastEvalAesOp_eq)
open Symbolic.BugInjection.Proofs.CliExec.FastEvalScalar

/-! ## LSE Atomics and Literal / RCpc Loads -/

def fastExecCas (sz : MemWidth) (rs rn rt : Reg) (fs : FastState) : Option FastState :=
  if !fastCheckRegSPAligned fs rn then
    none
  else
    let ea := fs.readReg64 rn
    if !sz.isAligned ea then
      none
    else if !(fs.mem.canRead ea sz.bytes && fs.mem.canWrite ea sz.bytes) then
      none
    else
      let w : Width := match sz with | .X64 => .W64 | _ => .W32
      let old := fs.mem.readSized sz false ea
      let rsv := fs.readReg64 rs
      let expected : BitVec 64 :=
        match sz with
        | .B8 => (rsv.truncate 8).zeroExtend 64
        | .H16 => (rsv.truncate 16).zeroExtend 64
        | .W32 => (rsv.truncate 32).zeroExtend 64
        | .X64 => rsv
      let fs1 := if old == expected then fs.setMem (fs.mem.writeSized sz ea (fs.readReg64 rt)) else fs
      some (fs1.writeReg w rs old).advancePC

theorem fastExecCas_sound {fs fs' : FastState} {s : State} (h : fs.Agrees s)
    (svc : State → State) {sz : MemWidth} {acq rel : Bool} {rs rn rt : Reg}
    (heval : fastExecCas sz rs rn rt fs = some fs') :
    fs'.Agrees (execInstWithSvc svc (.cas sz acq rel rs rn rt) s) := by
  unfold fastExecCas at heval
  rw [fastCheckRegSPAligned_eq h, FastState.readReg64_eq h rn] at heval
  simp only [execInstWithSvc]
  cases hsp : checkRegSPAligned s rn
  · simp [hsp] at heval
  · simp only [hsp, Bool.not_true, Bool.false_eq_true, ↓reduceIte] at heval ⊢
    cases hal : sz.isAligned (s.readReg64 rn)
    · simp [hal] at heval
    · simp only [hal, Bool.not_true, Bool.false_eq_true, ↓reduceIte] at heval ⊢
      rw [FastMem.canRead_eq h.mem, FastMem.canWrite_eq h.mem] at heval
      cases hperm : (s.mem.canRead (s.readReg64 rn) sz.bytes &&
          s.mem.canWrite (s.readReg64 rn) sz.bytes)
      · simp [hperm] at heval
      · simp only [hperm, Bool.not_true, Bool.false_eq_true, ↓reduceIte,
          Option.some.injEq] at heval ⊢
        subst heval
        rw [FastMem.readSized_eq h.mem, FastState.readReg64_eq h rs, FastState.readReg64_eq h rt]
        have hcond : ∀ (c : Bool),
            (if c then fs.setMem (fs.mem.writeSized sz (s.readReg64 rn) (s.readReg64 rt)) else fs).Agrees
              (if c then s.setMem (s.mem.writeSized sz (s.readReg64 rn) (s.readReg64 rt)) else s) := by
          intro c; cases c
          · exact h
          · exact writeSized_setMem_agrees h sz _ _
        exact FastState.advancePC_agrees (FastState.writeReg_agrees (hcond _) _ rs _)

def fastExecAtomicRmw (op : AtomicOp) (sz : MemWidth) (rs rn rt : Reg) (fs : FastState) :
    Option FastState :=
  if !fastCheckRegSPAligned fs rn then
    none
  else
    let ea := fs.readReg64 rn
    if !sz.isAligned ea then
      none
    else if !(fs.mem.canRead ea sz.bytes && fs.mem.canWrite ea sz.bytes) then
      none
    else
      let w : Width := match sz with | .X64 => .W64 | _ => .W32
      let old := fs.mem.readSized sz false ea
      let new := evalAtomicOp op sz old (fs.readReg64 rs)
      some (((fs.setMem (fs.mem.writeSized sz ea new)).writeReg w rt old).advancePC)

theorem fastExecAtomicRmw_sound {fs fs' : FastState} {s : State} (h : fs.Agrees s)
    (svc : State → State) {op : AtomicOp} {sz : MemWidth} {acq rel : Bool} {rs rn rt : Reg}
    (heval : fastExecAtomicRmw op sz rs rn rt fs = some fs') :
    fs'.Agrees (execInstWithSvc svc (.atomicRmw op sz acq rel rs rn rt) s) := by
  unfold fastExecAtomicRmw at heval
  rw [fastCheckRegSPAligned_eq h, FastState.readReg64_eq h rn] at heval
  simp only [execInstWithSvc]
  cases hsp : checkRegSPAligned s rn
  · simp [hsp] at heval
  · simp only [hsp, Bool.not_true, Bool.false_eq_true, ↓reduceIte] at heval ⊢
    cases hal : sz.isAligned (s.readReg64 rn)
    · simp [hal] at heval
    · simp only [hal, Bool.not_true, Bool.false_eq_true, ↓reduceIte] at heval ⊢
      rw [FastMem.canRead_eq h.mem, FastMem.canWrite_eq h.mem] at heval
      cases hperm : (s.mem.canRead (s.readReg64 rn) sz.bytes &&
          s.mem.canWrite (s.readReg64 rn) sz.bytes)
      · simp [hperm] at heval
      · simp only [hperm, Bool.not_true, Bool.false_eq_true, ↓reduceIte,
          Option.some.injEq] at heval ⊢
        subst heval
        rw [FastMem.readSized_eq h.mem, FastState.readReg64_eq h rs]
        exact FastState.advancePC_agrees
          (FastState.writeReg_agrees (writeSized_setMem_agrees h sz _ _) _ rt _)

def fastExecLdapr (sz : MemWidth) (rn rt : Reg) (fs : FastState) : Option FastState :=
  if !fastCheckRegSPAligned fs rn then
    none
  else
    let ea := fs.readReg64 rn
    if !sz.isAligned ea then
      none
    else if !fs.mem.canRead ea sz.bytes then
      none
    else
      let w : Width := match sz with | .X64 => .W64 | _ => .W32
      some (fs.writeReg w rt (fs.mem.readSized sz false ea)).advancePC

theorem fastExecLdapr_sound {fs fs' : FastState} {s : State} (h : fs.Agrees s)
    (svc : State → State) {sz : MemWidth} {rn rt : Reg}
    (heval : fastExecLdapr sz rn rt fs = some fs') :
    fs'.Agrees (execInstWithSvc svc (.ldapr sz rn rt) s) := by
  unfold fastExecLdapr at heval
  rw [fastCheckRegSPAligned_eq h, FastState.readReg64_eq h rn] at heval
  simp only [execInstWithSvc]
  cases hsp : checkRegSPAligned s rn
  · simp [hsp] at heval
  · simp only [hsp, Bool.not_true, Bool.false_eq_true, ↓reduceIte] at heval ⊢
    cases hal : sz.isAligned (s.readReg64 rn)
    · simp [hal] at heval
    · simp only [hal, Bool.not_true, Bool.false_eq_true, ↓reduceIte] at heval ⊢
      rw [FastMem.canRead_eq h.mem] at heval
      cases hcr : s.mem.canRead (s.readReg64 rn) sz.bytes
      · simp [hcr] at heval
      · simp only [hcr, Bool.not_true, Bool.false_eq_true, ↓reduceIte,
          Option.some.injEq] at heval ⊢
        subst heval
        rw [FastMem.readSized_eq h.mem]
        exact FastState.advancePC_agrees (FastState.writeReg_agrees h _ rt _)

def fastExecLdrLit (w : Width) (signed : Bool) (rt : Reg) (offset : BitVec 64)
    (fs : FastState) : Option FastState :=
  let sz : MemWidth := if signed then .W32 else (w : MemWidth)
  let ea := fs.pc + offset
  if !fs.mem.canRead ea sz.bytes then
    none
  else
    let val := fs.mem.readSized sz signed ea
    some (fs.writeReg w rt val).advancePC

theorem fastExecLdrLit_sound {fs fs' : FastState} {s : State} (h : fs.Agrees s)
    (svc : State → State) {w : Width} {signed : Bool} {rt : Reg} {offset : BitVec 64}
    (heval : fastExecLdrLit w signed rt offset fs = some fs') :
    fs'.Agrees (execInstWithSvc svc (.ldrLit w signed rt offset) s) := by
  unfold fastExecLdrLit at heval
  dsimp only at heval
  rw [h.pc, FastMem.canRead_eq h.mem] at heval
  simp only [execInstWithSvc, execLdrLit]
  cases hcr : s.mem.canRead (s.pc + offset) (if signed then MemWidth.W32 else (w : MemWidth)).bytes
  · simp [hcr] at heval
  · simp only [hcr, Bool.not_true, Bool.false_eq_true, ↓reduceIte, Option.some.injEq] at heval ⊢
    subst heval
    rw [FastMem.readSized_eq h.mem]
    exact FastState.advancePC_agrees (FastState.writeReg_agrees h w rt _)

def fastExecLdrSimdLit (sz : SimdMemSize) (vt : BitVec 5) (offset : BitVec 64)
    (fs : FastState) : Option FastState :=
  let ea := fs.pc + offset
  if !fs.mem.canRead ea sz.bytes then
    none
  else
    some (fs.writeVReg128 vt (fs.mem.readSimdSized sz ea)).advancePC

theorem fastExecLdrSimdLit_sound {fs fs' : FastState} {s : State} (h : fs.Agrees s)
    (svc : State → State) {sz : SimdMemSize} {vt : BitVec 5} {offset : BitVec 64}
    (heval : fastExecLdrSimdLit sz vt offset fs = some fs') :
    fs'.Agrees (execInstWithSvc svc (.ldrSimdLit sz vt offset) s) := by
  unfold fastExecLdrSimdLit at heval
  dsimp only at heval
  rw [h.pc, FastMem.canRead_eq h.mem] at heval
  simp only [execInstWithSvc]
  cases hcr : s.mem.canRead (s.pc + offset) sz.bytes
  · simp [hcr] at heval
  · simp only [hcr, Bool.not_true, Bool.false_eq_true, ↓reduceIte, Option.some.injEq] at heval ⊢
    subst heval
    rw [FastMem.readSimdSized_eq h.mem]
    exact FastState.advancePC_agrees (FastState.writeVReg128_agrees h vt _)

/-! ## Hardware AES and SHA-1 / SHA-256 / SHA-512 / SHA-3 -/

def fastExecAes (op : AesOp) (vd vn : BitVec 5) (fs : FastState) : Option FastState :=
  some (fs.writeVReg128 vd (fastEvalAesOp op (fs.readVReg128 vd) (fs.readVReg128 vn))).advancePC

theorem fastExecAes_sound {fs fs' : FastState} {s : State} (h : fs.Agrees s)
    (svc : State → State) {op : AesOp} {vd vn : BitVec 5}
    (heval : fastExecAes op vd vn fs = some fs') :
    fs'.Agrees (execInstWithSvc svc (.aes op vd vn) s) := by
  simp only [fastExecAes, Option.some.injEq] at heval
  subst heval
  simp only [execInstWithSvc, FastState.readVReg128_eq h vd, FastState.readVReg128_eq h vn,
    fastEvalAesOp_eq]
  exact FastState.advancePC_agrees (FastState.writeVReg128_agrees h vd _)

def fastExecCryptoSha2Reg (opcode : BitVec 5) (rn rd : BitVec 5) (fs : FastState) :
    Option FastState :=
  fastApplySimdResult fs rd (evalCryptoSha2Reg opcode (fs.readVReg128 rd) (fs.readVReg128 rn))

theorem fastExecCryptoSha2Reg_sound {fs fs' : FastState} {s : State} (h : fs.Agrees s)
    (svc : State → State) {opcode : BitVec 5} {rn rd : BitVec 5}
    (heval : fastExecCryptoSha2Reg opcode rn rd fs = some fs') :
    fs'.Agrees (execInstWithSvc svc (.cryptoSha2Reg opcode rn rd) s) := by
  unfold fastExecCryptoSha2Reg at heval
  rw [FastState.readVReg128_eq h rd, FastState.readVReg128_eq h rn] at heval
  simp only [execInstWithSvc]
  exact fastApplySimdResult_sound h rd _ heval

def fastExecCryptoSha3Reg (opcode : BitVec 3) (rm rn rd : BitVec 5) (fs : FastState) :
    Option FastState :=
  fastApplySimdResult fs rd
    (evalCryptoSha3Reg opcode (fs.readVReg128 rd) (fs.readVReg128 rn) (fs.readVReg128 rm))

theorem fastExecCryptoSha3Reg_sound {fs fs' : FastState} {s : State} (h : fs.Agrees s)
    (svc : State → State) {opcode : BitVec 3} {rm rn rd : BitVec 5}
    (heval : fastExecCryptoSha3Reg opcode rm rn rd fs = some fs') :
    fs'.Agrees (execInstWithSvc svc (.cryptoSha3Reg opcode rm rn rd) s) := by
  unfold fastExecCryptoSha3Reg at heval
  rw [FastState.readVReg128_eq h rd, FastState.readVReg128_eq h rn,
    FastState.readVReg128_eq h rm] at heval
  simp only [execInstWithSvc]
  exact fastApplySimdResult_sound h rd _ heval

def fastExecCryptoSha512Reg2 (rn rd : BitVec 5) (fs : FastState) : Option FastState :=
  some (fs.writeVReg128 rd
    (evalCryptoSha512Reg2 (fs.readVReg128 rd) (fs.readVReg128 rn))).advancePC

theorem fastExecCryptoSha512Reg2_sound {fs fs' : FastState} {s : State} (h : fs.Agrees s)
    (svc : State → State) {rn rd : BitVec 5}
    (heval : fastExecCryptoSha512Reg2 rn rd fs = some fs') :
    fs'.Agrees (execInstWithSvc svc (.cryptoSha512Reg2 rn rd) s) := by
  simp only [fastExecCryptoSha512Reg2, Option.some.injEq] at heval
  subst heval
  simp only [execInstWithSvc, FastState.readVReg128_eq h rd, FastState.readVReg128_eq h rn]
  exact FastState.advancePC_agrees (FastState.writeVReg128_agrees h rd _)

def fastExecCryptoSha512Reg3 (opcode : BitVec 2) (rm rn rd : BitVec 5) (fs : FastState) :
    Option FastState :=
  some (fs.writeVReg128 rd
    (evalCryptoSha512Reg3 opcode (fs.readVReg128 rd) (fs.readVReg128 rn) (fs.readVReg128 rm))).advancePC

theorem fastExecCryptoSha512Reg3_sound {fs fs' : FastState} {s : State} (h : fs.Agrees s)
    (svc : State → State) {opcode : BitVec 2} {rm rn rd : BitVec 5}
    (heval : fastExecCryptoSha512Reg3 opcode rm rn rd fs = some fs') :
    fs'.Agrees (execInstWithSvc svc (.cryptoSha512Reg3 opcode rm rn rd) s) := by
  simp only [fastExecCryptoSha512Reg3, Option.some.injEq] at heval
  subst heval
  simp only [execInstWithSvc, FastState.readVReg128_eq h rd, FastState.readVReg128_eq h rn,
    FastState.readVReg128_eq h rm]
  exact FastState.advancePC_agrees (FastState.writeVReg128_agrees h rd _)

def fastExecCryptoSha3FourReg (isBcax : Bool) (rm ra rn rd : BitVec 5) (fs : FastState) :
    Option FastState :=
  some (fs.writeVReg128 rd
    (evalCryptoSha3FourReg isBcax (fs.readVReg128 rn) (fs.readVReg128 rm) (fs.readVReg128 ra))).advancePC

theorem fastExecCryptoSha3FourReg_sound {fs fs' : FastState} {s : State} (h : fs.Agrees s)
    (svc : State → State) {isBcax : Bool} {rm ra rn rd : BitVec 5}
    (heval : fastExecCryptoSha3FourReg isBcax rm ra rn rd fs = some fs') :
    fs'.Agrees (execInstWithSvc svc (.cryptoSha3FourReg isBcax rm ra rn rd) s) := by
  simp only [fastExecCryptoSha3FourReg, Option.some.injEq] at heval
  subst heval
  simp only [execInstWithSvc, FastState.readVReg128_eq h rn, FastState.readVReg128_eq h rm,
    FastState.readVReg128_eq h ra]
  exact FastState.advancePC_agrees (FastState.writeVReg128_agrees h rd _)

def fastExecCryptoXar (rm : BitVec 5) (imm6 : BitVec 6) (rn rd : BitVec 5) (fs : FastState) :
    Option FastState :=
  some (fs.writeVReg128 rd
    (evalCryptoXar imm6 (fs.readVReg128 rn) (fs.readVReg128 rm))).advancePC

theorem fastExecCryptoXar_sound {fs fs' : FastState} {s : State} (h : fs.Agrees s)
    (svc : State → State) {rm : BitVec 5} {imm6 : BitVec 6} {rn rd : BitVec 5}
    (heval : fastExecCryptoXar rm imm6 rn rd fs = some fs') :
    fs'.Agrees (execInstWithSvc svc (.cryptoXar rm imm6 rn rd) s) := by
  simp only [fastExecCryptoXar, Option.some.injEq] at heval
  subst heval
  simp only [execInstWithSvc, FastState.readVReg128_eq h rn, FastState.readVReg128_eq h rm]
  exact FastState.advancePC_agrees (FastState.writeVReg128_agrees h rd _)

/-! ## NEON `EXT`, `TBL`/`TBX`, `Permute`, `ThreeDiff`, and Scalar SIMD -/

def fastExecSimdExt (q : Bool) (rm : BitVec 5) (imm4 : BitVec 4) (rn rd : BitVec 5)
    (fs : FastState) : Option FastState :=
  if !q && imm4.getLsbD 3 then
    none
  else
    let vn := fs.readVReg128 rn
    let vm := fs.readVReg128 rm
    let idx := imm4.toNat
    if q then
      let pair256 : BitVec 256 := vm ++ vn
      let res128 : BitVec 128 := (pair256 >>> (idx * 8)).truncate 128
      some (fs.writeVReg128 rd res128).advancePC
    else
      let pair128 : BitVec 128 := (vm.truncate 64) ++ (vn.truncate 64)
      let res64 : BitVec 64 := (pair128 >>> (idx * 8)).truncate 64
      some (fs.writeVReg64 rd res64).advancePC

theorem fastExecSimdExt_sound {fs fs' : FastState} {s : State} (h : fs.Agrees s)
    (svc : State → State) {q : Bool} {rm : BitVec 5} {imm4 : BitVec 4} {rn rd : BitVec 5}
    (heval : fastExecSimdExt q rm imm4 rn rd fs = some fs') :
    fs'.Agrees (execInstWithSvc svc (.simdExt q rm imm4 rn rd) s) := by
  unfold fastExecSimdExt at heval
  rw [FastState.readVReg128_eq h rn, FastState.readVReg128_eq h rm] at heval
  simp only [execInstWithSvc]
  by_cases hbad : (!q && imm4.getLsbD 3) = true
  · simp only [hbad, ↓reduceIte] at heval; cases heval
  · simp only [hbad, Bool.false_eq_true, ↓reduceIte] at heval ⊢
    cases q
    · simp only [Bool.false_eq_true, ↓reduceIte, Option.some.injEq] at heval ⊢
      subst heval
      exact FastState.advancePC_agrees (writeVReg64_agrees h rd _)
    · simp only [↓reduceIte, Option.some.injEq] at heval ⊢
      subst heval
      exact FastState.advancePC_agrees (FastState.writeVReg128_agrees h rd _)

def fastExecSimdTbl (q : Bool) (rm : BitVec 5) (len : BitVec 2) (isTbx : Bool)
    (rn rd : BitVec 5) (fs : FastState) : Option FastState :=
  let nTbl := len.toNat + 1
  let tblByte (i : Nat) : BitVec 128 :=
    ((fs.readVReg128 (rn + BitVec.ofNat 5 (i / 16))) >>> ((i % 16) * 8)) &&& 0xff#128
  let idxV := fs.readVReg128 rm
  let vd := fs.readVReg128 rd
  let elems := if q then 16 else 8
  let res : BitVec 128 :=
    fastRangeLoop 0 elems 0#128 fun i acc =>
      let idx := ((idxV >>> (i * 8)) &&& 0xff#128).toNat
      let b : BitVec 128 :=
        if idx < 16 * nTbl then tblByte idx
        else if isTbx then (vd >>> (i * 8)) &&& 0xff#128 else 0#128
      acc ||| (b <<< (i * 8))
  some (fs.writeVReg128 rd res).advancePC

theorem fastExecSimdTbl_sound {fs fs' : FastState} {s : State} (h : fs.Agrees s)
    (svc : State → State) {q : Bool} {rm : BitVec 5} {len : BitVec 2} {isTbx : Bool}
    {rn rd : BitVec 5}
    (heval : fastExecSimdTbl q rm len isTbx rn rd fs = some fs') :
    fs'.Agrees (execInstWithSvc svc (.simdTbl q rm len isTbx rn rd) s) := by
  unfold fastExecSimdTbl at heval
  simp only [fastRangeLoop_eq_forIn, Option.some.injEq] at heval
  subst heval
  simp only [execInstWithSvc, FastState.readVReg128_eq h]
  exact FastState.advancePC_agrees (FastState.writeVReg128_agrees h rd _)

def fastExecSimdPermute (q : Bool) (size : BitVec 2) (rm : BitVec 5) (opcode : BitVec 3)
    (rn rd : BitVec 5) (fs : FastState) : Option FastState :=
  if (opcode == 0b001#3 || opcode == 0b101#3 || opcode == 0b011#3 || opcode == 0b111#3) &&
      !(size == 0b11#2 && !q) then
    let vn := fs.readVReg128 rn
    let vm := fs.readVReg128 rm
    let esize := 8 <<< size.toNat
    let numLanes := (if q then 128 else 64) / esize
    let halfLanes := numLanes / 2
    let res : BitVec 128 :=
      if opcode == 0b001#3 then
        fastRangeLoop 0 halfLanes 0#128 fun i acc =>
          let e0 := getSimdLane vn esize (2 * i)
          let e1 := getSimdLane vm esize (2 * i)
          (acc ||| (e0 <<< (i * esize))) ||| (e1 <<< ((halfLanes + i) * esize))
      else if opcode == 0b101#3 then
        fastRangeLoop 0 halfLanes 0#128 fun i acc =>
          let e0 := getSimdLane vn esize (2 * i + 1)
          let e1 := getSimdLane vm esize (2 * i + 1)
          (acc ||| (e0 <<< (i * esize))) ||| (e1 <<< ((halfLanes + i) * esize))
      else if opcode == 0b011#3 then
        fastRangeLoop 0 halfLanes 0#128 fun i acc =>
          let e0 := getSimdLane vn esize i
          let e1 := getSimdLane vm esize i
          (acc ||| (e0 <<< ((2 * i) * esize))) ||| (e1 <<< ((2 * i + 1) * esize))
      else
        fastRangeLoop 0 halfLanes 0#128 fun i acc =>
          let e0 := getSimdLane vn esize (halfLanes + i)
          let e1 := getSimdLane vm esize (halfLanes + i)
          (acc ||| (e0 <<< ((2 * i) * esize))) ||| (e1 <<< ((2 * i + 1) * esize))
    some (fs.writeVReg128 rd res).advancePC
  else if (opcode == 0b010#3 || opcode == 0b110#3) && !(size == 0b11#2 && !q) then
    let vn := fs.readVReg128 rn
    let vm := fs.readVReg128 rm
    let esize := 8 <<< size.toNat
    let pairs := ((if q then 128 else 64) / esize) / 2
    let part := if opcode == 0b110#3 then 1 else 0
    let res : BitVec 128 :=
      fastRangeLoop 0 pairs 0#128 fun p acc =>
        (acc ||| (getSimdLane vn esize (2 * p + part) <<< ((2 * p) * esize))) |||
          (getSimdLane vm esize (2 * p + part) <<< ((2 * p + 1) * esize))
    some (fs.writeVReg128 rd res).advancePC
  else
    none

theorem fastExecSimdPermute_sound {fs fs' : FastState} {s : State} (h : fs.Agrees s)
    (svc : State → State) {q : Bool} {size : BitVec 2} {rm : BitVec 5} {opcode : BitVec 3}
    {rn rd : BitVec 5}
    (heval : fastExecSimdPermute q size rm opcode rn rd fs = some fs') :
    fs'.Agrees (execInstWithSvc svc (.simdPermute q size rm opcode rn rd) s) := by
  unfold fastExecSimdPermute at heval
  simp only [fastRangeLoop_eq_forIn] at heval
  rw [FastState.readVReg128_eq h rn, FastState.readVReg128_eq h rm] at heval
  simp only [execInstWithSvc]
  by_cases h1 : (((opcode == 0b001#3 || opcode == 0b101#3 || opcode == 0b011#3 ||
      opcode == 0b111#3) && !(size == 0b11#2 && !q))) = true
  · simp only [h1, ↓reduceIte, Option.some.injEq] at heval ⊢
    subst heval
    by_cases ha : (opcode == 0b001#3) = true
    · simp only [ha, ↓reduceIte]
      exact FastState.advancePC_agrees (FastState.writeVReg128_agrees h rd _)
    · simp only [ha, Bool.false_eq_true, ↓reduceIte]
      by_cases hb : (opcode == 0b101#3) = true
      · simp only [hb, ↓reduceIte]
        exact FastState.advancePC_agrees (FastState.writeVReg128_agrees h rd _)
      · simp only [hb, Bool.false_eq_true, ↓reduceIte]
        by_cases hc : (opcode == 0b011#3) = true
        · simp only [hc, ↓reduceIte]
          exact FastState.advancePC_agrees (FastState.writeVReg128_agrees h rd _)
        · simp only [hc, Bool.false_eq_true, ↓reduceIte]
          exact FastState.advancePC_agrees (FastState.writeVReg128_agrees h rd _)
  · simp only [h1, Bool.false_eq_true, ↓reduceIte] at heval ⊢
    by_cases h2 : ((opcode == 0b010#3 || opcode == 0b110#3) && !(size == 0b11#2 && !q)) = true
    · simp only [h2, ↓reduceIte, Option.some.injEq] at heval ⊢
      subst heval
      exact FastState.advancePC_agrees (FastState.writeVReg128_agrees h rd _)
    · simp only [h2, Bool.false_eq_true, ↓reduceIte] at heval; cases heval

def fastExecSimdThreeDiff (q u : Bool) (size : BitVec 2) (rm : BitVec 5) (opcode : BitVec 4)
    (rn rd : BitVec 5) (fs : FastState) : Option FastState :=
  if !validSimdThreeDiff size opcode then
    none
  else
    some (fs.writeVReg128 rd
      (evalSimdThreeDiff q u size opcode
        (fs.readVReg128 rd) (fs.readVReg128 rn) (fs.readVReg128 rm))).advancePC

theorem fastExecSimdThreeDiff_sound {fs fs' : FastState} {s : State} (h : fs.Agrees s)
    (svc : State → State) {q u : Bool} {size : BitVec 2} {rm : BitVec 5} {opcode : BitVec 4}
    {rn rd : BitVec 5}
    (heval : fastExecSimdThreeDiff q u size rm opcode rn rd fs = some fs') :
    fs'.Agrees (execInstWithSvc svc (.simdThreeDiff q u size rm opcode rn rd) s) := by
  unfold fastExecSimdThreeDiff at heval
  rw [FastState.readVReg128_eq h rd, FastState.readVReg128_eq h rn,
    FastState.readVReg128_eq h rm] at heval
  simp only [execInstWithSvc]
  cases hv : validSimdThreeDiff size opcode
  · simp [hv] at heval
  · simp only [hv, Bool.not_true, Bool.false_eq_true, ↓reduceIte, Option.some.injEq] at heval ⊢
    subst heval
    exact FastState.advancePC_agrees (FastState.writeVReg128_agrees h rd _)

def fastExecSimdAddpScalar (rn rd : BitVec 5) (fs : FastState) : Option FastState :=
  let vn := fs.readVReg128 rn
  some (fs.writeVReg64 rd (vn.extractLsb' 0 64 + vn.extractLsb' 64 64)).advancePC

theorem fastExecSimdAddpScalar_sound {fs fs' : FastState} {s : State} (h : fs.Agrees s)
    (svc : State → State) {rn rd : BitVec 5}
    (heval : fastExecSimdAddpScalar rn rd fs = some fs') :
    fs'.Agrees (execInstWithSvc svc (.simdAddpScalar rn rd) s) := by
  simp only [fastExecSimdAddpScalar, Option.some.injEq] at heval
  subst heval
  simp only [execInstWithSvc, FastState.readVReg128_eq h rn]
  exact FastState.advancePC_agrees (writeVReg64_agrees h rd _)

def fastExecSimdDupScalar (imm5 : BitVec 5) (rn rd : BitVec 5) (fs : FastState) :
    Option FastState :=
  if imm5.extractLsb' 0 4 == 0#4 then
    none
  else
    some (fs.writeVReg128 rd (evalSimdDupScalar imm5 (fs.readVReg128 rn))).advancePC

theorem fastExecSimdDupScalar_sound {fs fs' : FastState} {s : State} (h : fs.Agrees s)
    (svc : State → State) {imm5 : BitVec 5} {rn rd : BitVec 5}
    (heval : fastExecSimdDupScalar imm5 rn rd fs = some fs') :
    fs'.Agrees (execInstWithSvc svc (.simdDupScalar imm5 rn rd) s) := by
  unfold fastExecSimdDupScalar at heval
  rw [FastState.readVReg128_eq h rn] at heval
  simp only [execInstWithSvc]
  by_cases h0 : (imm5.extractLsb' 0 4 == 0#4) = true
  · simp [h0] at heval
  · simp only [h0, Bool.false_eq_true, ↓reduceIte, Option.some.injEq] at heval ⊢
    subst heval
    exact FastState.advancePC_agrees (FastState.writeVReg128_agrees h rd _)

def fastExecSimdShlScalar (shift : BitVec 6) (rn rd : BitVec 5) (fs : FastState) :
    Option FastState :=
  some (fs.writeVReg64 rd (fs.readVReg64 rn <<< shift.toNat)).advancePC

theorem fastExecSimdShlScalar_sound {fs fs' : FastState} {s : State} (h : fs.Agrees s)
    (svc : State → State) {shift : BitVec 6} {rn rd : BitVec 5}
    (heval : fastExecSimdShlScalar shift rn rd fs = some fs') :
    fs'.Agrees (execInstWithSvc svc (.simdShlScalar shift rn rd) s) := by
  simp only [fastExecSimdShlScalar, Option.some.injEq] at heval
  subst heval
  simp only [execInstWithSvc, readVReg64_eq h rn]
  exact FastState.advancePC_agrees (writeVReg64_agrees h rd _)

/-! ## NEON Structure Loads and Stores (`LD1`/`ST1`, `LD2`–`LD4`/`ST2`–`ST4`, `LD1R`) -/

def fastSimdStoreRegs (sz : SimdMemSize) (rd : BitVec 5 → BitVec 128) :
    Nat → BitVec 5 → BitVec 64 → FastMem → FastMem
  | 0, _, _, fm => fm
  | k + 1, vt, ea, fm =>
    fastSimdStoreRegs sz rd k (vt + 1#5) (ea + BitVec.ofNat 64 sz.bytes)
      (fm.writeSimdSized sz ea (rd vt))

theorem fastSimdStoreRegs_agrees (sz : SimdMemSize) {rdF rdS : BitVec 5 → BitVec 128}
    (hrd : ∀ r, rdF r = rdS r) :
    ∀ (k : Nat) (vt : BitVec 5) (ea : BitVec 64) {fm : FastMem} {m : Memory},
      fm.Agrees m →
      (fastSimdStoreRegs sz rdF k vt ea fm).Agrees (simdStoreRegs sz rdS k vt ea m)
  | 0, _, _, _, _, hm => hm
  | k + 1, vt, ea, fm, m, hm => by
    simp only [fastSimdStoreRegs, simdStoreRegs, hrd vt]
    exact fastSimdStoreRegs_agrees sz hrd k (vt + 1#5) (ea + BitVec.ofNat 64 sz.bytes)
      (FastMem.writeSimdSized_agrees hm sz ea (rdS vt))

def fastSimdLoadRegs (sz : SimdMemSize) (fm : FastMem) :
    Nat → BitVec 5 → BitVec 64 → FastState → FastState
  | 0, _, _, fs => fs
  | k + 1, vt, ea, fs =>
    fastSimdLoadRegs sz fm k (vt + 1#5) (ea + BitVec.ofNat 64 sz.bytes)
      (fs.writeVReg128 vt (fm.readSimdSized sz ea))

theorem fastSimdLoadRegs_agrees (sz : SimdMemSize) {fm : FastMem} {m : Memory}
    (hm : fm.Agrees m) :
    ∀ (k : Nat) (vt : BitVec 5) (ea : BitVec 64) {fs : FastState} {s : State},
      fs.Agrees s →
      (fastSimdLoadRegs sz fm k vt ea fs).Agrees (simdLoadRegs sz m k vt ea s)
  | 0, _, _, _, _, h => h
  | k + 1, vt, ea, fs, s, h => by
    simp only [fastSimdLoadRegs, simdLoadRegs, FastMem.readSimdSized_eq hm]
    exact fastSimdLoadRegs_agrees sz hm k (vt + 1#5) (ea + BitVec.ofNat 64 sz.bytes)
      (FastState.writeVReg128_agrees h vt _)

def fastExecSimdLdSt1Single (isLoad q postIdx : Bool) (rm : BitVec 5) (opcode : BitVec 3)
    (sBit : Bool) (size : BitVec 2) (rn : Reg) (vt : BitVec 5) (fs : FastState) :
    Option FastState :=
  if !validSimdLdSt1Single opcode sBit size then
    none
  else if !fastCheckRegSPAligned fs rn then
    none
  else
    let msz : MemWidth :=
      let opcHi := opcode.extractLsb' 1 2
      if opcHi == 0#2 then .B8
      else if opcHi == 1#2 then .H16
      else if size.extractLsb' 0 1 == 0#1 then .W32
      else .X64
    let idx := simdLdSt1SingleLaneIdx q opcode sBit size
    let ea := fs.readReg64 rn
    let inc := if rm == 31#5 then BitVec.ofNat 64 msz.bytes else fs.readReg64 (Reg.fromZRBits rm)
    if isLoad then
      if !fs.mem.canRead ea msz.bytes then
        none
      else
        let elem := (fs.mem.readSized msz false ea).zeroExtend 128
        let v' := setSimdLane (fs.readVReg128 vt) (msz.bytes * 8) idx elem
        let fs1 := fs.writeVReg128 vt v'
        some (if postIdx then (fs1.writeReg64 rn (ea + inc)).advancePC else fs1.advancePC)
    else
      if !fs.mem.canWrite ea msz.bytes then
        none
      else
        let lane := (getSimdLane (fs.readVReg128 vt) (msz.bytes * 8) idx).truncate 64
        let fs1 := fs.setMem (fs.mem.writeSized msz ea lane)
        some (if postIdx then (fs1.writeReg64 rn (ea + inc)).advancePC else fs1.advancePC)

theorem fastExecSimdLdSt1Single_sound {fs fs' : FastState} {s : State} (h : fs.Agrees s)
    (svc : State → State) {isLoad q postIdx : Bool} {rm : BitVec 5} {opcode : BitVec 3}
    {sBit : Bool} {size : BitVec 2} {rn : Reg} {vt : BitVec 5}
    (heval : fastExecSimdLdSt1Single isLoad q postIdx rm opcode sBit size rn vt fs = some fs') :
    fs'.Agrees (execInstWithSvc svc
      (.simdLdSt1Single isLoad q postIdx rm opcode sBit size rn vt) s) := by
  unfold fastExecSimdLdSt1Single at heval
  rw [fastCheckRegSPAligned_eq h, FastState.readReg64_eq h rn,
    FastState.readReg64_eq h (Reg.fromZRBits rm), FastState.readVReg128_eq h vt] at heval
  simp only [execInstWithSvc]
  cases hv : validSimdLdSt1Single opcode sBit size
  · simp [hv] at heval
  · simp only [hv, Bool.not_true, Bool.false_eq_true, ↓reduceIte] at heval ⊢
    cases hsp : checkRegSPAligned s rn
    · simp [hsp] at heval
    · simp only [hsp, Bool.not_true, Bool.false_eq_true, ↓reduceIte] at heval ⊢
      set msz : MemWidth :=
        if opcode.extractLsb' 1 2 == 0#2 then .B8
        else if opcode.extractLsb' 1 2 == 1#2 then .H16
        else if size.extractLsb' 0 1 == 0#1 then .W32
        else .X64
      cases isLoad
      · simp only [Bool.false_eq_true, ↓reduceIte] at heval ⊢
        rw [FastMem.canWrite_eq h.mem] at heval
        cases hcw : s.mem.canWrite (s.readReg64 rn) msz.bytes
        · simp [hcw] at heval
        · simp only [hcw, Bool.not_true, Bool.false_eq_true, ↓reduceIte,
            Option.some.injEq] at heval ⊢
          subst heval
          cases postIdx
          · simp only [Bool.false_eq_true, ↓reduceIte]
            exact FastState.advancePC_agrees (writeSized_setMem_agrees h msz _ _)
          · simp only [↓reduceIte]
            exact FastState.advancePC_agrees
              (FastState.writeReg64_agrees (writeSized_setMem_agrees h msz _ _) rn _)
      · simp only [↓reduceIte] at heval ⊢
        rw [FastMem.canRead_eq h.mem] at heval
        cases hcr : s.mem.canRead (s.readReg64 rn) msz.bytes
        · simp [hcr] at heval
        · simp only [hcr, Bool.not_true, Bool.false_eq_true, ↓reduceIte,
            Option.some.injEq] at heval ⊢
          subst heval
          rw [FastMem.readSized_eq h.mem]
          cases postIdx
          · simp only [Bool.false_eq_true, ↓reduceIte]
            exact FastState.advancePC_agrees (FastState.writeVReg128_agrees h vt _)
          · simp only [↓reduceIte]
            exact FastState.advancePC_agrees
              (FastState.writeReg64_agrees (FastState.writeVReg128_agrees h vt _) rn _)

def fastExecSimdLdSt1Multi (isLoad q : Bool) (nregs : Nat) (rn : Reg) (postIdx : Bool)
    (rm vt : BitVec 5) (fs : FastState) : Option FastState :=
  if !fastCheckRegSPAligned fs rn then
    none
  else
    let sz := SimdMemSize.ofQ q
    let ea := fs.readReg64 rn
    let total := nregs * sz.bytes
    let finish (fs' : FastState) : Option FastState :=
      if postIdx then
        let inc := if rm == 31#5 then BitVec.ofNat 64 total else fs.readReg64 (Reg.fromZRBits rm)
        some (fs'.writeReg64 rn (ea + inc)).advancePC
      else
        some fs'.advancePC
    if isLoad then
      if !fs.mem.canRead ea total then
        none
      else
        finish (fastSimdLoadRegs sz fs.mem nregs vt ea fs)
    else
      if !fs.mem.canWrite ea total then
        none
      else
        finish (fs.setMem (fastSimdStoreRegs sz fs.readVReg128 nregs vt ea fs.mem))

theorem fastExecSimdLdSt1Multi_sound {fs fs' : FastState} {s : State} (h : fs.Agrees s)
    (svc : State → State) {isLoad q : Bool} {size : BitVec 2} {nregs : Nat} {rn : Reg}
    {postIdx : Bool} {rm vt : BitVec 5}
    (heval : fastExecSimdLdSt1Multi isLoad q nregs rn postIdx rm vt fs = some fs') :
    fs'.Agrees (execInstWithSvc svc
      (.simdLdSt1Multi isLoad q size nregs rn postIdx rm vt) s) := by
  unfold fastExecSimdLdSt1Multi at heval
  rw [fastCheckRegSPAligned_eq h, FastState.readReg64_eq h rn,
    FastState.readReg64_eq h (Reg.fromZRBits rm)] at heval
  simp only [execInstWithSvc]
  cases hsp : checkRegSPAligned s rn
  · simp [hsp] at heval
  · simp only [hsp, Bool.not_true, Bool.false_eq_true, ↓reduceIte] at heval ⊢
    cases isLoad
    · simp only [Bool.false_eq_true, ↓reduceIte] at heval ⊢
      rw [FastMem.canWrite_eq h.mem] at heval
      cases hcw : s.mem.canWrite (s.readReg64 rn) (nregs * (SimdMemSize.ofQ q).bytes)
      · simp [hcw] at heval
      · simp only [hcw, Bool.not_true, Bool.false_eq_true, ↓reduceIte] at heval ⊢
        have hst : (fs.setMem (fastSimdStoreRegs (SimdMemSize.ofQ q) fs.readVReg128 nregs vt
            (s.readReg64 rn) fs.mem)).Agrees
            (s.setMem (simdStoreRegs (SimdMemSize.ofQ q) s.readVReg128 nregs vt
            (s.readReg64 rn) s.mem)) :=
          FastState.setMem_agrees h
            (fastSimdStoreRegs_agrees (SimdMemSize.ofQ q) (FastState.readVReg128_eq h)
              nregs vt (s.readReg64 rn) h.mem)
        cases postIdx
        · simp only [Bool.false_eq_true, ↓reduceIte, Option.some.injEq] at heval ⊢
          subst heval; exact FastState.advancePC_agrees hst
        · simp only [↓reduceIte, Option.some.injEq] at heval ⊢
          subst heval; exact FastState.advancePC_agrees (FastState.writeReg64_agrees hst rn _)
    · simp only [↓reduceIte] at heval ⊢
      rw [FastMem.canRead_eq h.mem] at heval
      cases hcr : s.mem.canRead (s.readReg64 rn) (nregs * (SimdMemSize.ofQ q).bytes)
      · simp [hcr] at heval
      · simp only [hcr, Bool.not_true, Bool.false_eq_true, ↓reduceIte] at heval ⊢
        have hld : (fastSimdLoadRegs (SimdMemSize.ofQ q) fs.mem nregs vt (s.readReg64 rn) fs).Agrees
            (simdLoadRegs (SimdMemSize.ofQ q) s.mem nregs vt (s.readReg64 rn) s) :=
          fastSimdLoadRegs_agrees (SimdMemSize.ofQ q) h.mem nregs vt (s.readReg64 rn) h
        cases postIdx
        · simp only [Bool.false_eq_true, ↓reduceIte, Option.some.injEq] at heval ⊢
          subst heval; exact FastState.advancePC_agrees hld
        · simp only [↓reduceIte, Option.some.injEq] at heval ⊢
          subst heval; exact FastState.advancePC_agrees (FastState.writeReg64_agrees hld rn _)

def fastExecSimdLdStMulti (isLoad q : Bool) (size : BitVec 2) (selem : Nat) (rn : Reg)
    (postIdx : Bool) (rm vt : BitVec 5) (fs : FastState) : Option FastState :=
  if (size == 3#2 && !q) || !(selem == 2 || selem == 3 || selem == 4) then
    none
  else if !fastCheckRegSPAligned fs rn then
    none
  else
    let sz := SimdMemSize.ofQ q
    let ea := fs.readReg64 rn
    let step := BitVec.ofNat 64 sz.bytes
    let total := selem * sz.bytes
    let finish (fs' : FastState) : Option FastState :=
      if postIdx then
        let inc := if rm == 31#5 then BitVec.ofNat 64 total else fs.readReg64 (Reg.fromZRBits rm)
        some (fs'.writeReg64 rn (ea + inc)).advancePC
      else
        some fs'.advancePC
    if isLoad then
      if !fs.mem.canRead ea total then
        none
      else
        let c0 := fs.mem.readSimdSized sz ea
        let c1 := fs.mem.readSimdSized sz (ea + step)
        let c2 := if selem >= 3 then fs.mem.readSimdSized sz (ea + step + step) else 0#128
        let c3 := if selem >= 4 then fs.mem.readSimdSized sz (ea + step + step + step) else 0#128
        let fs1 := (fs.writeVReg128 vt (simdDeinterleaveReg q size selem 0 c0 c1 c2 c3)).writeVReg128
          (vt + 1#5) (simdDeinterleaveReg q size selem 1 c0 c1 c2 c3)
        let fs2 := if selem >= 3 then
          fs1.writeVReg128 (vt + 2#5) (simdDeinterleaveReg q size selem 2 c0 c1 c2 c3)
        else fs1
        let fs3 := if selem >= 4 then
          fs2.writeVReg128 (vt + 3#5) (simdDeinterleaveReg q size selem 3 c0 c1 c2 c3)
        else fs2
        finish fs3
    else
      if !fs.mem.canWrite ea total then
        none
      else
        finish (fs.setMem
          (fastSimdStoreRegs sz (simdInterleaveChunk q size selem vt fs.readVReg128)
            selem vt ea fs.mem))

theorem fastExecSimdLdStMulti_sound {fs fs' : FastState} {s : State} (h : fs.Agrees s)
    (svc : State → State) {isLoad q : Bool} {size : BitVec 2} {selem : Nat} {rn : Reg}
    {postIdx : Bool} {rm vt : BitVec 5}
    (heval : fastExecSimdLdStMulti isLoad q size selem rn postIdx rm vt fs = some fs') :
    fs'.Agrees (execInstWithSvc svc
      (.simdLdStMulti isLoad q size selem rn postIdx rm vt) s) := by
  unfold fastExecSimdLdStMulti at heval
  rw [fastCheckRegSPAligned_eq h, FastState.readReg64_eq h rn,
    FastState.readReg64_eq h (Reg.fromZRBits rm)] at heval
  simp only [execInstWithSvc]
  by_cases hbad : ((size == 3#2 && !q) || !(selem == 2 || selem == 3 || selem == 4)) = true
  · simp only [hbad, ↓reduceIte] at heval; cases heval
  · simp only [hbad, Bool.false_eq_true, ↓reduceIte] at heval ⊢
    cases hsp : checkRegSPAligned s rn
    · simp [hsp] at heval
    · simp only [hsp, Bool.not_true, Bool.false_eq_true, ↓reduceIte] at heval ⊢
      cases isLoad
      · simp only [Bool.false_eq_true, ↓reduceIte] at heval ⊢
        rw [FastMem.canWrite_eq h.mem] at heval
        cases hcw : s.mem.canWrite (s.readReg64 rn) (selem * (SimdMemSize.ofQ q).bytes)
        · simp [hcw] at heval
        · simp only [hcw, Bool.not_true, Bool.false_eq_true, ↓reduceIte] at heval ⊢
          have hchunk : ∀ r, simdInterleaveChunk q size selem vt fs.readVReg128 r =
              simdInterleaveChunk q size selem vt s.readVReg128 r := by
            intro r
            have hfn : fs.readVReg128 = s.readVReg128 := funext (FastState.readVReg128_eq h)
            rw [hfn]
          have hst := FastState.setMem_agrees h
            (fastSimdStoreRegs_agrees (SimdMemSize.ofQ q) hchunk selem vt (s.readReg64 rn) h.mem)
          cases postIdx
          · simp only [Bool.false_eq_true, ↓reduceIte, Option.some.injEq] at heval ⊢
            subst heval; exact FastState.advancePC_agrees hst
          · simp only [↓reduceIte, Option.some.injEq] at heval ⊢
            subst heval; exact FastState.advancePC_agrees (FastState.writeReg64_agrees hst rn _)
      · simp only [↓reduceIte] at heval ⊢
        rw [FastMem.canRead_eq h.mem] at heval
        cases hcr : s.mem.canRead (s.readReg64 rn) (selem * (SimdMemSize.ofQ q).bytes)
        · simp [hcr] at heval
        · simp only [hcr, Bool.not_true, Bool.false_eq_true, ↓reduceIte] at heval ⊢
          simp only [FastMem.readSimdSized_eq h.mem] at heval
          cases postIdx
          · simp only [Bool.false_eq_true, ↓reduceIte, Option.some.injEq] at heval ⊢
            subst heval
            apply FastState.advancePC_agrees
            by_cases h4 : selem ≥ 4 <;> by_cases h3 : selem ≥ 3 <;> simp only [h4, h3, ↓reduceIte]
            · exact FastState.writeVReg128_agrees
                (FastState.writeVReg128_agrees
                  (FastState.writeVReg128_agrees
                    (FastState.writeVReg128_agrees h vt _) (vt + 1#5) _) (vt + 2#5) _) (vt + 3#5) _
            · exact FastState.writeVReg128_agrees
                (FastState.writeVReg128_agrees
                  (FastState.writeVReg128_agrees h vt _) (vt + 1#5) _) (vt + 3#5) _
            · exact FastState.writeVReg128_agrees
                (FastState.writeVReg128_agrees
                  (FastState.writeVReg128_agrees h vt _) (vt + 1#5) _) (vt + 2#5) _
            · exact FastState.writeVReg128_agrees
                (FastState.writeVReg128_agrees h vt _) (vt + 1#5) _
          · simp only [↓reduceIte, Option.some.injEq] at heval ⊢
            subst heval
            apply FastState.advancePC_agrees
            apply FastState.writeReg64_agrees _ rn _
            by_cases h4 : selem ≥ 4 <;> by_cases h3 : selem ≥ 3 <;> simp only [h4, h3, ↓reduceIte]
            · exact FastState.writeVReg128_agrees
                (FastState.writeVReg128_agrees
                  (FastState.writeVReg128_agrees
                    (FastState.writeVReg128_agrees h vt _) (vt + 1#5) _) (vt + 2#5) _) (vt + 3#5) _
            · exact FastState.writeVReg128_agrees
                (FastState.writeVReg128_agrees
                  (FastState.writeVReg128_agrees h vt _) (vt + 1#5) _) (vt + 3#5) _
            · exact FastState.writeVReg128_agrees
                (FastState.writeVReg128_agrees
                  (FastState.writeVReg128_agrees h vt _) (vt + 1#5) _) (vt + 2#5) _
            · exact FastState.writeVReg128_agrees
                (FastState.writeVReg128_agrees h vt _) (vt + 1#5) _

def fastExecSimdLd1r (q : Bool) (size : BitVec 2) (rn : Reg) (postIdx : Bool)
    (rm vt : BitVec 5) (fs : FastState) : Option FastState :=
  if !fastCheckRegSPAligned fs rn then
    none
  else
    let msz := MemWidth.ofBits size
    let ea := fs.readReg64 rn
    if !fs.mem.canRead ea msz.bytes then
      none
    else
      let elem := (fs.mem.readSized msz false ea).zeroExtend 128
      let res := fastMapSimdLanes q (msz.bytes * 8) 0#128 (fun _ => elem)
      let fs1 := fs.writeVReg128 vt res
      if postIdx then
        let inc := if rm == 31#5 then BitVec.ofNat 64 msz.bytes else fs.readReg64 (Reg.fromZRBits rm)
        some (fs1.writeReg64 rn (ea + inc)).advancePC
      else
        some fs1.advancePC

theorem fastExecSimdLd1r_sound {fs fs' : FastState} {s : State} (h : fs.Agrees s)
    (svc : State → State) {q : Bool} {size : BitVec 2} {rn : Reg} {postIdx : Bool}
    {rm vt : BitVec 5}
    (heval : fastExecSimdLd1r q size rn postIdx rm vt fs = some fs') :
    fs'.Agrees (execInstWithSvc svc (.simdLd1r q size rn postIdx rm vt) s) := by
  unfold fastExecSimdLd1r at heval
  simp only [fastMapSimdLanes_eq] at heval
  rw [fastCheckRegSPAligned_eq h, FastState.readReg64_eq h rn,
    FastState.readReg64_eq h (Reg.fromZRBits rm)] at heval
  simp only [execInstWithSvc]
  cases hsp : checkRegSPAligned s rn
  · simp [hsp] at heval
  · simp only [hsp, Bool.not_true, Bool.false_eq_true, ↓reduceIte] at heval ⊢
    rw [FastMem.canRead_eq h.mem] at heval
    cases hcr : s.mem.canRead (s.readReg64 rn) (MemWidth.ofBits size).bytes
    · simp [hcr] at heval
    · simp only [hcr, Bool.not_true, Bool.false_eq_true, ↓reduceIte] at heval ⊢
      rw [FastMem.readSized_eq h.mem] at heval
      cases postIdx
      · simp only [Bool.false_eq_true, ↓reduceIte, Option.some.injEq] at heval ⊢
        subst heval
        exact FastState.advancePC_agrees (FastState.writeVReg128_agrees h vt _)
      · simp only [↓reduceIte, Option.some.injEq] at heval ⊢
        subst heval
        exact FastState.advancePC_agrees
          (FastState.writeReg64_agrees (FastState.writeVReg128_agrees h vt _) rn _)

/-! ## Closure-Free `ThreeSame` and `TwoRegMisc` Extended Evaluators -/

def fastEvalSimdThreeSameExt (q u : Bool) (size : BitVec 2) (opcode : BitVec 5)
    (vd vn vm : BitVec 128) : Except String (BitVec 128) :=
  let esize := 8 <<< size.toNat
  let truncQ (x : BitVec 128) : BitVec 128 := if q then x else (x.truncate 64).zeroExtend 128
  if opcode == 0b00011#5 && u && (size == 0b10#2 || size == 0b11#2) then
    let mask := if size == 0b10#2 then vm else ~~~vm
    .ok (truncQ (vd ^^^ ((vd ^^^ vn) &&& mask)))
  else if (opcode == 0b00000#5 || opcode == 0b00010#5 || opcode == 0b00100#5) &&
      size != 0b11#2 then
    let round := opcode == 0b00010#5
    let isSub := opcode == 0b00100#5
    let res := fastZipSimdLanes q esize vn vm (fun a b =>
      let v1 := if u then simdLaneUInt esize a else simdLaneSInt esize a
      let v2 := if u then simdLaneUInt esize b else simdLaneSInt esize b
      let sum := if isSub then v1 - v2 else v1 + v2
      intToSimdLane esize (aslRShr sum 1 round))
    .ok res
  else if (opcode == 0b00001#5 || opcode == 0b00101#5) && !(size == 0b11#2 && !q) then
    let isSub := opcode == 0b00101#5
    let res := fastZipSimdLanes q esize vn vm (fun a b =>
      let v1 := if u then simdLaneUInt esize a else simdLaneSInt esize a
      let v2 := if u then simdLaneUInt esize b else simdLaneSInt esize b
      let sum := if isSub then v1 - v2 else v1 + v2
      aslSat esize sum u)
    .ok res
  else if !(size == 0b11#2 && !q) &&
      (opcode == 0b01001#5 || opcode == 0b01010#5 || opcode == 0b01011#5) then
    let round := opcode == 0b01010#5 || opcode == 0b01011#5
    let sat := opcode == 0b01001#5 || opcode == 0b01011#5
    let maxSh : Int := Int.ofNat (esize + 1)
    let res := fastZipSimdLanes q esize vn vm (fun a b =>
      let rawShift : Int := (b.truncate 8).toInt
      let shift : Int :=
        if rawShift > maxSh then maxSh else if rawShift < -maxSh then -maxSh else rawShift
      let val : Int := if u then simdLaneUInt esize a else simdLaneSInt esize a
      let shifted : Int :=
        if shift >= 0 then val * Int.ofNat (1 <<< shift.toNat)
        else aslRShr val (-shift).toNat round
      if sat then aslSat esize shifted u else intToSimdLane esize shifted)
    .ok res
  else if (opcode == 0b01100#5 || opcode == 0b01101#5) && size != 0b11#2 then
    let isMax := opcode == 0b01100#5
    let res := fastZipSimdLanes q esize vn vm (fun a b =>
      let v1 := if u then simdLaneUInt esize a else simdLaneSInt esize a
      let v2 := if u then simdLaneUInt esize b else simdLaneSInt esize b
      intToSimdLane esize (if isMax then max v1 v2 else min v1 v2))
    .ok res
  else if (opcode == 0b01110#5 || opcode == 0b01111#5) && size != 0b11#2 then
    let isAcc := opcode == 0b01111#5
    let diffVec := fastZipSimdLanes q esize vn vm (fun a b =>
      let v1 := if u then simdLaneUInt esize a else simdLaneSInt esize a
      let v2 := if u then simdLaneUInt esize b else simdLaneSInt esize b
      BitVec.ofNat 128 (v1 - v2).natAbs)
    let res := if isAcc then fastZipSimdLanes q esize vd diffVec (fun acc d => acc + d) else diffVec
    .ok res
  else if opcode == 0b10010#5 && size != 0b11#2 then
    let prodVec := fastZipSimdLanes q esize vn vm (fun a b => a * b)
    let res := fastZipSimdLanes q esize vd prodVec (fun acc p => if u then acc - p else acc + p)
    .ok res
  else if opcode == 0b10011#5 && !u && size != 0b11#2 then
    .ok (fastZipSimdLanes q esize vn vm (fun a b => a * b))
  else if opcode == 0b10011#5 && u && size == 0b00#2 then
    .ok (fastZipSimdLanes q 8 vn vm (fun a b => polyMul 8 (a.truncate 64) (b.truncate 64)))
  else if (opcode == 0b10100#5 || opcode == 0b10101#5) && size != 0b11#2 then
    let isMax := opcode == 0b10100#5
    let elems := (if q then 128 else 64) / esize
    let half := elems / 2
    let res : BitVec 128 :=
      (List.range elems).foldl (fun acc i =>
        let src := if i < half then vn else vm
        let j := if i < half then i else i - half
        let a := getSimdLane src esize (2 * j)
        let b := getSimdLane src esize (2 * j + 1)
        let v1 := if u then simdLaneUInt esize a else simdLaneSInt esize a
        let v2 := if u then simdLaneUInt esize b else simdLaneSInt esize b
        let lane := intToSimdLane esize (if isMax then max v1 v2 else min v1 v2)
        acc ||| (lane <<< (i * esize))) 0#128
    .ok res
  else if opcode == 0b10110#5 && (size == 0b01#2 || size == 0b10#2) then
    let res := fastZipSimdLanes q esize vn vm (fun a b =>
      let v1 := simdLaneSInt esize a
      let v2 := simdLaneSInt esize b
      aslSignedSat esize (aslRShr (2 * v1 * v2) esize u))
    .ok res
  else
    match simdThreeSameFpMnemonic u size opcode with
    | some mnem =>
      .error s!"unsupported AdvSIMD: simdThreeSame vector-FP {mnem} (q={if q then 1 else 0} u={if u then 1 else 0} size={size.toNat} opcode={opcode.toNat}) — vector FP not modeled in Arm64/Trusted/ISA"
    | none =>
      .error s!"unsupported AdvSIMD: simdThreeSame (q={if q then 1 else 0} u={if u then 1 else 0} size={size.toNat} opcode={opcode.toNat}) — architecturally UNDEFINED"

theorem fastEvalSimdThreeSameExt_eq (q u : Bool) (size : BitVec 2) (opcode : BitVec 5)
    (vd vn vm : BitVec 128) :
    fastEvalSimdThreeSameExt q u size opcode vd vn vm =
      evalSimdThreeSameExt q u size opcode vd vn vm := by
  unfold fastEvalSimdThreeSameExt evalSimdThreeSameExt
  simp only [fastZipSimdLanes_eq]
  rfl

def fastEvalSimdTwoRegMiscExt (q u : Bool) (size : BitVec 2) (opcode : BitVec 5)
    (vd vn : BitVec 128) : Except String (BitVec 128) :=
  let esize := 8 <<< size.toNat
  if !u && opcode == 0b00001#5 && size == 0b00#2 then
    let lo := rev16_64 (vn.truncate 64)
    let hi := if q then rev16_64 (vn.extractLsb' 64 64) else 0#64
    .ok (hi ++ lo)
  else if (opcode == 0b00010#5 || opcode == 0b00110#5) && size != 0b11#2 then
    let isAcc := opcode == 0b00110#5
    let dstEsize := 2 * esize
    let numPairs := (if q then 128 else 64) / dstEsize
    let dstMask : BitVec 128 := (1#128 <<< dstEsize) - 1#128
    let res : BitVec 128 :=
      (List.range numPairs).foldl (fun acc e =>
        let p0 := getSimdLane vn esize (2 * e)
        let p1 := getSimdLane vn esize (2 * e + 1)
        let v0 := if u then simdLaneUInt esize p0 else simdLaneSInt esize p0
        let v1 := if u then simdLaneUInt esize p1 else simdLaneSInt esize p1
        let sum := intToSimdLane dstEsize (v0 + v1)
        let outLane := if isAcc then (getSimdLane vd dstEsize e + sum) &&& dstMask else sum
        acc ||| (outLane <<< (e * dstEsize))) 0#128
    .ok res
  else if opcode == 0b00011#5 && !(size == 0b11#2 && !q) then
    let res := fastZipSimdLanes q esize vn vd (fun a d =>
      if !u then
        aslSignedSat esize (simdLaneUInt esize a + simdLaneSInt esize d)
      else
        aslUnsignedSat esize (simdLaneSInt esize a + simdLaneUInt esize d))
    .ok res
  else if opcode == 0b00100#5 && size != 0b11#2 then
    let res := fastMapSimdLanes q esize vn (fun lane =>
      BitVec.ofNat 128 (if u then simdClz esize lane else simdCls esize lane))
    .ok res
  else if u && opcode == 0b00101#5 && size == 0b01#2 then
    let res := fastMapSimdLanes q 8 vn (fun a => (fastReverseBits (a.truncate 8)).zeroExtend 128)
    .ok res
  else if opcode == 0b00111#5 && !(size == 0b11#2 && !q) then
    let res := fastMapSimdLanes q esize vn (fun a =>
      let v := simdLaneSInt esize a
      aslSignedSat esize (if u then -v else Int.ofNat v.natAbs))
    .ok res
  else if opcode == 0b01011#5 && !(size == 0b11#2 && !q) then
    let res := fastMapSimdLanes q esize vn (fun a =>
      let v := simdLaneSInt esize a
      intToSimdLane esize (if u then -v else Int.ofNat v.natAbs))
    .ok res
  else if opcode == 0b01111#5 && size.getLsbD 1 && !(size == 0b11#2 && !q) then
    let signBit : BitVec 128 := 1#128 <<< (esize - 1)
    let res := fastMapSimdLanes q esize vn (fun a =>
      if u then a ^^^ signBit else a &&& (signBit - 1#128))
    .ok res
  else if opcode == 0b10010#5 && size != 0b11#2 then
    let res := narrowSimdLanes q esize vd vn (fun wide =>
      if !u then wide
      else aslUnsignedSat esize (simdLaneSInt (2 * esize) wide))
    .ok res
  else if u && opcode == 0b10011#5 && size != 0b11#2 then
    let half : BitVec 128 := if q then vn >>> 64 else (vn.truncate 64).zeroExtend 128
    let dstEsize := 2 * esize
    let numLanes := 64 / esize
    let dstMask : BitVec 128 := (1#128 <<< dstEsize) - 1#128
    let res : BitVec 128 :=
      (List.range numLanes).foldl (fun acc e =>
        let lane := getSimdLane half esize e
        let wide := (lane <<< esize) &&& dstMask
        acc ||| (wide <<< (e * dstEsize))) 0#128
    .ok res
  else if opcode == 0b10100#5 && size != 0b11#2 then
    let res := narrowSimdLanes q esize vd vn (fun wide =>
      if !u then aslSignedSat esize (simdLaneSInt (2 * esize) wide)
      else aslUnsignedSat esize (simdLaneUInt (2 * esize) wide))
    .ok res
  else if opcode == 0b11100#5 && size == 0b10#2 then
    let res := fastMapSimdLanes q 32 vn (fun x =>
      if !u then
        if !x.getLsbD 31 then 0xffffffff#128
        else
          let scaled := (x.extractLsb' 23 9).toNat * 2 + 1
          let b := (1 <<< 19) / scaled
          let r := (b + 1) / 2
          (BitVec.ofNat 128 r) <<< 23
      else
        if (x.extractLsb' 30 2) == 0#2 then 0xffffffff#128
        else
          let a :=
            if x.getLsbD 31 then (((x.extractLsb' 24 8).toNat) * 2 + 1) * 2
            else ((x.extractLsb' 23 8).toNat) * 2 + 1
          let b := (List.range 512).foldl (fun best k =>
            let cand := 512 + k
            if a * cand * cand < (1 <<< 28) then cand else best) 512
          let r := (b + 1) / 2
          (BitVec.ofNat 128 r) <<< 23)
    .ok res
  else
    match simdTwoRegMiscFpMnemonic u size opcode with
    | some mnem =>
      .error s!"unsupported AdvSIMD: simdTwoRegMisc vector-FP {mnem} (q={if q then 1 else 0} u={if u then 1 else 0} size={size.toNat} opcode={opcode.toNat}) — vector FP not modeled in Arm64/Trusted/ISA"
    | none =>
      .error s!"unsupported AdvSIMD: simdTwoRegMisc (q={if q then 1 else 0} u={if u then 1 else 0} size={size.toNat} opcode={opcode.toNat}) — architecturally UNDEFINED"

theorem fastEvalSimdTwoRegMiscExt_eq (q u : Bool) (size : BitVec 2) (opcode : BitVec 5)
    (vd vn : BitVec 128) :
    fastEvalSimdTwoRegMiscExt q u size opcode vd vn =
      evalSimdTwoRegMiscExt q u size opcode vd vn := by
  unfold fastEvalSimdTwoRegMiscExt evalSimdTwoRegMiscExt
  simp only [fastZipSimdLanes_eq, fastMapSimdLanes_eq, fastReverseBits_eq]
  rfl

end Symbolic.BugInjection.Proofs.CliExec.FastEval
