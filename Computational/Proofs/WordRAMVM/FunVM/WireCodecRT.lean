/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import Computational.Specifications.MainSecurity.BitCodec
public import Computational.Specifications.MainSecurity.OracleWordRAM
public import Computational.Proofs.WordRAMVM.ISA -- proof-setup: allow-public-import
public import Computational.Proofs.WordRAMVM.Stmt -- proof-setup: allow-public-import
public import Computational.Proofs.WordRAMVM.FunVM.Syntax -- proof-setup: allow-public-import
public import Computational.Proofs.WordRAMVM.FunVM.Repr -- proof-setup: allow-public-import
public import Computational.Proofs.WordRAMVM.FunVM.WireCodec -- proof-setup: allow-public-import

/-!
# Compiled `WordRAMVM.Stmt` Wire Codec Runtime and Generic Schema Compiler (`FunVM.WireCodecRT`)

Provides:
* Fixed 9-function leaf runtime library (`WireRTIds`, `rtAllocZeroBufBody`, `rtWriteBitBody`,
  `rtReadBitBody`, `rtEncNatBody`, `rtDecNatBody`, `rtEncFixedBitsBody`, `rtDecFixedBitsBody`,
  `rtEncBytesBody`, `rtDecBytesBody`), `WireRTLoaded`, `stmtFitsW_rtBodies`, `stmtCodeLen_rtBodies`,
  and verified `SafePureFnSpec`s operating on little-endian `w`-bit packed bit buffers at `≤ 16`
  VM steps per bit with zero nested calls.
* Generic schema compilers `compileEncSchema` and `compileDecSchema` with ONE structural soundness
  + totality + fuel-free safety + `StmtFitsW` + `O(s.size)` code-length + linear step/heap bound
  proof over arbitrary `WireSchema`s.
-/

public section

set_option autoImplicit false

namespace Computational.Proofs.WordRAMVM.FunVM.WireCodecRT

open MainSecurity (BitCodec Fits RAMBinOp natToBits bitsToNat wordsFor)
open Computational.Proofs.WordRAMVM.ISA (VMProg VMState vmCallEnter)
open Computational.Proofs.WordRAMVM.Stmt
  (Stmt stmtCodeLen compileStmt compileFunc CodeAt CodeAt_seq_left CodeAt_seq_right
    CodeAt_iteEq_else CodeAt_iteEq_then CodeAt_iteLt_else CodeAt_iteLt_then
    CodeAt_whileLt_body CodeAt_whileNeq_body)
open Computational.Proofs.WordRAMVM.FunVM.Syntax (FVal WireSchema)
open Computational.Proofs.WordRAMVM.FunVM.Repr (ReprFVal)
open Computational.Proofs.WordRAMVM.FunVM.WireCodec
  (wfVal wfValList wfValBranch encode encodeBranch encodeListAux decodeCore decodeCoreBranch
    decodeListAux decode decodeW decodeCore_len_le decodeCoreBranch_eq encodeBranch_eq
    decodeListAux_fuel_irrel decNatLoop decNatLoop_eq_decodeNatW scanBytesLen
    decodeList_uint8_eq_scanBytesLen scanBytesLen_props decode_fixedBytes_eq_ofFn
    bitsToNat_or_shift bitsToNat_lt_pow shiftLeft_bit_lt_two_pow or_lt_two_pow
    bitCodec_encode_uint8_eq bitCodec_encode_uint32_eq
    memBit BufFits BufZeroTail BufSliceEq memBit_write_bit wordsFor_pos_mul wordsFor_mono
    div_lt_wordsFor memBit_agree bufSliceEq_agree bufSliceEq_nil bufSliceEq_append bufSliceEq_cons
    encode_nat_length encode_bytes_length encode_fixedBytes_length
    PureInstrSafe StmtFitsW PureStepsSafe SafeOracle ExecAt SafePureTriple SafePureFnSpec
    PresOutside2 presOutside2_refl presOutside2_trans presOutside2_mono
    presOutside2_update_left presOutside2_update_right reg_setReg_self reg_setReg_ne
    reg_writeMem_of_ne shr_and_one_eq_testBit fit_reg fit_const
    exec_weaken exec_tighten exec_skip exec_seq exec_const exec_mov exec_bin exec_load
    exec_store exec_alloc exec_const_seq exec_mov_seq exec_bin_seq exec_load_seq
    exec_store_seq exec_alloc_seq exec_call exec_iteEq exec_iteLt exec_whileLt exec_whileNeq)

scoped infixr:65 " ;; " => Stmt.seq

/-! ## 1. Fixed Leaf Runtime Library (`WireRTIds`, `WireRTLoaded`, Core Bit Macros) -/

/-- Unified fixed-register core bit macros (`rtMaxRegs = 16`, regs `0..15`):
* `writeOneCore`: `2=buf, 3=pos, 5=w, 6=1`; clobbers `{9,10,11}`.
* `writeBitCore`: `2=buf, 3=pos, 8=bit, 4=0, 5=w, 6=1`; clobbers `{9,10,11}`.
* `readBitCore`: `1=buf, 2=pos, 5=w, 6=1`; out `9=bit`; clobbers `{9,10,11}`.
* `writeKBitsCore`: `0=val, 1=n, 2=buf, 3=pos, 4=0, 5=w, 6=1`; clobbers `{0,3,7,8,9,10,11}`.
* `readKBitsCore`: `0=n, 1=buf, 2=pos, 5=w, 6=1`; out `7=val, 2=pos+n`; clobbers `{2,7,8,9,10,11}`. -/
@[expose] def writeOneCore : Stmt :=
  .bin .div 9 3 5 ;; .bin .mod 10 3 5 ;; .bin .add 9 2 9 ;;
  .load 11 9 0 ;; .bin .shiftLeft 10 6 10 ;; .bin .or 11 11 10 ;; .store 9 0 11

@[expose] def writeBitCore : Stmt :=
  .iteEq 8 4 .skip writeOneCore

@[expose] def readBitCore : Stmt :=
  .bin .div 10 2 5 ;; .bin .mod 11 2 5 ;; .bin .add 10 1 10 ;;
  .load 10 10 0 ;; .bin .shiftRight 10 10 11 ;; .bin .and 9 10 6

@[expose] def writeKBitsCore : Stmt :=
  .const 7 0 ;;
  .whileLt 7 1 (
    .bin .and 8 0 6 ;; writeBitCore ;;
    .bin .shiftRight 0 0 6 ;; .bin .add 3 3 6 ;; .bin .add 7 7 6)

@[expose] def readKBitsCore : Stmt :=
  .const 7 0 ;; .const 8 0 ;;
  .whileLt 8 0 (
    readBitCore ;; .bin .shiftLeft 9 9 8 ;; .bin .or 7 7 9 ;;
    .bin .add 2 2 6 ;; .bin .add 8 8 6)

/-- 9-function leaf runtime library function IDs (`rtMaxRegs = 16`, zero nested calls). -/
structure WireRTIds where
  allocZeroBufId : Nat
  writeBitId : Nat
  readBitId : Nat
  encNatId : Nat
  decNatId : Nat
  encFixedBitsId : Nat
  decFixedBitsId : Nat
  encBytesId : Nat
  decBytesId : Nat
  deriving DecidableEq, Repr

@[expose] def rtMaxRegs : Nat := 16

/-- `(nWords) -> bufPtr`: allocates `nWords` zeroed words on the VM heap. -/
@[expose] def rtAllocZeroBufBody : Stmt :=
  .alloc 1 0 ;; .const 2 0 ;; .const 3 0 ;; .const 4 1 ;;
  .whileLt 2 0 (.bin .add 5 1 2 ;; .store 5 0 3 ;; .bin .add 2 2 4) ;;
  .mov 0 1

/-- `(bufPtr, pos, bit) -> pos + 1`: writes `bit ∈ {0, 1}` into zero-tailed buffer. -/
@[expose] def rtWriteBitBody (w : Nat) : Stmt :=
  .mov 8 2 ;; .mov 3 1 ;; .mov 2 0 ;; .const 4 0 ;; .const 5 w ;; .const 6 1 ;;
  writeBitCore ;; .bin .add 0 3 6

/-- `(bufPtr, pos, endPos) -> (ok, bit, newPos)`: total single-bit reader. -/
@[expose] def rtReadBitBody (w : Nat) : Stmt :=
  .iteLt 1 2
    (.mov 2 1 ;; .mov 1 0 ;; .const 5 w ;; .const 6 1 ;; readBitCore ;;
     .bin .add 2 2 6 ;; .mov 1 9 ;; .const 0 1)
    (.mov 2 1 ;; .const 1 0 ;; .const 0 0)

/-- `(val, nBits, bufPtr, pos) -> pos + nBits`: writes `nBits` LSBs of `val`. -/
@[expose] def rtEncFixedBitsBody (w : Nat) : Stmt :=
  .const 4 0 ;; .const 5 w ;; .const 6 1 ;; writeKBitsCore ;; .mov 0 3

/-- `(nBits, bufPtr, pos, endPos) -> (ok, val, newPos)`: total `nBits` LSB-first reader. -/
@[expose] def rtDecFixedBitsBody (w : Nat) : Stmt :=
  .bin .sub 4 3 2 ;;
  .iteLt 4 0
    (.const 1 0 ;; .const 0 0)
    (.const 5 w ;; .const 6 1 ;; readKBitsCore ;; .mov 1 7 ;; .const 0 1)

/-- `(val, bufPtr, pos) -> newPos`: encodes `val : Nat` via `BitCodec.encode val`. -/
@[expose] def rtEncNatBody (w : Nat) : Stmt :=
  .mov 3 2 ;; .mov 2 1 ;; .const 4 0 ;; .const 5 w ;; .const 6 1 ;;
  .whileNeq 0 4 (
    writeOneCore ;; .bin .add 3 3 6 ;; .bin .and 8 0 6 ;;
    writeBitCore ;; .bin .add 3 3 6 ;; .bin .shiftRight 0 0 6) ;;
  .const 9 2 ;; .bin .add 0 3 9

/-- `(bufPtr, pos, endPos) -> (ok, val, newPos)`: total `Nat` decoder matching `decNatLoop w 0 0`. -/
@[expose] def rtDecNatBody (w : Nat) : Stmt :=
  .mov 3 2 ;; .mov 2 1 ;; .mov 1 0 ;;
  .const 4 0 ;; .const 5 w ;; .const 6 1 ;; .const 7 2 ;;
  .const 8 0 ;; .const 12 0 ;; .const 13 0 ;; .const 14 0 ;;
  .whileNeq 13 6 (
    .bin .sub 15 3 2 ;;
    .iteLt 15 7 (.const 13 1)
      (readBitCore ;; .mov 15 9 ;; .bin .add 2 2 6 ;;
       readBitCore ;; .bin .add 2 2 6 ;;
       .iteEq 15 4 (.iteEq 9 4 (.const 14 1) .skip ;; .const 13 1)
         (.iteLt 12 5 (.bin .shiftLeft 10 9 12 ;; .bin .or 8 8 10 ;; .bin .add 12 12 6)
           (.iteEq 9 4 .skip (.const 13 1))))) ;;
  .mov 1 8 ;; .mov 0 14

/-- `(bytesPtr, bufPtr, pos) -> newPos`: encodes `.bytes bs` (`[3, len, b_0, ...]`). -/
@[expose] def rtEncBytesBody (w : Nat) : Stmt :=
  .mov 12 0 ;; .load 13 12 1 ;; .mov 3 2 ;; .mov 2 1 ;;
  .const 1 8 ;; .const 4 0 ;; .const 5 w ;; .const 6 1 ;; .const 14 0 ;;
  .whileLt 14 13 (
    writeOneCore ;; .bin .add 3 3 6 ;; .bin .add 15 12 14 ;; .load 0 15 2 ;;
    writeKBitsCore ;; .bin .add 14 14 6) ;;
  .bin .add 0 3 6

/-- `(bufPtr, pos, endPos) -> (ok, bytesPtr, newPos)`: total 2-pass `.bytes` decoder. -/
@[expose] def rtDecBytesBody (w : Nat) : Stmt :=
  .mov 3 2 ;; .mov 2 1 ;; .mov 15 1 ;; .mov 1 0 ;;
  .const 0 8 ;; .const 4 0 ;; .const 5 w ;; .const 6 1 ;;
  .const 12 0 ;; .const 13 0 ;; .const 14 1 ;;
  .whileNeq 13 6 (
    .iteLt 2 3
      (readBitCore ;; .bin .add 2 2 6 ;;
       .iteEq 9 4 (.const 13 1)
         (.bin .sub 9 3 2 ;;
          .iteLt 9 0 (.const 14 0 ;; .const 13 1) (.bin .add 2 2 0 ;; .bin .add 12 12 6)))
      (.const 14 0 ;; .const 13 1)) ;;
  .iteEq 14 6
    (.mov 2 15 ;; .const 13 2 ;; .bin .add 13 12 13 ;; .alloc 13 13 ;;
     .const 14 3 ;; .store 13 0 14 ;; .store 13 1 12 ;; .const 14 0 ;;
     .whileLt 14 12 (
       .bin .add 2 2 6 ;; readKBitsCore ;;
       .bin .add 15 13 14 ;; .store 15 2 7 ;; .bin .add 14 14 6) ;;
     .bin .add 2 2 6 ;; .mov 1 13 ;; .const 0 1)
    (.mov 2 15 ;; .const 1 0 ;; .const 0 0)

/-- Runtime program-loading predicate: all 9 leaf codec functions are compiled at `rt`'s IDs. -/
structure WireRTLoaded (w : Nat) (prog : VMProg) (rt : WireRTIds) : Prop where
  allocZeroBuf : prog[rt.allocZeroBufId]? = some (compileFunc rtAllocZeroBufBody)
  writeBit : prog[rt.writeBitId]? = some (compileFunc (rtWriteBitBody w))
  readBit : prog[rt.readBitId]? = some (compileFunc (rtReadBitBody w))
  encNat : prog[rt.encNatId]? = some (compileFunc (rtEncNatBody w))
  decNat : prog[rt.decNatId]? = some (compileFunc (rtDecNatBody w))
  encFixedBits : prog[rt.encFixedBitsId]? = some (compileFunc (rtEncFixedBitsBody w))
  decFixedBits : prog[rt.decFixedBitsId]? = some (compileFunc (rtDecFixedBitsBody w))
  encBytes : prog[rt.encBytesId]? = some (compileFunc (rtEncBytesBody w))
  decBytes : prog[rt.decBytesId]? = some (compileFunc (rtDecBytesBody w))

/-- Every runtime function ID fits in `w` bits. -/
@[expose] def WireRTIds.fitsW (w : Nat) (rt : WireRTIds) : Prop :=
  Fits w rt.allocZeroBufId ∧ Fits w rt.writeBitId ∧ Fits w rt.readBitId ∧
  Fits w rt.encNatId ∧ Fits w rt.decNatId ∧ Fits w rt.encFixedBitsId ∧
  Fits w rt.decFixedBitsId ∧ Fits w rt.encBytesId ∧ Fits w rt.decBytesId

private theorem fit15 {w : Nat} (hw : 64 ≤ w) (n : Nat) (hn : n ≤ 15 := by decide) : Fits w n :=
  fit_const hw (Nat.lt_of_le_of_lt hn (by decide))

private theorem lt32_15 (n : Nat) (hn : n ≤ 15 := by decide) : n < 2 ^ 32 :=
  Nat.lt_of_le_of_lt hn (by decide)

private theorem fit_r {w fba fp : Nat} (h : Fits w (fba + fp + rtMaxRegs)) (r : Nat) (hr : r < rtMaxRegs := by decide) :
    Fits w (fba + fp + r) := fit_reg h (Nat.le_of_lt hr)

private theorem fit_fp {w fba fp m : Nat} (h : Fits w (fba + fp + m)) : Fits w (fba + fp) :=
  Nat.lt_of_le_of_lt (Nat.le_add_right _ _) h

/-! ### Zero-Bloat Arithmetic, Register, Heap, and Framing Helpers -/

private theorem cs_le {n csc : Nat} (h : 3 * (n + 1) ≤ csc) : 3 * n ≤ csc :=
  Nat.le_trans (Nat.mul_le_mul_left 3 (Nat.le_succ n)) h

private theorem lt_add {r sc k : Nat} (hr : r < sc) : r < sc + k :=
  Nat.lt_of_lt_of_le hr (Nat.le_add_right sc k)

private theorem sc_lt_add {sc k : Nat} (hk : 0 < k := by decide) : sc < sc + k :=
  Nat.lt_add_of_pos_right hk

private theorem add_lt_add {sc i j : Nat} (h : i < j := by decide) : sc + i < sc + j :=
  Nat.add_lt_add_left h sc

private theorem r_ne_sc {r sc : Nat} (hr : r < sc) : r ≠ sc := Nat.ne_of_lt hr
private theorem sc_ne_r {r sc : Nat} (hr : r < sc) : sc ≠ r := Nat.ne_of_gt hr
private theorem r_ne_add {r sc k : Nat} (hr : r < sc) : r ≠ sc + k := Nat.ne_of_lt (lt_add hr)
private theorem add_ne_r {r sc k : Nat} (hr : r < sc) : sc + k ≠ r := Nat.ne_of_gt (lt_add hr)

private theorem sc_ne_add {sc k : Nat} (hk : 0 < k := by decide) : sc ≠ sc + k :=
  Nat.ne_of_lt (sc_lt_add hk)

private theorem add_ne_sc {sc k : Nat} (hk : 0 < k := by decide) : sc + k ≠ sc :=
  Nat.ne_of_gt (sc_lt_add hk)

private theorem add_ne_add {sc i j : Nat} (h : i ≠ j := by decide) : sc + i ≠ sc + j :=
  fun heq => h (Nat.add_left_cancel heq)

private theorem r_lt_m {r sc k m : Nat} (h : sc + k ≤ m) (hr : r < sc) : r < m :=
  Nat.lt_of_lt_of_le hr (Nat.le_trans (Nat.le_add_right sc k) h)

private theorem r_le_m {r sc k m : Nat} (h : sc + k ≤ m) (hr : r < sc) : r ≤ m :=
  Nat.le_of_lt (r_lt_m h hr)

private theorem sc_lt0_m {sc k m : Nat} (h : sc + k ≤ m) (hk : 0 < k := by decide) : sc < m :=
  Nat.lt_of_lt_of_le (Nat.lt_add_of_pos_right hk) h

private theorem sc_le0_m {sc k m : Nat} (h : sc + k ≤ m) : sc ≤ m :=
  Nat.le_trans (Nat.le_add_right sc k) h

private theorem sc_lt_m {sc j k m : Nat} (h : sc + k ≤ m) (hj : j < k := by decide) : sc + j < m :=
  Nat.lt_of_lt_of_le (Nat.add_lt_add_left hj sc) h

private theorem sc_le_m {sc j k m : Nat} (h : sc + k ≤ m) (hj : j ≤ k := by decide) : sc + j ≤ m :=
  Nat.le_trans (Nat.add_le_add_left hj sc) h

private theorem r_lt {r sc b m : Nat} (h : sc + b + rtMaxRegs ≤ m) (hr : r < sc) : r < m :=
  r_lt_m (Nat.le_trans (Nat.le_add_right _ rtMaxRegs) h) hr

private theorem r_le {r sc b m : Nat} (h : sc + b + rtMaxRegs ≤ m) (hr : r < sc) : r ≤ m :=
  Nat.le_of_lt (r_lt h hr)

private theorem sc_lt0 {sc b m : Nat} (h : sc + b + rtMaxRegs ≤ m) : sc < m :=
  Nat.lt_of_lt_of_le (Nat.lt_of_le_of_lt (Nat.le_add_right sc b) (Nat.lt_add_of_pos_right (by decide : 0 < rtMaxRegs))) h

private theorem sc_le0 {sc b m : Nat} (h : sc + b + rtMaxRegs ≤ m) : sc ≤ m :=
  Nat.le_of_lt (sc_lt0 h)

private theorem sc_lt {sc b m j : Nat} (h : sc + b + rtMaxRegs ≤ m) (hj : j < 16 := by decide) : sc + j < m :=
  Nat.lt_of_lt_of_le (Nat.add_lt_add_left (Nat.lt_of_lt_of_le hj (Nat.le_add_left rtMaxRegs b)) sc) (by rw [← Nat.add_assoc]; exact h)

private theorem sc_le {sc b m j : Nat} (h : sc + b + rtMaxRegs ≤ m) (hj : j ≤ 16 := by decide) : sc + j ≤ m :=
  Nat.le_trans (Nat.add_le_add_left (Nat.le_trans hj (Nat.le_add_left rtMaxRegs b)) sc) (by rw [← Nat.add_assoc]; exact h)

private theorem sc_max_le {sc b m j : Nat} (h : sc + b + rtMaxRegs ≤ m) (hj : j ≤ b := by decide) :
    sc + j + rtMaxRegs ≤ m :=
  Nat.le_trans (Nat.add_le_add_right (Nat.add_le_add_left hj sc) rtMaxRegs) h

private theorem sc_max_add_le {sc a b c m : Nat} (h : sc + c + rtMaxRegs ≤ m) (hab : a + b ≤ c) :
    sc + a + b + rtMaxRegs ≤ m := by
  rw [Nat.add_assoc sc a b]; exact sc_max_le h hab

private theorem sc_max_add {sc a b m : Nat} (h : sc + (a + b) + rtMaxRegs ≤ m) :
    sc + a + b + rtMaxRegs ≤ m :=
  sc_max_add_le h (Nat.le_refl _)

private theorem sc_max_maxL {sc a b1 b2 m : Nat} (h : sc + (a + max b1 b2) + rtMaxRegs ≤ m) :
    sc + a + b1 + rtMaxRegs ≤ m :=
  sc_max_add_le h (Nat.add_le_add_left (Nat.le_max_left b1 b2) a)

private theorem sc_max_maxR {sc a b1 b2 m : Nat} (h : sc + (a + max b1 b2) + rtMaxRegs ≤ m) :
    sc + a + b2 + rtMaxRegs ≤ m :=
  sc_max_add_le h (Nat.add_le_add_left (Nat.le_max_right b1 b2) a)

private theorem sc_max_shift {sc k b m : Nat} (h : sc + (k + b) + rtMaxRegs ≤ m) :
    sc + k + rtMaxRegs ≤ m :=
  sc_max_le h (Nat.le_add_right k b)

private theorem sc_max_shift_le {sc j k b m : Nat} (h : sc + (k + b) + rtMaxRegs ≤ m) (hj : j ≤ k := by decide) :
    sc + j + rtMaxRegs ≤ m :=
  sc_max_le h (Nat.le_trans hj (Nat.le_add_right k b))

private theorem sc_max_drop {sc b m : Nat} (h : sc + b + rtMaxRegs ≤ m) : sc + rtMaxRegs ≤ m := by
  simpa only [Nat.add_zero] using sc_max_le h (Nat.zero_le b)

private theorem sc_max_m {sc b m k : Nat} (h : sc + b + rtMaxRegs ≤ m) (hk : k ≤ 16 := by decide) :
    sc + k ≤ m :=
  sc_le h hk

private theorem fit_lt32_n {w n : Nat} (hw : 64 ≤ w) (h : n < 2 ^ 32) : Fits w n :=
  Nat.lt_of_lt_of_le h (Nat.pow_le_pow_right (by decide : 0 < 2) (Nat.le_trans (by decide : 32 ≤ 64) hw))

private theorem lt32_r {r sc b : Nat} (h : sc + b + rtMaxRegs < 2 ^ 32) (hr : r < sc) : r < 2 ^ 32 :=
  Nat.lt_trans hr (Nat.lt_of_le_of_lt (Nat.le_trans (Nat.le_add_right sc b) (Nat.le_add_right _ rtMaxRegs)) h)

private theorem lt32_sc0 {sc b : Nat} (h : sc + b + rtMaxRegs < 2 ^ 32) : sc < 2 ^ 32 :=
  Nat.lt_of_le_of_lt (Nat.le_trans (Nat.le_add_right sc b) (Nat.le_add_right _ rtMaxRegs)) h

private theorem lt32_sc {sc b j : Nat} (h : sc + b + rtMaxRegs < 2 ^ 32) (hj : j ≤ 16 := by decide) : sc + j < 2 ^ 32 :=
  Nat.lt_of_le_of_lt (Nat.add_le_add_left (Nat.le_trans hj (Nat.le_add_left rtMaxRegs b)) sc) (by rw [← Nat.add_assoc]; exact h)

private theorem lt32_rt_r {r f : Nat} (h : f + rtMaxRegs < 2 ^ 32) (hr : r < f) : r < 2 ^ 32 :=
  Nat.lt_trans hr (Nat.lt_of_le_of_lt (Nat.le_add_right f rtMaxRegs) h)

private theorem lt32_rt0 {f : Nat} (h : f + rtMaxRegs < 2 ^ 32) : f < 2 ^ 32 :=
  Nat.lt_of_le_of_lt (Nat.le_add_right f rtMaxRegs) h

private theorem lt32_rt {f j : Nat} (h : f + rtMaxRegs < 2 ^ 32) (hj : j ≤ 16 := by decide) : f + j < 2 ^ 32 :=
  Nat.lt_of_le_of_lt (Nat.add_le_add_left hj f) h

private theorem fit_sc_r {w r sc b : Nat} (hw : 64 ≤ w) (h : sc + b + rtMaxRegs < 2 ^ 32) (hr : r < sc) : Fits w r :=
  fit_lt32_n hw (lt32_r h hr)

private theorem fit_sc0 {w sc b : Nat} (hw : 64 ≤ w) (h : sc + b + rtMaxRegs < 2 ^ 32) : Fits w sc :=
  fit_lt32_n hw (lt32_sc0 h)

private theorem fit_sc {w sc b j : Nat} (hw : 64 ≤ w) (h : sc + b + rtMaxRegs < 2 ^ 32) (hj : j ≤ 16 := by decide) : Fits w (sc + j) :=
  fit_lt32_n hw (lt32_sc h hj)

private theorem lt32_sc_le {sc b j : Nat} (h : sc + b + rtMaxRegs < 2 ^ 32) (hj : j ≤ b := by decide) :
    sc + j + rtMaxRegs < 2 ^ 32 :=
  Nat.lt_of_le_of_lt (Nat.add_le_add_right (Nat.add_le_add_left hj sc) rtMaxRegs) h

private theorem lt32_sc_add_le {sc a b c : Nat} (h : sc + c + rtMaxRegs < 2 ^ 32) (hab : a + b ≤ c) :
    sc + a + b + rtMaxRegs < 2 ^ 32 := by
  rw [Nat.add_assoc sc a b]; exact lt32_sc_le h hab

private theorem lt32_sc_add {sc a b : Nat} (h : sc + (a + b) + rtMaxRegs < 2 ^ 32) :
    sc + a + b + rtMaxRegs < 2 ^ 32 :=
  lt32_sc_add_le h (Nat.le_refl _)

private theorem lt32_sc_maxL {sc a b1 b2 : Nat} (h : sc + (a + max b1 b2) + rtMaxRegs < 2 ^ 32) :
    sc + a + b1 + rtMaxRegs < 2 ^ 32 :=
  lt32_sc_add_le h (Nat.add_le_add_left (Nat.le_max_left b1 b2) a)

private theorem lt32_sc_maxR {sc a b1 b2 : Nat} (h : sc + (a + max b1 b2) + rtMaxRegs < 2 ^ 32) :
    sc + a + b2 + rtMaxRegs < 2 ^ 32 :=
  lt32_sc_add_le h (Nat.add_le_add_left (Nat.le_max_right b1 b2) a)

private theorem lt32_sc_shift {sc k b : Nat} (h : sc + (k + b) + rtMaxRegs < 2 ^ 32) :
    sc + k + rtMaxRegs < 2 ^ 32 :=
  lt32_sc_le h (Nat.le_add_right k b)

private theorem lt32_sc_shift_le {sc j k b : Nat} (h : sc + (k + b) + rtMaxRegs < 2 ^ 32) (hj : j ≤ k := by decide) :
    sc + j + rtMaxRegs < 2 ^ 32 :=
  lt32_sc_le h (Nat.le_trans hj (Nat.le_add_right k b))

private theorem lt32_sc_drop {sc b : Nat} (h : sc + b + rtMaxRegs < 2 ^ 32) : sc + rtMaxRegs < 2 ^ 32 := by
  simpa only [Nat.add_zero] using lt32_sc_le h (Nat.zero_le b)

private theorem add1_l {c1 c2 x : Nat} (h : c1 + 1 ≤ c2 := by decide) : (c1 + x) + 1 ≤ c2 + x := by
  rw [Nat.add_right_comm]; exact Nat.add_le_add_right h x

private theorem add1_l2 {c1 c2 x y : Nat} (h : c1 + 1 ≤ c2 := by decide) : (c1 + x + y) + 1 ≤ c2 + x + y := by
  rw [Nat.add_right_comm, Nat.add_right_comm c1 x 1]; exact Nat.add_le_add_right (Nat.add_le_add_right h x) y

private theorem add1_l3 {c1 c2 x y z : Nat} (h : c1 + 1 ≤ c2 := by decide) :
    (c1 + x + y + z) + 1 ≤ c2 + x + y + z := by
  rw [Nat.add_right_comm, Nat.add_right_comm (c1 + x) y 1, Nat.add_right_comm c1 x 1]
  exact Nat.add_le_add_right (Nat.add_le_add_right (Nat.add_le_add_right h x) y) z

private theorem add_l {a b c x : Nat} (h : a + b ≤ c := by decide) : a + (b + x) ≤ c + x := by
  rw [← Nat.add_assoc]; exact Nat.add_le_add_right h x

private theorem add_l2 {a b c x y : Nat} (h : a + b ≤ c := by decide) : a + (b + x + y) ≤ c + x + y := by
  rw [← Nat.add_assoc, ← Nat.add_assoc]; exact Nat.add_le_add_right (Nat.add_le_add_right h x) y

private theorem add_l3 {a b c x y z : Nat} (h : a + b ≤ c := by decide) :
    a + (b + x + y + z) ≤ c + x + y + z := by
  rw [← Nat.add_assoc, ← Nat.add_assoc, ← Nat.add_assoc]
  exact Nat.add_le_add_right (Nat.add_le_add_right (Nat.add_le_add_right h x) y) z

private theorem add_r {a b c x : Nat} (h : a + b ≤ c := by decide) : (a + x) + b ≤ c + x := by
  rw [Nat.add_right_comm]; exact Nat.add_le_add_right h x

private theorem add_r2 {a b c x y : Nat} (h : a + b ≤ c := by decide) : (a + x + y) + b ≤ c + x + y := by
  rw [Nat.add_right_comm, Nat.add_right_comm a x b]; exact Nat.add_le_add_right (Nat.add_le_add_right h x) y

private theorem add_l_r {a b c x : Nat} (h : a + b ≤ c := by decide) : (x + a) + b ≤ x + c := by
  rw [Nat.add_assoc]; exact Nat.add_le_add_left h x

private theorem add0_l {a : Nat} : 0 + a ≤ a := Nat.le_of_eq (Nat.zero_add a)
private theorem add0_r {a : Nat} : a + 0 ≤ a := Nat.le_of_eq (Nat.add_zero a)

private theorem fit_fba_le {w fba a b : Nat} (hab : a ≤ b) (h : Fits w (fba + b)) : Fits w (fba + a) :=
  Nat.lt_of_le_of_lt (Nat.add_le_add_left hab fba) h

private theorem fit_fba_lt {w fba a b : Nat} (hab : a < b) (h : Fits w (fba + b)) : Fits w (fba + a) :=
  Nat.lt_of_lt_of_le (Nat.add_lt_add_left hab fba) (Nat.le_of_lt h)

private theorem fit_fba_hp {w fba hp a b : Nat} (hab : a ≤ b) (h : Fits w (fba + (hp + b))) : Fits w (fba + (hp + a)) :=
  fit_fba_le (Nat.add_le_add_left hab hp) h

private theorem fit_fba_hp_lt {w fba hp a b : Nat} (hab : a < b) (h : Fits w (fba + (hp + b))) : Fits w (fba + (hp + a)) :=
  fit_fba_lt (Nat.add_lt_add_left hab hp) h

private theorem fit_fba_hp0 {w fba hp b : Nat} (h : Fits w (fba + (hp + b))) : Fits w (fba + hp) := by
  simpa only [Nat.add_zero] using fit_fba_hp (Nat.zero_le b) h

private theorem disj_le {hp a b fp m : Nat} (hD : hp + b ≤ fp ∨ fp + m ≤ hp) (hab : a ≤ b) :
    hp + a ≤ fp ∨ fp + m ≤ hp :=
  hD.elim (fun h => Or.inl (Nat.le_trans (Nat.add_le_add_left hab hp) h)) Or.inr

private theorem disj_shift {hp0 hp1 a b fp m : Nat} (hD : hp0 + b ≤ fp ∨ fp + m ≤ hp0)
    (h0 : hp0 ≤ hp1) (hab : hp1 + a ≤ hp0 + b) : hp1 + a ≤ fp ∨ fp + m ≤ hp1 :=
  hD.elim (fun h => Or.inl (Nat.le_trans hab h)) (fun h => Or.inr (Nat.le_trans h h0))

private theorem disj_ne_fp {hp k b fp r m : Nat} (hD : hp + b ≤ fp ∨ fp + m ≤ hp) (hk : k < b) (hr : r < m) :
    fp + r ≠ hp + k :=
  hD.elim
    (fun h => Nat.ne_of_gt (Nat.lt_of_lt_of_le (Nat.add_lt_add_left hk hp) (Nat.le_trans h (Nat.le_add_right fp r))))
    (fun h => Nat.ne_of_lt (Nat.lt_of_lt_of_le (Nat.add_lt_add_left hr fp) (Nat.le_trans h (Nat.le_add_right hp k))))

private theorem disj_ne_fp0 {hp b fp r m : Nat} (hD : hp + b ≤ fp ∨ fp + m ≤ hp) (hb : 0 < b := by decide) (hr : r < m) :
    fp + r ≠ hp := by
  simpa only [Nat.add_zero] using disj_ne_fp hD hb hr

private theorem disj_out_fp {a lo hi fp m : Nat} (hD : hi ≤ fp ∨ fp + m ≤ lo) (h1 : lo ≤ a) (h2 : a < hi) :
    a < fp ∨ fp + m ≤ a :=
  hD.elim (fun h => Or.inl (Nat.lt_of_lt_of_le h2 h)) (fun h => Or.inr (Nat.le_trans h h1))

private theorem disj_out_fp_hp {hp k b fp m : Nat} (hD : hp + b ≤ fp ∨ fp + m ≤ hp) (hk : k < b) :
    hp + k < fp ∨ fp + m ≤ hp + k :=
  disj_out_fp hD (Nat.le_add_right hp k) (Nat.add_lt_add_left hk hp)

private theorem disj_out_fp_hp0 {hp b fp m : Nat} (hD : hp + b ≤ fp ∨ fp + m ≤ hp) (hb : 0 < b := by decide) :
    hp < fp ∨ fp + m ≤ hp := by
  simpa only [Nat.add_zero] using disj_out_fp_hp hD hb

private theorem div_lt_nw {k p nWords w : Nat} (hk : k < p) (hp : p ≤ nWords * w) : k / w < nWords :=
  Nat.div_lt_of_lt_mul (by rw [Nat.mul_comm]; exact Nat.lt_of_lt_of_le hk hp)

private theorem div_lt_nw_add {k p d nWords w : Nat} (hk : k < p) (hp : p + d ≤ nWords * w) : k / w < nWords :=
  div_lt_nw (Nat.lt_of_lt_of_le hk (Nat.le_add_right p d)) hp

private theorem div_lt_nw_mid {p k d nWords w : Nat} (hk : k < d) (hp : p + d ≤ nWords * w) : (p + k) / w < nWords :=
  div_lt_nw (Nat.add_lt_add_left hk p) hp

private theorem pres2_mono_hi {m0 m1 : Nat → Nat} {lo1 hi1 lo2 hi2 hi2' : Nat} (h : PresOutside2 m0 m1 lo1 hi1 lo2 hi2) (hle : hi2 ≤ hi2') :
    PresOutside2 m0 m1 lo1 hi1 lo2 hi2' :=
  presOutside2_mono h ⟨Nat.le_refl _, Nat.le_refl _⟩ ⟨Nat.le_refl _, hle⟩

private theorem pres2_mono_lo {m0 m1 : Nat → Nat} {lo1 hi1 lo2 lo2' hi2 : Nat} (h : PresOutside2 m0 m1 lo1 hi1 lo2 hi2) (hle : lo2' ≤ lo2) :
    PresOutside2 m0 m1 lo1 hi1 lo2' hi2 :=
  presOutside2_mono h ⟨Nat.le_refl _, Nat.le_refl _⟩ ⟨hle, Nat.le_refl _⟩

private theorem pres2_trans_hp {m0 m1 m2 : Nat → Nat} {lo1 hi1 hp0 hp1 hp2 : Nat}
    (h01 : PresOutside2 m0 m1 lo1 hi1 hp0 hp1) (h12 : PresOutside2 m1 m2 lo1 hi1 hp1 hp2)
    (hle01 : hp0 ≤ hp1) (hle12 : hp1 ≤ hp2) :
    PresOutside2 m0 m2 lo1 hi1 hp0 hp2 :=
  presOutside2_trans (pres2_mono_hi h01 hle12) (pres2_mono_lo h12 hle01)

private theorem memNe_out {a addr lo2 hi2 : Nat} (ha : a < lo2 ∨ hi2 ≤ a) (h1 : lo2 ≤ addr) (h2 : addr < hi2) : a ≠ addr :=
  ha.elim (fun h => Nat.ne_of_lt (Nat.lt_of_lt_of_le h h1)) (fun h => Nat.ne_of_gt (Nat.lt_of_lt_of_le h2 h))

private theorem memNe_out0 {a lo2 hi2 : Nat} (ha : a < lo2 ∨ hi2 ≤ a) (h : lo2 < hi2) : a ≠ lo2 :=
  memNe_out ha (Nat.le_refl lo2) h

private theorem hp_sub_le {hp0 hp1 b : Nat} (h : hp1 ≤ hp0 + b) : hp1 - hp0 ≤ b :=
  Nat.sub_le_of_le_add (by rw [Nat.add_comm]; exact h)

private theorem hp_add_le_of_sub {hp0 hp1 b : Nat} (h0 : hp0 ≤ hp1) (h1 : hp1 - hp0 ≤ b) : hp1 ≤ hp0 + b := by
  have := Nat.add_le_add_left h1 hp0; rwa [Nat.add_sub_of_le h0] at this

private theorem fit_fp_add {w fba fp frameOff maxR : Nat} (hFr : Fits w (fba + fp + maxR))
    (hMax : frameOff + rtMaxRegs ≤ maxR) : Fits w (fp + frameOff) :=
  Nat.lt_of_le_of_lt (Nat.le_trans (Nat.add_le_add_right (Nat.le_add_left fp fba) frameOff)
    (Nat.add_le_add_left (Nat.le_trans (Nat.le_add_right frameOff rtMaxRegs) hMax) (fba + fp))) hFr

private theorem div_lt_nw0 {k p nWords w : Nat} (hk : k < p) (hp : p ≤ nWords * w) : (0 + k) / w < nWords := by
  rw [Nat.zero_add]; exact div_lt_nw hk hp

private theorem disj_shift_g {hp0 hp1 a hi fp m : Nat} (hD : hi ≤ fp ∨ fp + m ≤ hp0)
    (h0 : hp0 ≤ hp1) (hab : hp1 + a ≤ hi) : hp1 + a ≤ fp ∨ fp + m ≤ hp1 :=
  hD.elim (fun h => Or.inl (Nat.le_trans hab h)) (fun h => Or.inr (Nat.le_trans h h0))

private theorem disj_ne_fp_range {a lo hi fp r m : Nat} (hD : hi ≤ fp ∨ fp + m ≤ lo)
    (h1 : lo ≤ a) (h2 : a < hi) (hr : r < m) : a ≠ fp + r :=
  hD.elim
    (fun h => Nat.ne_of_lt (Nat.lt_of_lt_of_le h2 (Nat.le_trans h (Nat.le_add_right fp r))))
    (fun h => Nat.ne_of_gt (Nat.lt_of_lt_of_le (Nat.add_lt_add_left hr fp) (Nat.le_trans h h1)))

private theorem pres2_join_hp {m0 m1 m2 : Nat → Nat} {fp fp1 fp2 maxR hp0 hp1 hp1' hp2 hp2' : Nat}
    (h01 : PresOutside2 m0 m1 fp1 (fp1 + maxR) hp0 hp1)
    (h12 : PresOutside2 m1 m2 fp2 (fp2 + maxR) hp1' hp2')
    (hfp1 : fp1 = fp) (hfp2 : fp2 = fp) (h1 : hp1' = hp1) (h2 : hp2' = hp2)
    (hle0 : hp0 ≤ hp1) (hle1 : hp1 ≤ hp2) :
    PresOutside2 m0 m2 fp (fp + maxR) hp0 hp2 := by
  subst hfp1; subst hfp2; subst h1; subst h2
  exact pres2_trans_hp h01 h12 hle0 hle1

private theorem le_const_add_r {a b x : Nat} (h : a ≤ b := by decide) : a ≤ b + x :=
  Nat.le_trans h (Nat.le_add_right b x)

private theorem le_const_add2 {a b x y : Nat} (h : a ≤ b := by decide) : a ≤ b + x + y :=
  Nat.le_trans (le_const_add_r h) (Nat.le_add_right _ y)

private theorem le_const_add3 {a b x y z : Nat} (h : a ≤ b := by decide) : a ≤ b + x + y + z :=
  Nat.le_trans (le_const_add2 h) (Nat.le_add_right _ z)

private theorem add_le_of_not_lt_sub {a b c : Nat} (hab : a ≤ b) (h : ¬ b - a < c) : a + c ≤ b := by
  have := Nat.add_le_of_le_sub hab (Nat.not_lt.mp h); rwa [Nat.add_comm] at this

private theorem stmtFitsW_cores {w : Nat} (hw : 64 ≤ w) :
    StmtFitsW w writeOneCore ∧ StmtFitsW w writeBitCore ∧ StmtFitsW w readBitCore ∧
    StmtFitsW w writeKBitsCore ∧ StmtFitsW w readKBitsCore := by
  have hWO : StmtFitsW w writeOneCore :=
    ⟨⟨fit15 hw 9, fit15 hw 3, lt32_15 5⟩, ⟨fit15 hw 10, fit15 hw 3, lt32_15 5⟩, ⟨fit15 hw 9, fit15 hw 2, lt32_15 9⟩,
     ⟨fit15 hw 11, fit15 hw 9, fit15 hw 0⟩, ⟨fit15 hw 10, fit15 hw 6, lt32_15 10⟩, ⟨fit15 hw 11, fit15 hw 11, lt32_15 10⟩, ⟨fit15 hw 9, fit15 hw 0, fit15 hw 11⟩⟩
  have hWB : StmtFitsW w writeBitCore := ⟨fit15 hw 8, fit15 hw 4, trivial, hWO⟩
  have hRB : StmtFitsW w readBitCore :=
    ⟨⟨fit15 hw 10, fit15 hw 2, lt32_15 5⟩, ⟨fit15 hw 11, fit15 hw 2, lt32_15 5⟩, ⟨fit15 hw 10, fit15 hw 1, lt32_15 10⟩,
     ⟨fit15 hw 10, fit15 hw 10, fit15 hw 0⟩, ⟨fit15 hw 10, fit15 hw 10, lt32_15 11⟩, ⟨fit15 hw 9, fit15 hw 10, lt32_15 6⟩⟩
  refine ⟨hWO, hWB, hRB, ?_, ?_⟩
  · exact ⟨⟨fit15 hw 7, fit15 hw 0⟩, fit15 hw 7, fit15 hw 1, ⟨fit15 hw 8, fit15 hw 0, lt32_15 6⟩, hWB,
      ⟨fit15 hw 0, fit15 hw 0, lt32_15 6⟩, ⟨fit15 hw 3, fit15 hw 3, lt32_15 6⟩, ⟨fit15 hw 7, fit15 hw 7, lt32_15 6⟩⟩
  · exact ⟨⟨fit15 hw 7, fit15 hw 0⟩, ⟨fit15 hw 8, fit15 hw 0⟩, fit15 hw 8, fit15 hw 0, hRB, ⟨fit15 hw 9, fit15 hw 9, lt32_15 8⟩,
      ⟨fit15 hw 7, fit15 hw 7, lt32_15 9⟩, ⟨fit15 hw 2, fit15 hw 2, lt32_15 6⟩, ⟨fit15 hw 8, fit15 hw 8, lt32_15 6⟩⟩

theorem stmtFitsW_rtBodies {w : Nat} (hw : 64 ≤ w) :
    StmtFitsW w rtAllocZeroBufBody ∧ StmtFitsW w (rtWriteBitBody w) ∧
    StmtFitsW w (rtReadBitBody w) ∧ StmtFitsW w (rtEncFixedBitsBody w) ∧
    StmtFitsW w (rtDecFixedBitsBody w) ∧ StmtFitsW w (rtEncNatBody w) ∧
    StmtFitsW w (rtDecNatBody w) ∧ StmtFitsW w (rtEncBytesBody w) ∧
    StmtFitsW w (rtDecBytesBody w) := by
  have hwF : Fits w w := Nat.lt_two_pow_self
  obtain ⟨hWO, hWB, hRB, hWK, hRK⟩ := stmtFitsW_cores hw
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · exact ⟨⟨fit15 hw 1, fit15 hw 0⟩, ⟨fit15 hw 2, fit15 hw 0⟩, ⟨fit15 hw 3, fit15 hw 0⟩, ⟨fit15 hw 4, fit15 hw 1⟩, ⟨fit15 hw 2, fit15 hw 0, ⟨fit15 hw 5, fit15 hw 1, lt32_15 2⟩, ⟨fit15 hw 5, fit15 hw 0, fit15 hw 3⟩, ⟨fit15 hw 2, fit15 hw 2, lt32_15 4⟩⟩, ⟨fit15 hw 0, fit15 hw 1⟩⟩
  · exact ⟨⟨fit15 hw 8, fit15 hw 2⟩, ⟨fit15 hw 3, fit15 hw 1⟩, ⟨fit15 hw 2, fit15 hw 0⟩, ⟨fit15 hw 4, fit15 hw 0⟩, ⟨fit15 hw 5, hwF⟩, ⟨fit15 hw 6, fit15 hw 1⟩, hWB, ⟨fit15 hw 0, fit15 hw 3, lt32_15 6⟩⟩
  · exact ⟨fit15 hw 1, fit15 hw 2, ⟨⟨fit15 hw 2, fit15 hw 1⟩, ⟨fit15 hw 1, fit15 hw 0⟩, ⟨fit15 hw 5, hwF⟩, ⟨fit15 hw 6, fit15 hw 1⟩, hRB, ⟨fit15 hw 2, fit15 hw 2, lt32_15 6⟩, ⟨fit15 hw 1, fit15 hw 9⟩, ⟨fit15 hw 0, fit15 hw 1⟩⟩, ⟨⟨fit15 hw 2, fit15 hw 1⟩, ⟨fit15 hw 1, fit15 hw 0⟩, ⟨fit15 hw 0, fit15 hw 0⟩⟩⟩
  · exact ⟨⟨fit15 hw 4, fit15 hw 0⟩, ⟨fit15 hw 5, hwF⟩, ⟨fit15 hw 6, fit15 hw 1⟩, hWK, ⟨fit15 hw 0, fit15 hw 3⟩⟩
  · exact ⟨⟨fit15 hw 4, fit15 hw 3, lt32_15 2⟩, fit15 hw 4, fit15 hw 0, ⟨⟨fit15 hw 1, fit15 hw 0⟩, ⟨fit15 hw 0, fit15 hw 0⟩⟩, ⟨⟨fit15 hw 5, hwF⟩, ⟨fit15 hw 6, fit15 hw 1⟩, hRK, ⟨fit15 hw 1, fit15 hw 7⟩, ⟨fit15 hw 0, fit15 hw 1⟩⟩⟩
  · exact ⟨⟨fit15 hw 3, fit15 hw 2⟩, ⟨fit15 hw 2, fit15 hw 1⟩, ⟨fit15 hw 4, fit15 hw 0⟩, ⟨fit15 hw 5, hwF⟩, ⟨fit15 hw 6, fit15 hw 1⟩, ⟨fit15 hw 0, fit15 hw 4, hWO, ⟨fit15 hw 3, fit15 hw 3, lt32_15 6⟩, ⟨fit15 hw 8, fit15 hw 0, lt32_15 6⟩, hWB, ⟨fit15 hw 3, fit15 hw 3, lt32_15 6⟩, ⟨fit15 hw 0, fit15 hw 0, lt32_15 6⟩⟩, ⟨fit15 hw 9, fit15 hw 2⟩, ⟨fit15 hw 0, fit15 hw 3, lt32_15 9⟩⟩
  · exact ⟨⟨fit15 hw 3, fit15 hw 2⟩, ⟨fit15 hw 2, fit15 hw 1⟩, ⟨fit15 hw 1, fit15 hw 0⟩, ⟨fit15 hw 4, fit15 hw 0⟩, ⟨fit15 hw 5, hwF⟩, ⟨fit15 hw 6, fit15 hw 1⟩, ⟨fit15 hw 7, fit15 hw 2⟩, ⟨fit15 hw 8, fit15 hw 0⟩, ⟨fit15 hw 12, fit15 hw 0⟩, ⟨fit15 hw 13, fit15 hw 0⟩, ⟨fit15 hw 14, fit15 hw 0⟩, ⟨fit15 hw 13, fit15 hw 6, ⟨fit15 hw 15, fit15 hw 3, lt32_15 2⟩, fit15 hw 15, fit15 hw 7, ⟨fit15 hw 13, fit15 hw 1⟩, hRB, ⟨fit15 hw 15, fit15 hw 9⟩, ⟨fit15 hw 2, fit15 hw 2, lt32_15 6⟩, hRB, ⟨fit15 hw 2, fit15 hw 2, lt32_15 6⟩, fit15 hw 15, fit15 hw 4, ⟨⟨fit15 hw 9, fit15 hw 4, ⟨fit15 hw 14, fit15 hw 1⟩, trivial⟩, ⟨fit15 hw 13, fit15 hw 1⟩⟩, fit15 hw 12, fit15 hw 5, ⟨⟨fit15 hw 10, fit15 hw 9, lt32_15 12⟩, ⟨fit15 hw 8, fit15 hw 8, lt32_15 10⟩, ⟨fit15 hw 12, fit15 hw 12, lt32_15 6⟩⟩, ⟨fit15 hw 9, fit15 hw 4, trivial, ⟨fit15 hw 13, fit15 hw 1⟩⟩⟩, ⟨fit15 hw 1, fit15 hw 8⟩, ⟨fit15 hw 0, fit15 hw 14⟩⟩
  · exact ⟨⟨fit15 hw 12, fit15 hw 0⟩, ⟨fit15 hw 13, fit15 hw 12, fit15 hw 1⟩, ⟨fit15 hw 3, fit15 hw 2⟩, ⟨fit15 hw 2, fit15 hw 1⟩, ⟨fit15 hw 1, fit15 hw 8⟩, ⟨fit15 hw 4, fit15 hw 0⟩, ⟨fit15 hw 5, hwF⟩, ⟨fit15 hw 6, fit15 hw 1⟩, ⟨fit15 hw 14, fit15 hw 0⟩, ⟨fit15 hw 14, fit15 hw 13, hWO, ⟨fit15 hw 3, fit15 hw 3, lt32_15 6⟩, ⟨fit15 hw 15, fit15 hw 12, lt32_15 14⟩, ⟨fit15 hw 0, fit15 hw 15, fit15 hw 2⟩, hWK, ⟨fit15 hw 14, fit15 hw 14, lt32_15 6⟩⟩, ⟨fit15 hw 0, fit15 hw 3, lt32_15 6⟩⟩
  · exact ⟨⟨fit15 hw 3, fit15 hw 2⟩, ⟨fit15 hw 2, fit15 hw 1⟩, ⟨fit15 hw 15, fit15 hw 1⟩, ⟨fit15 hw 1, fit15 hw 0⟩, ⟨fit15 hw 0, fit15 hw 8⟩, ⟨fit15 hw 4, fit15 hw 0⟩, ⟨fit15 hw 5, hwF⟩, ⟨fit15 hw 6, fit15 hw 1⟩, ⟨fit15 hw 12, fit15 hw 0⟩, ⟨fit15 hw 13, fit15 hw 0⟩, ⟨fit15 hw 14, fit15 hw 1⟩, ⟨fit15 hw 13, fit15 hw 6, fit15 hw 2, fit15 hw 3, ⟨hRB, ⟨fit15 hw 2, fit15 hw 2, lt32_15 6⟩, fit15 hw 9, fit15 hw 4, ⟨fit15 hw 13, fit15 hw 1⟩, ⟨⟨fit15 hw 9, fit15 hw 3, lt32_15 2⟩, fit15 hw 9, fit15 hw 0, ⟨⟨fit15 hw 14, fit15 hw 0⟩, ⟨fit15 hw 13, fit15 hw 1⟩⟩, ⟨⟨fit15 hw 2, fit15 hw 2, lt32_15 0⟩, ⟨fit15 hw 12, fit15 hw 12, lt32_15 6⟩⟩⟩⟩, ⟨⟨fit15 hw 14, fit15 hw 0⟩, ⟨fit15 hw 13, fit15 hw 1⟩⟩⟩, fit15 hw 14, fit15 hw 6, ⟨⟨fit15 hw 2, fit15 hw 15⟩, ⟨fit15 hw 13, fit15 hw 2⟩, ⟨fit15 hw 13, fit15 hw 12, lt32_15 13⟩, ⟨fit15 hw 13, fit15 hw 13⟩, ⟨fit15 hw 14, fit15 hw 3⟩, ⟨fit15 hw 13, fit15 hw 0, fit15 hw 14⟩, ⟨fit15 hw 13, fit15 hw 1, fit15 hw 12⟩, ⟨fit15 hw 14, fit15 hw 0⟩, ⟨fit15 hw 14, fit15 hw 12, ⟨fit15 hw 2, fit15 hw 2, lt32_15 6⟩, hRK, ⟨fit15 hw 15, fit15 hw 13, lt32_15 14⟩, ⟨fit15 hw 15, fit15 hw 2, fit15 hw 7⟩, ⟨fit15 hw 14, fit15 hw 14, lt32_15 6⟩⟩, ⟨fit15 hw 2, fit15 hw 2, lt32_15 6⟩, ⟨fit15 hw 1, fit15 hw 13⟩, ⟨fit15 hw 0, fit15 hw 1⟩⟩, ⟨⟨fit15 hw 2, fit15 hw 15⟩, ⟨fit15 hw 1, fit15 hw 0⟩, ⟨fit15 hw 0, fit15 hw 0⟩⟩⟩

theorem stmtCodeLen_rtBodies (w : Nat) :
    stmtCodeLen rtAllocZeroBufBody ≤ 12 ∧ stmtCodeLen (rtWriteBitBody w) ≤ 16 ∧
    stmtCodeLen (rtReadBitBody w) ≤ 20 ∧ stmtCodeLen (rtEncFixedBitsBody w) ≤ 25 ∧
    stmtCodeLen (rtDecFixedBitsBody w) ≤ 26 ∧ stmtCodeLen (rtEncNatBody w) ≤ 30 ∧
    stmtCodeLen (rtDecNatBody w) ≤ 55 ∧ stmtCodeLen (rtEncBytesBody w) ≤ 44 ∧
    stmtCodeLen (rtDecBytesBody w) ≤ 80 := by
  have hWO : stmtCodeLen writeOneCore = 7 := rfl
  have hWB : stmtCodeLen writeBitCore = 9 := rfl
  have hRB : stmtCodeLen readBitCore = 6 := rfl
  have hWK : stmtCodeLen writeKBitsCore = 17 := rfl
  have hRK : stmtCodeLen readKBitsCore = 15 := rfl
  simp only [rtAllocZeroBufBody, rtWriteBitBody, rtReadBitBody, rtEncFixedBitsBody,
    rtDecFixedBitsBody, rtEncNatBody, rtDecNatBody, rtEncBytesBody, rtDecBytesBody,
    stmtCodeLen, hWO, hWB, hRB, hWK, hRK]
  decide

/-! ### Zero-Bloat Step Helpers (`RegStep`, `MemStep`, `AllocStep`, `s_*`) & Core Bit-Macro Proofs -/

private structure RegStep (st0 st1 : VMState) (fnId pc1 d val : Nat) : Prop where
  fn : st1.curFn = fnId
  pc : st1.pc = pc1
  fp : st1.fp = st0.fp
  hp : st1.hp = st0.hp
  cs : st1.callStack = st0.callStack
  steps : st1.steps = st0.steps + 1
  bank0 : st1.bank0 = st0.bank0
  regSelf : st1.reg d = val
  regNe : ∀ r, r ≠ d → st1.reg r = st0.reg r
  memNe : ∀ a, a ≠ st0.fp + d → st1.mem a = st0.mem a

private theorem ne_of_out {a base d maxR : Nat} (ha : a < base ∨ base + maxR ≤ a) (hd : d < maxR) : a ≠ base + d :=
  ha.elim (fun h => Nat.ne_of_lt (Nat.lt_of_lt_of_le h (Nat.le_add_right base d)))
    (fun h => Nat.ne_of_gt (Nat.lt_of_lt_of_le (Nat.add_lt_add_left hd base) h))

private theorem RegStep.pres {st0 st1 : VMState} {fnId pc1 d val maxR lo2 hi2 : Nat}
    (h : RegStep st0 st1 fnId pc1 d val) (hd : d < maxR) :
    PresOutside2 st0.mem st1.mem st0.fp (st0.fp + maxR) lo2 hi2 :=
  fun a ha1 _ => h.memNe a (ne_of_out ha1 hd)

private theorem RegStep.mkOf {st0 : VMState} {fnId pc1 d val : Nat} (hFn : st0.curFn = fnId) :
    RegStep st0 { st0.setReg d val with pc := pc1, steps := st0.steps + 1 } fnId pc1 d val :=
  ⟨hFn, rfl, rfl, rfl, rfl, rfl, rfl, reg_setReg_self st0 d val,
    fun _ hne => reg_setReg_ne st0 hne val, fun _ hne => by simp [VMState.setReg, Function.update, hne]⟩

private structure MemStep (st0 st1 : VMState) (fnId pc1 addr val : Nat) : Prop where
  fn : st1.curFn = fnId
  pc : st1.pc = pc1
  fp : st1.fp = st0.fp
  hp : st1.hp = st0.hp
  cs : st1.callStack = st0.callStack
  steps : st1.steps = st0.steps + 1
  bank0 : st1.bank0 = st0.bank0
  memSelf : st1.mem addr = val
  memNe : ∀ a, a ≠ addr → st1.mem a = st0.mem a

private theorem MemStep.mkOf {st0 : VMState} {fnId pc1 addr val : Nat} (hFn : st0.curFn = fnId) :
    MemStep st0 { st0.writeMem addr val with pc := pc1, steps := st0.steps + 1 } fnId pc1 addr val :=
  ⟨hFn, rfl, rfl, rfl, rfl, rfl, rfl, by simp [VMState.writeMem],
    fun _ hne => by simp [VMState.writeMem, Function.update, hne]⟩

private structure AllocStep (st0 st1 : VMState) (fnId pc1 d n : Nat) : Prop where
  fn : st1.curFn = fnId
  pc : st1.pc = pc1
  fp : st1.fp = st0.fp
  hp : st1.hp = st0.hp + n
  cs : st1.callStack = st0.callStack
  steps : st1.steps = st0.steps + 1
  bank0 : st1.bank0 = st0.bank0
  regSelf : st1.reg d = st0.hp
  regNe : ∀ r, r ≠ d → st1.reg r = st0.reg r
  memNe : ∀ a, a ≠ st0.fp + d → st1.mem a = st0.mem a

private theorem AllocStep.pres {st0 st1 : VMState} {fnId pc1 d n maxR lo2 hi2 : Nat}
    (h : AllocStep st0 st1 fnId pc1 d n) (hd : d < maxR) :
    PresOutside2 st0.mem st1.mem st0.fp (st0.fp + maxR) lo2 hi2 :=
  fun a ha1 _ => h.memNe a (ne_of_out ha1 hd)

section StepHelpers
variable {w fba csc : Nat} {prog : VMProg} {fnId basePC maxR : Nat} {st0 : VMState} {Post : VMState → Prop}

private theorem s_seq {k1 h1 k2 h2 : Nat} {s1 s2 : Stmt} {Mid : VMState → Prop}
    (hC : CodeAt prog fnId basePC (compileStmt basePC (.seq s1 s2)))
    (hFr : Fits w (fba + st0.fp + maxR)) (hCS : 3 * st0.callStack.length ≤ csc)
    (h1E : CodeAt prog fnId basePC (compileStmt basePC s1) → ExecAt w fba csc prog fnId basePC s1 st0 k1 h1 Mid)
    (h2E : ∀ st1, Mid st1 → st1.curFn = fnId → st1.pc = st1.pc →
      st1.fp = st0.fp → st1.callStack = st0.callStack → st0.hp ≤ st1.hp → st1.hp - st0.hp ≤ h1 →
      st0.steps ≤ st1.steps → st1.steps - st0.steps ≤ k1 → st1.bank0 = st0.bank0 →
      Fits w (fba + st1.fp + maxR) → 3 * st1.callStack.length ≤ csc →
      CodeAt prog fnId st1.pc (compileStmt st1.pc s2) →
      ExecAt w fba csc prog fnId st1.pc s2 st1 k2 h2 Post) :
    ExecAt w fba csc prog fnId basePC (.seq s1 s2) st0 (k1 + k2) (h1 + h2) Post :=
  exec_seq (h1E (CodeAt_seq_left hC)) fun st1 hm hfn hpc hfp hcs hh1 hh2 hs1 hs2 hb => by
    have h := h2E st1 hm hfn rfl hfp hcs hh1 hh2 hs1 hs2 hb (by rw [hfp]; exact hFr) (by rw [hcs]; exact hCS) (hpc ▸ CodeAt_seq_right hC)
    rwa [hpc] at h

private theorem s_const {d imm k2 h2 : Nat} {s2 : Stmt}
    (hC : CodeAt prog fnId basePC (compileStmt basePC (.seq (.const d imm) s2)))
    (hFn : st0.curFn = fnId) (hPC : st0.pc = basePC) (hFr : Fits w (fba + st0.fp + maxR))
    (hCS : 3 * st0.callStack.length ≤ csc) (hd : d < maxR) (hImm : Fits w imm)
    (hR : ∀ st1, RegStep st0 st1 fnId st1.pc d imm → Fits w (fba + st1.fp + maxR) →
      3 * st1.callStack.length ≤ csc → CodeAt prog fnId st1.pc (compileStmt st1.pc s2) →
      ExecAt w fba csc prog fnId st1.pc s2 st1 k2 h2 Post) :
    ExecAt w fba csc prog fnId basePC (.seq (.const d imm) s2) st0 (k2 + 1) h2 Post :=
  exec_weaken (exec_const_seq hC hFn hPC (fit_fp hFr) hCS (fit_reg hFr (Nat.le_of_lt hd)) hImm
    (hR _ (RegStep.mkOf hFn) hFr hCS (CodeAt_seq_right hC))) (Nat.le_of_eq (Nat.add_comm 1 k2)) (Nat.le_refl _) (fun _ h => h)

private theorem s_mov {d s k2 h2 : Nat} {s2 : Stmt}
    (hC : CodeAt prog fnId basePC (compileStmt basePC (.seq (.mov d s) s2)))
    (hFn : st0.curFn = fnId) (hPC : st0.pc = basePC) (hFr : Fits w (fba + st0.fp + maxR))
    (hCS : 3 * st0.callStack.length ≤ csc) (hd : d < maxR) (hs : s < maxR)
    (hR : ∀ st1, RegStep st0 st1 fnId st1.pc d (st0.reg s) → Fits w (fba + st1.fp + maxR) →
      3 * st1.callStack.length ≤ csc → CodeAt prog fnId st1.pc (compileStmt st1.pc s2) →
      ExecAt w fba csc prog fnId st1.pc s2 st1 k2 h2 Post) :
    ExecAt w fba csc prog fnId basePC (.seq (.mov d s) s2) st0 (k2 + 1) h2 Post :=
  exec_weaken (exec_mov_seq hC hFn hPC (fit_fp hFr) hCS (fit_reg hFr (Nat.le_of_lt hd)) (fit_reg hFr (Nat.le_of_lt hs))
    (hR _ (RegStep.mkOf hFn) hFr hCS (CodeAt_seq_right hC))) (Nat.le_of_eq (Nat.add_comm 1 k2)) (Nat.le_refl _) (fun _ h => h)

private theorem s_bin {op : RAMBinOp} {d a b k2 h2 : Nat} {s2 : Stmt}
    (hC : CodeAt prog fnId basePC (compileStmt basePC (.seq (.bin op d a b) s2)))
    (hFn : st0.curFn = fnId) (hPC : st0.pc = basePC) (hFr : Fits w (fba + st0.fp + maxR))
    (hCS : 3 * st0.callStack.length ≤ csc) (hd : d < maxR) (ha : a < maxR) (hb : b < maxR)
    (hV : Fits w (op.eval (st0.reg a) (st0.reg b)))
    (hR : ∀ st1, RegStep st0 st1 fnId st1.pc d (op.eval (st0.reg a) (st0.reg b)) → Fits w (fba + st1.fp + maxR) →
      3 * st1.callStack.length ≤ csc → CodeAt prog fnId st1.pc (compileStmt st1.pc s2) →
      ExecAt w fba csc prog fnId st1.pc s2 st1 k2 h2 Post) :
    ExecAt w fba csc prog fnId basePC (.seq (.bin op d a b) s2) st0 (k2 + 1) h2 Post :=
  exec_weaken (exec_bin_seq hC hFn hPC (fit_fp hFr) hCS (fit_reg hFr (Nat.le_of_lt hd)) (fit_reg hFr (Nat.le_of_lt ha))
    (fit_reg hFr (Nat.le_of_lt hb)) hV (hR _ (RegStep.mkOf hFn) hFr hCS (CodeAt_seq_right hC))) (Nat.le_of_eq (Nat.add_comm 1 k2)) (Nat.le_refl _) (fun _ h => h)

private theorem s_load {d base off k2 h2 : Nat} {s2 : Stmt}
    (hC : CodeAt prog fnId basePC (compileStmt basePC (.seq (.load d base off) s2)))
    (hFn : st0.curFn = fnId) (hPC : st0.pc = basePC) (hFr : Fits w (fba + st0.fp + maxR))
    (hCS : 3 * st0.callStack.length ≤ csc) (hd : d < maxR) (hb : base < maxR)
    (hAddr : Fits w (fba + (st0.reg base + off)))
    (hR : ∀ st1, RegStep st0 st1 fnId st1.pc d (st0.mem (st0.reg base + off)) → Fits w (fba + st1.fp + maxR) →
      3 * st1.callStack.length ≤ csc → CodeAt prog fnId st1.pc (compileStmt st1.pc s2) →
      ExecAt w fba csc prog fnId st1.pc s2 st1 k2 h2 Post) :
    ExecAt w fba csc prog fnId basePC (.seq (.load d base off) s2) st0 (k2 + 1) h2 Post :=
  exec_weaken (exec_load_seq hC hFn hPC (fit_fp hFr) hCS (fit_reg hFr (Nat.le_of_lt hd)) (fit_reg hFr (Nat.le_of_lt hb))
    hAddr (hR _ (RegStep.mkOf hFn) hFr hCS (CodeAt_seq_right hC))) (Nat.le_of_eq (Nat.add_comm 1 k2)) (Nat.le_refl _) (fun _ h => h)

private theorem s_store {base off val k2 h2 : Nat} {s2 : Stmt}
    (hC : CodeAt prog fnId basePC (compileStmt basePC (.seq (.store base off val) s2)))
    (hFn : st0.curFn = fnId) (hPC : st0.pc = basePC) (hFr : Fits w (fba + st0.fp + maxR))
    (hCS : 3 * st0.callStack.length ≤ csc) (hb : base < maxR) (hv : val < maxR)
    (hAddr : Fits w (fba + (st0.reg base + off)))
    (hR : ∀ st1, MemStep st0 st1 fnId st1.pc (st0.reg base + off) (st0.reg val) → Fits w (fba + st1.fp + maxR) →
      3 * st1.callStack.length ≤ csc → CodeAt prog fnId st1.pc (compileStmt st1.pc s2) →
      ExecAt w fba csc prog fnId st1.pc s2 st1 k2 h2 Post) :
    ExecAt w fba csc prog fnId basePC (.seq (.store base off val) s2) st0 (k2 + 1) h2 Post :=
  exec_weaken (exec_store_seq hC hFn hPC (fit_fp hFr) hCS (fit_reg hFr (Nat.le_of_lt hb)) (fit_reg hFr (Nat.le_of_lt hv))
    hAddr (hR _ (MemStep.mkOf hFn) hFr hCS (CodeAt_seq_right hC))) (Nat.le_of_eq (Nat.add_comm 1 k2)) (Nat.le_refl _) (fun _ h => h)

private theorem s_alloc {d nReg k2 h2 : Nat} {s2 : Stmt}
    (hC : CodeAt prog fnId basePC (compileStmt basePC (.seq (.alloc d nReg) s2)))
    (hFn : st0.curFn = fnId) (hPC : st0.pc = basePC) (hFr : Fits w (fba + st0.fp + maxR))
    (hCS : 3 * st0.callStack.length ≤ csc) (hd : d < maxR) (hn : nReg < maxR)
    (hHp : Fits w (st0.hp + st0.reg nReg))
    (hR : ∀ st1, AllocStep st0 st1 fnId st1.pc d (st0.reg nReg) → Fits w (fba + st1.fp + maxR) →
      3 * st1.callStack.length ≤ csc → CodeAt prog fnId st1.pc (compileStmt st1.pc s2) →
      ExecAt w fba csc prog fnId st1.pc s2 st1 k2 h2 Post) :
    ExecAt w fba csc prog fnId basePC (.seq (.alloc d nReg) s2) st0 (k2 + 1) (st0.reg nReg + h2) Post :=
  exec_weaken (exec_alloc_seq hC hFn hPC (fit_fp hFr) hCS (fit_reg hFr (Nat.le_of_lt hd)) (fit_reg hFr (Nat.le_of_lt hn)) hHp
    (hR _ ⟨hFn, rfl, rfl, rfl, rfl, rfl, rfl, reg_setReg_self st0 d st0.hp,
      fun _ hne => reg_setReg_ne st0 hne st0.hp, fun _ hne => by simp [VMState.setReg, Function.update, hne]⟩ hFr hCS (CodeAt_seq_right hC)))
    (Nat.le_of_eq (Nat.add_comm 1 k2)) (Nat.le_refl _) (fun _ h => h)

private theorem e_store {base off val : Nat}
    (hC : CodeAt prog fnId basePC (compileStmt basePC (.store base off val)))
    (hFn : st0.curFn = fnId) (hPC : st0.pc = basePC) (hFr : Fits w (fba + st0.fp + maxR))
    (hCS : 3 * st0.callStack.length ≤ csc) (hb : base < maxR) (hv : val < maxR)
    (hAddr : Fits w (fba + (st0.reg base + off)))
    (hP : ∀ st1, MemStep st0 st1 fnId st1.pc (st0.reg base + off) (st0.reg val) → Post st1) :
    ExecAt w fba csc prog fnId basePC (.store base off val) st0 1 0 Post :=
  exec_store hC hFn hPC (fit_fp hFr) hCS (fit_reg hFr (Nat.le_of_lt hb)) (fit_reg hFr (Nat.le_of_lt hv)) hAddr (hP _ (MemStep.mkOf hFn))

private theorem e_bin {op : RAMBinOp} {d a b : Nat}
    (hC : CodeAt prog fnId basePC (compileStmt basePC (.bin op d a b)))
    (hFn : st0.curFn = fnId) (hPC : st0.pc = basePC) (hFr : Fits w (fba + st0.fp + maxR))
    (hCS : 3 * st0.callStack.length ≤ csc) (hd : d < maxR) (ha : a < maxR) (hb : b < maxR)
    (hV : Fits w (op.eval (st0.reg a) (st0.reg b)))
    (hP : ∀ st1, RegStep st0 st1 fnId st1.pc d (op.eval (st0.reg a) (st0.reg b)) → Post st1) :
    ExecAt w fba csc prog fnId basePC (.bin op d a b) st0 1 0 Post :=
  exec_bin hC hFn hPC (fit_fp hFr) hCS (fit_reg hFr (Nat.le_of_lt hd)) (fit_reg hFr (Nat.le_of_lt ha))
    (fit_reg hFr (Nat.le_of_lt hb)) hV (hP _ (RegStep.mkOf hFn))

private theorem e_const {d imm : Nat}
    (hC : CodeAt prog fnId basePC (compileStmt basePC (.const d imm)))
    (hFn : st0.curFn = fnId) (hPC : st0.pc = basePC) (hFr : Fits w (fba + st0.fp + maxR))
    (hCS : 3 * st0.callStack.length ≤ csc) (hd : d < maxR) (hImm : Fits w imm)
    (hP : ∀ st1, RegStep st0 st1 fnId st1.pc d imm → Post st1) :
    ExecAt w fba csc prog fnId basePC (.const d imm) st0 1 0 Post :=
  exec_const hC hFn hPC (fit_fp hFr) hCS (fit_reg hFr (Nat.le_of_lt hd)) hImm (hP _ (RegStep.mkOf hFn))

private theorem e_mov {d s : Nat}
    (hC : CodeAt prog fnId basePC (compileStmt basePC (.mov d s)))
    (hFn : st0.curFn = fnId) (hPC : st0.pc = basePC) (hFr : Fits w (fba + st0.fp + maxR))
    (hCS : 3 * st0.callStack.length ≤ csc) (hd : d < maxR) (hs : s < maxR)
    (hP : ∀ st1, RegStep st0 st1 fnId st1.pc d (st0.reg s) → Post st1) :
    ExecAt w fba csc prog fnId basePC (.mov d s) st0 1 0 Post :=
  exec_mov hC hFn hPC (fit_fp hFr) hCS (fit_reg hFr (Nat.le_of_lt hd)) (fit_reg hFr (Nat.le_of_lt hs)) (hP _ (RegStep.mkOf hFn))

private theorem e_load {d base off : Nat}
    (hC : CodeAt prog fnId basePC (compileStmt basePC (.load d base off)))
    (hFn : st0.curFn = fnId) (hPC : st0.pc = basePC) (hFr : Fits w (fba + st0.fp + maxR))
    (hCS : 3 * st0.callStack.length ≤ csc) (hd : d < maxR) (hb : base < maxR)
    (hAddr : Fits w (fba + (st0.reg base + off)))
    (hP : ∀ st1, RegStep st0 st1 fnId st1.pc d (st0.mem (st0.reg base + off)) → Post st1) :
    ExecAt w fba csc prog fnId basePC (.load d base off) st0 1 0 Post :=
  exec_load hC hFn hPC (fit_fp hFr) hCS (fit_reg hFr (Nat.le_of_lt hd)) (fit_reg hFr (Nat.le_of_lt hb)) hAddr (hP _ (RegStep.mkOf hFn))

private theorem s_call {calleeId frameOff k2 h2 : Nat} {s2 : Stmt}
    (callee : SafePureFnSpec w fba csc prog calleeId)
    (hC : CodeAt prog fnId basePC (compileStmt basePC (.seq (.call calleeId frameOff) s2)))
    (hFn : st0.curFn = fnId) (hPC : st0.pc = basePC) (hFr : Fits w (fba + st0.fp + maxR))
    (hCS : 3 * (st0.callStack.length + 1) ≤ csc) (hOff : Fits w (st0.fp + frameOff))
    (hPre : callee.Pre (vmCallEnter calleeId frameOff st0))
    (hR : ∀ st1, callee.Post (vmCallEnter calleeId frameOff st0) st1.mem st1.hp →
      st1.curFn = fnId → st1.pc = st1.pc → st1.fp = st0.fp → st1.callStack = st0.callStack →
      st0.hp ≤ st1.hp → st1.hp - st0.hp ≤ callee.heapB (vmCallEnter calleeId frameOff st0) → st1.bank0 = st0.bank0 →
      Fits w (fba + st1.fp + maxR) → 3 * st1.callStack.length ≤ csc →
      CodeAt prog fnId st1.pc (compileStmt st1.pc s2) →
      ExecAt w fba csc prog fnId st1.pc s2 st1 k2 h2 Post) :
    ExecAt w fba csc prog fnId basePC (.seq (.call calleeId frameOff) s2) st0
      ((callee.stepB (vmCallEnter calleeId frameOff st0) + 1) + k2)
      (callee.heapB (vmCallEnter calleeId frameOff st0) + h2) Post := by
  let Mid : VMState → Prop := fun st1 =>
    callee.Post (vmCallEnter calleeId frameOff st0) st1.mem st1.hp ∧ st1.curFn = fnId ∧ st1.pc = basePC + 1 ∧
    st1.fp = st0.fp ∧ st1.callStack = st0.callStack ∧ st0.hp ≤ st1.hp ∧
    st1.hp - st0.hp ≤ callee.heapB (vmCallEnter calleeId frameOff st0) ∧ st1.bank0 = st0.bank0
  exact exec_seq (Mid := Mid) (exec_call callee (CodeAt_seq_left hC) hFn hPC (fit_fp hFr) hCS hOff hPre
    fun st1 hp hfn hpc hfp hcs hh1 hh2 hb => ⟨hp, hfn, hpc, hfp, hcs, hh1, hh2, hb⟩)
    fun st1 h_pat_ _ _ _ _ _ _ _ _ _ => by
      rcases h_pat_ with ⟨hp, hfn, hpc, hfp, hcs, hh1, hh2, hb⟩
      have h := hR st1 hp hfn rfl hfp hcs hh1 hh2 hb (by rw [hfp]; exact hFr) (by rw [hcs]; exact Nat.le_trans (Nat.mul_le_mul_left 3 (Nat.le_succ _)) hCS) (hpc ▸ CodeAt_seq_right hC)
      rwa [hpc] at h

private structure WhileStepPost (Inv : VMState → Prop) (variant stepB heapB : VMState → Nat)
    (PostW : VMState → VMState → Prop) (basePC kB hB : Nat) (st st1 : VMState) : Prop where
  inv : Inv { st1 with pc := basePC, steps := st1.steps + 1 }
  varLt : variant { st1 with pc := basePC, steps := st1.steps + 1 } < variant st
  stepLe : kB + 2 + stepB { st1 with pc := basePC, steps := st1.steps + 1 } ≤ stepB st
  heapLe : hB + heapB { st1 with pc := basePC, steps := st1.steps + 1 } ≤ heapB st
  lift : ∀ st2, PostW { st1 with pc := basePC, steps := st1.steps + 1 } st2 → PostW st st2

private structure WhileStepPlain (Inv : VMState → Prop) (variant stepB heapB : VMState → Nat)
    (PostW : VMState → VMState → Prop) (kB hB : Nat) (st st1 : VMState) : Prop where
  inv : Inv st1
  varLt : variant st1 < variant st
  stepLe : kB + 2 + stepB st1 ≤ stepB st
  heapLe : hB + heapB st1 ≤ heapB st
  lift : ∀ st2, PostW st1 st2 → PostW st st2

private theorem WhileStepPost.of_plain {Inv : VMState → Prop} {varF stepF heapF : VMState → Nat}
    {PostW : VMState → VMState → Prop} {basePC kB hB : Nat} {st st1 : VMState}
    (hI : ∀ st' p s, Inv { st' with pc := p, steps := s } ↔ Inv st')
    (hV : ∀ st' p s, varF { st' with pc := p, steps := s } = varF st')
    (hS : ∀ st' p s, stepF { st' with pc := p, steps := s } = stepF st')
    (hH : ∀ st' p s, heapF { st' with pc := p, steps := s } = heapF st')
    (hP : ∀ st' p s st2, PostW { st' with pc := p, steps := s } st2 ↔ PostW st' st2)
    (h : WhileStepPlain Inv varF stepF heapF PostW kB hB st st1) :
    WhileStepPost Inv varF stepF heapF PostW basePC kB hB st st1 :=
  ⟨(hI _ _ _).2 h.inv, by rw [hV]; exact h.varLt, by rw [hS]; exact h.stepLe, by rw [hH]; exact h.heapLe, fun st2 hp => h.lift st2 ((hP _ _ _ _).1 hp)⟩

private theorem WhileStepPost.of_plain_mk {Inv : VMState → Prop} {varF stepF heapF : VMState → Nat}
    {PostW : VMState → VMState → Prop} {basePC kB hB p s : Nat} {st st1 : VMState}
    (hI : ∀ st' p s, Inv { st' with pc := p, steps := s } ↔ Inv st')
    (hV : ∀ st' p s, varF { st' with pc := p, steps := s } = varF st')
    (hS : ∀ st' p s, stepF { st' with pc := p, steps := s } = stepF st')
    (hH : ∀ st' p s, heapF { st' with pc := p, steps := s } = heapF st')
    (hP : ∀ st' p s st2, PostW { st' with pc := p, steps := s } st2 ↔ PostW st' st2)
    (h : WhileStepPlain Inv varF stepF heapF PostW kB hB st st1) :
    WhileStepPost Inv varF stepF heapF PostW basePC kB hB st { st1 with pc := p, steps := s } :=
  ⟨(hI st1 basePC (s + 1)).2 h.inv, by rw [hV st1 basePC (s + 1)]; exact h.varLt, by rw [hS st1 basePC (s + 1)]; exact h.stepLe, by rw [hH st1 basePC (s + 1)]; exact h.heapLe, fun st2 hp => h.lift st2 ((hP st1 basePC (s + 1) st2).1 hp)⟩

private theorem s_whileLt {a b : Nat} {body : Stmt} (Inv : VMState → Prop) (variant stepB heapB : VMState → Nat) (PostW : VMState → VMState → Prop)
    (hCode : CodeAt prog fnId basePC (compileStmt basePC (.whileLt a b body)))
    (hFit : ∀ st, Inv st → Fits w (fba + st.fp) ∧ 3 * st.callStack.length ≤ csc ∧ Fits w (fba + st.fp + a) ∧ Fits w (fba + st.fp + b))
    (hExit : ∀ st, Inv st → ¬ st.reg a < st.reg b → 2 ≤ stepB st ∧ PostW st { st with pc := basePC + stmtCodeLen (.whileLt a b body), steps := st.steps + 2 })
    (hStep : ∀ st, Inv st → st.curFn = fnId → st.pc = basePC → st.reg a < st.reg b →
      ∃ kB hB, ExecAt w fba csc prog fnId (basePC + 2) body { st with pc := basePC + 2, steps := st.steps + 1 } kB hB
        (WhileStepPost Inv variant stepB heapB PostW basePC kB hB st))
    (hInv : Inv st0) (hFn : st0.curFn = fnId) (hPC : st0.pc = basePC) :
    ExecAt w fba csc prog fnId basePC (.whileLt a b body) st0 (stepB st0) (heapB st0) (PostW st0) :=
  exec_whileLt Inv variant stepB heapB PostW hCode hFit hExit
    (fun st hI hF hP hlt =>
      let ⟨kB, hB, hE⟩ := hStep st hI hF hP hlt
      ⟨kB, hB, exec_weaken hE (Nat.le_refl _) (Nat.le_refl _)
        fun _ h => ⟨h.inv, h.varLt, h.stepLe, h.heapLe, h.lift⟩⟩)
    hInv hFn hPC

private theorem s_whileNeq {a b : Nat} {body : Stmt} (Inv : VMState → Prop) (variant stepB heapB : VMState → Nat) (PostW : VMState → VMState → Prop)
    (hCode : CodeAt prog fnId basePC (compileStmt basePC (.whileNeq a b body)))
    (hFit : ∀ st, Inv st → Fits w (fba + st.fp) ∧ 3 * st.callStack.length ≤ csc ∧ Fits w (fba + st.fp + a) ∧ Fits w (fba + st.fp + b))
    (hExit : ∀ st, Inv st → st.reg a = st.reg b → 1 ≤ stepB st ∧ PostW st { st with pc := basePC + stmtCodeLen (.whileNeq a b body), steps := st.steps + 1 })
    (hStep : ∀ st, Inv st → st.curFn = fnId → st.pc = basePC → st.reg a ≠ st.reg b →
      ∃ kB hB, ExecAt w fba csc prog fnId (basePC + 1) body { st with pc := basePC + 1, steps := st.steps + 1 } kB hB
        (WhileStepPost Inv variant stepB heapB PostW basePC kB hB st))
    (hInv : Inv st0) (hFn : st0.curFn = fnId) (hPC : st0.pc = basePC) :
    ExecAt w fba csc prog fnId basePC (.whileNeq a b body) st0 (stepB st0) (heapB st0) (PostW st0) :=
  exec_whileNeq Inv variant stepB heapB PostW hCode hFit hExit
    (fun st hI hF hP hne =>
      let ⟨kB, hB, hE⟩ := hStep st hI hF hP hne
      ⟨kB, hB, exec_weaken hE (Nat.le_refl _) (Nat.le_refl _)
        fun _ h => ⟨h.inv, h.varLt, h.stepLe, h.heapLe, h.lift⟩⟩)
    hInv hFn hPC

private theorem WhileStepPlain.of_mk_pc {Inv : VMState → Prop} {varF stepF heapF : VMState → Nat}
    {PostW : VMState → VMState → Prop} {kB hB p s : Nat} {st st1 : VMState}
    (hI : ∀ st' p s, Inv { st' with pc := p, steps := s } ↔ Inv st')
    (hV : ∀ st' p s, varF { st' with pc := p, steps := s } = varF st')
    (hS : ∀ st' p s, stepF { st' with pc := p, steps := s } = stepF st')
    (hH : ∀ st' p s, heapF { st' with pc := p, steps := s } = heapF st')
    (hP : ∀ st' p s st2, PostW { st' with pc := p, steps := s } st2 ↔ PostW st' st2)
    (h : WhileStepPlain Inv varF stepF heapF PostW kB hB st st1) :
    WhileStepPlain Inv varF stepF heapF PostW kB hB st { st1 with pc := p, steps := s } :=
  ⟨(hI _ _ _).2 h.inv, by rw [hV]; exact h.varLt, by rw [hS]; exact h.stepLe, by rw [hH]; exact h.heapLe, fun st2 hp => h.lift st2 ((hP _ _ _ _).1 hp)⟩

private structure BranchState (st0 st1 : VMState) (fnId : Nat) : Prop where
  fn : st1.curFn = fnId
  fp : st1.fp = st0.fp
  hp : st1.hp = st0.hp
  mem : st1.mem = st0.mem
  cs : st1.callStack = st0.callStack
  bank0 : st1.bank0 = st0.bank0
  reg : ∀ r, st1.reg r = st0.reg r

private theorem BranchState.mkOf {st0 : VMState} {fnId pc' s' : Nat} (hFn : st0.curFn = fnId) :
    BranchState st0 { st0 with pc := pc', steps := s' } fnId :=
  ⟨hFn, rfl, rfl, rfl, rfl, rfl, fun _ => rfl⟩

private theorem s_iteEq_then {a b kT hT : Nat} {sT sE : Stmt}
    (hC : CodeAt prog fnId basePC (compileStmt basePC (.iteEq a b sT sE)))
    (hFn : st0.curFn = fnId) (hPC : st0.pc = basePC)
    (hFr : Fits w (fba + st0.fp + maxR)) (hCS : 3 * st0.callStack.length ≤ csc)
    (ha : a ≤ maxR) (hb : b ≤ maxR) (heq : st0.reg a = st0.reg b)
    (hT_exec : ∀ stT, BranchState st0 stT fnId →
      Fits w (fba + stT.fp + maxR) → 3 * stT.callStack.length ≤ csc →
      CodeAt prog fnId stT.pc (compileStmt stT.pc sT) →
      ExecAt w fba csc prog fnId stT.pc sT stT kT hT Post) :
    ExecAt w fba csc prog fnId basePC (.iteEq a b sT sE) st0 (kT + 1) hT Post :=
  exec_weaken (exec_iteEq (kT := kT) (hT := hT) (kE := 0) (hE := 0)
    hC hFn hPC (fit_fp hFr) hCS (fit_reg hFr ha) (fit_reg hFr hb)
    (fun _ => hT_exec _ (BranchState.mkOf hFn) hFr hCS (CodeAt_iteEq_then hC))
    (fun hne => absurd heq hne))
    (by simp [heq]) (by simp [heq]) (fun _ h => h)

private theorem s_iteEq_else {a b kE hE : Nat} {sT sE : Stmt}
    (hC : CodeAt prog fnId basePC (compileStmt basePC (.iteEq a b sT sE)))
    (hFn : st0.curFn = fnId) (hPC : st0.pc = basePC)
    (hFr : Fits w (fba + st0.fp + maxR)) (hCS : 3 * st0.callStack.length ≤ csc)
    (ha : a ≤ maxR) (hb : b ≤ maxR) (hne : st0.reg a ≠ st0.reg b)
    (hPostMk : ∀ st1 p s, Post st1 → Post { st1 with pc := p, steps := s })
    (hE_exec : ∀ stE, BranchState st0 stE fnId →
      Fits w (fba + stE.fp + maxR) → 3 * stE.callStack.length ≤ csc →
      CodeAt prog fnId stE.pc (compileStmt stE.pc sE) →
      ExecAt w fba csc prog fnId stE.pc sE stE kE hE Post) :
    ExecAt w fba csc prog fnId basePC (.iteEq a b sT sE) st0 (kE + 2) hE Post :=
  exec_weaken (exec_iteEq (kT := 0) (hT := 0) (kE := kE) (hE := hE)
    hC hFn hPC (fit_fp hFr) hCS (fit_reg hFr ha) (fit_reg hFr hb)
    (fun heq => absurd heq hne)
    (fun _ => exec_weaken (hE_exec _ (BranchState.mkOf hFn) hFr hCS (CodeAt_iteEq_else hC))
      (Nat.le_refl _) (Nat.le_refl _) fun st1 h => hPostMk st1 _ _ h))
    (by simp [hne]) (by simp [hne]) (fun _ h => h)

private theorem s_iteEq_else_skip {a b : Nat} {sT : Stmt}
    (hC : CodeAt prog fnId basePC (compileStmt basePC (.iteEq a b sT .skip)))
    (hFn : st0.curFn = fnId) (hPC : st0.pc = basePC)
    (hFr : Fits w (fba + st0.fp + maxR)) (hCS : 3 * st0.callStack.length ≤ csc)
    (ha : a ≤ maxR) (hb : b ≤ maxR) (hne : st0.reg a ≠ st0.reg b)
    (hPostMk : ∀ st1 p s, Post st1 → Post { st1 with pc := p, steps := s })
    (hP : Post st0) :
    ExecAt w fba csc prog fnId basePC (.iteEq a b sT .skip) st0 2 0 Post :=
  exec_weaken (exec_iteEq (kT := 0) (hT := 0) (kE := 0) (hE := 0)
    hC hFn hPC (fit_fp hFr) hCS (fit_reg hFr ha) (fit_reg hFr hb)
    (fun heq => absurd heq hne)
    (fun _ => exec_skip hFn rfl (hPostMk st0 _ _ hP)))
    (by simp [hne]) (by simp [hne]) (fun _ h => h)

private theorem s_iteLt_then {a b kT hT : Nat} {sT sE : Stmt}
    (hC : CodeAt prog fnId basePC (compileStmt basePC (.iteLt a b sT sE)))
    (hFn : st0.curFn = fnId) (hPC : st0.pc = basePC)
    (hFr : Fits w (fba + st0.fp + maxR)) (hCS : 3 * st0.callStack.length ≤ csc)
    (ha : a ≤ maxR) (hb : b ≤ maxR) (hlt : st0.reg a < st0.reg b)
    (hT_exec : ∀ stT, BranchState st0 stT fnId →
      Fits w (fba + stT.fp + maxR) → 3 * stT.callStack.length ≤ csc →
      CodeAt prog fnId stT.pc (compileStmt stT.pc sT) →
      ExecAt w fba csc prog fnId stT.pc sT stT kT hT Post) :
    ExecAt w fba csc prog fnId basePC (.iteLt a b sT sE) st0 (kT + 1) hT Post :=
  exec_weaken (exec_iteLt (kT := kT) (hT := hT) (kE := 0) (hE := 0)
    hC hFn hPC (fit_fp hFr) hCS (fit_reg hFr ha) (fit_reg hFr hb)
    (fun _ => hT_exec _ (BranchState.mkOf hFn) hFr hCS (CodeAt_iteLt_then hC))
    (fun hge => absurd hlt hge))
    (by simp [hlt]) (by simp [hlt]) (fun _ h => h)

private theorem s_iteLt_else {a b kE hE : Nat} {sT sE : Stmt}
    (hC : CodeAt prog fnId basePC (compileStmt basePC (.iteLt a b sT sE)))
    (hFn : st0.curFn = fnId) (hPC : st0.pc = basePC)
    (hFr : Fits w (fba + st0.fp + maxR)) (hCS : 3 * st0.callStack.length ≤ csc)
    (ha : a ≤ maxR) (hb : b ≤ maxR) (hge : ¬ st0.reg a < st0.reg b)
    (hPostMk : ∀ st1 p s, Post st1 → Post { st1 with pc := p, steps := s })
    (hE_exec : ∀ stE, BranchState st0 stE fnId →
      Fits w (fba + stE.fp + maxR) → 3 * stE.callStack.length ≤ csc →
      CodeAt prog fnId stE.pc (compileStmt stE.pc sE) →
      ExecAt w fba csc prog fnId stE.pc sE stE kE hE Post) :
    ExecAt w fba csc prog fnId basePC (.iteLt a b sT sE) st0 (kE + 2) hE Post :=
  exec_weaken (exec_iteLt (kT := 0) (hT := 0) (kE := kE) (hE := hE)
    hC hFn hPC (fit_fp hFr) hCS (fit_reg hFr ha) (fit_reg hFr hb)
    (fun hlt => absurd hlt hge)
    (fun _ => exec_weaken (hE_exec _ (BranchState.mkOf hFn) hFr hCS (CodeAt_iteLt_else hC))
      (Nat.le_refl _) (Nat.le_refl _) fun st1 h => hPostMk st1 _ _ h))
    (by simp [hge]) (by simp [hge]) (fun _ h => h)

private theorem s_iteEq {a b kT hT kE hE : Nat} {sT sE : Stmt}
    (hC : CodeAt prog fnId basePC (compileStmt basePC (.iteEq a b sT sE)))
    (hFn : st0.curFn = fnId) (hPC : st0.pc = basePC)
    (hFr : Fits w (fba + st0.fp + maxR)) (hCS : 3 * st0.callStack.length ≤ csc)
    (ha : a ≤ maxR) (hb : b ≤ maxR)
    (hPostMk : ∀ st1 p s, Post st1 → Post { st1 with pc := p, steps := s })
    (hT_exec : st0.reg a = st0.reg b → ∀ stT, BranchState st0 stT fnId →
      Fits w (fba + stT.fp + maxR) → 3 * stT.callStack.length ≤ csc →
      CodeAt prog fnId stT.pc (compileStmt stT.pc sT) →
      ExecAt w fba csc prog fnId stT.pc sT stT kT hT Post)
    (hE_exec : st0.reg a ≠ st0.reg b → ∀ stE, BranchState st0 stE fnId →
      Fits w (fba + stE.fp + maxR) → 3 * stE.callStack.length ≤ csc →
      CodeAt prog fnId stE.pc (compileStmt stE.pc sE) →
      ExecAt w fba csc prog fnId stE.pc sE stE kE hE Post) :
    ExecAt w fba csc prog fnId basePC (.iteEq a b sT sE) st0
      (if st0.reg a = st0.reg b then kT + 1 else kE + 2)
      (if st0.reg a = st0.reg b then hT else hE) Post :=
  exec_iteEq (kT := kT) (hT := hT) (kE := kE) (hE := hE)
    hC hFn hPC (fit_fp hFr) hCS (fit_reg hFr ha) (fit_reg hFr hb)
    (fun heq => hT_exec heq _ (BranchState.mkOf hFn) hFr hCS (CodeAt_iteEq_then hC))
    (fun hne => exec_weaken (hE_exec hne _ (BranchState.mkOf hFn) hFr hCS (CodeAt_iteEq_else hC))
      (Nat.le_refl _) (Nat.le_refl _) fun st1 h => hPostMk st1 _ _ h)

private theorem s_iteLt {a b kT hT kE hE : Nat} {sT sE : Stmt}
    (hC : CodeAt prog fnId basePC (compileStmt basePC (.iteLt a b sT sE)))
    (hFn : st0.curFn = fnId) (hPC : st0.pc = basePC)
    (hFr : Fits w (fba + st0.fp + maxR)) (hCS : 3 * st0.callStack.length ≤ csc)
    (ha : a ≤ maxR) (hb : b ≤ maxR)
    (hPostMk : ∀ st1 p s, Post st1 → Post { st1 with pc := p, steps := s })
    (hT_exec : st0.reg a < st0.reg b → ∀ stT, BranchState st0 stT fnId →
      Fits w (fba + stT.fp + maxR) → 3 * stT.callStack.length ≤ csc →
      CodeAt prog fnId stT.pc (compileStmt stT.pc sT) →
      ExecAt w fba csc prog fnId stT.pc sT stT kT hT Post)
    (hE_exec : ¬ st0.reg a < st0.reg b → ∀ stE, BranchState st0 stE fnId →
      Fits w (fba + stE.fp + maxR) → 3 * stE.callStack.length ≤ csc →
      CodeAt prog fnId stE.pc (compileStmt stE.pc sE) →
      ExecAt w fba csc prog fnId stE.pc sE stE kE hE Post) :
    ExecAt w fba csc prog fnId basePC (.iteLt a b sT sE) st0
      (if st0.reg a < st0.reg b then kT + 1 else kE + 2)
      (if st0.reg a < st0.reg b then hT else hE) Post :=
  exec_iteLt (kT := kT) (hT := hT) (kE := kE) (hE := hE)
    hC hFn hPC (fit_fp hFr) hCS (fit_reg hFr ha) (fit_reg hFr hb)
    (fun hlt => hT_exec hlt _ (BranchState.mkOf hFn) hFr hCS (CodeAt_iteLt_then hC))
    (fun hge => exec_weaken (hE_exec hge _ (BranchState.mkOf hFn) hFr hCS (CodeAt_iteLt_else hC))
      (Nat.le_refl _) (Nat.le_refl _) fun st1 h => hPostMk st1 _ _ h)

private theorem s_whileLt_b {a b : Nat} {body : Stmt} (Inv : VMState → Prop) (variant stepB heapB : VMState → Nat) (PostW : VMState → VMState → Prop)
    (hInvMk : ∀ st' p s, Inv { st' with pc := p, steps := s } ↔ Inv st')
    (hVarMk : ∀ st' p s, variant { st' with pc := p, steps := s } = variant st')
    (hStepMk : ∀ st' p s, stepB { st' with pc := p, steps := s } = stepB st')
    (hHeapMk : ∀ st' p s, heapB { st' with pc := p, steps := s } = heapB st')
    (hPostMk1 : ∀ st' p s st2, PostW { st' with pc := p, steps := s } st2 ↔ PostW st' st2)
    (hPostMk2 : ∀ st' st2 p s, PostW st' st2 → PostW st' { st2 with pc := p, steps := s })
    (hCode : CodeAt prog fnId basePC (compileStmt basePC (.whileLt a b body)))
    (hFit : ∀ st, Inv st → Fits w (fba + st.fp) ∧ 3 * st.callStack.length ≤ csc ∧ Fits w (fba + st.fp + a) ∧ Fits w (fba + st.fp + b))
    (hExit : ∀ st, Inv st → ¬ st.reg a < st.reg b → 2 ≤ stepB st ∧ PostW st st)
    (hStep : ∀ st, Inv st → st.reg a < st.reg b →
      ∃ kB hB, ∀ stB, BranchState st stB fnId → CodeAt prog fnId stB.pc (compileStmt stB.pc body) →
        ExecAt w fba csc prog fnId stB.pc body stB kB hB
          (WhileStepPlain Inv variant stepB heapB PostW kB hB st))
    (hInv : Inv st0) (hFn : st0.curFn = fnId) (hPC : st0.pc = basePC) :
    ExecAt w fba csc prog fnId basePC (.whileLt a b body) st0 (stepB st0) (heapB st0) (PostW st0) :=
  s_whileLt Inv variant stepB heapB PostW hCode hFit
    (fun st hI hge => let ⟨hs, hp⟩ := hExit st hI hge; ⟨hs, hPostMk2 st st _ _ hp⟩)
    (fun st hI hF _ hlt =>
      let ⟨kB, hB, hE⟩ := hStep st hI hlt
      ⟨kB, hB, exec_weaken (hE _ (BranchState.mkOf hF) (CodeAt_whileLt_body hCode))
        (Nat.le_refl _) (Nat.le_refl _)
        fun _ h => WhileStepPost.of_plain hInvMk hVarMk hStepMk hHeapMk hPostMk1 h⟩)
    hInv hFn hPC

private theorem s_whileNeq_b {a b : Nat} {body : Stmt} (Inv : VMState → Prop) (variant stepB heapB : VMState → Nat) (PostW : VMState → VMState → Prop)
    (hInvMk : ∀ st' p s, Inv { st' with pc := p, steps := s } ↔ Inv st')
    (hVarMk : ∀ st' p s, variant { st' with pc := p, steps := s } = variant st')
    (hStepMk : ∀ st' p s, stepB { st' with pc := p, steps := s } = stepB st')
    (hHeapMk : ∀ st' p s, heapB { st' with pc := p, steps := s } = heapB st')
    (hPostMk1 : ∀ st' p s st2, PostW { st' with pc := p, steps := s } st2 ↔ PostW st' st2)
    (hPostMk2 : ∀ st' st2 p s, PostW st' st2 → PostW st' { st2 with pc := p, steps := s })
    (hCode : CodeAt prog fnId basePC (compileStmt basePC (.whileNeq a b body)))
    (hFit : ∀ st, Inv st → Fits w (fba + st.fp) ∧ 3 * st.callStack.length ≤ csc ∧ Fits w (fba + st.fp + a) ∧ Fits w (fba + st.fp + b))
    (hExit : ∀ st, Inv st → st.reg a = st.reg b → 1 ≤ stepB st ∧ PostW st st)
    (hStep : ∀ st, Inv st → st.reg a ≠ st.reg b →
      ∃ kB hB, ∀ stB, BranchState st stB fnId → CodeAt prog fnId stB.pc (compileStmt stB.pc body) →
        ExecAt w fba csc prog fnId stB.pc body stB kB hB
          (WhileStepPlain Inv variant stepB heapB PostW kB hB st))
    (hInv : Inv st0) (hFn : st0.curFn = fnId) (hPC : st0.pc = basePC) :
    ExecAt w fba csc prog fnId basePC (.whileNeq a b body) st0 (stepB st0) (heapB st0) (PostW st0) :=
  s_whileNeq Inv variant stepB heapB PostW hCode hFit
    (fun st hI heq => let ⟨hs, hp⟩ := hExit st hI heq; ⟨hs, hPostMk2 st st _ _ hp⟩)
    (fun st hI hF _ hne =>
      let ⟨kB, hB, hE⟩ := hStep st hI hne
      ⟨kB, hB, exec_weaken (hE _ (BranchState.mkOf hF) (CodeAt_whileNeq_body hCode))
        (Nat.le_refl _) (Nat.le_refl _)
        fun _ h => WhileStepPost.of_plain hInvMk hVarMk hStepMk hHeapMk hPostMk1 h⟩)
    hInv hFn hPC

end StepHelpers

private theorem buf_ne_fp {buf j nWords fp r maxR : Nat}
    (hD : buf + nWords ≤ fp ∨ fp + maxR ≤ buf) (hj : j < nWords) (hr : r < maxR) :
    buf + j ≠ fp + r :=
  hD.elim (fun h => Nat.ne_of_lt (Nat.lt_of_lt_of_le (Nat.add_lt_add_left hj buf) (Nat.le_trans h (Nat.le_add_right fp r))))
    (fun h => Nat.ne_of_gt (Nat.lt_of_lt_of_le (Nat.add_lt_add_left hr fp) (Nat.le_trans h (Nat.le_add_right buf j))))

private theorem buf_out_fp {buf j nWords fp maxR : Nat}
    (hD : buf + nWords ≤ fp ∨ fp + maxR ≤ buf) (hj : j < nWords) :
    buf + j < fp ∨ fp + maxR ≤ buf + j :=
  hD.elim (fun h => Or.inl (Nat.lt_of_lt_of_le (Nat.add_lt_add_left hj buf) h))
    (fun h => Or.inr (Nat.le_trans h (Nat.le_add_right buf j)))

private theorem shr_shr_one (x i : Nat) : (x >>> i) >>> 1 = x >>> (i + 1) := by
  simp only [Nat.shiftRight_eq_div_pow, Nat.div_div_eq_div_mul, Nat.pow_succ]

private theorem exec_writeOneCore {w fba csc : Nat} {prog : VMProg} {fnId basePC : Nat}
    {buf pos nWords : Nat} {st0 : VMState}
    (hC : CodeAt prog fnId basePC (compileStmt basePC writeOneCore))
    (hFn : st0.curFn = fnId) (hPC : st0.pc = basePC) (hw : 0 < w)
    (hCS : 3 * st0.callStack.length ≤ csc) (hFr : Fits w (fba + st0.fp + rtMaxRegs))
    (hBufFit : Fits w (fba + (buf + nWords))) (hDisj : buf + nWords ≤ st0.fp ∨ st0.fp + rtMaxRegs ≤ buf)
    (hV : st0.reg 2 = buf ∧ st0.reg 3 = pos ∧ st0.reg 5 = w ∧ st0.reg 6 = 1)
    (hPos : pos < nWords * w) (hPosFit : Fits w pos)
    (hFits : BufFits w st0.mem buf nWords) (hZero : BufZeroTail w st0.mem buf pos nWords) :
    ExecAt w fba csc prog fnId basePC writeOneCore st0 7 0
      (fun st1 => PresOutside2 st0.mem st1.mem st0.fp (st0.fp + rtMaxRegs) buf (buf + nWords) ∧
        (∀ r < rtMaxRegs, r ≠ 9 → r ≠ 10 → r ≠ 11 → st1.reg r = st0.reg r) ∧
        BufFits w st1.mem buf nWords ∧ memBit w st1.mem buf pos = true ∧
        BufZeroTail w st1.mem buf (pos + 1) nWords ∧
        ∀ i < pos, memBit w st1.mem buf i = memBit w st0.mem buf i) := by
  obtain ⟨hvB, hvP, hvW, hvO⟩ := hV
  have hDiv : pos / w < nWords := Nat.div_lt_of_lt_mul (by rwa [Nat.mul_comm])
  have hWBit := memBit_write_bit hw (b := 1) (by decide) hPos hFits hZero
  have hBPF : Fits w (fba + (buf + pos / w)) :=
    Nat.lt_of_le_of_lt (Nat.add_le_add_left (Nat.add_le_add_left (Nat.le_of_lt hDiv) buf) fba) hBufFit
  refine s_bin (k2 := 6) (h2 := 0) hC hFn hPC hFr hCS (by decide) (by decide) (by decide)
    (by simp only [RAMBinOp.eval, hvP, hvW]; exact Nat.lt_of_le_of_lt (Nat.div_le_self _ _) hPosFit) fun s1 h1 hFr hCS hC => ?_
  refine s_bin (k2 := 5) (h2 := 0) hC h1.fn h1.pc hFr hCS (by decide) (by decide) (by decide)
    (by simp only [RAMBinOp.eval, h1.regNe 3 (by decide), h1.regNe 5 (by decide), hvP, hvW]; exact Nat.lt_trans (Nat.mod_lt pos hw) Nat.lt_two_pow_self) fun s2 h2 hFr hCS hC => ?_
  have hs29 : s2.reg 9 = pos / w := by rw [h2.regNe 9 (by decide), h1.regSelf]; simp [RAMBinOp.eval, hvP, hvW]
  have hs22 : s2.reg 2 = buf := by rw [h2.regNe 2 (by decide), h1.regNe 2 (by decide), hvB]
  refine s_bin (k2 := 4) (h2 := 0) hC h2.fn h2.pc hFr hCS (by decide) (by decide) (by decide)
    (by simp only [RAMBinOp.eval, hs22, hs29]; exact Nat.lt_of_le_of_lt (Nat.le_add_left _ _) hBPF) fun s3 h3 hFr hCS hC => ?_
  have hs39 : s3.reg 9 = buf + pos / w := by rw [h3.regSelf]; simp [RAMBinOp.eval, hs22, hs29]
  have hPr3 : PresOutside2 st0.mem s3.mem st0.fp (st0.fp + rtMaxRegs) buf (buf + nWords) :=
    presOutside2_trans (h1.pres (by decide)) <| presOutside2_trans (by rw [← h1.fp]; exact h2.pres (by decide)) (by rw [← h1.fp, ← h2.fp]; exact h3.pres (by decide))
  have hs3Mem : s3.mem (buf + pos / w) = st0.mem (buf + pos / w) := by
    rw [h3.memNe _ (by rw [h2.fp, h1.fp]; exact buf_ne_fp hDisj hDiv (by decide)),
      h2.memNe _ (by rw [h1.fp]; exact buf_ne_fp hDisj hDiv (by decide)), h1.memNe _ (buf_ne_fp hDisj hDiv (by decide))]
  refine s_load (k2 := 3) (h2 := 0) hC h3.fn h3.pc hFr hCS (by decide) (by decide) (by rw [hs39, Nat.add_zero]; exact hBPF) fun s4 h4 hFr hCS hC => ?_
  have hs410 : s4.reg 10 = pos % w := by rw [h4.regNe 10 (by decide), h3.regNe 10 (by decide), h2.regSelf]; simp [RAMBinOp.eval, h1.regNe 3 (by decide), h1.regNe 5 (by decide), hvP, hvW]
  have hs46 : s4.reg 6 = 1 := by rw [h4.regNe 6 (by decide), h3.regNe 6 (by decide), h2.regNe 6 (by decide), h1.regNe 6 (by decide), hvO]
  refine s_bin (k2 := 2) (h2 := 0) hC h4.fn h4.pc hFr hCS (by decide) (by decide) (by decide) (by simp only [RAMBinOp.eval, hs46, hs410]; exact hWBit.1) fun s5 h5 hFr hCS hC => ?_
  have hs511 : s5.reg 11 = st0.mem (buf + pos / w) := by rw [h5.regNe 11 (by decide), h4.regSelf, hs39, Nat.add_zero, hs3Mem]
  have hs510 : s5.reg 10 = 1 <<< (pos % w) := by rw [h5.regSelf]; simp [RAMBinOp.eval, hs46, hs410]
  refine s_bin (k2 := 1) (h2 := 0) hC h5.fn h5.pc hFr hCS (by decide) (by decide) (by decide) (by simp only [RAMBinOp.eval, hs511, hs510]; exact hWBit.2.1) fun s6 h6 hFr hCS hC => ?_
  have hs69 : s6.reg 9 = buf + pos / w := by rw [h6.regNe 9 (by decide), h5.regNe 9 (by decide), h4.regNe 9 (by decide), hs39]
  have hs611 : s6.reg 11 = st0.mem (buf + pos / w) ||| (1 <<< (pos % w)) := by rw [h6.regSelf]; simp [RAMBinOp.eval, hs511, hs510]
  refine e_store hC h6.fn h6.pc hFr hCS (by decide) (by decide) (by rw [hs69, Nat.add_zero]; exact hBPF) fun s7 h7 => ?_
  have hfpEq : s6.fp = st0.fp := by rw [h6.fp, h5.fp, h4.fp, h3.fp, h2.fp, h1.fp]
  have hPr6 : PresOutside2 st0.mem s6.mem st0.fp (st0.fp + rtMaxRegs) buf (buf + nWords) :=
    presOutside2_trans hPr3 <| presOutside2_trans (by rw [← h1.fp, ← h2.fp, ← h3.fp]; exact h4.pres (by decide)) <|
      presOutside2_trans (by rw [← h1.fp, ← h2.fp, ← h3.fp, ← h4.fp]; exact h5.pres (by decide)) (by rw [← h1.fp, ← h2.fp, ← h3.fp, ← h4.fp, ← h5.fp]; exact h6.pres (by decide))
  have hBufEq : ∀ j < nWords, s7.mem (buf + j) = Function.update st0.mem (buf + pos / w) (st0.mem (buf + pos / w) ||| (1 <<< (pos % w))) (buf + j) := by
    intro j hj; by_cases hje : j = pos / w
    · subst hje; rw [Function.update_self]; simpa [hs69, hs611] using h7.memSelf
    · rw [Function.update_of_ne (fun h => hje (Nat.add_left_cancel h)),
        h7.memNe _ (by rw [hs69, Nat.add_zero]; exact fun h => hje (Nat.add_left_cancel h)),
        h6.memNe _ (by rw [h5.fp, h4.fp, h3.fp, h2.fp, h1.fp]; exact buf_ne_fp hDisj hj (by decide)),
        h5.memNe _ (by rw [h4.fp, h3.fp, h2.fp, h1.fp]; exact buf_ne_fp hDisj hj (by decide)),
        h4.memNe _ (by rw [h3.fp, h2.fp, h1.fp]; exact buf_ne_fp hDisj hj (by decide)),
        h3.memNe _ (by rw [h2.fp, h1.fp]; exact buf_ne_fp hDisj hj (by decide)),
        h2.memNe _ (by rw [h1.fp]; exact buf_ne_fp hDisj hj (by decide)), h1.memNe _ (buf_ne_fp hDisj hj (by decide))]
  refine ⟨presOutside2_trans hPr6 (fun a _ ha2 => h7.memNe a (by rw [hs69, Nat.add_zero]; exact ne_of_out ha2 hDiv)),
    fun r hrm hr9 hr10 hr11 => ?_, fun j hj => by rw [hBufEq j hj]; exact hWBit.2.2.1 j hj,
    by simp only [memBit, hBufEq (pos / w) hDiv]; exact hWBit.2.2.2.1,
    fun i hi1 hi2 => by simp only [memBit, hBufEq (i / w) (Nat.div_lt_of_lt_mul (by rwa [Nat.mul_comm]))]; exact hWBit.2.2.2.2.1 i hi1 hi2,
    fun i hi => by simp only [memBit, hBufEq (i / w) (Nat.div_lt_of_lt_mul (by rw [Nat.mul_comm]; exact Nat.lt_trans hi hPos))]; exact hWBit.2.2.2.2.2 i hi⟩
  have h7r : s7.reg r = s6.reg r := by
    simp only [VMState.reg, h7.fp]; rw [h7.memNe _ (by rw [hs69, Nat.add_zero, hfpEq]; exact Ne.symm (buf_ne_fp hDisj hDiv hrm))]
  exact h7r.trans <| (h6.regNe r hr11).trans <| (h5.regNe r hr10).trans <| (h4.regNe r hr11).trans <|
    (h3.regNe r hr9).trans <| (h2.regNe r hr10).trans (h1.regNe r hr9)

private theorem exec_writeBitCore {w fba csc : Nat} {prog : VMProg} {fnId basePC : Nat}
    {buf pos bitVal nWords : Nat} {st0 : VMState}
    (hC : CodeAt prog fnId basePC (compileStmt basePC writeBitCore))
    (hFn : st0.curFn = fnId) (hPC : st0.pc = basePC) (hw : 0 < w)
    (hCS : 3 * st0.callStack.length ≤ csc) (hFr : Fits w (fba + st0.fp + rtMaxRegs))
    (hBufFit : Fits w (fba + (buf + nWords))) (hDisj : buf + nWords ≤ st0.fp ∨ st0.fp + rtMaxRegs ≤ buf)
    (hV : st0.reg 2 = buf ∧ st0.reg 3 = pos ∧ st0.reg 8 = bitVal ∧ st0.reg 4 = 0 ∧ st0.reg 5 = w ∧ st0.reg 6 = 1)
    (hBit : bitVal ≤ 1) (hPos : pos < nWords * w) (hPosFit : Fits w pos)
    (hFits : BufFits w st0.mem buf nWords) (hZero : BufZeroTail w st0.mem buf pos nWords) :
    ExecAt w fba csc prog fnId basePC writeBitCore st0 9 0
      (fun st1 => PresOutside2 st0.mem st1.mem st0.fp (st0.fp + rtMaxRegs) buf (buf + nWords) ∧
        (∀ r < rtMaxRegs, r ≠ 9 → r ≠ 10 → r ≠ 11 → st1.reg r = st0.reg r) ∧
        BufFits w st1.mem buf nWords ∧ memBit w st1.mem buf pos = decide (bitVal = 1) ∧
        BufZeroTail w st1.mem buf (pos + 1) nWords ∧
        ∀ i < pos, memBit w st1.mem buf i = memBit w st0.mem buf i) := by
  refine exec_weaken (exec_iteEq hC hFn hPC (fit_fp hFr) hCS (fit_r hFr 8) (fit_r hFr 4)
    (fun heq => exec_skip hFn rfl ⟨presOutside2_refl _ _ _ _ _, fun _ _ _ _ _ => rfl, hFits,
      by have hb0 : bitVal = 0 := hV.2.2.1.symm.trans (heq.trans hV.2.2.2.1)
         simpa [hb0] using hZero pos (Nat.le_refl _) hPos,
      fun i hi1 hi2 => hZero i (Nat.le_trans (Nat.le_succ _) hi1) hi2, fun _ _ => rfl⟩)
    (fun hne => exec_weaken (exec_writeOneCore (CodeAt_iteEq_else hC) hFn rfl hw hCS hFr hBufFit hDisj
        ⟨hV.1, hV.2.1, hV.2.2.2.2.1, hV.2.2.2.2.2⟩ hPos hPosFit hFits hZero)
      (Nat.le_refl _) (Nat.le_refl _)
      fun st1 h_pat_ => by
        rcases h_pat_ with ⟨hP, hReg, hF, hB, hZ, hOld⟩
        exact ⟨hP, hReg, hF, by have hb1 : bitVal = 1 := Nat.le_antisymm hBit (Nat.pos_of_ne_zero fun h => hne (hV.2.2.1.trans (h.trans hV.2.2.2.1.symm)))
                                simpa [hb1] using hB, hZ, hOld⟩))
    (by split_ifs <;> decide) (by split_ifs <;> decide) (fun _ h => h)

private theorem exec_readBitCore {w fba csc : Nat} {prog : VMProg} {fnId basePC : Nat}
    {buf pos nWords : Nat} {st0 : VMState}
    (hC : CodeAt prog fnId basePC (compileStmt basePC readBitCore))
    (hFn : st0.curFn = fnId) (hPC : st0.pc = basePC) (hw : 0 < w)
    (hCS : 3 * st0.callStack.length ≤ csc) (hFr : Fits w (fba + st0.fp + rtMaxRegs))
    (hBufFit : Fits w (fba + (buf + nWords))) (hDisj : buf + nWords ≤ st0.fp ∨ st0.fp + rtMaxRegs ≤ buf)
    (hV : st0.reg 1 = buf ∧ st0.reg 2 = pos ∧ st0.reg 5 = w ∧ st0.reg 6 = 1)
    (hPos : pos < nWords * w) (hPosFit : Fits w pos) (hFits : BufFits w st0.mem buf nWords) :
    ExecAt w fba csc prog fnId basePC readBitCore st0 6 0
      (fun st1 => PresOutside2 st0.mem st1.mem st0.fp (st0.fp + rtMaxRegs) 0 0 ∧
        (∀ r, r ≠ 9 → r ≠ 10 → r ≠ 11 → st1.reg r = st0.reg r) ∧
        st1.reg 9 = if memBit w st0.mem buf pos then 1 else 0) := by
  obtain ⟨hvB, hvP, hvW, hvO⟩ := hV
  have hDiv : pos / w < nWords := Nat.div_lt_of_lt_mul (by rwa [Nat.mul_comm])
  have hBPF : Fits w (fba + (buf + pos / w)) :=
    Nat.lt_of_le_of_lt (Nat.add_le_add_left (Nat.add_le_add_left (Nat.le_of_lt hDiv) buf) fba) hBufFit
  have hShrF : Fits w (st0.mem (buf + pos / w) >>> (pos % w)) := by
    rw [Nat.shiftRight_eq_div_pow]; exact Nat.lt_of_le_of_lt (Nat.div_le_self _ _) (hFits _ hDiv)
  have hAndF : Fits w ((st0.mem (buf + pos / w) >>> (pos % w)) &&& 1) := by
    rw [shr_and_one_eq_testBit]; split_ifs <;> exact Nat.lt_of_lt_of_le (by decide) (Nat.pow_le_pow_right (by decide) hw)
  refine s_bin (k2 := 5) (h2 := 0) hC hFn hPC hFr hCS (by decide) (by decide) (by decide)
    (by simp only [RAMBinOp.eval, hvP, hvW]; exact Nat.lt_of_le_of_lt (Nat.div_le_self _ _) hPosFit) fun s1 h1 hFr hCS hC => ?_
  refine s_bin (k2 := 4) (h2 := 0) hC h1.fn h1.pc hFr hCS (by decide) (by decide) (by decide)
    (by simp only [RAMBinOp.eval, h1.regNe 2 (by decide), h1.regNe 5 (by decide), hvP, hvW]; exact Nat.lt_trans (Nat.mod_lt pos hw) Nat.lt_two_pow_self) fun s2 h2 hFr hCS hC => ?_
  have hs210 : s2.reg 10 = pos / w := by rw [h2.regNe 10 (by decide), h1.regSelf]; simp [RAMBinOp.eval, hvP, hvW]
  have hs21 : s2.reg 1 = buf := by rw [h2.regNe 1 (by decide), h1.regNe 1 (by decide), hvB]
  refine s_bin (k2 := 3) (h2 := 0) hC h2.fn h2.pc hFr hCS (by decide) (by decide) (by decide)
    (by simp only [RAMBinOp.eval, hs21, hs210]; exact Nat.lt_of_le_of_lt (Nat.le_add_left _ _) hBPF) fun s3 h3 hFr hCS hC => ?_
  have hs310 : s3.reg 10 = buf + pos / w := by rw [h3.regSelf]; simp [RAMBinOp.eval, hs21, hs210]
  have hs3Mem : s3.mem (buf + pos / w) = st0.mem (buf + pos / w) := by
    rw [h3.memNe _ (by rw [h2.fp, h1.fp]; exact buf_ne_fp hDisj hDiv (by decide)),
      h2.memNe _ (by rw [h1.fp]; exact buf_ne_fp hDisj hDiv (by decide)), h1.memNe _ (buf_ne_fp hDisj hDiv (by decide))]
  refine s_load (k2 := 2) (h2 := 0) hC h3.fn h3.pc hFr hCS (by decide) (by decide) (by rw [hs310, Nat.add_zero]; exact hBPF) fun s4 h4 hFr hCS hC => ?_
  have hs410 : s4.reg 10 = st0.mem (buf + pos / w) := by rw [h4.regSelf, hs310, Nat.add_zero, hs3Mem]
  have hs411 : s4.reg 11 = pos % w := by rw [h4.regNe 11 (by decide), h3.regNe 11 (by decide), h2.regSelf]; simp [RAMBinOp.eval, h1.regNe 2 (by decide), h1.regNe 5 (by decide), hvP, hvW]
  refine s_bin (k2 := 1) (h2 := 0) hC h4.fn h4.pc hFr hCS (by decide) (by decide) (by decide) (by simp only [RAMBinOp.eval, hs410, hs411]; exact hShrF) fun s5 h5 hFr hCS hC => ?_
  have hs510 : s5.reg 10 = st0.mem (buf + pos / w) >>> (pos % w) := by rw [h5.regSelf]; simp [RAMBinOp.eval, hs410, hs411]
  have hs56 : s5.reg 6 = 1 := by rw [h5.regNe 6 (by decide), h4.regNe 6 (by decide), h3.regNe 6 (by decide), h2.regNe 6 (by decide), h1.regNe 6 (by decide), hvO]
  refine e_bin hC h5.fn h5.pc hFr hCS (by decide) (by decide) (by decide) (by simp only [RAMBinOp.eval, hs510, hs56]; exact hAndF) fun s6 h6 => ?_
  refine ⟨presOutside2_trans (h1.pres (by decide)) <| presOutside2_trans (by rw [← h1.fp]; exact h2.pres (by decide)) <|
    presOutside2_trans (by rw [← h1.fp, ← h2.fp]; exact h3.pres (by decide)) <|
    presOutside2_trans (by rw [← h1.fp, ← h2.fp, ← h3.fp]; exact h4.pres (by decide)) <|
    presOutside2_trans (by rw [← h1.fp, ← h2.fp, ← h3.fp, ← h4.fp]; exact h5.pres (by decide))
      (by rw [← h1.fp, ← h2.fp, ← h3.fp, ← h4.fp, ← h5.fp]; exact h6.pres (by decide)),
    fun r hr9 hr10 hr11 => (h6.regNe r hr9).trans <| (h5.regNe r hr10).trans <| (h4.regNe r hr10).trans <| (h3.regNe r hr10).trans <| (h2.regNe r hr11).trans (h1.regNe r hr10),
    by rw [h6.regSelf]; simp only [RAMBinOp.eval, hs510, hs56]; exact shr_and_one_eq_testBit _ _⟩

private theorem step_mul_dec {a c d n i : Nat} (h : i < n) (hac : a ≤ c) :
    a + (d + c * (n - (i + 1))) ≤ d + c * (n - i) := by
  rw [Nat.sub_add_eq]
  have h1 : n - i = (n - i - 1) + 1 := (Nat.sub_add_cancel (Nat.sub_pos_of_lt h)).symm
  conv_rhs => rw [h1, Nat.mul_succ, Nat.add_comm (c * (n - i - 1)) c]
  rw [Nat.add_left_comm a d]
  exact Nat.add_le_add_left (Nat.add_le_add_right hac _) d

private theorem step_mul_dec_r {a c d n i : Nat} (h : i < n) (hac : a ≤ c) :
    a + (c * (n - (i + 1)) + d) ≤ c * (n - i) + d := by
  rw [Nat.add_comm (c * _) d]; conv_rhs => rw [Nat.add_comm (c * _) d]
  exact step_mul_dec h hac

private theorem rt_reg_ne7 {r k : Nat} (h : r < 7 ∨ 12 ≤ r) (h1 : 7 ≤ k := by decide) (h2 : k < 12 := by decide) : r ≠ k :=
  h.elim (fun h => Nat.ne_of_lt (Nat.lt_of_lt_of_le h h1)) (fun h => Nat.ne_of_gt (Nat.lt_of_lt_of_le h2 h))
private theorem rt_1_add_2 {c n : Nat} : (2 + c * n) + 1 ≤ 3 + c * n := by
  rw [Nat.add_right_comm]
private theorem rt_1_add_3 {c n : Nat} : (3 + c * n) + 1 ≤ 4 + c * n := by
  rw [Nat.add_right_comm]
private theorem hp_eq_of_sub_zero {a b : Nat} (hle : a ≤ b) (hsub : b - a ≤ 0) : b = a :=
  Nat.le_antisymm (Nat.sub_eq_zero_iff_le.mp (Nat.le_zero.mp hsub)) hle
private theorem rt_add_sub_lt {n i : Nat} (h : i < n) : n - (i + 1) < n - i :=
  Nat.sub_lt_sub_left h (Nat.lt_succ_self i)
private theorem rt_step_15 {n i : Nat} (h : i < n) : 13 + 2 + (2 + 15 * (n - (i + 1))) ≤ 2 + 15 * (n - i) :=
  step_mul_dec h (Nat.le_refl 15)
private theorem rt_step_12 {n i : Nat} (h : i < n) : 10 + 2 + (2 + 12 * (n - (i + 1))) ≤ 2 + 12 * (n - i) :=
  step_mul_dec h (Nat.le_refl 12)
private theorem rt_step_5 {n i : Nat} (h : i < n) : 3 + 2 + (5 * (n - (i + 1)) + 2) ≤ 5 * (n - i) + 2 :=
  step_mul_dec_r h (Nat.le_refl 5)
private theorem rt_div_lt_of_lt {k p n nw w : Nat} (hk : k < p) (h : p + n ≤ nw * w) : k / w < nw :=
  Nat.div_lt_of_lt_mul (by rw [Nat.mul_comm]; exact Nat.lt_of_lt_of_le (Nat.lt_of_lt_of_le hk (Nat.le_add_right p n)) h)
private theorem rt_div_add_lt {pos k n nw w : Nat} (hk : k < n) (h : pos + n ≤ nw * w) : (pos + k) / w < nw :=
  Nat.div_lt_of_lt_mul (by rw [Nat.mul_comm]; exact Nat.lt_of_lt_of_le (Nat.add_lt_add_left hk pos) h)
private theorem rt_div_add_lt_all {pos i al nw w : Nat} (hi : pos + i < al) (h : al ≤ nw * w) : (pos + i) / w < nw :=
  Nat.div_lt_of_lt_mul (by rw [Nat.mul_comm]; exact Nat.lt_of_lt_of_le hi h)
private theorem rt_le_of_lt_add1 {a b : Nat} (h : a < b + 1) (h2 : ¬ a < b) : a = b :=
  Nat.le_antisymm (Nat.le_of_lt_succ h) (Nat.le_of_not_lt h2)
private theorem rt_lt_of_le_ne {a b : Nat} (h : a < b + 1) (hne : a ≠ b) : a < b :=
  Nat.lt_of_le_of_ne (Nat.le_of_lt_succ h) hne
private theorem rt_eq_of_le_not_lt {a b : Nat} (h1 : a ≤ b) (h2 : ¬ a < b) : a = b :=
  Nat.le_antisymm h1 (Nat.le_of_not_lt h2)
private theorem rt_pos_add_lt {pos i n nw : Nat} (hi : i < n) (h : pos + n ≤ nw) : pos + i < nw :=
  Nat.lt_of_lt_of_le (Nat.add_lt_add_left hi pos) h
private theorem rt_pos_add1_le {pos i n : Nat} (hi : i < n) : pos + i + 1 ≤ pos + n :=
  Nat.add_assoc pos i 1 ▸ Nat.add_le_add_left hi pos
private theorem rt_i_add1_le_add {pos i n : Nat} (hi : i < n) : i + 1 ≤ pos + n :=
  Nat.le_trans hi (Nat.le_add_left n pos)
private theorem rt_lt_sub_of_add {pos i len : Nat} (h : pos + i < len) : i < len - pos :=
  Nat.lt_sub_of_add_lt (Nat.add_comm i pos ▸ h)
private theorem rt_buf_i_le {fba buf i n : Nat} (h : i < n) : buf + i ≤ fba + (buf + n) :=
  Nat.le_trans (Nat.add_le_add_left (Nat.le_of_lt h) buf) (Nat.le_add_left _ fba)
private theorem rt_fba_buf_i_le {fba buf i n : Nat} (h : i < n) : fba + (buf + i) ≤ fba + (buf + n) :=
  Nat.add_le_add_left (Nat.add_le_add_left (Nat.le_of_lt h) buf) fba
private theorem rt_i1_le_fba_buf {fba buf i n : Nat} (h : i < n) : i + 1 ≤ fba + (buf + n) :=
  Nat.le_trans h (Nat.le_trans (Nat.le_add_left n buf) (Nat.le_add_left _ fba))
private theorem rt_ne_buf_i {a buf i n : Nat} (ha : a < buf ∨ buf + n ≤ a) (hi : i < n) : a ≠ buf + i :=
  ne_of_out ha hi

private inductive WriteKBitsInv (w val0 n buf pos0 nWords : Nat) (st0 st : VMState) : Prop where
  | mk :
    st.fp = st0.fp → st.callStack = st0.callStack → st.reg 7 ≤ n → st.reg 3 = pos0 + st.reg 7 →
    st.reg 0 = val0 >>> st.reg 7 → st.reg 1 = n → st.reg 2 = buf → st.reg 4 = 0 → st.reg 5 = w → st.reg 6 = 1 →
    PresOutside2 st0.mem st.mem st0.fp (st0.fp + rtMaxRegs) buf (buf + nWords) →
    (∀ r < rtMaxRegs, r ≠ 0 → r ≠ 3 → (r < 7 ∨ 12 ≤ r) → st.reg r = st0.reg r) →
    BufFits w st.mem buf nWords → BufZeroTail w st.mem buf (pos0 + st.reg 7) nWords →
    BufSliceEq w st.mem buf pos0 (List.ofFn fun j : Fin (st.reg 7) => val0.testBit j.val) →
    (∀ k < pos0, memBit w st.mem buf k = memBit w st0.mem buf k) →
    WriteKBitsInv w val0 n buf pos0 nWords st0 st

private theorem WriteKBitsInv.iff_mk_pc {w val0 n buf pos0 nWords pc' s' : Nat} {st0 st : VMState} :
    WriteKBitsInv w val0 n buf pos0 nWords st0 { st with pc := pc', steps := s' } ↔ WriteKBitsInv w val0 n buf pos0 nWords st0 st :=
  ⟨fun h => by rcases h with ⟨a,b,c,d,e,f,g,i,j,k,l,m,o,p,q,r⟩; exact ⟨a,b,c,d,e,f,g,i,j,k,l,m,o,p,q,r⟩,
   fun h => by rcases h with ⟨a,b,c,d,e,f,g,i,j,k,l,m,o,p,q,r⟩; exact ⟨a,b,c,d,e,f,g,i,j,k,l,m,o,p,q,r⟩⟩

private inductive WriteKBitsPost (w val0 n buf pos0 nWords : Nat) (st0 st1 : VMState) : Prop where
  | mk :
    PresOutside2 st0.mem st1.mem st0.fp (st0.fp + rtMaxRegs) buf (buf + nWords) →
    (∀ r < rtMaxRegs, r ≠ 0 → r ≠ 3 → (r < 7 ∨ 12 ≤ r) → st1.reg r = st0.reg r) →
    st1.reg 3 = pos0 + n → BufFits w st1.mem buf nWords →
    BufZeroTail w st1.mem buf (pos0 + n) nWords →
    BufSliceEq w st1.mem buf pos0 (List.ofFn fun j : Fin n => val0.testBit j.val) →
    (∀ k < pos0, memBit w st1.mem buf k = memBit w st0.mem buf k) →
    WriteKBitsPost w val0 n buf pos0 nWords st0 st1

private theorem WriteKBitsPost.of_mk_pc {w val0 n buf pos0 nWords pc' s' : Nat} {st0 st1 : VMState}
    (h : WriteKBitsPost w val0 n buf pos0 nWords st0 st1) :
    WriteKBitsPost w val0 n buf pos0 nWords st0 { st1 with pc := pc', steps := s' } := by
  rcases h with ⟨a,b,c,d,e,f,g⟩; exact ⟨a,b,c,d,e,f,g⟩

private theorem exec_writeKBitsCore {w fba csc : Nat} {prog : VMProg} {fnId basePC : Nat}
    {val0 n buf pos0 nWords : Nat} {st0 : VMState}
    (hC : CodeAt prog fnId basePC (compileStmt basePC writeKBitsCore))
    (hFn : st0.curFn = fnId) (hPC : st0.pc = basePC) (hw : 64 ≤ w)
    (hCS : 3 * st0.callStack.length ≤ csc) (hFr : Fits w (fba + st0.fp + rtMaxRegs))
    (hBufFit : Fits w (fba + (buf + nWords))) (hDisj : buf + nWords ≤ st0.fp ∨ st0.fp + rtMaxRegs ≤ buf)
    (hV : st0.reg 0 = val0 ∧ st0.reg 1 = n ∧ st0.reg 2 = buf ∧ st0.reg 3 = pos0 ∧ st0.reg 4 = 0 ∧ st0.reg 5 = w ∧ st0.reg 6 = 1)
    (hValFit : Fits w val0) (hNFit : Fits w (pos0 + n)) (hPos : pos0 + n ≤ nWords * w)
    (hFits : BufFits w st0.mem buf nWords) (hZero : BufZeroTail w st0.mem buf pos0 nWords) :
    ExecAt w fba csc prog fnId basePC writeKBitsCore st0 (3 + 15 * n) 0
      (WriteKBitsPost w val0 n buf pos0 nWords st0) := by
  refine exec_weaken (s_const (k2 := 2 + 15 * n) (h2 := 0) hC hFn hPC hFr hCS (by decide) (fit15 hw 0) fun s1 h1 _ _ hC => ?_)
    rt_1_add_2 (Nat.le_refl _) (fun _ h => h)
  have hInv1 : WriteKBitsInv w val0 n buf pos0 nWords st0 s1 := ⟨h1.fp, h1.cs, by rw [h1.regSelf]; exact Nat.zero_le n, by rw [h1.regSelf, h1.regNe 3 (by decide), hV.2.2.2.1, Nat.add_zero],
    by rw [h1.regSelf, h1.regNe 0 (by decide), hV.1]; simp, by rw [h1.regNe 1 (by decide), hV.2.1],
    by rw [h1.regNe 2 (by decide), hV.2.2.1], by rw [h1.regNe 4 (by decide), hV.2.2.2.2.1],
    by rw [h1.regNe 5 (by decide), hV.2.2.2.2.2.1], by rw [h1.regNe 6 (by decide), hV.2.2.2.2.2.2],
    h1.pres (by decide), fun r _ _ _ h7 => h1.regNe r (rt_reg_ne7 h7),
    fun j hj => by rw [h1.memNe _ (buf_ne_fp hDisj hj (by decide))]; exact hFits j hj,
    fun i hi1 hi2 => by rw [h1.regSelf, Nat.add_zero] at hi1; rw [memBit, h1.memNe _ (buf_ne_fp hDisj (Nat.div_lt_of_lt_mul (by rwa [Nat.mul_comm])) (by decide))]; exact hZero i hi1 hi2,
    fun k hk => by simp [h1.regSelf] at hk,
    fun k hk => by rw [memBit, h1.memNe _ (buf_ne_fp hDisj (rt_div_lt_of_lt hk hPos) (by decide))]; rfl⟩
  refine exec_weaken (s_whileLt_b (WriteKBitsInv w val0 n buf pos0 nWords st0)
    (fun st => n - st.reg 7) (fun st => 2 + 15 * (n - st.reg 7)) (fun _ => 0)
    (fun _ => WriteKBitsPost w val0 n buf pos0 nWords st0)
    (fun _ _ _ => WriteKBitsInv.iff_mk_pc) (fun _ _ _ => rfl) (fun _ _ _ => rfl) (fun _ _ _ => rfl)
    (fun _ _ _ _ => Iff.rfl) (fun _ _ _ _ h => h.of_mk_pc) hC
    (fun st hI => by rcases hI with ⟨hfp, hcs, _⟩; exact ⟨by rw [hfp]; exact fit_fp hFr, by rw [hcs]; exact hCS, by rw [hfp]; exact fit_r hFr 7, by rw [hfp]; exact fit_r hFr 1⟩)
    (fun st hI hge => by
      rcases hI with ⟨_, _, hle, hP, _, hN, _, _, _, _, hPr, hRg, hF, hZ, hSl, hOld⟩
      have hiEq : st.reg 7 = n := rt_eq_of_le_not_lt hle (by rwa [hN] at hge)
      exact ⟨Nat.le_add_right 2 _, hPr, hRg, by rw [hP, hiEq], hF, by rwa [hiEq] at hZ, by simpa [hiEq] using hSl, hOld⟩)
    (fun st hI hlt => by
      rcases hI with ⟨hfp, hcs, _, hP, hVal, hN, hB', hZ0, hW, hO, hPr, hRg, hF, hZ, hSl, hOld⟩
      set i := st.reg 7; have hilt : i < n := by rwa [hN] at hlt
      have hBitEq : (val0 >>> i) &&& 1 = if val0.testBit i then 1 else 0 := shr_and_one_eq_testBit val0 i
      refine ⟨13, 0, fun stB hB hCB => ?_⟩
      have hfpB : stB.fp = st0.fp := hB.fp.trans hfp
      refine s_bin (k2 := 12) (h2 := 0) hCB hB.fn rfl (by rw [hfpB]; exact hFr) (by rw [hB.cs, hcs]; exact hCS) (by decide) (by decide) (by decide)
        (by simp only [RAMBinOp.eval, hB.reg 0, hB.reg 6, hVal, hO, hBitEq]; split_ifs <;> exact fit15 hw _) fun a1 ha1 hFr1 hCS1 hC1 => ?_
      have hfa1 : a1.fp = st0.fp := ha1.fp.trans hfpB
      have ha1_r : ∀ r, r ≠ 8 → a1.reg r = st.reg r := fun r hr => (ha1.regNe r hr).trans (hB.reg r)
      have ha18 : a1.reg 8 = if val0.testBit i then 1 else 0 := by rw [ha1.regSelf]; simp only [RAMBinOp.eval, hB.reg 0, hB.reg 6, hVal, hO]; exact hBitEq
      have hF1 : BufFits w a1.mem buf nWords := fun j hj => by rw [ha1.memNe _ (by rw [hfpB]; exact buf_ne_fp hDisj hj (by decide)), hB.mem]; exact hF j hj
      have hZ1 : BufZeroTail w a1.mem buf (pos0 + i) nWords := fun k hk1 hk2 => by
        rw [memBit, ha1.memNe _ (by rw [hfpB]; exact buf_ne_fp hDisj (Nat.div_lt_of_lt_mul (by rwa [Nat.mul_comm])) (by decide)), hB.mem]; exact hZ k hk1 hk2
      refine s_seq (k1 := 9) (h1 := 0) (k2 := 3) (h2 := 0) hC1 hFr1 hCS1
        (fun hCW => exec_writeBitCore hCW ha1.fn ha1.pc (Nat.lt_of_lt_of_le (by decide) hw) hCS1 hFr1 hBufFit (by rw [hfa1]; exact hDisj)
          ⟨(ha1_r 2 (by decide)).trans hB', (ha1_r 3 (by decide)).trans hP, ha18,
           (ha1_r 4 (by decide)).trans hZ0, (ha1_r 5 (by decide)).trans hW, (ha1_r 6 (by decide)).trans hO⟩
          (by split_ifs <;> decide) (rt_pos_add_lt hilt hPos) (Nat.lt_of_le_of_lt (Nat.add_le_add_left (Nat.le_of_lt hilt) pos0) hNFit) hF1 hZ1)
        fun a2 h_pat_ hFn2 hPC2 hfp2 hcs2 _ _ _ _ _ hFr2 hCS2 hC2 => ?_
      rcases h_pat_ with ⟨hPr2, hRg2, hF2, hBit2, hZ2, hOld2⟩
      have hfa2 : a2.fp = st0.fp := hfp2.trans hfa1
      have ha20 : a2.reg 0 = val0 >>> i := (hRg2 0 (by decide) (by decide) (by decide) (by decide)).trans ((ha1_r 0 (by decide)).trans hVal)
      have ha23 : a2.reg 3 = pos0 + i := (hRg2 3 (by decide) (by decide) (by decide) (by decide)).trans ((ha1_r 3 (by decide)).trans hP)
      have ha27 : a2.reg 7 = i := (hRg2 7 (by decide) (by decide) (by decide) (by decide)).trans (ha1_r 7 (by decide))
      have ha26 : a2.reg 6 = 1 := (hRg2 6 (by decide) (by decide) (by decide) (by decide)).trans ((ha1_r 6 (by decide)).trans hO)
      refine s_bin (k2 := 2) (h2 := 0) hC2 hFn2 hPC2 hFr2 hCS2 (by decide) (by decide) (by decide)
        (by simp only [RAMBinOp.eval, ha20, ha26]; rw [shr_shr_one, Nat.shiftRight_eq_div_pow]; exact Nat.lt_of_le_of_lt (Nat.div_le_self _ _) hValFit) fun a3 ha3 hFr3 hCS3 hC3 => ?_
      refine s_bin (k2 := 1) (h2 := 0) hC3 ha3.fn ha3.pc hFr3 hCS3 (by decide) (by decide) (by decide)
        (by simp only [RAMBinOp.eval, ha3.regNe 3 (by decide), ha3.regNe 6 (by decide), ha23, ha26]; exact Nat.lt_of_le_of_lt (rt_pos_add1_le hilt) hNFit) fun a4 ha4 hFr4 hCS4 hC4 => ?_
      refine e_bin hC4 ha4.fn ha4.pc hFr4 hCS4 (by decide) (by decide) (by decide)
        (by simp only [RAMBinOp.eval, ha4.regNe 7 (by decide), ha4.regNe 6 (by decide), ha3.regNe 7 (by decide), ha3.regNe 6 (by decide), ha27, ha26]; exact Nat.lt_of_le_of_lt (rt_i_add1_le_add hilt) hNFit) fun a5 ha5 => ?_
      have hA5Buf : ∀ j < nWords, a5.mem (buf + j) = a2.mem (buf + j) := fun j hj => by
        rw [ha5.memNe _ (by rw [ha4.fp, ha3.fp, hfa2]; exact buf_ne_fp hDisj hj (by decide)),
          ha4.memNe _ (by rw [ha3.fp, hfa2]; exact buf_ne_fp hDisj hj (by decide)), ha3.memNe _ (by rw [hfa2]; exact buf_ne_fp hDisj hj (by decide))]
      have hA5I : a5.reg 7 = i + 1 := by rw [ha5.regSelf]; simp [RAMBinOp.eval, ha4.regNe 7 (by decide), ha4.regNe 6 (by decide), ha3.regNe 7 (by decide), ha3.regNe 6 (by decide), ha27, ha26]
      have hPrAll : PresOutside2 st0.mem a5.mem st0.fp (st0.fp + rtMaxRegs) buf (buf + nWords) :=
        presOutside2_trans hPr <| presOutside2_trans (by rw [← hfpB, ← hB.mem]; exact ha1.pres (by decide)) <|
        presOutside2_trans (by rw [← hfa1]; exact hPr2) <| presOutside2_trans (by rw [← hfa2]; exact ha3.pres (by decide)) <|
        presOutside2_trans (by rw [← hfa2, ← ha3.fp]; exact ha4.pres (by decide)) (by rw [← hfa2, ← ha3.fp, ← ha4.fp]; exact ha5.pres (by decide))
      have hRgAll : ∀ r < rtMaxRegs, r ≠ 0 → r ≠ 3 → (r < 7 ∨ 12 ≤ r) → a5.reg r = st0.reg r := fun r hrm h0 h3 h7 =>
        (ha5.regNe r (rt_reg_ne7 h7)).trans <| (ha4.regNe r h3).trans <| (ha3.regNe r h0).trans <|
        (hRg2 r hrm (rt_reg_ne7 h7) (rt_reg_ne7 h7) (rt_reg_ne7 h7)).trans <| (ha1_r r (rt_reg_ne7 h7)).trans (hRg r hrm h0 h3 h7)
      refine ⟨⟨by rw [ha5.fp, ha4.fp, ha3.fp, hfa2], by rw [ha5.cs, ha4.cs, ha3.cs, hcs2, ha1.cs, hB.cs, hcs],
        by rw [hA5I]; exact hilt,
        by rw [hA5I, ha5.regNe 3 (by decide), ha4.regSelf]; simp only [RAMBinOp.eval, ha3.regNe 3 (by decide), ha3.regNe 6 (by decide), ha23, ha26]; exact Nat.add_assoc pos0 i 1,
        by rw [hA5I, ha5.regNe 0 (by decide), ha4.regNe 0 (by decide), ha3.regSelf]; simp [RAMBinOp.eval, ha20, ha26, shr_shr_one],
        (hRgAll 1 (by decide) (by decide) (by decide) (by decide)).trans hV.2.1,
        (hRgAll 2 (by decide) (by decide) (by decide) (by decide)).trans hV.2.2.1,
        (hRgAll 4 (by decide) (by decide) (by decide) (by decide)).trans hV.2.2.2.2.1,
        (hRgAll 5 (by decide) (by decide) (by decide) (by decide)).trans hV.2.2.2.2.2.1,
        (hRgAll 6 (by decide) (by decide) (by decide) (by decide)).trans hV.2.2.2.2.2.2,
        hPrAll, hRgAll, fun j hj => by rw [hA5Buf j hj]; exact hF2 j hj,
        fun k hk1 hk2 => by rw [memBit, hA5Buf _ (Nat.div_lt_of_lt_mul (by rwa [Nat.mul_comm]))]; exact hZ2 k (by rw [Nat.add_assoc, ← hA5I]; exact hk1) hk2,
        fun k hk => by
          have hk' : k < i + 1 := by rw [← hA5I]; rw [List.length_ofFn] at hk; exact hk
          rw [List.getElem_ofFn]; have hDiv : (pos0 + k) / w < nWords := rt_div_add_lt (Nat.lt_of_lt_of_le hk' hilt) hPos
          rw [memBit, hA5Buf _ hDiv]; change memBit w a2.mem buf (pos0 + k) = val0.testBit k
          by_cases hki : k < i
          · rw [hOld2 _ (Nat.add_lt_add_left hki pos0), memBit, ha1.memNe _ (by rw [hfpB]; exact buf_ne_fp hDisj hDiv (by decide)), hB.mem]
            change memBit w st.mem buf (pos0 + k) = val0.testBit k; have hS := hSl k (by simp [hki]); simpa using hS
          · have hkeq : k = i := rt_le_of_lt_add1 hk' hki
            subst hkeq; rw [hBit2]; cases val0.testBit i <;> rfl,
        fun k hk => by
          have hDiv : k / w < nWords := rt_div_lt_of_lt hk hPos
          rw [memBit, hA5Buf _ hDiv]; change memBit w a2.mem buf k = memBit w st0.mem buf k
          rw [hOld2 k (Nat.lt_of_lt_of_le hk (Nat.le_add_right pos0 i)), memBit, ha1.memNe _ (by rw [hfpB]; exact buf_ne_fp hDisj hDiv (by decide)), hB.mem]; exact hOld k hk⟩,
        by rw [hA5I]; exact rt_add_sub_lt hilt,
        by rw [hA5I]; exact rt_step_15 hilt, Nat.le_refl _, fun _ hp => hp⟩)
    hInv1 h1.fn h1.pc) (by rw [h1.regSelf]; simp) (Nat.le_refl _) (fun _ h => h)

private inductive ReadKBitsInv (w n buf pos0 : Nat) (allBits : List Bool) (st0 st : VMState) : Prop where
  | mk :
    st.fp = st0.fp → st.callStack = st0.callStack → st.reg 8 ≤ n → st.reg 2 = pos0 + st.reg 8 →
    st.reg 7 = bitsToNat ((allBits.drop pos0).take (st.reg 8)) → st.reg 0 = n → st.reg 1 = buf →
    st.reg 5 = w → st.reg 6 = 1 → PresOutside2 st0.mem st.mem st0.fp (st0.fp + rtMaxRegs) 0 0 →
    (∀ r < rtMaxRegs, r ≠ 2 → (r < 7 ∨ 12 ≤ r) → st.reg r = st0.reg r) →
    ReadKBitsInv w n buf pos0 allBits st0 st

private theorem ReadKBitsInv.iff_mk_pc {w n buf pos0 pc' s' : Nat} {allBits : List Bool} {st0 st : VMState} :
    ReadKBitsInv w n buf pos0 allBits st0 { st with pc := pc', steps := s' } ↔ ReadKBitsInv w n buf pos0 allBits st0 st :=
  ⟨fun h => by rcases h with ⟨a,b,c,d,e,f,g,i,j,k,l⟩; exact ⟨a,b,c,d,e,f,g,i,j,k,l⟩,
   fun h => by rcases h with ⟨a,b,c,d,e,f,g,i,j,k,l⟩; exact ⟨a,b,c,d,e,f,g,i,j,k,l⟩⟩

private inductive ReadKBitsPost (n pos0 : Nat) (allBits : List Bool) (st0 st1 : VMState) : Prop where
  | mk :
    PresOutside2 st0.mem st1.mem st0.fp (st0.fp + rtMaxRegs) 0 0 →
    (∀ r < rtMaxRegs, r ≠ 2 → (r < 7 ∨ 12 ≤ r) → st1.reg r = st0.reg r) →
    st1.reg 2 = pos0 + n → st1.reg 7 = bitsToNat ((allBits.drop pos0).take n) →
    ReadKBitsPost n pos0 allBits st0 st1

private theorem ReadKBitsPost.of_mk_pc {n pos0 pc' s' : Nat} {allBits : List Bool} {st0 st1 : VMState}
    (h : ReadKBitsPost n pos0 allBits st0 st1) :
    ReadKBitsPost n pos0 allBits st0 { st1 with pc := pc', steps := s' } := by
  rcases h with ⟨a,b,c,d⟩; exact ⟨a,b,c,d⟩

private theorem exec_readKBitsCore {w fba csc : Nat} {prog : VMProg} {fnId basePC : Nat}
    {n buf pos0 nWords : Nat} {allBits : List Bool} {st0 : VMState}
    (hC : CodeAt prog fnId basePC (compileStmt basePC readKBitsCore))
    (hFn : st0.curFn = fnId) (hPC : st0.pc = basePC) (hw : 64 ≤ w)
    (hCS : 3 * st0.callStack.length ≤ csc) (hFr : Fits w (fba + st0.fp + rtMaxRegs))
    (hBufFit : Fits w (fba + (buf + nWords))) (hDisj : buf + nWords ≤ st0.fp ∨ st0.fp + rtMaxRegs ≤ buf)
    (hV : st0.reg 0 = n ∧ st0.reg 1 = buf ∧ st0.reg 2 = pos0 ∧ st0.reg 5 = w ∧ st0.reg 6 = 1)
    (hnw : n ≤ w) (hPosFit : Fits w (pos0 + n)) (hPos : pos0 + n ≤ allBits.length) (hAllLen : allBits.length ≤ nWords * w)
    (hFits : BufFits w st0.mem buf nWords) (hSlice : BufSliceEq w st0.mem buf 0 allBits) :
    ExecAt w fba csc prog fnId basePC readKBitsCore st0 (4 + 12 * n) 0
      (ReadKBitsPost n pos0 allBits st0) := by
  refine exec_weaken (s_const (k2 := 3 + 12 * n) (h2 := 0) hC hFn hPC hFr hCS (by decide) (fit15 hw 0) fun s1 h1 hFr1 hCS1 hC1 => ?_)
    rt_1_add_3 (Nat.le_refl _) (fun _ h => h)
  refine exec_weaken (s_const (k2 := 2 + 12 * n) (h2 := 0) hC1 h1.fn h1.pc hFr1 hCS1 (by decide) (fit15 hw 0) fun s2 h2 _ _ hC2 => ?_)
    rt_1_add_2 (Nat.le_refl _) (fun _ h => h)
  have hInv2 : ReadKBitsInv w n buf pos0 allBits st0 s2 := ⟨h2.fp.trans h1.fp, h2.cs.trans h1.cs, by rw [h2.regSelf]; exact Nat.zero_le n,
    by rw [h2.regSelf, h2.regNe 2 (by decide), h1.regNe 2 (by decide), hV.2.2.1, Nat.add_zero],
    by rw [h2.regSelf, h2.regNe 7 (by decide), h1.regSelf]; simp [bitsToNat],
    by rw [h2.regNe 0 (by decide), h1.regNe 0 (by decide), hV.1], by rw [h2.regNe 1 (by decide), h1.regNe 1 (by decide), hV.2.1],
    by rw [h2.regNe 5 (by decide), h1.regNe 5 (by decide), hV.2.2.2.1], by rw [h2.regNe 6 (by decide), h1.regNe 6 (by decide), hV.2.2.2.2],
    presOutside2_trans (h1.pres (by decide)) (by rw [← h1.fp]; exact h2.pres (by decide)),
    fun r _ _ h7 => (h2.regNe r (rt_reg_ne7 h7)).trans (h1.regNe r (rt_reg_ne7 h7))⟩
  refine exec_weaken (s_whileLt_b (ReadKBitsInv w n buf pos0 allBits st0)
    (fun st => n - st.reg 8) (fun st => 2 + 12 * (n - st.reg 8)) (fun _ => 0)
    (fun _ => ReadKBitsPost n pos0 allBits st0)
    (fun _ _ _ => ReadKBitsInv.iff_mk_pc) (fun _ _ _ => rfl) (fun _ _ _ => rfl) (fun _ _ _ => rfl)
    (fun _ _ _ _ => Iff.rfl) (fun _ _ _ _ h => h.of_mk_pc) hC2
    (fun st hI => by rcases hI with ⟨hfp, hcs, _⟩; exact ⟨by rw [hfp]; exact fit_fp hFr, by rw [hcs]; exact hCS, by rw [hfp]; exact fit_r hFr 8, by rw [hfp]; exact fit_r hFr 0⟩)
    (fun st hI hge => by
      rcases hI with ⟨_, _, hle, hP, hVal, hN, _, _, _, hPr, hRg⟩
      have hiEq : st.reg 8 = n := rt_eq_of_le_not_lt hle (by rwa [hN] at hge)
      exact ⟨Nat.le_add_right 2 _, hPr, hRg, by rw [hP, hiEq], by rw [hVal, hiEq]⟩)
    (fun st hI hlt => by
      rcases hI with ⟨hfp, hcs, hle, hP, hVal, hN, hB', hW, hO, hPr, hRg⟩
      set i := st.reg 8; have hilt : i < n := by rwa [hN] at hlt
      have hpiLt : pos0 + i < allBits.length := rt_pos_add_lt hilt hPos
      have hF' : BufFits w st.mem buf nWords := fun j hj => by rw [hPr _ (buf_out_fp hDisj hj) (Or.inr (Nat.zero_le _))]; exact hFits j hj
      refine ⟨10, 0, fun stB hB hCB => ?_⟩
      have hfpB : stB.fp = st0.fp := hB.fp.trans hfp
      refine s_seq (k1 := 6) (h1 := 0) (k2 := 4) (h2 := 0) hCB (by rw [hfpB]; exact hFr) (by rw [hB.cs, hcs]; exact hCS)
        (fun hCR => exec_readBitCore hCR hB.fn rfl (Nat.lt_of_lt_of_le (by decide) hw) (by rw [hB.cs, hcs]; exact hCS) (by rw [hfpB]; exact hFr) hBufFit (by rw [hfpB]; exact hDisj)
          ⟨(hB.reg 1).trans hB', (hB.reg 2).trans hP, (hB.reg 5).trans hW, (hB.reg 6).trans hO⟩
          (Nat.lt_of_lt_of_le hpiLt hAllLen) (Nat.lt_of_le_of_lt (Nat.add_le_add_left (Nat.le_of_lt hilt) pos0) hPosFit) (by rw [hB.mem]; exact hF'))
        fun a1 h_pat_ hFn1 hPC1 hfp1 hcs1 _ _ _ _ _ hFr1 hCS1 hC1' => ?_
      rcases h_pat_ with ⟨hPr1, hRg1, hBit1⟩
      have hfa1 : a1.fp = st0.fp := hfp1.trans hfpB
      have hMemBitEq : memBit w stB.mem buf (pos0 + i) = allBits[pos0 + i]'hpiLt := by
        rw [hB.mem, memBit, hPr _ (buf_out_fp hDisj (rt_div_add_lt_all hpiLt hAllLen)) (Or.inr (Nat.zero_le _))]
        change memBit w st0.mem buf (pos0 + i) = _; simpa using hSlice (pos0 + i) hpiLt
      have ha19 : a1.reg 9 = if allBits[pos0 + i]'hpiLt then 1 else 0 := by rw [hBit1, hMemBitEq]
      have ha18 : a1.reg 8 = i := (hRg1 8 (by decide) (by decide) (by decide)).trans (hB.reg 8)
      have ha17 : a1.reg 7 = bitsToNat ((allBits.drop pos0).take i) := (hRg1 7 (by decide) (by decide) (by decide)).trans ((hB.reg 7).trans hVal)
      have ha12 : a1.reg 2 = pos0 + i := (hRg1 2 (by decide) (by decide) (by decide)).trans ((hB.reg 2).trans hP)
      have ha16 : a1.reg 6 = 1 := (hRg1 6 (by decide) (by decide) (by decide)).trans ((hB.reg 6).trans hO)
      have hShlFit : Fits w ((if allBits[pos0 + i]'hpiLt then 1 else 0) <<< i) := shiftLeft_bit_lt_two_pow (by split_ifs <;> decide) (Nat.lt_of_lt_of_le hilt hnw)
      have hValLt : bitsToNat ((allBits.drop pos0).take i) < 2 ^ w :=
        Nat.lt_of_lt_of_le (bitsToNat_lt_pow _) (Nat.pow_le_pow_right (by decide) (Nat.le_trans (List.length_take_le _ _) (Nat.le_trans hle hnw)))
      refine s_bin (k2 := 3) (h2 := 0) hC1' hFn1 hPC1 hFr1 hCS1 (by decide) (by decide) (by decide) (by simp only [RAMBinOp.eval, ha19, ha18]; exact hShlFit) fun a2 ha2 hFr2 hCS2 hC2' => ?_
      have ha29 : a2.reg 9 = (if allBits[pos0 + i]'hpiLt then 1 else 0) <<< i := by rw [ha2.regSelf]; simp [RAMBinOp.eval, ha19, ha18]
      refine s_bin (k2 := 2) (h2 := 0) hC2' ha2.fn ha2.pc hFr2 hCS2 (by decide) (by decide) (by decide)
        (by simp only [RAMBinOp.eval, ha2.regNe 7 (by decide), ha17, ha29]; exact or_lt_two_pow hValLt hShlFit) fun a3 ha3 hFr3 hCS3 hC3' => ?_
      refine s_bin (k2 := 1) (h2 := 0) hC3' ha3.fn ha3.pc hFr3 hCS3 (by decide) (by decide) (by decide)
        (by simp only [RAMBinOp.eval, ha3.regNe 2 (by decide), ha2.regNe 2 (by decide), ha12, ha3.regNe 6 (by decide), ha2.regNe 6 (by decide), ha16]; exact Nat.lt_of_le_of_lt (rt_pos_add1_le hilt) hPosFit) fun a4 ha4 hFr4 hCS4 hC4' => ?_
      refine e_bin hC4' ha4.fn ha4.pc hFr4 hCS4 (by decide) (by decide) (by decide)
        (by simp only [RAMBinOp.eval, ha4.regNe 8 (by decide), ha3.regNe 8 (by decide), ha2.regNe 8 (by decide), ha18, ha4.regNe 6 (by decide), ha3.regNe 6 (by decide), ha2.regNe 6 (by decide), ha16]; exact Nat.lt_of_le_of_lt (rt_i_add1_le_add hilt) hPosFit) fun a5 ha5 => ?_
      have hA5I : a5.reg 8 = i + 1 := by rw [ha5.regSelf]; simp [RAMBinOp.eval, ha4.regNe 8 (by decide), ha3.regNe 8 (by decide), ha2.regNe 8 (by decide), ha18, ha4.regNe 6 (by decide), ha3.regNe 6 (by decide), ha2.regNe 6 (by decide), ha16]
      have hPrAll : PresOutside2 st0.mem a5.mem st0.fp (st0.fp + rtMaxRegs) 0 0 :=
        presOutside2_trans hPr <| presOutside2_trans (by rw [← hfpB, ← hB.mem]; exact hPr1) <|
        presOutside2_trans (by rw [← hfa1]; exact ha2.pres (by decide)) <| presOutside2_trans (by rw [← hfa1, ← ha2.fp]; exact ha3.pres (by decide)) <|
        presOutside2_trans (by rw [← hfa1, ← ha2.fp, ← ha3.fp]; exact ha4.pres (by decide)) (by rw [← hfa1, ← ha2.fp, ← ha3.fp, ← ha4.fp]; exact ha5.pres (by decide))
      have hRgAll : ∀ r < rtMaxRegs, r ≠ 2 → (r < 7 ∨ 12 ≤ r) → a5.reg r = st0.reg r := fun r hrm h2' h7 =>
        (ha5.regNe r (rt_reg_ne7 h7)).trans <| (ha4.regNe r h2').trans <| (ha3.regNe r (rt_reg_ne7 h7)).trans <|
        (ha2.regNe r (rt_reg_ne7 h7)).trans <| (hRg1 r (rt_reg_ne7 h7) (rt_reg_ne7 h7) (rt_reg_ne7 h7)).trans <| (hB.reg r).trans (hRg r hrm h2' h7)
      have hValStep : bitsToNat ((allBits.drop pos0).take i) ||| ((if allBits[pos0 + i]'hpiLt then 1 else 0) <<< i) = bitsToNat ((allBits.drop pos0).take (i + 1)) := by
        have hiDrop : i < (allBits.drop pos0).length := by rw [List.length_drop]; exact rt_lt_sub_of_add hpiLt
        rw [← (List.getElem_drop : (allBits.drop pos0)[i]'hiDrop = allBits[pos0 + i]'hpiLt)]; exact bitsToNat_or_shift hiDrop
      refine ⟨⟨by rw [ha5.fp, ha4.fp, ha3.fp, ha2.fp, hfa1], by rw [ha5.cs, ha4.cs, ha3.cs, ha2.cs, hcs1, hB.cs, hcs],
        by rw [hA5I]; exact hilt,
        by rw [hA5I, ha5.regNe 2 (by decide), ha4.regSelf]; simp only [RAMBinOp.eval, ha3.regNe 2 (by decide), ha2.regNe 2 (by decide), ha12, ha3.regNe 6 (by decide), ha2.regNe 6 (by decide), ha16]; exact Nat.add_assoc pos0 i 1,
        by rw [hA5I, ha5.regNe 7 (by decide), ha4.regNe 7 (by decide), ha3.regSelf]; simp only [RAMBinOp.eval, ha2.regNe 7 (by decide), ha17, ha29]; exact hValStep,
        (hRgAll 0 (by decide) (by decide) (by decide)).trans hV.1,
        (hRgAll 1 (by decide) (by decide) (by decide)).trans hV.2.1,
        (hRgAll 5 (by decide) (by decide) (by decide)).trans hV.2.2.2.1,
        (hRgAll 6 (by decide) (by decide) (by decide)).trans hV.2.2.2.2,
        hPrAll, hRgAll⟩,
        by rw [hA5I]; exact rt_add_sub_lt hilt,
        by rw [hA5I]; exact rt_step_12 hilt, Nat.le_refl _, fun _ hp => hp⟩)
    hInv2 h2.fn h2.pc) (by rw [h2.regSelf]; simp) (Nat.le_refl _) (fun _ h => h)

/-! ## 2. Verified Leaf Runtime Library Specs (`SafePureFnSpec`) -/

private theorem pres_buf_eq {m0 m1 : Nat → Nat} {fp buf nWords j : Nat}
    (hP : PresOutside2 m0 m1 fp (fp + rtMaxRegs) 0 0) (hD : buf + nWords ≤ fp ∨ fp + rtMaxRegs ≤ buf) (hj : j < nWords) :
    m1 (buf + j) = m0 (buf + j) :=
  hP (buf + j) (buf_out_fp hD hj) (Or.inr (Nat.zero_le _))

private theorem pres_bufFits {w fp buf nWords : Nat} {m0 m1 : Nat → Nat}
    (hP : PresOutside2 m0 m1 fp (fp + rtMaxRegs) 0 0) (hD : buf + nWords ≤ fp ∨ fp + rtMaxRegs ≤ buf)
    (hF : BufFits w m0 buf nWords) : BufFits w m1 buf nWords :=
  fun j hj => by rw [pres_buf_eq hP hD hj]; exact hF j hj

private theorem pres_bufZero {w fp buf pos nWords : Nat} {m0 m1 : Nat → Nat}
    (hP : PresOutside2 m0 m1 fp (fp + rtMaxRegs) 0 0) (hD : buf + nWords ≤ fp ∨ fp + rtMaxRegs ≤ buf)
    (hZ : BufZeroTail w m0 buf pos nWords) : BufZeroTail w m1 buf pos nWords :=
  fun i hi1 hi2 => by rw [memBit, pres_buf_eq hP hD (Nat.div_lt_of_lt_mul (by rwa [Nat.mul_comm]))]; exact hZ i hi1 hi2

private theorem pres_bufSlice {w fp buf off nWords : Nat} {m0 m1 : Nat → Nat} {bs : List Bool}
    (hP : PresOutside2 m0 m1 fp (fp + rtMaxRegs) 0 0) (hD : buf + nWords ≤ fp ∨ fp + rtMaxRegs ≤ buf)
    (hLen : off + bs.length ≤ nWords * w) (hS : BufSliceEq w m0 buf off bs) : BufSliceEq w m1 buf off bs :=
  fun i hi => by rw [memBit, pres_buf_eq hP hD (Nat.div_lt_of_lt_mul (by rw [Nat.mul_comm]; exact Nat.lt_of_lt_of_le (Nat.add_lt_add_left hi off) hLen))]; exact hS i hi

private theorem presOutside2_empty_right {m0 m1 : Nat → Nat} {lo1 hi1 lo2 hi2 : Nat}
    (h : PresOutside2 m0 m1 lo1 hi1 0 0) : PresOutside2 m0 m1 lo1 hi1 lo2 hi2 :=
  fun a ha1 _ => h a ha1 (Or.inr (Nat.zero_le _))

private def mkRtFnSpec {w fba csc : Nat} {prog : VMProg} {fnId : Nat} {body : Stmt}
    {Pre : VMState → Prop} {Post : VMState → (Nat → Nat) → Nat → Prop} {stepB heapB : VMState → Nat}
    (hFnDef : prog[fnId]? = some (compileFunc body))
    (hBody : SafePureTriple w fba csc prog fnId 0 body Pre (fun st0 st1 => Post st0 st1.mem st1.hp) stepB heapB)
    (hRetSafe : ∀ st0, Pre st0 → Fits w (fba + st0.fp) ∧ 3 * st0.callStack.length ≤ csc) :
    SafePureFnSpec w fba csc prog fnId where
  Pre := Pre
  Post := Post
  stepB := fun st0 => stepB st0 + 1
  heapB := heapB
  run := fun st0 retFn retPC oldFP cs hPre hFn hPC hCS => by
    obtain ⟨k, st1, hSteps, hK, hH, hFn1, hPC1, hFP1, hCS1, hPost1⟩ :=
      hBody (Stmt.CodeAt_compileFunc_body hFnDef) st0 hPre hFn hPC
    have hRetFetch : ISA.fetchInstr prog st1.curFn st1.pc = some .ret := by
      rw [hFn1, hPC1, Nat.zero_add]; exact Stmt.CodeAt_compileFunc_ret hFnDef
    have hStepRet : WireCodec.pureStep w prog st1 =
        some { st1 with curFn := retFn, pc := retPC, fp := oldFP, callStack := cs, steps := st1.steps + 1 } := by
      unfold WireCodec.pureStep; rw [hRetFetch, hCS1, hCS]
    obtain ⟨hFP0, hCS0⟩ := hRetSafe st0 hPre
    exact ⟨k + 1, { st1 with curFn := retFn, pc := retPC, fp := oldFP, callStack := cs, steps := st1.steps + 1 },
      hSteps.trans (.step hRetFetch (by rw [hFP1]; exact hFP0) (by rw [hCS1]; exact hCS0)
        (by dsimp only [PureInstrSafe]; exact ⟨by rw [hCS1, hCS]; exact List.cons_ne_nil _ _, by rw [hCS1]; exact hCS0⟩)
        hStepRet (.zero _)),
      Nat.add_le_add_right hK 1, hH, rfl, rfl, rfl, rfl, hPost1⟩

private inductive AllocZeroInv (nWords buf : Nat) (st0 st : VMState) : Prop where
  | mk :
    st.fp = st0.fp → st.hp = buf + nWords → st.callStack = st0.callStack → st.reg 2 ≤ nWords →
    st.reg 0 = nWords → st.reg 1 = buf → st.reg 3 = 0 → st.reg 4 = 1 →
    PresOutside2 st0.mem st.mem st0.fp (st0.fp + rtMaxRegs) buf (buf + nWords) →
    (∀ j < st.reg 2, st.mem (buf + j) = 0) →
    AllocZeroInv nWords buf st0 st

private theorem AllocZeroInv.iff_mk_pc {nWords buf pc' s' : Nat} {st0 st : VMState} :
    AllocZeroInv nWords buf st0 { st with pc := pc', steps := s' } ↔ AllocZeroInv nWords buf st0 st :=
  ⟨fun h => by rcases h with ⟨a,b,c,d,e,f,g,i,j,k⟩; exact ⟨a,b,c,d,e,f,g,i,j,k⟩,
   fun h => by rcases h with ⟨a,b,c,d,e,f,g,i,j,k⟩; exact ⟨a,b,c,d,e,f,g,i,j,k⟩⟩

private inductive AllocZeroPost (nWords buf : Nat) (st0 st2 : VMState) : Prop where
  | mk :
    st2.hp = buf + nWords → st2.reg 1 = buf →
    PresOutside2 st0.mem st2.mem st0.fp (st0.fp + rtMaxRegs) buf (buf + nWords) →
    (∀ j < nWords, st2.mem (buf + j) = 0) →
    AllocZeroPost nWords buf st0 st2

private theorem AllocZeroPost.of_mk_pc {nWords buf pc' s' : Nat} {st0 st2 : VMState}
    (h : AllocZeroPost nWords buf st0 st2) :
    AllocZeroPost nWords buf st0 { st2 with pc := pc', steps := s' } := by
  rcases h with ⟨a,b,c,d⟩; exact ⟨a,b,c,d⟩

/-- Verified spec for `rtAllocZeroBufBody`: allocates `nWords` zeroed words at `st0.hp`. -/
def rtAllocZeroBufSpec {w fba csc : Nat} {prog : VMProg} {rt : WireRTIds}
    (hLoad : prog[rt.allocZeroBufId]? = some (compileFunc rtAllocZeroBufBody)) (hw : 64 ≤ w) (nWords : Nat) :
    SafePureFnSpec w fba csc prog rt.allocZeroBufId :=
  mkRtFnSpec hLoad (stepB := fun _ => 5 * nWords + 7) (heapB := fun _ => nWords)
    (Pre := fun st0 =>
      Fits w (fba + st0.fp + rtMaxRegs) ∧ 3 * st0.callStack.length ≤ csc ∧ st0.reg 0 = nWords ∧
      Fits w (fba + (st0.hp + nWords)) ∧ (st0.hp + nWords ≤ st0.fp ∨ st0.fp + rtMaxRegs ≤ st0.hp))
    (Post := fun st0 mem1 hp1 =>
      hp1 = st0.hp + nWords ∧ mem1 (st0.fp + 0) = st0.hp ∧
      PresOutside2 st0.mem mem1 st0.fp (st0.fp + rtMaxRegs) st0.hp (st0.hp + nWords) ∧
      BufFits w mem1 st0.hp nWords ∧ BufZeroTail w mem1 st0.hp 0 nWords)
    (fun hC st0 h_pat_ hFn hPC => by
      rcases h_pat_ with ⟨hFr, hCS, hR0, hHpFit, hDisj⟩
      set buf := st0.hp
      refine exec_weaken (s_alloc (k2 := 5 * nWords + 6) (h2 := 0) hC hFn hPC hFr hCS (by decide) (by decide)
          (by rw [hR0]; exact Nat.lt_of_le_of_lt (Nat.le_add_left _ _) hHpFit) fun s1 h1 hFr1 hCS1 hC => ?_)
        (Nat.le_refl _) (by rw [hR0, Nat.add_zero]) (fun _ h => h)
      refine s_const (k2 := 5 * nWords + 5) (h2 := 0) hC h1.fn h1.pc hFr1 hCS1 (by decide) (fit15 hw 0) fun s2 h2 hFr2 hCS2 hC => ?_
      refine s_const (k2 := 5 * nWords + 4) (h2 := 0) hC h2.fn h2.pc hFr2 hCS2 (by decide) (fit15 hw 0) fun s3 h3 hFr3 hCS3 hC => ?_
      refine s_const (k2 := 5 * nWords + 3) (h2 := 0) hC h3.fn h3.pc hFr3 hCS3 (by decide) (fit15 hw 1) fun s4 h4 hFr4 hCS4 hC => ?_
      have hfp4 : s4.fp = st0.fp := by rw [h4.fp, h3.fp, h2.fp, h1.fp]
      have hPr4 : PresOutside2 st0.mem s4.mem st0.fp (st0.fp + rtMaxRegs) buf (buf + nWords) :=
        presOutside2_trans (h1.pres (by decide)) <| presOutside2_trans (by rw [← h1.fp]; exact h2.pres (by decide)) <|
        presOutside2_trans (by rw [← h1.fp, ← h2.fp]; exact h3.pres (by decide)) (by rw [← h1.fp, ← h2.fp, ← h3.fp]; exact h4.pres (by decide))
      have hInv4 : AllocZeroInv nWords buf st0 s4 := ⟨hfp4, by rw [h4.hp, h3.hp, h2.hp, h1.hp, hR0], by rw [h4.cs, h3.cs, h2.cs, h1.cs],
        by rw [h4.regNe 2 (by decide), h3.regNe 2 (by decide), h2.regSelf]; exact Nat.zero_le _,
        by rw [h4.regNe 0 (by decide), h3.regNe 0 (by decide), h2.regNe 0 (by decide), h1.regNe 0 (by decide), hR0],
        by rw [h4.regNe 1 (by decide), h3.regNe 1 (by decide), h2.regNe 1 (by decide), h1.regSelf],
        by rw [h4.regNe 3 (by decide), h3.regSelf], h4.regSelf, hPr4,
        fun _ hj => by rw [h4.regNe 2 (by decide), h3.regNe 2 (by decide), h2.regSelf] at hj; exact absurd hj (Nat.not_lt_zero _)⟩
      refine s_seq (k1 := 5 * nWords + 2) (h1 := 0) (k2 := 1) (h2 := 0) hC hFr4 hCS4
        (fun hCW => exec_weaken (s_whileLt_b (AllocZeroInv nWords buf st0)
          (fun st => nWords - st.reg 2) (fun st => 5 * (nWords - st.reg 2) + 2) (fun _ => 0)
          (fun _ => AllocZeroPost nWords buf st0)
          (fun _ _ _ => AllocZeroInv.iff_mk_pc) (fun _ _ _ => rfl) (fun _ _ _ => rfl) (fun _ _ _ => rfl)
          (fun _ _ _ _ => Iff.rfl) (fun _ _ _ _ h => h.of_mk_pc) hCW
          (fun st hI => by rcases hI with ⟨hfp, _, hcs, _⟩; exact ⟨by rw [hfp]; exact fit_fp hFr, by rw [hcs]; exact hCS, by rw [hfp]; exact fit_r hFr 2, by rw [hfp]; exact fit_r hFr 0⟩)
          (fun st hI hge => by
            rcases hI with ⟨_, hhp, _, hle, h0, h1', _, _, hPr, hZ⟩
            have heq : st.reg 2 = nWords := rt_eq_of_le_not_lt hle (by rwa [h0] at hge)
            exact ⟨Nat.le_add_left 2 _, hhp, h1', hPr, fun j hj => hZ j (by rwa [heq])⟩)
          (fun st hI hlt => by
            rcases hI with ⟨hfp, hhp, hcs, _, h0, h1', h3', h4', hPr, hZ⟩; set i := st.reg 2; have hilt : i < nWords := by rwa [h0] at hlt
            refine ⟨3, 0, fun stB hB hCB => ?_⟩
            have hfpB : stB.fp = st0.fp := hB.fp.trans hfp
            refine s_bin (k2 := 2) (h2 := 0) hCB hB.fn rfl (by rw [hfpB]; exact hFr) (by rw [hB.cs, hcs]; exact hCS) (by decide) (by decide) (by decide)
              (by simp only [RAMBinOp.eval, hB.reg 1, hB.reg 2, h1']; exact Nat.lt_of_le_of_lt (rt_buf_i_le hilt) hHpFit) fun a1 ha1 hFr1 hCS1 hC1 => ?_
            have ha1_r : ∀ r, r ≠ 5 → a1.reg r = st.reg r := fun r hr => (ha1.regNe r hr).trans (hB.reg r)
            have ha15 : a1.reg 5 = buf + i := by rw [ha1.regSelf, RAMBinOp.eval, hB.reg 1, hB.reg 2, h1']
            have ha10 : a1.reg 0 = nWords := (ha1_r 0 (by decide)).trans h0
            have ha11 : a1.reg 1 = buf := (ha1_r 1 (by decide)).trans h1'
            have ha12 : a1.reg 2 = i := ha1_r 2 (by decide)
            have ha13 : a1.reg 3 = 0 := (ha1_r 3 (by decide)).trans h3'
            have ha14 : a1.reg 4 = 1 := (ha1_r 4 (by decide)).trans h4'
            refine s_store (k2 := 1) (h2 := 0) hC1 ha1.fn ha1.pc hFr1 hCS1 (by decide) (by decide)
              (by rw [ha15, Nat.add_zero]; exact Nat.lt_of_le_of_lt (rt_fba_buf_i_le hilt) hHpFit) fun a2 ha2 hFr2 hCS2 hC2 => ?_
            have ha2reg : ∀ r < rtMaxRegs, a2.reg r = a1.reg r := fun r hr => by
              simp only [VMState.reg, ha2.fp, ha1.fp, hfpB]; rw [ha2.memNe _ (by rw [ha15, Nat.add_zero]; exact Ne.symm (buf_ne_fp hDisj hilt hr))]
            refine e_bin hC2 ha2.fn ha2.pc hFr2 hCS2 (by decide) (by decide) (by decide)
              (by simp only [RAMBinOp.eval, ha2reg 2 (by decide), ha2reg 4 (by decide), ha12, ha14]; exact Nat.lt_of_le_of_lt (rt_i1_le_fba_buf hilt) hHpFit) fun a3 ha3 => ?_
            have ha32 : a3.reg 2 = i + 1 := by rw [ha3.regSelf]; simp [RAMBinOp.eval, ha2reg 2 (by decide), ha2reg 4 (by decide), ha12, ha14]
            refine ⟨⟨by rw [ha3.fp, ha2.fp, ha1.fp, hfpB], by rw [ha3.hp, ha2.hp, ha1.hp, hB.hp, hhp], by rw [ha3.cs, ha2.cs, ha1.cs, hB.cs, hcs],
              by rw [ha32]; exact hilt,
              by rw [ha3.regNe 0 (by decide), ha2reg 0 (by decide), ha10],
              by rw [ha3.regNe 1 (by decide), ha2reg 1 (by decide), ha11],
              by rw [ha3.regNe 3 (by decide), ha2reg 3 (by decide), ha13],
              by rw [ha3.regNe 4 (by decide), ha2reg 4 (by decide), ha14],
              presOutside2_trans hPr <| presOutside2_trans (by rw [← hfpB, ← hB.mem]; exact ha1.pres (by decide)) <|
                presOutside2_trans (fun a _ ha2' => ha2.memNe a (by rw [ha15, Nat.add_zero]; exact rt_ne_buf_i ha2' hilt)) (by rw [← hfpB, ← ha1.fp, ← ha2.fp]; exact ha3.pres (by decide)),
              fun j hj => by
                have hj' : j < i + 1 := by rwa [ha32] at hj
                rw [ha3.memNe _ (by rw [ha2.fp, ha1.fp, hfpB]; exact buf_ne_fp hDisj (Nat.lt_of_lt_of_le hj' hilt) (by decide))]
                by_cases hji : j = i
                · subst hji; rw [show buf + i = a1.reg 5 + 0 by rw [ha15, Nat.add_zero], ha2.memSelf, ha13]
                · rw [ha2.memNe _ (by rw [ha15, Nat.add_zero]; exact fun heq => hji (Nat.add_left_cancel heq)), ha1.memNe _ (by rw [hfpB]; exact buf_ne_fp hDisj (Nat.lt_of_lt_of_le hj' hilt) (by decide)), hB.mem]; exact hZ j (rt_lt_of_le_ne hj' hji)⟩,
              by rw [ha32]; exact rt_add_sub_lt hilt,
              by rw [ha32]; exact rt_step_5 hilt, Nat.le_refl _, fun _ hp => hp⟩)
          hInv4 h4.fn h4.pc) (by rw [h4.regNe 2 (by decide), h3.regNe 2 (by decide), h2.regSelf, Nat.sub_zero]) (Nat.le_refl _) (fun _ h => h))
        fun s5 h_pat_ hFn5 hPC5 hfp5 _ _ _ _ _ _ hFr5 hCS5 hC5 => by
          rcases h_pat_ with ⟨hhp5, h15, hPr5, hZ5⟩
          exact e_mov hC5 hFn5 hPC5 hFr5 hCS5 (by decide) (by decide) fun s6 h6 =>
            ⟨h6.hp.trans hhp5, by have h06 := h6.regSelf.trans h15; simp only [VMState.reg, h6.fp, hfp5, hfp4] at h06; exact h06,
              presOutside2_trans hPr5 (by rw [← hfp4, ← hfp5]; exact h6.pres (by decide)),
              fun j hj => by rw [h6.memNe _ (by rw [hfp5, hfp4]; exact buf_ne_fp hDisj hj (by decide)), hZ5 j hj]; exact Nat.two_pow_pos w,
              fun i _ hi2 => by
                have hDiv : i / w < nWords := Nat.div_lt_of_lt_mul (by rwa [Nat.mul_comm])
                rw [memBit, h6.memNe _ (by rw [hfp5, hfp4]; exact buf_ne_fp hDisj hDiv (by decide)), hZ5 _ hDiv]; exact Nat.zero_testBit _⟩)
    (fun _ h => ⟨fit_fp h.1, h.2.1⟩)

/-- Verified spec for `rtWriteBitBody`: writes `bitVal ∈ {0, 1}` at `pos` in a zero-tailed buffer. -/
def rtWriteBitSpec {w fba csc : Nat} {prog : VMProg} {rt : WireRTIds}
    (hLoad : prog[rt.writeBitId]? = some (compileFunc (rtWriteBitBody w))) (hw : 64 ≤ w)
    (buf pos bitVal nWords : Nat) : SafePureFnSpec w fba csc prog rt.writeBitId :=
  mkRtFnSpec hLoad (stepB := fun _ => 16) (heapB := fun _ => 0)
    (Pre := fun st0 =>
      Fits w (fba + st0.fp + rtMaxRegs) ∧ 3 * st0.callStack.length ≤ csc ∧
      Fits w (fba + (buf + nWords)) ∧ (buf + nWords ≤ st0.fp ∨ st0.fp + rtMaxRegs ≤ buf) ∧
      st0.reg 0 = buf ∧ st0.reg 1 = pos ∧ st0.reg 2 = bitVal ∧ bitVal ≤ 1 ∧
      pos < nWords * w ∧ Fits w (pos + 1) ∧ BufFits w st0.mem buf nWords ∧ BufZeroTail w st0.mem buf pos nWords)
    (Post := fun st0 mem1 hp1 =>
      hp1 = st0.hp ∧ mem1 (st0.fp + 0) = pos + 1 ∧
      PresOutside2 st0.mem mem1 st0.fp (st0.fp + rtMaxRegs) buf (buf + nWords) ∧
      BufFits w mem1 buf nWords ∧ memBit w mem1 buf pos = decide (bitVal = 1) ∧
      BufZeroTail w mem1 buf (pos + 1) nWords ∧ ∀ i < pos, memBit w mem1 buf i = memBit w st0.mem buf i)
    (fun hC st0 h_pat_ hFn hPC => by
      rcases h_pat_ with ⟨hFr, hCS, hBufFit, hDisj, h0, h1', h2', hBit, hPos, hPosFit, hFits, hZero⟩
      refine s_mov (k2 := 15) (h2 := 0) hC hFn hPC hFr hCS (by decide) (by decide) fun s1 h1 hFr hCS hC => ?_
      refine s_mov (k2 := 14) (h2 := 0) hC h1.fn h1.pc hFr hCS (by decide) (by decide) fun s2 h2 hFr hCS hC => ?_
      refine s_mov (k2 := 13) (h2 := 0) hC h2.fn h2.pc hFr hCS (by decide) (by decide) fun s3 h3 hFr hCS hC => ?_
      refine s_const (k2 := 12) (h2 := 0) hC h3.fn h3.pc hFr hCS (by decide) (fit15 hw 0) fun s4 h4 hFr hCS hC => ?_
      refine s_const (k2 := 11) (h2 := 0) hC h4.fn h4.pc hFr hCS (by decide) Nat.lt_two_pow_self fun s5 h5 hFr hCS hC => ?_
      refine s_const (k2 := 10) (h2 := 0) hC h5.fn h5.pc hFr hCS (by decide) (fit15 hw 1) fun s6 h6 hFr hCS hC => ?_
      have hfp6 : s6.fp = st0.fp := by rw [h6.fp, h5.fp, h4.fp, h3.fp, h2.fp, h1.fp]
      have hhp6 : s6.hp = st0.hp := by rw [h6.hp, h5.hp, h4.hp, h3.hp, h2.hp, h1.hp]
      have hPr6 : PresOutside2 st0.mem s6.mem st0.fp (st0.fp + rtMaxRegs) 0 0 :=
        presOutside2_trans (h1.pres (by decide)) <| presOutside2_trans (by rw [← h1.fp]; exact h2.pres (by decide)) <|
        presOutside2_trans (by rw [← h1.fp, ← h2.fp]; exact h3.pres (by decide)) <|
        presOutside2_trans (by rw [← h1.fp, ← h2.fp, ← h3.fp]; exact h4.pres (by decide)) <|
        presOutside2_trans (by rw [← h1.fp, ← h2.fp, ← h3.fp, ← h4.fp]; exact h5.pres (by decide))
          (by rw [← h1.fp, ← h2.fp, ← h3.fp, ← h4.fp, ← h5.fp]; exact h6.pres (by decide))
      have hs6V : s6.reg 2 = buf ∧ s6.reg 3 = pos ∧ s6.reg 8 = bitVal ∧ s6.reg 4 = 0 ∧ s6.reg 5 = w ∧ s6.reg 6 = 1 :=
        ⟨by rw [h6.regNe 2 (by decide), h5.regNe 2 (by decide), h4.regNe 2 (by decide), h3.regSelf, h2.regNe 0 (by decide), h1.regNe 0 (by decide), h0],
         by rw [h6.regNe 3 (by decide), h5.regNe 3 (by decide), h4.regNe 3 (by decide), h3.regNe 3 (by decide), h2.regSelf, h1.regNe 1 (by decide), h1'],
         by rw [h6.regNe 8 (by decide), h5.regNe 8 (by decide), h4.regNe 8 (by decide), h3.regNe 8 (by decide), h2.regNe 8 (by decide), h1.regSelf, h2'],
         by rw [h6.regNe 4 (by decide), h5.regNe 4 (by decide), h4.regSelf], by rw [h6.regNe 5 (by decide), h5.regSelf], h6.regSelf⟩
      refine s_seq (k1 := 9) (h1 := 0) (k2 := 1) (h2 := 0) hC hFr hCS
        (fun hCW => exec_writeBitCore hCW h6.fn h6.pc (Nat.lt_of_lt_of_le (by decide) hw) hCS hFr hBufFit
          (by rw [hfp6]; exact hDisj) hs6V hBit hPos (Nat.lt_of_le_of_lt (Nat.le_succ _) hPosFit)
          (pres_bufFits hPr6 hDisj hFits) (pres_bufZero hPr6 hDisj hZero))
        fun s7 h_pat_ hFn7 hPC7 hfp7 _ hhp7a hhp7b _ _ _ hFr7 hCS7 hC7 => ?_
      rcases h_pat_ with ⟨hPr7, hRg7, hF7, hB7, hZ7, hOld7⟩
      have h73 : s7.reg 3 = pos := (hRg7 3 (by decide) (by decide) (by decide) (by decide)).trans hs6V.2.1
      have h76 : s7.reg 6 = 1 := (hRg7 6 (by decide) (by decide) (by decide) (by decide)).trans hs6V.2.2.2.2.2
      refine e_bin hC7 hFn7 hPC7 hFr7 hCS7 (by decide) (by decide) (by decide)
        (by simp only [RAMBinOp.eval, h73, h76]; exact hPosFit) fun s8 h8 => ?_
      have h8Pr : PresOutside2 s7.mem s8.mem st0.fp (st0.fp + rtMaxRegs) 0 0 := by rw [← hfp6, ← hfp7]; exact h8.pres (by decide)
      refine ⟨by rw [h8.hp]; exact (hp_eq_of_sub_zero hhp7a hhp7b).trans (by rw [h6.hp, h5.hp, h4.hp, h3.hp, h2.hp, h1.hp]), by have hr := h8.regSelf; rw [RAMBinOp.eval, h73, h76] at hr; simp only [VMState.reg, h8.fp, hfp7, hfp6] at hr; exact hr,
        presOutside2_trans (presOutside2_empty_right hPr6) <| presOutside2_trans (by rw [← hfp6]; exact hPr7) (presOutside2_empty_right h8Pr),
        pres_bufFits h8Pr hDisj hF7,
        by rw [memBit, pres_buf_eq h8Pr hDisj (Nat.div_lt_of_lt_mul (by rwa [Nat.mul_comm]))]; exact hB7,
        pres_bufZero h8Pr hDisj hZ7,
        fun i hi => by
          have hDiv : i / w < nWords := Nat.div_lt_of_lt_mul (by rw [Nat.mul_comm]; exact Nat.lt_trans hi hPos)
          rw [memBit, pres_buf_eq h8Pr hDisj hDiv]; change memBit w s7.mem buf i = _; rw [hOld7 i hi, memBit, pres_buf_eq hPr6 hDisj hDiv]; rfl⟩)
    (fun _ h => ⟨fit_fp h.1, h.2.1⟩)

/-- Verified spec for `rtReadBitBody`: total single-bit reader on `[pos, allBits.length)`. -/
def rtReadBitSpec {w fba csc : Nat} {prog : VMProg} {rt : WireRTIds}
    (hLoad : prog[rt.readBitId]? = some (compileFunc (rtReadBitBody w))) (hw : 64 ≤ w)
    (buf pos nWords : Nat) (allBits : List Bool) : SafePureFnSpec w fba csc prog rt.readBitId :=
  mkRtFnSpec hLoad (stepB := fun _ => 16) (heapB := fun _ => 0)
    (Pre := fun st0 =>
      Fits w (fba + st0.fp + rtMaxRegs) ∧ 3 * st0.callStack.length ≤ csc ∧
      Fits w (fba + (buf + nWords)) ∧ (buf + nWords ≤ st0.fp ∨ st0.fp + rtMaxRegs ≤ buf) ∧
      st0.reg 0 = buf ∧ st0.reg 1 = pos ∧ st0.reg 2 = allBits.length ∧
      pos ≤ allBits.length ∧ allBits.length ≤ nWords * w ∧ Fits w allBits.length ∧
      BufFits w st0.mem buf nWords ∧ BufSliceEq w st0.mem buf 0 allBits)
    (Post := fun st0 mem1 hp1 =>
      hp1 = st0.hp ∧ PresOutside2 st0.mem mem1 st0.fp (st0.fp + rtMaxRegs) 0 0 ∧
      if h : pos < allBits.length then
        mem1 (st0.fp + 0) = 1 ∧ mem1 (st0.fp + 1) = (if allBits[pos]'h then 1 else 0) ∧ mem1 (st0.fp + 2) = pos + 1
      else mem1 (st0.fp + 0) = 0 ∧ mem1 (st0.fp + 1) = 0 ∧ mem1 (st0.fp + 2) = pos)
    (fun hC st0 h_pat_ hFn hPC => by
      rcases h_pat_ with ⟨hFr, hCS, hBufFit, hDisj, h0, h1', h2', hPosLe, hAllLen, hEndFit, hFits, hSlice⟩
      refine exec_weaken (exec_iteLt (kT := 13) (hT := 0) (kE := 3) (hE := 0) hC hFn hPC (fit_fp hFr) hCS (fit_r hFr 1) (fit_r hFr 2)
        (fun hlt => by
          have hlt' : pos < allBits.length := by rwa [h1', h2'] at hlt
          refine s_mov (k2 := 12) (h2 := 0) (CodeAt_iteLt_then hC) hFn rfl hFr hCS (by decide) (by decide) fun s1 h1 hFr hCS hC => ?_
          refine s_mov (k2 := 11) (h2 := 0) hC h1.fn h1.pc hFr hCS (by decide) (by decide) fun s2 h2 hFr hCS hC => ?_
          refine s_const (k2 := 10) (h2 := 0) hC h2.fn h2.pc hFr hCS (by decide) Nat.lt_two_pow_self fun s3 h3 hFr hCS hC => ?_
          refine s_const (k2 := 9) (h2 := 0) hC h3.fn h3.pc hFr hCS (by decide) (fit15 hw 1) fun s4 h4 hFr hCS hC => ?_
          have hfp4 : s4.fp = st0.fp := by rw [h4.fp, h3.fp, h2.fp, h1.fp]
          have hhp4 : s4.hp = st0.hp := by rw [h4.hp, h3.hp, h2.hp, h1.hp]
          have hPr4 : PresOutside2 st0.mem s4.mem st0.fp (st0.fp + rtMaxRegs) 0 0 :=
            presOutside2_trans (h1.pres (by decide)) <| presOutside2_trans (by rw [← h1.fp]; exact h2.pres (by decide)) <|
            presOutside2_trans (by rw [← h1.fp, ← h2.fp]; exact h3.pres (by decide)) (by rw [← h1.fp, ← h2.fp, ← h3.fp]; exact h4.pres (by decide))
          have hs4V : s4.reg 1 = buf ∧ s4.reg 2 = pos ∧ s4.reg 5 = w ∧ s4.reg 6 = 1 :=
            ⟨by rw [h4.regNe 1 (by decide), h3.regNe 1 (by decide), h2.regSelf, h1.regNe 0 (by decide)]; exact h0,
             by rw [h4.regNe 2 (by decide), h3.regNe 2 (by decide), h2.regNe 2 (by decide), h1.regSelf]; exact h1',
             by rw [h4.regNe 5 (by decide), h3.regSelf], h4.regSelf⟩
          refine s_seq (k1 := 6) (h1 := 0) (k2 := 3) (h2 := 0) hC hFr hCS
            (fun hCR => exec_readBitCore hCR h4.fn h4.pc (Nat.lt_of_lt_of_le (by decide) hw) hCS hFr hBufFit
              (by rw [hfp4]; exact hDisj) hs4V (Nat.lt_of_lt_of_le hlt' hAllLen) (Nat.lt_trans hlt' hEndFit) (pres_bufFits hPr4 hDisj hFits))
            fun s5 h_pat_ hFn5 hPC5 hfp5 _ hhp5a hhp5b _ _ _ hFr5 hCS5 hC5 => ?_
          rcases h_pat_ with ⟨hPr5, hRg5, hBit5⟩
          have h52 : s5.reg 2 = pos := (hRg5 2 (by decide) (by decide) (by decide)).trans hs4V.2.1
          have h56 : s5.reg 6 = 1 := (hRg5 6 (by decide) (by decide) (by decide)).trans hs4V.2.2.2
          have h59 : s5.reg 9 = if allBits[pos]'hlt' then 1 else 0 := by
            have hmb : memBit w s4.mem buf pos = allBits[pos]'hlt' := by
              rw [memBit, pres_buf_eq hPr4 hDisj (Nat.div_lt_of_lt_mul (by rw [Nat.mul_comm]; exact Nat.lt_of_lt_of_le hlt' hAllLen))]
              simpa [memBit] using hSlice pos hlt'
            rw [hBit5, hmb]
          refine s_bin (k2 := 2) (h2 := 0) hC5 hFn5 hPC5 hFr5 hCS5 (by decide) (by decide) (by decide)
            (by simp only [RAMBinOp.eval, h52, h56]; exact Nat.lt_of_le_of_lt hlt' hEndFit) fun s6 h6 hFr6 hCS6 hC6 => ?_
          refine s_mov (k2 := 1) (h2 := 0) hC6 h6.fn h6.pc hFr6 hCS6 (by decide) (by decide) fun s7 h7 hFr7 hCS7 hC7 => ?_
          refine e_const hC7 h7.fn h7.pc hFr7 hCS7 (by decide) (fit15 hw 1) fun s8 h8 => ?_
          have hfp8 : s8.fp = st0.fp := by rw [h8.fp, h7.fp, h6.fp, hfp5, hfp4]
          refine ⟨by rw [h8.hp, h7.hp, h6.hp]; exact (hp_eq_of_sub_zero hhp5a hhp5b).trans hhp4,
            presOutside2_trans hPr4 <| presOutside2_trans (by rw [← hfp4]; exact hPr5) <|
              presOutside2_trans (by rw [← hfp4, ← hfp5]; exact h6.pres (by decide)) <|
              presOutside2_trans (by rw [← hfp4, ← hfp5, ← h6.fp]; exact h7.pres (by decide))
                (by rw [← hfp4, ← hfp5, ← h6.fp, ← h7.fp]; exact h8.pres (by decide)),
            by simp only [hlt', ↓reduceDIte]; refine ⟨?_, ?_, ?_⟩
               · have hr := h8.regSelf; simp only [VMState.reg, hfp8] at hr; exact hr
               · have hr : s8.reg 1 = if allBits[pos]'hlt' then 1 else 0 := by rw [h8.regNe 1 (by decide), h7.regSelf, h6.regNe 9 (by decide), h59]
                 simp only [VMState.reg, hfp8] at hr; exact hr
               · have hr : s8.reg 2 = pos + 1 := by rw [h8.regNe 2 (by decide), h7.regNe 2 (by decide), h6.regSelf]; simp [RAMBinOp.eval, h52, h56]
                 simp only [VMState.reg, hfp8] at hr; exact hr⟩)
        (fun hge => by
          have hge' : ¬ pos < allBits.length := by rwa [h1', h2'] at hge
          refine s_mov (k2 := 2) (h2 := 0) (CodeAt_iteLt_else hC) hFn rfl hFr hCS (by decide) (by decide) fun s1 h1 hFr hCS hC => ?_
          refine s_const (k2 := 1) (h2 := 0) hC h1.fn h1.pc hFr hCS (by decide) (fit15 hw 0) fun s2 h2 hFr hCS hC => ?_
          refine e_const hC h2.fn h2.pc hFr hCS (by decide) (fit15 hw 0) fun s3 h3 => ?_
          have hfp3 : s3.fp = st0.fp := by rw [h3.fp, h2.fp, h1.fp]
          refine ⟨by rw [h3.hp, h2.hp, h1.hp],
            presOutside2_trans (h1.pres (by decide)) <| presOutside2_trans (by rw [← h1.fp]; exact h2.pres (by decide))
              (by rw [← h1.fp, ← h2.fp]; exact h3.pres (by decide)),
            by simp only [hge', ↓reduceDIte]; refine ⟨?_, ?_, ?_⟩
               · have hr := h3.regSelf; simp only [VMState.reg, hfp3] at hr; exact hr
               · have hr : s3.reg 1 = 0 := by rw [h3.regNe 1 (by decide), h2.regSelf]
                 simp only [VMState.reg, hfp3] at hr; exact hr
               · have hr : s3.reg 2 = pos := by rw [h3.regNe 2 (by decide), h2.regNe 2 (by decide), h1.regSelf]; exact h1'
                 simp only [VMState.reg, hfp3] at hr; exact hr⟩))
        (by dsimp only; split_ifs <;> decide) (by dsimp only; split_ifs <;> decide) (fun _ h => h))
    (fun _ h => ⟨fit_fp h.1, h.2.1⟩)

/-- Verified spec for `rtEncFixedBitsBody`: writes `nBits` LSBs of `val` into zero-tailed buffer. -/
def rtEncFixedBitsSpec {w fba csc : Nat} {prog : VMProg} {rt : WireRTIds}
    (hLoad : prog[rt.encFixedBitsId]? = some (compileFunc (rtEncFixedBitsBody w))) (hw : 64 ≤ w)
    (val nBits buf pos nWords : Nat) : SafePureFnSpec w fba csc prog rt.encFixedBitsId :=
  mkRtFnSpec hLoad (stepB := fun _ => 15 * nBits + 7) (heapB := fun _ => 0)
    (Pre := fun st0 =>
      Fits w (fba + st0.fp + rtMaxRegs) ∧ 3 * st0.callStack.length ≤ csc ∧
      Fits w (fba + (buf + nWords)) ∧ (buf + nWords ≤ st0.fp ∨ st0.fp + rtMaxRegs ≤ buf) ∧
      st0.reg 0 = val ∧ st0.reg 1 = nBits ∧ st0.reg 2 = buf ∧ st0.reg 3 = pos ∧
      Fits w val ∧ Fits w (pos + nBits) ∧ pos + nBits ≤ nWords * w ∧
      BufFits w st0.mem buf nWords ∧ BufZeroTail w st0.mem buf pos nWords)
    (Post := fun st0 mem1 hp1 =>
      hp1 = st0.hp ∧ mem1 (st0.fp + 0) = pos + nBits ∧
      PresOutside2 st0.mem mem1 st0.fp (st0.fp + rtMaxRegs) buf (buf + nWords) ∧
      BufFits w mem1 buf nWords ∧ BufZeroTail w mem1 buf (pos + nBits) nWords ∧
      BufSliceEq w mem1 buf pos (List.ofFn fun j : Fin nBits => val.testBit j.val) ∧
      ∀ k < pos, memBit w mem1 buf k = memBit w st0.mem buf k)
    (fun hC st0 h_pat_ hFn hPC => by
      rcases h_pat_ with ⟨hFr, hCS, hBufFit, hDisj, h0, h1', h2', h3', hValF, hPosF, hPosLe, hFits, hZero⟩
      refine s_const (k2 := 15 * nBits + 6) (h2 := 0) hC hFn hPC hFr hCS (by decide) (fit15 hw 0) fun s1 h1 hFr hCS hC => ?_
      refine s_const (k2 := 15 * nBits + 5) (h2 := 0) hC h1.fn h1.pc hFr hCS (by decide) Nat.lt_two_pow_self fun s2 h2 hFr hCS hC => ?_
      refine s_const (k2 := 15 * nBits + 4) (h2 := 0) hC h2.fn h2.pc hFr hCS (by decide) (fit15 hw 1) fun s3 h3 hFr hCS hC => ?_
      have hfp3 : s3.fp = st0.fp := by rw [h3.fp, h2.fp, h1.fp]
      have hhp3 : s3.hp = st0.hp := by rw [h3.hp, h2.hp, h1.hp]
      have hPr3 : PresOutside2 st0.mem s3.mem st0.fp (st0.fp + rtMaxRegs) 0 0 :=
        presOutside2_trans (h1.pres (by decide)) <| presOutside2_trans (by rw [← h1.fp]; exact h2.pres (by decide))
          (by rw [← h1.fp, ← h2.fp]; exact h3.pres (by decide))
      have hs3V : s3.reg 0 = val ∧ s3.reg 1 = nBits ∧ s3.reg 2 = buf ∧ s3.reg 3 = pos ∧ s3.reg 4 = 0 ∧ s3.reg 5 = w ∧ s3.reg 6 = 1 :=
        ⟨by rw [h3.regNe 0 (by decide), h2.regNe 0 (by decide), h1.regNe 0 (by decide), h0],
         by rw [h3.regNe 1 (by decide), h2.regNe 1 (by decide), h1.regNe 1 (by decide), h1'],
         by rw [h3.regNe 2 (by decide), h2.regNe 2 (by decide), h1.regNe 2 (by decide), h2'],
         by rw [h3.regNe 3 (by decide), h2.regNe 3 (by decide), h1.regNe 3 (by decide), h3'],
         by rw [h3.regNe 4 (by decide), h2.regNe 4 (by decide), h1.regSelf], by rw [h3.regNe 5 (by decide), h2.regSelf], h3.regSelf⟩
      refine exec_weaken (s_seq (k1 := 3 + 15 * nBits) (h1 := 0) (k2 := 1) (h2 := 0) hC hFr hCS
        (fun hCW => exec_writeKBitsCore hCW h3.fn h3.pc hw hCS hFr hBufFit (by rw [hfp3]; exact hDisj)
          hs3V hValF hPosF hPosLe (pres_bufFits hPr3 hDisj hFits) (pres_bufZero hPr3 hDisj hZero))
        fun s4 h_pat_ hFn4 hPC4 hfp4 _ hhp4a hhp4b _ _ _ hFr4 hCS4 hC4 => by
          rcases h_pat_ with ⟨hPr4, _, h34, hF4, hZ4, hSl4, hOld4⟩
          exact e_mov hC4 hFn4 hPC4 hFr4 hCS4 (by decide) (by decide) fun s5 h5 => by
            have h5Pr : PresOutside2 s4.mem s5.mem st0.fp (st0.fp + rtMaxRegs) 0 0 := by rw [← hfp3, ← hfp4]; exact h5.pres (by decide)
            exact ⟨by rw [h5.hp]; exact (hp_eq_of_sub_zero hhp4a hhp4b).trans hhp3, by have hr := h5.regSelf; rw [h34] at hr; simp only [VMState.reg, h5.fp, hfp4, hfp3] at hr; exact hr,
              presOutside2_trans (presOutside2_empty_right hPr3) <| presOutside2_trans (by rw [← hfp3]; exact hPr4) (presOutside2_empty_right h5Pr),
              pres_bufFits h5Pr hDisj hF4, pres_bufZero h5Pr hDisj hZ4,
              pres_bufSlice h5Pr hDisj (by simpa using hPosLe) hSl4,
              fun k hk => by
                have hDiv : k / w < nWords := Nat.div_lt_of_lt_mul (by rw [Nat.mul_comm]; exact Nat.lt_of_lt_of_le (Nat.lt_of_lt_of_le hk (Nat.le_add_right _ _)) hPosLe)
                rw [memBit, pres_buf_eq h5Pr hDisj hDiv]; change memBit w s4.mem buf k = _; rw [hOld4 k hk, memBit, pres_buf_eq hPr3 hDisj hDiv]; rfl⟩)
        (by rw [Nat.add_comm 3, Nat.add_assoc]) (Nat.le_refl _) (fun _ h => h))
    (fun _ h => ⟨fit_fp h.1, h.2.1⟩)

/-- Verified spec for `rtDecFixedBitsBody`: total `nBits` LSB-first reader. -/
def rtDecFixedBitsSpec {w fba csc : Nat} {prog : VMProg} {rt : WireRTIds}
    (hLoad : prog[rt.decFixedBitsId]? = some (compileFunc (rtDecFixedBitsBody w))) (hw : 64 ≤ w)
    (nBits buf pos nWords : Nat) (allBits : List Bool) : SafePureFnSpec w fba csc prog rt.decFixedBitsId :=
  mkRtFnSpec hLoad (stepB := fun _ => 12 * (if pos + nBits ≤ allBits.length then nBits else 0) + 11) (heapB := fun _ => 0)
    (Pre := fun st0 =>
      Fits w (fba + st0.fp + rtMaxRegs) ∧ 3 * st0.callStack.length ≤ csc ∧
      Fits w (fba + (buf + nWords)) ∧ (buf + nWords ≤ st0.fp ∨ st0.fp + rtMaxRegs ≤ buf) ∧
      st0.reg 0 = nBits ∧ st0.reg 1 = buf ∧ st0.reg 2 = pos ∧ st0.reg 3 = allBits.length ∧
      nBits ≤ w ∧ pos ≤ allBits.length ∧ allBits.length ≤ nWords * w ∧ Fits w allBits.length ∧
      BufFits w st0.mem buf nWords ∧ BufSliceEq w st0.mem buf 0 allBits)
    (Post := fun st0 mem1 hp1 =>
      hp1 = st0.hp ∧ PresOutside2 st0.mem mem1 st0.fp (st0.fp + rtMaxRegs) 0 0 ∧
      if pos + nBits ≤ allBits.length then
        mem1 (st0.fp + 0) = 1 ∧ mem1 (st0.fp + 1) = bitsToNat ((allBits.drop pos).take nBits) ∧ mem1 (st0.fp + 2) = pos + nBits
      else mem1 (st0.fp + 0) = 0 ∧ mem1 (st0.fp + 1) = 0 ∧ mem1 (st0.fp + 2) = pos)
    (fun hC st0 h_pat_ hFn hPC => by
      rcases h_pat_ with ⟨hFr, hCS, hBufFit, hDisj, h0, h1', h2', h3', hnw, hPosLe, hAllLen, hEndFit, hFits, hSlice⟩
      refine s_bin (k2 := 12 * (if pos + nBits ≤ allBits.length then nBits else 0) + 10) (h2 := 0) hC hFn hPC hFr hCS (by decide) (by decide) (by decide)
          (by simp only [RAMBinOp.eval, h3', h2']; exact Nat.lt_of_le_of_lt (Nat.sub_le _ _) hEndFit) fun s1 h1 hFr hCS hC => ?_
      have h14 : s1.reg 4 = allBits.length - pos := by rw [h1.regSelf]; simp [RAMBinOp.eval, h3', h2']
      have h10 : s1.reg 0 = nBits := by rw [h1.regNe 0 (by decide), h0]
      have h12 : s1.reg 2 = pos := by rw [h1.regNe 2 (by decide), h2']
      refine exec_weaken (s_iteLt (kT := 2) (hT := 0) (kE := 12 * nBits + 8) (hE := 0) hC h1.fn h1.pc hFr hCS (by decide) (by decide)
        (fun _ _ _ h => h)
        (fun hlt stT hBT hFrT hCST hCT => by
          have hnot : ¬ pos + nBits ≤ allBits.length := fun h => Nat.not_le_of_lt (by rwa [h14, h10] at hlt) (Nat.le_sub_of_add_le' h)
          refine s_const (k2 := 1) (h2 := 0) hCT hBT.fn rfl hFrT hCST (by decide) (fit15 hw 0) fun s2 h2 hFr2 hCS2 hC2 => ?_
          refine e_const hC2 h2.fn h2.pc hFr2 hCS2 (by decide) (fit15 hw 0) fun s3 h3 => ?_
          have hfpT : stT.fp = st0.fp := hBT.fp.trans h1.fp
          have hfp3 : s3.fp = st0.fp := by rw [h3.fp, h2.fp, hfpT]
          refine ⟨by rw [h3.hp, h2.hp, hBT.hp, h1.hp],
            presOutside2_trans (h1.pres (by decide)) <| presOutside2_trans (by rw [← hfpT, ← hBT.mem]; exact h2.pres (by decide))
              (by rw [← hfpT, ← h2.fp]; exact h3.pres (by decide)),
            by simp only [hnot, ↓reduceIte]; refine ⟨?_, ?_, ?_⟩
               · have hr := h3.regSelf; simp only [VMState.reg, hfp3] at hr; exact hr
               · have hr : s3.reg 1 = 0 := by rw [h3.regNe 1 (by decide), h2.regSelf]
                 simp only [VMState.reg, hfp3] at hr; exact hr
               · have hr : s3.reg 2 = pos := by rw [h3.regNe 2 (by decide), h2.regNe 2 (by decide), hBT.reg 2]; exact h12
                 simp only [VMState.reg, hfp3] at hr; exact hr⟩)
        (fun hge stE hBE hFrE hCSE hCE => by
          have hle : pos + nBits ≤ allBits.length := Nat.add_comm pos nBits ▸ Nat.add_le_of_le_sub hPosLe (Nat.le_of_not_lt (by rwa [h14, h10] at hge))
          refine s_const (k2 := 12 * nBits + 7) (h2 := 0) hCE hBE.fn rfl hFrE hCSE (by decide) Nat.lt_two_pow_self fun s2 h2 hFr2 hCS2 hC2 => ?_
          refine s_const (k2 := 12 * nBits + 6) (h2 := 0) hC2 h2.fn h2.pc hFr2 hCS2 (by decide) (fit15 hw 1) fun s3 h3 hFr3 hCS3 hC3 => ?_
          have hfpE : stE.fp = st0.fp := hBE.fp.trans h1.fp
          have hfp3 : s3.fp = st0.fp := by rw [h3.fp, h2.fp, hfpE]
          have hhp3 : s3.hp = st0.hp := by rw [h3.hp, h2.hp, hBE.hp, h1.hp]
          have hPr3 : PresOutside2 st0.mem s3.mem st0.fp (st0.fp + rtMaxRegs) 0 0 :=
            presOutside2_trans (h1.pres (by decide)) <| presOutside2_trans (by rw [← hfpE, ← hBE.mem]; exact h2.pres (by decide))
              (by rw [← hfpE, ← h2.fp]; exact h3.pres (by decide))
          have hs3V : s3.reg 0 = nBits ∧ s3.reg 1 = buf ∧ s3.reg 2 = pos ∧ s3.reg 5 = w ∧ s3.reg 6 = 1 :=
            ⟨by rw [h3.regNe 0 (by decide), h2.regNe 0 (by decide), hBE.reg 0]; exact h10,
             by rw [h3.regNe 1 (by decide), h2.regNe 1 (by decide), hBE.reg 1]; exact (h1.regNe 1 (by decide)).trans h1',
             by rw [h3.regNe 2 (by decide), h2.regNe 2 (by decide), hBE.reg 2]; exact h12, by rw [h3.regNe 5 (by decide), h2.regSelf], h3.regSelf⟩
          refine exec_weaken (s_seq (k1 := 4 + 12 * nBits) (h1 := 0) (k2 := 2) (h2 := 0) hC3 hFr3 hCS3
            (fun hCR => exec_readKBitsCore hCR h3.fn h3.pc hw hCS3 hFr3 hBufFit (by rw [hfp3]; exact hDisj)
              hs3V hnw (Nat.lt_of_le_of_lt hle hEndFit) hle hAllLen
              (pres_bufFits hPr3 hDisj hFits) (pres_bufSlice hPr3 hDisj (by simpa using hAllLen) hSlice))
            fun s4 h_pat_ hFn4 hPC4 hfp4 _ hhp4a hhp4b _ _ _ hFr4 hCS4 hC4 => ?_)
            (by rw [Nat.add_comm 4, Nat.add_assoc]) (Nat.le_refl _) (fun _ h => h)
          rcases h_pat_ with ⟨hPr4, _, h24, h74⟩
          refine s_mov (k2 := 1) (h2 := 0) hC4 hFn4 hPC4 hFr4 hCS4 (by decide) (by decide) fun s5 h5 hFr5 hCS5 hC5 => ?_
          refine e_const hC5 h5.fn h5.pc hFr5 hCS5 (by decide) (fit15 hw 1) fun s6 h6 => ?_
          have hfp6 : s6.fp = st0.fp := by rw [h6.fp, h5.fp, hfp4, hfp3]
          refine ⟨by rw [h6.hp, h5.hp]; exact (hp_eq_of_sub_zero hhp4a hhp4b).trans hhp3,
            presOutside2_trans hPr3 <| presOutside2_trans (by rw [← hfp3]; exact hPr4) <|
              presOutside2_trans (by rw [← hfp3, ← hfp4]; exact h5.pres (by decide)) (by rw [← hfp3, ← hfp4, ← h5.fp]; exact h6.pres (by decide)),
            by simp only [hle, ↓reduceIte]; refine ⟨?_, ?_, ?_⟩
               · have hr := h6.regSelf; simp only [VMState.reg, hfp6] at hr; exact hr
               · have hr : s6.reg 1 = bitsToNat ((allBits.drop pos).take nBits) := by rw [h6.regNe 1 (by decide), h5.regSelf, h74]
                 simp only [VMState.reg, hfp6] at hr; exact hr
               · have hr : s6.reg 2 = pos + nBits := by rw [h6.regNe 2 (by decide), h5.regNe 2 (by decide), h24]
                 simp only [VMState.reg, hfp6] at hr; exact hr⟩))
        (by rw [h14, h10]; split_ifs with h1 h2 h3
            · exact absurd (Nat.le_sub_of_add_le' h2) (Nat.not_le_of_lt h1)
            · decide
            · rw [Nat.add_assoc]
            · exact absurd (Nat.add_comm pos nBits ▸ Nat.add_le_of_le_sub hPosLe (Nat.le_of_not_lt h1)) h3) (by split_ifs <;> decide) (fun _ h => h))
    (fun _ h => ⟨fit_fp h.1, h.2.1⟩)

private theorem encode_nat_zero : BitCodec.encode (0 : Nat) = [false, false] := by
  simp [BitCodec.encode, natToBits]

private theorem encode_nat_ne_zero {n : Nat} (hn : n ≠ 0) :
    BitCodec.encode n = true :: decide (n % 2 = 1) :: BitCodec.encode (n >>> 1) := by
  cases n with
  | zero => exact absurd rfl hn
  | succ m =>
      have hsr : (m + 1) >>> 1 = (m + 1) / 2 := by rw [Nat.shiftRight_eq_div_pow, Nat.pow_one]
      rw [hsr]
      simp [BitCodec.encode, natToBits]

private theorem decNatLoop_len_le {w acc k : Nat} {bs rest : List Bool} {n : Nat}
    (h : decNatLoop w acc k bs = some (n, rest)) : rest.length + 2 ≤ bs.length := by
  match bs with
  | [] | [_] => simp [decNatLoop] at h
  | false :: false :: tail =>
      simp only [decNatLoop, Option.some.injEq, Prod.mk.injEq] at h; rcases h with ⟨_, rfl⟩; simp
  | false :: true :: _ => simp [decNatLoop] at h
  | true :: b :: tail =>
      simp only [decNatLoop] at h
      by_cases hk : k < w
      · simp only [hk, ↓reduceIte] at h
        have hle := decNatLoop_len_le h; exact Nat.le_trans hle (Nat.le_trans (Nat.le_succ _) (Nat.le_succ _))
      · simp only [hk, ↓reduceIte] at h
        cases b
        · simp only [Bool.false_eq_true, ↓reduceIte] at h
          have hle := decNatLoop_len_le h; exact Nat.le_trans hle (Nat.le_trans (Nat.le_succ _) (Nat.le_succ _))
        · simp at h

private def decNatRem (w acc k : Nat) (bs : List Bool) : Nat :=
  match decNatLoop w acc k bs with | some (_, rest) => bs.length - rest.length | none => bs.length

private theorem decNatRem_step_cont {w acc k acc' k' : Nat} {b : Bool} {tail : List Bool}
    (hEq : decNatLoop w acc k (true :: b :: tail) = decNatLoop w acc' k' tail) :
    decNatRem w acc k (true :: b :: tail) = decNatRem w acc' k' tail + 2 := by
  unfold decNatRem; rw [hEq]
  cases h : decNatLoop w acc' k' tail with
  | none => simp
  | some p => have hle := decNatLoop_len_le h; simp only [List.length_cons]; rw [Nat.add_assoc, Nat.sub_add_comm (Nat.le_trans (Nat.le_add_right _ 2) hle)]

private theorem decNatRem_ge_two {w acc k : Nat} {b0 b1 : Bool} {tail : List Bool} :
    2 ≤ decNatRem w acc k (b0 :: b1 :: tail) := by
  unfold decNatRem
  cases h : decNatLoop w acc k (b0 :: b1 :: tail) with
  | none => simp
  | some p => exact Nat.le_sub_of_add_le' (decNatLoop_len_le h)

private theorem drop_eq_cons_cons {bs : List Bool} {pos : Nat} (h : pos + 2 ≤ bs.length) :
    bs.drop pos = bs[pos]'(Nat.lt_of_lt_of_le (Nat.lt_succ_of_lt (Nat.lt_succ_self pos)) h) :: bs[pos + 1]'(Nat.lt_of_lt_of_le (Nat.lt_succ_self (pos + 1)) h) :: bs.drop (pos + 2) := by
  rw [List.drop_eq_getElem_cons (Nat.lt_of_lt_of_le (Nat.lt_succ_of_lt (Nat.lt_succ_self pos)) h), List.drop_eq_getElem_cons (Nat.lt_of_lt_of_le (Nat.lt_succ_self (pos + 1)) h)]

private theorem encNat_pos_eq {p pos0 len : Nat} (hle : pos0 ≤ p) (hd : len - (p - pos0) = 2) : p + 2 = pos0 + len := by
  have h1 : p - pos0 ≤ len := Nat.le_of_not_lt fun h => by rw [Nat.sub_eq_zero_of_le (Nat.le_of_lt h)] at hd; exact Nat.noConfusion hd
  have h2 : (p - pos0) + 2 = len := by rw [← hd, Nat.add_sub_of_le h1]
  rw [← h2, ← Nat.add_assoc, Nat.add_sub_of_le hle]
private theorem encNat_ge_of_eq {i p pos0 len : Nat} (heq : p + 2 = pos0 + len) (hi : pos0 + len ≤ i) : p ≤ i :=
  Nat.le_trans (Nat.le_add_right p 2) (heq ▸ hi)
private theorem encNat_k_lt_take {k p pos0 len : Nat} (_hle : pos0 ≤ p) (heq : p + 2 = pos0 + len) (hk : k < p - pos0) : k < min (p - pos0) len :=
  Nat.lt_min.mpr ⟨hk, Nat.lt_of_lt_of_le hk (Nat.sub_le_of_le_add (by rw [Nat.add_comm, ← heq]; exact Nat.le_add_right p 2))⟩
private theorem encNat_sub_lt_two {k p pos0 len : Nat} (hle : pos0 ≤ p) (heq : p + 2 = pos0 + len) (hk : k < len) (hge : ¬ k < p - pos0) : k - (p - pos0) < 2 :=
  Nat.sub_lt_left_of_lt_add (Nat.le_of_not_lt hge) (Nat.lt_of_lt_of_le hk (by rw [← Nat.sub_add_comm hle, heq, Nat.add_sub_cancel_left]))
private theorem encNat_add_sub_eq {k d : Nat} (h : ¬ k < d) : d + (k - d) = k :=
  Nat.add_sub_of_le (Nat.le_of_not_lt h)
private theorem encNat_ge_p {k p pos0 : Nat} (_hle : pos0 ≤ p) (hge : ¬ k < p - pos0) : p ≤ pos0 + k :=
  Nat.add_comm k pos0 ▸ Nat.le_add_of_sub_le (Nat.le_of_not_lt hge)
private theorem encNat_diff_01 {k d : Nat} (h : k - d < 2) : k - d = 0 ∨ k - d = 1 := by
  generalize k - d = m at h
  cases m with
  | zero => exact Or.inl rfl
  | succ m => cases m with | zero => exact Or.inr rfl | succ m => exact absurd h (Nat.not_lt.mpr (Nat.add_le_add_right (Nat.zero_le m) 2))
private theorem encNat_hp2 {p pos0 len vl k : Nat} (hle : pos0 ≤ p) (hd : len - (p - pos0) = vl) (hv : vl = 2 * k + 2) : p + 2 ≤ pos0 + len := by
  have h1 : p - pos0 ≤ len := Nat.le_of_not_lt fun h => by rw [Nat.sub_eq_zero_of_le (Nat.le_of_lt h), hv] at hd; exact Nat.noConfusion hd
  have h2 : (p - pos0) + vl = len := by rw [← hd, Nat.add_sub_of_le h1]
  rw [← h2, ← Nat.add_assoc, Nat.add_sub_of_le hle, hv]; exact Nat.add_le_add_left (Nat.le_add_left 2 _) p
private theorem encNat_p_lt_nw {p pos0 len nw : Nat} (hp2 : p + 2 ≤ pos0 + len) (h : pos0 + len ≤ nw) : p < nw :=
  Nat.lt_of_lt_of_le (Nat.lt_succ_of_lt (Nat.lt_succ_self p)) (Nat.le_trans hp2 h)
private theorem encNat_p1_lt_nw {p pos0 len nw : Nat} (hp2 : p + 2 ≤ pos0 + len) (h : pos0 + len ≤ nw) : p + 1 < nw :=
  Nat.lt_of_lt_of_le (Nat.lt_succ_self (p + 1)) (Nat.le_trans hp2 h)
private theorem encNat_p_lt_end {p pos0 len : Nat} (hp2 : p + 2 ≤ pos0 + len) : p < pos0 + len :=
  Nat.lt_of_lt_of_le (Nat.lt_succ_of_lt (Nat.lt_succ_self p)) hp2
private theorem encNat_p1_lt_end {p pos0 len : Nat} (hp2 : p + 2 ≤ pos0 + len) : p + 1 < pos0 + len :=
  Nat.lt_of_lt_of_le (Nat.lt_succ_self (p + 1)) hp2
private theorem encNat_mod2_eq (v : Nat) : (v &&& 1) = if v % 2 = 1 then 1 else 0 := by
  rw [Nat.and_one_is_mod]; have h := Nat.mod_lt v (by decide : 0 < 2)
  generalize v % 2 = m at h
  cases m with
  | zero => rfl
  | succ m => cases m with | zero => rfl | succ m => exact absurd h (Nat.not_lt.mpr (Nat.add_le_add_right (Nat.zero_le m) 2))
private theorem encNat_sub_add2 {p pos0 : Nat} (hle : pos0 ≤ p) : p + 2 - pos0 = (p - pos0) + 2 :=
  Nat.sub_add_comm hle
private theorem encNat_pos_le_add2 {p pos0 : Nat} (hle : pos0 ≤ p) : pos0 ≤ p + 2 :=
  Nat.le_trans hle (Nat.le_add_right p 2)
private theorem encNat_posk_lt_p1 {k p pos0 : Nat} (hle : pos0 ≤ p) (hkp : k < p - pos0) : pos0 + k < p + 1 :=
  Nat.lt_succ_of_lt (by rw [← Nat.add_sub_of_le hle]; exact Nat.add_lt_add_left hkp pos0)
private theorem encNat_posk_lt_p {k p pos0 : Nat} (hle : pos0 ≤ p) (hkp : k < p - pos0) : pos0 + k < p := by
  rw [← Nat.add_sub_of_le hle]; exact Nat.add_lt_add_left hkp pos0
private theorem encNat_k_lt_min_p {k p pos0 len : Nat} (_hle : pos0 ≤ p) (hp2 : p + 2 ≤ pos0 + len) (hkp : k < p - pos0) : k < min (p - pos0) len :=
  Nat.lt_min.mpr ⟨hkp, Nat.lt_of_lt_of_le hkp (Nat.sub_le_of_le_add (Nat.le_trans (Nat.le_add_right p 2) (Nat.add_comm pos0 len ▸ hp2)))⟩
private theorem encNat_sub_lt_v2 {k p pos0 l : Nat} (hle : pos0 ≤ p) (hk' : k < p + 2 - pos0) (hge : ¬ k < p - pos0) : k - (p - pos0) < l + 2 :=
  Nat.lt_of_lt_of_le (Nat.sub_lt_left_of_lt_add (Nat.le_of_not_lt hge) (by rw [← Nat.sub_add_comm hle]; exact hk')) (Nat.le_add_left 2 l)
private theorem encNat_idx_p {k p pos0 : Nat} (hle : pos0 ≤ p) (hk0 : k = p - pos0) : pos0 + k = p := by
  rw [hk0, Nat.add_sub_of_le hle]
private theorem encNat_idx_p1 {k p pos0 : Nat} (hle : pos0 ≤ p) (hk' : k < p + 2 - pos0) (hge : ¬ k < p - pos0) (hk0 : k ≠ p - pos0) : pos0 + k = p + 1 := by
  have hk2 : k < (p - pos0) + 2 := (Nat.sub_add_comm hle : p + 2 - pos0 = p - pos0 + 2) ▸ hk'
  have h1 : k = (p - pos0) + 1 := Nat.le_antisymm (Nat.le_of_lt_succ hk2) (Nat.lt_of_le_of_ne (Nat.le_of_not_lt hge) (Ne.symm hk0))
  rw [h1, ← Nat.add_assoc, Nat.add_sub_of_le hle]
private theorem encNat_diff_1 {k p pos0 : Nat} (hle : pos0 ≤ p) (hk' : k < p + 2 - pos0) (hge : ¬ k < p - pos0) (hk0 : k ≠ p - pos0) : k - (p - pos0) = 1 := by
  have hk2 : k < (p - pos0) + 2 := (Nat.sub_add_comm hle : p + 2 - pos0 = p - pos0 + 2) ▸ hk'
  have h1 : k = (p - pos0) + 1 := Nat.le_antisymm (Nat.le_of_lt_succ hk2) (Nat.lt_of_le_of_ne (Nat.le_of_not_lt hge) (Ne.symm hk0))
  rw [h1, Nat.add_sub_cancel_left]
private theorem encNat_step_bound {l : Nat} : 20 + 2 + 11 * l ≤ 11 * (l + 2) := by
  rw [Nat.mul_add, Nat.add_comm]

private inductive EncNatLoopInv (w val0 buf pos0 nWords : Nat) (st0 st : VMState) : Prop where
  | mk :
    st.fp = st0.fp → st.callStack = st0.callStack → pos0 ≤ st.reg 3 →
    (BitCodec.encode val0).drop (st.reg 3 - pos0) = BitCodec.encode (st.reg 0) → Fits w (st.reg 0) →
    st.reg 2 = buf → st.reg 4 = 0 → st.reg 5 = w → st.reg 6 = 1 →
    PresOutside2 st0.mem st.mem st0.fp (st0.fp + rtMaxRegs) buf (buf + nWords) →
    BufFits w st.mem buf nWords → BufZeroTail w st.mem buf (st.reg 3) nWords →
    BufSliceEq w st.mem buf pos0 ((BitCodec.encode val0).take (st.reg 3 - pos0)) →
    (∀ k < pos0, memBit w st.mem buf k = memBit w st0.mem buf k) →
    EncNatLoopInv w val0 buf pos0 nWords st0 st

private theorem EncNatLoopInv.iff_mk_pc {w val0 buf pos0 nWords pc' s' : Nat} {st0 st : VMState} :
    EncNatLoopInv w val0 buf pos0 nWords st0 { st with pc := pc', steps := s' } ↔ EncNatLoopInv w val0 buf pos0 nWords st0 st :=
  ⟨fun h => by rcases h with ⟨a,b,c,d,e,f,g,i,j,k,l,m,n,o⟩; exact ⟨a,b,c,d,e,f,g,i,j,k,l,m,n,o⟩,
   fun h => by rcases h with ⟨a,b,c,d,e,f,g,i,j,k,l,m,n,o⟩; exact ⟨a,b,c,d,e,f,g,i,j,k,l,m,n,o⟩⟩

private inductive EncNatLoopPost (w val0 buf pos0 nWords : Nat) (st0 st1 : VMState) : Prop where
  | mk :
    PresOutside2 st0.mem st1.mem st0.fp (st0.fp + rtMaxRegs) buf (buf + nWords) →
    st1.reg 3 + 2 = pos0 + (BitCodec.encode val0).length → BufFits w st1.mem buf nWords →
    BufZeroTail w st1.mem buf (pos0 + (BitCodec.encode val0).length) nWords →
    BufSliceEq w st1.mem buf pos0 (BitCodec.encode val0) →
    (∀ k < pos0, memBit w st1.mem buf k = memBit w st0.mem buf k) →
    EncNatLoopPost w val0 buf pos0 nWords st0 st1

private theorem EncNatLoopPost.of_mk_pc {w val0 buf pos0 nWords pc' s' : Nat} {st0 st1 : VMState}
    (h : EncNatLoopPost w val0 buf pos0 nWords st0 st1) :
    EncNatLoopPost w val0 buf pos0 nWords st0 { st1 with pc := pc', steps := s' } := by
  rcases h with ⟨a,b,c,d,e,f⟩; exact ⟨a,b,c,d,e,f⟩

private theorem exec_rtEncNatLoop {w fba csc : Nat} {prog : VMProg} {fnId basePC : Nat}
    {val0 buf pos0 nWords : Nat} {st0 : VMState}
    (hC : CodeAt prog fnId basePC (compileStmt basePC (.whileNeq 0 4 (writeOneCore ;; .bin .add 3 3 6 ;; .bin .and 8 0 6 ;; writeBitCore ;; .bin .add 3 3 6 ;; .bin .shiftRight 0 0 6))))
    (hFn : st0.curFn = fnId) (hPC : st0.pc = basePC) (hw : 64 ≤ w)
    (hCS : 3 * st0.callStack.length ≤ csc) (hFr : Fits w (fba + st0.fp + rtMaxRegs))
    (hBufFit : Fits w (fba + (buf + nWords))) (hDisj : buf + nWords ≤ st0.fp ∨ st0.fp + rtMaxRegs ≤ buf)
    (hV : st0.reg 0 = val0 ∧ st0.reg 2 = buf ∧ st0.reg 3 = pos0 ∧ st0.reg 4 = 0 ∧ st0.reg 5 = w ∧ st0.reg 6 = 1)
    (hValF : Fits w val0) (hPosF : Fits w (pos0 + (BitCodec.encode val0).length))
    (hPosLe : pos0 + (BitCodec.encode val0).length ≤ nWords * w)
    (hFits : BufFits w st0.mem buf nWords) (hZero : BufZeroTail w st0.mem buf pos0 nWords) :
    ExecAt w fba csc prog fnId basePC
      (.whileNeq 0 4 (writeOneCore ;; .bin .add 3 3 6 ;; .bin .and 8 0 6 ;; writeBitCore ;; .bin .add 3 3 6 ;; .bin .shiftRight 0 0 6))
      st0 (11 * (BitCodec.encode val0).length) 0 (EncNatLoopPost w val0 buf pos0 nWords st0) := by
  have hInv0 : EncNatLoopInv w val0 buf pos0 nWords st0 st0 := ⟨rfl, rfl, by rw [hV.2.2.1], by rw [hV.1, hV.2.2.1, Nat.sub_self]; rfl,
    by rw [hV.1]; exact hValF, hV.2.1, hV.2.2.2.1, hV.2.2.2.2.1, hV.2.2.2.2.2,
    presOutside2_refl _ _ _ _ _, hFits, by rw [hV.2.2.1]; exact hZero,
    fun k hk => by rw [hV.2.2.1, Nat.sub_self] at hk; simp at hk, fun _ _ => rfl⟩
  refine exec_weaken (s_whileNeq_b (EncNatLoopInv w val0 buf pos0 nWords st0)
    (fun st => st.reg 0) (fun st => 11 * (BitCodec.encode (st.reg 0)).length) (fun _ => 0)
    (fun _ => EncNatLoopPost w val0 buf pos0 nWords st0)
    (fun _ _ _ => EncNatLoopInv.iff_mk_pc) (fun _ _ _ => rfl) (fun _ _ _ => rfl) (fun _ _ _ => rfl)
    (fun _ _ _ _ => Iff.rfl) (fun _ _ _ _ h => h.of_mk_pc) hC
    (fun st hI => by rcases hI with ⟨hfp, hcs, _⟩; exact ⟨by rw [hfp]; exact fit_fp hFr, by rw [hcs]; exact hCS, by rw [hfp]; exact fit_r hFr 0, by rw [hfp]; exact fit_r hFr 4⟩)
    (fun st hI heq => by
      rcases hI with ⟨_, _, hle, hDrop, _, _, h4, _, _, hPr, hF, hZ, hSl, hOld⟩
      have h0 : st.reg 0 = 0 := heq.trans h4
      rw [h0, encode_nat_zero] at hDrop
      have hLenDrop : (BitCodec.encode val0).length - (st.reg 3 - pos0) = 2 := by simpa using congrArg List.length hDrop
      have hPosEq : st.reg 3 + 2 = pos0 + (BitCodec.encode val0).length := encNat_pos_eq hle hLenDrop
      refine ⟨by rw [h0, encode_nat_zero]; decide, hPr, hPosEq, hF,
        fun i hi1 hi2 => hZ i (encNat_ge_of_eq hPosEq hi1) hi2, fun k hk => ?_, hOld⟩
      by_cases hlt : k < st.reg 3 - pos0
      · have hS := hSl k (by rw [List.length_take]; exact encNat_k_lt_take hle hPosEq hlt); simpa [List.getElem_take] using hS
      · have hSubLt : k - (st.reg 3 - pos0) < 2 := encNat_sub_lt_two hle hPosEq hk hlt
        have hGet : (BitCodec.encode val0)[k]'hk = ((BitCodec.encode val0).drop (st.reg 3 - pos0))[k - (st.reg 3 - pos0)]'(by rw [hDrop]; exact hSubLt) := by
          rw [List.getElem_drop]; congr 1; exact (encNat_add_sub_eq hlt).symm
        rw [hGet]; simp only [hDrop]
        have hF0 : memBit w st.mem buf (pos0 + k) = false := hZ (pos0 + k) (encNat_ge_p hle hlt) (rt_pos_add_lt hk hPosLe)
        rcases encNat_diff_01 hSubLt with hd | hd <;> simp [hd, hF0])
    (fun st hI hne => by
      rcases hI with ⟨hfp, hcs, hle, hDrop, hVF, hB', h4, hW, hO, hPr, hF, hZ, hSl, hOld⟩
      set v := st.reg 0; set p := st.reg 3
      have hvne : v ≠ 0 := fun h => hne (h.trans h4.symm)
      have hStep := encode_nat_ne_zero hvne
      have hLenStep : (BitCodec.encode v).length = (BitCodec.encode (v >>> 1)).length + 2 := by rw [hStep]; simp
      have hDropLen : (BitCodec.encode val0).length - (p - pos0) = (BitCodec.encode v).length := by simpa using congrArg List.length hDrop
      have hp2 : p + 2 ≤ pos0 + (BitCodec.encode val0).length := encNat_hp2 hle hDropLen (encode_nat_length v)
      have hVlt : v >>> 1 < v := by rw [Nat.shiftRight_eq_div_pow, Nat.pow_one]; exact Nat.div_lt_self (Nat.pos_of_ne_zero hvne) (by decide)
      refine ⟨20, 0, fun stB hB hCB => ?_⟩
      have hfpB : stB.fp = st0.fp := hB.fp.trans hfp
      refine s_seq (k1 := 7) (h1 := 0) (k2 := 13) (h2 := 0) hCB (by rw [hfpB]; exact hFr) (by rw [hB.cs, hcs]; exact hCS)
        (fun hCW => exec_writeOneCore (pos := p) hCW hB.fn rfl (Nat.lt_of_lt_of_le (by decide) hw) (by rw [hB.cs, hcs]; exact hCS)
          (by rw [hfpB]; exact hFr) hBufFit (by rw [hfpB]; exact hDisj)
          ⟨(hB.reg 2).trans hB', hB.reg 3, (hB.reg 5).trans hW, (hB.reg 6).trans hO⟩
          (encNat_p_lt_nw hp2 hPosLe) (Nat.lt_trans (encNat_p_lt_end hp2) hPosF) (by rw [hB.mem]; exact hF) (by rw [hB.mem]; exact hZ))
        fun a1 h_pat_ hFn1 hPC1 hfp1 hcs1 _ _ _ _ _ hFr1 hCS1 hC1 => ?_
      rcases h_pat_ with ⟨hPr1, hRg1, hF1, hB1, hZ1, hOld1⟩
      have hfa1 : a1.fp = st0.fp := hfp1.trans hfpB
      have ha10 : a1.reg 0 = v := (hRg1 0 (by decide) (by decide) (by decide) (by decide)).trans (hB.reg 0)
      have ha12 : a1.reg 2 = buf := (hRg1 2 (by decide) (by decide) (by decide) (by decide)).trans ((hB.reg 2).trans hB')
      have ha13 : a1.reg 3 = p := (hRg1 3 (by decide) (by decide) (by decide) (by decide)).trans (hB.reg 3)
      have ha14 : a1.reg 4 = 0 := (hRg1 4 (by decide) (by decide) (by decide) (by decide)).trans ((hB.reg 4).trans h4)
      have ha15 : a1.reg 5 = w := (hRg1 5 (by decide) (by decide) (by decide) (by decide)).trans ((hB.reg 5).trans hW)
      have ha16 : a1.reg 6 = 1 := (hRg1 6 (by decide) (by decide) (by decide) (by decide)).trans ((hB.reg 6).trans hO)
      refine s_bin (k2 := 12) (h2 := 0) hC1 hFn1 hPC1 hFr1 hCS1 (by decide) (by decide) (by decide)
        (by simp only [RAMBinOp.eval, ha13, ha16]; exact Nat.lt_trans (encNat_p1_lt_end hp2) hPosF) fun a2 ha2 hFr2 hCS2 hC2 => ?_
      have hBitEq : (v &&& 1) = if v % 2 = 1 then 1 else 0 := encNat_mod2_eq v
      refine s_bin (k2 := 11) (h2 := 0) hC2 ha2.fn ha2.pc hFr2 hCS2 (by decide) (by decide) (by decide)
        (by simp only [RAMBinOp.eval, ha2.regNe 0 (by decide), ha2.regNe 6 (by decide), ha10, ha16, hBitEq]; split_ifs <;> exact fit15 hw _) fun a3 ha3 hFr3 hCS3 hC3 => ?_
      have hfa3 : a3.fp = st0.fp := by rw [ha3.fp, ha2.fp, hfa1]
      have hPr23 : PresOutside2 a1.mem a3.mem st0.fp (st0.fp + rtMaxRegs) 0 0 :=
        presOutside2_trans (by rw [← hfa1]; exact ha2.pres (by decide)) (by rw [← hfa1, ← ha2.fp]; exact ha3.pres (by decide))
      have ha38 : a3.reg 8 = if v % 2 = 1 then 1 else 0 := by rw [ha3.regSelf]; simp [RAMBinOp.eval, ha2.regNe 0 (by decide), ha2.regNe 6 (by decide), ha10, ha16, hBitEq]
      refine s_seq (k1 := 9) (h1 := 0) (k2 := 2) (h2 := 0) hC3 hFr3 hCS3
        (fun hCW => exec_writeBitCore (pos := p + 1) hCW ha3.fn ha3.pc (Nat.lt_of_lt_of_le (by decide) hw) hCS3 hFr3 hBufFit (by rw [hfa3]; exact hDisj)
          ⟨by rw [ha3.regNe 2 (by decide), ha2.regNe 2 (by decide), ha12],
           by rw [ha3.regNe 3 (by decide), ha2.regSelf, RAMBinOp.eval, ha13, ha16], ha38,
           by rw [ha3.regNe 4 (by decide), ha2.regNe 4 (by decide), ha14],
           by rw [ha3.regNe 5 (by decide), ha2.regNe 5 (by decide), ha15],
           by rw [ha3.regNe 6 (by decide), ha2.regNe 6 (by decide), ha16]⟩
          (by split_ifs <;> decide) (encNat_p1_lt_nw hp2 hPosLe) (Nat.lt_trans (encNat_p1_lt_end hp2) hPosF)
          (pres_bufFits hPr23 hDisj hF1) (pres_bufZero hPr23 hDisj hZ1))
        fun a4 h_pat_ hFn4 hPC4 hfp4 hcs4 _ _ _ _ _ hFr4 hCS4 hC4 => ?_
      rcases h_pat_ with ⟨hPr4, hRg4, hF4, hB4, hZ4, hOld4⟩
      have hfa4 : a4.fp = st0.fp := hfp4.trans hfa3
      have ha40 : a4.reg 0 = v := by rw [hRg4 0 (by decide) (by decide) (by decide) (by decide), ha3.regNe 0 (by decide), ha2.regNe 0 (by decide), ha10]
      have ha43 : a4.reg 3 = p + 1 := by rw [hRg4 3 (by decide) (by decide) (by decide) (by decide), ha3.regNe 3 (by decide), ha2.regSelf]; simp [RAMBinOp.eval, ha13, ha16]
      have ha46 : a4.reg 6 = 1 := by rw [hRg4 6 (by decide) (by decide) (by decide) (by decide), ha3.regNe 6 (by decide), ha2.regNe 6 (by decide), ha16]
      refine s_bin (k2 := 1) (h2 := 0) hC4 hFn4 hPC4 hFr4 hCS4 (by decide) (by decide) (by decide)
        (by simp only [RAMBinOp.eval, ha43, ha46]; exact Nat.lt_of_le_of_lt hp2 hPosF) fun a5 ha5 hFr5 hCS5 hC5 => ?_
      refine e_bin hC5 ha5.fn ha5.pc hFr5 hCS5 (by decide) (by decide) (by decide)
        (by simp only [RAMBinOp.eval, ha5.regNe 0 (by decide), ha5.regNe 6 (by decide), ha40, ha46]; exact Nat.lt_trans hVlt hVF) fun a6 ha6 => ?_
      have hPr56 : PresOutside2 a4.mem a6.mem st0.fp (st0.fp + rtMaxRegs) 0 0 :=
        presOutside2_trans (by rw [← hfa4]; exact ha5.pres (by decide)) (by rw [← hfa4, ← ha5.fp]; exact ha6.pres (by decide))
      have ha60 : a6.reg 0 = v >>> 1 := by rw [ha6.regSelf]; simp [RAMBinOp.eval, ha5.regNe 0 (by decide), ha5.regNe 6 (by decide), ha40, ha46]
      have ha63 : a6.reg 3 = p + 2 := by rw [ha6.regNe 3 (by decide), ha5.regSelf]; simp [RAMBinOp.eval, ha43, ha46]
      have hDrop6 : (BitCodec.encode val0).drop (p + 2 - pos0) = BitCodec.encode (v >>> 1) := by
        rw [encNat_sub_add2 hle, ← List.drop_drop, hDrop, hStep]; rfl
      refine ⟨⟨by rw [ha6.fp, ha5.fp, hfa4], by rw [ha6.cs, ha5.cs, hcs4, ha3.cs, ha2.cs, hcs1, hB.cs, hcs],
        by rw [ha63]; exact encNat_pos_le_add2 hle,
        by rw [ha63, ha60]; exact hDrop6,
        by rw [ha60]; exact Nat.lt_trans hVlt hVF,
        by rw [ha6.regNe 2 (by decide), ha5.regNe 2 (by decide), hRg4 2 (by decide) (by decide) (by decide) (by decide), ha3.regNe 2 (by decide), ha2.regNe 2 (by decide), ha12],
        by rw [ha6.regNe 4 (by decide), ha5.regNe 4 (by decide), hRg4 4 (by decide) (by decide) (by decide) (by decide), ha3.regNe 4 (by decide), ha2.regNe 4 (by decide), ha14],
        by rw [ha6.regNe 5 (by decide), ha5.regNe 5 (by decide), hRg4 5 (by decide) (by decide) (by decide) (by decide), ha3.regNe 5 (by decide), ha2.regNe 5 (by decide), ha15],
        by rw [ha6.regNe 6 (by decide), ha5.regNe 6 (by decide), ha46],
        presOutside2_trans hPr <| presOutside2_trans (by rw [← hfpB, ← hB.mem]; exact hPr1) <|
          presOutside2_trans (presOutside2_empty_right hPr23) <| presOutside2_trans (by rw [← hfa3]; exact hPr4) (presOutside2_empty_right hPr56),
        pres_bufFits hPr56 hDisj hF4, by rw [ha63]; exact pres_bufZero hPr56 hDisj hZ4,
        fun k hk => by
          have hkMin : k < min (p + 2 - pos0) (BitCodec.encode val0).length := by rwa [ha63, List.length_take] at hk
          have hk' : k < p + 2 - pos0 := Nat.lt_of_lt_of_le hkMin (Nat.min_le_left _ _)
          have hkLen : k < (BitCodec.encode val0).length := Nat.lt_of_lt_of_le hkMin (Nat.min_le_right _ _)
          have hDiv : (pos0 + k) / w < nWords := rt_div_add_lt hkLen hPosLe
          rw [memBit, pres_buf_eq hPr56 hDisj hDiv]; change memBit w a4.mem buf (pos0 + k) = _; rw [List.getElem_take]
          by_cases hkp : k < p - pos0
          · rw [hOld4 _ (encNat_posk_lt_p1 hle hkp), memBit, pres_buf_eq hPr23 hDisj hDiv]; change memBit w a1.mem buf (pos0 + k) = _
            rw [hOld1 _ (encNat_posk_lt_p hle hkp), hB.mem]; have hS := hSl k (by rw [List.length_take]; exact encNat_k_lt_min_p hle hp2 hkp); simpa [List.getElem_take] using hS
          · have hGet : (BitCodec.encode val0)[k]'hkLen = ((BitCodec.encode val0).drop (p - pos0))[k - (p - pos0)]'(by rw [hDrop, hStep]; exact encNat_sub_lt_v2 hle hk' hkp) := by rw [List.getElem_drop]; congr 1; exact (encNat_add_sub_eq hkp).symm
            rw [hGet]; simp only [hDrop, hStep]
            by_cases hk0 : k = p - pos0
            · have hIdx : pos0 + k = p := encNat_idx_p hle hk0
              rw [hIdx, hOld4 p (Nat.lt_succ_self p), memBit, pres_buf_eq hPr23 hDisj (by rwa [← hIdx])]; change memBit w a1.mem buf p = _
              rw [hB1]; simp [hk0]
            · have hIdx : pos0 + k = p + 1 := encNat_idx_p1 hle hk' hkp hk0
              have hd1 : k - (p - pos0) = 1 := encNat_diff_1 hle hk' hkp hk0
              rw [hIdx, hB4]; simp only [hd1, List.getElem_cons_succ, List.getElem_cons_zero]; split_ifs with hm <;> simp [hm],
        fun k hk => by
          have hDiv : k / w < nWords := rt_div_lt_of_lt hk hPosLe
          rw [memBit, pres_buf_eq hPr56 hDisj hDiv]; change memBit w a4.mem buf k = _
          rw [hOld4 k (Nat.lt_of_lt_of_le hk (Nat.le_trans hle (Nat.le_succ p))), memBit, pres_buf_eq hPr23 hDisj hDiv]; change memBit w a1.mem buf k = _
          rw [hOld1 k (Nat.lt_of_lt_of_le hk hle), hB.mem]; exact hOld k hk⟩,
        by rw [ha60]; exact hVlt,
        by rw [ha60, hLenStep]; exact encNat_step_bound,
        Nat.le_refl _, fun _ hp => hp⟩)
    hInv0 hFn hPC) (by rw [hV.1]) (Nat.le_refl _) (fun _ h => h)

/-- Verified spec for `rtEncNatBody`: encodes `val : Nat` via `BitCodec.encode val`. -/
def rtEncNatSpec {w fba csc : Nat} {prog : VMProg} {rt : WireRTIds}
    (hLoad : prog[rt.encNatId]? = some (compileFunc (rtEncNatBody w))) (hw : 64 ≤ w)
    (val buf pos nWords : Nat) : SafePureFnSpec w fba csc prog rt.encNatId :=
  mkRtFnSpec hLoad (stepB := fun _ => 11 * (BitCodec.encode val).length + 7) (heapB := fun _ => 0)
    (Pre := fun st0 =>
      Fits w (fba + st0.fp + rtMaxRegs) ∧ 3 * st0.callStack.length ≤ csc ∧
      Fits w (fba + (buf + nWords)) ∧ (buf + nWords ≤ st0.fp ∨ st0.fp + rtMaxRegs ≤ buf) ∧
      st0.reg 0 = val ∧ st0.reg 1 = buf ∧ st0.reg 2 = pos ∧ Fits w val ∧
      Fits w (pos + (BitCodec.encode val).length) ∧ pos + (BitCodec.encode val).length ≤ nWords * w ∧
      BufFits w st0.mem buf nWords ∧ BufZeroTail w st0.mem buf pos nWords)
    (Post := fun st0 mem1 hp1 =>
      hp1 = st0.hp ∧ mem1 (st0.fp + 0) = pos + (BitCodec.encode val).length ∧
      PresOutside2 st0.mem mem1 st0.fp (st0.fp + rtMaxRegs) buf (buf + nWords) ∧
      BufFits w mem1 buf nWords ∧ BufZeroTail w mem1 buf (pos + (BitCodec.encode val).length) nWords ∧
      BufSliceEq w mem1 buf pos (BitCodec.encode val) ∧ ∀ k < pos, memBit w mem1 buf k = memBit w st0.mem buf k)
    (fun hC st0 h_pat_ hFn hPC => by
      rcases h_pat_ with ⟨hFr, hCS, hBufFit, hDisj, h0, h1', h2', hValF, hPosF, hPosLe, hFits, hZero⟩
      refine s_mov (k2 := 11 * (BitCodec.encode val).length + 6) (h2 := 0) hC hFn hPC hFr hCS (by decide) (by decide) fun s1 h1 hFr hCS hC => ?_
      refine s_mov (k2 := 11 * (BitCodec.encode val).length + 5) (h2 := 0) hC h1.fn h1.pc hFr hCS (by decide) (by decide) fun s2 h2 hFr hCS hC => ?_
      refine s_const (k2 := 11 * (BitCodec.encode val).length + 4) (h2 := 0) hC h2.fn h2.pc hFr hCS (by decide) (fit15 hw 0) fun s3 h3 hFr hCS hC => ?_
      refine s_const (k2 := 11 * (BitCodec.encode val).length + 3) (h2 := 0) hC h3.fn h3.pc hFr hCS (by decide) Nat.lt_two_pow_self fun s4 h4 hFr hCS hC => ?_
      refine s_const (k2 := 11 * (BitCodec.encode val).length + 2) (h2 := 0) hC h4.fn h4.pc hFr hCS (by decide) (fit15 hw 1) fun s5 h5 hFr hCS hC => ?_
      have hfp5 : s5.fp = st0.fp := by rw [h5.fp, h4.fp, h3.fp, h2.fp, h1.fp]
      have hhp5 : s5.hp = st0.hp := by rw [h5.hp, h4.hp, h3.hp, h2.hp, h1.hp]
      have hPr5 : PresOutside2 st0.mem s5.mem st0.fp (st0.fp + rtMaxRegs) 0 0 :=
        presOutside2_trans (h1.pres (by decide)) <| presOutside2_trans (by rw [← h1.fp]; exact h2.pres (by decide)) <|
        presOutside2_trans (by rw [← h1.fp, ← h2.fp]; exact h3.pres (by decide)) <|
        presOutside2_trans (by rw [← h1.fp, ← h2.fp, ← h3.fp]; exact h4.pres (by decide))
          (by rw [← h1.fp, ← h2.fp, ← h3.fp, ← h4.fp]; exact h5.pres (by decide))
      have hs5V : s5.reg 0 = val ∧ s5.reg 2 = buf ∧ s5.reg 3 = pos ∧ s5.reg 4 = 0 ∧ s5.reg 5 = w ∧ s5.reg 6 = 1 :=
        ⟨by rw [h5.regNe 0 (by decide), h4.regNe 0 (by decide), h3.regNe 0 (by decide), h2.regNe 0 (by decide), h1.regNe 0 (by decide), h0],
         by rw [h5.regNe 2 (by decide), h4.regNe 2 (by decide), h3.regNe 2 (by decide), h2.regSelf, h1.regNe 1 (by decide), h1'],
         by rw [h5.regNe 3 (by decide), h4.regNe 3 (by decide), h3.regNe 3 (by decide), h2.regNe 3 (by decide), h1.regSelf, h2'],
         by rw [h5.regNe 4 (by decide), h4.regNe 4 (by decide), h3.regSelf], by rw [h5.regNe 5 (by decide), h4.regSelf], h5.regSelf⟩
      refine s_seq (k1 := 11 * (BitCodec.encode val).length) (h1 := 0) (k2 := 2) (h2 := 0) hC hFr hCS
        (fun hCW => exec_rtEncNatLoop hCW h5.fn h5.pc hw hCS hFr hBufFit (by rw [hfp5]; exact hDisj) hs5V hValF hPosF hPosLe
          (pres_bufFits hPr5 hDisj hFits) (pres_bufZero hPr5 hDisj hZero))
        fun s6 h_pat_ hFn6 hPC6 hfp6 _ hhp6a hhp6b _ _ _ hFr6 hCS6 hC6 => ?_
      rcases h_pat_ with ⟨hPr6, h63, hF6, hZ6, hSl6, hOld6⟩
      refine s_const (k2 := 1) (h2 := 0) hC6 hFn6 hPC6 hFr6 hCS6 (by decide) (fit15 hw 2) fun s7 h7 hFr7 hCS7 hC7 => ?_
      refine e_bin hC7 h7.fn h7.pc hFr7 hCS7 (by decide) (by decide) (by decide)
        (by simp only [RAMBinOp.eval, h7.regNe 3 (by decide), h7.regSelf, h63]; exact hPosF) fun s8 h8 => ?_
      have hPr78 : PresOutside2 s6.mem s8.mem st0.fp (st0.fp + rtMaxRegs) 0 0 :=
        presOutside2_trans (by rw [← hfp5, ← hfp6]; exact h7.pres (by decide)) (by rw [← hfp5, ← hfp6, ← h7.fp]; exact h8.pres (by decide))
      refine ⟨by rw [h8.hp, h7.hp]; exact (hp_eq_of_sub_zero hhp6a hhp6b).trans hhp5,
        by have hr := h8.regSelf; rw [RAMBinOp.eval, h7.regNe 3 (by decide), h7.regSelf, h63] at hr; simp only [VMState.reg, h8.fp, h7.fp, hfp6, hfp5] at hr; exact hr,
        presOutside2_trans (presOutside2_empty_right hPr5) <| presOutside2_trans (by rw [← hfp5]; exact hPr6) (presOutside2_empty_right hPr78),
        pres_bufFits hPr78 hDisj hF6, pres_bufZero hPr78 hDisj hZ6, pres_bufSlice hPr78 hDisj hPosLe hSl6,
        fun k hk => by
          have hDiv : k / w < nWords := Nat.div_lt_of_lt_mul (by rw [Nat.mul_comm]; exact Nat.lt_of_lt_of_le (Nat.lt_of_lt_of_le hk (Nat.le_add_right _ _)) hPosLe)
          rw [memBit, pres_buf_eq hPr78 hDisj hDiv]; change memBit w s6.mem buf k = _; rw [hOld6 k hk, memBit, pres_buf_eq hPr5 hDisj hDiv]; rfl⟩)
    (fun _ h => ⟨fit_fp h.1, h.2.1⟩)

private inductive DecNatTailPost (w acc k : Nat) (b0 b1 : Bool) (st0 st1 : VMState) : Prop where
  | mk
    (pres : PresOutside2 st0.mem st1.mem st0.fp (st0.fp + rtMaxRegs) 0 0)
    (reg : ∀ r, r ≠ 8 → r ≠ 10 → r ≠ 12 → r ≠ 13 → r ≠ 14 → st1.reg r = st0.reg r)
    (res : if b0 = false then st1.reg 13 = 1 ∧ st1.reg 14 = (if b1 = false then 1 else 0) ∧ st1.reg 8 = acc ∧ st1.reg 12 = k
      else if k < w then st1.reg 13 = 0 ∧ st1.reg 14 = 0 ∧ st1.reg 8 = (acc ||| ((if b1 then 1 else 0) <<< k)) ∧ st1.reg 12 = k + 1
      else st1.reg 13 = (if b1 then 1 else 0) ∧ st1.reg 14 = 0 ∧ st1.reg 8 = acc ∧ st1.reg 12 = k)

private theorem DecNatTailPost.of_mk_pc {w acc k pc' s' : Nat} {b0 b1 : Bool} {st0 st1 : VMState}
    (h : DecNatTailPost w acc k b0 b1 st0 st1) :
    DecNatTailPost w acc k b0 b1 st0 { st1 with pc := pc', steps := s' } := by
  rcases h with ⟨a, b, c⟩; exact ⟨a, b, c⟩

private theorem exec_rtDecNatTail {w fba csc : Nat} {prog : VMProg} {fnId basePC : Nat}
    {acc k : Nat} {b0 b1 : Bool} {st0 : VMState}
    (hC : CodeAt prog fnId basePC (compileStmt basePC (.iteEq 15 4 (.iteEq 9 4 (.const 14 1) .skip ;; .const 13 1) (.iteLt 12 5 (.bin .shiftLeft 10 9 12 ;; .bin .or 8 8 10 ;; .bin .add 12 12 6) (.iteEq 9 4 .skip (.const 13 1))))))
    (hFn : st0.curFn = fnId) (hPC : st0.pc = basePC) (hw : 64 ≤ w)
    (hCS : 3 * st0.callStack.length ≤ csc) (hFr : Fits w (fba + st0.fp + rtMaxRegs))
    (hV : st0.reg 15 = (if b0 then 1 else 0) ∧ st0.reg 9 = (if b1 then 1 else 0) ∧ st0.reg 4 = 0 ∧ st0.reg 5 = w ∧ st0.reg 6 = 1 ∧ st0.reg 8 = acc ∧ st0.reg 12 = k ∧ st0.reg 13 = 0 ∧ st0.reg 14 = 0)
    (hAccLt : acc < 2 ^ k) :
    ExecAt w fba csc prog fnId basePC
      (.iteEq 15 4 (.iteEq 9 4 (.const 14 1) .skip ;; .const 13 1) (.iteLt 12 5 (.bin .shiftLeft 10 9 12 ;; .bin .or 8 8 10 ;; .bin .add 12 12 6) (.iteEq 9 4 .skip (.const 13 1))))
      st0 7 0 (DecNatTailPost w acc k b0 b1 st0) := by
  obtain ⟨h15, h9, h4, h5, h6, h8, h12, h13, h14⟩ := hV
  refine exec_weaken (s_iteEq (maxR := rtMaxRegs) (kT := 4) (hT := 0) (kE := 5) (hE := 0)
    hC hFn hPC hFr hCS (by decide) (by decide) (fun _ _ _ h => h.of_mk_pc)
    (fun hb0z stT hBT hFrT hCST hCT => by
      have hb0f : b0 = false := by cases b0 <;> simp [h15, h4] at hb0z ⊢
      let Mid : VMState → Prop := fun s1 =>
        PresOutside2 st0.mem s1.mem st0.fp (st0.fp + rtMaxRegs) 0 0 ∧
        (∀ r, r ≠ 14 → s1.reg r = st0.reg r) ∧ s1.reg 14 = if b1 = false then 1 else 0
      refine s_seq (Mid := Mid) (k1 := 3) (h1 := 0) (k2 := 1) (h2 := 0) hCT hFrT hCST
        (fun hCI => exec_weaken (s_iteEq (maxR := rtMaxRegs) (kT := 1) (hT := 0) (kE := 0) (hE := 0)
          hCI hBT.fn rfl hFrT hCST (by decide) (by decide) (fun _ _ _ h => h)
          (fun hb1z stT1 hBT1 hFrT1 hCST1 hCT1 => by
            have hb1f : b1 = false := by rw [hBT.reg, hBT.reg] at hb1z; cases b1 <;> simp [h9, h4] at hb1z ⊢
            exact e_const hCT1 hBT1.fn rfl hFrT1 hCST1 (by decide) (fit15 hw 1) fun s1 h1 =>
              ⟨by rw [← hBT.fp, ← hBT.mem, ← hBT1.fp, ← hBT1.mem]; exact h1.pres (by decide),
               fun r hr => (h1.regNe r hr).trans ((hBT1.reg r).trans (hBT.reg r)), by rw [h1.regSelf, hb1f]; rfl⟩)
          (fun hb1nz stE1 hBE1 _ _ _ => by
            have hb1t : b1 = true := by rw [hBT.reg, hBT.reg] at hb1nz; cases b1 <;> simp [h9, h4] at hb1nz ⊢
            exact exec_skip hBE1.fn rfl ⟨by rw [hBE1.mem, hBT.mem]; exact presOutside2_refl _ _ _ _ _,
              fun r _ => (hBE1.reg r).trans (hBT.reg r), by rw [hBE1.reg, hBT.reg, h14, hb1t]; rfl⟩))
          (by split_ifs <;> decide) (by split_ifs <;> decide) (fun _ h => h))
        fun s1 h_pat_ hFn1 hPC1 hfp1 _ _ _ _ _ _ hFr1 hCS1 hC1 => by
          rcases h_pat_ with ⟨hPr1, hRg1, h114⟩
          exact e_const hC1 hFn1 hPC1 hFr1 hCS1 (by decide) (fit15 hw 1) fun s2 h2 =>
            ⟨presOutside2_trans hPr1 (by rw [← hBT.fp, ← hfp1]; exact h2.pres (by decide)),
             fun r _ _ _ h13' h14' => (h2.regNe r h13').trans (hRg1 r h14'),
             by simp only [hb0f, ↓reduceIte]; exact ⟨h2.regSelf, (h2.regNe 14 (by decide)).trans h114,
               ((h2.regNe 8 (by decide)).trans (hRg1 8 (by decide))).trans h8,
               ((h2.regNe 12 (by decide)).trans (hRg1 12 (by decide))).trans h12⟩⟩)
    (fun hb0nz stE hBE hFrE hCSE hCE => by
      have hb0t : b0 = true := by cases b0 <;> simp [h15, h4] at hb0nz ⊢
      refine exec_weaken (s_iteLt (maxR := rtMaxRegs) (kT := 3) (hT := 0) (kE := 3) (hE := 0)
        hCE hBE.fn rfl hFrE hCSE (by decide) (by decide) (fun _ _ _ h => h.of_mk_pc)
        (fun hklt stT1 hBT1 hFrT1 hCST1 hCT1 => by
          have hklt' : k < w := by rw [hBE.reg, hBE.reg] at hklt; rwa [h12, h5] at hklt
          have hShlF : Fits w ((if b1 then 1 else 0) <<< k) := shiftLeft_bit_lt_two_pow (by split_ifs <;> decide) hklt'
          have hOrLt : (acc ||| ((if b1 then 1 else 0) <<< k)) < 2 ^ (k + 1) := by
            rw [WireCodec.or_shiftLeft_bit_eq_add hAccLt (by split_ifs <;> decide), Nat.pow_succ, Nat.mul_two]
            split_ifs
            · rw [Nat.one_mul]; exact Nat.add_lt_add_right hAccLt _
            · rw [Nat.zero_mul, Nat.add_zero]; exact Nat.lt_of_lt_of_le hAccLt (Nat.le_add_right _ _)
          have hOrF : Fits w (acc ||| ((if b1 then 1 else 0) <<< k)) := Nat.lt_of_lt_of_le hOrLt (Nat.pow_le_pow_right (by decide) hklt')
          have hReg1 : ∀ r, stT1.reg r = st0.reg r := fun r => (hBT1.reg r).trans (hBE.reg r)
          refine s_bin (k2 := 2) (h2 := 0) hCT1 hBT1.fn rfl hFrT1 hCST1 (by decide) (by decide) (by decide)
            (by rw [RAMBinOp.eval, hReg1, hReg1, h9, h12]; exact hShlF) fun s1 h1 hFr1 hCS1 hC1 => ?_
          have hs110 : s1.reg 10 = (if b1 then 1 else 0) <<< k := by rw [h1.regSelf, RAMBinOp.eval, hReg1, hReg1, h9, h12]
          refine s_bin (k2 := 1) (h2 := 0) hC1 h1.fn h1.pc hFr1 hCS1 (by decide) (by decide) (by decide)
            (by rw [RAMBinOp.eval, (h1.regNe 8 (by decide)).trans ((hReg1 8).trans h8), hs110]; exact hOrF) fun s2 h2 hFr2 hCS2 hC2 => ?_
          have hs212 : s2.reg 12 = k := (h2.regNe 12 (by decide)).trans ((h1.regNe 12 (by decide)).trans ((hReg1 12).trans h12))
          have hs26 : s2.reg 6 = 1 := (h2.regNe 6 (by decide)).trans ((h1.regNe 6 (by decide)).trans ((hReg1 6).trans h6))
          refine e_bin hC2 h2.fn h2.pc hFr2 hCS2 (by decide) (by decide) (by decide)
            (by rw [RAMBinOp.eval, hs212, hs26]; exact Nat.lt_of_le_of_lt hklt' Nat.lt_two_pow_self) fun s3 h3 =>
            ⟨presOutside2_trans (by rw [← hBE.fp, ← hBE.mem, ← hBT1.fp, ← hBT1.mem]; exact h1.pres (by decide)) <|
              presOutside2_trans (by rw [← hBE.fp, ← hBT1.fp, ← h1.fp]; exact h2.pres (by decide)) (by rw [← hBE.fp, ← hBT1.fp, ← h1.fp, ← h2.fp]; exact h3.pres (by decide)),
             fun r hr8 hr10 hr12 _ _ => (h3.regNe r hr12).trans <| (h2.regNe r hr8).trans ((h1.regNe r hr10).trans (hReg1 r)),
             by simp only [hb0t, Bool.true_eq_false, ↓reduceIte, hklt']
                exact ⟨((h3.regNe 13 (by decide)).trans <| (h2.regNe 13 (by decide)).trans ((h1.regNe 13 (by decide)).trans (hReg1 13))).trans h13,
                  ((h3.regNe 14 (by decide)).trans <| (h2.regNe 14 (by decide)).trans ((h1.regNe 14 (by decide)).trans (hReg1 14))).trans h14,
                  (h3.regNe 8 (by decide)).trans <| by rw [h2.regSelf, RAMBinOp.eval, (h1.regNe 8 (by decide)).trans ((hReg1 8).trans h8), hs110],
                  by rw [h3.regSelf, RAMBinOp.eval, hs212, hs26]⟩⟩)
        (fun hkge stE1 hBE1 hFrE1 hCSE1 hCE1 => by
          have hkw : ¬ k < w := by rw [hBE.reg, hBE.reg] at hkge; rwa [h12, h5] at hkge
          have hReg1 : ∀ r, stE1.reg r = st0.reg r := fun r => (hBE1.reg r).trans (hBE.reg r)
          exact exec_weaken (s_iteEq (maxR := rtMaxRegs) (kT := 0) (hT := 0) (kE := 1) (hE := 0)
            hCE1 hBE1.fn rfl hFrE1 hCSE1 (by decide) (by decide) (fun _ _ _ h => h.of_mk_pc)
            (fun hb1z stT2 hBT2 _ _ _ => by
              have hb1f : b1 = false := by rw [hReg1, hReg1] at hb1z; cases b1 <;> simp [h9, h4] at hb1z ⊢
              exact exec_skip hBT2.fn rfl ⟨by rw [hBT2.mem, hBE1.mem, hBE.mem]; exact presOutside2_refl _ _ _ _ _,
                fun r _ _ _ _ _ => (hBT2.reg r).trans (hReg1 r),
                by simp only [hb0t, Bool.true_eq_false, ↓reduceIte, hkw, hb1f]
                   exact ⟨(hBT2.reg 13).trans ((hReg1 13).trans h13), (hBT2.reg 14).trans ((hReg1 14).trans h14),
                     (hBT2.reg 8).trans ((hReg1 8).trans h8), (hBT2.reg 12).trans ((hReg1 12).trans h12)⟩⟩)
            (fun hb1nz stE2 hBE2 hFrE2 hCSE2 hCE2 => by
              have hb1t : b1 = true := by rw [hReg1, hReg1] at hb1nz; cases b1 <;> simp [h9, h4] at hb1nz ⊢
              exact e_const hCE2 hBE2.fn rfl hFrE2 hCSE2 (by decide) (fit15 hw 1) fun s1 h1 =>
                ⟨by rw [← hBE.fp, ← hBE.mem, ← hBE1.fp, ← hBE1.mem, ← hBE2.fp, ← hBE2.mem]; exact h1.pres (by decide),
                 fun r _ _ _ h13' _ => (h1.regNe r h13').trans ((hBE2.reg r).trans (hReg1 r)),
                 by simp only [hb0t, Bool.true_eq_false, ↓reduceIte, hkw, hb1t]
                    exact ⟨h1.regSelf, (h1.regNe 14 (by decide)).trans ((hBE2.reg 14).trans ((hReg1 14).trans h14)),
                      (h1.regNe 8 (by decide)).trans ((hBE2.reg 8).trans ((hReg1 8).trans h8)),
                      (h1.regNe 12 (by decide)).trans ((hBE2.reg 12).trans ((hReg1 12).trans h12))⟩⟩))
            (by split_ifs <;> decide) (by split_ifs <;> decide) (fun _ h => h)))
        (by split_ifs <;> decide) (by split_ifs <;> decide) (fun _ h => h)))
    (by split_ifs <;> decide) (by split_ifs <;> decide) (fun _ h => h)

private theorem exec_map {w fba csc : Nat} {prog : VMProg} {fnId basePC : Nat} {s : Stmt}
    {st0 : VMState} {k1 h1 k2 h2 : Nat} {P Q : VMState → Prop}
    (h : ExecAt w fba csc prog fnId basePC s st0 k1 h1 P) (hk : k1 ≤ k2) (hh : h1 ≤ h2)
    (hPQ : ∀ st1, P st1 → st1.fp = st0.fp → st1.callStack = st0.callStack → Q st1) :
    ExecAt w fba csc prog fnId basePC s st0 k2 h2 Q := by
  obtain ⟨k, st1, hps, hks, hhs, hfn, hpc, hfp, hcs, hp⟩ := h
  exact ⟨k, st1, hps, Nat.le_trans hks hk, Nat.le_trans hhs hh, hfn, hpc, hfp, hcs, hPQ st1 hp hfp hcs⟩

private theorem le_25_14 (r : Nat) : 25 + 2 + (14 * r + 8) ≤ 14 * (r + 2) + 8 := by
  rw [Nat.mul_add, Nat.add_comm (25 + 2), Nat.add_assoc (14 * r), Nat.add_comm 8 (25 + 2), ← Nat.add_assoc]
  exact Nat.add_le_add_right (Nat.add_le_add_left (by decide : 25 + 2 ≤ 14 * 2) (14 * r)) 8

private theorem decNat_reg13_zero {r : Nat} (hle : r ≤ 1) (hne : r ≠ 1) : r = 0 :=
  Nat.eq_zero_of_le_zero (Nat.le_of_lt_succ (Nat.lt_of_le_of_ne hle hne))
private theorem decNat_lt2_contra {l pos n : Nat} (h1 : l - pos < 2) (h2 : l - pos = n + 2) : False :=
  absurd (h2 ▸ h1) (Nat.not_lt.mpr (Nat.le_add_left 2 n))
private theorem decNat_pos2_le {pos len : Nat} (hp : pos ≤ len) (hge : ¬ len - pos < 2) : pos + 2 ≤ len :=
  Nat.add_comm pos 2 ▸ Nat.add_le_of_le_sub hp (Nat.le_of_not_lt hge)
private theorem decNat_pos_lt {pos len : Nat} (h : pos + 2 ≤ len) : pos < len :=
  Nat.lt_of_lt_of_le (Nat.lt_succ_of_lt (Nat.lt_succ_self pos)) h
private theorem decNat_pos1_lt {pos len : Nat} (h : pos + 2 ≤ len) : pos + 1 < len :=
  Nat.lt_of_lt_of_le (Nat.lt_succ_self (pos + 1)) h
private theorem rt_div_lt_all {k al nw w : Nat} (hk : k < al) (h : al ≤ nw * w) : k / w < nw :=
  Nat.div_lt_of_lt_mul (by rw [Nat.mul_comm]; exact Nat.lt_of_lt_of_le hk h)
private theorem decNat_sub_sub {a b : Nat} (h : a ≤ b) : a = b - (b - a) := (Nat.sub_sub_self h).symm
private theorem decNat_step_term {r : Nat} (h : 2 ≤ r) : 25 + 2 + 1 ≤ 14 * r + 8 :=
  Nat.le_trans (by decide : 25 + 2 + 1 ≤ 14 * 2 + 8) (Nat.add_le_add_right (Nat.mul_le_mul_left 14 h) 8)
private theorem decNat_or_lt {acc k : Nat} {b : Bool} (h : acc < 2 ^ k) :
    (acc ||| ((if b then 1 else 0) <<< k)) < 2 ^ (k + 1) := by
  rw [WireCodec.or_shiftLeft_bit_eq_add h (by split_ifs <;> decide), Nat.pow_succ, Nat.mul_two]
  split_ifs
  · rw [Nat.one_mul]; exact Nat.add_lt_add_right h _
  · rw [Nat.zero_mul, Nat.add_zero]; exact Nat.lt_of_lt_of_le h (Nat.le_add_right _ _)
private theorem decNat_meas_lt {pos len : Nat} (h : pos + 2 ≤ len) : len - (pos + 2) + 1 < len - pos + 1 :=
  Nat.add_lt_add_right (Nat.sub_lt_sub_left (Nat.lt_of_lt_of_le (Nat.lt_succ_of_lt (Nat.lt_succ_self pos)) h) (Nat.lt_succ_of_lt (Nat.lt_succ_self pos))) 1

private inductive DecNatInv (w buf pos0 : Nat) (allBits : List Bool) (st0 st : VMState) : Prop where
  | mk
    (fp : st.fp = st0.fp)
    (cs : st.callStack = st0.callStack)
    (r13le : st.reg 13 ≤ 1)
    (r2le : st.reg 2 ≤ allBits.length)
    (r12le : st.reg 12 ≤ w)
    (r8lt : st.reg 8 < 2 ^ st.reg 12)
    (r1 : st.reg 1 = buf)
    (r3 : st.reg 3 = allBits.length)
    (r4 : st.reg 4 = 0)
    (r5 : st.reg 5 = w)
    (r6 : st.reg 6 = 1)
    (r7 : st.reg 7 = 2)
    (pres : PresOutside2 st0.mem st.mem st0.fp (st0.fp + rtMaxRegs) 0 0)
    (cond : if st.reg 13 = 0 then st.reg 14 = 0 ∧ decNatLoop w (st.reg 8) (st.reg 12) (allBits.drop (st.reg 2)) = decNatLoop w 0 0 (allBits.drop pos0)
      else match decNatLoop w 0 0 (allBits.drop pos0) with
        | some (n, rest) => st.reg 14 = 1 ∧ st.reg 8 = n ∧ st.reg 2 = allBits.length - rest.length ∧ Fits w n
        | none => st.reg 14 = 0)

private theorem DecNatInv.iff_mk_pc {w buf pos0 pc' s' : Nat} {allBits : List Bool} {st0 st : VMState} :
    DecNatInv w buf pos0 allBits st0 { st with pc := pc', steps := s' } ↔ DecNatInv w buf pos0 allBits st0 st :=
  ⟨fun h => by rcases h with ⟨a,b,c,d,e,f,g,i,j,k,l,m,n,o⟩; exact ⟨a,b,c,d,e,f,g,i,j,k,l,m,n,o⟩,
   fun h => by rcases h with ⟨a,b,c,d,e,f,g,i,j,k,l,m,n,o⟩; exact ⟨a,b,c,d,e,f,g,i,j,k,l,m,n,o⟩⟩

private inductive DecNatPost (w pos0 : Nat) (allBits : List Bool) (st0 st1 : VMState) : Prop where
  | mk
    (pres : PresOutside2 st0.mem st1.mem st0.fp (st0.fp + rtMaxRegs) 0 0)
    (res : match decNatLoop w 0 0 (allBits.drop pos0) with
      | some (n, rest) => st1.reg 14 = 1 ∧ st1.reg 8 = n ∧ st1.reg 2 = allBits.length - rest.length ∧ Fits w n
      | none => st1.reg 14 = 0)

private theorem DecNatPost.of_mk_pc {w pos0 pc' s' : Nat} {allBits : List Bool} {st0 st1 : VMState}
    (h : DecNatPost w pos0 allBits st0 st1) : DecNatPost w pos0 allBits st0 { st1 with pc := pc', steps := s' } := by
  rcases h with ⟨a, b⟩; exact ⟨a, b⟩

private theorem exec_rtDecNatLoop {w fba csc : Nat} {prog : VMProg} {fnId basePC : Nat}
    {buf pos0 nWords : Nat} {allBits : List Bool} {st0 : VMState}
    (hC : CodeAt prog fnId basePC (compileStmt basePC (.whileNeq 13 6 (.bin .sub 15 3 2 ;; .iteLt 15 7 (.const 13 1) (readBitCore ;; .mov 15 9 ;; .bin .add 2 2 6 ;; readBitCore ;; .bin .add 2 2 6 ;; .iteEq 15 4 (.iteEq 9 4 (.const 14 1) .skip ;; .const 13 1) (.iteLt 12 5 (.bin .shiftLeft 10 9 12 ;; .bin .or 8 8 10 ;; .bin .add 12 12 6) (.iteEq 9 4 .skip (.const 13 1))))))))
    (hFn : st0.curFn = fnId) (hPC : st0.pc = basePC) (hw : 64 ≤ w)
    (hCS : 3 * st0.callStack.length ≤ csc) (hFr : Fits w (fba + st0.fp + rtMaxRegs))
    (hBufFit : Fits w (fba + (buf + nWords))) (hDisj : buf + nWords ≤ st0.fp ∨ st0.fp + rtMaxRegs ≤ buf)
    (hV : st0.reg 1 = buf ∧ st0.reg 2 = pos0 ∧ st0.reg 3 = allBits.length ∧ st0.reg 4 = 0 ∧ st0.reg 5 = w ∧ st0.reg 6 = 1 ∧ st0.reg 7 = 2 ∧ st0.reg 8 = 0 ∧ st0.reg 12 = 0 ∧ st0.reg 13 = 0 ∧ st0.reg 14 = 0)
    (hPosLe : pos0 ≤ allBits.length) (hAllLen : allBits.length ≤ nWords * w) (hEndFit : Fits w allBits.length)
    (hFits : BufFits w st0.mem buf nWords) (hSlice : BufSliceEq w st0.mem buf 0 allBits) :
    ExecAt w fba csc prog fnId basePC
      (.whileNeq 13 6 (.bin .sub 15 3 2 ;; .iteLt 15 7 (.const 13 1) (readBitCore ;; .mov 15 9 ;; .bin .add 2 2 6 ;; readBitCore ;; .bin .add 2 2 6 ;; .iteEq 15 4 (.iteEq 9 4 (.const 14 1) .skip ;; .const 13 1) (.iteLt 12 5 (.bin .shiftLeft 10 9 12 ;; .bin .or 8 8 10 ;; .bin .add 12 12 6) (.iteEq 9 4 .skip (.const 13 1))))))
      st0 (14 * decNatRem w 0 0 (allBits.drop pos0) + 8) 0 (DecNatPost w pos0 allBits st0) := by
  have hInv0 : DecNatInv w buf pos0 allBits st0 st0 := ⟨rfl, rfl, by rw [hV.2.2.2.2.2.2.2.2.2.1]; decide, by rw [hV.2.1]; exact hPosLe, by rw [hV.2.2.2.2.2.2.2.2.1]; exact Nat.zero_le _,
    by rw [hV.2.2.2.2.2.2.2.1, hV.2.2.2.2.2.2.2.2.1]; decide, hV.1, hV.2.2.1, hV.2.2.2.1, hV.2.2.2.2.1,
    hV.2.2.2.2.2.1, hV.2.2.2.2.2.2.1, presOutside2_refl _ _ _ _ _,
    by simp only [hV.2.2.2.2.2.2.2.2.2.1, ↓reduceIte, hV.2.2.2.2.2.2.2.2.2.2, hV.2.2.2.2.2.2.2.1, hV.2.2.2.2.2.2.2.2.1, hV.2.1]; exact ⟨trivial, trivial⟩⟩
  let varF : VMState → Nat := fun st => if st.reg 13 = 1 then 0 else (allBits.length - st.reg 2) + 1
  let stepF : VMState → Nat := fun st => if st.reg 13 = 1 then 1 else 14 * decNatRem w (st.reg 8) (st.reg 12) (allBits.drop (st.reg 2)) + 8
  refine exec_weaken (s_whileNeq_b (DecNatInv w buf pos0 allBits st0) varF stepF (fun _ => 0) (fun _ st1 => DecNatPost w pos0 allBits st0 st1)
    (fun _ _ _ => DecNatInv.iff_mk_pc) (fun _ _ _ => rfl) (fun _ _ _ => rfl) (fun _ _ _ => rfl) (fun _ _ _ _ => Iff.rfl) (fun _ _ _ _ h => h.of_mk_pc) hC
    (fun st hI => by obtain ⟨hfp, hcs, _⟩ := hI; exact ⟨by rw [hfp]; exact fit_fp hFr, by rw [hcs]; exact hCS, by rw [hfp]; exact fit_r hFr 13, by rw [hfp]; exact fit_r hFr 6⟩)
    (fun st hI heq => by
      obtain ⟨_, _, _, _, _, _, _, _, _, _, h6, _, hPr, hCond⟩ := hI
      have h13 : st.reg 13 = 1 := heq.trans h6
      dsimp only [stepF]; simp only [h13, ↓reduceIte, (by decide : (1 : Nat) ≠ 0)] at hCond ⊢; exact ⟨Nat.le_refl _, hPr, hCond⟩)
    (fun st hI hne => by
      obtain ⟨hfp, hcs, h13le, hpLe, hkLe, hAccLt, hB, hEnd, h4, hW, h6, h7, hPr, hCond⟩ := hI
      have h13z : st.reg 13 = 0 := decNat_reg13_zero h13le (by rwa [h6] at hne)
      simp only [h13z, ↓reduceIte] at hCond; obtain ⟨h14z, hLoopEq⟩ := hCond
      set pos := st.reg 2; set acc := st.reg 8; set k := st.reg 12
      have hAccF : Fits w acc := Nat.lt_of_lt_of_le hAccLt (Nat.pow_le_pow_right (by decide) hkLe)
      refine ⟨if allBits.length - pos < 2 then 4 else 25, 0, fun stB hB0 hCB => ?_⟩
      refine exec_weaken (s_bin (k2 := if allBits.length - pos < 2 then 3 else 24) (h2 := 0) hCB hB0.fn rfl
          (by rw [hB0.fp, hfp]; exact hFr) (by rw [hB0.cs, hcs]; exact hCS) (by decide) (by decide) (by decide)
          (by rw [RAMBinOp.eval, hB0.reg, hB0.reg, hEnd]; exact Nat.lt_of_le_of_lt (Nat.sub_le _ _) hEndFit)
          fun a1 ha1 hFr1 hCS1 hC1 => ?_) (by split_ifs <;> decide) (Nat.le_refl _) (fun _ h => h)
      have hfa1 : a1.fp = st0.fp := ha1.fp.trans (hB0.fp.trans hfp)
      have hcs1 : a1.callStack = st0.callStack := ha1.cs.trans (hB0.cs.trans hcs)
      have ha115 : a1.reg 15 = allBits.length - pos := by rw [ha1.regSelf, RAMBinOp.eval, hB0.reg, hB0.reg, hEnd]
      have ha1_ne : ∀ r, r ≠ 15 → a1.reg r = st.reg r := fun r hr => (ha1.regNe r hr).trans (hB0.reg r)
      have hPrA1 : PresOutside2 st0.mem a1.mem st0.fp (st0.fp + rtMaxRegs) 0 0 := presOutside2_trans hPr (by rw [← hfp, ← hB0.fp, ← hB0.mem]; exact ha1.pres (by decide))
      refine exec_weaken (s_iteLt (maxR := rtMaxRegs) (kT := 1) (hT := 0) (kE := 22) (hE := 0)
        hC1 ha1.fn ha1.pc hFr1 hCS1 (by decide) (by decide)
        (fun _ _ _ h => WhileStepPlain.of_mk_pc (fun _ _ _ => DecNatInv.iff_mk_pc) (fun _ _ _ => rfl) (fun _ _ _ => rfl) (fun _ _ _ => rfl) (fun _ _ _ _ => Iff.rfl) h)
        (fun hlt stT hBT hFrT hCST hCT => by
          have hlt' : allBits.length - pos < 2 := by rwa [ha115, ha1_ne 7 (by decide), h7] at hlt
          refine e_const hCT hBT.fn rfl hFrT hCST (by decide) (fit15 hw 1) fun a2 ha2 => ?_
          have hResN : decNatLoop w 0 0 (allBits.drop pos0) = none := by
            rw [← hLoopEq]; cases h : allBits.drop pos with
            | nil => rfl
            | cons b t => cases t with | nil => cases b <;> rfl | cons b2 t2 => exact False.elim (decNat_lt2_contra hlt' (by simpa using congrArg List.length h))
          have ha2_ne : ∀ r, r ≠ 13 → r ≠ 15 → a2.reg r = st.reg r := fun r h13 h15 => (ha2.regNe r h13).trans ((hBT.reg r).trans (ha1_ne r h15))
          dsimp only [varF, stepF]
          refine ⟨⟨by rw [ha2.fp, hBT.fp, hfa1], by rw [ha2.cs, hBT.cs, hcs1], by rw [ha2.regSelf],
            by rw [ha2_ne 2 (by decide) (by decide)]; exact hpLe,
            by rw [ha2_ne 12 (by decide) (by decide)]; exact hkLe,
            by rw [ha2_ne 8 (by decide) (by decide), ha2_ne 12 (by decide) (by decide)]; exact hAccLt,
            (ha2_ne 1 (by decide) (by decide)).trans hB,
            (ha2_ne 3 (by decide) (by decide)).trans hEnd,
            (ha2_ne 4 (by decide) (by decide)).trans h4,
            (ha2_ne 5 (by decide) (by decide)).trans hW,
            (ha2_ne 6 (by decide) (by decide)).trans h6,
            (ha2_ne 7 (by decide) (by decide)).trans h7,
            presOutside2_trans hPrA1 (by rw [← hfa1, ← hBT.fp, ← hBT.mem]; exact ha2.pres (by decide)),
            by simp only [ha2.regSelf, (by decide : (1 : Nat) ≠ 0), ↓reduceIte, hResN]; exact (ha2_ne 14 (by decide) (by decide)).trans h14z⟩,
            by simp only [ha2.regSelf, h13z, ↓reduceIte, (by decide : (0 : Nat) ≠ 1)]; exact Nat.succ_pos _,
            by simp only [ha2.regSelf, h13z, hlt', ↓reduceIte, (by decide : (0 : Nat) ≠ 1)]; exact Nat.le_add_left _ _,
            Nat.le_refl _, fun _ hp => hp⟩)
        (fun hge stE hBE hFrE hCSE hCE => by
          have hnot2 : ¬ allBits.length - pos < 2 := by rwa [ha115, ha1_ne 7 (by decide), h7] at hge
          have h2le : pos + 2 ≤ allBits.length := decNat_pos2_le hpLe hnot2
          have hposLt : pos < allBits.length := decNat_pos_lt h2le
          have hpos1Lt : pos + 1 < allBits.length := decNat_pos1_lt h2le
          have hDrop2 := drop_eq_cons_cons h2le
          set b0 := allBits[pos]'hposLt; set b1 := allBits[pos + 1]'hpos1Lt
          have hE_ne : ∀ r, r ≠ 15 → stE.reg r = st.reg r := fun r hr => (hBE.reg r).trans (ha1_ne r hr)
          refine s_seq (k1 := 6) (h1 := 0) (k2 := 16) (h2 := 0) hCE hFrE hCSE
            (fun hCR => exec_readBitCore (pos := pos) hCR hBE.fn rfl (Nat.lt_of_lt_of_le (by decide) hw) hCSE hFrE hBufFit (by rw [hBE.fp, hfa1]; exact hDisj)
              ⟨(hE_ne 1 (by decide)).trans hB, hE_ne 2 (by decide), (hE_ne 5 (by decide)).trans hW, (hE_ne 6 (by decide)).trans h6⟩
              (Nat.lt_of_lt_of_le hposLt hAllLen) (Nat.lt_trans hposLt hEndFit) (by rw [hBE.mem]; exact pres_bufFits hPrA1 hDisj hFits))
            fun a2 h_pat_ hFn2 hPC2 hfp2 hcs2 _ _ _ _ _ hFr2 hCS2 hC2 => ?_
          rcases h_pat_ with ⟨hPr2, hRg2, hBit2⟩
          have hfa2 : a2.fp = st0.fp := hfp2.trans (hBE.fp.trans hfa1)
          have hPrA2 : PresOutside2 st0.mem a2.mem st0.fp (st0.fp + rtMaxRegs) 0 0 := presOutside2_trans hPrA1 (by rw [← hfa1, ← hBE.fp, ← hBE.mem]; exact hPr2)
          have ha29 : a2.reg 9 = if b0 then 1 else 0 := by
            have hmb : memBit w stE.mem buf pos = b0 := by
              rw [hBE.mem, memBit, pres_buf_eq hPrA1 hDisj (rt_div_lt_all hposLt hAllLen)]; simpa [memBit] using hSlice pos hposLt
            rw [hBit2, hmb]
          refine s_mov (k2 := 15) (h2 := 0) hC2 hFn2 hPC2 hFr2 hCS2 (by decide) (by decide) fun a3 ha3 hFr3 hCS3 hC3 => ?_
          have ha32 : a3.reg 2 = pos := (ha3.regNe 2 (by decide)).trans <| (hRg2 2 (by decide) (by decide) (by decide)).trans (hE_ne 2 (by decide))
          have ha36 : a3.reg 6 = 1 := (ha3.regNe 6 (by decide)).trans <| (hRg2 6 (by decide) (by decide) (by decide)).trans ((hE_ne 6 (by decide)).trans h6)
          refine s_bin (k2 := 14) (h2 := 0) hC3 ha3.fn ha3.pc hFr3 hCS3 (by decide) (by decide) (by decide)
            (by rw [RAMBinOp.eval, ha32, ha36]; exact Nat.lt_trans hpos1Lt hEndFit) fun a4 ha4 hFr4 hCS4 hC4 => ?_
          have hfa4 : a4.fp = st0.fp := by rw [ha4.fp, ha3.fp, hfa2]
          have hPrA4 : PresOutside2 st0.mem a4.mem st0.fp (st0.fp + rtMaxRegs) 0 0 :=
            presOutside2_trans hPrA2 <| presOutside2_trans (by rw [← hfa2]; exact ha3.pres (by decide)) (by rw [← hfa2, ← ha3.fp]; exact ha4.pres (by decide))
          have ha42 : a4.reg 2 = pos + 1 := by rw [ha4.regSelf, RAMBinOp.eval, ha32, ha36]
          have ha4_keep : ∀ r, r ≠ 2 → r ≠ 9 → r ≠ 10 → r ≠ 11 → r ≠ 15 → a4.reg r = st.reg r := fun r h2 h9 h10 h11 h15 =>
            (ha4.regNe r h2).trans <| (ha3.regNe r h15).trans <| (hRg2 r h9 h10 h11).trans (hE_ne r h15)
          have ha415 : a4.reg 15 = if b0 then 1 else 0 := by rw [ha4.regNe 15 (by decide), ha3.regSelf, ha29]
          refine s_seq (k1 := 6) (h1 := 0) (k2 := 8) (h2 := 0) hC4 hFr4 hCS4
            (fun hCR => exec_readBitCore (pos := pos + 1) hCR ha4.fn ha4.pc (Nat.lt_of_lt_of_le (by decide) hw) hCS4 hFr4 hBufFit (by rw [hfa4]; exact hDisj)
              ⟨(ha4_keep 1 (by decide) (by decide) (by decide) (by decide) (by decide)).trans hB, ha42,
               (ha4_keep 5 (by decide) (by decide) (by decide) (by decide) (by decide)).trans hW,
               (ha4_keep 6 (by decide) (by decide) (by decide) (by decide) (by decide)).trans h6⟩
              (Nat.lt_of_lt_of_le hpos1Lt hAllLen) (Nat.lt_trans hpos1Lt hEndFit) (pres_bufFits hPrA4 hDisj hFits))
            fun a5 h_pat_ hFn5 hPC5 hfp5 hcs5 _ _ _ _ _ hFr5 hCS5 hC5 => ?_
          rcases h_pat_ with ⟨hPr5, hRg5, hBit5⟩
          have hfa5 : a5.fp = st0.fp := hfp5.trans hfa4
          have hPrA5 : PresOutside2 st0.mem a5.mem st0.fp (st0.fp + rtMaxRegs) 0 0 := presOutside2_trans hPrA4 (by rw [← hfa4]; exact hPr5)
          have ha59 : a5.reg 9 = if b1 then 1 else 0 := by
            have hmb : memBit w a4.mem buf (pos + 1) = b1 := by
              rw [memBit, pres_buf_eq hPrA4 hDisj (rt_div_lt_all hpos1Lt hAllLen)]; simpa [memBit] using hSlice (pos + 1) hpos1Lt
            rw [hBit5, hmb]
          have ha56 : a5.reg 6 = 1 := (hRg5 6 (by decide) (by decide) (by decide)).trans ((ha4_keep 6 (by decide) (by decide) (by decide) (by decide) (by decide)).trans h6)
          refine s_bin (k2 := 7) (h2 := 0) hC5 hFn5 hPC5 hFr5 hCS5 (by decide) (by decide) (by decide)
            (by rw [RAMBinOp.eval, hRg5 2 (by decide) (by decide) (by decide), ha42, ha56]; exact Nat.lt_of_le_of_lt h2le hEndFit) fun a6 ha6 hFr6 hCS6 hC6 => ?_
          have hfa6 : a6.fp = st0.fp := ha6.fp.trans hfa5
          have hcs6 : a6.callStack = st0.callStack := by rw [ha6.cs, hcs5, ha4.cs, ha3.cs, hcs2, hBE.cs, hcs1]
          have hPrA6 : PresOutside2 st0.mem a6.mem st0.fp (st0.fp + rtMaxRegs) 0 0 := presOutside2_trans hPrA5 (by rw [← hfa5]; exact ha6.pres (by decide))
          have ha62 : a6.reg 2 = pos + 2 := by rw [ha6.regSelf, RAMBinOp.eval, hRg5 2 (by decide) (by decide) (by decide), ha42, ha56]
          have ha69 : a6.reg 9 = if b1 then 1 else 0 := (ha6.regNe 9 (by decide)).trans ha59
          have ha615 : a6.reg 15 = if b0 then 1 else 0 := (ha6.regNe 15 (by decide)).trans ((hRg5 15 (by decide) (by decide) (by decide)).trans ha415)
          have ha6_keep : ∀ r, r ≠ 2 → r ≠ 9 → r ≠ 10 → r ≠ 11 → r ≠ 15 → a6.reg r = st.reg r := fun r h2 h9 h10 h11 h15 =>
            (ha6.regNe r h2).trans <| (hRg5 r h9 h10 h11).trans (ha4_keep r h2 h9 h10 h11 h15)
          refine exec_map (exec_rtDecNatTail (b0 := b0) (b1 := b1) hC6 ha6.fn ha6.pc hw hCS6 hFr6
              ⟨ha615, ha69, (ha6_keep 4 (by decide) (by decide) (by decide) (by decide) (by decide)).trans h4,
               (ha6_keep 5 (by decide) (by decide) (by decide) (by decide) (by decide)).trans hW,
               (ha6_keep 6 (by decide) (by decide) (by decide) (by decide) (by decide)).trans h6,
               ha6_keep 8 (by decide) (by decide) (by decide) (by decide) (by decide),
               ha6_keep 12 (by decide) (by decide) (by decide) (by decide) (by decide),
               (ha6_keep 13 (by decide) (by decide) (by decide) (by decide) (by decide)).trans h13z,
               (ha6_keep 14 (by decide) (by decide) (by decide) (by decide) (by decide)).trans h14z⟩ hAccLt)
            (Nat.le_refl _) (Nat.le_refl _) fun a7 h_pat_ hfp7 hcs7 => ?_
          rcases h_pat_ with ⟨hPr7, hRg7, hTail⟩
          have hRg7s : ∀ r, r ≠ 2 → r ≠ 8 → r ≠ 9 → r ≠ 10 → r ≠ 11 → r ≠ 12 → r ≠ 13 → r ≠ 14 → r ≠ 15 → a7.reg r = st.reg r :=
            fun r h2 h8 h9 h10 h11 h12 h13 h14 h15 => (hRg7 r h8 h10 h12 h13 h14).trans (ha6_keep r h2 h9 h10 h11 h15)
          have hfp7' : a7.fp = st0.fp := hfp7.trans hfa6
          have hcs7' : a7.callStack = st0.callStack := hcs7.trans hcs6
          have ha72 : a7.reg 2 = pos + 2 := (hRg7 2 (by decide) (by decide) (by decide) (by decide) (by decide)).trans ha62
          have ha72le : a7.reg 2 ≤ allBits.length := by rw [ha72]; exact h2le
          have h7_1 : a7.reg 1 = buf := (hRg7s 1 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)).trans hB
          have h7_3 : a7.reg 3 = allBits.length := (hRg7s 3 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)).trans hEnd
          have h7_4 : a7.reg 4 = 0 := (hRg7s 4 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)).trans h4
          have h7_5 : a7.reg 5 = w := (hRg7s 5 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)).trans hW
          have h7_6 : a7.reg 6 = 1 := (hRg7s 6 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)).trans h6
          have h7_7 : a7.reg 7 = 2 := (hRg7s 7 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)).trans h7
          have hPrAll : PresOutside2 st0.mem a7.mem st0.fp (st0.fp + rtMaxRegs) 0 0 := presOutside2_trans hPrA6 (by rw [← hfa6]; exact hPr7)
          have hGe2 := decNatRem_ge_two (w := w) (acc := acc) (k := k) (b0 := b0) (b1 := b1) (tail := allBits.drop (pos + 2))
          dsimp only [varF, stepF]
          cases hb0 : b0
          · simp only [hb0, ↓reduceIte] at hTail; obtain ⟨h713, h714, h78, h712⟩ := hTail
            refine ⟨⟨hfp7', hcs7', by rw [h713], ha72le, by rw [h712]; exact hkLe, by rw [h78, h712]; exact hAccLt,
              h7_1, h7_3, h7_4, h7_5, h7_6, h7_7, hPrAll,
              by simp only [h713, (by decide : (1 : Nat) ≠ 0), ↓reduceIte]
                 rw [← hLoopEq, hDrop2, hb0]; cases hb1 : b1
                 · simp only [decNatLoop]; exact ⟨by rw [h714, hb1]; rfl, h78, by rw [ha72, List.length_drop]; exact decNat_sub_sub h2le, hAccF⟩
                 · simp only [decNatLoop]; rw [h714, hb1]; rfl⟩,
              by simp only [h713, h13z, ↓reduceIte, (by decide : (0 : Nat) ≠ 1)]; exact Nat.succ_pos _,
              by simp only [h713, h13z, hnot2, ↓reduceIte, (by decide : (0 : Nat) ≠ 1)]
                 change 25 + 2 + 1 ≤ 14 * decNatRem w acc k (allBits.drop pos) + 8; rw [hDrop2]; exact decNat_step_term hGe2,
              Nat.le_refl _, fun _ hp => hp⟩
          · rw [hb0] at hTail; simp only [Bool.true_eq_false, ↓reduceIte] at hTail
            by_cases hklt : k < w
            · have hklt' : st.reg 12 < w := hklt
              simp only [hklt', ↓reduceIte] at hTail; obtain ⟨h713, h714, h78, h712⟩ := hTail
              have hOrLt : (acc ||| ((if b1 then 1 else 0) <<< k)) < 2 ^ (k + 1) := decNat_or_lt hAccLt
              have hStepEq : decNatLoop w acc k (true :: b1 :: allBits.drop (pos + 2)) = decNatLoop w (acc ||| ((if b1 then 1 else 0) <<< k)) (k + 1) (allBits.drop (pos + 2)) := by simp [decNatLoop, hklt]
              refine ⟨⟨hfp7', hcs7', by rw [h713]; exact Nat.zero_le _, ha72le, by rw [h712]; exact hklt, by rw [h78, h712]; exact hOrLt,
                h7_1, h7_3, h7_4, h7_5, h7_6, h7_7, hPrAll,
                by simp only [h713, ↓reduceIte]; exact ⟨h714, by rw [h78, h712, ha72, ← hStepEq, ← hb0, ← hDrop2, hLoopEq]⟩⟩,
                by simp only [h713, h13z, (by decide : (0 : Nat) ≠ 1), ↓reduceIte, ha72]; exact decNat_meas_lt h2le,
                by simp only [h713, h13z, hnot2, ↓reduceIte, (by decide : (0 : Nat) ≠ 1)]
                   change 25 + 2 + (14 * decNatRem w (a7.reg 8) (a7.reg 12) (allBits.drop (a7.reg 2)) + 8) ≤ 14 * decNatRem w acc k (allBits.drop pos) + 8
                   rw [h78, h712, ha72, hDrop2, hb0, decNatRem_step_cont hStepEq]; exact le_25_14 _,
                Nat.le_refl _, fun _ hp => hp⟩
            · have hkn : ¬ st.reg 12 < w := hklt
              simp only [hkn, ↓reduceIte] at hTail; obtain ⟨h713, h714, h78, h712⟩ := hTail
              cases hb1 : b1
              · rw [hb1] at h713; simp only [Bool.false_eq_true, ↓reduceIte] at h713
                have hStepEq : decNatLoop w acc k (true :: false :: allBits.drop (pos + 2)) = decNatLoop w acc k (allBits.drop (pos + 2)) := by simp [decNatLoop, hklt]
                refine ⟨⟨hfp7', hcs7', by rw [h713]; exact Nat.zero_le _, ha72le, by rw [h712]; exact hkLe, by rw [h78, h712]; exact hAccLt,
                  h7_1, h7_3, h7_4, h7_5, h7_6, h7_7, hPrAll,
                  by simp only [h713, ↓reduceIte]; exact ⟨h714, by rw [h78, h712, ha72, ← hStepEq, ← hb1, ← hb0, ← hDrop2, hLoopEq]⟩⟩,
                  by simp only [h713, h13z, (by decide : (0 : Nat) ≠ 1), ↓reduceIte, ha72]; exact decNat_meas_lt h2le,
                  by simp only [h713, h13z, hnot2, ↓reduceIte, (by decide : (0 : Nat) ≠ 1)]
                     change 25 + 2 + (14 * decNatRem w (a7.reg 8) (a7.reg 12) (allBits.drop (a7.reg 2)) + 8) ≤ 14 * decNatRem w acc k (allBits.drop pos) + 8
                     rw [h78, h712, ha72, hDrop2, hb0, hb1, decNatRem_step_cont hStepEq]; exact le_25_14 _,
                  Nat.le_refl _, fun _ hp => hp⟩
              · rw [hb1] at h713; simp only [↓reduceIte] at h713
                have hResN : decNatLoop w 0 0 (allBits.drop pos0) = none := by rw [← hLoopEq, hDrop2, hb0, hb1]; simp [decNatLoop, hklt]
                refine ⟨⟨hfp7', hcs7', by rw [h713], ha72le, by rw [h712]; exact hkLe, by rw [h78, h712]; exact hAccLt,
                  h7_1, h7_3, h7_4, h7_5, h7_6, h7_7, hPrAll,
                  by simp only [h713, (by decide : (1 : Nat) ≠ 0), ↓reduceIte, hResN]; exact h714⟩,
                  by simp only [h713, h13z, ↓reduceIte, (by decide : (0 : Nat) ≠ 1)]; exact Nat.succ_pos _,
                  by simp only [h713, h13z, hnot2, ↓reduceIte, (by decide : (0 : Nat) ≠ 1)]
                     change 25 + 2 + 1 ≤ 14 * decNatRem w acc k (allBits.drop pos) + 8; rw [hDrop2]; exact decNat_step_term hGe2,
                  Nat.le_refl _, fun _ hp => hp⟩))
        (by rw [ha115, ha1_ne 7 (by decide), h7]; split_ifs <;> decide) (by split_ifs <;> decide) (fun _ h => h))
    hInv0 hFn hPC) (by dsimp only [stepF]; rw [hV.2.2.2.2.2.2.2.2.2.1, hV.2.2.2.2.2.2.2.1, hV.2.2.2.2.2.2.2.2.1, hV.2.1]; simp) (Nat.le_refl _) (fun _ h => h)

/-- Verified spec for `rtDecNatBody`: total `Nat` decoder matching `decNatLoop w 0 0`. -/
def rtDecNatSpec {w fba csc : Nat} {prog : VMProg} {rt : WireRTIds}
    (hLoad : prog[rt.decNatId]? = some (compileFunc (rtDecNatBody w))) (hw : 64 ≤ w)
    (buf pos0 nWords : Nat) (allBits : List Bool) : SafePureFnSpec w fba csc prog rt.decNatId :=
  mkRtFnSpec hLoad (stepB := fun _ => 14 * decNatRem w 0 0 (allBits.drop pos0) + 21) (heapB := fun _ => 0)
    (Pre := fun st0 =>
      Fits w (fba + st0.fp + rtMaxRegs) ∧ 3 * st0.callStack.length ≤ csc ∧
      Fits w (fba + (buf + nWords)) ∧ (buf + nWords ≤ st0.fp ∨ st0.fp + rtMaxRegs ≤ buf) ∧
      st0.reg 0 = buf ∧ st0.reg 1 = pos0 ∧ st0.reg 2 = allBits.length ∧
      pos0 ≤ allBits.length ∧ allBits.length ≤ nWords * w ∧ Fits w allBits.length ∧
      BufFits w st0.mem buf nWords ∧ BufSliceEq w st0.mem buf 0 allBits)
    (Post := fun st0 mem1 hp1 =>
      hp1 = st0.hp ∧ PresOutside2 st0.mem mem1 st0.fp (st0.fp + rtMaxRegs) 0 0 ∧
      match decNatLoop w 0 0 (allBits.drop pos0) with
      | some (n, rest) => mem1 (st0.fp + 0) = 1 ∧ mem1 (st0.fp + 1) = n ∧ mem1 (st0.fp + 2) = allBits.length - rest.length ∧ Fits w n
      | none => mem1 (st0.fp + 0) = 0)
    (fun hC st0 h_pat_ hFn hPC => by
      rcases h_pat_ with ⟨hFr, hCS, hBufFit, hDisj, h0, h1', h2', hPosLe, hAllLen, hEndFit, hFits, hSlice⟩
      refine s_mov (k2 := 14 * decNatRem w 0 0 (allBits.drop pos0) + 20) (h2 := 0) hC hFn hPC hFr hCS (by decide) (by decide) fun s1 h1 hFr hCS hC => ?_
      refine s_mov (k2 := 14 * decNatRem w 0 0 (allBits.drop pos0) + 19) (h2 := 0) hC h1.fn h1.pc hFr hCS (by decide) (by decide) fun s2 h2 hFr hCS hC => ?_
      refine s_mov (k2 := 14 * decNatRem w 0 0 (allBits.drop pos0) + 18) (h2 := 0) hC h2.fn h2.pc hFr hCS (by decide) (by decide) fun s3 h3 hFr hCS hC => ?_
      refine s_const (k2 := 14 * decNatRem w 0 0 (allBits.drop pos0) + 17) (h2 := 0) hC h3.fn h3.pc hFr hCS (by decide) (fit15 hw 0) fun s4 h4 hFr hCS hC => ?_
      refine s_const (k2 := 14 * decNatRem w 0 0 (allBits.drop pos0) + 16) (h2 := 0) hC h4.fn h4.pc hFr hCS (by decide) Nat.lt_two_pow_self fun s5 h5 hFr hCS hC => ?_
      refine s_const (k2 := 14 * decNatRem w 0 0 (allBits.drop pos0) + 15) (h2 := 0) hC h5.fn h5.pc hFr hCS (by decide) (fit15 hw 1) fun s6 h6 hFr hCS hC => ?_
      refine s_const (k2 := 14 * decNatRem w 0 0 (allBits.drop pos0) + 14) (h2 := 0) hC h6.fn h6.pc hFr hCS (by decide) (fit15 hw 2) fun s7 h7 hFr hCS hC => ?_
      refine s_const (k2 := 14 * decNatRem w 0 0 (allBits.drop pos0) + 13) (h2 := 0) hC h7.fn h7.pc hFr hCS (by decide) (fit15 hw 0) fun s8 h8 hFr hCS hC => ?_
      refine s_const (k2 := 14 * decNatRem w 0 0 (allBits.drop pos0) + 12) (h2 := 0) hC h8.fn h8.pc hFr hCS (by decide) (fit15 hw 0) fun s9 h9 hFr hCS hC => ?_
      refine s_const (k2 := 14 * decNatRem w 0 0 (allBits.drop pos0) + 11) (h2 := 0) hC h9.fn h9.pc hFr hCS (by decide) (fit15 hw 0) fun s10 h10 hFr hCS hC => ?_
      refine s_const (k2 := 14 * decNatRem w 0 0 (allBits.drop pos0) + 10) (h2 := 0) hC h10.fn h10.pc hFr hCS (by decide) (fit15 hw 0) fun s11 h11 hFr hCS hC => ?_
      have hfp11 : s11.fp = st0.fp := by rw [h11.fp, h10.fp, h9.fp, h8.fp, h7.fp, h6.fp, h5.fp, h4.fp, h3.fp, h2.fp, h1.fp]
      have hhp11 : s11.hp = st0.hp := by rw [h11.hp, h10.hp, h9.hp, h8.hp, h7.hp, h6.hp, h5.hp, h4.hp, h3.hp, h2.hp, h1.hp]
      have hPr11 : PresOutside2 st0.mem s11.mem st0.fp (st0.fp + rtMaxRegs) 0 0 :=
        presOutside2_trans (h1.pres (by decide)) <| presOutside2_trans (by rw [← h1.fp]; exact h2.pres (by decide)) <|
        presOutside2_trans (by rw [← h1.fp, ← h2.fp]; exact h3.pres (by decide)) <|
        presOutside2_trans (by rw [← h1.fp, ← h2.fp, ← h3.fp]; exact h4.pres (by decide)) <|
        presOutside2_trans (by rw [← h1.fp, ← h2.fp, ← h3.fp, ← h4.fp]; exact h5.pres (by decide)) <|
        presOutside2_trans (by rw [← h1.fp, ← h2.fp, ← h3.fp, ← h4.fp, ← h5.fp]; exact h6.pres (by decide)) <|
        presOutside2_trans (by rw [← h1.fp, ← h2.fp, ← h3.fp, ← h4.fp, ← h5.fp, ← h6.fp]; exact h7.pres (by decide)) <|
        presOutside2_trans (by rw [← h1.fp, ← h2.fp, ← h3.fp, ← h4.fp, ← h5.fp, ← h6.fp, ← h7.fp]; exact h8.pres (by decide)) <|
        presOutside2_trans (by rw [← h1.fp, ← h2.fp, ← h3.fp, ← h4.fp, ← h5.fp, ← h6.fp, ← h7.fp, ← h8.fp]; exact h9.pres (by decide)) <|
        presOutside2_trans (by rw [← h1.fp, ← h2.fp, ← h3.fp, ← h4.fp, ← h5.fp, ← h6.fp, ← h7.fp, ← h8.fp, ← h9.fp]; exact h10.pres (by decide))
          (by rw [← h1.fp, ← h2.fp, ← h3.fp, ← h4.fp, ← h5.fp, ← h6.fp, ← h7.fp, ← h8.fp, ← h9.fp, ← h10.fp]; exact h11.pres (by decide))
      have hs11V : s11.reg 1 = buf ∧ s11.reg 2 = pos0 ∧ s11.reg 3 = allBits.length ∧ s11.reg 4 = 0 ∧ s11.reg 5 = w ∧ s11.reg 6 = 1 ∧ s11.reg 7 = 2 ∧ s11.reg 8 = 0 ∧ s11.reg 12 = 0 ∧ s11.reg 13 = 0 ∧ s11.reg 14 = 0 :=
        ⟨by rw [h11.regNe 1 (by decide), h10.regNe 1 (by decide), h9.regNe 1 (by decide), h8.regNe 1 (by decide), h7.regNe 1 (by decide), h6.regNe 1 (by decide), h5.regNe 1 (by decide), h4.regNe 1 (by decide), h3.regSelf, h2.regNe 0 (by decide), h1.regNe 0 (by decide), h0],
         by rw [h11.regNe 2 (by decide), h10.regNe 2 (by decide), h9.regNe 2 (by decide), h8.regNe 2 (by decide), h7.regNe 2 (by decide), h6.regNe 2 (by decide), h5.regNe 2 (by decide), h4.regNe 2 (by decide), h3.regNe 2 (by decide), h2.regSelf, h1.regNe 1 (by decide), h1'],
         by rw [h11.regNe 3 (by decide), h10.regNe 3 (by decide), h9.regNe 3 (by decide), h8.regNe 3 (by decide), h7.regNe 3 (by decide), h6.regNe 3 (by decide), h5.regNe 3 (by decide), h4.regNe 3 (by decide), h3.regNe 3 (by decide), h2.regNe 3 (by decide), h1.regSelf, h2'],
         by rw [h11.regNe 4 (by decide), h10.regNe 4 (by decide), h9.regNe 4 (by decide), h8.regNe 4 (by decide), h7.regNe 4 (by decide), h6.regNe 4 (by decide), h5.regNe 4 (by decide), h4.regSelf],
         by rw [h11.regNe 5 (by decide), h10.regNe 5 (by decide), h9.regNe 5 (by decide), h8.regNe 5 (by decide), h7.regNe 5 (by decide), h6.regNe 5 (by decide), h5.regSelf],
         by rw [h11.regNe 6 (by decide), h10.regNe 6 (by decide), h9.regNe 6 (by decide), h8.regNe 6 (by decide), h7.regNe 6 (by decide), h6.regSelf],
         by rw [h11.regNe 7 (by decide), h10.regNe 7 (by decide), h9.regNe 7 (by decide), h8.regNe 7 (by decide), h7.regSelf],
         by rw [h11.regNe 8 (by decide), h10.regNe 8 (by decide), h9.regNe 8 (by decide), h8.regSelf],
         by rw [h11.regNe 12 (by decide), h10.regNe 12 (by decide), h9.regSelf], by rw [h11.regNe 13 (by decide), h10.regSelf], h11.regSelf⟩
      refine s_seq (k1 := 14 * decNatRem w 0 0 (allBits.drop pos0) + 8) (h1 := 0) (k2 := 2) (h2 := 0) hC hFr hCS
        (fun hCW => exec_rtDecNatLoop hCW h11.fn h11.pc hw hCS hFr hBufFit (by rw [hfp11]; exact hDisj) hs11V hPosLe hAllLen hEndFit
          (pres_bufFits hPr11 hDisj hFits) (pres_bufSlice hPr11 hDisj (by simpa using hAllLen) hSlice))
        fun s12 h_pat_ hFn12 hPC12 hfp12 _ hhp12a hhp12b _ _ _ hFr12 hCS12 hC12 => ?_
      rcases h_pat_ with ⟨hPr12, hRes⟩
      refine s_mov (k2 := 1) (h2 := 0) hC12 hFn12 hPC12 hFr12 hCS12 (by decide) (by decide) fun s13 h13 hFr13 hCS13 hC13 => ?_
      refine e_mov hC13 h13.fn h13.pc hFr13 hCS13 (by decide) (by decide) fun s14 h14 => ?_
      have hfp14 : s14.fp = st0.fp := by rw [h14.fp, h13.fp, hfp12, hfp11]
      refine ⟨by rw [h14.hp, h13.hp]; exact (hp_eq_of_sub_zero hhp12a hhp12b).trans hhp11,
        presOutside2_trans hPr11 <| presOutside2_trans (by rw [← hfp11]; exact hPr12) <|
          presOutside2_trans (by rw [← hfp11, ← hfp12]; exact h13.pres (by decide)) (by rw [← hfp11, ← hfp12, ← h13.fp]; exact h14.pres (by decide)), ?_⟩
      cases hD : decNatLoop w 0 0 (allBits.drop pos0) with
      | none =>
          rw [hD] at hRes; have hr : s14.reg 0 = 0 := by rw [h14.regSelf, h13.regNe 14 (by decide), hRes]
          simp only [VMState.reg, hfp14] at hr; exact hr
      | some p =>
          rcases p with ⟨n, rest⟩; rw [hD] at hRes; obtain ⟨h14v, h8v, h2v, hnf⟩ := hRes
          refine ⟨?_, ?_, ?_, hnf⟩
          · have hr : s14.reg 0 = 1 := by rw [h14.regSelf, h13.regNe 14 (by decide), h14v]
            simp only [VMState.reg, hfp14] at hr; exact hr
          · have hr : s14.reg 1 = n := by rw [h14.regNe 1 (by decide), h13.regSelf, h8v]
            simp only [VMState.reg, hfp14] at hr; exact hr
          · have hr : s14.reg 2 = allBits.length - rest.length := by rw [h14.regNe 2 (by decide), h13.regNe 2 (by decide), h2v]
            simp only [VMState.reg, hfp14] at hr; exact hr)
    (fun _ h => ⟨fit_fp h.1, h.2.1⟩)

private theorem pres_outside_range {m0 m1 : Nat → Nat} {lo1 hi1 lo2 hi2 lo hi a : Nat}
    (hP : PresOutside2 m0 m1 lo1 hi1 lo2 hi2)
    (hD1 : hi ≤ lo1 ∨ hi1 ≤ lo) (hD2 : hi ≤ lo2 ∨ hi2 ≤ lo)
    (ha1 : lo ≤ a) (ha2 : a < hi) : m1 a = m0 a :=
  hP a (hD1.elim (fun h => Or.inl (Nat.lt_of_lt_of_le ha2 h)) (fun h => Or.inr (Nat.le_trans h ha1)))
       (hD2.elim (fun h => Or.inl (Nat.lt_of_lt_of_le ha2 h)) (fun h => Or.inr (Nat.le_trans h ha1)))

private def encBytesPrefix (bs : List UInt8) : List Bool :=
  bs.flatMap fun b => true :: BitCodec.encode b

private theorem encBytesPrefix_length (bs : List UInt8) : (encBytesPrefix bs).length = 9 * bs.length := by
  induction bs with
  | nil => rfl
  | cons b tl ih =>
      simp only [encBytesPrefix, List.flatMap_cons, List.length_append, List.length_cons,
        bitCodec_encode_uint8_eq, List.length_ofFn] at ih ⊢
      rw [ih, Nat.mul_succ, Nat.add_comm]

private theorem encBytesPrefix_take_succ {bs : List UInt8} {i : Nat} (hi : i < bs.length) :
    encBytesPrefix (bs.take (i + 1)) = encBytesPrefix (bs.take i) ++ (true :: BitCodec.encode bs[i]) := by
  rw [List.take_add_one, List.getElem?_eq_getElem hi, Option.toList_some, encBytesPrefix, List.flatMap_append]
  simp [encBytesPrefix]

private theorem bitCodec_encode_bytes_eq_prefix (bs : List UInt8) :
    BitCodec.encode bs = encBytesPrefix bs ++ [false] := by
  induction bs with
  | nil => rfl
  | cons b tl ih =>
      change true :: (BitCodec.encode b ++ BitCodec.encode tl) = _
      rw [ih]; simp [encBytesPrefix]

private theorem encBytes_p9_le_end {pos0 i len : Nat} (hi : i < len) : pos0 + 9 * i + 9 ≤ pos0 + (9 * len + 1) := by
  rw [Nat.add_assoc]; exact Nat.add_le_add_left (Nat.le_trans (by rw [← Nat.mul_succ]; exact Nat.mul_le_mul_left 9 hi) (Nat.le_succ _)) pos0
private theorem encBytes_p9_le {pos0 i len nw : Nat} (hi : i < len) (h : pos0 + (9 * len + 1) ≤ nw) : pos0 + 9 * i + 9 ≤ nw :=
  Nat.le_trans (encBytes_p9_le_end hi) h
private theorem encBytes_p_lt {p nw : Nat} (h : p + 9 ≤ nw) : p < nw :=
  Nat.lt_of_lt_of_le (Nat.lt_add_of_pos_right (by decide : 0 < 9)) h
private theorem encBytes_p_lt_p9 (p : Nat) : p < p + 9 := Nat.lt_add_of_pos_right (by decide : 0 < 9)
private theorem encBytes_p1_lt (p : Nat) : p + 1 < p + 9 := Nat.add_lt_add_left (by decide : 1 < 9) p
private theorem encBytes_ptr_i_lt {fba ptr i len : Nat} (hi : i < len) : ptr + i < fba + (ptr + 2 + len) :=
  Nat.lt_of_lt_of_le (Nat.lt_of_lt_of_le (Nat.add_lt_add_left hi ptr) (Nat.add_le_add_right (Nat.le_add_right ptr 2) len)) (Nat.le_add_left _ fba)
private theorem encBytes_fba_ptr_i_lt {fba ptr i len : Nat} (hi : i < len) : fba + (ptr + i + 2) < fba + (ptr + 2 + len) :=
  Nat.add_lt_add_left (Nat.add_right_comm ptr i 2 ▸ Nat.add_lt_add_left hi (ptr + 2)) fba
private theorem encBytes_ptr_ge (ptr i : Nat) : ptr ≤ ptr + 2 + i :=
  Nat.le_trans (Nat.le_add_right ptr 2) (Nat.le_add_right _ i)
private theorem encBytes_ptr_lt {ptr i len : Nat} (hi : i < len) : ptr + 2 + i < ptr + 2 + len :=
  Nat.add_lt_add_left hi (ptr + 2)
private theorem encBytes_i1_le {fba ptr i len : Nat} (hi : i < len) : i + 1 ≤ fba + (ptr + 2 + len) :=
  Nat.le_trans hi (Nat.le_trans (Nat.le_add_left len (ptr + 2)) (Nat.le_add_left _ fba))
private theorem encBytes_k_lt_p1 {pos0 k n : Nat} (h : k < n) : pos0 + k < pos0 + n + 1 :=
  Nat.lt_succ_of_lt (Nat.add_lt_add_left h pos0)
private theorem encBytes_div_lt {x p nw w : Nat} (hx : x < p + 1) (hp : p + 9 ≤ nw * w) : x / w < nw :=
  Nat.div_lt_of_lt_mul (by rw [Nat.mul_comm]; exact Nat.lt_of_lt_of_le (Nat.lt_trans hx (Nat.add_lt_add_left (by decide : 1 < 9) p)) hp)
private theorem encBytes_9_succ (pos0 i : Nat) : pos0 + 9 * i + 1 + 8 = pos0 + 9 * (i + 1) := by
  rw [Nat.mul_succ, Nat.add_assoc, Nat.add_assoc]
private theorem encBytes_k_lt_p1_of_lt {k pos0 n : Nat} (h : k < pos0) : k < pos0 + n + 1 :=
  Nat.lt_succ_of_lt (Nat.lt_of_lt_of_le h (Nat.le_add_right pos0 n))
private theorem encBytes_step_136 {n i : Nat} (h : i < n) : 134 + 2 + (136 * (n - (i + 1)) + 2) ≤ 136 * (n - i) + 2 :=
  step_mul_dec_r h (Nat.le_refl 136)

private inductive EncBytesLoopInv (w ptr buf pos0 nWords : Nat) (bs : List UInt8) (st0 st : VMState) : Prop where
  | mk :
    st.fp = st0.fp → st.callStack = st0.callStack → st.reg 14 ≤ bs.length →
    st.reg 3 = pos0 + 9 * st.reg 14 → st.reg 1 = 8 → st.reg 2 = buf → st.reg 4 = 0 →
    st.reg 5 = w → st.reg 6 = 1 → st.reg 12 = ptr → st.reg 13 = bs.length →
    PresOutside2 st0.mem st.mem st0.fp (st0.fp + rtMaxRegs) buf (buf + nWords) →
    BufFits w st.mem buf nWords → BufZeroTail w st.mem buf (pos0 + 9 * st.reg 14) nWords →
    BufSliceEq w st.mem buf pos0 (encBytesPrefix (bs.take (st.reg 14))) →
    (∀ k < pos0, memBit w st.mem buf k = memBit w st0.mem buf k) →
    EncBytesLoopInv w ptr buf pos0 nWords bs st0 st

private theorem EncBytesLoopInv.iff_mk_pc {w ptr buf pos0 nWords pc' s' : Nat} {bs : List UInt8} {st0 st : VMState} :
    EncBytesLoopInv w ptr buf pos0 nWords bs st0 { st with pc := pc', steps := s' } ↔ EncBytesLoopInv w ptr buf pos0 nWords bs st0 st :=
  ⟨fun h => by rcases h with ⟨a,b,c,d,e,f,g,i,j,k,l,m,n,o,p,q⟩; exact ⟨a,b,c,d,e,f,g,i,j,k,l,m,n,o,p,q⟩,
   fun h => by rcases h with ⟨a,b,c,d,e,f,g,i,j,k,l,m,n,o,p,q⟩; exact ⟨a,b,c,d,e,f,g,i,j,k,l,m,n,o,p,q⟩⟩

private inductive EncBytesLoopPost (w buf pos0 nWords : Nat) (bs : List UInt8) (st0 st1 : VMState) : Prop where
  | mk :
    PresOutside2 st0.mem st1.mem st0.fp (st0.fp + rtMaxRegs) buf (buf + nWords) →
    st1.reg 3 = pos0 + 9 * bs.length → st1.reg 6 = 1 →
    BufFits w st1.mem buf nWords → BufZeroTail w st1.mem buf (pos0 + 9 * bs.length) nWords →
    BufSliceEq w st1.mem buf pos0 (encBytesPrefix bs) →
    (∀ k < pos0, memBit w st1.mem buf k = memBit w st0.mem buf k) →
    EncBytesLoopPost w buf pos0 nWords bs st0 st1

private theorem EncBytesLoopPost.of_mk_pc {w buf pos0 nWords pc' s' : Nat} {bs : List UInt8} {st0 st1 : VMState}
    (h : EncBytesLoopPost w buf pos0 nWords bs st0 st1) :
    EncBytesLoopPost w buf pos0 nWords bs st0 { st1 with pc := pc', steps := s' } := by
  rcases h with ⟨a,b,c,d,e,f,g⟩; exact ⟨a,b,c,d,e,f,g⟩

private theorem exec_rtEncBytesLoop {w fba csc : Nat} {prog : VMProg} {fnId basePC : Nat}
    {ptr buf pos0 nWords : Nat} {bs : List UInt8} {st0 : VMState}
    (hC : CodeAt prog fnId basePC (compileStmt basePC (.whileLt 14 13 (writeOneCore ;; .bin .add 3 3 6 ;; .bin .add 15 12 14 ;; .load 0 15 2 ;; writeKBitsCore ;; .bin .add 14 14 6))))
    (hFn : st0.curFn = fnId) (hPC : st0.pc = basePC) (hw : 64 ≤ w)
    (hCS : 3 * st0.callStack.length ≤ csc) (hFr : Fits w (fba + st0.fp + rtMaxRegs))
    (hBufFit : Fits w (fba + (buf + nWords))) (hDisj : buf + nWords ≤ st0.fp ∨ st0.fp + rtMaxRegs ≤ buf)
    (hPtrFit : Fits w (fba + (ptr + 2 + bs.length)))
    (hPtrFp : ptr + 2 + bs.length ≤ st0.fp ∨ st0.fp + rtMaxRegs ≤ ptr)
    (hPtrBuf : ptr + 2 + bs.length ≤ buf ∨ buf + nWords ≤ ptr)
    (hData : ∀ i (hi : i < bs.length), st0.mem (ptr + 2 + i) = bs[i].toNat)
    (hV : st0.reg 1 = 8 ∧ st0.reg 2 = buf ∧ st0.reg 3 = pos0 ∧ st0.reg 4 = 0 ∧ st0.reg 5 = w ∧ st0.reg 6 = 1 ∧ st0.reg 12 = ptr ∧ st0.reg 13 = bs.length ∧ st0.reg 14 = 0)
    (hPosF : Fits w (pos0 + (9 * bs.length + 1))) (hPosLe : pos0 + (9 * bs.length + 1) ≤ nWords * w)
    (hFits : BufFits w st0.mem buf nWords) (hZero : BufZeroTail w st0.mem buf pos0 nWords) :
    ExecAt w fba csc prog fnId basePC
      (.whileLt 14 13 (writeOneCore ;; .bin .add 3 3 6 ;; .bin .add 15 12 14 ;; .load 0 15 2 ;; writeKBitsCore ;; .bin .add 14 14 6))
      st0 (136 * bs.length + 2) 0 (EncBytesLoopPost w buf pos0 nWords bs st0) := by
  have hw0 : 0 < w := Nat.lt_of_lt_of_le (by decide) hw
  have hInv0 : EncBytesLoopInv w ptr buf pos0 nWords bs st0 st0 := ⟨rfl, rfl, by rw [hV.2.2.2.2.2.2.2.2]; exact Nat.zero_le _,
    by rw [hV.2.2.1, hV.2.2.2.2.2.2.2.2]; simp, hV.1, hV.2.1, hV.2.2.2.1, hV.2.2.2.2.1,
    hV.2.2.2.2.2.1, hV.2.2.2.2.2.2.1, hV.2.2.2.2.2.2.2.1, presOutside2_refl _ _ _ _ _,
    hFits, by rw [hV.2.2.2.2.2.2.2.2]; simpa using hZero,
    by rw [hV.2.2.2.2.2.2.2.2]; exact bufSliceEq_nil _ _ _ _, fun _ _ => rfl⟩
  refine exec_weaken (s_whileLt_b (EncBytesLoopInv w ptr buf pos0 nWords bs st0)
    (fun st => bs.length - st.reg 14) (fun st => 136 * (bs.length - st.reg 14) + 2) (fun _ => 0)
    (fun _ => EncBytesLoopPost w buf pos0 nWords bs st0)
    (fun _ _ _ => EncBytesLoopInv.iff_mk_pc) (fun _ _ _ => rfl) (fun _ _ _ => rfl) (fun _ _ _ => rfl)
    (fun _ _ _ _ => Iff.rfl) (fun _ _ _ _ h => h.of_mk_pc) hC
    (fun st hI => by rcases hI with ⟨hfp, hcs, _⟩; exact ⟨by rw [hfp]; exact fit_fp hFr, by rw [hcs]; exact hCS, by rw [hfp]; exact fit_r hFr 14, by rw [hfp]; exact fit_r hFr 13⟩)
    (fun st hI hge => by
      rcases hI with ⟨_, _, hle, h3, _, _, _, _, h6, _, h13, hPr, hF, hZ, hSl, hOld⟩
      have heq : st.reg 14 = bs.length := rt_eq_of_le_not_lt hle (by rwa [h13] at hge)
      rw [heq] at h3 hZ hSl; rw [List.take_length] at hSl
      exact ⟨Nat.le_add_left 2 _, hPr, h3, h6, hF, hZ, hSl, hOld⟩)
    (fun st hI hlt => by
      rcases hI with ⟨hfp, hcs, _, h3, h1, h2, h4, hW, h6, h12, h13, hPr, hF, hZ, hSl, hOld⟩
      set i := st.reg 14; set p := pos0 + 9 * i
      have hilt : i < bs.length := by rwa [h13] at hlt
      have hP9Le : p + 9 ≤ nWords * w := encBytes_p9_le hilt hPosLe
      have hP9Fit : Fits w (p + 9) := Nat.lt_of_le_of_lt (encBytes_p9_le_end hilt) hPosF
      refine ⟨134, 0, fun stB hB hCB => ?_⟩
      have hfpB : stB.fp = st0.fp := hB.fp.trans hfp
      refine s_seq (k1 := 7) (h1 := 0) (k2 := 127) (h2 := 0) hCB (by rw [hfpB]; exact hFr) (by rw [hB.cs, hcs]; exact hCS)
        (fun hCW => exec_writeOneCore (pos := p) hCW hB.fn rfl hw0 (by rw [hB.cs, hcs]; exact hCS) (by rw [hfpB]; exact hFr) hBufFit (by rw [hfpB]; exact hDisj)
          ⟨(hB.reg 2).trans h2, (hB.reg 3).trans h3, (hB.reg 5).trans hW, (hB.reg 6).trans h6⟩
          (encBytes_p_lt hP9Le) (Nat.lt_trans (encBytes_p_lt_p9 p) hP9Fit) (by rw [hB.mem]; exact hF) (by rw [hB.mem]; exact hZ))
        fun a1 h_pat_ hFn1 hPC1 hfp1 hcs1 _ _ _ _ _ hFr1 hCS1 hC1 => ?_
      rcases h_pat_ with ⟨hPr1, hRg1, hF1, hB1, hZ1, hOld1⟩
      have hfa1 : a1.fp = st0.fp := hfp1.trans hfpB
      have hPrA1 : PresOutside2 st0.mem a1.mem st0.fp (st0.fp + rtMaxRegs) buf (buf + nWords) :=
        presOutside2_trans hPr (by rw [← hfpB, ← hB.mem]; exact hPr1)
      have ha13 : a1.reg 3 = p := (hRg1 3 (by decide) (by decide) (by decide) (by decide)).trans ((hB.reg 3).trans h3)
      have ha16 : a1.reg 6 = 1 := (hRg1 6 (by decide) (by decide) (by decide) (by decide)).trans ((hB.reg 6).trans h6)
      refine s_bin (k2 := 126) (h2 := 0) hC1 hFn1 hPC1 hFr1 hCS1 (by decide) (by decide) (by decide)
        (by rw [RAMBinOp.eval, ha13, ha16]; exact Nat.lt_trans (encBytes_p1_lt p) hP9Fit) fun a2 ha2 hFr2 hCS2 hC2 => ?_
      have ha212 : a2.reg 12 = ptr := (ha2.regNe 12 (by decide)).trans ((hRg1 12 (by decide) (by decide) (by decide) (by decide)).trans ((hB.reg 12).trans h12))
      have ha214 : a2.reg 14 = i := (ha2.regNe 14 (by decide)).trans ((hRg1 14 (by decide) (by decide) (by decide) (by decide)).trans (hB.reg 14))
      refine s_bin (k2 := 125) (h2 := 0) hC2 ha2.fn ha2.pc hFr2 hCS2 (by decide) (by decide) (by decide)
        (by rw [RAMBinOp.eval, ha212, ha214]; exact Nat.lt_trans (encBytes_ptr_i_lt hilt) hPtrFit) fun a3 ha3 hFr3 hCS3 hC3 => ?_
      have ha315 : a3.reg 15 = ptr + i := by rw [ha3.regSelf, RAMBinOp.eval, ha212, ha214]
      refine s_load (k2 := 124) (h2 := 0) hC3 ha3.fn ha3.pc hFr3 hCS3 (by decide) (by decide)
        (by rw [ha315]; exact Nat.lt_trans (encBytes_fba_ptr_i_lt hilt) hPtrFit) fun a4 ha4 hFr4 hCS4 hC4 => ?_
      have hfa4 : a4.fp = st0.fp := by rw [ha4.fp, ha3.fp, ha2.fp, hfa1]
      have hPr14 : PresOutside2 a1.mem a4.mem st0.fp (st0.fp + rtMaxRegs) 0 0 :=
        presOutside2_trans (by rw [← hfa1]; exact ha2.pres (by decide)) <|
          presOutside2_trans (by rw [← hfa1, ← ha2.fp]; exact ha3.pres (by decide))
            (by rw [← hfa1, ← ha2.fp, ← ha3.fp]; exact ha4.pres (by decide))
      have hPrA4 : PresOutside2 st0.mem a4.mem st0.fp (st0.fp + rtMaxRegs) buf (buf + nWords) :=
        presOutside2_trans hPrA1 (presOutside2_empty_right hPr14)
      have ha40 : a4.reg 0 = bs[i].toNat := by
        rw [ha4.regSelf, ha315, Nat.add_right_comm ptr i 2]
        have hPrA3 : PresOutside2 st0.mem a3.mem st0.fp (st0.fp + rtMaxRegs) buf (buf + nWords) :=
          presOutside2_trans hPrA1 <| presOutside2_empty_right <|
            presOutside2_trans (by rw [← hfa1]; exact ha2.pres (by decide)) (by rw [← hfa1, ← ha2.fp]; exact ha3.pres (by decide))
        rw [pres_outside_range (a := ptr + 2 + i) hPrA3 hPtrFp hPtrBuf (encBytes_ptr_ge ptr i) (encBytes_ptr_lt hilt)]
        exact hData i hilt
      have ha4_keep : ∀ r < rtMaxRegs, r ≠ 0 → r ≠ 3 → r ≠ 15 → (r < 7 ∨ 12 ≤ r) → a4.reg r = st.reg r :=
        fun r hr h0 h3' h15 h7 =>
          (ha4.regNe r h0).trans <| (ha3.regNe r h15).trans <| (ha2.regNe r h3').trans <| (hRg1 r hr (rt_reg_ne7 h7) (rt_reg_ne7 h7) (rt_reg_ne7 h7)).trans (hB.reg r)
      have ha43 : a4.reg 3 = p + 1 := by
        rw [ha4.regNe 3 (by decide), ha3.regNe 3 (by decide), ha2.regSelf, RAMBinOp.eval, ha13, ha16]
      have ha4V : a4.reg 0 = bs[i].toNat ∧ a4.reg 1 = 8 ∧ a4.reg 2 = buf ∧ a4.reg 3 = p + 1 ∧ a4.reg 4 = 0 ∧ a4.reg 5 = w ∧ a4.reg 6 = 1 :=
        ⟨ha40, (ha4_keep 1 (by decide) (by decide) (by decide) (by decide) (by decide)).trans h1,
         (ha4_keep 2 (by decide) (by decide) (by decide) (by decide) (by decide)).trans h2, ha43,
         (ha4_keep 4 (by decide) (by decide) (by decide) (by decide) (by decide)).trans h4,
         (ha4_keep 5 (by decide) (by decide) (by decide) (by decide) (by decide)).trans hW,
         (ha4_keep 6 (by decide) (by decide) (by decide) (by decide) (by decide)).trans h6⟩
      refine s_seq (k1 := 3 + 15 * 8) (h1 := 0) (k2 := 1) (h2 := 0) hC4 hFr4 hCS4
        (fun hCK => exec_writeKBitsCore (val0 := bs[i].toNat) (n := 8) (pos0 := p + 1) hCK ha4.fn ha4.pc hw hCS4 hFr4 hBufFit
          (by rw [hfa4]; exact hDisj) ha4V (fit_const hw (Nat.lt_trans bs[i].toNat_lt (by decide)))
          (by rw [Nat.add_assoc]; exact hP9Fit) (by rw [Nat.add_assoc]; exact hP9Le)
          (pres_bufFits hPr14 hDisj hF1) (pres_bufZero hPr14 hDisj hZ1))
        fun a5 hA5 hFn5 hPC5 hfp5 hcs5 _ _ _ _ _ hFr5 hCS5 hC5 => ?_
      rcases hA5 with ⟨hPr5, hRg5, h53, hF5, hZ5, hSl5, hOld5⟩
      have hfa5 : a5.fp = st0.fp := hfp5.trans hfa4
      have hPrA5 : PresOutside2 st0.mem a5.mem st0.fp (st0.fp + rtMaxRegs) buf (buf + nWords) :=
        presOutside2_trans hPrA4 (by rw [← hfa4]; exact hPr5)
      have ha514 : a5.reg 14 = i := (hRg5 14 (by decide) (by decide) (by decide) (by decide)).trans
        (ha4_keep 14 (by decide) (by decide) (by decide) (by decide) (by decide))
      have ha56 : a5.reg 6 = 1 := (hRg5 6 (by decide) (by decide) (by decide) (by decide)).trans ha4V.2.2.2.2.2.2
      refine e_bin hC5 hFn5 hPC5 hFr5 hCS5 (by decide) (by decide) (by decide)
        (by rw [RAMBinOp.eval, ha514, ha56]; exact Nat.lt_of_le_of_lt (encBytes_i1_le hilt) hPtrFit) fun a6 ha6 => ?_
      have ha6Pr : PresOutside2 a5.mem a6.mem st0.fp (st0.fp + rtMaxRegs) 0 0 := by rw [← hfa5]; exact ha6.pres (by decide)
      have ha614 : a6.reg 14 = i + 1 := by rw [ha6.regSelf, RAMBinOp.eval, ha514, ha56]
      have ha6_keep : ∀ r < rtMaxRegs, r ≠ 0 → r ≠ 3 → r ≠ 14 → r ≠ 15 → (r < 7 ∨ 12 ≤ r) → a6.reg r = st.reg r :=
        fun r hr h0 h3' h14' h15 h7 =>
          (ha6.regNe r h14').trans <| (hRg5 r hr h0 h3' h7).trans (ha4_keep r hr h0 h3' h15 h7)
      have hSlA5 : BufSliceEq w a5.mem buf pos0 (encBytesPrefix (bs.take (i + 1))) := by
        rw [encBytesPrefix_take_succ hilt]
        have hPreLen : (encBytesPrefix (bs.take i)).length = 9 * i := by
          rw [encBytesPrefix_length, List.length_take, Nat.min_eq_left (Nat.le_of_lt hilt)]
        have hOldPre : BufSliceEq w a5.mem buf pos0 (encBytesPrefix (bs.take i)) := fun k hk => by
          have hk9 : k < 9 * i := by rwa [hPreLen] at hk
          have hkp : pos0 + k < p + 1 := encBytes_k_lt_p1 hk9
          have hDiv : (pos0 + k) / w < nWords := encBytes_div_lt hkp hP9Le
          rw [hOld5 _ hkp, memBit, pres_buf_eq hPr14 hDisj hDiv]
          change memBit w a1.mem buf (pos0 + k) = _
          rw [hOld1 _ (Nat.add_lt_add_left hk9 pos0), hB.mem]; exact hSl k hk
        have hBitTrue : memBit w a5.mem buf p = true := by
          have hDiv : p / w < nWords := encBytes_div_lt (Nat.lt_succ_self p) hP9Le
          rw [hOld5 p (Nat.lt_succ_self p), memBit, pres_buf_eq hPr14 hDisj hDiv]; exact hB1
        have hByteSl : BufSliceEq w a5.mem buf (p + 1) (BitCodec.encode bs[i]) := by
          rw [bitCodec_encode_uint8_eq]; exact hSl5
        exact bufSliceEq_append hOldPre (by rw [hPreLen]; exact bufSliceEq_cons hBitTrue hByteSl)
      refine ⟨⟨by rw [ha6.fp, hfa5], by rw [ha6.cs, hcs5, ha4.cs, ha3.cs, ha2.cs, hcs1, hB.cs, hcs],
        by rw [ha614]; exact hilt,
        by rw [ha6.regNe 3 (by decide), h53, ha614]; exact encBytes_9_succ pos0 i,
        (ha6_keep 1 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)).trans h1,
        (ha6_keep 2 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)).trans h2,
        (ha6_keep 4 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)).trans h4,
        (ha6_keep 5 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)).trans hW,
        (ha6_keep 6 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)).trans h6,
        (ha6_keep 12 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)).trans h12,
        (ha6_keep 13 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)).trans h13,
        presOutside2_trans hPrA5 (presOutside2_empty_right ha6Pr),
        pres_bufFits ha6Pr hDisj hF5,
        by rw [ha614, ← encBytes_9_succ pos0 i]; exact pres_bufZero ha6Pr hDisj hZ5,
        by rw [ha614]
           have hLen1 : (encBytesPrefix (bs.take (i + 1))).length = 9 * (i + 1) := by
             rw [encBytesPrefix_length, List.length_take, Nat.min_eq_left hilt]
           exact pres_bufSlice ha6Pr hDisj (by rw [hLen1, ← encBytes_9_succ pos0 i, Nat.add_assoc]; exact hP9Le) hSlA5,
        fun k hk => by
          have hDiv : k / w < nWords := encBytes_div_lt (encBytes_k_lt_p1_of_lt hk) hP9Le
          rw [memBit, pres_buf_eq ha6Pr hDisj hDiv]; change memBit w a5.mem buf k = _
          rw [hOld5 k (encBytes_k_lt_p1_of_lt hk), memBit, pres_buf_eq hPr14 hDisj hDiv]; change memBit w a1.mem buf k = _
          rw [hOld1 k (Nat.lt_of_lt_of_le hk (Nat.le_add_right pos0 _)), hB.mem]; exact hOld k hk⟩,
        by rw [ha614]; exact rt_add_sub_lt hilt,
        by rw [ha614]; exact encBytes_step_136 hilt,
        Nat.le_refl _, fun _ hp => hp⟩)
    hInv0 hFn hPC) (by rw [hV.2.2.2.2.2.2.2.2, Nat.sub_zero]) (Nat.le_refl _) (fun _ h => h)

private theorem encBytes_fba_ptr1_lt {fba ptr len : Nat} : fba + (ptr + 1) < fba + (ptr + 2 + len) :=
  Nat.add_lt_add_left (Nat.lt_of_lt_of_le (Nat.add_lt_add_left (by decide : 1 < 2) ptr) (Nat.le_add_right _ len)) fba
private theorem encBytes_ptr1_ne_fp {ptr len fp : Nat} (h : ptr + 2 + len ≤ fp ∨ fp + rtMaxRegs ≤ ptr) :
    ptr + 1 ≠ fp + 12 :=
  h.elim (fun h => Nat.ne_of_lt (Nat.lt_of_lt_of_le (Nat.lt_of_lt_of_le (Nat.add_lt_add_left (by decide : 1 < 2) ptr) (Nat.le_add_right _ len)) (Nat.le_trans h (Nat.le_add_right fp 12))))
    (fun h => Nat.ne_of_gt (Nat.lt_of_lt_of_le (Nat.add_lt_add_left (by decide : 12 < rtMaxRegs) fp) (Nat.le_trans h (Nat.le_succ ptr))))
private theorem encBytes_end_lt {pos n nw : Nat} (h : pos + (n + 1) ≤ nw) : pos + n < nw :=
  Nat.lt_of_lt_of_le (by rw [← Nat.add_assoc]; exact Nat.lt_succ_self (pos + n)) h

/-- Verified spec for `rtEncBytesBody`: encodes `.bytes bs` (`[3, len, b_0, ...]`). -/
def rtEncBytesSpec {w fba csc : Nat} {prog : VMProg} {rt : WireRTIds}
    (hLoad : prog[rt.encBytesId]? = some (compileFunc (rtEncBytesBody w))) (hw : 64 ≤ w)
    (ptr buf pos nWords : Nat) (bs : List UInt8) : SafePureFnSpec w fba csc prog rt.encBytesId :=
  mkRtFnSpec hLoad (stepB := fun _ => 136 * bs.length + 12) (heapB := fun _ => 0)
    (Pre := fun st0 =>
      Fits w (fba + st0.fp + rtMaxRegs) ∧ 3 * st0.callStack.length ≤ csc ∧
      Fits w (fba + (buf + nWords)) ∧ (buf + nWords ≤ st0.fp ∨ st0.fp + rtMaxRegs ≤ buf) ∧
      Fits w (fba + (ptr + 2 + bs.length)) ∧
      (ptr + 2 + bs.length ≤ st0.fp ∨ st0.fp + rtMaxRegs ≤ ptr) ∧
      (ptr + 2 + bs.length ≤ buf ∨ buf + nWords ≤ ptr) ∧
      st0.reg 0 = ptr ∧ st0.reg 1 = buf ∧ st0.reg 2 = pos ∧
      st0.mem (ptr + 1) = bs.length ∧ (∀ i (hi : i < bs.length), st0.mem (ptr + 2 + i) = bs[i].toNat) ∧
      Fits w (pos + (BitCodec.encode bs).length) ∧ pos + (BitCodec.encode bs).length ≤ nWords * w ∧
      BufFits w st0.mem buf nWords ∧ BufZeroTail w st0.mem buf pos nWords)
    (Post := fun st0 mem1 hp1 =>
      hp1 = st0.hp ∧ mem1 (st0.fp + 0) = pos + (BitCodec.encode bs).length ∧
      PresOutside2 st0.mem mem1 st0.fp (st0.fp + rtMaxRegs) buf (buf + nWords) ∧
      BufFits w mem1 buf nWords ∧ BufZeroTail w mem1 buf (pos + (BitCodec.encode bs).length) nWords ∧
      BufSliceEq w mem1 buf pos (BitCodec.encode bs) ∧
      ∀ k < pos, memBit w mem1 buf k = memBit w st0.mem buf k)
    (fun hC st0 h_pat_ hFn hPC => by
      rcases h_pat_ with ⟨hFr, hCS, hBufFit, hDisj, hPtrFit, hPtrFp, hPtrBuf, h0, h1', h2', hLen, hData, hPosF, hPosLe, hFits, hZero⟩
      have hEncLen : (BitCodec.encode bs).length = 9 * bs.length + 1 := encode_bytes_length bs
      rw [hEncLen] at hPosF hPosLe
      refine s_mov (k2 := 136 * bs.length + 11) (h2 := 0) hC hFn hPC hFr hCS (by decide) (by decide) fun s1 h1 hFr hCS hC => ?_
      have hs112 : s1.reg 12 = ptr := h1.regSelf.trans h0
      refine s_load (k2 := 136 * bs.length + 10) (h2 := 0) hC h1.fn h1.pc hFr hCS (by decide) (by decide)
        (by rw [hs112]; exact Nat.lt_trans encBytes_fba_ptr1_lt hPtrFit) fun s2 h2 hFr hCS hC => ?_
      have hs213 : s2.reg 13 = bs.length := by
        rw [h2.regSelf, hs112, h1.memNe _ (encBytes_ptr1_ne_fp hPtrFp), hLen]
      refine s_mov (k2 := 136 * bs.length + 9) (h2 := 0) hC h2.fn h2.pc hFr hCS (by decide) (by decide) fun s3 h3 hFr hCS hC => ?_
      refine s_mov (k2 := 136 * bs.length + 8) (h2 := 0) hC h3.fn h3.pc hFr hCS (by decide) (by decide) fun s4 h4 hFr hCS hC => ?_
      refine s_const (k2 := 136 * bs.length + 7) (h2 := 0) hC h4.fn h4.pc hFr hCS (by decide) (fit15 hw 8) fun s5 h5 hFr hCS hC => ?_
      refine s_const (k2 := 136 * bs.length + 6) (h2 := 0) hC h5.fn h5.pc hFr hCS (by decide) (fit15 hw 0) fun s6 h6 hFr hCS hC => ?_
      refine s_const (k2 := 136 * bs.length + 5) (h2 := 0) hC h6.fn h6.pc hFr hCS (by decide) Nat.lt_two_pow_self fun s7 h7 hFr hCS hC => ?_
      refine s_const (k2 := 136 * bs.length + 4) (h2 := 0) hC h7.fn h7.pc hFr hCS (by decide) (fit15 hw 1) fun s8 h8 hFr hCS hC => ?_
      refine s_const (k2 := 136 * bs.length + 3) (h2 := 0) hC h8.fn h8.pc hFr hCS (by decide) (fit15 hw 0) fun s9 h9 hFr hCS hC => ?_
      have hfp9 : s9.fp = st0.fp := by rw [h9.fp, h8.fp, h7.fp, h6.fp, h5.fp, h4.fp, h3.fp, h2.fp, h1.fp]
      have hhp9 : s9.hp = st0.hp := by rw [h9.hp, h8.hp, h7.hp, h6.hp, h5.hp, h4.hp, h3.hp, h2.hp, h1.hp]
      have hPr9 : PresOutside2 st0.mem s9.mem st0.fp (st0.fp + rtMaxRegs) 0 0 :=
        presOutside2_trans (h1.pres (by decide)) <| presOutside2_trans (by rw [← h1.fp]; exact h2.pres (by decide)) <|
        presOutside2_trans (by rw [← h1.fp, ← h2.fp]; exact h3.pres (by decide)) <|
        presOutside2_trans (by rw [← h1.fp, ← h2.fp, ← h3.fp]; exact h4.pres (by decide)) <|
        presOutside2_trans (by rw [← h1.fp, ← h2.fp, ← h3.fp, ← h4.fp]; exact h5.pres (by decide)) <|
        presOutside2_trans (by rw [← h1.fp, ← h2.fp, ← h3.fp, ← h4.fp, ← h5.fp]; exact h6.pres (by decide)) <|
        presOutside2_trans (by rw [← h1.fp, ← h2.fp, ← h3.fp, ← h4.fp, ← h5.fp, ← h6.fp]; exact h7.pres (by decide)) <|
        presOutside2_trans (by rw [← h1.fp, ← h2.fp, ← h3.fp, ← h4.fp, ← h5.fp, ← h6.fp, ← h7.fp]; exact h8.pres (by decide))
          (by rw [← h1.fp, ← h2.fp, ← h3.fp, ← h4.fp, ← h5.fp, ← h6.fp, ← h7.fp, ← h8.fp]; exact h9.pres (by decide))
      have hs9V : s9.reg 1 = 8 ∧ s9.reg 2 = buf ∧ s9.reg 3 = pos ∧ s9.reg 4 = 0 ∧ s9.reg 5 = w ∧ s9.reg 6 = 1 ∧ s9.reg 12 = ptr ∧ s9.reg 13 = bs.length ∧ s9.reg 14 = 0 :=
        ⟨by rw [h9.regNe 1 (by decide), h8.regNe 1 (by decide), h7.regNe 1 (by decide), h6.regNe 1 (by decide), h5.regSelf],
         by rw [h9.regNe 2 (by decide), h8.regNe 2 (by decide), h7.regNe 2 (by decide), h6.regNe 2 (by decide), h5.regNe 2 (by decide), h4.regSelf, h3.regNe 1 (by decide), h2.regNe 1 (by decide), h1.regNe 1 (by decide), h1'],
         by rw [h9.regNe 3 (by decide), h8.regNe 3 (by decide), h7.regNe 3 (by decide), h6.regNe 3 (by decide), h5.regNe 3 (by decide), h4.regNe 3 (by decide), h3.regSelf, h2.regNe 2 (by decide), h1.regNe 2 (by decide), h2'],
         by rw [h9.regNe 4 (by decide), h8.regNe 4 (by decide), h7.regNe 4 (by decide), h6.regSelf],
         by rw [h9.regNe 5 (by decide), h8.regNe 5 (by decide), h7.regSelf],
         by rw [h9.regNe 6 (by decide), h8.regSelf],
         by rw [h9.regNe 12 (by decide), h8.regNe 12 (by decide), h7.regNe 12 (by decide), h6.regNe 12 (by decide), h5.regNe 12 (by decide), h4.regNe 12 (by decide), h3.regNe 12 (by decide), h2.regNe 12 (by decide), hs112],
         by rw [h9.regNe 13 (by decide), h8.regNe 13 (by decide), h7.regNe 13 (by decide), h6.regNe 13 (by decide), h5.regNe 13 (by decide), h4.regNe 13 (by decide), h3.regNe 13 (by decide), hs213],
         h9.regSelf⟩
      have hData9 : ∀ i (hi : i < bs.length), s9.mem (ptr + 2 + i) = bs[i].toNat := fun i hi => by
        rw [pres_outside_range hPr9 hPtrFp (Or.inr (Nat.zero_le _)) (encBytes_ptr_ge ptr i) (encBytes_ptr_lt hi)]
        exact hData i hi
      refine s_seq (k1 := 136 * bs.length + 2) (h1 := 0) (k2 := 1) (h2 := 0) hC hFr hCS
        (fun hCW => exec_rtEncBytesLoop hCW h9.fn h9.pc hw hCS hFr hBufFit (by rw [hfp9]; exact hDisj)
          hPtrFit (by rw [hfp9]; exact hPtrFp) hPtrBuf hData9 hs9V hPosF hPosLe
          (pres_bufFits hPr9 hDisj hFits) (pres_bufZero hPr9 hDisj hZero))
        fun s10 h_pat_ hFn10 hPC10 hfp10 _ hhp10a hhp10b _ _ _ hFr10 hCS10 hC10 => ?_
      rcases h_pat_ with ⟨hPr10, h103, h106, hF10, hZ10, hSl10, hOld10⟩
      refine e_bin hC10 hFn10 hPC10 hFr10 hCS10 (by decide) (by decide) (by decide)
        (by rw [RAMBinOp.eval, h103, h106, Nat.add_assoc]; exact hPosF) fun s11 h11 => ?_
      have h11Pr : PresOutside2 s10.mem s11.mem st0.fp (st0.fp + rtMaxRegs) 0 0 := by rw [← hfp9, ← hfp10]; exact h11.pres (by decide)
      refine ⟨by rw [h11.hp]; exact (hp_eq_of_sub_zero hhp10a hhp10b).trans hhp9,
        by have hr := h11.regSelf; rw [RAMBinOp.eval, h103, h106] at hr; simp only [VMState.reg, h11.fp, hfp10, hfp9] at hr; rw [hEncLen, ← Nat.add_assoc]; exact hr,
        presOutside2_trans (presOutside2_empty_right hPr9) <| presOutside2_trans (by rw [← hfp9]; exact hPr10) (presOutside2_empty_right h11Pr),
        pres_bufFits h11Pr hDisj hF10,
        fun i hi1 hi2 => pres_bufZero h11Pr hDisj hZ10 i (by rw [hEncLen] at hi1; exact Nat.le_trans (Nat.add_le_add_left (Nat.le_succ _) pos) hi1) hi2,
        by rw [bitCodec_encode_bytes_eq_prefix]
           refine bufSliceEq_append (pres_bufSlice h11Pr hDisj (by rw [encBytesPrefix_length]; exact Nat.le_trans (Nat.add_le_add_left (Nat.le_succ _) pos) hPosLe) hSl10) ?_
           rw [encBytesPrefix_length]
           refine bufSliceEq_cons ?_ (bufSliceEq_nil _ _ _ _)
           exact pres_bufZero h11Pr hDisj hZ10 (pos + 9 * bs.length) (Nat.le_refl _) (encBytes_end_lt hPosLe),
        fun k hk => by
          have hDiv : k / w < nWords := rt_div_lt_of_lt hk hPosLe
          rw [memBit, pres_buf_eq h11Pr hDisj hDiv]; change memBit w s10.mem buf k = _
          rw [hOld10 k hk, memBit, pres_buf_eq hPr9 hDisj hDiv]; rfl⟩)
    (fun _ h => ⟨fit_fp h.1, h.2.1⟩)

private theorem scanBytesLen_fuel_irrel {f1 f2 : Nat} {bs : List Bool}
    (h1 : bs.length ≤ f1) (h2 : bs.length ≤ f2) :
    scanBytesLen f1 bs = scanBytesLen f2 bs := by
  induction f1 generalizing f2 bs with
  | zero =>
      have h0 : bs = [] := List.eq_nil_of_length_eq_zero (Nat.le_zero.mp h1)
      subst h0; cases f2 <;> rfl
  | succ f1' ih =>
      match bs with
      | [] => cases f2 <;> rfl
      | false :: tail =>
          cases f2 with
          | zero => simp at h2
          | succ _ => rfl
      | true :: tail =>
          cases f2 with
          | zero => simp at h2
          | succ f2' =>
              simp only [scanBytesLen]
              split_ifs with hlt
              · rfl
              · congr 1
                exact ih (by simp only [List.length_drop, List.length_cons] at h1 ⊢; exact Nat.le_trans (Nat.sub_le _ _) (Nat.le_of_succ_le_succ h1))
                  (by simp only [List.length_drop, List.length_cons] at h2 ⊢; exact Nat.le_trans (Nat.sub_le _ _) (Nat.le_of_succ_le_succ h2))

private def decBytesRem (bs : List Bool) : Nat :=
  match scanBytesLen bs.length bs with
  | some (_, rest) => bs.length - rest.length
  | none => bs.length

private def decBytesHeap (bs : List Bool) : Nat :=
  match scanBytesLen bs.length bs with
  | some (cnt, _) => cnt + 2
  | none => 0

private theorem scanBytesLen_true_ge8 {tail : List Bool} (h8 : 8 ≤ tail.length) :
    scanBytesLen (true :: tail).length (true :: tail) =
      (scanBytesLen (tail.drop 8).length (tail.drop 8)).map fun (n, r) => (n + 1, r) := by
  simp only [List.length_cons, scanBytesLen, Nat.not_lt.mpr h8, ↓reduceIte]
  congr 1
  exact scanBytesLen_fuel_irrel (by simp only [List.length_drop]; exact Nat.sub_le _ _) (Nat.le_refl _)

private theorem decBytesRem_step_true {tail : List Bool} (h8 : 8 ≤ tail.length) :
    decBytesRem (true :: tail) = decBytesRem (tail.drop 8) + 9 := by
  unfold decBytesRem; rw [scanBytesLen_true_ge8 h8]
  cases h : scanBytesLen (tail.drop 8).length (tail.drop 8) with
  | none => simp only [Option.map_none, List.length_cons, List.length_drop]; rw [show (9 : Nat) = 8 + 1 from rfl, ← Nat.add_assoc, Nat.sub_add_cancel h8]
  | some p =>
      have hp := (scanBytesLen_props h).1
      simp only [Option.map_some, List.length_cons, List.length_drop] at hp ⊢
      have hle : p.2.length ≤ tail.length - 8 := hp ▸ Nat.le_add_left p.2.length _
      conv_lhs => rw [← Nat.sub_add_cancel h8]
      rw [Nat.add_assoc, Nat.sub_add_comm hle]

private theorem decBytesRem_some {bs rest : List Bool} {cnt : Nat}
    (h : scanBytesLen bs.length bs = some (cnt, rest)) : decBytesRem bs = 9 * cnt + 1 := by
  unfold decBytesRem; rw [h]; dsimp only; have hp := (scanBytesLen_props h).1; rw [hp, Nat.add_sub_cancel]

private theorem drop_eq_cons_at {bs : List Bool} {pos : Nat} (h : pos < bs.length) :
    bs.drop pos = bs[pos]'h :: bs.drop (pos + 1) :=
  List.drop_eq_getElem_cons h

private inductive DecBytesP1TailPost (pos1 endPos cnt : Nat) (b : Bool) (st0 st1 : VMState) : Prop where
  | mk :
    st1.hp = st0.hp → PresOutside2 st0.mem st1.mem st0.fp (st0.fp + rtMaxRegs) 0 0 →
    (∀ r, r ≠ 2 → r ≠ 9 → r ≠ 12 → r ≠ 13 → r ≠ 14 → st1.reg r = st0.reg r) →
    (if b = false then st1.reg 13 = 1 ∧ st1.reg 14 = 1 ∧ st1.reg 12 = cnt ∧ st1.reg 2 = pos1
     else if endPos - pos1 < 8 then st1.reg 13 = 1 ∧ st1.reg 14 = 0 ∧ st1.reg 12 = cnt ∧ st1.reg 2 = pos1
     else st1.reg 13 = 0 ∧ st1.reg 14 = 1 ∧ st1.reg 12 = cnt + 1 ∧ st1.reg 2 = pos1 + 8) →
    DecBytesP1TailPost pos1 endPos cnt b st0 st1

private theorem DecBytesP1TailPost.of_mk_pc {pos1 endPos cnt pc' s' : Nat} {b : Bool} {st0 st1 : VMState}
    (h : DecBytesP1TailPost pos1 endPos cnt b st0 st1) :
    DecBytesP1TailPost pos1 endPos cnt b st0 { st1 with pc := pc', steps := s' } := by
  rcases h with ⟨a, c, d, e⟩; exact ⟨a, c, d, e⟩

private theorem exec_rtDecBytesPass1Tail {w fba csc : Nat} {prog : VMProg} {fnId basePC : Nat}
    {pos1 endPos cnt : Nat} {b : Bool} {st0 : VMState}
    (hC : CodeAt prog fnId basePC (compileStmt basePC (.iteEq 9 4 (.const 13 1) (.bin .sub 9 3 2 ;; .iteLt 9 0 (.const 14 0 ;; .const 13 1) (.bin .add 2 2 0 ;; .bin .add 12 12 6)))))
    (hFn : st0.curFn = fnId) (hPC : st0.pc = basePC) (hw : 64 ≤ w)
    (hCS : 3 * st0.callStack.length ≤ csc) (hFr : Fits w (fba + st0.fp + rtMaxRegs))
    (hEndFit : Fits w endPos) (hPos1Le : pos1 ≤ endPos)
    (hV : st0.reg 0 = 8 ∧ st0.reg 2 = pos1 ∧ st0.reg 3 = endPos ∧ st0.reg 4 = 0 ∧ st0.reg 6 = 1 ∧ st0.reg 9 = (if b then 1 else 0) ∧ st0.reg 12 = cnt ∧ st0.reg 13 = 0 ∧ st0.reg 14 = 1)
    (hCntLt : cnt + 1 ≤ endPos) :
    ExecAt w fba csc prog fnId basePC
      (.iteEq 9 4 (.const 13 1) (.bin .sub 9 3 2 ;; .iteLt 9 0 (.const 14 0 ;; .const 13 1) (.bin .add 2 2 0 ;; .bin .add 12 12 6)))
      st0 7 0 (DecBytesP1TailPost pos1 endPos cnt b st0) := by
  obtain ⟨h0, h2, h3, h4, h6, h9, h12, h13, h14⟩ := hV
  refine exec_weaken (s_iteEq (kT := 1) (hT := 0) (kE := 5) (hE := 0) hC hFn hPC hFr hCS (by decide) (by decide)
    (fun _ _ _ h => h.of_mk_pc)
    (fun hbz stT hB hFrT hCST hCT => by
      have hbf : b = false := by cases b <;> simp [h9, h4] at hbz ⊢
      exact e_const hCT hB.fn rfl hFrT hCST (by decide) (fit15 hw 1) fun s1 h1 =>
        ⟨h1.hp.trans hB.hp, by rw [← hB.fp, ← hB.mem]; exact h1.pres (by decide),
         fun r _ _ _ h13' _ => (h1.regNe r h13').trans (hB.reg r),
         by simp only [hbf, ↓reduceIte]
            exact ⟨h1.regSelf, (h1.regNe 14 (by decide)).trans ((hB.reg 14).trans h14),
              (h1.regNe 12 (by decide)).trans ((hB.reg 12).trans h12), (h1.regNe 2 (by decide)).trans ((hB.reg 2).trans h2)⟩⟩)
    (fun hbnz stE hB hFrE hCSE hCE => by
      have hbt : b = true := by cases b <;> simp [h9, h4] at hbnz ⊢
      refine s_bin (k2 := 4) (h2 := 0) hCE hB.fn rfl hFrE hCSE (by decide) (by decide) (by decide)
        (by rw [RAMBinOp.eval, hB.reg 3, hB.reg 2, h3, h2]; exact Nat.lt_of_le_of_lt (Nat.sub_le _ _) hEndFit)
        fun s1 h1 hFr1 hCS1 hC1 => ?_
      have hs19 : s1.reg 9 = endPos - pos1 := by rw [h1.regSelf, RAMBinOp.eval, hB.reg 3, hB.reg 2, h3, h2]
      have hs1_r : ∀ r, r ≠ 9 → s1.reg r = st0.reg r := fun r hr => (h1.regNe r hr).trans (hB.reg r)
      have hs10 : s1.reg 0 = 8 := (hs1_r 0 (by decide)).trans h0
      have hs12 : s1.reg 2 = pos1 := (hs1_r 2 (by decide)).trans h2
      have hs16 : s1.reg 6 = 1 := (hs1_r 6 (by decide)).trans h6
      have hs112 : s1.reg 12 = cnt := (hs1_r 12 (by decide)).trans h12
      have hs113 : s1.reg 13 = 0 := (hs1_r 13 (by decide)).trans h13
      have hs114 : s1.reg 14 = 1 := (hs1_r 14 (by decide)).trans h14
      have hPr1 : PresOutside2 st0.mem s1.mem st0.fp (st0.fp + rtMaxRegs) 0 0 := by rw [← hB.fp, ← hB.mem]; exact h1.pres (by decide)
      have hfp1 : s1.fp = st0.fp := h1.fp.trans hB.fp
      have hhp1 : s1.hp = st0.hp := h1.hp.trans hB.hp
      refine exec_weaken (s_iteLt (kT := 2) (hT := 0) (kE := 2) (hE := 0) hC1 h1.fn h1.pc hFr1 hCS1 (by decide) (by decide)
        (fun _ _ _ h => h.of_mk_pc)
        (fun hlt st2 hB2 hFr2 hCS2 hC2 => by
          have hlt' : endPos - pos1 < 8 := by rwa [hs19, hs10] at hlt
          refine s_const (k2 := 1) (h2 := 0) hC2 hB2.fn rfl hFr2 hCS2 (by decide) (fit15 hw 0) fun s2 h2' hFr2' hCS2' hC2' => ?_
          exact e_const hC2' h2'.fn h2'.pc hFr2' hCS2' (by decide) (fit15 hw 1) fun s3 h3' =>
            ⟨by rw [h3'.hp, h2'.hp, hB2.hp, hhp1],
             presOutside2_trans hPr1 <| presOutside2_trans (by rw [← hfp1, ← hB2.fp, ← hB2.mem]; exact h2'.pres (by decide)) (by rw [← hfp1, ← hB2.fp, ← h2'.fp]; exact h3'.pres (by decide)),
             fun r _ hr9 _ hr13 hr14 => (h3'.regNe r hr13).trans <| (h2'.regNe r hr14).trans <| (hB2.reg r).trans (hs1_r r hr9),
             by simp only [hbt, Bool.true_eq_false, ↓reduceIte, hlt']
                exact ⟨h3'.regSelf, (h3'.regNe 14 (by decide)).trans h2'.regSelf,
                  (h3'.regNe 12 (by decide)).trans ((h2'.regNe 12 (by decide)).trans ((hB2.reg 12).trans hs112)),
                  (h3'.regNe 2 (by decide)).trans ((h2'.regNe 2 (by decide)).trans ((hB2.reg 2).trans hs12))⟩⟩)
        (fun hge st2 hB2 hFr2 hCS2 hC2 => by
          have hge' : ¬ endPos - pos1 < 8 := by rwa [hs19, hs10] at hge
          refine s_bin (k2 := 1) (h2 := 0) hC2 hB2.fn rfl hFr2 hCS2 (by decide) (by decide) (by decide)
            (by rw [RAMBinOp.eval, hB2.reg 2, hB2.reg 0, hs12, hs10]; exact Nat.lt_of_le_of_lt (Nat.add_comm pos1 8 ▸ Nat.add_le_of_le_sub hPos1Le (Nat.le_of_not_lt hge')) hEndFit)
            fun s2 h2' hFr2' hCS2' hC2' => ?_
          have hs212 : s2.reg 12 = cnt := (h2'.regNe 12 (by decide)).trans ((hB2.reg 12).trans hs112)
          have hs26 : s2.reg 6 = 1 := (h2'.regNe 6 (by decide)).trans ((hB2.reg 6).trans hs16)
          exact e_bin hC2' h2'.fn h2'.pc hFr2' hCS2' (by decide) (by decide) (by decide)
            (by rw [RAMBinOp.eval, hs212, hs26]; exact Nat.lt_of_le_of_lt hCntLt hEndFit) fun s3 h3' =>
            ⟨by rw [h3'.hp, h2'.hp, hB2.hp, hhp1],
             presOutside2_trans hPr1 <| presOutside2_trans (by rw [← hfp1, ← hB2.fp, ← hB2.mem]; exact h2'.pres (by decide)) (by rw [← hfp1, ← hB2.fp, ← h2'.fp]; exact h3'.pres (by decide)),
             fun r hr2 hr9 hr12 _ _ => (h3'.regNe r hr12).trans <| (h2'.regNe r hr2).trans <| (hB2.reg r).trans (hs1_r r hr9),
             by simp only [hbt, Bool.true_eq_false, ↓reduceIte, hge']
                exact ⟨(h3'.regNe 13 (by decide)).trans ((h2'.regNe 13 (by decide)).trans ((hB2.reg 13).trans hs113)),
                  (h3'.regNe 14 (by decide)).trans ((h2'.regNe 14 (by decide)).trans ((hB2.reg 14).trans hs114)),
                  by rw [h3'.regSelf, RAMBinOp.eval, hs212, hs26],
                  (h3'.regNe 2 (by decide)).trans <| by rw [h2'.regSelf, RAMBinOp.eval, hB2.reg 2, hB2.reg 0, hs12, hs10]⟩⟩))
        (by split_ifs <;> decide) (by split_ifs <;> decide) (fun _ h => h)))
    (by split_ifs <;> decide) (by split_ifs <;> decide) (fun _ h => h)

private theorem decBytes_cnt1_le {pos pos0 cnt len : Nat} (heq : pos = pos0 + 9 * cnt) (hlt : pos < len) : cnt + 1 ≤ len :=
  Nat.lt_of_le_of_lt (by rw [heq]; exact Nat.le_trans (Nat.le_mul_of_pos_left cnt (by decide : 0 < 9)) (Nat.le_add_left _ pos0)) hlt
private theorem decBytes_pos9_le {pos len : Nat} (hlt : pos < len) (hrem : ¬ len - (pos + 1) < 8) : pos + 1 + 8 ≤ len :=
  Nat.add_comm (pos + 1) 8 ▸ Nat.add_le_of_le_sub hlt (Nat.le_of_not_lt hrem)
private theorem decBytes_meas_lt9 {pos len : Nat} (hlt : pos < len) : len - (pos + 1 + 8) + 1 < len - pos + 1 :=
  Nat.add_assoc pos 1 8 ▸ Nat.add_lt_add_right (Nat.sub_lt_sub_left hlt (Nat.lt_add_of_pos_right (by decide : 0 < 9))) 1
private theorem decBytes_step_15 {r : Nat} : 15 + 2 + (2 * r + 19) ≤ 2 * (r + 9) + 19 := by
  rw [Nat.mul_add, Nat.add_comm (15 + 2), Nat.add_assoc (2 * r), Nat.add_comm 19 (15 + 2), ← Nat.add_assoc]
  exact Nat.add_le_add_right (Nat.add_le_add_left (by decide : 15 + 2 ≤ 2 * 9) (2 * r)) 19

private inductive DecBytesP1Inv (w buf pos0 : Nat) (allBits : List Bool) (st0 st : VMState) : Prop where
  | mk :
    st.fp = st0.fp → st.hp = st0.hp → st.callStack = st0.callStack → st.reg 13 ≤ 1 → st.reg 2 ≤ allBits.length →
    st.reg 0 = 8 → st.reg 1 = buf → st.reg 3 = allBits.length → st.reg 4 = 0 → st.reg 5 = w → st.reg 6 = 1 → st.reg 15 = pos0 →
    PresOutside2 st0.mem st.mem st0.fp (st0.fp + rtMaxRegs) 0 0 →
    (if st.reg 13 = 0 then
      st.reg 14 = 1 ∧ st.reg 2 = pos0 + 9 * st.reg 12 ∧
      (scanBytesLen (allBits.drop (st.reg 2)).length (allBits.drop (st.reg 2))).map (fun p => (st.reg 12 + p.1, p.2)) =
        scanBytesLen (allBits.drop pos0).length (allBits.drop pos0)
     else match scanBytesLen (allBits.drop pos0).length (allBits.drop pos0) with
      | some (cnt, _) => st.reg 14 = 1 ∧ st.reg 12 = cnt
      | none => st.reg 14 = 0) →
    DecBytesP1Inv w buf pos0 allBits st0 st

private theorem DecBytesP1Inv.iff_mk_pc {w buf pos0 pc' s' : Nat} {allBits : List Bool} {st0 st : VMState} :
    DecBytesP1Inv w buf pos0 allBits st0 { st with pc := pc', steps := s' } ↔ DecBytesP1Inv w buf pos0 allBits st0 st :=
  ⟨fun h => by rcases h with ⟨a,b,c,d,e,f,g,i,j,k,l,m,n,o⟩; exact ⟨a,b,c,d,e,f,g,i,j,k,l,m,n,o⟩,
   fun h => by rcases h with ⟨a,b,c,d,e,f,g,i,j,k,l,m,n,o⟩; exact ⟨a,b,c,d,e,f,g,i,j,k,l,m,n,o⟩⟩

private inductive DecBytesP1Post (w buf pos0 : Nat) (allBits : List Bool) (st0 st1 : VMState) : Prop where
  | mk :
    st1.hp = st0.hp → PresOutside2 st0.mem st1.mem st0.fp (st0.fp + rtMaxRegs) 0 0 →
    st1.reg 0 = 8 → st1.reg 1 = buf → st1.reg 5 = w → st1.reg 6 = 1 → st1.reg 15 = pos0 →
    (match scanBytesLen (allBits.drop pos0).length (allBits.drop pos0) with
     | some (cnt, _) => st1.reg 14 = 1 ∧ st1.reg 12 = cnt
     | none => st1.reg 14 = 0) →
    DecBytesP1Post w buf pos0 allBits st0 st1

private theorem DecBytesP1Post.of_mk_pc {w buf pos0 pc' s' : Nat} {allBits : List Bool} {st0 st1 : VMState}
    (h : DecBytesP1Post w buf pos0 allBits st0 st1) :
    DecBytesP1Post w buf pos0 allBits st0 { st1 with pc := pc', steps := s' } := by
  rcases h with ⟨a,b,c,d,e,f,g,i⟩; exact ⟨a,b,c,d,e,f,g,i⟩

private theorem exec_rtDecBytesPass1 {w fba csc : Nat} {prog : VMProg} {fnId basePC : Nat}
    {buf pos0 nWords : Nat} {allBits : List Bool} {st0 : VMState}
    (hC : CodeAt prog fnId basePC (compileStmt basePC (.whileNeq 13 6 (.iteLt 2 3 (readBitCore ;; .bin .add 2 2 6 ;; .iteEq 9 4 (.const 13 1) (.bin .sub 9 3 2 ;; .iteLt 9 0 (.const 14 0 ;; .const 13 1) (.bin .add 2 2 0 ;; .bin .add 12 12 6))) (.const 14 0 ;; .const 13 1)))))
    (hFn : st0.curFn = fnId) (hPC : st0.pc = basePC) (hw : 64 ≤ w)
    (hCS : 3 * st0.callStack.length ≤ csc) (hFr : Fits w (fba + st0.fp + rtMaxRegs))
    (hBufFit : Fits w (fba + (buf + nWords))) (hDisj : buf + nWords ≤ st0.fp ∨ st0.fp + rtMaxRegs ≤ buf)
    (hV : st0.reg 0 = 8 ∧ st0.reg 1 = buf ∧ st0.reg 2 = pos0 ∧ st0.reg 3 = allBits.length ∧ st0.reg 4 = 0 ∧ st0.reg 5 = w ∧ st0.reg 6 = 1 ∧ st0.reg 12 = 0 ∧ st0.reg 13 = 0 ∧ st0.reg 14 = 1 ∧ st0.reg 15 = pos0)
    (hPosLe : pos0 ≤ allBits.length) (hAllLen : allBits.length ≤ nWords * w) (hEndFit : Fits w allBits.length)
    (hFits : BufFits w st0.mem buf nWords) (hSlice : BufSliceEq w st0.mem buf 0 allBits) :
    ExecAt w fba csc prog fnId basePC
      (.whileNeq 13 6 (.iteLt 2 3 (readBitCore ;; .bin .add 2 2 6 ;; .iteEq 9 4 (.const 13 1) (.bin .sub 9 3 2 ;; .iteLt 9 0 (.const 14 0 ;; .const 13 1) (.bin .add 2 2 0 ;; .bin .add 12 12 6))) (.const 14 0 ;; .const 13 1)))
      st0 (2 * decBytesRem (allBits.drop pos0) + 19) 0 (DecBytesP1Post w buf pos0 allBits st0) := by
  have hInv0 : DecBytesP1Inv w buf pos0 allBits st0 st0 := ⟨rfl, rfl, rfl, by rw [hV.2.2.2.2.2.2.2.2.1]; decide, by rw [hV.2.2.1]; exact hPosLe,
    hV.1, hV.2.1, hV.2.2.2.1, hV.2.2.2.2.1, hV.2.2.2.2.2.1, hV.2.2.2.2.2.2.1, hV.2.2.2.2.2.2.2.2.2.2,
    presOutside2_refl _ _ _ _ _,
    by simp only [hV.2.2.2.2.2.2.2.2.1, ↓reduceIte, hV.2.2.2.2.2.2.2.2.2.1, hV.2.2.2.2.2.2.2.1, hV.2.2.1, Nat.mul_zero, Nat.add_zero, true_and]
       cases h : scanBytesLen (allBits.drop pos0).length (allBits.drop pos0) <;> simp⟩
  refine exec_weaken (s_whileNeq_b (DecBytesP1Inv w buf pos0 allBits st0)
    (fun st => if st.reg 13 = 1 then 0 else (allBits.length - st.reg 2) + 1)
    (fun st => if st.reg 13 = 1 then 1 else 2 * decBytesRem (allBits.drop (st.reg 2)) + 19) (fun _ => 0)
    (fun _ => DecBytesP1Post w buf pos0 allBits st0)
    (fun _ _ _ => DecBytesP1Inv.iff_mk_pc) (fun _ _ _ => rfl) (fun _ _ _ => rfl) (fun _ _ _ => rfl)
    (fun _ _ _ _ => Iff.rfl) (fun _ _ _ _ h => h.of_mk_pc) hC
    (fun st hI => by rcases hI with ⟨hfp, _, hcs, _⟩; exact ⟨by rw [hfp]; exact fit_fp hFr, by rw [hcs]; exact hCS, by rw [hfp]; exact fit_r hFr 13, by rw [hfp]; exact fit_r hFr 6⟩)
    (fun st hI heq => by
      rcases hI with ⟨_, hhp, _, _, _, h0, h1, _, _, h5, h6, h15, hPr, hCond⟩
      have h13 : st.reg 13 = 1 := heq.trans h6
      simp only [h13, ↓reduceIte, (by decide : (1 : Nat) ≠ 0)] at hCond ⊢
      exact ⟨Nat.le_refl _, hhp, hPr, h0, h1, h5, h6, h15, hCond⟩)
    (fun st hI hne => by
      rcases hI with ⟨hfp, hhp, hcs, h13le, hpLe, h0, h1, hEnd, h4, hW, h6, h15, hPr, hCond⟩
      have h13z : st.reg 13 = 0 := decNat_reg13_zero h13le (by rwa [h6] at hne)
      simp only [h13z, ↓reduceIte] at hCond; obtain ⟨h14, hPosEq, hScanEq⟩ := hCond
      set pos := st.reg 2; set cnt := st.reg 12
      refine ⟨15, 0, fun stB hB hCB => ?_⟩
      refine exec_weaken (s_iteLt (kT := 14) (hT := 0) (kE := 2) (hE := 0) hCB hB.fn rfl
        (by rw [hB.fp, hfp]; exact hFr) (by rw [hB.cs, hcs]; exact hCS) (by decide) (by decide)
        (fun _ _ _ h => WhileStepPlain.of_mk_pc (fun _ _ _ => DecBytesP1Inv.iff_mk_pc) (fun _ _ _ => rfl) (fun _ _ _ => rfl) (fun _ _ _ => rfl) (fun _ _ _ _ => Iff.rfl) h)
        (fun hlt stT hBT hFrT hCST hCT => by
          have hB_r : ∀ r, stT.reg r = st.reg r := fun r => (hBT.reg r).trans (hB.reg r)
          have hfpT : stT.fp = st0.fp := hBT.fp.trans (hB.fp.trans hfp)
          have hhpT : stT.hp = st0.hp := hBT.hp.trans (hB.hp.trans hhp)
          have hcsT : stT.callStack = st0.callStack := hBT.cs.trans (hB.cs.trans hcs)
          have hmemT : stT.mem = st.mem := hBT.mem.trans hB.mem
          have hlt' : pos < allBits.length := by rw [hB.reg 2, hB.reg 3, hEnd] at hlt; exact hlt
          have hDrop1 := drop_eq_cons_at hlt'
          set b := allBits[pos]'hlt'
          refine s_seq (k1 := 6) (h1 := 0) (k2 := 8) (h2 := 0) hCT hFrT hCST
            (fun hCR => exec_readBitCore (pos := pos) hCR hBT.fn rfl (Nat.lt_of_lt_of_le (by decide) hw) hCST hFrT hBufFit (by rw [hfpT]; exact hDisj)
              ⟨(hB_r 1).trans h1, hB_r 2, (hB_r 5).trans hW, (hB_r 6).trans h6⟩ (Nat.lt_of_lt_of_le hlt' hAllLen) (Nat.lt_trans hlt' hEndFit)
              (by rw [hmemT]; exact pres_bufFits hPr hDisj hFits))
            fun a1 hA1 hFn1 hPC1 hfp1 hcs1 hhp1a hhp1b _ _ _ hFr1 hCS1 hC1 => ?_
          rcases hA1 with ⟨hPr1, hRg1, hBit1⟩
          have hfa1 : a1.fp = st0.fp := hfp1.trans hfpT
          have hhp1 : a1.hp = st0.hp := (hp_eq_of_sub_zero hhp1a hhp1b).trans hhpT
          have hPrA1 : PresOutside2 st0.mem a1.mem st0.fp (st0.fp + rtMaxRegs) 0 0 := presOutside2_trans hPr (by rw [← hfpT, ← hmemT]; exact hPr1)
          have ha19 : a1.reg 9 = if b then 1 else 0 := by
            have hmb : memBit w stT.mem buf pos = b := by
              rw [hmemT, memBit, pres_buf_eq hPr hDisj (Nat.div_lt_of_lt_mul (by rw [Nat.mul_comm]; exact Nat.lt_of_lt_of_le hlt' hAllLen))]
              simpa [memBit] using hSlice pos hlt'
            rw [hBit1, hmb]
          have ha12 : a1.reg 2 = pos := (hRg1 2 (by decide) (by decide) (by decide)).trans (hB_r 2)
          have ha16 : a1.reg 6 = 1 := (hRg1 6 (by decide) (by decide) (by decide)).trans ((hB_r 6).trans h6)
          refine s_bin (k2 := 7) (h2 := 0) hC1 hFn1 hPC1 hFr1 hCS1 (by decide) (by decide) (by decide)
            (by rw [RAMBinOp.eval, ha12, ha16]; exact Nat.lt_of_le_of_lt hlt' hEndFit) fun a2 ha2 hFr2 hCS2 hC2 => ?_
          have hfa2 : a2.fp = st0.fp := ha2.fp.trans hfa1
          have hcs2 : a2.callStack = st0.callStack := by rw [ha2.cs, hcs1, hcsT]
          have hhp2 : a2.hp = st0.hp := ha2.hp.trans hhp1
          have hPrA2 : PresOutside2 st0.mem a2.mem st0.fp (st0.fp + rtMaxRegs) 0 0 := presOutside2_trans hPrA1 (by rw [← hfa1]; exact ha2.pres (by decide))
          have ha2_keep : ∀ r, r ≠ 2 → r ≠ 9 → r ≠ 10 → r ≠ 11 → a2.reg r = st.reg r := fun r h2' h9 h10 h11 =>
            (ha2.regNe r h2').trans ((hRg1 r h9 h10 h11).trans (hB_r r))
          have ha22 : a2.reg 2 = pos + 1 := by rw [ha2.regSelf, RAMBinOp.eval, ha12, ha16]
          have ha29 : a2.reg 9 = if b then 1 else 0 := (ha2.regNe 9 (by decide)).trans ha19
          refine exec_map (exec_rtDecBytesPass1Tail (pos1 := pos + 1) (endPos := allBits.length) (cnt := cnt) (b := b) hC2 ha2.fn ha2.pc hw hCS2 hFr2 hEndFit hlt'
              ⟨(ha2_keep 0 (by decide) (by decide) (by decide) (by decide)).trans h0, ha22,
               (ha2_keep 3 (by decide) (by decide) (by decide) (by decide)).trans hEnd,
               (ha2_keep 4 (by decide) (by decide) (by decide) (by decide)).trans h4,
               (ha2_keep 6 (by decide) (by decide) (by decide) (by decide)).trans h6, ha29,
               ha2_keep 12 (by decide) (by decide) (by decide) (by decide),
               (ha2_keep 13 (by decide) (by decide) (by decide) (by decide)).trans h13z,
               (ha2_keep 14 (by decide) (by decide) (by decide) (by decide)).trans h14⟩ (decBytes_cnt1_le hPosEq hlt'))
            (Nat.le_refl _) (Nat.le_refl _) fun a3 h_pat_ hfp3 hcs3 => ?_
          rcases h_pat_ with ⟨hhp3, hPr3, hRg3, hTail⟩
          have hRg3s : ∀ r, r ≠ 2 → r ≠ 9 → r ≠ 10 → r ≠ 11 → r ≠ 12 → r ≠ 13 → r ≠ 14 → a3.reg r = st.reg r :=
            fun r h2' h9 h10 h11 h12' h13' h14' => (hRg3 r h2' h9 h12' h13' h14').trans (ha2_keep r h2' h9 h10 h11)
          have hPrAll : PresOutside2 st0.mem a3.mem st0.fp (st0.fp + rtMaxRegs) 0 0 := presOutside2_trans hPrA2 (by rw [← hfa2]; exact hPr3)
          have h3_0 : a3.reg 0 = 8 := (hRg3s 0 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)).trans h0
          have h3_1 : a3.reg 1 = buf := (hRg3s 1 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)).trans h1
          have h3_3 : a3.reg 3 = allBits.length := (hRg3s 3 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)).trans hEnd
          have h3_4 : a3.reg 4 = 0 := (hRg3s 4 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)).trans h4
          have h3_5 : a3.reg 5 = w := (hRg3s 5 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)).trans hW
          have h3_6 : a3.reg 6 = 1 := (hRg3s 6 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)).trans h6
          have h3_15 : a3.reg 15 = pos0 := (hRg3s 15 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)).trans h15
          cases hb : b
          · simp only [hb, ↓reduceIte] at hTail; obtain ⟨h313, h314, h312, h32⟩ := hTail
            have hResS : scanBytesLen (allBits.drop pos0).length (allBits.drop pos0) = some (cnt, allBits.drop (pos + 1)) := by
              rw [← hScanEq, hDrop1, hb]; simp [scanBytesLen]
            refine ⟨⟨hfp3.trans hfa2, hhp3.trans hhp2, hcs3.trans hcs2, by rw [h313],
              by rw [h32]; exact hlt', h3_0, h3_1, h3_3, h3_4, h3_5, h3_6, h3_15, hPrAll,
              by rw [h313]; simp only [(by decide : (1 : Nat) ≠ 0), ↓reduceIte, hResS]; exact ⟨h314, h312⟩⟩,
              by rw [h313, h13z]; simp, by rw [h313, h13z]; simp, Nat.le_refl _, fun _ hp => hp⟩
          · rw [hb] at hTail; simp only [Bool.true_eq_false, ↓reduceIte] at hTail
            by_cases hrem : allBits.length - (pos + 1) < 8
            · simp only [hrem, ↓reduceIte] at hTail; obtain ⟨h313, h314, _, h32⟩ := hTail
              have hResN : scanBytesLen (allBits.drop pos0).length (allBits.drop pos0) = none := by
                rw [← hScanEq, hDrop1, hb]; simp [scanBytesLen, hrem]
              refine ⟨⟨hfp3.trans hfa2, hhp3.trans hhp2, hcs3.trans hcs2, by rw [h313],
                by rw [h32]; exact hlt', h3_0, h3_1, h3_3, h3_4, h3_5, h3_6, h3_15, hPrAll,
                by rw [h313]; simp only [(by decide : (1 : Nat) ≠ 0), ↓reduceIte, hResN]; exact h314⟩,
                by rw [h313, h13z]; simp, by rw [h313, h13z]; simp, Nat.le_refl _, fun _ hp => hp⟩
            · simp only [hrem, ↓reduceIte] at hTail; obtain ⟨h313, h314, h312, h32⟩ := hTail
              have hTailLen : 8 ≤ (allBits.drop (pos + 1)).length := by rw [List.length_drop]; exact Nat.le_of_not_lt hrem
              have hDrop9 : (allBits.drop (pos + 1)).drop 8 = allBits.drop (pos + 1 + 8) := by rw [List.drop_drop]
              have hScanNext : (scanBytesLen (allBits.drop (pos + 1 + 8)).length (allBits.drop (pos + 1 + 8))).map (fun p => (cnt + 1 + p.1, p.2)) =
                  scanBytesLen (allBits.drop pos0).length (allBits.drop pos0) := by
                rw [← hScanEq, hDrop1, hb, scanBytesLen_true_ge8 hTailLen, hDrop9, Option.map_map]
                congr 1; funext p; exact Prod.ext (by dsimp only [Function.comp]; rw [Nat.add_assoc, Nat.add_comm 1 p.1]) rfl
              have hRemStep : decBytesRem (allBits.drop pos) = decBytesRem (allBits.drop (pos + 1 + 8)) + 9 := by
                rw [hDrop1, hb, decBytesRem_step_true hTailLen, hDrop9]
              refine ⟨⟨hfp3.trans hfa2, hhp3.trans hhp2, hcs3.trans hcs2, by rw [h313]; exact Nat.zero_le _,
                by rw [h32]; exact decBytes_pos9_le hlt' hrem, h3_0, h3_1, h3_3, h3_4, h3_5, h3_6, h3_15, hPrAll,
                by rw [h313]; simp only [↓reduceIte]
                   exact ⟨h314, by rw [h32, h312, hPosEq]; exact encBytes_9_succ pos0 cnt, by rw [h32, h312]; exact hScanNext⟩⟩,
                by rw [h313, h13z]; simp only [(by decide : (0 : Nat) ≠ 1), ↓reduceIte]; rw [h32]; exact decBytes_meas_lt9 hlt',
                by rw [h313, h13z]; simp only [(by decide : (0 : Nat) ≠ 1), ↓reduceIte]; rw [h32, hRemStep]; exact decBytes_step_15,
                Nat.le_refl _, fun _ hp => hp⟩)
        (fun hge stE hBE hFrE hCSE hCE => by
          have hge' : allBits.length ≤ pos := Nat.le_of_not_lt (by rwa [hB.reg 2, hB.reg 3, hEnd] at hge)
          have hE_r : ∀ r, stE.reg r = st.reg r := fun r => (hBE.reg r).trans (hB.reg r)
          have hfpE : stE.fp = st0.fp := hBE.fp.trans (hB.fp.trans hfp)
          have hResN : scanBytesLen (allBits.drop pos0).length (allBits.drop pos0) = none := by
            rw [← hScanEq, List.drop_eq_nil_of_le hge']; rfl
          refine s_const (k2 := 1) (h2 := 0) hCE hBE.fn rfl hFrE hCSE (by decide) (fit15 hw 0) fun a1 ha1 hFr1 hCS1 hC1 => ?_
          refine e_const hC1 ha1.fn ha1.pc hFr1 hCS1 (by decide) (fit15 hw 1) fun a2 ha2 => ?_
          have ha2_keep : ∀ r, r ≠ 13 → r ≠ 14 → a2.reg r = st.reg r := fun r h13' h14' => (ha2.regNe r h13').trans ((ha1.regNe r h14').trans (hE_r r))
          refine ⟨⟨by rw [ha2.fp, ha1.fp, hfpE], by rw [ha2.hp, ha1.hp, hBE.hp, hB.hp, hhp], by rw [ha2.cs, ha1.cs, hBE.cs, hB.cs, hcs],
            by rw [ha2.regSelf], by rw [ha2_keep 2 (by decide) (by decide)]; exact hpLe,
            (ha2_keep 0 (by decide) (by decide)).trans h0, (ha2_keep 1 (by decide) (by decide)).trans h1,
            (ha2_keep 3 (by decide) (by decide)).trans hEnd, (ha2_keep 4 (by decide) (by decide)).trans h4,
            (ha2_keep 5 (by decide) (by decide)).trans hW, (ha2_keep 6 (by decide) (by decide)).trans h6,
            (ha2_keep 15 (by decide) (by decide)).trans h15,
            presOutside2_trans hPr <| presOutside2_trans (by rw [← hfpE, ← hB.mem, ← hBE.mem]; exact ha1.pres (by decide)) (by rw [← hfpE, ← ha1.fp]; exact ha2.pres (by decide)),
            by rw [ha2.regSelf]; simp only [(by decide : (1 : Nat) ≠ 0), ↓reduceIte, hResN]; rw [ha2.regNe 14 (by decide), ha1.regSelf]⟩,
            by rw [ha2.regSelf, h13z]; simp, by rw [ha2.regSelf, h13z]; simp, Nat.le_refl _, fun _ hp => hp⟩))
        (by split_ifs <;> decide) (by split_ifs <;> decide) (fun _ h => h))
    hInv0 hFn hPC) (by rw [hV.2.2.2.2.2.2.2.2.1, hV.2.2.1]; simp) (Nat.le_refl _) (fun _ h => h)

private theorem decB2_p1_le {pos0 i cnt len : Nat} (hi : i < cnt) (h : pos0 + 9 * cnt + 1 ≤ len) : pos0 + 9 * i + 1 ≤ len :=
  Nat.le_trans (Nat.add_le_add_right (Nat.add_le_add_left (Nat.mul_le_mul_left 9 (Nat.le_of_lt hi)) pos0) 1) h
private theorem decB2_p9_le {pos0 i cnt len : Nat} (hi : i < cnt) (h : pos0 + 9 * cnt + 1 ≤ len) : pos0 + 9 * i + 1 + 8 ≤ len :=
  Nat.le_trans (by rw [Nat.add_assoc (pos0 + 9 * i), Nat.add_assoc pos0, ← Nat.mul_succ]; exact Nat.le_trans (Nat.add_le_add_left (Nat.mul_le_mul_left 9 hi) pos0) (Nat.le_succ _)) h
private theorem decB2_ptr_i_lt {fba ptr i cnt : Nat} (hi : i < cnt) : ptr + i < fba + (ptr + (cnt + 2)) :=
  Nat.lt_of_lt_of_le (Nat.add_lt_add_left (Nat.lt_of_lt_of_le hi (Nat.le_add_right cnt 2)) ptr) (Nat.le_add_left _ fba)
private theorem decB2_fba_ptr_i2_lt {fba ptr i cnt : Nat} (hi : i < cnt) : fba + (ptr + i + 2) < fba + (ptr + (cnt + 2)) :=
  Nat.add_lt_add_left (by rw [Nat.add_assoc]; exact Nat.add_lt_add_left (Nat.add_lt_add_right hi 2) ptr) fba
private theorem decB2_fp_ne_ptr2 {ptr i cnt fp r : Nat} (h : ptr + (cnt + 2) ≤ fp ∨ fp + rtMaxRegs ≤ ptr)
    (hi : i < cnt) (hr : r < rtMaxRegs) : fp + r ≠ ptr + i + 2 :=
  h.elim (fun h => Nat.ne_of_gt (Nat.lt_of_lt_of_le (by rw [Nat.add_assoc]; exact Nat.add_lt_add_left (Nat.add_lt_add_right hi 2) ptr) (Nat.le_trans h (Nat.le_add_right fp r))))
    (fun h => Nat.ne_of_lt (Nat.lt_of_lt_of_le (Nat.add_lt_add_left hr fp) (Nat.le_trans h (Nat.le_trans (Nat.le_add_right ptr i) (Nat.le_add_right _ 2)))))
private theorem decB2_i1_le {fba ptr i cnt : Nat} (hi : i < cnt) : i + 1 ≤ fba + (ptr + (cnt + 2)) :=
  Nat.le_trans hi (Nat.le_trans (Nat.le_add_right cnt 2) (Nat.le_trans (Nat.le_add_left _ ptr) (Nat.le_add_left _ fba)))
private theorem decB2_ptr_ne_fp {a ptr cnt fp r : Nat} (h : ptr + (cnt + 2) ≤ fp ∨ fp + rtMaxRegs ≤ ptr)
    (ha1 : ptr ≤ a) (ha2 : a < ptr + (cnt + 2)) (hr : r < rtMaxRegs) : a ≠ fp + r :=
  h.elim (fun h => Nat.ne_of_lt (Nat.lt_of_lt_of_le ha2 (Nat.le_trans h (Nat.le_add_right fp r))))
    (fun h => Nat.ne_of_gt (Nat.lt_of_lt_of_le (Nat.add_lt_add_left hr fp) (Nat.le_trans h ha1)))
private theorem decB2_out_ne_ptr2 {a ptr i cnt : Nat} (ha : a < ptr ∨ ptr + (cnt + 2) ≤ a) (hi : i < cnt) : a ≠ ptr + i + 2 :=
  ha.elim (fun h => Nat.ne_of_lt (Nat.lt_of_lt_of_le h (Nat.le_trans (Nat.le_add_right ptr i) (Nat.le_add_right _ 2))))
    (fun h => Nat.ne_of_gt (Nat.lt_of_lt_of_le (by rw [Nat.add_assoc]; exact Nat.add_lt_add_left (Nat.add_lt_add_right hi 2) ptr) h))
private theorem decB2_ptr_lt (ptr cnt : Nat) : ptr < ptr + (cnt + 2) :=
  Nat.lt_add_of_pos_right (Nat.add_pos_right cnt (by decide : 0 < 2))
private theorem decB2_ptr_ne_i2 (ptr i : Nat) : ptr ≠ ptr + i + 2 :=
  Nat.ne_of_lt (Nat.lt_of_le_of_lt (Nat.le_add_right ptr i) (Nat.lt_add_of_pos_right (by decide : 0 < 2)))
private theorem decB2_ptr1_lt (ptr cnt : Nat) : ptr + 1 < ptr + (cnt + 2) :=
  Nat.add_lt_add_left (Nat.lt_of_lt_of_le (by decide : 1 < 2) (Nat.le_add_left 2 cnt)) ptr
private theorem decB2_ptr1_ne_i2 (ptr i : Nat) : ptr + 1 ≠ ptr + i + 2 :=
  Nat.ne_of_lt (by rw [Nat.add_assoc]; exact Nat.add_lt_add_left (Nat.lt_of_lt_of_le (by decide : 1 < 2) (Nat.le_add_left 2 i)) ptr)
private theorem decB2_ptr2j_lt {ptr j cnt : Nat} (hj : j < cnt) : ptr + 2 + j < ptr + (cnt + 2) := by
  rw [Nat.add_assoc, Nat.add_comm 2 j]; exact Nat.add_lt_add_left (Nat.add_lt_add_right hj 2) ptr
private theorem decB2_ptr2j_ne {ptr j i : Nat} (h : j ≠ i) : ptr + 2 + j ≠ ptr + i + 2 :=
  fun heq => h (Nat.add_left_cancel (Nat.add_right_cancel (Nat.add_right_comm ptr j 2 ▸ heq)))
private theorem decB2_step_106 {cnt i : Nat} (h : i < cnt) : 104 + 2 + (106 * (cnt - (i + 1)) + 2) ≤ 106 * (cnt - i) + 2 :=
  step_mul_dec_r h (Nat.le_refl 106)
private theorem decB2F_cnt2_le {fba hp cnt : Nat} : cnt + 2 ≤ fba + (hp + (cnt + 2)) :=
  Nat.le_trans (Nat.le_add_left _ hp) (Nat.le_add_left _ fba)
private theorem decB2F_fba_hp_lt {fba hp cnt : Nat} : fba + hp < fba + (hp + (cnt + 2)) :=
  Nat.add_lt_add_left (decB2_ptr_lt hp cnt) fba
private theorem decB2F_fba_hp1_lt {fba hp cnt : Nat} : fba + (hp + 1) < fba + (hp + (cnt + 2)) :=
  Nat.add_lt_add_left (decB2_ptr1_lt hp cnt) fba
private theorem decB2F_out_ne_hp {a hp cnt : Nat} (h : a < hp ∨ hp + (cnt + 2) ≤ a) : a ≠ hp :=
  h.elim Nat.ne_of_lt (fun h => Nat.ne_of_gt (Nat.lt_of_lt_of_le (decB2_ptr_lt hp cnt) h))
private theorem decB2F_out_ne_hp1 {a hp cnt : Nat} (h : a < hp ∨ hp + (cnt + 2) ≤ a) : a ≠ hp + 1 :=
  h.elim (fun h => Nat.ne_of_lt (Nat.lt_trans h (Nat.lt_succ_self hp))) (fun h => Nat.ne_of_gt (Nat.lt_of_lt_of_le (decB2_ptr1_lt hp cnt) h))
private theorem decB2F_hp_assoc (hp cnt : Nat) : hp + 2 + cnt ≤ hp + (cnt + 2) := by
  rw [Nat.add_assoc, Nat.add_comm 2 cnt]
private theorem decB2F_cnt_le_end {pos0 cnt len : Nat} (h : pos0 + 9 * cnt + 1 ≤ len) : cnt ≤ len :=
  Nat.le_trans (Nat.le_trans (Nat.le_mul_of_pos_left cnt (by decide : 0 < 9)) (Nat.le_trans (Nat.le_add_left _ pos0) (Nat.le_succ _))) h

private inductive DecBytesP2Inv (w buf pos0 ptr cnt : Nat) (allBits : List Bool) (st0 st : VMState) : Prop where
  | mk :
    st.fp = st0.fp → st.hp = st0.hp → st.callStack = st0.callStack → st.reg 14 ≤ cnt →
    st.reg 2 = pos0 + 9 * st.reg 14 → st.reg 0 = 8 → st.reg 1 = buf → st.reg 5 = w →
    st.reg 6 = 1 → st.reg 12 = cnt → st.reg 13 = ptr →
    PresOutside2 st0.mem st.mem st0.fp (st0.fp + rtMaxRegs) ptr (ptr + (cnt + 2)) →
    st.mem ptr = 3 → st.mem (ptr + 1) = cnt →
    (∀ j < st.reg 14, st.mem (ptr + 2 + j) = bitsToNat ((allBits.drop (pos0 + 9 * j + 1)).take 8)) →
    DecBytesP2Inv w buf pos0 ptr cnt allBits st0 st

private theorem DecBytesP2Inv.iff_mk_pc {w buf pos0 ptr cnt pc' s' : Nat} {allBits : List Bool} {st0 st : VMState} :
    DecBytesP2Inv w buf pos0 ptr cnt allBits st0 { st with pc := pc', steps := s' } ↔ DecBytesP2Inv w buf pos0 ptr cnt allBits st0 st :=
  ⟨fun h => by rcases h with ⟨a,b,c,d,e,f,g,i,j,k,l,m,n,o,p⟩; exact ⟨a,b,c,d,e,f,g,i,j,k,l,m,n,o,p⟩,
   fun h => by rcases h with ⟨a,b,c,d,e,f,g,i,j,k,l,m,n,o,p⟩; exact ⟨a,b,c,d,e,f,g,i,j,k,l,m,n,o,p⟩⟩

private inductive DecBytesP2Post (pos0 ptr cnt : Nat) (allBits : List Bool) (st0 st1 : VMState) : Prop where
  | mk :
    st1.hp = st0.hp → PresOutside2 st0.mem st1.mem st0.fp (st0.fp + rtMaxRegs) ptr (ptr + (cnt + 2)) →
    st1.reg 2 = pos0 + 9 * cnt → st1.reg 6 = 1 → st1.reg 13 = ptr →
    st1.mem ptr = 3 → st1.mem (ptr + 1) = cnt →
    (∀ j < cnt, st1.mem (ptr + 2 + j) = bitsToNat ((allBits.drop (pos0 + 9 * j + 1)).take 8)) →
    DecBytesP2Post pos0 ptr cnt allBits st0 st1

private theorem DecBytesP2Post.of_mk_pc {pos0 ptr cnt pc' s' : Nat} {allBits : List Bool} {st0 st1 : VMState}
    (h : DecBytesP2Post pos0 ptr cnt allBits st0 st1) :
    DecBytesP2Post pos0 ptr cnt allBits st0 { st1 with pc := pc', steps := s' } := by
  rcases h with ⟨a,b,c,d,e,f,g,i⟩; exact ⟨a,b,c,d,e,f,g,i⟩

private theorem exec_rtDecBytesPass2 {w fba csc : Nat} {prog : VMProg} {fnId basePC : Nat}
    {buf pos0 nWords ptr cnt : Nat} {allBits : List Bool} {st0 : VMState}
    (hC : CodeAt prog fnId basePC (compileStmt basePC (.whileLt 14 12 (.bin .add 2 2 6 ;; readKBitsCore ;; .bin .add 15 13 14 ;; .store 15 2 7 ;; .bin .add 14 14 6))))
    (hFn : st0.curFn = fnId) (hPC : st0.pc = basePC) (hw : 64 ≤ w)
    (hCS : 3 * st0.callStack.length ≤ csc) (hFr : Fits w (fba + st0.fp + rtMaxRegs))
    (hBufFit : Fits w (fba + (buf + nWords))) (hDisj : buf + nWords ≤ st0.fp ∨ st0.fp + rtMaxRegs ≤ buf)
    (hPtrFit : Fits w (fba + (ptr + (cnt + 2))))
    (hPtrFp : ptr + (cnt + 2) ≤ st0.fp ∨ st0.fp + rtMaxRegs ≤ ptr)
    (hPtrBuf : ptr + (cnt + 2) ≤ buf ∨ buf + nWords ≤ ptr)
    (hV : st0.reg 0 = 8 ∧ st0.reg 1 = buf ∧ st0.reg 2 = pos0 ∧ st0.reg 5 = w ∧ st0.reg 6 = 1 ∧ st0.reg 12 = cnt ∧ st0.reg 13 = ptr ∧ st0.reg 14 = 0)
    (hEndLe : pos0 + 9 * cnt + 1 ≤ allBits.length) (hAllLen : allBits.length ≤ nWords * w) (hEndFit : Fits w allBits.length)
    (hFits : BufFits w st0.mem buf nWords) (hSlice : BufSliceEq w st0.mem buf 0 allBits)
    (hHdr : st0.mem ptr = 3 ∧ st0.mem (ptr + 1) = cnt) :
    ExecAt w fba csc prog fnId basePC
      (.whileLt 14 12 (.bin .add 2 2 6 ;; readKBitsCore ;; .bin .add 15 13 14 ;; .store 15 2 7 ;; .bin .add 14 14 6))
      st0 (106 * cnt + 2) 0 (DecBytesP2Post pos0 ptr cnt allBits st0) := by
  have hInv0 : DecBytesP2Inv w buf pos0 ptr cnt allBits st0 st0 := ⟨rfl, rfl, rfl, by rw [hV.2.2.2.2.2.2.2]; exact Nat.zero_le _,
    by rw [hV.2.2.1, hV.2.2.2.2.2.2.2]; simp, hV.1, hV.2.1, hV.2.2.2.1, hV.2.2.2.2.1,
    hV.2.2.2.2.2.1, hV.2.2.2.2.2.2.1, presOutside2_refl _ _ _ _ _, hHdr.1, hHdr.2,
    fun _ hj => by rw [hV.2.2.2.2.2.2.2] at hj; exact absurd hj (Nat.not_lt_zero _)⟩
  refine exec_weaken (s_whileLt_b (DecBytesP2Inv w buf pos0 ptr cnt allBits st0)
    (fun st => cnt - st.reg 14) (fun st => 106 * (cnt - st.reg 14) + 2) (fun _ => 0)
    (fun _ => DecBytesP2Post pos0 ptr cnt allBits st0)
    (fun _ _ _ => DecBytesP2Inv.iff_mk_pc) (fun _ _ _ => rfl) (fun _ _ _ => rfl) (fun _ _ _ => rfl)
    (fun _ _ _ _ => Iff.rfl) (fun _ _ _ _ h => h.of_mk_pc) hC
    (fun st hI => by rcases hI with ⟨hfp, _, hcs, _⟩; exact ⟨by rw [hfp]; exact fit_fp hFr, by rw [hcs]; exact hCS, by rw [hfp]; exact fit_r hFr 14, by rw [hfp]; exact fit_r hFr 12⟩)
    (fun st hI hge => by
      rcases hI with ⟨_, hhp, _, hle, h2, _, _, _, h6, h12, h13, hPr, hH0, hH1, hD⟩
      have heq : st.reg 14 = cnt := rt_eq_of_le_not_lt hle (by rwa [h12] at hge)
      rw [heq] at h2 hD; exact ⟨Nat.le_add_left 2 _, hhp, hPr, h2, h6, h13, hH0, hH1, hD⟩)
    (fun st hI hlt => by
      rcases hI with ⟨hfp, hhp, hcs, _, h2, h0, h1, hW, h6, h12, h13, hPr, hH0, hH1, hD⟩
      set i := st.reg 14; set p := pos0 + 9 * i
      have hilt : i < cnt := by rwa [h12] at hlt
      refine ⟨104, 0, fun stB hB hCB => ?_⟩
      have hfpB : stB.fp = st0.fp := hB.fp.trans hfp
      refine s_bin (k2 := 103) (h2 := 0) hCB hB.fn rfl (by rw [hfpB]; exact hFr) (by rw [hB.cs, hcs]; exact hCS) (by decide) (by decide) (by decide)
        (by rw [RAMBinOp.eval, hB.reg 2, hB.reg 6, h2, h6]; exact Nat.lt_of_le_of_lt (decB2_p1_le hilt hEndLe) hEndFit)
        fun a1 ha1 hFr1 hCS1 hC1 => ?_
      have hfa1 : a1.fp = st0.fp := ha1.fp.trans hfpB
      have hPr1_st : PresOutside2 st.mem a1.mem st0.fp (st0.fp + rtMaxRegs) 0 0 := by rw [← hfpB, ← hB.mem]; exact ha1.pres (by decide)
      have hPrA1 : PresOutside2 st0.mem a1.mem st0.fp (st0.fp + rtMaxRegs) ptr (ptr + (cnt + 2)) :=
        presOutside2_trans hPr (presOutside2_empty_right hPr1_st)
      have ha1_r : ∀ r, r ≠ 2 → a1.reg r = st.reg r := fun r hr => (ha1.regNe r hr).trans (hB.reg r)
      have ha12 : a1.reg 2 = p + 1 := by rw [ha1.regSelf, RAMBinOp.eval, hB.reg 2, hB.reg 6, h2, h6]
      have ha1V : a1.reg 0 = 8 ∧ a1.reg 1 = buf ∧ a1.reg 2 = p + 1 ∧ a1.reg 5 = w ∧ a1.reg 6 = 1 :=
        ⟨(ha1_r 0 (by decide)).trans h0, (ha1_r 1 (by decide)).trans h1, ha12, (ha1_r 5 (by decide)).trans hW, (ha1_r 6 (by decide)).trans h6⟩
      have hBufEq1 : ∀ j < nWords, a1.mem (buf + j) = st0.mem (buf + j) := fun j hj =>
        pres_outside_range (a := buf + j) hPrA1 hDisj (Or.elim hPtrBuf Or.inr Or.inl) (Nat.le_add_right buf j) (Nat.add_lt_add_left hj buf)
      have hFits1 : BufFits w a1.mem buf nWords := fun j hj => by rw [hBufEq1 j hj]; exact hFits j hj
      have hSlice1 : BufSliceEq w a1.mem buf 0 allBits :=
        bufSliceEq_agree hSlice fun k hk => hBufEq1 _ (by rw [Nat.zero_add]; exact rt_div_lt_all hk hAllLen)
      refine s_seq (k1 := 4 + 12 * 8) (h1 := 0) (k2 := 3) (h2 := 0) hC1 hFr1 hCS1
        (fun hCR => exec_readKBitsCore (n := 8) (pos0 := p + 1) hCR ha1.fn ha1.pc hw hCS1 hFr1 hBufFit (by rw [hfa1]; exact hDisj)
          ha1V (Nat.le_trans (by decide) hw) (Nat.lt_of_le_of_lt (decB2_p9_le hilt hEndLe) hEndFit) (decB2_p9_le hilt hEndLe) hAllLen hFits1 hSlice1)
        fun a2 hA2 hFn2 hPC2 hfp2 hcs2 hhp2a hhp2b _ _ _ hFr2 hCS2 hC2 => ?_
      rcases hA2 with ⟨hPr2, hRg2, h22, h27⟩
      have hfa2 : a2.fp = st0.fp := hfp2.trans hfa1
      have hhp2 : a2.hp = st0.hp := by rw [ha1.hp, hB.hp, hhp] at hhp2a hhp2b; exact hp_eq_of_sub_zero hhp2a hhp2b
      have hPr12 : PresOutside2 st.mem a2.mem st0.fp (st0.fp + rtMaxRegs) 0 0 :=
        presOutside2_trans hPr1_st (by rw [← hfa1]; exact hPr2)
      have hPrA2 : PresOutside2 st0.mem a2.mem st0.fp (st0.fp + rtMaxRegs) ptr (ptr + (cnt + 2)) :=
        presOutside2_trans hPr (presOutside2_empty_right hPr12)
      have ha2_keep : ∀ r < rtMaxRegs, r ≠ 2 → (r < 7 ∨ 12 ≤ r) → a2.reg r = st.reg r := fun r hr h2' h7 =>
        (hRg2 r hr h2' h7).trans (ha1_r r h2')
      have ha213 : a2.reg 13 = ptr := (ha2_keep 13 (by decide) (by decide) (by decide)).trans h13
      have ha214 : a2.reg 14 = i := ha2_keep 14 (by decide) (by decide) (by decide)
      refine s_bin (k2 := 2) (h2 := 0) hC2 hFn2 hPC2 hFr2 hCS2 (by decide) (by decide) (by decide)
        (by rw [RAMBinOp.eval, ha213, ha214]; exact Nat.lt_trans (decB2_ptr_i_lt hilt) hPtrFit) fun a3 ha3 hFr3 hCS3 hC3 => ?_
      have ha315 : a3.reg 15 = ptr + i := by rw [ha3.regSelf, RAMBinOp.eval, ha213, ha214]
      have ha37 : a3.reg 7 = bitsToNat ((allBits.drop (p + 1)).take 8) := (ha3.regNe 7 (by decide)).trans h27
      refine s_store (k2 := 1) (h2 := 0) hC3 ha3.fn ha3.pc hFr3 hCS3 (by decide) (by decide)
        (by rw [ha315]; exact Nat.lt_trans (decB2_fba_ptr_i2_lt hilt) hPtrFit) fun a4 ha4 hFr4 hCS4 hC4 => ?_
      have hfa4 : a4.fp = st0.fp := by rw [ha4.fp, ha3.fp, hfa2]
      have ha4reg : ∀ r < rtMaxRegs, a4.reg r = a3.reg r := fun r hr => by
        simp only [VMState.reg, ha4.fp, ha3.fp, hfa2]
        rw [ha4.memNe _ (by rw [ha315]; exact decB2_fp_ne_ptr2 hPtrFp hilt hr)]
      have ha414 : a4.reg 14 = i := (ha4reg 14 (by decide)).trans ((ha3.regNe 14 (by decide)).trans ha214)
      have ha46 : a4.reg 6 = 1 := (ha4reg 6 (by decide)).trans ((ha3.regNe 6 (by decide)).trans ((ha2_keep 6 (by decide) (by decide) (by decide)).trans h6))
      refine e_bin hC4 ha4.fn ha4.pc hFr4 hCS4 (by decide) (by decide) (by decide)
        (by rw [RAMBinOp.eval, ha414, ha46]; exact Nat.lt_of_le_of_lt (decB2_i1_le hilt) hPtrFit) fun a5 ha5 => ?_
      have ha514 : a5.reg 14 = i + 1 := by rw [ha5.regSelf, RAMBinOp.eval, ha414, ha46]
      have ha5_keep : ∀ r < rtMaxRegs, r ≠ 2 → r ≠ 14 → r ≠ 15 → (r < 7 ∨ 12 ≤ r) → a5.reg r = st.reg r :=
        fun r hr h2' h14' h15' h7 => (ha5.regNe r h14').trans <| (ha4reg r hr).trans <| (ha3.regNe r h15').trans (ha2_keep r hr h2' h7)
      have hPtrNeFp : ∀ a, ptr ≤ a → a < ptr + (cnt + 2) → ∀ r < rtMaxRegs, a ≠ st0.fp + r := fun a ha1 ha2 r hr =>
        decB2_ptr_ne_fp hPtrFp ha1 ha2 hr
      have hMemPres123 : ∀ a, ptr ≤ a → a < ptr + (cnt + 2) → a3.mem a = st.mem a := fun a ha1 ha2 => by
        rw [ha3.memNe a (by rw [hfa2]; exact hPtrNeFp a ha1 ha2 15 (by decide))]
        exact pres_outside_range (a := a) hPr12 hPtrFp (Or.inr (Nat.zero_le _)) ha1 ha2
      refine ⟨⟨by rw [ha5.fp, hfa4], by rw [ha5.hp, ha4.hp, ha3.hp, hhp2], by rw [ha5.cs, ha4.cs, ha3.cs, hcs2, ha1.cs, hB.cs, hcs],
        by rw [ha514]; exact hilt,
        by rw [ha5.regNe 2 (by decide), ha4reg 2 (by decide), ha3.regNe 2 (by decide), h22, ha514]; exact encBytes_9_succ pos0 i,
        (ha5_keep 0 (by decide) (by decide) (by decide) (by decide) (by decide)).trans h0,
        (ha5_keep 1 (by decide) (by decide) (by decide) (by decide) (by decide)).trans h1,
        (ha5_keep 5 (by decide) (by decide) (by decide) (by decide) (by decide)).trans hW,
        (ha5_keep 6 (by decide) (by decide) (by decide) (by decide) (by decide)).trans h6,
        (ha5_keep 12 (by decide) (by decide) (by decide) (by decide) (by decide)).trans h12,
        (ha5_keep 13 (by decide) (by decide) (by decide) (by decide) (by decide)).trans h13,
        presOutside2_trans hPrA2 <| presOutside2_trans (presOutside2_empty_right (by rw [← hfa2]; exact ha3.pres (by decide))) <|
          presOutside2_trans (fun a _ ha2' => ha4.memNe a (by rw [ha315]; exact decB2_out_ne_ptr2 ha2' hilt)) (presOutside2_empty_right (by rw [← hfa4]; exact ha5.pres (by decide))),
        by rw [ha5.memNe ptr (by rw [hfa4]; exact hPtrNeFp ptr (Nat.le_refl _) (decB2_ptr_lt ptr cnt) 14 (by decide)),
               ha4.memNe ptr (by rw [ha315]; exact decB2_ptr_ne_i2 ptr i), hMemPres123 ptr (Nat.le_refl _) (decB2_ptr_lt ptr cnt), hH0],
        by rw [ha5.memNe (ptr + 1) (by rw [hfa4]; exact hPtrNeFp (ptr + 1) (Nat.le_succ ptr) (decB2_ptr1_lt ptr cnt) 14 (by decide)),
               ha4.memNe (ptr + 1) (by rw [ha315]; exact decB2_ptr1_ne_i2 ptr i), hMemPres123 (ptr + 1) (Nat.le_succ ptr) (decB2_ptr1_lt ptr cnt), hH1],
        fun j hj => by
          have hj' : j < i + 1 := by rwa [ha514] at hj
          rw [ha5.memNe (ptr + 2 + j) (by rw [hfa4]; exact hPtrNeFp (ptr + 2 + j) (encBytes_ptr_ge ptr j) (decB2_ptr2j_lt (Nat.lt_of_lt_of_le hj' hilt)) 14 (by decide))]
          by_cases hji : j = i
          · rw [hji, show ptr + 2 + i = a3.reg 15 + 2 by rw [ha315]; exact (Nat.add_right_comm ptr i 2).symm, ha4.memSelf, ha37]
          · rw [ha4.memNe (ptr + 2 + j) (by rw [ha315]; exact decB2_ptr2j_ne hji), hMemPres123 (ptr + 2 + j) (encBytes_ptr_ge ptr j) (decB2_ptr2j_lt (Nat.lt_of_lt_of_le hj' hilt))]
            exact hD j (rt_lt_of_le_ne hj' hji)⟩,
        by rw [ha514]; exact rt_add_sub_lt hilt,
        by rw [ha514]; exact decB2_step_106 hilt,
        Nat.le_refl _, fun _ hp => hp⟩)
    hInv0 hFn hPC) (by rw [hV.2.2.2.2.2.2.2, Nat.sub_zero]) (Nat.le_refl _) (fun _ h => h)

private theorem exec_rtDecBytesPass2Full {w fba csc : Nat} {prog : VMProg} {fnId basePC : Nat}
    {buf pos0 nWords cnt : Nat} {allBits : List Bool} {st0 : VMState}
    (hC : CodeAt prog fnId basePC (compileStmt basePC (.mov 2 15 ;; .const 13 2 ;; .bin .add 13 12 13 ;; .alloc 13 13 ;; .const 14 3 ;; .store 13 0 14 ;; .store 13 1 12 ;; .const 14 0 ;; .whileLt 14 12 (.bin .add 2 2 6 ;; readKBitsCore ;; .bin .add 15 13 14 ;; .store 15 2 7 ;; .bin .add 14 14 6) ;; .bin .add 2 2 6 ;; .mov 1 13 ;; .const 0 1)))
    (hFn : st0.curFn = fnId) (hPC : st0.pc = basePC) (hw : 64 ≤ w)
    (hCS : 3 * st0.callStack.length ≤ csc) (hFr : Fits w (fba + st0.fp + rtMaxRegs))
    (hBufFit : Fits w (fba + (buf + nWords))) (hDisj : buf + nWords ≤ st0.fp ∨ st0.fp + rtMaxRegs ≤ buf)
    (hHpFit : Fits w (fba + (st0.hp + (cnt + 2))))
    (hHpFp : st0.hp + (cnt + 2) ≤ st0.fp ∨ st0.fp + rtMaxRegs ≤ st0.hp)
    (hHpBuf : st0.hp + (cnt + 2) ≤ buf ∨ buf + nWords ≤ st0.hp)
    (hV : st0.reg 0 = 8 ∧ st0.reg 1 = buf ∧ st0.reg 5 = w ∧ st0.reg 6 = 1 ∧ st0.reg 12 = cnt ∧ st0.reg 15 = pos0)
    (hEndLe : pos0 + 9 * cnt + 1 ≤ allBits.length) (hAllLen : allBits.length ≤ nWords * w) (hEndFit : Fits w allBits.length)
    (hFits : BufFits w st0.mem buf nWords) (hSlice : BufSliceEq w st0.mem buf 0 allBits) :
    ExecAt w fba csc prog fnId basePC
      (.mov 2 15 ;; .const 13 2 ;; .bin .add 13 12 13 ;; .alloc 13 13 ;; .const 14 3 ;; .store 13 0 14 ;; .store 13 1 12 ;; .const 14 0 ;; .whileLt 14 12 (.bin .add 2 2 6 ;; readKBitsCore ;; .bin .add 15 13 14 ;; .store 15 2 7 ;; .bin .add 14 14 6) ;; .bin .add 2 2 6 ;; .mov 1 13 ;; .const 0 1)
      st0 (106 * cnt + 13) (cnt + 2)
      (fun st1 => st1.hp = st0.hp + (cnt + 2) ∧
        PresOutside2 st0.mem st1.mem st0.fp (st0.fp + rtMaxRegs) st0.hp (st0.hp + (cnt + 2)) ∧
        st1.reg 0 = 1 ∧ st1.reg 1 = st0.hp ∧ st1.reg 2 = pos0 + 9 * cnt + 1 ∧
        ReprFVal w st1.mem st0.hp st1.hp st0.hp
          (.bytes (List.ofFn fun i : Fin cnt => UInt8.ofNat (bitsToNat (((allBits.drop pos0).drop (9 * i.val + 1)).take 8))))) := by
  obtain ⟨h0, h1', h5, h6, h12, h15⟩ := hV
  refine s_mov (k2 := 106 * cnt + 12) (h2 := cnt + 2) hC hFn hPC hFr hCS (by decide) (by decide) fun a1 ha1 hFr1 hCS1 hC1 => ?_
  refine s_const (k2 := 106 * cnt + 11) (h2 := cnt + 2) hC1 ha1.fn ha1.pc hFr1 hCS1 (by decide) (fit15 hw 2) fun a2 ha2 hFr2 hCS2 hC2 => ?_
  have ha212 : a2.reg 12 = cnt := (ha2.regNe 12 (by decide)).trans ((ha1.regNe 12 (by decide)).trans h12)
  have ha213 : a2.reg 13 = 2 := ha2.regSelf
  refine s_bin (k2 := 106 * cnt + 10) (h2 := cnt + 2) hC2 ha2.fn ha2.pc hFr2 hCS2 (by decide) (by decide) (by decide)
    (by rw [RAMBinOp.eval, ha212, ha213]; exact Nat.lt_of_le_of_lt decB2F_cnt2_le hHpFit) fun a3 ha3 hFr3 hCS3 hC3 => ?_
  have ha313 : a3.reg 13 = cnt + 2 := by rw [ha3.regSelf, RAMBinOp.eval, ha212, ha213]
  have hhp3 : a3.hp = st0.hp := by rw [ha3.hp, ha2.hp, ha1.hp]
  refine exec_weaken (s_alloc (k2 := 106 * cnt + 9) (h2 := 0) hC3 ha3.fn ha3.pc hFr3 hCS3 (by decide) (by decide)
    (by rw [hhp3, ha313]; exact Nat.lt_of_le_of_lt (Nat.le_add_left _ _) hHpFit) fun a4 ha4 hFr4 hCS4 hC4 => ?_)
    (Nat.le_refl _) (by rw [ha313, Nat.add_zero]) (fun _ h => h)
  have ha413 : a4.reg 13 = st0.hp := ha4.regSelf.trans hhp3
  have hhp4 : a4.hp = st0.hp + (cnt + 2) := by rw [ha4.hp, hhp3, ha313]
  refine s_const (k2 := 106 * cnt + 8) (h2 := 0) hC4 ha4.fn ha4.pc hFr4 hCS4 (by decide) (fit15 hw 3) fun a5 ha5 hFr5 hCS5 hC5 => ?_
  have ha513 : a5.reg 13 = st0.hp := (ha5.regNe 13 (by decide)).trans ha413
  refine s_store (k2 := 106 * cnt + 7) (h2 := 0) hC5 ha5.fn ha5.pc hFr5 hCS5 (by decide) (by decide)
    (by rw [ha513, Nat.add_zero]; exact Nat.lt_trans decB2F_fba_hp_lt hHpFit) fun a6 ha6 hFr6 hCS6 hC6 => ?_
  have hfa5 : a5.fp = st0.fp := by rw [ha5.fp, ha4.fp, ha3.fp, ha2.fp, ha1.fp]
  have ha6reg : ∀ r < rtMaxRegs, a6.reg r = a5.reg r := fun r hr => by
    simp only [VMState.reg, ha6.fp, hfa5]
    rw [ha6.memNe _ (by rw [ha513, Nat.add_zero]; exact Ne.symm (decB2_ptr_ne_fp hHpFp (Nat.le_refl _) (decB2_ptr_lt _ _) hr))]
  have ha613 : a6.reg 13 = st0.hp := (ha6reg 13 (by decide)).trans ha513
  refine s_store (k2 := 106 * cnt + 6) (h2 := 0) hC6 ha6.fn ha6.pc hFr6 hCS6 (by decide) (by decide)
    (by rw [ha613]; exact Nat.lt_trans decB2F_fba_hp1_lt hHpFit) fun a7 ha7 hFr7 hCS7 hC7 => ?_
  have hfa7 : a7.fp = st0.fp := by rw [ha7.fp, ha6.fp, hfa5]
  have ha7reg : ∀ r < rtMaxRegs, a7.reg r = a6.reg r := fun r hr => by
    simp only [VMState.reg, ha7.fp, ha6.fp, hfa5]
    rw [ha7.memNe _ (by rw [ha613]; exact Ne.symm (decB2_ptr_ne_fp hHpFp (Nat.le_succ _) (decB2_ptr1_lt _ _) hr))]
  refine s_const (k2 := 106 * cnt + 5) (h2 := 0) hC7 ha7.fn ha7.pc hFr7 hCS7 (by decide) (fit15 hw 0) fun a8 ha8 hFr8 hCS8 hC8 => ?_
  have hfa8 : a8.fp = st0.fp := ha8.fp.trans hfa7
  have hhp8 : a8.hp = st0.hp + (cnt + 2) := by rw [ha8.hp, ha7.hp, ha6.hp, ha5.hp, hhp4]
  have hPr08 : PresOutside2 st0.mem a8.mem st0.fp (st0.fp + rtMaxRegs) st0.hp (st0.hp + (cnt + 2)) :=
    presOutside2_trans (presOutside2_empty_right (ha1.pres (by decide))) <|
    presOutside2_trans (presOutside2_empty_right (by rw [← ha1.fp]; exact ha2.pres (by decide))) <|
    presOutside2_trans (presOutside2_empty_right (by rw [← ha1.fp, ← ha2.fp]; exact ha3.pres (by decide))) <|
    presOutside2_trans (presOutside2_empty_right (by rw [← ha1.fp, ← ha2.fp, ← ha3.fp]; exact ha4.pres (by decide))) <|
    presOutside2_trans (presOutside2_empty_right (by rw [← ha1.fp, ← ha2.fp, ← ha3.fp, ← ha4.fp]; exact ha5.pres (by decide))) <|
    presOutside2_trans (fun a _ ha2' => ha6.memNe a (by rw [ha513, Nat.add_zero]; exact decB2F_out_ne_hp ha2')) <|
    presOutside2_trans (fun a _ ha2' => ha7.memNe a (by rw [ha613]; exact decB2F_out_ne_hp1 ha2'))
      (presOutside2_empty_right (by rw [← hfa7]; exact ha8.pres (by decide)))
  have ha8_keep : ∀ r < rtMaxRegs, r ≠ 2 → r ≠ 13 → r ≠ 14 → a8.reg r = st0.reg r := fun r hr h2' h13' h14' =>
    (ha8.regNe r h14').trans <| (ha7reg r hr).trans <| (ha6reg r hr).trans <| (ha5.regNe r h14').trans <|
      (ha4.regNe r h13').trans <| (ha3.regNe r h13').trans <| (ha2.regNe r h13').trans (ha1.regNe r h2')
  have ha8V : a8.reg 0 = 8 ∧ a8.reg 1 = buf ∧ a8.reg 2 = pos0 ∧ a8.reg 5 = w ∧ a8.reg 6 = 1 ∧ a8.reg 12 = cnt ∧ a8.reg 13 = st0.hp ∧ a8.reg 14 = 0 :=
    ⟨(ha8_keep 0 (by decide) (by decide) (by decide) (by decide)).trans h0,
     (ha8_keep 1 (by decide) (by decide) (by decide) (by decide)).trans h1',
     by rw [ha8.regNe 2 (by decide), ha7reg 2 (by decide), ha6reg 2 (by decide), ha5.regNe 2 (by decide), ha4.regNe 2 (by decide), ha3.regNe 2 (by decide), ha2.regNe 2 (by decide), ha1.regSelf, h15],
     (ha8_keep 5 (by decide) (by decide) (by decide) (by decide)).trans h5,
     (ha8_keep 6 (by decide) (by decide) (by decide) (by decide)).trans h6,
     (ha8_keep 12 (by decide) (by decide) (by decide) (by decide)).trans h12,
     by rw [ha8.regNe 13 (by decide), ha7reg 13 (by decide), ha613], ha8.regSelf⟩
  have hBufEq8 : ∀ j < nWords, a8.mem (buf + j) = st0.mem (buf + j) := fun j hj =>
    pres_outside_range (a := buf + j) hPr08 hDisj (Or.elim hHpBuf Or.inr Or.inl) (Nat.le_add_right buf j) (Nat.add_lt_add_left hj buf)
  have hFits8 : BufFits w a8.mem buf nWords := fun j hj => by rw [hBufEq8 j hj]; exact hFits j hj
  have hSlice8 : BufSliceEq w a8.mem buf 0 allBits :=
    bufSliceEq_agree hSlice fun k hk => hBufEq8 _ (by rw [Nat.zero_add]; exact rt_div_lt_all hk hAllLen)
  have hHdr8 : a8.mem st0.hp = 3 ∧ a8.mem (st0.hp + 1) = cnt := by
    have hfpNe : ∀ a, st0.hp ≤ a → a < st0.hp + (cnt + 2) → a ≠ st0.fp + 14 := fun a ha1 ha2 =>
      decB2_ptr_ne_fp hHpFp ha1 ha2 (by decide)
    refine ⟨?_, ?_⟩
    · rw [ha8.memNe st0.hp (by rw [hfa7]; exact hfpNe st0.hp (Nat.le_refl _) (decB2_ptr_lt _ _)),
          ha7.memNe st0.hp (by rw [ha613]; exact Nat.ne_of_lt (Nat.lt_succ_self _)),
          show st0.hp = a5.reg 13 + 0 by rw [ha513, Nat.add_zero], ha6.memSelf, ha5.regSelf]
    · rw [ha8.memNe (st0.hp + 1) (by rw [hfa7]; exact hfpNe (st0.hp + 1) (Nat.le_succ _) (decB2_ptr1_lt _ _)),
          show st0.hp + 1 = a6.reg 13 + 1 by rw [ha613], ha7.memSelf,
          ha6reg 12 (by decide), ha5.regNe 12 (by decide), ha4.regNe 12 (by decide), ha3.regNe 12 (by decide), ha212]
  refine s_seq (k1 := 106 * cnt + 2) (h1 := 0) (k2 := 3) (h2 := 0) hC8 hFr8 hCS8
    (fun hCW => exec_rtDecBytesPass2 hCW ha8.fn ha8.pc hw hCS8 hFr8 hBufFit (by rw [hfa8]; exact hDisj)
      hHpFit (by rw [hfa8]; exact hHpFp) hHpBuf ha8V hEndLe hAllLen hEndFit hFits8 hSlice8 hHdr8)
    fun a9 hA9 hFn9 hPC9 hfp9 _ _ _ _ _ _ hFr9 hCS9 hC9 => ?_
  rcases hA9 with ⟨hhp9, hPr9, h92, h96, h913, hH90, hH91, hD9⟩
  have hfa9 : a9.fp = st0.fp := hfp9.trans hfa8
  have hhp9' : a9.hp = st0.hp + (cnt + 2) := hhp9.trans hhp8
  refine s_bin (k2 := 2) (h2 := 0) hC9 hFn9 hPC9 hFr9 hCS9 (by decide) (by decide) (by decide)
    (by rw [RAMBinOp.eval, h92, h96]; exact Nat.lt_of_le_of_lt hEndLe hEndFit) fun a10 ha10 hFr10 hCS10 hC10 => ?_
  refine s_mov (k2 := 1) (h2 := 0) hC10 ha10.fn ha10.pc hFr10 hCS10 (by decide) (by decide) fun a11 ha11 hFr11 hCS11 hC11 => ?_
  refine e_const hC11 ha11.fn ha11.pc hFr11 hCS11 (by decide) (fit15 hw 1) fun a12 ha12 => ?_
  have hhp12f : a12.hp = st0.hp + (cnt + 2) := by rw [ha12.hp, ha11.hp, ha10.hp, hhp9']
  have hPr912 : PresOutside2 a9.mem a12.mem st0.fp (st0.fp + rtMaxRegs) 0 0 :=
    presOutside2_trans (by rw [← hfa9]; exact ha10.pres (by decide)) <|
    presOutside2_trans (by rw [← hfa9, ← ha10.fp]; exact ha11.pres (by decide))
      (by rw [← hfa9, ← ha10.fp, ← ha11.fp]; exact ha12.pres (by decide))
  have hMem912 : ∀ a, st0.hp ≤ a → a < st0.hp + (cnt + 2) → a12.mem a = a9.mem a := fun a ha1 ha2 =>
    pres_outside_range (a := a) hPr912 hHpFp (Or.inr (Nat.zero_le _)) ha1 ha2
  refine ⟨hhp12f,
    presOutside2_trans hPr08 <| presOutside2_trans (by rw [← hfa8]; exact hPr9) (presOutside2_empty_right hPr912),
    ha12.regSelf, by rw [ha12.regNe 1 (by decide), ha11.regSelf, ha10.regNe 13 (by decide), h913],
    by rw [ha12.regNe 2 (by decide), ha11.regNe 2 (by decide), ha10.regSelf, RAMBinOp.eval, h92, h96], ?_⟩
  rw [ReprFVal.bytes_iff]
  refine ⟨Nat.le_refl _, by rw [hhp12f, List.length_ofFn]; exact decB2F_hp_assoc st0.hp cnt,
    by rw [hMem912 st0.hp (Nat.le_refl _) (decB2_ptr_lt _ _), hH90],
    by rw [hMem912 (st0.hp + 1) (Nat.le_succ _) (decB2_ptr1_lt _ _), hH91, List.length_ofFn],
    by rw [List.length_ofFn]; exact Nat.lt_of_le_of_lt (decB2F_cnt_le_end hEndLe) hEndFit,
    fun j hj => by
      have hj' : j < cnt := by rw [List.length_ofFn] at hj; exact hj
      rw [hMem912 (st0.hp + 2 + j) (encBytes_ptr_ge _ _) (decB2_ptr2j_lt hj'), hD9 j hj', List.getElem_ofFn, List.drop_drop]
      have hLt256 : bitsToNat ((allBits.drop (pos0 + (9 * j + 1))).take 8) < 256 :=
        Nat.lt_of_lt_of_le (bitsToNat_lt_pow _) (Nat.pow_le_pow_right (by decide : 0 < 2) (List.length_take_le _ _))
      rw [Nat.add_assoc pos0 (9 * j) 1, UInt8.toNat_ofNat', Nat.mod_eq_of_lt hLt256]⟩

private theorem decBytes_seq_step (r : Nat) : (2 * r + 19) + (12 * r + 12) ≤ 14 * r + 31 := by
  rw [Nat.add_assoc (2 * r), Nat.add_left_comm 19 (12 * r), ← Nat.add_assoc (2 * r), ← Nat.add_mul]
private theorem decBytes_end_le {pos0 cnt r len : Nat} (hp : pos0 ≤ len) (h : len - pos0 = 9 * cnt + 1 + r) : pos0 + 9 * cnt + 1 ≤ len :=
  Nat.le_trans (Nat.le_add_right _ r) (by rw [Nat.add_assoc pos0 (9 * cnt) 1, Nat.add_assoc pos0 (9 * cnt + 1) r, ← h, Nat.add_sub_of_le hp])
private theorem decBytes_end_eq {pos0 cnt r len : Nat} (hp : pos0 ≤ len) (h : len - pos0 = 9 * cnt + 1 + r) : pos0 + 9 * cnt + 1 = len - r := by
  rw [← Nat.add_sub_of_le hp, h, ← Nat.add_assoc, Nat.add_sub_cancel, Nat.add_assoc]
private theorem decBytes_pass2_step (cnt : Nat) : (106 * cnt + 13) + 1 ≤ 12 * (9 * cnt + 1) + 12 := by
  rw [Nat.mul_add, ← Nat.mul_assoc, Nat.add_assoc (106 * cnt), Nat.add_assoc (12 * 9 * cnt)]
  exact Nat.add_le_add (Nat.mul_le_mul_right cnt (by decide)) (by decide)

/-- Verified spec for `rtDecBytesBody`: total 2-pass `.bytes` decoder on arbitrary bit slices. -/
def rtDecBytesSpec {w fba csc : Nat} {prog : VMProg} {rt : WireRTIds}
    (hLoad : prog[rt.decBytesId]? = some (compileFunc (rtDecBytesBody w))) (hw : 64 ≤ w)
    (buf pos0 nWords : Nat) (allBits : List Bool) : SafePureFnSpec w fba csc prog rt.decBytesId :=
  mkRtFnSpec hLoad (stepB := fun _ => 14 * decBytesRem (allBits.drop pos0) + 42)
    (heapB := fun _ => decBytesHeap (allBits.drop pos0))
    (Pre := fun st0 =>
      Fits w (fba + st0.fp + rtMaxRegs) ∧ 3 * st0.callStack.length ≤ csc ∧
      Fits w (fba + (buf + nWords)) ∧ (buf + nWords ≤ st0.fp ∨ st0.fp + rtMaxRegs ≤ buf) ∧
      Fits w (fba + (st0.hp + decBytesHeap (allBits.drop pos0))) ∧
      (st0.hp + decBytesHeap (allBits.drop pos0) ≤ st0.fp ∨ st0.fp + rtMaxRegs ≤ st0.hp) ∧
      (st0.hp + decBytesHeap (allBits.drop pos0) ≤ buf ∨ buf + nWords ≤ st0.hp) ∧
      st0.reg 0 = buf ∧ st0.reg 1 = pos0 ∧ st0.reg 2 = allBits.length ∧
      pos0 ≤ allBits.length ∧ allBits.length ≤ nWords * w ∧ Fits w allBits.length ∧
      BufFits w st0.mem buf nWords ∧ BufSliceEq w st0.mem buf 0 allBits)
    (Post := fun st0 mem1 hp1 =>
      PresOutside2 st0.mem mem1 st0.fp (st0.fp + rtMaxRegs) st0.hp (st0.hp + decBytesHeap (allBits.drop pos0)) ∧
      match BitCodec.decode (α := List UInt8) (allBits.drop pos0) with
      | some (bs, rest) =>
          hp1 = st0.hp + bs.length + 2 ∧ mem1 (st0.fp + 0) = 1 ∧ mem1 (st0.fp + 1) = st0.hp ∧
          mem1 (st0.fp + 2) = allBits.length - rest.length ∧ ReprFVal w mem1 st0.hp hp1 st0.hp (.bytes bs)
      | none =>
          hp1 = st0.hp ∧ mem1 (st0.fp + 0) = 0 ∧ mem1 (st0.fp + 1) = 0 ∧ mem1 (st0.fp + 2) = pos0)
    (fun hC st0 h_pat_ hFn hPC => by
      rcases h_pat_ with ⟨hFr, hCS, hBufFit, hDisj, hHpFit, hHpFp, hHpBuf, h0, h1', h2', hPosLe, hAllLen, hEndFit, hFits, hSlice⟩
      set rem := decBytesRem (allBits.drop pos0)
      set hB := decBytesHeap (allBits.drop pos0)
      refine s_mov (k2 := 14 * rem + 41) (h2 := hB) hC hFn hPC hFr hCS (by decide) (by decide) fun s1 h1 hFr hCS hC => ?_
      refine s_mov (k2 := 14 * rem + 40) (h2 := hB) hC h1.fn h1.pc hFr hCS (by decide) (by decide) fun s2 h2 hFr hCS hC => ?_
      refine s_mov (k2 := 14 * rem + 39) (h2 := hB) hC h2.fn h2.pc hFr hCS (by decide) (by decide) fun s3 h3 hFr hCS hC => ?_
      refine s_mov (k2 := 14 * rem + 38) (h2 := hB) hC h3.fn h3.pc hFr hCS (by decide) (by decide) fun s4 h4 hFr hCS hC => ?_
      refine s_const (k2 := 14 * rem + 37) (h2 := hB) hC h4.fn h4.pc hFr hCS (by decide) (fit15 hw 8) fun s5 h5 hFr hCS hC => ?_
      refine s_const (k2 := 14 * rem + 36) (h2 := hB) hC h5.fn h5.pc hFr hCS (by decide) (fit15 hw 0) fun s6 h6 hFr hCS hC => ?_
      refine s_const (k2 := 14 * rem + 35) (h2 := hB) hC h6.fn h6.pc hFr hCS (by decide) Nat.lt_two_pow_self fun s7 h7 hFr hCS hC => ?_
      refine s_const (k2 := 14 * rem + 34) (h2 := hB) hC h7.fn h7.pc hFr hCS (by decide) (fit15 hw 1) fun s8 h8 hFr hCS hC => ?_
      refine s_const (k2 := 14 * rem + 33) (h2 := hB) hC h8.fn h8.pc hFr hCS (by decide) (fit15 hw 0) fun s9 h9 hFr hCS hC => ?_
      refine s_const (k2 := 14 * rem + 32) (h2 := hB) hC h9.fn h9.pc hFr hCS (by decide) (fit15 hw 0) fun s10 h10 hFr hCS hC => ?_
      refine s_const (k2 := 14 * rem + 31) (h2 := hB) hC h10.fn h10.pc hFr hCS (by decide) (fit15 hw 1) fun s11 h11 hFr hCS hC => ?_
      have hfp11 : s11.fp = st0.fp := by rw [h11.fp, h10.fp, h9.fp, h8.fp, h7.fp, h6.fp, h5.fp, h4.fp, h3.fp, h2.fp, h1.fp]
      have hhp11 : s11.hp = st0.hp := by rw [h11.hp, h10.hp, h9.hp, h8.hp, h7.hp, h6.hp, h5.hp, h4.hp, h3.hp, h2.hp, h1.hp]
      have hPr11 : PresOutside2 st0.mem s11.mem st0.fp (st0.fp + rtMaxRegs) 0 0 :=
        presOutside2_trans (h1.pres (by decide)) <| presOutside2_trans (by rw [← h1.fp]; exact h2.pres (by decide)) <|
        presOutside2_trans (by rw [← h1.fp, ← h2.fp]; exact h3.pres (by decide)) <|
        presOutside2_trans (by rw [← h1.fp, ← h2.fp, ← h3.fp]; exact h4.pres (by decide)) <|
        presOutside2_trans (by rw [← h1.fp, ← h2.fp, ← h3.fp, ← h4.fp]; exact h5.pres (by decide)) <|
        presOutside2_trans (by rw [← h1.fp, ← h2.fp, ← h3.fp, ← h4.fp, ← h5.fp]; exact h6.pres (by decide)) <|
        presOutside2_trans (by rw [← h1.fp, ← h2.fp, ← h3.fp, ← h4.fp, ← h5.fp, ← h6.fp]; exact h7.pres (by decide)) <|
        presOutside2_trans (by rw [← h1.fp, ← h2.fp, ← h3.fp, ← h4.fp, ← h5.fp, ← h6.fp, ← h7.fp]; exact h8.pres (by decide)) <|
        presOutside2_trans (by rw [← h1.fp, ← h2.fp, ← h3.fp, ← h4.fp, ← h5.fp, ← h6.fp, ← h7.fp, ← h8.fp]; exact h9.pres (by decide)) <|
        presOutside2_trans (by rw [← h1.fp, ← h2.fp, ← h3.fp, ← h4.fp, ← h5.fp, ← h6.fp, ← h7.fp, ← h8.fp, ← h9.fp]; exact h10.pres (by decide))
          (by rw [← h1.fp, ← h2.fp, ← h3.fp, ← h4.fp, ← h5.fp, ← h6.fp, ← h7.fp, ← h8.fp, ← h9.fp, ← h10.fp]; exact h11.pres (by decide))
      have hs11V : s11.reg 0 = 8 ∧ s11.reg 1 = buf ∧ s11.reg 2 = pos0 ∧ s11.reg 3 = allBits.length ∧ s11.reg 4 = 0 ∧ s11.reg 5 = w ∧ s11.reg 6 = 1 ∧ s11.reg 12 = 0 ∧ s11.reg 13 = 0 ∧ s11.reg 14 = 1 ∧ s11.reg 15 = pos0 :=
        ⟨by rw [h11.regNe 0 (by decide), h10.regNe 0 (by decide), h9.regNe 0 (by decide), h8.regNe 0 (by decide), h7.regNe 0 (by decide), h6.regNe 0 (by decide), h5.regSelf],
         by rw [h11.regNe 1 (by decide), h10.regNe 1 (by decide), h9.regNe 1 (by decide), h8.regNe 1 (by decide), h7.regNe 1 (by decide), h6.regNe 1 (by decide), h5.regNe 1 (by decide), h4.regSelf, h3.regNe 0 (by decide), h2.regNe 0 (by decide), h1.regNe 0 (by decide), h0],
         by rw [h11.regNe 2 (by decide), h10.regNe 2 (by decide), h9.regNe 2 (by decide), h8.regNe 2 (by decide), h7.regNe 2 (by decide), h6.regNe 2 (by decide), h5.regNe 2 (by decide), h4.regNe 2 (by decide), h3.regNe 2 (by decide), h2.regSelf, h1.regNe 1 (by decide), h1'],
         by rw [h11.regNe 3 (by decide), h10.regNe 3 (by decide), h9.regNe 3 (by decide), h8.regNe 3 (by decide), h7.regNe 3 (by decide), h6.regNe 3 (by decide), h5.regNe 3 (by decide), h4.regNe 3 (by decide), h3.regNe 3 (by decide), h2.regNe 3 (by decide), h1.regSelf, h2'],
         by rw [h11.regNe 4 (by decide), h10.regNe 4 (by decide), h9.regNe 4 (by decide), h8.regNe 4 (by decide), h7.regNe 4 (by decide), h6.regSelf],
         by rw [h11.regNe 5 (by decide), h10.regNe 5 (by decide), h9.regNe 5 (by decide), h8.regNe 5 (by decide), h7.regSelf],
         by rw [h11.regNe 6 (by decide), h10.regNe 6 (by decide), h9.regNe 6 (by decide), h8.regSelf],
         by rw [h11.regNe 12 (by decide), h10.regNe 12 (by decide), h9.regSelf],
         by rw [h11.regNe 13 (by decide), h10.regSelf], h11.regSelf,
         by rw [h11.regNe 15 (by decide), h10.regNe 15 (by decide), h9.regNe 15 (by decide), h8.regNe 15 (by decide), h7.regNe 15 (by decide), h6.regNe 15 (by decide), h5.regNe 15 (by decide), h4.regNe 15 (by decide), h3.regSelf, h2.regNe 1 (by decide), h1.regNe 1 (by decide), h1']⟩
      refine exec_weaken (s_seq (k1 := 2 * rem + 19) (h1 := 0) (k2 := 12 * rem + 12) (h2 := hB) hC hFr hCS
        (fun hCW => exec_rtDecBytesPass1 hCW h11.fn h11.pc hw hCS hFr hBufFit (by rw [hfp11]; exact hDisj) hs11V
          hPosLe hAllLen hEndFit (pres_bufFits hPr11 hDisj hFits) (pres_bufSlice hPr11 hDisj (by simpa using hAllLen) hSlice))
        fun s12 hS12 hFn12 hPC12 hfp12 _ _ _ _ _ _ hFr12 hCS12 hC12 => ?_)
        (decBytes_seq_step rem) (Nat.le_of_eq (Nat.zero_add hB)) (fun _ h => h)
      rcases hS12 with ⟨hhp12, hPr12, h120, h121, h125, h126, h1215, hRes12⟩
      have hfp12' : s12.fp = st0.fp := hfp12.trans hfp11
      have hhp12' : s12.hp = st0.hp := hhp12.trans hhp11
      have hPr012 : PresOutside2 st0.mem s12.mem st0.fp (st0.fp + rtMaxRegs) 0 0 :=
        presOutside2_trans hPr11 (by rw [← hfp11]; exact hPr12)
      have hDecEq := decodeList_uint8_eq_scanBytesLen (allBits.drop pos0).length (allBits.drop pos0)
      change BitCodec.decode (α := List UInt8) (allBits.drop pos0) = _ at hDecEq
      cases hScan : scanBytesLen (allBits.drop pos0).length (allBits.drop pos0) with
      | none =>
          rw [hScan] at hRes12
          refine exec_weaken (s_iteEq_else (maxR := rtMaxRegs) (kE := 3) (hE := 0) hC12 hFn12 hPC12 hFr12 hCS12 (by decide) (by decide)
            (by rw [hRes12, h126]; decide) (fun _ _ _ h => h) fun stE hB hFrE hCSE hCE => by
              refine s_mov (k2 := 2) (h2 := 0) hCE hB.fn rfl hFrE hCSE (by decide) (by decide) fun a1 ha1 hFr1 hCS1 hC1 => ?_
              refine s_const (k2 := 1) (h2 := 0) hC1 ha1.fn ha1.pc hFr1 hCS1 (by decide) (fit15 hw 0) fun a2 ha2 hFr2 hCS2 hC2 => ?_
              refine e_const hC2 ha2.fn ha2.pc hFr2 hCS2 (by decide) (fit15 hw 0) fun a3 ha3 => ?_
              have hfpE : stE.fp = st0.fp := hB.fp.trans hfp12'
              have hfp3 : a3.fp = st0.fp := by rw [ha3.fp, ha2.fp, ha1.fp, hfpE]
              refine ⟨presOutside2_empty_right <| presOutside2_trans hPr012 <| presOutside2_trans (by rw [← hfpE, ← hB.mem]; exact ha1.pres (by decide)) <|
                presOutside2_trans (by rw [← hfpE, ← ha1.fp]; exact ha2.pres (by decide)) (by rw [← hfpE, ← ha1.fp, ← ha2.fp]; exact ha3.pres (by decide)), ?_⟩
              rw [hDecEq, hScan]; simp only [Option.map_none]
              refine ⟨by rw [ha3.hp, ha2.hp, ha1.hp, hB.hp, hhp12'], ?_, ?_, ?_⟩
              · have hr := ha3.regSelf; simp only [VMState.reg, hfp3] at hr; exact hr
              · have hr : a3.reg 1 = 0 := by rw [ha3.regNe 1 (by decide), ha2.regSelf]
                simp only [VMState.reg, hfp3] at hr; exact hr
              · have hr : a3.reg 2 = pos0 := by
                  rw [ha3.regNe 2 (by decide), ha2.regNe 2 (by decide), ha1.regSelf, hB.reg 15]; exact h1215
                simp only [VMState.reg, hfp3] at hr; exact hr)
            (Nat.le_trans (by decide) (Nat.le_add_left 12 _)) (Nat.zero_le _) (fun _ h => h)
      | some p =>
          rcases p with ⟨cnt, rest⟩
          rw [hScan] at hRes12; obtain ⟨h1214, h1212⟩ := hRes12
          have hProps := (scanBytesLen_props hScan).1
          simp only [List.length_drop] at hProps
          have hRemEq : rem = 9 * cnt + 1 := decBytesRem_some hScan
          have hhBeq : hB = cnt + 2 := by dsimp only [hB, decBytesHeap]; rw [hScan]
          have hPtrFit' : Fits w (fba + (st0.hp + (cnt + 2))) := by rwa [← hhBeq]
          have hPtrFp' : st0.hp + (cnt + 2) ≤ st0.fp ∨ st0.fp + rtMaxRegs ≤ st0.hp := by rwa [← hhBeq]
          have hPtrBuf' : st0.hp + (cnt + 2) ≤ buf ∨ buf + nWords ≤ st0.hp := by rwa [← hhBeq]
          refine exec_weaken (s_iteEq_then (maxR := rtMaxRegs) (kT := 106 * cnt + 13) (hT := cnt + 2) hC12 hFn12 hPC12 hFr12 hCS12 (by decide) (by decide)
            (h1214.trans h126.symm) fun stT hB hFrT hCST hCT =>
            exec_map (exec_rtDecBytesPass2Full (buf := buf) (pos0 := pos0) (nWords := nWords) (cnt := cnt) (allBits := allBits)
              hCT hB.fn rfl hw hCST hFrT hBufFit (by rw [hB.fp, hfp12']; exact hDisj)
              (by rw [hB.hp, hhp12']; exact hPtrFit') (by rw [hB.hp, hhp12', hB.fp, hfp12']; exact hPtrFp')
              (by rw [hB.hp, hhp12']; exact hPtrBuf')
              ⟨(hB.reg 0).trans h120, (hB.reg 1).trans h121, (hB.reg 5).trans h125, (hB.reg 6).trans h126, (hB.reg 12).trans h1212, (hB.reg 15).trans h1215⟩
              (decBytes_end_le hPosLe hProps) hAllLen hEndFit (by rw [hB.mem]; exact pres_bufFits hPr012 hDisj hFits)
              (by rw [hB.mem]; exact pres_bufSlice hPr012 hDisj (by simpa using hAllLen) hSlice))
              (Nat.le_refl _) (Nat.le_refl _) fun a12 h_pat_ hfp12f _ => by
                rcases h_pat_ with ⟨hhp12f, hPr12f, h0f, h1f, h2f, hRepr⟩
                have hfpF : a12.fp = st0.fp := hfp12f.trans (hB.fp.trans hfp12')
                rw [hB.hp, hhp12'] at hhp12f hPr12f hRepr
                refine ⟨by rw [hhBeq]; exact presOutside2_trans (presOutside2_empty_right hPr012) (by rw [← hfp12', ← hB.fp, ← hB.mem]; exact hPr12f), ?_⟩
                rw [hDecEq, hScan]; simp only [Option.map_some]
                refine ⟨by rw [hhp12f, List.length_ofFn]; exact (Nat.add_assoc st0.hp cnt 2).symm, ?_, ?_, ?_, hRepr⟩
                · simp only [VMState.reg, hfpF] at h0f; exact h0f
                · simp only [VMState.reg, hfpF] at h1f; exact h1f.trans (hB.hp.trans hhp12')
                · simp only [VMState.reg, hfpF] at h2f; rw [h2f]; exact decBytes_end_eq hPosLe hProps)
            (by rw [hRemEq]; exact decBytes_pass2_step cnt) (Nat.le_of_eq hhBeq.symm) (fun _ h => h))
    (fun _ h => ⟨fit_fp h.1, h.2.1⟩)

/-! ## 3. Generic Schema Compilers (`compileEncSchema`, `compileDecSchema`) -/

/-! ### 3.1 Call Wrappers & Heap Constructors -/

/-- Call a 3-argument, 1-return runtime function at `frameOff` and copy return slot 0 to `dst`. -/
@[expose] def call3Ret1 (fnId frameOff a0 a1 a2 dst : Nat) : Stmt :=
  .mov frameOff a0 ;; .mov (frameOff + 1) a1 ;; .mov (frameOff + 2) a2 ;;
  .call fnId frameOff ;; .mov dst frameOff

/-- Call a 4-argument, 1-return runtime function at `frameOff` and copy return slot 0 to `dst`. -/
@[expose] def call4Ret1 (fnId frameOff a0 a1 a2 a3 dst : Nat) : Stmt :=
  .mov frameOff a0 ;; .mov (frameOff + 1) a1 ;; .mov (frameOff + 2) a2 ;; .mov (frameOff + 3) a3 ;;
  .call fnId frameOff ;; .mov dst frameOff

/-- Call a 3-argument, 3-return runtime function at `frameOff` and copy return slots `0..2`. -/
@[expose] def call3Ret3 (fnId frameOff a0 a1 a2 d0 d1 d2 : Nat) : Stmt :=
  .mov frameOff a0 ;; .mov (frameOff + 1) a1 ;; .mov (frameOff + 2) a2 ;;
  .call fnId frameOff ;;
  .mov d0 frameOff ;; .mov d1 (frameOff + 1) ;; .mov d2 (frameOff + 2)

/-- Call a 4-argument, 3-return runtime function at `frameOff` and copy return slots `0..2`. -/
@[expose] def call4Ret3 (fnId frameOff a0 a1 a2 a3 d0 d1 d2 : Nat) : Stmt :=
  .mov frameOff a0 ;; .mov (frameOff + 1) a1 ;; .mov (frameOff + 2) a2 ;; .mov (frameOff + 3) a3 ;;
  .call fnId frameOff ;;
  .mov d0 frameOff ;; .mov d1 (frameOff + 1) ;; .mov d2 (frameOff + 2)

/-- Allocate a 1-word tagged heap cell `[tag]` into `dst` using scratch `tmp`. -/
@[expose] def alloc1Stmt (dst tmp tag : Nat) : Stmt :=
  .const tmp 1 ;; .alloc dst tmp ;; .const tmp tag ;; .store dst 0 tmp

/-- Allocate a 2-word tagged heap cell `[tag, reg v1Reg]` into `dst` using scratch `tmp`. -/
@[expose] def alloc2Stmt (dst tmp tag v1Reg : Nat) : Stmt :=
  .const tmp 2 ;; .alloc dst tmp ;; .const tmp tag ;; .store dst 0 tmp ;; .store dst 1 v1Reg

/-- Allocate a 3-word tagged heap cell `[tag, reg v1Reg, reg v2Reg]` into `dst` using scratch `tmp`. -/
@[expose] def alloc3Stmt (dst tmp tag v1Reg v2Reg : Nat) : Stmt :=
  .const tmp 3 ;; .alloc dst tmp ;; .const tmp tag ;; .store dst 0 tmp ;;
  .store dst 1 v1Reg ;; .store dst 2 v2Reg

/-- Allocate a 4-word tagged heap cell `[tag, len, reg v1Reg, reg v2Reg]` into `dst` using scratch `tmp`. -/
@[expose] def alloc4Stmt (dst tmp tag len v1Reg v2Reg : Nat) : Stmt :=
  .const tmp 4 ;; .alloc dst tmp ;; .const tmp tag ;; .store dst 0 tmp ;;
  .const tmp len ;; .store dst 1 tmp ;; .store dst 2 v1Reg ;; .store dst 3 v2Reg

private theorem fit_lt32 {w n : Nat} (hw : 64 ≤ w) (h : n < 2 ^ 32) : Fits w n :=
  fit_lt32_n hw h

private theorem stmtFitsW_call3Ret1 {w fnId frameOff a0 a1 a2 dst : Nat} (hw : 64 ≤ w)
    (hFn : Fits w fnId) (hF : frameOff + rtMaxRegs < 2 ^ 32)
    (ha0 : a0 < frameOff) (ha1 : a1 < frameOff) (ha2 : a2 < frameOff) (hd : dst < frameOff) :
    StmtFitsW w (call3Ret1 fnId frameOff a0 a1 a2 dst) :=
  ⟨⟨fit_lt32 hw (lt32_rt0 hF), fit_lt32 hw (lt32_rt_r hF ha0)⟩,
   ⟨fit_lt32 hw (lt32_rt hF), fit_lt32 hw (lt32_rt_r hF ha1)⟩,
   ⟨fit_lt32 hw (lt32_rt hF), fit_lt32 hw (lt32_rt_r hF ha2)⟩,
   ⟨hFn, fit_lt32 hw (lt32_rt0 hF)⟩, ⟨fit_lt32 hw (lt32_rt_r hF hd), fit_lt32 hw (lt32_rt0 hF)⟩⟩

private theorem stmtFitsW_call4Ret1 {w fnId frameOff a0 a1 a2 a3 dst : Nat} (hw : 64 ≤ w)
    (hFn : Fits w fnId) (hF : frameOff + rtMaxRegs < 2 ^ 32)
    (ha0 : a0 < frameOff) (ha1 : a1 < frameOff) (ha2 : a2 < frameOff) (ha3 : a3 < frameOff) (hd : dst < frameOff) :
    StmtFitsW w (call4Ret1 fnId frameOff a0 a1 a2 a3 dst) :=
  ⟨⟨fit_lt32 hw (lt32_rt0 hF), fit_lt32 hw (lt32_rt_r hF ha0)⟩,
   ⟨fit_lt32 hw (lt32_rt hF), fit_lt32 hw (lt32_rt_r hF ha1)⟩,
   ⟨fit_lt32 hw (lt32_rt hF), fit_lt32 hw (lt32_rt_r hF ha2)⟩,
   ⟨fit_lt32 hw (lt32_rt hF), fit_lt32 hw (lt32_rt_r hF ha3)⟩,
   ⟨hFn, fit_lt32 hw (lt32_rt0 hF)⟩, ⟨fit_lt32 hw (lt32_rt_r hF hd), fit_lt32 hw (lt32_rt0 hF)⟩⟩

private theorem stmtFitsW_call3Ret3 {w fnId frameOff a0 a1 a2 d0 d1 d2 : Nat} (hw : 64 ≤ w)
    (hFn : Fits w fnId) (hF : frameOff + rtMaxRegs < 2 ^ 32)
    (ha0 : a0 < frameOff) (ha1 : a1 < frameOff) (ha2 : a2 < frameOff)
    (hd0 : d0 < frameOff) (hd1 : d1 < frameOff) (hd2 : d2 < frameOff) :
    StmtFitsW w (call3Ret3 fnId frameOff a0 a1 a2 d0 d1 d2) :=
  ⟨⟨fit_lt32 hw (lt32_rt0 hF), fit_lt32 hw (lt32_rt_r hF ha0)⟩,
   ⟨fit_lt32 hw (lt32_rt hF), fit_lt32 hw (lt32_rt_r hF ha1)⟩,
   ⟨fit_lt32 hw (lt32_rt hF), fit_lt32 hw (lt32_rt_r hF ha2)⟩,
   ⟨hFn, fit_lt32 hw (lt32_rt0 hF)⟩,
   ⟨fit_lt32 hw (lt32_rt_r hF hd0), fit_lt32 hw (lt32_rt0 hF)⟩,
   ⟨fit_lt32 hw (lt32_rt_r hF hd1), fit_lt32 hw (lt32_rt hF)⟩,
   ⟨fit_lt32 hw (lt32_rt_r hF hd2), fit_lt32 hw (lt32_rt hF)⟩⟩

private theorem stmtFitsW_call4Ret3 {w fnId frameOff a0 a1 a2 a3 d0 d1 d2 : Nat} (hw : 64 ≤ w)
    (hFn : Fits w fnId) (hF : frameOff + rtMaxRegs < 2 ^ 32)
    (ha0 : a0 < frameOff) (ha1 : a1 < frameOff) (ha2 : a2 < frameOff) (ha3 : a3 < frameOff)
    (hd0 : d0 < frameOff) (hd1 : d1 < frameOff) (hd2 : d2 < frameOff) :
    StmtFitsW w (call4Ret3 fnId frameOff a0 a1 a2 a3 d0 d1 d2) :=
  ⟨⟨fit_lt32 hw (lt32_rt0 hF), fit_lt32 hw (lt32_rt_r hF ha0)⟩,
   ⟨fit_lt32 hw (lt32_rt hF), fit_lt32 hw (lt32_rt_r hF ha1)⟩,
   ⟨fit_lt32 hw (lt32_rt hF), fit_lt32 hw (lt32_rt_r hF ha2)⟩,
   ⟨fit_lt32 hw (lt32_rt hF), fit_lt32 hw (lt32_rt_r hF ha3)⟩,
   ⟨hFn, fit_lt32 hw (lt32_rt0 hF)⟩,
   ⟨fit_lt32 hw (lt32_rt_r hF hd0), fit_lt32 hw (lt32_rt0 hF)⟩,
   ⟨fit_lt32 hw (lt32_rt_r hF hd1), fit_lt32 hw (lt32_rt hF)⟩,
   ⟨fit_lt32 hw (lt32_rt_r hF hd2), fit_lt32 hw (lt32_rt hF)⟩⟩

private theorem stmtFitsW_alloc1 {w dst tmp tag : Nat} (hw : 64 ≤ w)
    (hd : dst < 2 ^ 32) (ht : tmp < 2 ^ 32) (hTag : Fits w tag) :
    StmtFitsW w (alloc1Stmt dst tmp tag) :=
  ⟨⟨fit_lt32 hw ht, fit15 hw 1⟩, ⟨fit_lt32 hw hd, fit_lt32 hw ht⟩,
   ⟨fit_lt32 hw ht, hTag⟩, ⟨fit_lt32 hw hd, fit15 hw 0, fit_lt32 hw ht⟩⟩

private theorem stmtFitsW_alloc2 {w dst tmp tag v1Reg : Nat} (hw : 64 ≤ w)
    (hd : dst < 2 ^ 32) (ht : tmp < 2 ^ 32) (hv1 : v1Reg < 2 ^ 32) (hTag : Fits w tag) :
    StmtFitsW w (alloc2Stmt dst tmp tag v1Reg) :=
  ⟨⟨fit_lt32 hw ht, fit15 hw 2⟩, ⟨fit_lt32 hw hd, fit_lt32 hw ht⟩,
   ⟨fit_lt32 hw ht, hTag⟩, ⟨fit_lt32 hw hd, fit15 hw 0, fit_lt32 hw ht⟩,
   ⟨fit_lt32 hw hd, fit15 hw 1, fit_lt32 hw hv1⟩⟩

private theorem stmtFitsW_alloc3 {w dst tmp tag v1Reg v2Reg : Nat} (hw : 64 ≤ w)
    (hd : dst < 2 ^ 32) (ht : tmp < 2 ^ 32) (hv1 : v1Reg < 2 ^ 32) (hv2 : v2Reg < 2 ^ 32) (hTag : Fits w tag) :
    StmtFitsW w (alloc3Stmt dst tmp tag v1Reg v2Reg) :=
  ⟨⟨fit_lt32 hw ht, fit15 hw 3⟩, ⟨fit_lt32 hw hd, fit_lt32 hw ht⟩,
   ⟨fit_lt32 hw ht, hTag⟩, ⟨fit_lt32 hw hd, fit15 hw 0, fit_lt32 hw ht⟩,
   ⟨fit_lt32 hw hd, fit15 hw 1, fit_lt32 hw hv1⟩, ⟨fit_lt32 hw hd, fit15 hw 2, fit_lt32 hw hv2⟩⟩

private theorem stmtFitsW_alloc4 {w dst tmp tag len v1Reg v2Reg : Nat} (hw : 64 ≤ w)
    (hd : dst < 2 ^ 32) (ht : tmp < 2 ^ 32) (hv1 : v1Reg < 2 ^ 32) (hv2 : v2Reg < 2 ^ 32)
    (hTag : Fits w tag) (hLen : Fits w len) :
    StmtFitsW w (alloc4Stmt dst tmp tag len v1Reg v2Reg) :=
  ⟨⟨fit_lt32 hw ht, fit15 hw 4⟩, ⟨fit_lt32 hw hd, fit_lt32 hw ht⟩,
   ⟨fit_lt32 hw ht, hTag⟩, ⟨fit_lt32 hw hd, fit15 hw 0, fit_lt32 hw ht⟩,
   ⟨fit_lt32 hw ht, hLen⟩, ⟨fit_lt32 hw hd, fit15 hw 1, fit_lt32 hw ht⟩,
   ⟨fit_lt32 hw hd, fit15 hw 2, fit_lt32 hw hv1⟩, ⟨fit_lt32 hw hd, fit15 hw 3, fit_lt32 hw hv2⟩⟩

private theorem call_arg_ne {a fp f k : Nat} (ha : a < fp + f ∨ fp + f + rtMaxRegs ≤ a) (hk : k < 16 := by decide) :
    a ≠ fp + (f + k) := by
  rw [← Nat.add_assoc]; exact memNe_out ha (Nat.le_add_right _ k) (Nat.add_lt_add_left hk _)

private theorem call_arg_ne0 {a fp f : Nat} (ha : a < fp + f ∨ fp + f + rtMaxRegs ≤ a) : a ≠ fp + f :=
  memNe_out0 ha (Nat.lt_add_of_pos_right (by decide : 0 < rtMaxRegs))

private theorem call_step_le {a b c d : Nat} (h : a ≤ b) (hc : c + 1 ≤ d := by decide) : a + 1 + c ≤ b + d := by
  rw [Nat.add_assoc, Nat.add_comm 1 c]; exact Nat.add_le_add h hc

private theorem call_fp_out {lo2 hi2 fp f r : Nat} (hD : hi2 ≤ fp ∨ fp + f ≤ lo2) (hr : r < f) :
    fp + r < lo2 ∨ hi2 ≤ fp + r :=
  hD.elim (fun h => Or.inr (Nat.le_trans h (Nat.le_add_right fp r)))
    (fun h => Or.inl (Nat.lt_of_lt_of_le (Nat.add_lt_add_left hr fp) h))

private theorem vmCallEnter_fp (id off : Nat) (st : VMState) : (vmCallEnter id off st).fp = st.fp + off := rfl
private theorem vmCallEnter_hp (id off : Nat) (st : VMState) : (vmCallEnter id off st).hp = st.hp := rfl
private theorem vmCallEnter_cs (id off : Nat) (st : VMState) : (vmCallEnter id off st).callStack.length = st.callStack.length + 1 := rfl
private theorem vmCallEnter_mem (id off : Nat) (st : VMState) : (vmCallEnter id off st).mem = st.mem := rfl

private theorem RegStep.pres_chain {st0 st1 st2 : VMState} {fn pc dst val maxR fp lo2 hi2 : Nat}
    (h : RegStep st1 st2 fn pc dst val)
    (h0 : PresOutside2 st0.mem st1.mem fp (fp + maxR) lo2 hi2)
    (hfp : st1.fp = fp) (hdst : dst < maxR) :
    PresOutside2 st0.mem st2.mem fp (fp + maxR) lo2 hi2 :=
  presOutside2_trans h0 (presOutside2_empty_right (hfp ▸ h.pres (maxR := maxR) hdst))

private theorem AllocStep.pres_chain {st0 st1 st2 : VMState} {fn pc dst n maxR fp lo2 hi2 : Nat}
    (h : AllocStep st1 st2 fn pc dst n)
    (h0 : PresOutside2 st0.mem st1.mem fp (fp + maxR) lo2 hi2)
    (hfp : st1.fp = fp) (hdst : dst < maxR) :
    PresOutside2 st0.mem st2.mem fp (fp + maxR) lo2 hi2 :=
  presOutside2_trans h0 (hfp ▸ h.pres (maxR := maxR) hdst)

private theorem exec_call3Ret1 {w fba csc : Nat} {prog : VMProg} {fnId basePC maxR calleeId frameOff a0 a1 a2 dst lo2 hi2 kCal hCal : Nat}
    {st0 : VMState} (callee : SafePureFnSpec w fba csc prog calleeId)
    (hC : CodeAt prog fnId basePC (compileStmt basePC (call3Ret1 calleeId frameOff a0 a1 a2 dst)))
    (hFn : st0.curFn = fnId) (hPC : st0.pc = basePC)
    (hFr : Fits w (fba + st0.fp + maxR)) (hMax : frameOff + rtMaxRegs ≤ maxR)
    (hCS : 3 * (st0.callStack.length + 1) ≤ csc)
    (ha0 : a0 < frameOff) (ha1 : a1 < frameOff) (ha2 : a2 < frameOff) (hd : dst < frameOff)
    (hDisjF : hi2 ≤ st0.fp ∨ st0.fp + frameOff ≤ lo2)
    (hPre : ∀ stA, stA.fp = st0.fp + frameOff → stA.hp = st0.hp → stA.callStack.length = st0.callStack.length + 1 →
      PresOutside2 st0.mem stA.mem (st0.fp + frameOff) (st0.fp + frameOff + rtMaxRegs) 0 0 →
      stA.reg 0 = st0.reg a0 → stA.reg 1 = st0.reg a1 → stA.reg 2 = st0.reg a2 →
      callee.Pre stA ∧ callee.stepB stA ≤ kCal ∧ callee.heapB stA ≤ hCal)
    (hCalPres : ∀ stA memC hpC, stA.hp = st0.hp → callee.Pre stA → callee.Post stA memC hpC →
      PresOutside2 stA.mem memC stA.fp (stA.fp + rtMaxRegs) lo2 hi2) :
    ExecAt w fba csc prog fnId basePC (call3Ret1 calleeId frameOff a0 a1 a2 dst) st0 (kCal + 5) hCal
      (fun st1 => st0.hp ≤ st1.hp ∧ st1.bank0 = st0.bank0 ∧
        PresOutside2 st0.mem st1.mem st0.fp (st0.fp + frameOff + rtMaxRegs) lo2 hi2 ∧
        (∀ r < frameOff, r ≠ dst → st1.reg r = st0.reg r) ∧
        ∃ stA memC, stA.fp = st0.fp + frameOff ∧ stA.hp = st0.hp ∧
          PresOutside2 st0.mem stA.mem (st0.fp + frameOff) (st0.fp + frameOff + rtMaxRegs) 0 0 ∧
          callee.Post stA memC st1.hp ∧ PresOutside2 memC st1.mem st0.fp (st0.fp + frameOff) 0 0 ∧
          st1.reg dst = memC (st0.fp + frameOff)) := by
  have hCS0 : 3 * st0.callStack.length ≤ csc := cs_le hCS
  refine s_mov (maxR := maxR) (k2 := kCal + 4) (h2 := hCal) hC hFn hPC hFr hCS0 (sc_lt0_m hMax) (r_lt_m hMax ha0) fun s1 h1 hFr1 _ hC1 => ?_
  refine s_mov (maxR := maxR) (k2 := kCal + 3) (h2 := hCal) hC1 h1.fn h1.pc hFr1 (by rw [h1.cs]; exact hCS0) (sc_lt_m hMax) (r_lt_m hMax ha1) fun s2 h2 hFr2 _ hC2 => ?_
  refine s_mov (maxR := maxR) (k2 := kCal + 2) (h2 := hCal) hC2 h2.fn h2.pc hFr2 (by rw [h2.cs, h1.cs]; exact hCS0) (sc_lt_m hMax) (r_lt_m hMax ha2) fun s3 h3 hFr3 _ hC3 => ?_
  have hfp3 : s3.fp = st0.fp := by rw [h3.fp, h2.fp, h1.fp]
  have hhp3 : s3.hp = st0.hp := by rw [h3.hp, h2.hp, h1.hp]
  have hcs3 : s3.callStack = st0.callStack := by rw [h3.cs, h2.cs, h1.cs]
  have hAfp : (vmCallEnter calleeId frameOff s3).fp = st0.fp + frameOff := by rw [vmCallEnter_fp, hfp3]
  have hAhp : (vmCallEnter calleeId frameOff s3).hp = st0.hp := by rw [vmCallEnter_hp, hhp3]
  have hAcs : (vmCallEnter calleeId frameOff s3).callStack.length = st0.callStack.length + 1 := by rw [vmCallEnter_cs, hcs3]
  have hPr0A : PresOutside2 st0.mem (vmCallEnter calleeId frameOff s3).mem (st0.fp + frameOff) (st0.fp + frameOff + rtMaxRegs) 0 0 := fun a ha _ => by
    rw [vmCallEnter_mem, h3.memNe a (by rw [h2.fp, h1.fp]; exact call_arg_ne ha), h2.memNe a (by rw [h1.fp]; exact call_arg_ne ha), h1.memNe a (call_arg_ne0 ha)]
  have hA0 : (vmCallEnter calleeId frameOff s3).reg 0 = st0.reg a0 := by
    change s3.mem (s3.fp + frameOff + 0) = st0.reg a0; rw [Nat.add_zero]
    change s3.reg frameOff = st0.reg a0
    rw [h3.regNe frameOff sc_ne_add, h2.regNe frameOff sc_ne_add, h1.regSelf]
  have hA1 : (vmCallEnter calleeId frameOff s3).reg 1 = st0.reg a1 := by
    change s3.reg (frameOff + 1) = st0.reg a1
    rw [h3.regNe (frameOff + 1) add_ne_add, h2.regSelf, h1.regNe a1 (r_ne_sc ha1)]
  have hA2 : (vmCallEnter calleeId frameOff s3).reg 2 = st0.reg a2 := by
    change s3.reg (frameOff + 2) = st0.reg a2
    rw [h3.regSelf, h2.regNe a2 (r_ne_add ha2), h1.regNe a2 (r_ne_sc ha2)]
  obtain ⟨hCalPre, hCalK, hCalH⟩ := hPre (vmCallEnter calleeId frameOff s3) hAfp hAhp hAcs hPr0A hA0 hA1 hA2
  refine exec_weaken (s_call (maxR := maxR) (k2 := 1) (h2 := 0) callee hC3 h3.fn h3.pc hFr3 (by rw [hcs3]; exact hCS)
    (by rw [hfp3]; exact fit_fp_add hFr hMax) hCalPre
    fun s4 hPost4 hFn4 hPC4 hfp4 _ hhp4a _ hBk4 hFr4 hCS4 hC4 => ?_) (call_step_le hCalK) (by rw [Nat.add_zero]; exact hCalH) (fun _ h => h)
  have hfp4' : s4.fp = st0.fp := hfp4.trans hfp3
  have hPr04 : PresOutside2 st0.mem s4.mem (st0.fp + frameOff) (st0.fp + frameOff + rtMaxRegs) lo2 hi2 := by
    have hP := hCalPres _ s4.mem s4.hp hAhp hCalPre hPost4
    rw [hAfp] at hP; exact presOutside2_trans (presOutside2_empty_right hPr0A) hP
  refine e_mov (maxR := maxR) hC4 hFn4 hPC4 hFr4 hCS4 (r_lt_m hMax hd) (sc_lt0_m hMax) fun s5 h5 => ?_
  have h5Pr : PresOutside2 s4.mem s5.mem st0.fp (st0.fp + frameOff) 0 0 := by rw [← hfp4']; exact h5.pres hd
  refine ⟨by rw [h5.hp, ← hhp3]; exact hhp4a, by rw [h5.bank0, hBk4, h3.bank0, h2.bank0, h1.bank0],
    presOutside2_trans (presOutside2_mono hPr04 ⟨Nat.le_add_right _ _, Nat.le_refl _⟩ ⟨Nat.le_refl _, Nat.le_refl _⟩)
      (presOutside2_mono (presOutside2_empty_right h5Pr) ⟨Nat.le_refl _, Nat.le_add_right _ _⟩ ⟨Nat.le_refl _, Nat.le_refl _⟩),
    fun r hr hne => by
      rw [h5.regNe r hne]; change s4.mem (s4.fp + r) = st0.mem (st0.fp + r); rw [hfp4']
      exact hPr04 (st0.fp + r) (Or.inl (Nat.add_lt_add_left hr _)) (call_fp_out hDisjF hr),
    vmCallEnter calleeId frameOff s3, s4.mem, hAfp, hAhp, hPr0A,
    by rw [h5.hp]; exact hPost4, h5Pr, by rw [h5.regSelf]; simp [VMState.reg, hfp4']⟩

private theorem exec_call4Ret1 {w fba csc : Nat} {prog : VMProg} {fnId basePC maxR calleeId frameOff a0 a1 a2 a3 dst lo2 hi2 kCal hCal : Nat}
    {st0 : VMState} (callee : SafePureFnSpec w fba csc prog calleeId)
    (hC : CodeAt prog fnId basePC (compileStmt basePC (call4Ret1 calleeId frameOff a0 a1 a2 a3 dst)))
    (hFn : st0.curFn = fnId) (hPC : st0.pc = basePC)
    (hFr : Fits w (fba + st0.fp + maxR)) (hMax : frameOff + rtMaxRegs ≤ maxR)
    (hCS : 3 * (st0.callStack.length + 1) ≤ csc)
    (ha0 : a0 < frameOff) (ha1 : a1 < frameOff) (ha2 : a2 < frameOff) (ha3 : a3 < frameOff) (hd : dst < frameOff)
    (hDisjF : hi2 ≤ st0.fp ∨ st0.fp + frameOff ≤ lo2)
    (hPre : ∀ stA, stA.fp = st0.fp + frameOff → stA.hp = st0.hp → stA.callStack.length = st0.callStack.length + 1 →
      PresOutside2 st0.mem stA.mem (st0.fp + frameOff) (st0.fp + frameOff + rtMaxRegs) 0 0 →
      stA.reg 0 = st0.reg a0 → stA.reg 1 = st0.reg a1 → stA.reg 2 = st0.reg a2 → stA.reg 3 = st0.reg a3 →
      callee.Pre stA ∧ callee.stepB stA ≤ kCal ∧ callee.heapB stA ≤ hCal)
    (hCalPres : ∀ stA memC hpC, stA.hp = st0.hp → callee.Pre stA → callee.Post stA memC hpC →
      PresOutside2 stA.mem memC stA.fp (stA.fp + rtMaxRegs) lo2 hi2) :
    ExecAt w fba csc prog fnId basePC (call4Ret1 calleeId frameOff a0 a1 a2 a3 dst) st0 (kCal + 6) hCal
      (fun st1 => st0.hp ≤ st1.hp ∧ st1.bank0 = st0.bank0 ∧
        PresOutside2 st0.mem st1.mem st0.fp (st0.fp + frameOff + rtMaxRegs) lo2 hi2 ∧
        (∀ r < frameOff, r ≠ dst → st1.reg r = st0.reg r) ∧
        ∃ stA memC, stA.fp = st0.fp + frameOff ∧ stA.hp = st0.hp ∧
          PresOutside2 st0.mem stA.mem (st0.fp + frameOff) (st0.fp + frameOff + rtMaxRegs) 0 0 ∧
          callee.Post stA memC st1.hp ∧ PresOutside2 memC st1.mem st0.fp (st0.fp + frameOff) 0 0 ∧
          st1.reg dst = memC (st0.fp + frameOff)) := by
  have hCS0 : 3 * st0.callStack.length ≤ csc := cs_le hCS
  refine s_mov (maxR := maxR) (k2 := kCal + 5) (h2 := hCal) hC hFn hPC hFr hCS0 (sc_lt0_m hMax) (r_lt_m hMax ha0) fun s1 h1 hFr1 _ hC1 => ?_
  refine s_mov (maxR := maxR) (k2 := kCal + 4) (h2 := hCal) hC1 h1.fn h1.pc hFr1 (by rw [h1.cs]; exact hCS0) (sc_lt_m hMax) (r_lt_m hMax ha1) fun s2 h2 hFr2 _ hC2 => ?_
  refine s_mov (maxR := maxR) (k2 := kCal + 3) (h2 := hCal) hC2 h2.fn h2.pc hFr2 (by rw [h2.cs, h1.cs]; exact hCS0) (sc_lt_m hMax) (r_lt_m hMax ha2) fun s3 h3 hFr3 _ hC3 => ?_
  refine s_mov (maxR := maxR) (k2 := kCal + 2) (h2 := hCal) hC3 h3.fn h3.pc hFr3 (by rw [h3.cs, h2.cs, h1.cs]; exact hCS0) (sc_lt_m hMax) (r_lt_m hMax ha3) fun s4 h4 hFr4 _ hC4 => ?_
  have hfp4 : s4.fp = st0.fp := by rw [h4.fp, h3.fp, h2.fp, h1.fp]
  have hhp4 : s4.hp = st0.hp := by rw [h4.hp, h3.hp, h2.hp, h1.hp]
  have hcs4 : s4.callStack = st0.callStack := by rw [h4.cs, h3.cs, h2.cs, h1.cs]
  have hAfp : (vmCallEnter calleeId frameOff s4).fp = st0.fp + frameOff := by rw [vmCallEnter_fp, hfp4]
  have hAhp : (vmCallEnter calleeId frameOff s4).hp = st0.hp := by rw [vmCallEnter_hp, hhp4]
  have hAcs : (vmCallEnter calleeId frameOff s4).callStack.length = st0.callStack.length + 1 := by rw [vmCallEnter_cs, hcs4]
  have hPr0A : PresOutside2 st0.mem (vmCallEnter calleeId frameOff s4).mem (st0.fp + frameOff) (st0.fp + frameOff + rtMaxRegs) 0 0 := fun a ha _ => by
    rw [vmCallEnter_mem, h4.memNe a (by rw [h3.fp, h2.fp, h1.fp]; exact call_arg_ne ha), h3.memNe a (by rw [h2.fp, h1.fp]; exact call_arg_ne ha),
      h2.memNe a (by rw [h1.fp]; exact call_arg_ne ha), h1.memNe a (call_arg_ne0 ha)]
  have hA0 : (vmCallEnter calleeId frameOff s4).reg 0 = st0.reg a0 := by
    change s4.reg frameOff = st0.reg a0
    rw [h4.regNe frameOff sc_ne_add, h3.regNe frameOff sc_ne_add, h2.regNe frameOff sc_ne_add, h1.regSelf]
  have hA1 : (vmCallEnter calleeId frameOff s4).reg 1 = st0.reg a1 := by
    change s4.reg (frameOff + 1) = st0.reg a1
    rw [h4.regNe (frameOff + 1) add_ne_add, h3.regNe (frameOff + 1) add_ne_add, h2.regSelf, h1.regNe a1 (r_ne_sc ha1)]
  have hA2 : (vmCallEnter calleeId frameOff s4).reg 2 = st0.reg a2 := by
    change s4.reg (frameOff + 2) = st0.reg a2
    rw [h4.regNe (frameOff + 2) add_ne_add, h3.regSelf, h2.regNe a2 (r_ne_add ha2), h1.regNe a2 (r_ne_sc ha2)]
  have hA3 : (vmCallEnter calleeId frameOff s4).reg 3 = st0.reg a3 := by
    change s4.reg (frameOff + 3) = st0.reg a3
    rw [h4.regSelf, h3.regNe a3 (r_ne_add ha3), h2.regNe a3 (r_ne_add ha3), h1.regNe a3 (r_ne_sc ha3)]
  obtain ⟨hCalPre, hCalK, hCalH⟩ := hPre (vmCallEnter calleeId frameOff s4) hAfp hAhp hAcs hPr0A hA0 hA1 hA2 hA3
  refine exec_weaken (s_call (maxR := maxR) (k2 := 1) (h2 := 0) callee hC4 h4.fn h4.pc hFr4 (by rw [hcs4]; exact hCS)
    (by rw [hfp4]; exact fit_fp_add hFr hMax) hCalPre
    fun s5 hPost5 hFn5 hPC5 hfp5 _ hhp5a _ hBk5 hFr5 hCS5 hC5 => ?_) (call_step_le hCalK) (by rw [Nat.add_zero]; exact hCalH) (fun _ h => h)
  have hfp5' : s5.fp = st0.fp := hfp5.trans hfp4
  have hPr05 : PresOutside2 st0.mem s5.mem (st0.fp + frameOff) (st0.fp + frameOff + rtMaxRegs) lo2 hi2 := by
    have hP := hCalPres _ s5.mem s5.hp hAhp hCalPre hPost5
    rw [hAfp] at hP; exact presOutside2_trans (presOutside2_empty_right hPr0A) hP
  refine e_mov (maxR := maxR) hC5 hFn5 hPC5 hFr5 hCS5 (r_lt_m hMax hd) (sc_lt0_m hMax) fun s6 h6 => ?_
  have h6Pr : PresOutside2 s5.mem s6.mem st0.fp (st0.fp + frameOff) 0 0 := by rw [← hfp5']; exact h6.pres hd
  refine ⟨by rw [h6.hp, ← hhp4]; exact hhp5a, by rw [h6.bank0, hBk5, h4.bank0, h3.bank0, h2.bank0, h1.bank0],
    presOutside2_trans (presOutside2_mono hPr05 ⟨Nat.le_add_right _ _, Nat.le_refl _⟩ ⟨Nat.le_refl _, Nat.le_refl _⟩)
      (presOutside2_mono (presOutside2_empty_right h6Pr) ⟨Nat.le_refl _, Nat.le_add_right _ _⟩ ⟨Nat.le_refl _, Nat.le_refl _⟩),
    fun r hr hne => by
      rw [h6.regNe r hne]; change s5.mem (s5.fp + r) = st0.mem (st0.fp + r); rw [hfp5']
      exact hPr05 (st0.fp + r) (Or.inl (Nat.add_lt_add_left hr _)) (call_fp_out hDisjF hr),
    vmCallEnter calleeId frameOff s4, s5.mem, hAfp, hAhp, hPr0A,
    by rw [h6.hp]; exact hPost5, h6Pr, by rw [h6.regSelf]; simp [VMState.reg, hfp5']⟩

private theorem exec_call3Ret3 {w fba csc : Nat} {prog : VMProg} {fnId basePC maxR calleeId frameOff a0 a1 a2 d0 d1 d2 lo2 hi2 kCal hCal : Nat}
    {st0 : VMState} (callee : SafePureFnSpec w fba csc prog calleeId)
    (hC : CodeAt prog fnId basePC (compileStmt basePC (call3Ret3 calleeId frameOff a0 a1 a2 d0 d1 d2)))
    (hFn : st0.curFn = fnId) (hPC : st0.pc = basePC)
    (hFr : Fits w (fba + st0.fp + maxR)) (hMax : frameOff + rtMaxRegs ≤ maxR)
    (hCS : 3 * (st0.callStack.length + 1) ≤ csc)
    (ha0 : a0 < frameOff) (ha1 : a1 < frameOff) (ha2 : a2 < frameOff)
    (hd0 : d0 < frameOff) (hd1 : d1 < frameOff) (hd2 : d2 < frameOff)
    (h01 : d0 ≠ d1) (h02 : d0 ≠ d2) (h12 : d1 ≠ d2)
    (hDisjF : hi2 ≤ st0.fp ∨ st0.fp + frameOff ≤ lo2)
    (hPre : ∀ stA, stA.fp = st0.fp + frameOff → stA.hp = st0.hp → stA.callStack.length = st0.callStack.length + 1 →
      PresOutside2 st0.mem stA.mem (st0.fp + frameOff) (st0.fp + frameOff + rtMaxRegs) 0 0 →
      stA.reg 0 = st0.reg a0 → stA.reg 1 = st0.reg a1 → stA.reg 2 = st0.reg a2 →
      callee.Pre stA ∧ callee.stepB stA ≤ kCal ∧ callee.heapB stA ≤ hCal)
    (hCalPres : ∀ stA memC hpC, stA.hp = st0.hp → callee.Pre stA → callee.Post stA memC hpC →
      PresOutside2 stA.mem memC stA.fp (stA.fp + rtMaxRegs) lo2 hi2) :
    ExecAt w fba csc prog fnId basePC (call3Ret3 calleeId frameOff a0 a1 a2 d0 d1 d2) st0 (kCal + 7) hCal
      (fun st1 => st0.hp ≤ st1.hp ∧ st1.bank0 = st0.bank0 ∧
        PresOutside2 st0.mem st1.mem st0.fp (st0.fp + frameOff + rtMaxRegs) lo2 hi2 ∧
        (∀ r < frameOff, r ≠ d0 → r ≠ d1 → r ≠ d2 → st1.reg r = st0.reg r) ∧
        ∃ stA memC, stA.fp = st0.fp + frameOff ∧ stA.hp = st0.hp ∧
          PresOutside2 st0.mem stA.mem (st0.fp + frameOff) (st0.fp + frameOff + rtMaxRegs) 0 0 ∧
          callee.Post stA memC st1.hp ∧ PresOutside2 memC st1.mem st0.fp (st0.fp + frameOff) 0 0 ∧
          st1.reg d0 = memC (st0.fp + frameOff) ∧ st1.reg d1 = memC (st0.fp + frameOff + 1) ∧
          st1.reg d2 = memC (st0.fp + frameOff + 2)) := by
  have hCS0 : 3 * st0.callStack.length ≤ csc := cs_le hCS
  refine s_mov (maxR := maxR) (k2 := kCal + 6) (h2 := hCal) hC hFn hPC hFr hCS0 (sc_lt0_m hMax) (r_lt_m hMax ha0) fun s1 h1 hFr1 _ hC1 => ?_
  refine s_mov (maxR := maxR) (k2 := kCal + 5) (h2 := hCal) hC1 h1.fn h1.pc hFr1 (by rw [h1.cs]; exact hCS0) (sc_lt_m hMax) (r_lt_m hMax ha1) fun s2 h2 hFr2 _ hC2 => ?_
  refine s_mov (maxR := maxR) (k2 := kCal + 4) (h2 := hCal) hC2 h2.fn h2.pc hFr2 (by rw [h2.cs, h1.cs]; exact hCS0) (sc_lt_m hMax) (r_lt_m hMax ha2) fun s3 h3 hFr3 _ hC3 => ?_
  have hfp3 : s3.fp = st0.fp := by rw [h3.fp, h2.fp, h1.fp]
  have hhp3 : s3.hp = st0.hp := by rw [h3.hp, h2.hp, h1.hp]
  have hcs3 : s3.callStack = st0.callStack := by rw [h3.cs, h2.cs, h1.cs]
  have hAfp : (vmCallEnter calleeId frameOff s3).fp = st0.fp + frameOff := by rw [vmCallEnter_fp, hfp3]
  have hAhp : (vmCallEnter calleeId frameOff s3).hp = st0.hp := by rw [vmCallEnter_hp, hhp3]
  have hAcs : (vmCallEnter calleeId frameOff s3).callStack.length = st0.callStack.length + 1 := by rw [vmCallEnter_cs, hcs3]
  have hPr0A : PresOutside2 st0.mem (vmCallEnter calleeId frameOff s3).mem (st0.fp + frameOff) (st0.fp + frameOff + rtMaxRegs) 0 0 := fun a ha _ => by
    rw [vmCallEnter_mem, h3.memNe a (by rw [h2.fp, h1.fp]; exact call_arg_ne ha), h2.memNe a (by rw [h1.fp]; exact call_arg_ne ha), h1.memNe a (call_arg_ne0 ha)]
  have hA0 : (vmCallEnter calleeId frameOff s3).reg 0 = st0.reg a0 := by
    change s3.reg frameOff = st0.reg a0
    rw [h3.regNe frameOff sc_ne_add, h2.regNe frameOff sc_ne_add, h1.regSelf]
  have hA1 : (vmCallEnter calleeId frameOff s3).reg 1 = st0.reg a1 := by
    change s3.reg (frameOff + 1) = st0.reg a1
    rw [h3.regNe (frameOff + 1) add_ne_add, h2.regSelf, h1.regNe a1 (r_ne_sc ha1)]
  have hA2 : (vmCallEnter calleeId frameOff s3).reg 2 = st0.reg a2 := by
    change s3.reg (frameOff + 2) = st0.reg a2
    rw [h3.regSelf, h2.regNe a2 (r_ne_add ha2), h1.regNe a2 (r_ne_sc ha2)]
  obtain ⟨hCalPre, hCalK, hCalH⟩ := hPre (vmCallEnter calleeId frameOff s3) hAfp hAhp hAcs hPr0A hA0 hA1 hA2
  refine exec_weaken (s_call (maxR := maxR) (k2 := 3) (h2 := 0) callee hC3 h3.fn h3.pc hFr3 (by rw [hcs3]; exact hCS)
    (by rw [hfp3]; exact fit_fp_add hFr hMax) hCalPre
    fun s4 hPost4 hFn4 hPC4 hfp4 _ hhp4a _ hBk4 hFr4 hCS4 hC4 => ?_) (call_step_le hCalK) (by rw [Nat.add_zero]; exact hCalH) (fun _ h => h)
  have hfp4' : s4.fp = st0.fp := hfp4.trans hfp3
  have hPr04 : PresOutside2 st0.mem s4.mem (st0.fp + frameOff) (st0.fp + frameOff + rtMaxRegs) lo2 hi2 := by
    have hP := hCalPres _ s4.mem s4.hp hAhp hCalPre hPost4
    rw [hAfp] at hP; exact presOutside2_trans (presOutside2_empty_right hPr0A) hP
  refine s_mov (maxR := maxR) (k2 := 2) (h2 := 0) hC4 hFn4 hPC4 hFr4 hCS4 (r_lt_m hMax hd0) (sc_lt0_m hMax) fun s5 h5 hFr5 hCS5 hC5 => ?_
  refine s_mov (maxR := maxR) (k2 := 1) (h2 := 0) hC5 h5.fn h5.pc hFr5 hCS5 (r_lt_m hMax hd1) (sc_lt_m hMax) fun s6 h6 hFr6 hCS6 hC6 => ?_
  refine e_mov (maxR := maxR) hC6 h6.fn h6.pc hFr6 hCS6 (r_lt_m hMax hd2) (sc_lt_m hMax) fun s7 h7 => ?_
  have h47Pr : PresOutside2 s4.mem s7.mem st0.fp (st0.fp + frameOff) 0 0 :=
    presOutside2_trans (by rw [← hfp4']; exact h5.pres hd0) <|
    presOutside2_trans (by rw [← hfp4', ← h5.fp]; exact h6.pres hd1)
      (by rw [← hfp4', ← h5.fp, ← h6.fp]; exact h7.pres hd2)
  refine ⟨by rw [h7.hp, h6.hp, h5.hp, ← hhp3]; exact hhp4a,
    by rw [h7.bank0, h6.bank0, h5.bank0, hBk4, h3.bank0, h2.bank0, h1.bank0],
    presOutside2_trans (presOutside2_mono hPr04 ⟨Nat.le_add_right _ _, Nat.le_refl _⟩ ⟨Nat.le_refl _, Nat.le_refl _⟩)
      (presOutside2_mono (presOutside2_empty_right h47Pr) ⟨Nat.le_refl _, Nat.le_add_right _ _⟩ ⟨Nat.le_refl _, Nat.le_refl _⟩),
    fun r hr hr0 hr1 hr2 => by
      rw [h7.regNe r hr2, h6.regNe r hr1, h5.regNe r hr0]
      change s4.mem (s4.fp + r) = st0.mem (st0.fp + r); rw [hfp4']
      exact hPr04 (st0.fp + r) (Or.inl (Nat.add_lt_add_left hr _)) (call_fp_out hDisjF hr),
    vmCallEnter calleeId frameOff s3, s4.mem, hAfp, hAhp, hPr0A,
    by rw [h7.hp, h6.hp, h5.hp]; exact hPost4, h47Pr,
    by rw [h7.regNe d0 h02, h6.regNe d0 h01, h5.regSelf]; simp [VMState.reg, hfp4'],
    by rw [h7.regNe d1 h12, h6.regSelf, h5.regNe (frameOff + 1) (add_ne_r hd0)]; simp [VMState.reg, hfp4', Nat.add_assoc],
    by rw [h7.regSelf, h6.regNe (frameOff + 2) (add_ne_r hd1), h5.regNe (frameOff + 2) (add_ne_r hd0)]; simp [VMState.reg, hfp4', Nat.add_assoc]⟩

private theorem exec_call4Ret3 {w fba csc : Nat} {prog : VMProg} {fnId basePC maxR calleeId frameOff a0 a1 a2 a3 d0 d1 d2 lo2 hi2 kCal hCal : Nat}
    {st0 : VMState} (callee : SafePureFnSpec w fba csc prog calleeId)
    (hC : CodeAt prog fnId basePC (compileStmt basePC (call4Ret3 calleeId frameOff a0 a1 a2 a3 d0 d1 d2)))
    (hFn : st0.curFn = fnId) (hPC : st0.pc = basePC)
    (hFr : Fits w (fba + st0.fp + maxR)) (hMax : frameOff + rtMaxRegs ≤ maxR)
    (hCS : 3 * (st0.callStack.length + 1) ≤ csc)
    (ha0 : a0 < frameOff) (ha1 : a1 < frameOff) (ha2 : a2 < frameOff) (ha3 : a3 < frameOff)
    (hd0 : d0 < frameOff) (hd1 : d1 < frameOff) (hd2 : d2 < frameOff)
    (h01 : d0 ≠ d1) (h02 : d0 ≠ d2) (h12 : d1 ≠ d2)
    (hDisjF : hi2 ≤ st0.fp ∨ st0.fp + frameOff ≤ lo2)
    (hPre : ∀ stA, stA.fp = st0.fp + frameOff → stA.hp = st0.hp → stA.callStack.length = st0.callStack.length + 1 →
      PresOutside2 st0.mem stA.mem (st0.fp + frameOff) (st0.fp + frameOff + rtMaxRegs) 0 0 →
      stA.reg 0 = st0.reg a0 → stA.reg 1 = st0.reg a1 → stA.reg 2 = st0.reg a2 → stA.reg 3 = st0.reg a3 →
      callee.Pre stA ∧ callee.stepB stA ≤ kCal ∧ callee.heapB stA ≤ hCal)
    (hCalPres : ∀ stA memC hpC, stA.hp = st0.hp → callee.Pre stA → callee.Post stA memC hpC →
      PresOutside2 stA.mem memC stA.fp (stA.fp + rtMaxRegs) lo2 hi2) :
    ExecAt w fba csc prog fnId basePC (call4Ret3 calleeId frameOff a0 a1 a2 a3 d0 d1 d2) st0 (kCal + 8) hCal
      (fun st1 => st0.hp ≤ st1.hp ∧ st1.bank0 = st0.bank0 ∧
        PresOutside2 st0.mem st1.mem st0.fp (st0.fp + frameOff + rtMaxRegs) lo2 hi2 ∧
        (∀ r < frameOff, r ≠ d0 → r ≠ d1 → r ≠ d2 → st1.reg r = st0.reg r) ∧
        ∃ stA memC, stA.fp = st0.fp + frameOff ∧ stA.hp = st0.hp ∧
          PresOutside2 st0.mem stA.mem (st0.fp + frameOff) (st0.fp + frameOff + rtMaxRegs) 0 0 ∧
          callee.Post stA memC st1.hp ∧ PresOutside2 memC st1.mem st0.fp (st0.fp + frameOff) 0 0 ∧
          st1.reg d0 = memC (st0.fp + frameOff) ∧ st1.reg d1 = memC (st0.fp + frameOff + 1) ∧
          st1.reg d2 = memC (st0.fp + frameOff + 2)) := by
  have hCS0 : 3 * st0.callStack.length ≤ csc := cs_le hCS
  refine s_mov (maxR := maxR) (k2 := kCal + 7) (h2 := hCal) hC hFn hPC hFr hCS0 (sc_lt0_m hMax) (r_lt_m hMax ha0) fun s1 h1 hFr1 _ hC1 => ?_
  refine s_mov (maxR := maxR) (k2 := kCal + 6) (h2 := hCal) hC1 h1.fn h1.pc hFr1 (by rw [h1.cs]; exact hCS0) (sc_lt_m hMax) (r_lt_m hMax ha1) fun s2 h2 hFr2 _ hC2 => ?_
  refine s_mov (maxR := maxR) (k2 := kCal + 5) (h2 := hCal) hC2 h2.fn h2.pc hFr2 (by rw [h2.cs, h1.cs]; exact hCS0) (sc_lt_m hMax) (r_lt_m hMax ha2) fun s3 h3 hFr3 _ hC3 => ?_
  refine s_mov (maxR := maxR) (k2 := kCal + 4) (h2 := hCal) hC3 h3.fn h3.pc hFr3 (by rw [h3.cs, h2.cs, h1.cs]; exact hCS0) (sc_lt_m hMax) (r_lt_m hMax ha3) fun s4 h4 hFr4 _ hC4 => ?_
  have hfp4 : s4.fp = st0.fp := by rw [h4.fp, h3.fp, h2.fp, h1.fp]
  have hhp4 : s4.hp = st0.hp := by rw [h4.hp, h3.hp, h2.hp, h1.hp]
  have hcs4 : s4.callStack = st0.callStack := by rw [h4.cs, h3.cs, h2.cs, h1.cs]
  have hAfp : (vmCallEnter calleeId frameOff s4).fp = st0.fp + frameOff := by rw [vmCallEnter_fp, hfp4]
  have hAhp : (vmCallEnter calleeId frameOff s4).hp = st0.hp := by rw [vmCallEnter_hp, hhp4]
  have hAcs : (vmCallEnter calleeId frameOff s4).callStack.length = st0.callStack.length + 1 := by rw [vmCallEnter_cs, hcs4]
  have hPr0A : PresOutside2 st0.mem (vmCallEnter calleeId frameOff s4).mem (st0.fp + frameOff) (st0.fp + frameOff + rtMaxRegs) 0 0 := fun a ha _ => by
    rw [vmCallEnter_mem, h4.memNe a (by rw [h3.fp, h2.fp, h1.fp]; exact call_arg_ne ha), h3.memNe a (by rw [h2.fp, h1.fp]; exact call_arg_ne ha),
      h2.memNe a (by rw [h1.fp]; exact call_arg_ne ha), h1.memNe a (call_arg_ne0 ha)]
  have hA0 : (vmCallEnter calleeId frameOff s4).reg 0 = st0.reg a0 := by
    change s4.reg frameOff = st0.reg a0
    rw [h4.regNe frameOff sc_ne_add, h3.regNe frameOff sc_ne_add, h2.regNe frameOff sc_ne_add, h1.regSelf]
  have hA1 : (vmCallEnter calleeId frameOff s4).reg 1 = st0.reg a1 := by
    change s4.reg (frameOff + 1) = st0.reg a1
    rw [h4.regNe (frameOff + 1) add_ne_add, h3.regNe (frameOff + 1) add_ne_add, h2.regSelf, h1.regNe a1 (r_ne_sc ha1)]
  have hA2 : (vmCallEnter calleeId frameOff s4).reg 2 = st0.reg a2 := by
    change s4.reg (frameOff + 2) = st0.reg a2
    rw [h4.regNe (frameOff + 2) add_ne_add, h3.regSelf, h2.regNe a2 (r_ne_add ha2), h1.regNe a2 (r_ne_sc ha2)]
  have hA3 : (vmCallEnter calleeId frameOff s4).reg 3 = st0.reg a3 := by
    change s4.reg (frameOff + 3) = st0.reg a3
    rw [h4.regSelf, h3.regNe a3 (r_ne_add ha3), h2.regNe a3 (r_ne_add ha3), h1.regNe a3 (r_ne_sc ha3)]
  obtain ⟨hCalPre, hCalK, hCalH⟩ := hPre (vmCallEnter calleeId frameOff s4) hAfp hAhp hAcs hPr0A hA0 hA1 hA2 hA3
  refine exec_weaken (s_call (maxR := maxR) (k2 := 3) (h2 := 0) callee hC4 h4.fn h4.pc hFr4 (by rw [hcs4]; exact hCS)
    (by rw [hfp4]; exact fit_fp_add hFr hMax) hCalPre
    fun s5 hPost5 hFn5 hPC5 hfp5 _ hhp5a _ hBk5 hFr5 hCS5 hC5 => ?_) (call_step_le hCalK) (by rw [Nat.add_zero]; exact hCalH) (fun _ h => h)
  have hfp5' : s5.fp = st0.fp := hfp5.trans hfp4
  have hPr05 : PresOutside2 st0.mem s5.mem (st0.fp + frameOff) (st0.fp + frameOff + rtMaxRegs) lo2 hi2 := by
    have hP := hCalPres _ s5.mem s5.hp hAhp hCalPre hPost5
    rw [hAfp] at hP; exact presOutside2_trans (presOutside2_empty_right hPr0A) hP
  refine s_mov (maxR := maxR) (k2 := 2) (h2 := 0) hC5 hFn5 hPC5 hFr5 hCS5 (r_lt_m hMax hd0) (sc_lt0_m hMax) fun s6 h6 hFr6 hCS6 hC6 => ?_
  refine s_mov (maxR := maxR) (k2 := 1) (h2 := 0) hC6 h6.fn h6.pc hFr6 hCS6 (r_lt_m hMax hd1) (sc_lt_m hMax) fun s7 h7 hFr7 hCS7 hC7 => ?_
  refine e_mov (maxR := maxR) hC7 h7.fn h7.pc hFr7 hCS7 (r_lt_m hMax hd2) (sc_lt_m hMax) fun s8 h8 => ?_
  have h58Pr : PresOutside2 s5.mem s8.mem st0.fp (st0.fp + frameOff) 0 0 :=
    presOutside2_trans (by rw [← hfp5']; exact h6.pres hd0) <|
    presOutside2_trans (by rw [← hfp5', ← h6.fp]; exact h7.pres hd1)
      (by rw [← hfp5', ← h6.fp, ← h7.fp]; exact h8.pres hd2)
  refine ⟨by rw [h8.hp, h7.hp, h6.hp, ← hhp4]; exact hhp5a,
    by rw [h8.bank0, h7.bank0, h6.bank0, hBk5, h4.bank0, h3.bank0, h2.bank0, h1.bank0],
    presOutside2_trans (presOutside2_mono hPr05 ⟨Nat.le_add_right _ _, Nat.le_refl _⟩ ⟨Nat.le_refl _, Nat.le_refl _⟩)
      (presOutside2_mono (presOutside2_empty_right h58Pr) ⟨Nat.le_refl _, Nat.le_add_right _ _⟩ ⟨Nat.le_refl _, Nat.le_refl _⟩),
    fun r hr hr0 hr1 hr2 => by
      rw [h8.regNe r hr2, h7.regNe r hr1, h6.regNe r hr0]
      change s5.mem (s5.fp + r) = st0.mem (st0.fp + r); rw [hfp5']
      exact hPr05 (st0.fp + r) (Or.inl (Nat.add_lt_add_left hr _)) (call_fp_out hDisjF hr),
    vmCallEnter calleeId frameOff s4, s5.mem, hAfp, hAhp, hPr0A,
    by rw [h8.hp, h7.hp, h6.hp]; exact hPost5, h58Pr,
    by rw [h8.regNe d0 h02, h7.regNe d0 h01, h6.regSelf]; simp [VMState.reg, hfp5'],
    by rw [h8.regNe d1 h12, h7.regSelf, h6.regNe (frameOff + 1) (add_ne_r hd0)]; simp [VMState.reg, hfp5', Nat.add_assoc],
    by rw [h8.regSelf, h7.regNe (frameOff + 2) (add_ne_r hd1), h6.regNe (frameOff + 2) (add_ne_r hd0)]; simp [VMState.reg, hfp5', Nat.add_assoc]⟩

private structure Alloc1Post (maxR dst tmp tag : Nat) (st0 st1 : VMState) : Prop where
  hp : st1.hp = st0.hp + 1
  bank0 : st1.bank0 = st0.bank0
  pres : PresOutside2 st0.mem st1.mem st0.fp (st0.fp + maxR) st0.hp (st0.hp + 1)
  reg : ∀ r < maxR, r ≠ dst → r ≠ tmp → st1.reg r = st0.reg r
  dstVal : st1.reg dst = st0.hp
  m0 : st1.mem st0.hp = tag

private structure Alloc2Post (maxR dst tmp tag v1Reg : Nat) (st0 st1 : VMState) : Prop where
  hp : st1.hp = st0.hp + 2
  bank0 : st1.bank0 = st0.bank0
  pres : PresOutside2 st0.mem st1.mem st0.fp (st0.fp + maxR) st0.hp (st0.hp + 2)
  reg : ∀ r < maxR, r ≠ dst → r ≠ tmp → st1.reg r = st0.reg r
  dstVal : st1.reg dst = st0.hp
  m0 : st1.mem st0.hp = tag
  m1 : st1.mem (st0.hp + 1) = st0.reg v1Reg

private structure Alloc3Post (maxR dst tmp tag v1Reg v2Reg : Nat) (st0 st1 : VMState) : Prop where
  hp : st1.hp = st0.hp + 3
  bank0 : st1.bank0 = st0.bank0
  pres : PresOutside2 st0.mem st1.mem st0.fp (st0.fp + maxR) st0.hp (st0.hp + 3)
  reg : ∀ r < maxR, r ≠ dst → r ≠ tmp → st1.reg r = st0.reg r
  dstVal : st1.reg dst = st0.hp
  m0 : st1.mem st0.hp = tag
  m1 : st1.mem (st0.hp + 1) = st0.reg v1Reg
  m2 : st1.mem (st0.hp + 2) = st0.reg v2Reg

private structure Alloc4Post (maxR dst tmp tag len v1Reg v2Reg : Nat) (st0 st1 : VMState) : Prop where
  hp : st1.hp = st0.hp + 4
  bank0 : st1.bank0 = st0.bank0
  pres : PresOutside2 st0.mem st1.mem st0.fp (st0.fp + maxR) st0.hp (st0.hp + 4)
  reg : ∀ r < maxR, r ≠ dst → r ≠ tmp → st1.reg r = st0.reg r
  dstVal : st1.reg dst = st0.hp
  m0 : st1.mem st0.hp = tag
  m1 : st1.mem (st0.hp + 1) = len
  m2 : st1.mem (st0.hp + 2) = st0.reg v1Reg
  m3 : st1.mem (st0.hp + 3) = st0.reg v2Reg

private theorem exec_alloc1 {w fba csc : Nat} {prog : VMProg} {fnId basePC maxR dst tmp tag : Nat} {st0 : VMState}
    (hC : CodeAt prog fnId basePC (compileStmt basePC (alloc1Stmt dst tmp tag)))
    (hFn : st0.curFn = fnId) (hPC : st0.pc = basePC) (hw : 64 ≤ w)
    (hCS : 3 * st0.callStack.length ≤ csc) (hFr : Fits w (fba + st0.fp + maxR))
    (hd : dst < maxR) (ht : tmp < maxR) (hdt : dst ≠ tmp) (hTag : Fits w tag)
    (hHpFit : Fits w (fba + (st0.hp + 1))) (hHpFp : st0.hp + 1 ≤ st0.fp ∨ st0.fp + maxR ≤ st0.hp) :
    ExecAt w fba csc prog fnId basePC (alloc1Stmt dst tmp tag) st0 4 1
      (Alloc1Post maxR dst tmp tag st0) := by
  refine s_const (maxR := maxR) (k2 := 3) (h2 := 1) hC hFn hPC hFr hCS ht (fit15 hw 1) fun s1 h1 hFr1 hCS1 hC1 => ?_
  refine exec_weaken (s_alloc (maxR := maxR) (k2 := 2) (h2 := 0) hC1 h1.fn h1.pc hFr1 hCS1 hd ht
    (by rw [h1.hp, h1.regSelf]; exact Nat.lt_of_le_of_lt (Nat.le_add_left _ _) hHpFit) fun s2 h2 hFr2 hCS2 hC2 => ?_)
    (Nat.le_refl _) (by rw [h1.regSelf, Nat.add_zero]) (fun _ h => h)
  refine s_const (maxR := maxR) (k2 := 1) (h2 := 0) hC2 h2.fn h2.pc hFr2 hCS2 ht hTag fun s3 h3 hFr3 hCS3 hC3 => ?_
  have hs3d : s3.reg dst = st0.hp := by rw [h3.regNe dst hdt, h2.regSelf, h1.hp]
  refine e_store (maxR := maxR) hC3 h3.fn h3.pc hFr3 hCS3 hd ht
    (by rw [hs3d, Nat.add_zero]; exact fit_fba_hp0 hHpFit) fun s4 h4 => ?_
  have hfp3 : s3.fp = st0.fp := by rw [h3.fp, h2.fp, h1.fp]
  refine ⟨by rw [h4.hp, h3.hp, h2.hp, h1.hp, h1.regSelf], by rw [h4.bank0, h3.bank0, h2.bank0, h1.bank0],
    presOutside2_trans (h1.pres ht) <| presOutside2_trans (by rw [← h1.fp]; exact h2.pres hd) <|
      presOutside2_trans (by rw [← h1.fp, ← h2.fp]; exact h3.pres ht)
        (fun a _ ha2 => h4.memNe a (by rw [hs3d, Nat.add_zero]; exact memNe_out0 ha2 (Nat.lt_succ_self _))),
    fun r hr hrd hrt => by
      have hs4r : s4.reg r = s3.reg r := by
        simp only [VMState.reg, h4.fp]
        rw [h4.memNe _ (by rw [hfp3, hs3d, Nat.add_zero]; exact disj_ne_fp0 hHpFp (by decide) hr)]
      rw [hs4r, h3.regNe r hrt, h2.regNe r hrd, h1.regNe r hrt],
    by have hs4d : s4.reg dst = s3.reg dst := by
         simp only [VMState.reg, h4.fp]
         rw [h4.memNe _ (by rw [hfp3, hs3d, Nat.add_zero]; exact disj_ne_fp0 hHpFp (by decide) hd)]
       exact hs4d.trans hs3d,
    by rw [show st0.hp = s3.reg dst + 0 by rw [hs3d, Nat.add_zero], h4.memSelf, h3.regSelf]⟩

private theorem exec_alloc2 {w fba csc : Nat} {prog : VMProg} {fnId basePC maxR dst tmp tag v1Reg : Nat} {st0 : VMState}
    (hC : CodeAt prog fnId basePC (compileStmt basePC (alloc2Stmt dst tmp tag v1Reg)))
    (hFn : st0.curFn = fnId) (hPC : st0.pc = basePC) (hw : 64 ≤ w)
    (hCS : 3 * st0.callStack.length ≤ csc) (hFr : Fits w (fba + st0.fp + maxR))
    (hd : dst < maxR) (ht : tmp < maxR) (hv1 : v1Reg < maxR)
    (hdt : dst ≠ tmp) (hd1 : v1Reg ≠ dst) (ht1 : v1Reg ≠ tmp) (hTag : Fits w tag)
    (hHpFit : Fits w (fba + (st0.hp + 2))) (hHpFp : st0.hp + 2 ≤ st0.fp ∨ st0.fp + maxR ≤ st0.hp) :
    ExecAt w fba csc prog fnId basePC (alloc2Stmt dst tmp tag v1Reg) st0 5 2
      (Alloc2Post maxR dst tmp tag v1Reg st0) := by
  refine s_const (maxR := maxR) (k2 := 4) (h2 := 2) hC hFn hPC hFr hCS ht (fit15 hw 2) fun s1 h1 hFr1 hCS1 hC1 => ?_
  refine exec_weaken (s_alloc (maxR := maxR) (k2 := 3) (h2 := 0) hC1 h1.fn h1.pc hFr1 hCS1 hd ht
    (by rw [h1.hp, h1.regSelf]; exact Nat.lt_of_le_of_lt (Nat.le_add_left _ _) hHpFit) fun s2 h2 hFr2 hCS2 hC2 => ?_)
    (Nat.le_refl _) (by rw [h1.regSelf, Nat.add_zero]) (fun _ h => h)
  refine s_const (maxR := maxR) (k2 := 2) (h2 := 0) hC2 h2.fn h2.pc hFr2 hCS2 ht hTag fun s3 h3 hFr3 hCS3 hC3 => ?_
  have hs3d : s3.reg dst = st0.hp := by rw [h3.regNe dst hdt, h2.regSelf, h1.hp]
  have hfp3 : s3.fp = st0.fp := by rw [h3.fp, h2.fp, h1.fp]
  refine s_store (maxR := maxR) (k2 := 1) (h2 := 0) hC3 h3.fn h3.pc hFr3 hCS3 hd ht
    (by rw [hs3d, Nat.add_zero]; exact fit_fba_hp0 hHpFit) fun s4 h4 hFr4 hCS4 hC4 => ?_
  have hs4reg : ∀ r < maxR, s4.reg r = s3.reg r := fun r hr => by
    simp only [VMState.reg, h4.fp, hfp3]
    rw [h4.memNe _ (by rw [hs3d, Nat.add_zero]; exact disj_ne_fp0 hHpFp (by decide) hr)]
  have hs4d : s4.reg dst = st0.hp := (hs4reg dst hd).trans hs3d
  refine e_store (maxR := maxR) hC4 h4.fn h4.pc hFr4 hCS4 hd hv1
    (by rw [hs4d]; exact fit_fba_hp_lt (by decide : 1 < 2) hHpFit) fun s5 h5 => ?_
  have hs5reg : ∀ r < maxR, s5.reg r = s3.reg r := fun r hr => by
    rw [← hs4reg r hr]; simp only [VMState.reg, h5.fp]
    rw [h5.memNe _ (by rw [h4.fp, hfp3, hs4d]; exact disj_ne_fp hHpFp (by decide : 1 < 2) hr)]
  refine ⟨by rw [h5.hp, h4.hp, h3.hp, h2.hp, h1.hp, h1.regSelf], by rw [h5.bank0, h4.bank0, h3.bank0, h2.bank0, h1.bank0],
    presOutside2_trans (h1.pres ht) <| presOutside2_trans (by rw [← h1.fp]; exact h2.pres hd) <|
      presOutside2_trans (by rw [← h1.fp, ← h2.fp]; exact h3.pres ht) <|
      presOutside2_trans (fun a _ ha2 => h4.memNe a (by rw [hs3d, Nat.add_zero]; exact memNe_out0 ha2 (Nat.lt_add_of_pos_right (by decide : 0 < 2))))
        (fun a _ ha2 => h5.memNe a (by rw [hs4d]; exact memNe_out ha2 (Nat.le_succ _) (Nat.add_lt_add_left (by decide : 1 < 2) _))),
    fun r hr hrd hrt => by rw [hs5reg r hr, h3.regNe r hrt, h2.regNe r hrd, h1.regNe r hrt],
    (hs5reg dst hd).trans hs3d,
    by rw [h5.memNe st0.hp (by rw [hs4d]; exact sc_ne_add), show st0.hp = s3.reg dst + 0 by rw [hs3d, Nat.add_zero], h4.memSelf, h3.regSelf],
    by rw [show st0.hp + 1 = s4.reg dst + 1 by rw [hs4d], h5.memSelf, hs4reg v1Reg hv1, h3.regNe v1Reg ht1, h2.regNe v1Reg hd1, h1.regNe v1Reg ht1]⟩

private theorem exec_alloc3 {w fba csc : Nat} {prog : VMProg} {fnId basePC maxR dst tmp tag v1Reg v2Reg : Nat} {st0 : VMState}
    (hC : CodeAt prog fnId basePC (compileStmt basePC (alloc3Stmt dst tmp tag v1Reg v2Reg)))
    (hFn : st0.curFn = fnId) (hPC : st0.pc = basePC) (hw : 64 ≤ w)
    (hCS : 3 * st0.callStack.length ≤ csc) (hFr : Fits w (fba + st0.fp + maxR))
    (hd : dst < maxR) (ht : tmp < maxR) (hv1 : v1Reg < maxR) (hv2 : v2Reg < maxR)
    (hdt : dst ≠ tmp) (hd1 : v1Reg ≠ dst) (ht1 : v1Reg ≠ tmp) (hd2 : v2Reg ≠ dst) (ht2 : v2Reg ≠ tmp)
    (hTag : Fits w tag) (hHpFit : Fits w (fba + (st0.hp + 3))) (hHpFp : st0.hp + 3 ≤ st0.fp ∨ st0.fp + maxR ≤ st0.hp) :
    ExecAt w fba csc prog fnId basePC (alloc3Stmt dst tmp tag v1Reg v2Reg) st0 6 3
      (Alloc3Post maxR dst tmp tag v1Reg v2Reg st0) := by
  refine s_const (maxR := maxR) (k2 := 5) (h2 := 3) hC hFn hPC hFr hCS ht (fit15 hw 3) fun s1 h1 hFr1 hCS1 hC1 => ?_
  refine exec_weaken (s_alloc (maxR := maxR) (k2 := 4) (h2 := 0) hC1 h1.fn h1.pc hFr1 hCS1 hd ht
    (by rw [h1.hp, h1.regSelf]; exact Nat.lt_of_le_of_lt (Nat.le_add_left _ _) hHpFit) fun s2 h2 hFr2 hCS2 hC2 => ?_)
    (Nat.le_refl _) (by rw [h1.regSelf, Nat.add_zero]) (fun _ h => h)
  refine s_const (maxR := maxR) (k2 := 3) (h2 := 0) hC2 h2.fn h2.pc hFr2 hCS2 ht hTag fun s3 h3 hFr3 hCS3 hC3 => ?_
  have hs3d : s3.reg dst = st0.hp := by rw [h3.regNe dst hdt, h2.regSelf, h1.hp]
  have hfp3 : s3.fp = st0.fp := by rw [h3.fp, h2.fp, h1.fp]
  refine s_store (maxR := maxR) (k2 := 2) (h2 := 0) hC3 h3.fn h3.pc hFr3 hCS3 hd ht
    (by rw [hs3d, Nat.add_zero]; exact fit_fba_hp0 hHpFit) fun s4 h4 hFr4 hCS4 hC4 => ?_
  have hs4reg : ∀ r < maxR, s4.reg r = s3.reg r := fun r hr => by
    simp only [VMState.reg, h4.fp, hfp3]
    rw [h4.memNe _ (by rw [hs3d, Nat.add_zero]; exact disj_ne_fp0 hHpFp (by decide) hr)]
  have hs4d : s4.reg dst = st0.hp := (hs4reg dst hd).trans hs3d
  refine s_store (maxR := maxR) (k2 := 1) (h2 := 0) hC4 h4.fn h4.pc hFr4 hCS4 hd hv1
    (by rw [hs4d]; exact fit_fba_hp_lt (by decide : 1 < 3) hHpFit) fun s5 h5 hFr5 hCS5 hC5 => ?_
  have hs5reg : ∀ r < maxR, s5.reg r = s3.reg r := fun r hr => by
    rw [← hs4reg r hr]; simp only [VMState.reg, h5.fp]
    rw [h5.memNe _ (by rw [h4.fp, hfp3, hs4d]; exact disj_ne_fp hHpFp (by decide : 1 < 3) hr)]
  have hs5d : s5.reg dst = st0.hp := (hs5reg dst hd).trans hs3d
  refine e_store (maxR := maxR) hC5 h5.fn h5.pc hFr5 hCS5 hd hv2
    (by rw [hs5d]; exact fit_fba_hp_lt (by decide : 2 < 3) hHpFit) fun s6 h6 => ?_
  have hs6reg : ∀ r < maxR, s6.reg r = s3.reg r := fun r hr => by
    rw [← hs5reg r hr]; simp only [VMState.reg, h6.fp]
    rw [h6.memNe _ (by rw [h5.fp, h4.fp, hfp3, hs5d]; exact disj_ne_fp hHpFp (by decide : 2 < 3) hr)]
  refine ⟨by rw [h6.hp, h5.hp, h4.hp, h3.hp, h2.hp, h1.hp, h1.regSelf],
    by rw [h6.bank0, h5.bank0, h4.bank0, h3.bank0, h2.bank0, h1.bank0],
    presOutside2_trans (h1.pres ht) <| presOutside2_trans (by rw [← h1.fp]; exact h2.pres hd) <|
      presOutside2_trans (by rw [← h1.fp, ← h2.fp]; exact h3.pres ht) <|
      presOutside2_trans (fun a _ ha2 => h4.memNe a (by rw [hs3d, Nat.add_zero]; exact memNe_out0 ha2 (Nat.lt_add_of_pos_right (by decide : 0 < 3)))) <|
      presOutside2_trans (fun a _ ha2 => h5.memNe a (by rw [hs4d]; exact memNe_out ha2 (Nat.le_succ _) (Nat.add_lt_add_left (by decide : 1 < 3) _)))
        (fun a _ ha2 => h6.memNe a (by rw [hs5d]; exact memNe_out ha2 (Nat.le_add_right _ 2) (Nat.add_lt_add_left (by decide : 2 < 3) _))),
    fun r hr hrd hrt => by rw [hs6reg r hr, h3.regNe r hrt, h2.regNe r hrd, h1.regNe r hrt],
    (hs6reg dst hd).trans hs3d,
    by rw [h6.memNe st0.hp (by rw [hs5d]; exact sc_ne_add), h5.memNe st0.hp (by rw [hs4d]; exact sc_ne_add),
           show st0.hp = s3.reg dst + 0 by rw [hs3d, Nat.add_zero], h4.memSelf, h3.regSelf],
    by rw [h6.memNe (st0.hp + 1) (by rw [hs5d]; exact add_ne_add), show st0.hp + 1 = s4.reg dst + 1 by rw [hs4d],
           h5.memSelf, hs4reg v1Reg hv1, h3.regNe v1Reg ht1, h2.regNe v1Reg hd1, h1.regNe v1Reg ht1],
    by rw [show st0.hp + 2 = s5.reg dst + 2 by rw [hs5d], h6.memSelf, hs5reg v2Reg hv2, h3.regNe v2Reg ht2, h2.regNe v2Reg hd2, h1.regNe v2Reg ht2]⟩

private theorem exec_alloc4 {w fba csc : Nat} {prog : VMProg} {fnId basePC maxR dst tmp tag len v1Reg v2Reg : Nat} {st0 : VMState}
    (hC : CodeAt prog fnId basePC (compileStmt basePC (alloc4Stmt dst tmp tag len v1Reg v2Reg)))
    (hFn : st0.curFn = fnId) (hPC : st0.pc = basePC) (hw : 64 ≤ w)
    (hCS : 3 * st0.callStack.length ≤ csc) (hFr : Fits w (fba + st0.fp + maxR))
    (hd : dst < maxR) (ht : tmp < maxR) (hv1 : v1Reg < maxR) (hv2 : v2Reg < maxR)
    (hdt : dst ≠ tmp) (hd1 : v1Reg ≠ dst) (ht1 : v1Reg ≠ tmp) (hd2 : v2Reg ≠ dst) (ht2 : v2Reg ≠ tmp)
    (hTag : Fits w tag) (hLen : Fits w len)
    (hHpFit : Fits w (fba + (st0.hp + 4))) (hHpFp : st0.hp + 4 ≤ st0.fp ∨ st0.fp + maxR ≤ st0.hp) :
    ExecAt w fba csc prog fnId basePC (alloc4Stmt dst tmp tag len v1Reg v2Reg) st0 8 4
      (Alloc4Post maxR dst tmp tag len v1Reg v2Reg st0) := by
  refine s_const (maxR := maxR) (k2 := 7) (h2 := 4) hC hFn hPC hFr hCS ht (fit15 hw 4) fun s1 h1 hFr1 hCS1 hC1 => ?_
  refine exec_weaken (s_alloc (maxR := maxR) (k2 := 6) (h2 := 0) hC1 h1.fn h1.pc hFr1 hCS1 hd ht
    (by rw [h1.hp, h1.regSelf]; exact Nat.lt_of_le_of_lt (Nat.le_add_left _ _) hHpFit) fun s2 h2 hFr2 hCS2 hC2 => ?_)
    (Nat.le_refl _) (by rw [h1.regSelf, Nat.add_zero]) (fun _ h => h)
  refine s_const (maxR := maxR) (k2 := 5) (h2 := 0) hC2 h2.fn h2.pc hFr2 hCS2 ht hTag fun s3 h3 hFr3 hCS3 hC3 => ?_
  have hs3d : s3.reg dst = st0.hp := by rw [h3.regNe dst hdt, h2.regSelf, h1.hp]
  have hfp3 : s3.fp = st0.fp := by rw [h3.fp, h2.fp, h1.fp]
  refine s_store (maxR := maxR) (k2 := 4) (h2 := 0) hC3 h3.fn h3.pc hFr3 hCS3 hd ht
    (by rw [hs3d, Nat.add_zero]; exact fit_fba_hp0 hHpFit) fun s4 h4 hFr4 hCS4 hC4 => ?_
  have hs4reg : ∀ r < maxR, s4.reg r = s3.reg r := fun r hr => by
    simp only [VMState.reg, h4.fp, hfp3]
    rw [h4.memNe _ (by rw [hs3d, Nat.add_zero]; exact disj_ne_fp0 hHpFp (by decide) hr)]
  refine s_const (maxR := maxR) (k2 := 3) (h2 := 0) hC4 h4.fn h4.pc hFr4 hCS4 ht hLen fun s5 h5 hFr5 hCS5 hC5 => ?_
  have hfp5 : s5.fp = st0.fp := by rw [h5.fp, h4.fp, hfp3]
  have hs5d : s5.reg dst = st0.hp := by rw [h5.regNe dst hdt, hs4reg dst hd, hs3d]
  refine s_store (maxR := maxR) (k2 := 2) (h2 := 0) hC5 h5.fn h5.pc hFr5 hCS5 hd ht
    (by rw [hs5d]; exact fit_fba_hp_lt (by decide : 1 < 4) hHpFit) fun s6 h6 hFr6 hCS6 hC6 => ?_
  have hs6reg : ∀ r < maxR, s6.reg r = s5.reg r := fun r hr => by
    simp only [VMState.reg, h6.fp, hfp5]
    rw [h6.memNe _ (by rw [hs5d]; exact disj_ne_fp hHpFp (by decide : 1 < 4) hr)]
  have hs6d : s6.reg dst = st0.hp := (hs6reg dst hd).trans hs5d
  refine s_store (maxR := maxR) (k2 := 1) (h2 := 0) hC6 h6.fn h6.pc hFr6 hCS6 hd hv1
    (by rw [hs6d]; exact fit_fba_hp_lt (by decide : 2 < 4) hHpFit) fun s7 h7 hFr7 hCS7 hC7 => ?_
  have hs7reg : ∀ r < maxR, s7.reg r = s5.reg r := fun r hr => by
    rw [← hs6reg r hr]; simp only [VMState.reg, h7.fp]
    rw [h7.memNe _ (by rw [h6.fp, hfp5, hs6d]; exact disj_ne_fp hHpFp (by decide : 2 < 4) hr)]
  have hs7d : s7.reg dst = st0.hp := (hs7reg dst hd).trans hs5d
  refine e_store (maxR := maxR) hC7 h7.fn h7.pc hFr7 hCS7 hd hv2
    (by rw [hs7d]; exact fit_fba_hp_lt (by decide : 3 < 4) hHpFit) fun s8 h8 => ?_
  have hs8reg : ∀ r < maxR, s8.reg r = s5.reg r := fun r hr => by
    rw [← hs7reg r hr]; simp only [VMState.reg, h8.fp]
    rw [h8.memNe _ (by rw [h7.fp, h6.fp, hfp5, hs7d]; exact disj_ne_fp hHpFp (by decide : 3 < 4) hr)]
  refine ⟨by rw [h8.hp, h7.hp, h6.hp, h5.hp, h4.hp, h3.hp, h2.hp, h1.hp, h1.regSelf],
    by rw [h8.bank0, h7.bank0, h6.bank0, h5.bank0, h4.bank0, h3.bank0, h2.bank0, h1.bank0],
    presOutside2_trans (h1.pres ht) <| presOutside2_trans (by rw [← h1.fp]; exact h2.pres hd) <|
      presOutside2_trans (by rw [← h1.fp, ← h2.fp]; exact h3.pres ht) <|
      presOutside2_trans (fun a _ ha2 => h4.memNe a (by rw [hs3d, Nat.add_zero]; exact memNe_out0 ha2 (Nat.lt_add_of_pos_right (by decide : 0 < 4)))) <|
      presOutside2_trans (by rw [← hfp3, ← h4.fp]; exact h5.pres ht) <|
      presOutside2_trans (fun a _ ha2 => h6.memNe a (by rw [hs5d]; exact memNe_out ha2 (Nat.le_succ _) (Nat.add_lt_add_left (by decide : 1 < 4) _))) <|
      presOutside2_trans (fun a _ ha2 => h7.memNe a (by rw [hs6d]; exact memNe_out ha2 (Nat.le_add_right _ 2) (Nat.add_lt_add_left (by decide : 2 < 4) _)))
        (fun a _ ha2 => h8.memNe a (by rw [hs7d]; exact memNe_out ha2 (Nat.le_add_right _ 3) (Nat.add_lt_add_left (by decide : 3 < 4) _))),
    fun r hr hrd hrt => by rw [hs8reg r hr, h5.regNe r hrt, hs4reg r hr, h3.regNe r hrt, h2.regNe r hrd, h1.regNe r hrt],
    (hs8reg dst hd).trans hs5d,
    by rw [h8.memNe st0.hp (by rw [hs7d]; exact sc_ne_add), h7.memNe st0.hp (by rw [hs6d]; exact sc_ne_add),
           h6.memNe st0.hp (by rw [hs5d]; exact sc_ne_add), h5.memNe st0.hp (by rw [h4.fp, hfp3]; exact (disj_ne_fp0 hHpFp (by decide) ht).symm),
           show st0.hp = s3.reg dst + 0 by rw [hs3d, Nat.add_zero], h4.memSelf, h3.regSelf],
    by rw [h8.memNe (st0.hp + 1) (by rw [hs7d]; exact add_ne_add), h7.memNe (st0.hp + 1) (by rw [hs6d]; exact add_ne_add),
           show st0.hp + 1 = s5.reg dst + 1 by rw [hs5d], h6.memSelf, h5.regSelf],
    by rw [h8.memNe (st0.hp + 2) (by rw [hs7d]; exact add_ne_add), show st0.hp + 2 = s6.reg dst + 2 by rw [hs6d],
           h7.memSelf, hs6reg v1Reg hv1, h5.regNe v1Reg ht1, hs4reg v1Reg hv1, h3.regNe v1Reg ht1, h2.regNe v1Reg hd1, h1.regNe v1Reg ht1],
    by rw [show st0.hp + 3 = s7.reg dst + 3 by rw [hs7d], h8.memSelf, hs7reg v2Reg hv2, h5.regNe v2Reg ht2, hs4reg v2Reg hv2, h3.regNe v2Reg ht2, h2.regNe v2Reg hd2, h1.regNe v2Reg ht2]⟩

/-! ### 3.2 Schema Budget Functions, Compilers, Code-Length & `StmtFitsW` -/

/-- Word-width fit predicate for schemas (`WireSchema.fitsW`). -/
abbrev SchemaFitsW (w : Nat) (s : WireSchema) : Prop := s.fitsW w

mutual
/-- Caller scratch registers (below the `rtMaxRegs` callee window) needed by `compileEncSchema`. -/
@[expose] def encScratchRegs : WireSchema → Nat
  | .unit | .bytes => 0
  | .bool | .nat | .fin _ => 1
  | .uint8 | .uint32 => 2
  | .fixedBytes _ => 5
  | .opt inner => 2 + encScratchRegs inner
  | .sum a b => 3 + max (encScratchRegs a) (encScratchRegs b)
  | .pair a b => 1 + max (encScratchRegs a) (encScratchRegs b)
  | .list elem => 3 + encScratchRegs elem
  | .natTagged branches => 2 + encScratchRegsBranches branches

/-- Scratch register budget for `compileEncBranches`. -/
@[expose] def encScratchRegsBranches : List WireSchema → Nat
  | [] => 0
  | s :: ss => max (1 + encScratchRegs s) (encScratchRegsBranches ss)
end

mutual
/-- Caller scratch registers (below the `rtMaxRegs` callee window) needed by `compileDecSchema`. -/
@[expose] def decScratchRegs : WireSchema → Nat
  | .unit => 1
  | .bool | .nat | .fin _ | .uint8 | .uint32 => 2
  | .bytes => 0
  | .fixedBytes _ => 6
  | .opt inner => 3 + decScratchRegs inner
  | .sum a b => 3 + max (decScratchRegs a) (decScratchRegs b)
  | .pair a b => 3 + max (decScratchRegs a) (decScratchRegs b)
  | .list elem => 6 + decScratchRegs elem
  | .natTagged branches => 3 + decScratchRegsBranches branches

/-- Scratch register budget for `compileDecBranches`. -/
@[expose] def decScratchRegsBranches : List WireSchema → Nat
  | [] => 0
  | s :: ss => max (1 + decScratchRegs s) (decScratchRegsBranches ss)
end

mutual
/-- Additive base VM step budget for `compileEncSchema`. -/
@[expose] def encStepBase : WireSchema → Nat
  | .unit => 0
  | .bool => 23
  | .nat | .fin _ => 14
  | .uint8 => 136
  | .uint32 => 496
  | .bytes => 18
  | .fixedBytes _ => 6
  | .opt inner => 28 + encStepBase inner
  | .sum a b => 28 + max (encStepBase a) (encStepBase b)
  | .pair a b => 2 + encStepBase a + encStepBase b
  | .list _ => 26
  | .natTagged branches => 18 + 3 * branches.length + encStepBaseBranches branches

/-- Maximum `encStepBase` across `natTagged` branches. -/
@[expose] def encStepBaseBranches : List WireSchema → Nat
  | [] => 0
  | s :: ss => max (encStepBase s) (encStepBaseBranches ss)
end

mutual
/-- Per-bit linear VM step slope for `compileEncSchema`. -/
@[expose] def encStepPerBit : WireSchema → Nat
  | .unit | .bool | .uint8 | .uint32 => 0
  | .nat | .fin _ => 11
  | .bytes => 16
  | .fixedBytes _ => 18
  | .opt inner => encStepPerBit inner
  | .sum a b => max (encStepPerBit a) (encStepPerBit b)
  | .pair a b => max (encStepPerBit a) (encStepPerBit b)
  | .list elem => max (encStepPerBit elem) (27 + encStepBase elem)
  | .natTagged branches => max 11 (encStepPerBitBranches branches)

/-- Maximum `encStepPerBit` across `natTagged` branches. -/
@[expose] def encStepPerBitBranches : List WireSchema → Nat
  | [] => 0
  | s :: ss => max (encStepPerBit s) (encStepPerBitBranches ss)
end

mutual
/-- Additive base VM step budget for `compileDecSchema`. -/
@[expose] def decStepBase : WireSchema → Nat
  | .unit => 5
  | .bool => 31
  | .nat => 36
  | .fin _ => 38
  | .uint8 => 124
  | .uint32 => 412
  | .bytes => 50
  | .fixedBytes _ => 18
  | .opt inner => 38 + decStepBase inner
  | .sum a b => 38 + max (decStepBase a) (decStepBase b)
  | .pair a b => 12 + decStepBase a + decStepBase b
  | .list _ => 42
  | .natTagged branches => 42 + 3 * branches.length + decStepBaseBranches branches

/-- Maximum `decStepBase` across `natTagged` branches. -/
@[expose] def decStepBaseBranches : List WireSchema → Nat
  | [] => 0
  | s :: ss => max (decStepBase s) (decStepBaseBranches ss)
end

mutual
/-- Per-bit linear VM step slope for `compileDecSchema`. -/
@[expose] def decStepPerBit : WireSchema → Nat
  | .unit | .bool | .uint8 | .uint32 => 0
  | .nat | .fin _ => 14
  | .bytes => 14
  | .fixedBytes _ => 16
  | .opt inner => decStepPerBit inner
  | .sum a b => max (decStepPerBit a) (decStepPerBit b)
  | .pair a b => max (decStepPerBit a) (decStepPerBit b)
  | .list elem => max (decStepPerBit elem) (49 + decStepBase elem)
  | .natTagged branches => max 14 (decStepPerBitBranches branches)

/-- Maximum `decStepPerBit` across `natTagged` branches. -/
@[expose] def decStepPerBitBranches : List WireSchema → Nat
  | [] => 0
  | s :: ss => max (decStepPerBit s) (decStepPerBitBranches ss)
end

mutual
/-- Additive base heap-word budget for `compileDecSchema`. -/
@[expose] def decHeapBase : WireSchema → Nat
  | .unit => 1
  | .bool | .nat | .fin _ | .uint8 | .uint32 | .bytes | .fixedBytes _ => 2
  | .opt inner => 4 + decHeapBase inner
  | .sum a b => 3 + max (decHeapBase a) (decHeapBase b)
  | .pair a b => 4 + decHeapBase a + decHeapBase b
  | .list _ => 0
  | .natTagged branches => 3 + decHeapBaseBranches branches

/-- Maximum `decHeapBase` across `natTagged` branches. -/
@[expose] def decHeapBaseBranches : List WireSchema → Nat
  | [] => 0
  | s :: ss => max (decHeapBase s) (decHeapBaseBranches ss)
end

mutual
/-- Per-bit linear heap-word slope for `compileDecSchema`. -/
@[expose] def decHeapPerBit : WireSchema → Nat
  | .unit | .bool | .nat | .fin _ | .uint8 | .uint32 => 0
  | .bytes | .fixedBytes _ => 1
  | .opt inner => decHeapPerBit inner
  | .sum a b => max (decHeapPerBit a) (decHeapPerBit b)
  | .pair a b => max (decHeapPerBit a) (decHeapPerBit b)
  | .list elem => max (decHeapPerBit elem) (6 + decHeapBase elem)
  | .natTagged branches => decHeapPerBitBranches branches

/-- Maximum `decHeapPerBit` across `natTagged` branches. -/
@[expose] def decHeapPerBitBranches : List WireSchema → Nat
  | [] => 0
  | s :: ss => max (decHeapPerBit s) (decHeapPerBitBranches ss)
end

/-- Linear heap-word upper bound for decoding a slice of length `nBits`. -/
@[expose] def decHeapBound (s : WireSchema) (nBits : Nat) : Nat :=
  decHeapBase s + decHeapPerBit s * nBits

/-- Bits consumed on success (`bs.length - rest.length`) or full remaining slice on failure (`bs.length`). -/
@[expose] def decRemUsed (w : Nat) (s : WireSchema) (bs : List Bool) : Nat :=
  match decodeW w s bs with
  | some (_, rest) => bs.length - rest.length
  | none => bs.length

mutual
/-- Generic `WireSchema` encoder compiler targeting the 9-function leaf runtime `rt`. -/
@[expose] def compileEncSchema (rt : WireRTIds) : WireSchema → Nat → Nat → Nat → Nat → Stmt
  | .unit, _, _, _, _ => .skip
  | .bool, valReg, bufReg, posReg, scratch =>
      .load scratch valReg 1 ;; call3Ret1 rt.writeBitId (scratch + 1) bufReg posReg scratch posReg
  | .nat, valReg, bufReg, posReg, scratch =>
      .load scratch valReg 1 ;; call3Ret1 rt.encNatId (scratch + 1) scratch bufReg posReg posReg
  | .fin _, valReg, bufReg, posReg, scratch =>
      .load scratch valReg 1 ;; call3Ret1 rt.encNatId (scratch + 1) scratch bufReg posReg posReg
  | .uint8, valReg, bufReg, posReg, scratch =>
      .load scratch valReg 1 ;; .const (scratch + 1) 8 ;;
      call4Ret1 rt.encFixedBitsId (scratch + 2) scratch (scratch + 1) bufReg posReg posReg
  | .uint32, valReg, bufReg, posReg, scratch =>
      .load scratch valReg 1 ;; .const (scratch + 1) 32 ;;
      call4Ret1 rt.encFixedBitsId (scratch + 2) scratch (scratch + 1) bufReg posReg posReg
  | .bytes, valReg, bufReg, posReg, scratch =>
      call3Ret1 rt.encBytesId scratch valReg bufReg posReg posReg
  | .fixedBytes len, valReg, bufReg, posReg, scratch =>
      .const scratch 0 ;; .const (scratch + 1) len ;; .const (scratch + 2) 1 ;; .const (scratch + 3) 8 ;;
      .whileLt scratch (scratch + 1) (
        .bin .add (scratch + 4) valReg scratch ;; .load (scratch + 4) (scratch + 4) 2 ;;
        call4Ret1 rt.encFixedBitsId (scratch + 5) (scratch + 4) (scratch + 3) bufReg posReg posReg ;;
        .bin .add scratch scratch (scratch + 2))
  | .opt inner, valReg, bufReg, posReg, scratch =>
      .load scratch valReg 1 ;; .const (scratch + 1) 0 ;;
      .iteEq scratch (scratch + 1)
        (call3Ret1 rt.writeBitId (scratch + 2) bufReg posReg scratch posReg)
        (call3Ret1 rt.writeBitId (scratch + 2) bufReg posReg scratch posReg ;;
         .load (scratch + 1) valReg 2 ;;
         compileEncSchema rt inner (scratch + 1) bufReg posReg (scratch + 2))
  | .sum a b, valReg, bufReg, posReg, scratch =>
      .load scratch valReg 1 ;;
      call3Ret1 rt.writeBitId (scratch + 2) bufReg posReg scratch posReg ;;
      .load (scratch + 1) valReg 2 ;; .const (scratch + 2) 0 ;;
      .iteEq scratch (scratch + 2)
        (compileEncSchema rt a (scratch + 1) bufReg posReg (scratch + 3))
        (compileEncSchema rt b (scratch + 1) bufReg posReg (scratch + 3))
  | .pair a b, valReg, bufReg, posReg, scratch =>
      .load scratch valReg 2 ;; compileEncSchema rt a scratch bufReg posReg (scratch + 1) ;;
      .load scratch valReg 3 ;; compileEncSchema rt b scratch bufReg posReg (scratch + 1)
  | .list elem, valReg, bufReg, posReg, scratch =>
      .mov scratch valReg ;; .const (scratch + 1) 0 ;;
      .whileNeq scratch (scratch + 1) (
        .const (scratch + 2) 1 ;;
        call3Ret1 rt.writeBitId (scratch + 3) bufReg posReg (scratch + 2) posReg ;;
        .load (scratch + 2) scratch 1 ;;
        compileEncSchema rt elem (scratch + 2) bufReg posReg (scratch + 3) ;;
        .load scratch scratch 2) ;;
      call3Ret1 rt.writeBitId (scratch + 2) bufReg posReg (scratch + 1) posReg
  | .natTagged branches, valReg, bufReg, posReg, scratch =>
      .load scratch valReg 1 ;;
      call3Ret1 rt.encNatId (scratch + 2) scratch bufReg posReg posReg ;;
      .load (scratch + 1) valReg 2 ;;
      compileEncBranches rt branches 0 scratch (scratch + 1) bufReg posReg (scratch + 2)

/-- Branch dispatcher for `.natTagged` encoding. -/
@[expose] def compileEncBranches (rt : WireRTIds) : List WireSchema → Nat → Nat → Nat → Nat → Nat → Nat → Stmt
  | [], _, _, _, _, _, _ => .skip
  | s :: ss, idx, tagReg, payReg, bufReg, posReg, scratch =>
      .const scratch idx ;;
      .iteEq tagReg scratch
        (compileEncSchema rt s payReg bufReg posReg (scratch + 1))
        (compileEncBranches rt ss (idx + 1) tagReg payReg bufReg posReg scratch)
end

mutual
/-- Generic total `WireSchema` decoder compiler targeting the 9-function leaf runtime `rt`. -/
@[expose] def compileDecSchema (rt : WireRTIds) : WireSchema → Nat → Nat → Nat → Nat → Nat → Nat → Stmt
  | .unit, _, _, _, okReg, dstReg, scratch =>
      alloc1Stmt dstReg scratch 0 ;; .const okReg 1
  | .bool, bufReg, posReg, endReg, okReg, dstReg, scratch =>
      call3Ret3 rt.readBitId (scratch + 1) bufReg posReg endReg okReg scratch posReg ;;
      .const (scratch + 1) 1 ;;
      .iteEq okReg (scratch + 1) (alloc2Stmt dstReg (scratch + 1) 1 scratch) .skip
  | .nat, bufReg, posReg, endReg, okReg, dstReg, scratch =>
      call3Ret3 rt.decNatId (scratch + 1) bufReg posReg endReg okReg scratch posReg ;;
      .const (scratch + 1) 1 ;;
      .iteEq okReg (scratch + 1) (alloc2Stmt dstReg (scratch + 1) 2 scratch) .skip
  | .fin bound, bufReg, posReg, endReg, okReg, dstReg, scratch =>
      call3Ret3 rt.decNatId (scratch + 1) bufReg posReg endReg okReg scratch posReg ;;
      .const (scratch + 1) 1 ;;
      .iteEq okReg (scratch + 1)
        (.const (scratch + 1) bound ;;
         .iteLt scratch (scratch + 1) (alloc2Stmt dstReg (scratch + 1) 2 scratch) (.const okReg 0))
        .skip
  | .uint8, bufReg, posReg, endReg, okReg, dstReg, scratch =>
      .const scratch 8 ;;
      call4Ret3 rt.decFixedBitsId (scratch + 1) scratch bufReg posReg endReg okReg scratch posReg ;;
      .const (scratch + 1) 1 ;;
      .iteEq okReg (scratch + 1) (alloc2Stmt dstReg (scratch + 1) 2 scratch) .skip
  | .uint32, bufReg, posReg, endReg, okReg, dstReg, scratch =>
      .const scratch 32 ;;
      call4Ret3 rt.decFixedBitsId (scratch + 1) scratch bufReg posReg endReg okReg scratch posReg ;;
      .const (scratch + 1) 1 ;;
      .iteEq okReg (scratch + 1) (alloc2Stmt dstReg (scratch + 1) 2 scratch) .skip
  | .bytes, bufReg, posReg, endReg, okReg, dstReg, scratch =>
      call3Ret3 rt.decBytesId scratch bufReg posReg endReg okReg dstReg posReg
  | .fixedBytes len, bufReg, posReg, endReg, okReg, dstReg, scratch =>
      .bin .sub scratch endReg posReg ;; .const (scratch + 1) 3 ;;
      .bin .shiftRight scratch scratch (scratch + 1) ;; .const (scratch + 1) len ;;
      .iteLt scratch (scratch + 1) (.const okReg 0)
        (.const (scratch + 2) 2 ;; .bin .add (scratch + 2) (scratch + 1) (scratch + 2) ;;
         .alloc dstReg (scratch + 2) ;; .const (scratch + 2) 3 ;;
         .store dstReg 0 (scratch + 2) ;; .store dstReg 1 (scratch + 1) ;;
         .const scratch 0 ;; .const (scratch + 3) 8 ;; .const (scratch + 5) 1 ;;
         .whileLt scratch (scratch + 1) (
           call4Ret3 rt.decFixedBitsId (scratch + 6) (scratch + 3) bufReg posReg endReg okReg (scratch + 4) posReg ;;
           .bin .add (scratch + 2) dstReg scratch ;; .store (scratch + 2) 2 (scratch + 4) ;;
           .bin .add scratch scratch (scratch + 5)) ;;
         .const okReg 1)
  | .opt inner, bufReg, posReg, endReg, okReg, dstReg, scratch =>
      call3Ret3 rt.readBitId (scratch + 1) bufReg posReg endReg okReg scratch posReg ;;
      .const (scratch + 1) 1 ;;
      .iteEq okReg (scratch + 1)
        (.const (scratch + 1) 0 ;;
         .iteEq scratch (scratch + 1)
           (alloc1Stmt (scratch + 1) (scratch + 2) 0 ;; alloc3Stmt dstReg (scratch + 2) 5 scratch (scratch + 1))
           (compileDecSchema rt inner bufReg posReg endReg okReg (scratch + 1) (scratch + 2) ;;
            .const (scratch + 2) 1 ;;
            .iteEq okReg (scratch + 2) (alloc3Stmt dstReg (scratch + 2) 5 scratch (scratch + 1)) .skip))
        .skip
  | .sum a b, bufReg, posReg, endReg, okReg, dstReg, scratch =>
      call3Ret3 rt.readBitId (scratch + 1) bufReg posReg endReg okReg scratch posReg ;;
      .const (scratch + 1) 1 ;;
      .iteEq okReg (scratch + 1)
        (.const (scratch + 1) 0 ;;
         .iteEq scratch (scratch + 1)
           (compileDecSchema rt a bufReg posReg endReg okReg (scratch + 1) (scratch + 2))
           (compileDecSchema rt b bufReg posReg endReg okReg (scratch + 1) (scratch + 2)) ;;
         .const (scratch + 2) 1 ;;
         .iteEq okReg (scratch + 2) (alloc3Stmt dstReg (scratch + 2) 5 scratch (scratch + 1)) .skip)
        .skip
  | .pair a b, bufReg, posReg, endReg, okReg, dstReg, scratch =>
      compileDecSchema rt a bufReg posReg endReg okReg scratch (scratch + 2) ;;
      .const (scratch + 1) 1 ;;
      .iteEq okReg (scratch + 1)
        (compileDecSchema rt b bufReg posReg endReg okReg (scratch + 1) (scratch + 2) ;;
         .const (scratch + 2) 1 ;;
         .iteEq okReg (scratch + 2) (alloc4Stmt dstReg (scratch + 2) 4 2 scratch (scratch + 1)) .skip)
        .skip
  | .list elem, bufReg, posReg, endReg, okReg, dstReg, scratch =>
      .const scratch 0 ;; .const (scratch + 1) 0 ;; .const (scratch + 2) 1 ;; .const okReg 1 ;;
      .whileNeq (scratch + 1) (scratch + 2) (
        call3Ret3 rt.readBitId (scratch + 4) bufReg posReg endReg okReg (scratch + 3) posReg ;;
        .iteEq okReg (scratch + 2)
          (.const (scratch + 4) 0 ;;
           .iteEq (scratch + 3) (scratch + 4)
             (.const (scratch + 1) 1)
             (compileDecSchema rt elem bufReg posReg endReg okReg (scratch + 3) (scratch + 4) ;;
              .iteEq okReg (scratch + 2)
                (alloc3Stmt (scratch + 4) (scratch + 5) 6 (scratch + 3) scratch ;; .mov scratch (scratch + 4))
                (.const (scratch + 1) 1)))
          (.const (scratch + 1) 1)) ;;
      .iteEq okReg (scratch + 2)
        (.const dstReg 0 ;; .const (scratch + 4) 0 ;;
         .whileNeq scratch (scratch + 4) (
           .load (scratch + 3) scratch 1 ;;
           alloc3Stmt (scratch + 1) (scratch + 5) 6 (scratch + 3) dstReg ;;
           .mov dstReg (scratch + 1) ;; .load scratch scratch 2))
        .skip
  | .natTagged branches, bufReg, posReg, endReg, okReg, dstReg, scratch =>
      call3Ret3 rt.decNatId (scratch + 1) bufReg posReg endReg okReg scratch posReg ;;
      .const (scratch + 1) 1 ;;
      .iteEq okReg (scratch + 1)
        (compileDecBranches rt branches 0 scratch bufReg posReg endReg okReg (scratch + 1) (scratch + 2) ;;
         .const (scratch + 2) 1 ;;
         .iteEq okReg (scratch + 2) (alloc3Stmt dstReg (scratch + 2) 5 scratch (scratch + 1)) .skip)
        .skip

/-- Branch dispatcher for `.natTagged` decoding. -/
@[expose] def compileDecBranches (rt : WireRTIds) :
    List WireSchema → Nat → Nat → Nat → Nat → Nat → Nat → Nat → Nat → Stmt
  | [], _, _, _, _, _, okReg, _, _ => .const okReg 0
  | s :: ss, idx, tagReg, bufReg, posReg, endReg, okReg, payReg, scratch =>
      .const scratch idx ;;
      .iteEq tagReg scratch
        (compileDecSchema rt s bufReg posReg endReg okReg payReg (scratch + 1))
        (compileDecBranches rt ss (idx + 1) tagReg bufReg posReg endReg okReg payReg scratch)
end

private theorem wireSchema_size_pos (s : WireSchema) : 1 ≤ s.size := by
  cases s <;> simp only [WireSchema.size]
  all_goals first | exact Nat.le_refl 1 | exact Nat.le_add_right 1 _ | exact Nat.le_trans (Nat.le_add_right 1 _) (Nat.le_add_right _ _)

private theorem wireSchema_size_lt_of_mem {x : WireSchema} {bs : List WireSchema} (hx : x ∈ bs) :
    x.size < (WireSchema.natTagged bs).size := by
  have h : ∀ l, x ∈ l → x.size ≤ WireSchema.sizeList l := by
    intro l; induction l with
    | nil => intro h; cases h
    | cons y ys ih =>
        intro h; rcases List.mem_cons.mp h with rfl | h'
        · simp [WireSchema.sizeList]
        · simp only [WireSchema.sizeList]; exact Nat.le_trans (ih h') (Nat.le_add_left _ _)
  simp only [WireSchema.size]; exact Nat.lt_of_le_of_lt (h bs hx) (Nat.lt_add_of_pos_left (by decide : 0 < 1))

private theorem wireSchema_ind {P : WireSchema → Prop}
    (hStep : ∀ s, (∀ x, x.size < s.size → P x) → P s) (s : WireSchema) : P s := by
  suffices ∀ n (x : WireSchema), x.size ≤ n → P x from this s.size s (Nat.le_refl _)
  intro n; induction n with
  | zero => intro x hx; exact hStep x fun y hy => absurd (Nat.lt_of_lt_of_le hy hx) (Nat.not_lt_zero _)
  | succ n ih => intro x hx; exact hStep x fun y hy => ih y (Nat.lt_succ_iff.mp (Nat.lt_of_lt_of_le hy hx))

private theorem scl_1 {c1 c2 x n k : Nat} (hx : x + 3 ≤ k * n) (hc : c1 + c2 ≤ k + 3 := by decide) :
    c1 + x + c2 ≤ k * (1 + n) := by
  rw [Nat.mul_add, Nat.mul_one, Nat.add_comm c1 x, Nat.add_assoc x c1 c2]
  exact Nat.le_trans (Nat.add_le_add_left hc x) (by rw [Nat.add_left_comm x k 3]; exact Nat.add_le_add_left hx k)

private theorem scl_2 {c1 c2 c3 x y m n k : Nat} (hx : x + 3 ≤ k * m) (hy : y + 3 ≤ k * n)
    (hc : c1 + c2 + c3 ≤ k + 6 := by decide) :
    c1 + x + c2 + y + c3 ≤ k * (1 + m + n) := by
  rw [Nat.mul_add, Nat.mul_add, Nat.mul_one, Nat.add_right_comm c1 x c2, Nat.add_assoc (c1 + c2) x y,
    Nat.add_comm (c1 + c2) (x + y), Nat.add_assoc (x + y) (c1 + c2) c3]
  refine Nat.le_trans (Nat.add_le_add_left hc (x + y)) ?_
  rw [show k + 6 = k + 3 + 3 from rfl, ← Nat.add_assoc (x + y) (k + 3) 3, Nat.add_comm (x + y) (k + 3),
    Nat.add_assoc k 3 (x + y), ← Nat.add_assoc 3 x y, Nat.add_comm 3 x, ← Nat.add_assoc k (x + 3) y,
    Nat.add_assoc (k + (x + 3)) y 3]
  exact Nat.add_le_add (Nat.add_le_add_left hx k) hy

private theorem scl_2a {c1 c3 x y m n k : Nat} (hx : x + 3 ≤ k * m) (hy : y + 3 ≤ k * n)
    (hc : c1 + c3 ≤ k + 6 := by decide) :
    c1 + x + y + c3 ≤ k * (1 + m + n) := by
  simpa only [Nat.add_zero] using scl_2 (c1 := c1) (c2 := 0) (c3 := c3) hx hy hc

private theorem scl_2a_swap {c1 c3 x y m n k : Nat} (hx : x + 3 ≤ k * m) (hy : y + 3 ≤ k * n)
    (hc : c1 + c3 ≤ k + 6 := by decide) :
    c1 + y + x + c3 ≤ k * (1 + m + n) := by
  rw [Nat.add_right_comm c1 y x]; exact scl_2a hx hy hc

private theorem scl_br {c2 x y m n k : Nat} (hx : x + 3 ≤ k * m) (hy : y ≤ k * n + c2) :
    1 + (y + x + 2) ≤ k * (m + n) + c2 := by
  rw [Nat.mul_add, Nat.add_assoc (k * m), ← Nat.add_assoc 1 (y + x) 2, Nat.add_left_comm 1 y x,
    Nat.add_assoc y (1 + x) 2, Nat.add_comm 1 x, Nat.add_assoc x 1 2, Nat.add_comm y (x + (1 + 2))]
  exact Nat.add_le_add hx hy

private theorem scl_nt {c1 c2 c3 y n k : Nat} (hy : y ≤ k * n + c2) (hc : c1 + c2 + c3 ≤ k := by decide) :
    c1 + y + c3 ≤ k * (1 + n) := by
  rw [Nat.mul_add, Nat.mul_one, Nat.add_right_comm c1 y c3, Nat.add_comm (c1 + c3) y]
  refine Nat.le_trans (Nat.add_le_add_right hy (c1 + c3)) ?_
  rw [Nat.add_assoc (k * n) c2 (c1 + c3), Nat.add_comm (k * n), Nat.add_left_comm c2 c1 c3, ← Nat.add_assoc c1 c2 c3]
  exact Nat.add_le_add_right hc (k * n)

private theorem stmtCodeLen_compileEncSchema_main (rt : WireRTIds) (s : WireSchema) :
    ∀ (valReg bufReg posReg scratch : Nat),
      stmtCodeLen (compileEncSchema rt s valReg bufReg posReg scratch) + 3 ≤ 25 * s.size := by
  refine wireSchema_ind (P := fun s => ∀ (valReg bufReg posReg scratch : Nat),
      stmtCodeLen (compileEncSchema rt s valReg bufReg posReg scratch) + 3 ≤ 25 * s.size) (fun s ih => ?_) s
  cases s with
  | unit | bool | nat | fin _ | uint8 | uint32 | bytes | fixedBytes _ =>
      intro _ _ _ _; simp [compileEncSchema, call3Ret1, call4Ret1, stmtCodeLen, WireSchema.size]
  | opt inner =>
      intro v b p sc; have h := ih inner (by simp [WireSchema.size]) (sc + 1) b p (sc + 2)
      simp only [compileEncSchema, call3Ret1, stmtCodeLen, WireSchema.size, Nat.add_assoc, Nat.reduceAdd]
      simp only [← Nat.add_assoc, Nat.reduceAdd]
      exact scl_1 h
  | sum a b =>
      intro v bp p sc
      have ha := ih a (Nat.lt_of_lt_of_le (Nat.lt_add_of_pos_left (by decide : 0 < 1)) (Nat.le_add_right _ _)) (sc + 1) bp p (sc + 3)
      have hb := ih b (Nat.lt_add_of_pos_left (Nat.lt_of_lt_of_le (by decide : 0 < 1) (Nat.le_add_right 1 a.size))) (sc + 1) bp p (sc + 3)
      simp only [compileEncSchema, call3Ret1, stmtCodeLen, WireSchema.size, Nat.add_assoc, Nat.reduceAdd]
      simp only [← Nat.add_assoc, Nat.reduceAdd]
      exact scl_2a_swap ha hb
  | pair a b =>
      intro v bp p sc
      have ha := ih a (Nat.lt_of_lt_of_le (Nat.lt_add_of_pos_left (by decide : 0 < 1)) (Nat.le_add_right _ _)) sc bp p (sc + 1)
      have hb := ih b (Nat.lt_add_of_pos_left (Nat.lt_of_lt_of_le (by decide : 0 < 1) (Nat.le_add_right 1 a.size))) sc bp p (sc + 1)
      simp only [compileEncSchema, stmtCodeLen, WireSchema.size, Nat.add_assoc]
      simp only [← Nat.add_assoc]
      exact scl_2 ha hb
  | list elem =>
      intro v b p sc; have h := ih elem (by simp [WireSchema.size]) (sc + 2) b p (sc + 3)
      simp only [compileEncSchema, call3Ret1, stmtCodeLen, WireSchema.size, Nat.add_assoc, Nat.reduceAdd]
      simp only [← Nat.add_assoc, Nat.reduceAdd]
      exact scl_1 h
  | natTagged branches =>
      intro v b p sc
      have hB : ∀ (bs : List WireSchema) (idx tagReg payReg b p sc : Nat),
          (∀ x ∈ bs, ∀ v b p sc, stmtCodeLen (compileEncSchema rt x v b p sc) + 3 ≤ 25 * x.size) →
          stmtCodeLen (compileEncBranches rt bs idx tagReg payReg b p sc) ≤ 25 * WireSchema.sizeList bs := by
        intro bs; induction bs with
        | nil => intros; simp [compileEncBranches, stmtCodeLen, WireSchema.sizeList]
        | cons x xs ihs =>
            intro idx t py b p sc hall
            have hx := hall x (List.mem_cons_self ..) py b p (sc + 1)
            have hxs := ihs (idx + 1) t py b p sc fun y hy => hall y (List.mem_cons_of_mem _ hy)
            simp only [compileEncBranches, stmtCodeLen, WireSchema.sizeList]
            exact scl_br (c2 := 0) hx hxs
      have h := hB branches 0 sc (sc + 1) b p (sc + 2) fun x hx => ih x (wireSchema_size_lt_of_mem hx)
      simp only [compileEncSchema, call3Ret1, stmtCodeLen, WireSchema.size, Nat.add_assoc, Nat.reduceAdd]
      simp only [← Nat.add_assoc, Nat.reduceAdd]
      exact scl_nt (c2 := 0) h

/-- Linear `O(s.size)` code-length bound for `compileEncSchema`. -/
theorem stmtCodeLen_compileEncSchema_le (rt : WireRTIds) (s : WireSchema) (valReg bufReg posReg scratch : Nat) :
    stmtCodeLen (compileEncSchema rt s valReg bufReg posReg scratch) ≤ 25 * s.size :=
  Nat.le_trans (Nat.le_add_right _ 3) (stmtCodeLen_compileEncSchema_main rt s valReg bufReg posReg scratch)

private theorem stmtCodeLen_compileDecSchema_main (rt : WireRTIds) (s : WireSchema) :
    ∀ (bufReg posReg endReg okReg dstReg scratch : Nat),
      stmtCodeLen (compileDecSchema rt s bufReg posReg endReg okReg dstReg scratch) + 3 ≤ 50 * s.size := by
  refine wireSchema_ind (P := fun s => ∀ (bufReg posReg endReg okReg dstReg scratch : Nat),
      stmtCodeLen (compileDecSchema rt s bufReg posReg endReg okReg dstReg scratch) + 3 ≤ 50 * s.size) (fun s ih => ?_) s
  cases s with
  | unit | bool | nat | fin _ | uint8 | uint32 | bytes | fixedBytes _ =>
      intro _ _ _ _ _ _; simp [compileDecSchema, call3Ret3, call4Ret3, alloc1Stmt, alloc2Stmt, stmtCodeLen, WireSchema.size]
  | opt inner =>
      intro b p e o d sc; have h := ih inner (by simp [WireSchema.size]) b p e o (sc + 1) (sc + 2)
      simp only [compileDecSchema, call3Ret3, alloc1Stmt, alloc3Stmt, stmtCodeLen, WireSchema.size, Nat.zero_add, Nat.add_assoc, Nat.reduceAdd]
      simp only [← Nat.add_assoc, Nat.reduceAdd]
      exact scl_1 h
  | sum a b =>
      intro bp p e o d sc
      have ha := ih a (Nat.lt_of_lt_of_le (Nat.lt_add_of_pos_left (by decide : 0 < 1)) (Nat.le_add_right _ _)) bp p e o (sc + 1) (sc + 2)
      have hb := ih b (Nat.lt_add_of_pos_left (Nat.lt_of_lt_of_le (by decide : 0 < 1) (Nat.le_add_right 1 a.size))) bp p e o (sc + 1) (sc + 2)
      simp only [compileDecSchema, call3Ret3, alloc3Stmt, stmtCodeLen, WireSchema.size, Nat.zero_add, Nat.add_assoc, Nat.reduceAdd]
      simp only [← Nat.add_assoc, Nat.reduceAdd]
      exact scl_2a_swap ha hb
  | pair a b =>
      intro bp p e o d sc
      have ha := ih a (Nat.lt_of_lt_of_le (Nat.lt_add_of_pos_left (by decide : 0 < 1)) (Nat.le_add_right _ _)) bp p e o sc (sc + 2)
      have hb := ih b (Nat.lt_add_of_pos_left (Nat.lt_of_lt_of_le (by decide : 0 < 1) (Nat.le_add_right 1 a.size))) bp p e o (sc + 1) (sc + 2)
      simp only [compileDecSchema, alloc4Stmt, stmtCodeLen, WireSchema.size, Nat.zero_add, Nat.add_assoc, Nat.reduceAdd]
      simp only [← Nat.add_assoc]
      simpa only [Nat.zero_add] using scl_2 (c1 := 0) ha hb
  | list elem =>
      intro b p e o d sc; have h := ih elem (by simp [WireSchema.size]) b p e o (sc + 3) (sc + 4)
      simp only [compileDecSchema, call3Ret3, alloc3Stmt, stmtCodeLen, WireSchema.size, Nat.zero_add, Nat.add_assoc, Nat.reduceAdd]
      simp only [← Nat.add_assoc, Nat.reduceAdd]
      exact scl_1 h
  | natTagged branches =>
      intro b p e o d sc
      have hB : ∀ (bs : List WireSchema) (idx tagReg b p e o py sc : Nat),
          (∀ x ∈ bs, ∀ b p e o d sc, stmtCodeLen (compileDecSchema rt x b p e o d sc) + 3 ≤ 50 * x.size) →
          stmtCodeLen (compileDecBranches rt bs idx tagReg b p e o py sc) ≤ 50 * WireSchema.sizeList bs + 1 := by
        intro bs; induction bs with
        | nil => intros; simp [compileDecBranches, stmtCodeLen, WireSchema.sizeList]
        | cons x xs ihs =>
            intro idx t b p e o py sc hall
            have hx := hall x (List.mem_cons_self ..) b p e o py (sc + 1)
            have hxs := ihs (idx + 1) t b p e o py sc fun y hy => hall y (List.mem_cons_of_mem _ hy)
            simp only [compileDecBranches, stmtCodeLen, WireSchema.sizeList]
            exact scl_br hx hxs
      have h := hB branches 0 sc b p e o (sc + 1) (sc + 2) fun x hx => ih x (wireSchema_size_lt_of_mem hx)
      simp only [compileDecSchema, call3Ret3, alloc3Stmt, stmtCodeLen, WireSchema.size, Nat.zero_add, Nat.add_assoc, Nat.reduceAdd]
      simp only [← Nat.add_assoc, Nat.reduceAdd]
      exact scl_nt (c2 := 1) h

/-- Linear `O(s.size)` code-length bound for `compileDecSchema`. -/
theorem stmtCodeLen_compileDecSchema_le (rt : WireRTIds) (s : WireSchema) (bufReg posReg endReg okReg dstReg scratch : Nat) :
    stmtCodeLen (compileDecSchema rt s bufReg posReg endReg okReg dstReg scratch) ≤ 50 * s.size :=
  Nat.le_trans (Nat.le_add_right _ 3) (stmtCodeLen_compileDecSchema_main rt s bufReg posReg endReg okReg dstReg scratch)

private theorem sz_sum_l (a b : WireSchema) : a.size < (WireSchema.sum a b).size :=
  Nat.lt_of_lt_of_le (Nat.lt_add_of_pos_left (by decide : 0 < 1)) (Nat.le_add_right _ _)
private theorem sz_sum_r (a b : WireSchema) : b.size < (WireSchema.sum a b).size :=
  Nat.lt_of_lt_of_le (Nat.lt_add_of_pos_left (Nat.lt_of_lt_of_le (by decide : 0 < 1) (Nat.le_add_right 1 a.size))) (Nat.le_refl _)
private theorem sz_pair_l (a b : WireSchema) : a.size < (WireSchema.pair a b).size :=
  Nat.lt_of_lt_of_le (Nat.lt_add_of_pos_left (by decide : 0 < 1)) (Nat.le_add_right _ _)
private theorem sz_pair_r (a b : WireSchema) : b.size < (WireSchema.pair a b).size :=
  Nat.lt_of_lt_of_le (Nat.lt_add_of_pos_left (Nat.lt_of_lt_of_le (by decide : 0 < 1) (Nat.le_add_right 1 a.size))) (Nat.le_refl _)

/-- Every instruction emitted by `compileEncSchema` fits in `w` bits. -/
theorem stmtFitsW_compileEncSchema {w : Nat} (hw : 64 ≤ w) {rt : WireRTIds} (hRT : rt.fitsW w) (s : WireSchema) :
    ∀ {valReg bufReg posReg scratch : Nat}, SchemaFitsW w s →
      valReg < scratch → bufReg < scratch → posReg < scratch →
      scratch + encScratchRegs s + rtMaxRegs < 2 ^ 32 →
      StmtFitsW w (compileEncSchema rt s valReg bufReg posReg scratch) := by
  refine wireSchema_ind (P := fun s => ∀ {valReg bufReg posReg scratch : Nat}, SchemaFitsW w s →
      valReg < scratch → bufReg < scratch → posReg < scratch →
      scratch + encScratchRegs s + rtMaxRegs < 2 ^ 32 →
      StmtFitsW w (compileEncSchema rt s valReg bufReg posReg scratch)) (fun s ih => ?_) s
  cases s with
  | unit => intros; trivial
  | bool =>
      intro v b p sc _ hv hb hp hSc
      dsimp only [encScratchRegs] at hSc; dsimp only [compileEncSchema, StmtFitsW]
      exact ⟨⟨fit_sc0 hw hSc, fit_sc_r hw hSc hv, fit15 hw 1⟩,
        stmtFitsW_call3Ret1 hw hRT.2.1 hSc (lt_add hb) (lt_add hp) (sc_lt_add) (lt_add hp)⟩
  | nat =>
      intro v b p sc _ hv hb hp hSc
      dsimp only [encScratchRegs] at hSc; dsimp only [compileEncSchema, StmtFitsW]
      exact ⟨⟨fit_sc0 hw hSc, fit_sc_r hw hSc hv, fit15 hw 1⟩,
        stmtFitsW_call3Ret1 hw hRT.2.2.2.1 hSc sc_lt_add (lt_add hb) (lt_add hp) (lt_add hp)⟩
  | fin bound =>
      intro v b p sc _ hv hb hp hSc
      dsimp only [encScratchRegs] at hSc; dsimp only [compileEncSchema, StmtFitsW]
      exact ⟨⟨fit_sc0 hw hSc, fit_sc_r hw hSc hv, fit15 hw 1⟩,
        stmtFitsW_call3Ret1 hw hRT.2.2.2.1 hSc sc_lt_add (lt_add hb) (lt_add hp) (lt_add hp)⟩
  | uint8 =>
      intro v b p sc _ hv hb hp hSc
      dsimp only [encScratchRegs] at hSc; dsimp only [compileEncSchema, StmtFitsW]
      exact ⟨⟨fit_sc0 hw hSc, fit_sc_r hw hSc hv, fit15 hw 1⟩,
        ⟨fit_sc hw hSc, fit15 hw 8⟩,
        stmtFitsW_call4Ret1 hw hRT.2.2.2.2.2.1 hSc sc_lt_add add_lt_add (lt_add hb) (lt_add hp) (lt_add hp)⟩
  | uint32 =>
      intro v b p sc _ hv hb hp hSc
      dsimp only [encScratchRegs] at hSc; dsimp only [compileEncSchema, StmtFitsW]
      exact ⟨⟨fit_sc0 hw hSc, fit_sc_r hw hSc hv, fit15 hw 1⟩,
        ⟨fit_sc hw hSc, fit_const hw (by decide)⟩,
        stmtFitsW_call4Ret1 hw hRT.2.2.2.2.2.1 hSc sc_lt_add add_lt_add (lt_add hb) (lt_add hp) (lt_add hp)⟩
  | bytes =>
      intro v b p sc _ hv hb hp hSc
      dsimp only [encScratchRegs] at hSc; dsimp only [compileEncSchema]
      exact stmtFitsW_call3Ret1 hw hRT.2.2.2.2.2.2.2.1 (lt32_sc_drop hSc) hv hb hp hp
  | fixedBytes len =>
      intro v b p sc hFit hv hb hp hSc
      dsimp only [encScratchRegs] at hSc; dsimp only [SchemaFitsW, WireSchema.fitsW] at hFit
      dsimp only [compileEncSchema, StmtFitsW]
      exact ⟨⟨fit_sc0 hw hSc, fit15 hw 0⟩, ⟨fit_sc hw hSc, hFit⟩,
        ⟨fit_sc hw hSc, fit15 hw 1⟩, ⟨fit_sc hw hSc, fit15 hw 8⟩,
        fit_sc0 hw hSc, fit_sc hw hSc,
        ⟨fit_sc hw hSc, fit_sc_r hw hSc hv, lt32_sc0 hSc⟩,
        ⟨fit_sc hw hSc, fit_sc hw hSc, fit15 hw 2⟩,
        stmtFitsW_call4Ret1 hw hRT.2.2.2.2.2.1 hSc add_lt_add add_lt_add (lt_add hb) (lt_add hp) (lt_add hp),
        ⟨fit_sc0 hw hSc, fit_sc0 hw hSc, lt32_sc hSc⟩⟩
  | opt inner =>
      intro v b p sc hFit hv hb hp hSc
      dsimp only [encScratchRegs] at hSc; dsimp only [SchemaFitsW, WireSchema.fitsW] at hFit
      dsimp only [compileEncSchema, StmtFitsW]
      exact ⟨⟨fit_sc0 hw hSc, fit_sc_r hw hSc hv, fit15 hw 1⟩,
        ⟨fit_sc hw hSc, fit15 hw 0⟩, fit_sc0 hw hSc, fit_sc hw hSc,
        stmtFitsW_call3Ret1 hw hRT.2.1 (lt32_sc_shift hSc) (lt_add hb) (lt_add hp) sc_lt_add (lt_add hp),
        stmtFitsW_call3Ret1 hw hRT.2.1 (lt32_sc_shift hSc) (lt_add hb) (lt_add hp) sc_lt_add (lt_add hp),
        ⟨fit_sc hw hSc, fit_sc_r hw hSc hv, fit15 hw 2⟩,
        ih inner (by simp [WireSchema.size]) hFit add_lt_add (lt_add hb) (lt_add hp) (lt32_sc_add hSc)⟩
  | sum a b =>
      intro v bp p sc hFit hv hb hp hSc
      dsimp only [encScratchRegs] at hSc; dsimp only [SchemaFitsW, WireSchema.fitsW] at hFit
      dsimp only [compileEncSchema, StmtFitsW]
      exact ⟨⟨fit_sc0 hw hSc, fit_sc_r hw hSc hv, fit15 hw 1⟩,
        stmtFitsW_call3Ret1 hw hRT.2.1 (lt32_sc_shift_le hSc) (lt_add hb) (lt_add hp) sc_lt_add (lt_add hp),
        ⟨fit_sc hw hSc, fit_sc_r hw hSc hv, fit15 hw 2⟩,
        ⟨fit_sc hw hSc, fit15 hw 0⟩, fit_sc0 hw hSc, fit_sc hw hSc,
        ih a (sz_sum_l a b) hFit.1
          add_lt_add (lt_add hb) (lt_add hp) (lt32_sc_maxL hSc),
        ih b (sz_sum_r a b) hFit.2
          add_lt_add (lt_add hb) (lt_add hp) (lt32_sc_maxR hSc)⟩
  | pair a b =>
      intro v bp p sc hFit hv hb hp hSc
      dsimp only [encScratchRegs] at hSc; dsimp only [SchemaFitsW, WireSchema.fitsW] at hFit
      dsimp only [compileEncSchema, StmtFitsW]
      exact ⟨⟨fit_sc0 hw hSc, fit_sc_r hw hSc hv, fit15 hw 2⟩,
        ih a (sz_pair_l a b) hFit.1
          sc_lt_add (lt_add hb) (lt_add hp) (lt32_sc_maxL hSc),
        ⟨fit_sc0 hw hSc, fit_sc_r hw hSc hv, fit15 hw 3⟩,
        ih b (sz_pair_r a b) hFit.2
          sc_lt_add (lt_add hb) (lt_add hp) (lt32_sc_maxR hSc)⟩
  | list elem =>
      intro v b p sc hFit hv hb hp hSc
      dsimp only [encScratchRegs] at hSc; dsimp only [SchemaFitsW, WireSchema.fitsW] at hFit
      dsimp only [compileEncSchema, StmtFitsW]
      exact ⟨⟨fit_sc0 hw hSc, fit_sc_r hw hSc hv⟩, ⟨fit_sc hw hSc, fit15 hw 0⟩,
        ⟨fit_sc0 hw hSc, fit_sc hw hSc,
          ⟨fit_sc hw hSc, fit15 hw 1⟩,
          stmtFitsW_call3Ret1 hw hRT.2.1 (lt32_sc_shift hSc) (lt_add hb) (lt_add hp) add_lt_add (lt_add hp),
          ⟨fit_sc hw hSc, fit_sc0 hw hSc, fit15 hw 1⟩,
          ih elem (by simp [WireSchema.size]) hFit add_lt_add (lt_add hb) (lt_add hp) (lt32_sc_add hSc),
          ⟨fit_sc0 hw hSc, fit_sc0 hw hSc, fit15 hw 2⟩⟩,
        stmtFitsW_call3Ret1 hw hRT.2.1 (lt32_sc_shift_le hSc) (lt_add hb) (lt_add hp) add_lt_add (lt_add hp)⟩
  | natTagged branches =>
      intro v b p sc hFit hv hb hp hSc
      dsimp only [encScratchRegs] at hSc; dsimp only [SchemaFitsW, WireSchema.fitsW] at hFit
      have hBr : ∀ (bs : List WireSchema) (idx tagReg payReg b p sc : Nat),
          (∀ x ∈ bs, ∀ {v b p sc}, SchemaFitsW w x → v < sc → b < sc → p < sc → sc + encScratchRegs x + rtMaxRegs < 2 ^ 32 →
            StmtFitsW w (compileEncSchema rt x v b p sc)) →
          Fits w (idx + bs.length) → WireSchema.fitsWList w bs →
          tagReg < sc → payReg < sc → b < sc → p < sc → sc + encScratchRegsBranches bs + rtMaxRegs < 2 ^ 32 →
          StmtFitsW w (compileEncBranches rt bs idx tagReg payReg b p sc) := by
        intro bs; induction bs with
        | nil => intros; trivial
        | cons x xs ihs =>
            intro idx t py b p sc hall hLen hFL ht hpy hb' hp' hSc'
            dsimp only [encScratchRegsBranches] at hSc'; dsimp only [WireSchema.fitsWList] at hFL
            dsimp only [compileEncBranches, StmtFitsW]
            exact ⟨⟨fit_sc0 hw hSc', Nat.lt_of_le_of_lt (Nat.le_add_right _ _) hLen⟩,
              fit_sc_r hw hSc' ht, fit_sc0 hw hSc',
              hall x (List.mem_cons_self ..) hFL.1 (lt_add hpy) (lt_add hb') (lt_add hp')
                (lt32_sc_add_le hSc' (Nat.le_max_left _ _)),
              ihs (idx + 1) t py b p sc (fun y hy => hall y (List.mem_cons_of_mem _ hy))
                (by simp only [List.length_cons] at hLen; rwa [Nat.add_right_comm, Nat.add_assoc])
                hFL.2 ht hpy hb' hp' (lt32_sc_le hSc' (Nat.le_max_right _ _))⟩
      dsimp only [compileEncSchema, StmtFitsW]
      exact ⟨⟨fit_sc0 hw hSc, fit_sc_r hw hSc hv, fit15 hw 1⟩,
        stmtFitsW_call3Ret1 hw hRT.2.2.2.1 (lt32_sc_shift_le hSc) sc_lt_add (lt_add hb) (lt_add hp) (lt_add hp),
        ⟨fit_sc hw hSc, fit_sc_r hw hSc hv, fit15 hw 2⟩,
        hBr branches 0 sc (sc + 1) b p (sc + 2) (fun x hx => ih x (wireSchema_size_lt_of_mem hx)) (by simpa using hFit.1) hFit.2
          sc_lt_add add_lt_add (lt_add hb) (lt_add hp) (lt32_sc_add hSc)⟩

/-- Every instruction emitted by `compileDecSchema` fits in `w` bits. -/
theorem stmtFitsW_compileDecSchema {w : Nat} (hw : 64 ≤ w) {rt : WireRTIds} (hRT : rt.fitsW w) (s : WireSchema) :
    ∀ {bufReg posReg endReg okReg dstReg scratch : Nat}, SchemaFitsW w s →
      bufReg < scratch → posReg < scratch → endReg < scratch → okReg < scratch → dstReg < scratch →
      scratch + decScratchRegs s + rtMaxRegs < 2 ^ 32 →
      StmtFitsW w (compileDecSchema rt s bufReg posReg endReg okReg dstReg scratch) := by
  refine wireSchema_ind (P := fun s => ∀ {bufReg posReg endReg okReg dstReg scratch : Nat}, SchemaFitsW w s →
      bufReg < scratch → posReg < scratch → endReg < scratch → okReg < scratch → dstReg < scratch →
      scratch + decScratchRegs s + rtMaxRegs < 2 ^ 32 →
      StmtFitsW w (compileDecSchema rt s bufReg posReg endReg okReg dstReg scratch)) (fun s ih => ?_) s
  cases s with
  | unit =>
      intro b p e o d sc _ _ _ _ ho hd hSc
      dsimp only [decScratchRegs] at hSc; dsimp only [compileDecSchema, StmtFitsW]
      exact ⟨stmtFitsW_alloc1 hw (lt32_r hSc hd) (lt32_sc0 hSc) (fit15 hw 0), ⟨fit_sc_r hw hSc ho, fit15 hw 1⟩⟩
  | bool =>
      intro b p e o d sc _ hb hp he ho hd hSc
      dsimp only [decScratchRegs] at hSc; dsimp only [compileDecSchema, StmtFitsW]
      exact ⟨stmtFitsW_call3Ret3 hw hRT.2.2.1 (lt32_sc_le hSc) (lt_add hb) (lt_add hp) (lt_add he) (lt_add ho) sc_lt_add (lt_add hp),
        ⟨fit_sc hw hSc, fit15 hw 1⟩, fit_sc_r hw hSc ho, fit_sc hw hSc,
        stmtFitsW_alloc2 hw (lt32_r hSc hd) (lt32_sc hSc) (lt32_sc0 hSc) (fit15 hw 1), trivial⟩
  | nat =>
      intro b p e o d sc _ hb hp he ho hd hSc
      dsimp only [decScratchRegs] at hSc; dsimp only [compileDecSchema, StmtFitsW]
      exact ⟨stmtFitsW_call3Ret3 hw hRT.2.2.2.2.1 (lt32_sc_le hSc) (lt_add hb) (lt_add hp) (lt_add he) (lt_add ho) sc_lt_add (lt_add hp),
        ⟨fit_sc hw hSc, fit15 hw 1⟩, fit_sc_r hw hSc ho, fit_sc hw hSc,
        stmtFitsW_alloc2 hw (lt32_r hSc hd) (lt32_sc hSc) (lt32_sc0 hSc) (fit15 hw 2), trivial⟩
  | fin bound =>
      intro b p e o d sc hFit hb hp he ho hd hSc
      dsimp only [decScratchRegs] at hSc; dsimp only [SchemaFitsW, WireSchema.fitsW] at hFit
      dsimp only [compileDecSchema, StmtFitsW]
      exact ⟨stmtFitsW_call3Ret3 hw hRT.2.2.2.2.1 (lt32_sc_le hSc) (lt_add hb) (lt_add hp) (lt_add he) (lt_add ho) sc_lt_add (lt_add hp),
        ⟨fit_sc hw hSc, fit15 hw 1⟩, fit_sc_r hw hSc ho, fit_sc hw hSc,
        ⟨⟨fit_sc hw hSc, hFit⟩, fit_sc0 hw hSc, fit_sc hw hSc,
          stmtFitsW_alloc2 hw (lt32_r hSc hd) (lt32_sc hSc) (lt32_sc0 hSc) (fit15 hw 2), ⟨fit_sc_r hw hSc ho, fit15 hw 0⟩⟩, trivial⟩
  | uint8 =>
      intro b p e o d sc _ hb hp he ho hd hSc
      dsimp only [decScratchRegs] at hSc; dsimp only [compileDecSchema, StmtFitsW]
      exact ⟨⟨fit_sc0 hw hSc, fit15 hw 8⟩,
        stmtFitsW_call4Ret3 hw hRT.2.2.2.2.2.2.1 (lt32_sc_le hSc) sc_lt_add (lt_add hb) (lt_add hp) (lt_add he) (lt_add ho) sc_lt_add (lt_add hp),
        ⟨fit_sc hw hSc, fit15 hw 1⟩, fit_sc_r hw hSc ho, fit_sc hw hSc,
        stmtFitsW_alloc2 hw (lt32_r hSc hd) (lt32_sc hSc) (lt32_sc0 hSc) (fit15 hw 2), trivial⟩
  | uint32 =>
      intro b p e o d sc _ hb hp he ho hd hSc
      dsimp only [decScratchRegs] at hSc; dsimp only [compileDecSchema, StmtFitsW]
      exact ⟨⟨fit_sc0 hw hSc, fit_const hw (by decide)⟩,
        stmtFitsW_call4Ret3 hw hRT.2.2.2.2.2.2.1 (lt32_sc_le hSc) sc_lt_add (lt_add hb) (lt_add hp) (lt_add he) (lt_add ho) sc_lt_add (lt_add hp),
        ⟨fit_sc hw hSc, fit15 hw 1⟩, fit_sc_r hw hSc ho, fit_sc hw hSc,
        stmtFitsW_alloc2 hw (lt32_r hSc hd) (lt32_sc hSc) (lt32_sc0 hSc) (fit15 hw 2), trivial⟩
  | bytes =>
      intro b p e o d sc _ hb hp he ho hd hSc
      dsimp only [decScratchRegs] at hSc; dsimp only [compileDecSchema]
      exact stmtFitsW_call3Ret3 hw hRT.2.2.2.2.2.2.2.2 (lt32_sc_drop hSc) hb hp he ho hd hp
  | fixedBytes len =>
      intro b p e o d sc hFit hb hp he ho hd hSc
      dsimp only [decScratchRegs] at hSc; dsimp only [SchemaFitsW, WireSchema.fitsW] at hFit
      dsimp only [compileDecSchema, StmtFitsW]
      exact ⟨⟨fit_sc0 hw hSc, fit_sc_r hw hSc he, lt32_r hSc hp⟩, ⟨fit_sc hw hSc, fit15 hw 3⟩,
        ⟨fit_sc0 hw hSc, fit_sc0 hw hSc, lt32_sc hSc⟩, ⟨fit_sc hw hSc, hFit⟩,
        fit_sc0 hw hSc, fit_sc hw hSc, ⟨fit_sc_r hw hSc ho, fit15 hw 0⟩,
        ⟨fit_sc hw hSc, fit15 hw 2⟩, ⟨fit_sc hw hSc, fit_sc hw hSc, lt32_sc hSc⟩,
        ⟨fit_sc_r hw hSc hd, fit_sc hw hSc⟩, ⟨fit_sc hw hSc, fit15 hw 3⟩,
        ⟨fit_sc_r hw hSc hd, fit15 hw 0, fit_sc hw hSc⟩, ⟨fit_sc_r hw hSc hd, fit15 hw 1, fit_sc hw hSc⟩,
        ⟨fit_sc0 hw hSc, fit15 hw 0⟩, ⟨fit_sc hw hSc, fit15 hw 8⟩, ⟨fit_sc hw hSc, fit15 hw 1⟩,
        ⟨fit_sc0 hw hSc, fit_sc hw hSc,
          stmtFitsW_call4Ret3 hw hRT.2.2.2.2.2.2.1 hSc add_lt_add (lt_add hb) (lt_add hp) (lt_add he) (lt_add ho) add_lt_add (lt_add hp),
          ⟨fit_sc hw hSc, fit_sc_r hw hSc hd, lt32_sc0 hSc⟩,
          ⟨fit_sc hw hSc, fit15 hw 2, fit_sc hw hSc⟩,
          ⟨fit_sc0 hw hSc, fit_sc0 hw hSc, lt32_sc hSc⟩⟩,
        ⟨fit_sc_r hw hSc ho, fit15 hw 1⟩⟩
  | opt inner =>
      intro b p e o d sc hFit hb hp he ho hd hSc
      dsimp only [decScratchRegs] at hSc; dsimp only [SchemaFitsW, WireSchema.fitsW] at hFit
      dsimp only [compileDecSchema, StmtFitsW]
      exact ⟨stmtFitsW_call3Ret3 hw hRT.2.2.1 (lt32_sc_shift_le hSc) (lt_add hb) (lt_add hp) (lt_add he) (lt_add ho) sc_lt_add (lt_add hp),
        ⟨fit_sc hw hSc, fit15 hw 1⟩, fit_sc_r hw hSc ho, fit_sc hw hSc,
        ⟨⟨fit_sc hw hSc, fit15 hw 0⟩, fit_sc0 hw hSc, fit_sc hw hSc,
          ⟨stmtFitsW_alloc1 hw (lt32_sc hSc) (lt32_sc hSc) (fit15 hw 0),
           stmtFitsW_alloc3 hw (lt32_r hSc hd) (lt32_sc hSc) (lt32_sc0 hSc) (lt32_sc hSc) (fit15 hw 5)⟩,
          ih inner (by simp [WireSchema.size]) hFit (lt_add hb) (lt_add hp) (lt_add he) (lt_add ho) add_lt_add (lt32_sc_add_le hSc (Nat.add_le_add_right (by decide : 2 ≤ 3) _)),
          ⟨fit_sc hw hSc, fit15 hw 1⟩, fit_sc_r hw hSc ho, fit_sc hw hSc,
          stmtFitsW_alloc3 hw (lt32_r hSc hd) (lt32_sc hSc) (lt32_sc0 hSc) (lt32_sc hSc) (fit15 hw 5), trivial⟩, trivial⟩
  | sum a b =>
      intro bp p e o d sc hFit hb hp he ho hd hSc
      dsimp only [decScratchRegs] at hSc; dsimp only [SchemaFitsW, WireSchema.fitsW] at hFit
      dsimp only [compileDecSchema, StmtFitsW]
      exact ⟨stmtFitsW_call3Ret3 hw hRT.2.2.1 (lt32_sc_shift_le hSc) (lt_add hb) (lt_add hp) (lt_add he) (lt_add ho) sc_lt_add (lt_add hp),
        ⟨fit_sc hw hSc, fit15 hw 1⟩, fit_sc_r hw hSc ho, fit_sc hw hSc,
        ⟨⟨fit_sc hw hSc, fit15 hw 0⟩,
          ⟨fit_sc0 hw hSc, fit_sc hw hSc,
            ih a (sz_sum_l a b) hFit.1
              (lt_add hb) (lt_add hp) (lt_add he) (lt_add ho) add_lt_add (lt32_sc_add_le hSc (Nat.add_le_add (by decide : 2 ≤ 3) (Nat.le_max_left _ _))),
            ih b (sz_sum_r a b) hFit.2
              (lt_add hb) (lt_add hp) (lt_add he) (lt_add ho) add_lt_add (lt32_sc_add_le hSc (Nat.add_le_add (by decide : 2 ≤ 3) (Nat.le_max_right _ _)))⟩,
          ⟨fit_sc hw hSc, fit15 hw 1⟩, fit_sc_r hw hSc ho, fit_sc hw hSc,
          stmtFitsW_alloc3 hw (lt32_r hSc hd) (lt32_sc hSc) (lt32_sc0 hSc) (lt32_sc hSc) (fit15 hw 5), trivial⟩, trivial⟩
  | pair a b =>
      intro bp p e o d sc hFit hb hp he ho hd hSc
      dsimp only [decScratchRegs] at hSc; dsimp only [SchemaFitsW, WireSchema.fitsW] at hFit
      dsimp only [compileDecSchema, StmtFitsW]
      exact ⟨ih a (sz_pair_l a b) hFit.1
          (lt_add hb) (lt_add hp) (lt_add he) (lt_add ho) sc_lt_add (lt32_sc_add_le hSc (Nat.add_le_add (by decide : 2 ≤ 3) (Nat.le_max_left _ _))),
        ⟨fit_sc hw hSc, fit15 hw 1⟩, fit_sc_r hw hSc ho, fit_sc hw hSc,
        ⟨ih b (sz_pair_r a b) hFit.2
            (lt_add hb) (lt_add hp) (lt_add he) (lt_add ho) add_lt_add (lt32_sc_add_le hSc (Nat.add_le_add (by decide : 2 ≤ 3) (Nat.le_max_right _ _))),
          ⟨fit_sc hw hSc, fit15 hw 1⟩, fit_sc_r hw hSc ho, fit_sc hw hSc,
          stmtFitsW_alloc4 hw (lt32_r hSc hd) (lt32_sc hSc) (lt32_sc0 hSc) (lt32_sc hSc) (fit15 hw 4) (fit15 hw 2), trivial⟩, trivial⟩
  | list elem =>
      intro b p e o d sc hFit hb hp he ho hd hSc
      dsimp only [decScratchRegs] at hSc; dsimp only [SchemaFitsW, WireSchema.fitsW] at hFit
      dsimp only [compileDecSchema, StmtFitsW]
      exact ⟨⟨fit_sc0 hw hSc, fit15 hw 0⟩, ⟨fit_sc hw hSc, fit15 hw 0⟩,
        ⟨fit_sc hw hSc, fit15 hw 1⟩, ⟨fit_sc_r hw hSc ho, fit15 hw 1⟩,
        ⟨fit_sc hw hSc, fit_sc hw hSc,
          stmtFitsW_call3Ret3 hw hRT.2.2.1 (lt32_sc_shift_le hSc) (lt_add hb) (lt_add hp) (lt_add he) (lt_add ho) add_lt_add (lt_add hp),
          fit_sc_r hw hSc ho, fit_sc hw hSc,
          ⟨⟨fit_sc hw hSc, fit15 hw 0⟩, fit_sc hw hSc, fit_sc hw hSc,
            ⟨fit_sc hw hSc, fit15 hw 1⟩,
            ih elem (by simp [WireSchema.size]) hFit (lt_add hb) (lt_add hp) (lt_add he) (lt_add ho) add_lt_add (lt32_sc_add_le hSc (Nat.add_le_add_right (by decide : 4 ≤ 6) _)),
            fit_sc_r hw hSc ho, fit_sc hw hSc,
            ⟨stmtFitsW_alloc3 hw (lt32_sc hSc) (lt32_sc hSc) (lt32_sc hSc) (lt32_sc0 hSc) (fit15 hw 6),
             ⟨fit_sc0 hw hSc, fit_sc hw hSc⟩⟩,
            ⟨fit_sc hw hSc, fit15 hw 1⟩⟩,
          ⟨fit_sc hw hSc, fit15 hw 1⟩⟩,
        fit_sc_r hw hSc ho, fit_sc hw hSc,
        ⟨⟨fit_sc_r hw hSc hd, fit15 hw 0⟩, ⟨fit_sc hw hSc, fit15 hw 0⟩,
          fit_sc0 hw hSc, fit_sc hw hSc,
          ⟨fit_sc hw hSc, fit_sc0 hw hSc, fit15 hw 1⟩,
          stmtFitsW_alloc3 hw (lt32_sc hSc) (lt32_sc hSc) (lt32_sc hSc) (lt32_r hSc hd) (fit15 hw 6),
          ⟨fit_sc_r hw hSc hd, fit_sc hw hSc⟩,
          ⟨fit_sc0 hw hSc, fit_sc0 hw hSc, fit15 hw 2⟩⟩, trivial⟩
  | natTagged branches =>
      intro b p e o d sc hFit hb hp he ho hd hSc
      dsimp only [decScratchRegs] at hSc; dsimp only [SchemaFitsW, WireSchema.fitsW] at hFit
      have hBr : ∀ (bs : List WireSchema) (idx tagReg b p e o py sc : Nat),
          (∀ x ∈ bs, ∀ {b p e o d sc}, SchemaFitsW w x → b < sc → p < sc → e < sc → o < sc → d < sc →
            sc + decScratchRegs x + rtMaxRegs < 2 ^ 32 → StmtFitsW w (compileDecSchema rt x b p e o d sc)) →
          Fits w (idx + bs.length) → WireSchema.fitsWList w bs →
          tagReg < sc → b < sc → p < sc → e < sc → o < sc → py < sc → sc + decScratchRegsBranches bs + rtMaxRegs < 2 ^ 32 →
          StmtFitsW w (compileDecBranches rt bs idx tagReg b p e o py sc) := by
        intro bs; induction bs with
        | nil =>
            intro _ _ _ _ _ o _ sc _ _ _ _ _ _ _ ho' _ hSc'
            dsimp only [compileDecBranches, StmtFitsW]; exact ⟨fit_sc_r hw hSc' ho', fit15 hw 0⟩
        | cons x xs ihs =>
            intro idx t b p e o py sc hall hLen hFL ht hb' hp' he' ho' hpy hSc'
            dsimp only [decScratchRegsBranches] at hSc'; dsimp only [WireSchema.fitsWList] at hFL
            dsimp only [compileDecBranches, StmtFitsW]
            exact ⟨⟨fit_sc0 hw hSc', Nat.lt_of_le_of_lt (Nat.le_add_right _ _) hLen⟩,
              fit_sc_r hw hSc' ht, fit_sc0 hw hSc',
              hall x (List.mem_cons_self ..) hFL.1 (lt_add hb') (lt_add hp') (lt_add he') (lt_add ho') (lt_add hpy)
                (lt32_sc_add_le hSc' (Nat.le_max_left _ _)),
              ihs (idx + 1) t b p e o py sc (fun y hy => hall y (List.mem_cons_of_mem _ hy))
                (by simp only [List.length_cons] at hLen; rwa [Nat.add_right_comm, Nat.add_assoc])
                hFL.2 ht hb' hp' he' ho' hpy (lt32_sc_le hSc' (Nat.le_max_right _ _))⟩
      dsimp only [compileDecSchema, StmtFitsW]
      exact ⟨stmtFitsW_call3Ret3 hw hRT.2.2.2.2.1 (lt32_sc_shift_le hSc) (lt_add hb) (lt_add hp) (lt_add he) (lt_add ho) sc_lt_add (lt_add hp),
        ⟨fit_sc hw hSc, fit15 hw 1⟩, fit_sc_r hw hSc ho, fit_sc hw hSc,
        ⟨hBr branches 0 sc b p e o (sc + 1) (sc + 2) (fun x hx => ih x (wireSchema_size_lt_of_mem hx)) (by simpa using hFit.1) hFit.2
          sc_lt_add (lt_add hb) (lt_add hp) (lt_add he) (lt_add ho) add_lt_add (lt32_sc_add_le hSc (Nat.add_le_add_right (by decide : 2 ≤ 3) _)),
          ⟨fit_sc hw hSc, fit15 hw 1⟩, fit_sc_r hw hSc ho, fit_sc hw hSc,
          stmtFitsW_alloc3 hw (lt32_r hSc hd) (lt32_sc hSc) (lt32_sc0 hSc) (lt32_sc hSc) (fit15 hw 5), trivial⟩, trivial⟩

/-! ### 3.3 Generic Encoder Soundness (`compileEncSchema_spec`) -/

private theorem pres_buf_frame {m0 m1 : Nat → Nat} {fp fOff maxR buf nWords j : Nat}
    (hP : PresOutside2 m0 m1 fp (fp + fOff) 0 0) (hf : fOff ≤ maxR)
    (hD : buf + nWords ≤ fp ∨ fp + maxR ≤ buf) (hj : j < nWords) :
    m1 (buf + j) = m0 (buf + j) :=
  hP (buf + j) (hD.elim (fun h => Or.inl (Nat.lt_of_lt_of_le (Nat.add_lt_add_left hj buf) h)) (fun h => Or.inr (Nat.le_trans (Nat.add_le_add_left hf fp) (Nat.le_trans h (Nat.le_add_right buf j))))) (Or.inr (Nat.zero_le _))

private theorem pres_repr_outside {w fp maxR lo hp lo2 hi2 ptr : Nat} {m0 m1 : Nat → Nat} {v : FVal}
    (hR : ReprFVal w m0 lo hp ptr v) (hP : PresOutside2 m0 m1 fp (fp + maxR) lo2 hi2)
    (hD1 : hp ≤ fp ∨ fp + maxR ≤ lo) (hD2 : hp ≤ lo2 ∨ hi2 ≤ lo) :
    ReprFVal w m1 lo hp ptr v :=
  hR.agree (fun a ha1 ha2 => hP a (hD1.elim (fun h => Or.inl (Nat.lt_of_lt_of_le ha2 h)) (fun h => Or.inr (Nat.le_trans h ha1))) (hD2.elim (fun h => Or.inl (Nat.lt_of_lt_of_le ha2 h)) (fun h => Or.inr (Nat.le_trans h ha1)))) (Nat.le_refl _)

private theorem call_disj_frame {lo hi fp frameOff maxR : Nat}
    (hD : hi ≤ fp ∨ fp + maxR ≤ lo) (hMax : frameOff + rtMaxRegs ≤ maxR) :
    hi ≤ fp ∨ fp + frameOff ≤ lo :=
  hD.elim Or.inl (fun h => Or.inr (Nat.le_trans (Nat.add_le_add_left (Nat.le_trans (Nat.le_add_right _ _) hMax) fp) h))

private theorem call_disj_shift {lo hi fp frameOff maxR : Nat}
    (hD : hi ≤ fp ∨ fp + maxR ≤ lo) (hMax : frameOff + rtMaxRegs ≤ maxR) :
    hi ≤ fp + frameOff ∨ fp + frameOff + rtMaxRegs ≤ lo :=
  hD.elim (fun h => Or.inl (Nat.le_trans h (Nat.le_add_right fp frameOff)))
    (fun h => Or.inr (Nat.le_trans (by rw [Nat.add_assoc]; exact Nat.add_le_add_left hMax fp) h))

private theorem call_buf_eq {m0 m1 : Nat → Nat} {fp frameOff maxR buf nWords j : Nat}
    (hPr : PresOutside2 m0 m1 (fp + frameOff) (fp + frameOff + rtMaxRegs) 0 0)
    (hDisj : buf + nWords ≤ fp ∨ fp + maxR ≤ buf) (hMax : frameOff + rtMaxRegs ≤ maxR) (hj : j < nWords) :
    m1 (buf + j) = m0 (buf + j) :=
  hPr (buf + j) (disj_out_fp (call_disj_shift hDisj hMax) (Nat.le_add_right buf j) (Nat.add_lt_add_left hj buf)) (Or.inr (Nat.zero_le _))

private theorem call_mem_eq {m0 m1 : Nat → Nat} {fp frameOff maxR lo hp a : Nat}
    (hPr : PresOutside2 m0 m1 (fp + frameOff) (fp + frameOff + rtMaxRegs) 0 0)
    (hHpFp : hp ≤ fp ∨ fp + maxR ≤ lo) (hMax : frameOff + rtMaxRegs ≤ maxR) (h1 : lo ≤ a) (h2 : a < hp) :
    m1 a = m0 a :=
  hPr a (disj_out_fp (call_disj_shift hHpFp hMax) h1 h2) (Or.inr (Nat.zero_le _))

private theorem call_fr_sub {w fba fp frameOff maxR : Nat}
    (hFr : Fits w (fba + fp + maxR)) (hMax : frameOff + rtMaxRegs ≤ maxR) :
    Fits w (fba + (fp + frameOff) + rtMaxRegs) :=
  Nat.lt_of_le_of_lt (by rw [← Nat.add_assoc fba fp frameOff, Nat.add_assoc (fba + fp) frameOff rtMaxRegs]; exact Nat.add_le_add_left hMax (fba + fp)) hFr

private theorem call_pres_mono {m0 m1 : Nat → Nat} {fp frameOff maxR lo2 hi2 : Nat}
    (hPr : PresOutside2 m0 m1 fp (fp + (frameOff + rtMaxRegs)) lo2 hi2) (hMax : frameOff + rtMaxRegs ≤ maxR) :
    PresOutside2 m0 m1 fp (fp + maxR) lo2 hi2 :=
  presOutside2_mono hPr ⟨Nat.le_refl _, Nat.add_le_add_left hMax fp⟩ ⟨Nat.le_refl _, Nat.le_refl _⟩

private theorem call_pres_mono2 {m0 m1 : Nat → Nat} {fp frameOff maxR lo2 hi2 : Nat}
    (hPr : PresOutside2 m0 m1 fp (fp + frameOff + rtMaxRegs) lo2 hi2) (hMax : frameOff + rtMaxRegs ≤ maxR) :
    PresOutside2 m0 m1 fp (fp + maxR) lo2 hi2 :=
  presOutside2_mono hPr ⟨Nat.le_refl _, by rw [Nat.add_assoc]; exact Nat.add_le_add_left hMax fp⟩ ⟨Nat.le_refl _, Nat.le_refl _⟩

private theorem enc_hp_fit {w fba ptr k n hp : Nat} (hk : k < n := by decide) (h : ptr + n ≤ hp) (hF : Fits w (fba + hp)) :
    Fits w (fba + (ptr + k)) :=
  Nat.lt_of_lt_of_le (Nat.add_lt_add_left (Nat.lt_of_lt_of_le (Nat.add_lt_add_left hk ptr) h) fba) (Nat.le_of_lt hF)

private theorem efbl_pos8 {pos0 i len m : Nat} (hi : i < len) (h : pos0 + 8 * len ≤ m) : pos0 + 8 * i + 8 ≤ m :=
  Nat.le_trans (by rw [Nat.add_assoc, ← Nat.mul_succ]; exact Nat.add_le_add_left (Nat.mul_le_mul_left 8 hi) pos0) h
private theorem efbl_ptr_lt {ptr i len hp : Nat} (hi : i < len) (hHi : ptr + 2 + len ≤ hp) : ptr + i < hp :=
  Nat.lt_of_lt_of_le (Nat.lt_of_lt_of_le (Nat.add_lt_add_left hi ptr) (Nat.add_le_add_right (Nat.le_add_right ptr 2) len)) hHi
private theorem efbl_ptr2_lt {ptr i len hp : Nat} (hi : i < len) (hHi : ptr + 2 + len ≤ hp) : ptr + 2 + i < hp :=
  Nat.lt_of_lt_of_le (Nat.add_lt_add_left hi (ptr + 2)) hHi
private theorem efbl_step {len i : Nat} (hi : i < len) : 137 + 2 + (139 * (len - (i + 1)) + 2) ≤ 139 * (len - i) + 2 :=
  step_mul_dec_r hi (Nat.le_refl 139)
private theorem efbl_sub_lt {len i : Nat} (hi : i < len) : len - (i + 1) < len - i := rt_add_sub_lt hi
private theorem efbl_i_lt_hp {fba ptr i len hp : Nat} (hi : i < len) (hHi : ptr + 2 + len ≤ hp) : i + 1 ≤ fba + hp :=
  Nat.le_trans hi (Nat.le_trans (Nat.le_trans (Nat.le_add_left len (ptr + 2)) hHi) (Nat.le_add_left hp fba))
private theorem efbl_k_lt {pos0 i k len nWords w : Nat} (hk : k < 8 * min (i + 1) len) (hPosLe : pos0 + 8 * len ≤ nWords * w) : pos0 + k < nWords * w :=
  Nat.lt_of_lt_of_le (Nat.add_lt_add_left (Nat.lt_of_lt_of_le hk (Nat.mul_le_mul_left 8 (Nat.min_le_right _ _))) pos0) hPosLe
private theorem efbl_pos_succ {pos0 i : Nat} : pos0 + 8 * (i + 1) = pos0 + 8 * i + 8 := by rw [Nat.mul_succ, Nat.add_assoc]
private theorem efbl_ptr_add2 {ptr i : Nat} : ptr + i + 2 = ptr + 2 + i := Nat.add_right_comm ptr i 2

private theorem ell_p_lt {pos0 pre bx btl m : Nat} (hb : 1 ≤ btl) (h : pos0 + (pre + 1 + bx + btl) ≤ m) : pos0 + pre < m :=
  Nat.lt_of_lt_of_le (Nat.add_lt_add_left (Nat.lt_of_le_of_lt (Nat.le_trans (Nat.le_succ pre) (Nat.le_add_right _ bx)) (Nat.lt_add_of_pos_right hb)) pos0) h
private theorem ell_p1_le {pos0 pre bx btl m : Nat} (h : pos0 + (pre + 1 + bx + btl) ≤ m) : pos0 + pre + 1 ≤ m :=
  Nat.le_trans (by rw [Nat.add_assoc]; exact Nat.add_le_add_left (Nat.le_trans (Nat.le_add_right (pre + 1) bx) (Nat.le_add_right _ btl)) pos0) h
private theorem ell_p1bx_le {pos0 pre bx btl m : Nat} (h : pos0 + (pre + 1 + bx + btl) ≤ m) : pos0 + pre + 1 + bx ≤ m :=
  Nat.le_trans (by rw [Nat.add_assoc pos0, Nat.add_assoc pos0]; exact Nat.add_le_add_left (Nat.le_add_right _ btl) pos0) h
private theorem ell_k_lt {pos0 pre bx btl k m : Nat} (hk : k < pre + (bx + 1)) (h : pos0 + (pre + 1 + bx + btl) ≤ m) : pos0 + k < m :=
  Nat.lt_of_lt_of_le (Nat.add_lt_add_left (Nat.lt_of_lt_of_le (by rw [← Nat.add_assoc, Nat.add_right_comm pre bx 1] at hk; exact hk) (Nat.le_add_right _ btl)) pos0) h
private theorem ell_var_lt {pos0 pre bx btl : Nat} (_hb : 1 ≤ btl) :
    pos0 + (pre + 1 + bx + btl) - (pos0 + (pre + (bx + 1))) < pos0 + (pre + 1 + bx + btl) - (pos0 + pre) := by
  rw [Nat.add_sub_add_left, Nat.add_sub_add_left, show pre + (bx + 1) = pre + 1 + bx by rw [← Nat.add_assoc, Nat.add_right_comm],
    Nat.add_sub_cancel_left, Nat.add_assoc pre 1, Nat.add_assoc pre, Nat.add_sub_cancel_left]
  exact Nat.lt_add_of_pos_left (Nat.add_pos_left (by decide : 0 < 1) bx)
private theorem ell_step {sb spB sS pos0 pre bx btl : Nat} (hM1 : spB ≤ sS) (hM2 : 27 + sb ≤ sS) (hb : 1 ≤ btl) :
    25 + sb + spB * bx + 2 + (sS * (pos0 + (pre + 1 + bx + btl) - 1 - (pos0 + (pre + (bx + 1)))) + 1) ≤
    sS * (pos0 + (pre + 1 + bx + btl) - 1 - (pos0 + pre)) + 1 := by
  have hA : pos0 + (pre + 1 + bx + btl) - 1 = pos0 + pre + (bx + 1) + (btl - 1) := by
    rw [← Nat.add_assoc pos0 (pre + 1 + bx) btl, Nat.add_sub_assoc hb, ← Nat.add_assoc pos0 (pre + 1) bx, ← Nat.add_assoc pos0 pre 1, Nat.add_assoc (pos0 + pre) 1 bx, Nat.add_comm 1 bx]
  rw [hA, ← Nat.add_assoc pos0 pre (bx + 1), Nat.add_sub_cancel_left (pos0 + pre + (bx + 1)), Nat.add_assoc (pos0 + pre) (bx + 1), Nat.add_sub_cancel_left (pos0 + pre),
    Nat.add_comm (bx + 1), Nat.mul_add, Nat.mul_add, Nat.mul_one, ← Nat.add_assoc (25 + sb + spB * bx + 2),
    Nat.add_comm (25 + sb + spB * bx + 2) (sS * (btl - 1))]
  refine Nat.add_le_add_right (Nat.add_le_add_left ?_ (sS * (btl - 1))) 1
  rw [Nat.add_right_comm (25 + sb) (spB * bx) 2, Nat.add_right_comm 25 sb 2, Nat.add_comm (25 + 2 + sb)]
  exact Nat.add_le_add (Nat.mul_le_mul_right bx hM1) hM2
private theorem ell_sub0 {pos0 b : Nat} (hb : 1 ≤ b) : pos0 + b - 1 - pos0 = b - 1 := by
  rw [Nat.add_sub_assoc hb, Nat.add_sub_cancel_left]
private theorem ell_pos_eq {pos0 pre bx : Nat} : pos0 + pre + 1 + bx = pos0 + (pre + (bx + 1)) := by
  rw [Nat.add_assoc pos0, Nat.add_assoc pos0, Nat.add_assoc pre, Nat.add_comm 1 bx]

private theorem eb_sconst {xsLen sb sp b : Nat} : (3 * (xsLen + 1) + sb + sp * b - 1) + 1 ≤ 3 * (xsLen + 1) + sb + sp * b :=
  Nat.le_of_eq (Nat.sub_add_cancel (Nat.le_trans (Nat.le_trans (by decide : 1 ≤ 3) (Nat.le_mul_of_pos_right 3 (Nat.succ_pos xsLen))) (Nat.le_trans (Nat.le_add_right _ sb) (Nat.le_add_right _ (sp * b)))))
private theorem eb_step_z {xsLen sb1 sb2 sp1 sp2 b : Nat} (h1 : sb1 ≤ sb2) (h2 : sp1 * b ≤ sp2 * b) :
    sb1 + sp1 * b + 1 ≤ 3 * (xsLen + 1) + sb2 + sp2 * b - 1 :=
  Nat.le_sub_of_add_le (by rw [Nat.mul_succ, Nat.add_assoc (sb1 + sp1 * b), Nat.add_assoc (3 * xsLen + 3), Nat.add_comm (3 * xsLen + 3)]; exact Nat.add_le_add (Nat.add_le_add h1 h2) (Nat.le_trans (by decide : 1 + 1 ≤ 3) (Nat.le_add_left 3 _)))
private theorem eb_step_s {xsLen sb1 sb2 sp1 sp2 b : Nat} (h1 : sb1 ≤ sb2) (h2 : sp1 * b ≤ sp2 * b) :
    (3 * xsLen + sb1 + sp1 * b) + 2 ≤ 3 * (xsLen + 1) + sb2 + sp2 * b - 1 :=
  Nat.le_sub_of_add_le (by rw [Nat.mul_succ, Nat.add_assoc (3 * xsLen + sb1 + sp1 * b), Nat.add_right_comm (3 * xsLen) 3 sb2, Nat.add_right_comm (3 * xsLen + sb2) 3 (sp2 * b)]; exact Nat.add_le_add (Nat.add_le_add (Nat.add_le_add_left h1 (3 * xsLen)) h2) (Nat.le_refl 3))
private theorem eb_add_ne {idx t' : Nat} : idx + (t' + 1) ≠ idx :=
  Nat.ne_of_gt (Nat.lt_add_of_pos_right (Nat.succ_pos t'))

private structure CallWriteBitPost (w maxR frameOff posReg buf pos bitVal nWords : Nat) (st0 st1 : VMState) : Prop where
  hp : st1.hp = st0.hp
  bank0 : st1.bank0 = st0.bank0
  pres : PresOutside2 st0.mem st1.mem st0.fp (st0.fp + maxR) buf (buf + nWords)
  reg : ∀ r < frameOff, r ≠ posReg → st1.reg r = st0.reg r
  posEq : st1.reg posReg = pos + 1
  fits : BufFits w st1.mem buf nWords
  bit : memBit w st1.mem buf pos = decide (bitVal = 1)
  zero : BufZeroTail w st1.mem buf (pos + 1) nWords
  old : ∀ k < pos, memBit w st1.mem buf k = memBit w st0.mem buf k

private theorem exec_call_writeBit {w fba csc : Nat} {prog : VMProg} {rt : WireRTIds}
    {fnId basePC maxR frameOff bufReg posReg bitReg buf pos bitVal nWords : Nat} {st0 : VMState}
    (hLoad : prog[rt.writeBitId]? = some (compileFunc (rtWriteBitBody w))) (hw : 64 ≤ w)
    (hC : CodeAt prog fnId basePC (compileStmt basePC (call3Ret1 rt.writeBitId frameOff bufReg posReg bitReg posReg)))
    (hFn : st0.curFn = fnId) (hPC : st0.pc = basePC)
    (hFr : Fits w (fba + st0.fp + maxR)) (hMax : frameOff + rtMaxRegs ≤ maxR)
    (hCS : 3 * (st0.callStack.length + 1) ≤ csc)
    (hb : bufReg < frameOff) (hp : posReg < frameOff) (hbit : bitReg < frameOff)
    (hBufFit : Fits w (fba + (buf + nWords))) (hDisj : buf + nWords ≤ st0.fp ∨ st0.fp + maxR ≤ buf)
    (hRb : st0.reg bufReg = buf) (hRp : st0.reg posReg = pos) (hRbit : st0.reg bitReg = bitVal)
    (hBitLe : bitVal ≤ 1) (hPos : pos < nWords * w) (hPosF : Fits w (pos + 1))
    (hFits : BufFits w st0.mem buf nWords) (hZero : BufZeroTail w st0.mem buf pos nWords) :
    ExecAt w fba csc prog fnId basePC (call3Ret1 rt.writeBitId frameOff bufReg posReg bitReg posReg) st0 22 0
      (CallWriteBitPost w maxR frameOff posReg buf pos bitVal nWords st0) := by
  let spec := rtWriteBitSpec (fba := fba) (csc := csc) hLoad hw buf pos bitVal nWords
  refine exec_weaken (exec_call3Ret1 (maxR := maxR) (lo2 := buf) (hi2 := buf + nWords) (kCal := 17) (hCal := 0) spec
    hC hFn hPC hFr hMax hCS hb hp hbit hp (call_disj_frame hDisj hMax)
    (fun stA hAfp _ hAcs hPr0A hA0 hA1 hA2 => by
      have hBufEq : ∀ j < nWords, stA.mem (buf + j) = st0.mem (buf + j) := fun j hj => call_buf_eq hPr0A hDisj hMax hj
      refine ⟨⟨by rw [hAfp]; exact call_fr_sub hFr hMax, by rw [hAcs]; exact hCS, hBufFit,
        by rw [hAfp]; exact call_disj_shift hDisj hMax,
        hA0.trans hRb, hA1.trans hRp, hA2.trans hRbit, hBitLe, hPos, hPosF,
        fun j hj => by rw [hBufEq j hj]; exact hFits j hj,
        fun i hi1 hi2 => by rw [memBit, hBufEq _ (div_lt_nw hi2 (Nat.le_refl _))]; exact hZero i hi1 hi2⟩,
        Nat.le_refl _, Nat.le_refl _⟩)
    (fun _ _ _ _ _ hP => hP.2.2.1)) (Nat.le_refl _) (Nat.le_refl _)
    fun st1 h_pat_ => by
      rcases h_pat_ with ⟨_, hBk, hPr, hRg, stA, memC, hAfp, hAhp, hPr0A, hPost, hPrC1, hDst⟩
      obtain ⟨hhp, hR0, _, hFC, hBC, hZC, hOldC⟩ := hPost
      have hMemC1 : ∀ j < nWords, st1.mem (buf + j) = memC (buf + j) := fun j hj =>
        pres_buf_frame hPrC1 (Nat.le_trans (Nat.le_add_right _ _) hMax) hDisj hj
      have hMem0A : ∀ j < nWords, stA.mem (buf + j) = st0.mem (buf + j) := fun j hj => call_buf_eq hPr0A hDisj hMax hj
      refine ⟨hhp.trans hAhp, hBk, call_pres_mono2 hPr hMax,
        hRg, by rw [hDst, ← Nat.add_zero (st0.fp + frameOff), ← hAfp]; exact hR0,
        fun j hj => by rw [hMemC1 j hj]; exact hFC j hj,
        by rw [memBit, hMemC1 _ (div_lt_nw hPos (Nat.le_refl _))]; exact hBC,
        fun i hi1 hi2 => by rw [memBit, hMemC1 _ (div_lt_nw hi2 (Nat.le_refl _))]; exact hZC i hi1 hi2,
        fun k hk => by
          have hDiv : k / w < nWords := div_lt_nw (Nat.lt_trans hk hPos) (Nat.le_refl _)
          rw [memBit, hMemC1 _ hDiv]; change memBit w memC buf k = _
          rw [hOldC k hk, memBit, hMem0A _ hDiv]; rfl⟩

private structure EncPost (w maxR scratch posReg buf pos0 nWords : Nat) (bits : List Bool) (st0 st1 : VMState) : Prop where
  hp : st1.hp = st0.hp
  bank0 : st1.bank0 = st0.bank0
  pres : PresOutside2 st0.mem st1.mem st0.fp (st0.fp + maxR) buf (buf + nWords)
  reg : ∀ r < scratch, r ≠ posReg → st1.reg r = st0.reg r
  pos : st1.reg posReg = pos0 + bits.length
  fits : BufFits w st1.mem buf nWords
  zero : BufZeroTail w st1.mem buf (pos0 + bits.length) nWords
  slice : BufSliceEq w st1.mem buf pos0 bits
  old : ∀ k < pos0, memBit w st1.mem buf k = memBit w st0.mem buf k

private theorem EncPost.of_mk_pc {w maxR scratch posReg buf pos0 nWords pc' s' : Nat} {bits : List Bool} {st0 st1 : VMState}
    (h : EncPost w maxR scratch posReg buf pos0 nWords bits st0 st1) :
    EncPost w maxR scratch posReg buf pos0 nWords bits st0 { st1 with pc := pc', steps := s' } :=
  ⟨h.hp, h.bank0, h.pres, h.reg, h.pos, h.fits, h.zero, h.slice, h.old⟩

private theorem EncPost.toAnd {w maxR scratch posReg buf pos0 nWords : Nat} {bits : List Bool} {st0 st1 : VMState}
    (h : EncPost w maxR scratch posReg buf pos0 nWords bits st0 st1) :
    st1.hp = st0.hp ∧ st1.bank0 = st0.bank0 ∧
    PresOutside2 st0.mem st1.mem st0.fp (st0.fp + maxR) buf (buf + nWords) ∧
    (∀ r < scratch, r ≠ posReg → st1.reg r = st0.reg r) ∧
    st1.reg posReg = pos0 + bits.length ∧
    BufFits w st1.mem buf nWords ∧ BufZeroTail w st1.mem buf (pos0 + bits.length) nWords ∧
    BufSliceEq w st1.mem buf pos0 bits ∧
    ∀ k < pos0, memBit w st1.mem buf k = memBit w st0.mem buf k :=
  ⟨h.hp, h.bank0, h.pres, h.reg, h.pos, h.fits, h.zero, h.slice, h.old⟩

private theorem exec_call_encNat {w fba csc : Nat} {prog : VMProg} {rt : WireRTIds}
    {fnId basePC maxR frameOff nReg bufReg posReg val buf pos nWords : Nat} {st0 : VMState}
    (hLoad : prog[rt.encNatId]? = some (compileFunc (rtEncNatBody w))) (hw : 64 ≤ w)
    (hC : CodeAt prog fnId basePC (compileStmt basePC (call3Ret1 rt.encNatId frameOff nReg bufReg posReg posReg)))
    (hFn : st0.curFn = fnId) (hPC : st0.pc = basePC)
    (hFr : Fits w (fba + st0.fp + maxR)) (hMax : frameOff + rtMaxRegs ≤ maxR)
    (hCS : 3 * (st0.callStack.length + 1) ≤ csc)
    (hn : nReg < frameOff) (hb : bufReg < frameOff) (hp : posReg < frameOff)
    (hBufFit : Fits w (fba + (buf + nWords))) (hDisj : buf + nWords ≤ st0.fp ∨ st0.fp + maxR ≤ buf)
    (hRn : st0.reg nReg = val) (hRb : st0.reg bufReg = buf) (hRp : st0.reg posReg = pos)
    (hValF : Fits w val) (hPosF : Fits w (pos + (BitCodec.encode val).length))
    (hPosLe : pos + (BitCodec.encode val).length ≤ nWords * w)
    (hFits : BufFits w st0.mem buf nWords) (hZero : BufZeroTail w st0.mem buf pos nWords) :
    ExecAt w fba csc prog fnId basePC (call3Ret1 rt.encNatId frameOff nReg bufReg posReg posReg) st0
      (11 * (BitCodec.encode val).length + 13) 0
      (EncPost w maxR frameOff posReg buf pos nWords (BitCodec.encode val) st0) := by
  let spec := rtEncNatSpec (fba := fba) (csc := csc) hLoad hw val buf pos nWords
  refine exec_weaken (exec_call3Ret1 (maxR := maxR) (lo2 := buf) (hi2 := buf + nWords)
    (kCal := 11 * (BitCodec.encode val).length + 8) (hCal := 0) spec
    hC hFn hPC hFr hMax hCS hn hb hp hp (call_disj_frame hDisj hMax)
    (fun stA hAfp _ hAcs hPr0A hA0 hA1 hA2 => by
      have hBufEq : ∀ j < nWords, stA.mem (buf + j) = st0.mem (buf + j) := fun j hj => call_buf_eq hPr0A hDisj hMax hj
      refine ⟨⟨by rw [hAfp]; exact call_fr_sub hFr hMax, by rw [hAcs]; exact hCS, hBufFit,
        by rw [hAfp]; exact call_disj_shift hDisj hMax,
        hA0.trans hRn, hA1.trans hRb, hA2.trans hRp, hValF, hPosF, hPosLe,
        fun j hj => by rw [hBufEq j hj]; exact hFits j hj,
        fun i hi1 hi2 => by rw [memBit, hBufEq _ (div_lt_nw hi2 (Nat.le_refl _))]; exact hZero i hi1 hi2⟩,
        Nat.le_refl _, Nat.le_refl _⟩)
    (fun _ _ _ _ _ hP => hP.2.2.1)) (Nat.le_refl _) (Nat.le_refl _)
    fun st1 h_pat_ => by
      rcases h_pat_ with ⟨_, hBk, hPr, hRg, stA, memC, hAfp, hAhp, hPr0A, hPost, hPrC1, hDst⟩
      obtain ⟨hhp, hR0, _, hFC, hZC, hSlC, hOldC⟩ := hPost
      have hMemC1 : ∀ j < nWords, st1.mem (buf + j) = memC (buf + j) := fun j hj =>
        pres_buf_frame hPrC1 (Nat.le_trans (Nat.le_add_right _ _) hMax) hDisj hj
      have hMem0A : ∀ j < nWords, stA.mem (buf + j) = st0.mem (buf + j) := fun j hj => call_buf_eq hPr0A hDisj hMax hj
      refine ⟨hhp.trans hAhp, hBk, call_pres_mono2 hPr hMax,
        hRg, by rw [hDst, ← Nat.add_zero (st0.fp + frameOff), ← hAfp]; exact hR0,
        fun j hj => by rw [hMemC1 j hj]; exact hFC j hj,
        fun i hi1 hi2 => by rw [memBit, hMemC1 _ (div_lt_nw hi2 (Nat.le_refl _))]; exact hZC i hi1 hi2,
        bufSliceEq_agree hSlC fun k hk => hMemC1 _ (div_lt_nw_mid hk hPosLe),
        fun k hk => by
          have hDiv : k / w < nWords := div_lt_nw_add hk hPosLe
          rw [memBit, hMemC1 _ hDiv]; change memBit w memC buf k = _
          rw [hOldC k hk, memBit, hMem0A _ hDiv]; rfl⟩

private structure CallEncFixedBitsPost (w maxR frameOff posReg val nBits buf pos nWords : Nat) (st0 st1 : VMState) : Prop where
  hp : st1.hp = st0.hp
  bank0 : st1.bank0 = st0.bank0
  pres : PresOutside2 st0.mem st1.mem st0.fp (st0.fp + maxR) buf (buf + nWords)
  reg : ∀ r < frameOff, r ≠ posReg → st1.reg r = st0.reg r
  posEq : st1.reg posReg = pos + nBits
  fits : BufFits w st1.mem buf nWords
  zero : BufZeroTail w st1.mem buf (pos + nBits) nWords
  slice : BufSliceEq w st1.mem buf pos (List.ofFn fun j : Fin nBits => val.testBit j.val)
  old : ∀ k < pos, memBit w st1.mem buf k = memBit w st0.mem buf k

private theorem exec_call_encFixedBits {w fba csc : Nat} {prog : VMProg} {rt : WireRTIds}
    {fnId basePC maxR frameOff vReg nReg bufReg posReg val nBits buf pos nWords : Nat} {st0 : VMState}
    (hLoad : prog[rt.encFixedBitsId]? = some (compileFunc (rtEncFixedBitsBody w))) (hw : 64 ≤ w)
    (hC : CodeAt prog fnId basePC (compileStmt basePC (call4Ret1 rt.encFixedBitsId frameOff vReg nReg bufReg posReg posReg)))
    (hFn : st0.curFn = fnId) (hPC : st0.pc = basePC)
    (hFr : Fits w (fba + st0.fp + maxR)) (hMax : frameOff + rtMaxRegs ≤ maxR)
    (hCS : 3 * (st0.callStack.length + 1) ≤ csc)
    (hv : vReg < frameOff) (hn : nReg < frameOff) (hb : bufReg < frameOff) (hp : posReg < frameOff)
    (hBufFit : Fits w (fba + (buf + nWords))) (hDisj : buf + nWords ≤ st0.fp ∨ st0.fp + maxR ≤ buf)
    (hRv : st0.reg vReg = val) (hRn : st0.reg nReg = nBits) (hRb : st0.reg bufReg = buf) (hRp : st0.reg posReg = pos)
    (hValF : Fits w val) (hPosF : Fits w (pos + nBits)) (hPosLe : pos + nBits ≤ nWords * w)
    (hFits : BufFits w st0.mem buf nWords) (hZero : BufZeroTail w st0.mem buf pos nWords) :
    ExecAt w fba csc prog fnId basePC (call4Ret1 rt.encFixedBitsId frameOff vReg nReg bufReg posReg posReg) st0
      (15 * nBits + 14) 0
      (CallEncFixedBitsPost w maxR frameOff posReg val nBits buf pos nWords st0) := by
  let spec := rtEncFixedBitsSpec (fba := fba) (csc := csc) hLoad hw val nBits buf pos nWords
  refine exec_weaken (exec_call4Ret1 (maxR := maxR) (lo2 := buf) (hi2 := buf + nWords)
    (kCal := 15 * nBits + 8) (hCal := 0) spec
    hC hFn hPC hFr hMax hCS hv hn hb hp hp (call_disj_frame hDisj hMax)
    (fun stA hAfp _ hAcs hPr0A hA0 hA1 hA2 hA3 => by
      have hBufEq : ∀ j < nWords, stA.mem (buf + j) = st0.mem (buf + j) := fun j hj => call_buf_eq hPr0A hDisj hMax hj
      refine ⟨⟨by rw [hAfp]; exact call_fr_sub hFr hMax, by rw [hAcs]; exact hCS, hBufFit,
        by rw [hAfp]; exact call_disj_shift hDisj hMax,
        hA0.trans hRv, hA1.trans hRn, hA2.trans hRb, hA3.trans hRp, hValF, hPosF, hPosLe,
        fun j hj => by rw [hBufEq j hj]; exact hFits j hj,
        fun i hi1 hi2 => by rw [memBit, hBufEq _ (div_lt_nw hi2 (Nat.le_refl _))]; exact hZero i hi1 hi2⟩,
        Nat.le_refl _, Nat.le_refl _⟩)
    (fun _ _ _ _ _ hP => hP.2.2.1)) (Nat.le_refl _) (Nat.le_refl _)
    fun st1 h_pat_ => by
      rcases h_pat_ with ⟨_, hBk, hPr, hRg, stA, memC, hAfp, hAhp, hPr0A, hPost, hPrC1, hDst⟩
      obtain ⟨hhp, hR0, _, hFC, hZC, hSlC, hOldC⟩ := hPost
      have hMemC1 : ∀ j < nWords, st1.mem (buf + j) = memC (buf + j) := fun j hj =>
        pres_buf_frame hPrC1 (Nat.le_trans (Nat.le_add_right _ _) hMax) hDisj hj
      have hMem0A : ∀ j < nWords, stA.mem (buf + j) = st0.mem (buf + j) := fun j hj => call_buf_eq hPr0A hDisj hMax hj
      refine ⟨hhp.trans hAhp, hBk, call_pres_mono2 hPr hMax,
        hRg, by rw [hDst, ← Nat.add_zero (st0.fp + frameOff), ← hAfp]; exact hR0,
        fun j hj => by rw [hMemC1 j hj]; exact hFC j hj,
        fun i hi1 hi2 => by rw [memBit, hMemC1 _ (div_lt_nw hi2 (Nat.le_refl _))]; exact hZC i hi1 hi2,
        bufSliceEq_agree hSlC fun k hk => hMemC1 _ (div_lt_nw_mid (by simpa only [List.length_ofFn] using hk) hPosLe),
        fun k hk => by
          have hDiv : k / w < nWords := div_lt_nw_add hk hPosLe
          rw [memBit, hMemC1 _ hDiv]; change memBit w memC buf k = _
          rw [hOldC k hk, memBit, hMem0A _ hDiv]; rfl⟩

private theorem exec_call_encBytes {w fba csc : Nat} {prog : VMProg} {rt : WireRTIds}
    {fnId basePC maxR frameOff valReg bufReg posReg lo hp buf pos nWords : Nat} {bs : List UInt8} {st0 : VMState}
    (hLoad : prog[rt.encBytesId]? = some (compileFunc (rtEncBytesBody w))) (hw : 64 ≤ w)
    (hC : CodeAt prog fnId basePC (compileStmt basePC (call3Ret1 rt.encBytesId frameOff valReg bufReg posReg posReg)))
    (hFn : st0.curFn = fnId) (hPC : st0.pc = basePC)
    (hFr : Fits w (fba + st0.fp + maxR)) (hMax : frameOff + rtMaxRegs ≤ maxR)
    (hCS : 3 * (st0.callStack.length + 1) ≤ csc)
    (hv : valReg < frameOff) (hb : bufReg < frameOff) (hp' : posReg < frameOff)
    (hHpFit : Fits w (fba + hp)) (hHpFp : hp ≤ st0.fp ∨ st0.fp + maxR ≤ lo)
    (hHpBuf : hp ≤ buf ∨ buf + nWords ≤ lo)
    (hBufFit : Fits w (fba + (buf + nWords))) (hDisj : buf + nWords ≤ st0.fp ∨ st0.fp + maxR ≤ buf)
    (hRb : st0.reg bufReg = buf) (hRp : st0.reg posReg = pos)
    (hRepr : ReprFVal w st0.mem lo hp (st0.reg valReg) (.bytes bs))
    (hPosF : Fits w (pos + (BitCodec.encode bs).length)) (hPosLe : pos + (BitCodec.encode bs).length ≤ nWords * w)
    (hFits : BufFits w st0.mem buf nWords) (hZero : BufZeroTail w st0.mem buf pos nWords) :
    ExecAt w fba csc prog fnId basePC (call3Ret1 rt.encBytesId frameOff valReg bufReg posReg posReg) st0
      (136 * bs.length + 18) 0
      (EncPost w maxR frameOff posReg buf pos nWords (BitCodec.encode bs) st0) := by
  obtain ⟨hLo, hHi, _, hLen, _, hData⟩ := ReprFVal.bytes_iff.mp hRepr
  set ptr := st0.reg valReg
  let spec := rtEncBytesSpec (fba := fba) (csc := csc) hLoad hw ptr buf pos nWords bs
  refine exec_weaken (exec_call3Ret1 (maxR := maxR) (lo2 := buf) (hi2 := buf + nWords)
    (kCal := 136 * bs.length + 13) (hCal := 0) spec
    hC hFn hPC hFr hMax hCS hv hb hp' hp' (call_disj_frame hDisj hMax)
    (fun stA hAfp _ hAcs hPr0A hA0 hA1 hA2 => by
      have hBufEq : ∀ j < nWords, stA.mem (buf + j) = st0.mem (buf + j) := fun j hj => call_buf_eq hPr0A hDisj hMax hj
      have hMemEq : ∀ a, lo ≤ a → a < hp → stA.mem a = st0.mem a := fun a ha1 ha2 => call_mem_eq hPr0A hHpFp hMax ha1 ha2
      refine ⟨⟨by rw [hAfp]; exact call_fr_sub hFr hMax, by rw [hAcs]; exact hCS, hBufFit,
        by rw [hAfp]; exact call_disj_shift hDisj hMax,
        fit_fba_le hHi hHpFit,
        by rw [hAfp]; exact (call_disj_shift hHpFp hMax).elim (fun h => Or.inl (Nat.le_trans hHi h)) (fun h => Or.inr (Nat.le_trans h hLo)),
        hHpBuf.elim (fun h => Or.inl (Nat.le_trans hHi h)) (fun h => Or.inr (Nat.le_trans h hLo)),
        hA0, hA1.trans hRb, hA2.trans hRp,
        by rw [hMemEq (ptr + 1) (Nat.le_trans hLo (Nat.le_succ _)) (Nat.lt_of_lt_of_le (Nat.add_lt_add_left (by decide : 1 < 2) ptr) (Nat.le_trans (Nat.le_add_right _ _) hHi))]; exact hLen,
        fun i hi => by rw [hMemEq (ptr + 2 + i) (Nat.le_trans hLo (Nat.le_trans (Nat.le_add_right ptr 2) (Nat.le_add_right _ i))) (Nat.lt_of_lt_of_le (Nat.add_lt_add_left hi (ptr + 2)) hHi)]; exact hData i hi,
        hPosF, hPosLe, fun j hj => by rw [hBufEq j hj]; exact hFits j hj,
        fun i hi1 hi2 => by rw [memBit, hBufEq _ (div_lt_nw hi2 (Nat.le_refl _))]; exact hZero i hi1 hi2⟩,
        Nat.le_refl _, Nat.le_refl _⟩)
    (fun _ _ _ _ _ hP => hP.2.2.1)) (Nat.le_refl _) (Nat.le_refl _)
    fun st1 h_pat_ => by
      rcases h_pat_ with ⟨_, hBk, hPr, hRg, stA, memC, hAfp, hAhp, hPr0A, hPost, hPrC1, hDst⟩
      obtain ⟨hhp, hR0, _, hFC, hZC, hSlC, hOldC⟩ := hPost
      have hMemC1 : ∀ j < nWords, st1.mem (buf + j) = memC (buf + j) := fun j hj =>
        pres_buf_frame hPrC1 (Nat.le_trans (Nat.le_add_right _ _) hMax) hDisj hj
      have hMem0A : ∀ j < nWords, stA.mem (buf + j) = st0.mem (buf + j) := fun j hj => call_buf_eq hPr0A hDisj hMax hj
      refine ⟨hhp.trans hAhp, hBk, call_pres_mono2 hPr hMax,
        hRg, by rw [hDst, ← Nat.add_zero (st0.fp + frameOff), ← hAfp]; exact hR0,
        fun j hj => by rw [hMemC1 j hj]; exact hFC j hj,
        fun i hi1 hi2 => by rw [memBit, hMemC1 _ (div_lt_nw hi2 (Nat.le_refl _))]; exact hZC i hi1 hi2,
        bufSliceEq_agree hSlC fun k hk => hMemC1 _ (div_lt_nw_mid hk hPosLe),
        fun k hk => by
          have hDiv : k / w < nWords := div_lt_nw_add hk hPosLe
          rw [memBit, hMemC1 _ hDiv]; change memBit w memC buf k = _
          rw [hOldC k hk, memBit, hMem0A _ hDiv]; rfl⟩

private theorem flatMap_encode_uint8_length (bs : List UInt8) :
    (bs.flatMap BitCodec.encode).length = 8 * bs.length :=
  encode_fixedBytes_length rfl

private theorem flatMap_encode_uint8_take_succ {bs : List UInt8} {i : Nat} (hi : i < bs.length) :
    ((bs.take (i + 1)).flatMap BitCodec.encode) =
      (bs.take i).flatMap BitCodec.encode ++ BitCodec.encode bs[i] := by
  rw [List.take_add_one, List.getElem?_eq_getElem hi, Option.toList_some, List.flatMap_append]
  simp

private inductive EncFBInv (w maxR valReg posReg scratch lo hp buf pos0 nWords len : Nat)
    (bs : List UInt8) (st0 st : VMState) : Prop where
  | mk :
    st.fp = st0.fp → st.hp = st0.hp → st.callStack = st0.callStack → st.bank0 = st0.bank0 →
    st.reg scratch ≤ len → st.reg (scratch + 1) = len → st.reg (scratch + 2) = 1 → st.reg (scratch + 3) = 8 →
    st.reg posReg = pos0 + 8 * st.reg scratch →
    PresOutside2 st0.mem st.mem st0.fp (st0.fp + maxR) buf (buf + nWords) →
    (∀ r < scratch, r ≠ posReg → st.reg r = st0.reg r) →
    BufFits w st.mem buf nWords → BufZeroTail w st.mem buf (pos0 + 8 * st.reg scratch) nWords →
    BufSliceEq w st.mem buf pos0 ((bs.take (st.reg scratch)).flatMap BitCodec.encode) →
    (∀ k < pos0, memBit w st.mem buf k = memBit w st0.mem buf k) →
    EncFBInv w maxR valReg posReg scratch lo hp buf pos0 nWords len bs st0 st

private theorem EncFBInv.iff_mk_pc {w maxR valReg posReg scratch lo hp buf pos0 nWords len pc' s' : Nat}
    {bs : List UInt8} {st0 st : VMState} :
    EncFBInv w maxR valReg posReg scratch lo hp buf pos0 nWords len bs st0 { st with pc := pc', steps := s' } ↔
      EncFBInv w maxR valReg posReg scratch lo hp buf pos0 nWords len bs st0 st :=
  ⟨fun h => by rcases h with ⟨a,b,c,d,e,f,g,i,j,k,l,m,n,o,p⟩; exact ⟨a,b,c,d,e,f,g,i,j,k,l,m,n,o,p⟩,
   fun h => by rcases h with ⟨a,b,c,d,e,f,g,i,j,k,l,m,n,o,p⟩; exact ⟨a,b,c,d,e,f,g,i,j,k,l,m,n,o,p⟩⟩

private inductive EncFBPost (w maxR scratch posReg buf pos0 nWords len : Nat)
    (bs : List UInt8) (st0 st1 : VMState) : Prop where
  | mk :
    st1.hp = st0.hp → st1.bank0 = st0.bank0 →
    PresOutside2 st0.mem st1.mem st0.fp (st0.fp + maxR) buf (buf + nWords) →
    (∀ r < scratch, r ≠ posReg → st1.reg r = st0.reg r) →
    st1.reg posReg = pos0 + 8 * len → BufFits w st1.mem buf nWords →
    BufZeroTail w st1.mem buf (pos0 + 8 * len) nWords →
    BufSliceEq w st1.mem buf pos0 (bs.flatMap BitCodec.encode) →
    (∀ k < pos0, memBit w st1.mem buf k = memBit w st0.mem buf k) →
    EncFBPost w maxR scratch posReg buf pos0 nWords len bs st0 st1

private theorem EncFBPost.of_mk_pc {w maxR scratch posReg buf pos0 nWords len pc' s' : Nat}
    {bs : List UInt8} {st0 st1 : VMState} (h : EncFBPost w maxR scratch posReg buf pos0 nWords len bs st0 st1) :
    EncFBPost w maxR scratch posReg buf pos0 nWords len bs st0 { st1 with pc := pc', steps := s' } := by
  rcases h with ⟨a,b,c,d,e,f,g,i,j⟩; exact ⟨a,b,c,d,e,f,g,i,j⟩

private theorem exec_encFixedBytesLoop {w fba csc : Nat} {prog : VMProg} {rt : WireRTIds}
    {fnId basePC maxR valReg bufReg posReg scratch lo hp buf pos0 nWords len : Nat}
    {bs : List UInt8} {st0 : VMState}
    (hLoad : prog[rt.encFixedBitsId]? = some (compileFunc (rtEncFixedBitsBody w))) (hw : 64 ≤ w)
    (hC : CodeAt prog fnId basePC (compileStmt basePC (.whileLt scratch (scratch + 1) (.bin .add (scratch + 4) valReg scratch ;; .load (scratch + 4) (scratch + 4) 2 ;; call4Ret1 rt.encFixedBitsId (scratch + 5) (scratch + 4) (scratch + 3) bufReg posReg posReg ;; .bin .add scratch scratch (scratch + 2)))))
    (hFn : st0.curFn = fnId) (hPC : st0.pc = basePC)
    (hv : valReg < scratch) (hb : bufReg < scratch) (hp' : posReg < scratch)
    (hvne : valReg ≠ posReg) (hbne : bufReg ≠ posReg)
    (hMax : scratch + 5 + rtMaxRegs ≤ maxR) (hFr : Fits w (fba + st0.fp + maxR))
    (hCS : 3 * (st0.callStack.length + 1) ≤ csc)
    (hHpFit : Fits w (fba + hp)) (hHpFp : hp ≤ st0.fp ∨ st0.fp + maxR ≤ lo) (hHpBuf : hp ≤ buf ∨ buf + nWords ≤ lo)
    (hBufFit : Fits w (fba + (buf + nWords))) (hDisj : buf + nWords ≤ st0.fp ∨ st0.fp + maxR ≤ buf)
    (hLen : bs.length = len)
    (hV : st0.reg scratch = 0 ∧ st0.reg (scratch + 1) = len ∧ st0.reg (scratch + 2) = 1 ∧ st0.reg (scratch + 3) = 8 ∧ st0.reg bufReg = buf ∧ st0.reg posReg = pos0)
    (hRepr : ReprFVal w st0.mem lo hp (st0.reg valReg) (.bytes bs))
    (hPosF : Fits w (pos0 + 8 * len)) (hPosLe : pos0 + 8 * len ≤ nWords * w)
    (hFits : BufFits w st0.mem buf nWords) (hZero : BufZeroTail w st0.mem buf pos0 nWords) :
    ExecAt w fba csc prog fnId basePC
      (.whileLt scratch (scratch + 1) (.bin .add (scratch + 4) valReg scratch ;; .load (scratch + 4) (scratch + 4) 2 ;; call4Ret1 rt.encFixedBitsId (scratch + 5) (scratch + 4) (scratch + 3) bufReg posReg posReg ;; .bin .add scratch scratch (scratch + 2)))
      st0 (139 * len + 2) 0 (EncFBPost w maxR scratch posReg buf pos0 nWords len bs st0) := by
  obtain ⟨hLo, hHi, _, _, _, hData⟩ := ReprFVal.bytes_iff.mp hRepr
  have hHiLen : st0.reg valReg + 2 + len ≤ hp := by rwa [← hLen]
  set ptr := st0.reg valReg
  have hCS0 : 3 * st0.callStack.length ≤ csc := cs_le hCS
  have hInv0 : EncFBInv w maxR valReg posReg scratch lo hp buf pos0 nWords len bs st0 st0 :=
    ⟨rfl, rfl, rfl, rfl, by rw [hV.1]; exact Nat.zero_le _, hV.2.1, hV.2.2.1, hV.2.2.2.1,
     by rw [hV.2.2.2.2.2, hV.1]; simp, presOutside2_refl _ _ _ _ _, fun _ _ _ => rfl, hFits,
     by rw [hV.1]; simpa using hZero, by rw [hV.1]; exact bufSliceEq_nil _ _ _ _, fun _ _ => rfl⟩
  refine exec_weaken (s_whileLt_b (EncFBInv w maxR valReg posReg scratch lo hp buf pos0 nWords len bs st0)
    (fun st => len - st.reg scratch) (fun st => 139 * (len - st.reg scratch) + 2) (fun _ => 0)
    (fun _ => EncFBPost w maxR scratch posReg buf pos0 nWords len bs st0)
    (fun _ _ _ => EncFBInv.iff_mk_pc) (fun _ _ _ => rfl) (fun _ _ _ => rfl) (fun _ _ _ => rfl)
    (fun _ _ _ _ => Iff.rfl) (fun _ _ _ _ h => h.of_mk_pc) hC
    (fun st hI => by rcases hI with ⟨hfp, _, hcs, _⟩; exact ⟨by rw [hfp]; exact fit_fp hFr, by rw [hcs]; exact hCS0,
      by rw [hfp]; exact fit_reg hFr (sc_le0 hMax), by rw [hfp]; exact fit_reg hFr (sc_le hMax)⟩)
    (fun st hI hge => by
      rcases hI with ⟨_, hhp, _, hBk, hle, hSc1, _, _, hP, hPr, hRg, hF, hZ, hSl, hOld⟩
      have heq : st.reg scratch = len := Nat.le_antisymm hle (by rw [← hSc1]; exact Nat.not_lt.mp hge)
      rw [heq] at hP hZ hSl; rw [← hLen, List.take_length] at hSl
      exact ⟨by rw [heq, Nat.sub_self], hhp, hBk, hPr, hRg, hP, hF, hZ, hSl, hOld⟩)
    (fun st hI hlt => by
      rcases hI with ⟨hfp, hhp, hcs, hBk, _, hSc1, hSc2, hSc3, hP, hPr, hRg, hF, hZ, hSl, hOld⟩
      set i := st.reg scratch; set p := pos0 + 8 * i
      have hilt : i < len := by rwa [hSc1] at hlt
      have hbi : i < bs.length := by rwa [hLen]
      refine ⟨137, 0, fun stB hB hCB => ?_⟩
      have hfpB : stB.fp = st0.fp := hB.fp.trans hfp
      have hValCur : st.reg valReg = ptr := hRg valReg hv hvne
      refine s_bin (maxR := maxR) (k2 := 136) (h2 := 0) hCB hB.fn rfl (by rw [hfpB]; exact hFr) (by rw [hB.cs, hcs]; exact hCS0)
        (sc_lt hMax) (r_lt hMax hv) (sc_lt0 hMax)
        (by rw [RAMBinOp.eval, hB.reg valReg, hB.reg scratch, hValCur]; exact Nat.lt_of_lt_of_le (efbl_ptr_lt hilt hHiLen) (Nat.le_trans (Nat.le_add_left hp fba) (Nat.le_of_lt hHpFit)))
        fun a1 ha1 hFr1 hCS1 hC1 => ?_
      have ha14 : a1.reg (scratch + 4) = ptr + i := by rw [ha1.regSelf, RAMBinOp.eval, hB.reg valReg, hB.reg scratch, hValCur]
      refine s_load (maxR := maxR) (k2 := 135) (h2 := 0) hC1 ha1.fn ha1.pc hFr1 hCS1 (sc_lt hMax) (sc_lt hMax)
        (by rw [ha14, efbl_ptr_add2]; exact fit_fba_lt (efbl_ptr2_lt hilt hHiLen) hHpFit) fun a2 ha2 hFr2 _ hC2 => ?_
      have hfa2 : a2.fp = st0.fp := by rw [ha2.fp, ha1.fp, hfpB]
      have hPr1 : PresOutside2 st.mem a1.mem st0.fp (st0.fp + maxR) 0 0 := by rw [← hfpB, ← hB.mem]; exact ha1.pres (sc_lt hMax)
      have hPr12 : PresOutside2 st.mem a2.mem st0.fp (st0.fp + maxR) 0 0 :=
        presOutside2_trans hPr1 (by rw [← hfpB, ← ha1.fp]; exact ha2.pres (sc_lt hMax))
      have hPrA2 : PresOutside2 st0.mem a2.mem st0.fp (st0.fp + maxR) buf (buf + nWords) :=
        presOutside2_trans hPr (presOutside2_empty_right hPr12)
      have ha24 : a2.reg (scratch + 4) = bs[i].toNat := by
        rw [ha2.regSelf, ha14, efbl_ptr_add2]
        have hPrA1 : PresOutside2 st0.mem a1.mem st0.fp (st0.fp + maxR) buf (buf + nWords) :=
          presOutside2_trans hPr (presOutside2_empty_right hPr1)
        rw [pres_outside_range (a := ptr + 2 + i) hPrA1 hHpFp hHpBuf (Nat.le_trans hLo (Nat.le_trans (Nat.le_add_right ptr 2) (Nat.le_add_right _ i))) (efbl_ptr2_lt hilt hHiLen)]
        exact hData i hbi
      have ha2_ne : ∀ r, r ≠ scratch + 4 → a2.reg r = st.reg r := fun r hr => (ha2.regNe r hr).trans ((ha1.regNe r hr).trans (hB.reg r))
      have hBufEq2 : ∀ j < nWords, a2.mem (buf + j) = st.mem (buf + j) := fun j hj =>
        pres_buf_frame hPr12 (Nat.le_refl _) hDisj hj
      refine s_seq (maxR := maxR) (k1 := 15 * 8 + 14) (h1 := 0) (k2 := 1) (h2 := 0) hC2 hFr2 (by rw [ha2.cs, ha1.cs, hB.cs, hcs]; exact hCS0)
        (fun hCC => exec_call_encFixedBits (csc := csc) (val := bs[i].toNat) (nBits := 8) (buf := buf) (pos := p) (nWords := nWords)
          hLoad hw hCC ha2.fn ha2.pc hFr2 hMax (by rw [ha2.cs, ha1.cs, hB.cs, hcs]; exact hCS)
          add_lt_add add_lt_add (lt_add hb) (lt_add hp') hBufFit (by rw [hfa2]; exact hDisj)
          ha24 ((ha2_ne (scratch + 3) add_ne_add).trans hSc3)
          ((ha2_ne bufReg (r_ne_add hb)).trans ((hRg bufReg hb hbne).trans hV.2.2.2.2.1))
          ((ha2_ne posReg (r_ne_add hp')).trans hP)
          (fit_const hw (Nat.lt_trans bs[i].toNat_lt (by decide)))
          (Nat.lt_of_le_of_lt (efbl_pos8 hilt (Nat.le_refl _)) hPosF) (efbl_pos8 hilt hPosLe)
          (fun j hj => by rw [hBufEq2 j hj]; exact hF j hj)
          (fun k hk1 hk2 => by rw [memBit, hBufEq2 _ (div_lt_nw hk2 (Nat.le_refl _))]; exact hZ k hk1 hk2))
        fun a3 hA3 hFn3 hPC3 hfp3 hcs3 _ _ _ _ _ hFr3 hCS3 hC3 => ?_
      rcases hA3 with ⟨hhp3, hBk3, hPr3, hRg3, h3P, hF3, hZ3, hSl3, hOld3⟩
      have hfa3 : a3.fp = st0.fp := hfp3.trans hfa2
      have ha3sc : a3.reg scratch = i := (hRg3 scratch sc_lt_add (sc_ne_r hp')).trans (ha2_ne scratch sc_ne_add)
      have ha32 : a3.reg (scratch + 2) = 1 := (hRg3 (scratch + 2) add_lt_add (add_ne_r hp')).trans ((ha2_ne (scratch + 2) add_ne_add).trans hSc2)
      refine e_bin (maxR := maxR) hC3 hFn3 hPC3 hFr3 hCS3 (sc_lt0 hMax) (sc_lt0 hMax) (sc_lt hMax)
        (by rw [RAMBinOp.eval, ha3sc, ha32]; exact Nat.lt_of_le_of_lt (efbl_i_lt_hp hilt hHiLen) hHpFit) fun a4 ha4 => ?_
      have ha4Pr : PresOutside2 a3.mem a4.mem st0.fp (st0.fp + maxR) 0 0 := by rw [← hfa3]; exact ha4.pres (sc_lt0 hMax)
      have ha4sc : a4.reg scratch = i + 1 := by rw [ha4.regSelf, RAMBinOp.eval, ha3sc, ha32]
      have hBufEq4 : ∀ j < nWords, a4.mem (buf + j) = a3.mem (buf + j) := fun j hj => pres_buf_frame ha4Pr (Nat.le_refl _) hDisj hj
      have hSl3' : BufSliceEq w a3.mem buf pos0 ((bs.take (i + 1)).flatMap BitCodec.encode) := by
        rw [flatMap_encode_uint8_take_succ hbi]
        have hPreLen : ((bs.take i).flatMap BitCodec.encode).length = 8 * i := by
          rw [flatMap_encode_uint8_length, List.length_take, Nat.min_eq_left (Nat.le_of_lt hbi)]
        refine bufSliceEq_append (fun k hk => ?_) (by rw [hPreLen, bitCodec_encode_uint8_eq]; exact hSl3)
        have hkp : k < 8 * i := by rwa [hPreLen] at hk
        rw [hOld3 (pos0 + k) (Nat.add_lt_add_left hkp pos0), memBit, hBufEq2 _ (div_lt_nw_mid (Nat.lt_of_lt_of_le hkp (Nat.mul_le_mul_left 8 (Nat.le_of_lt hilt))) hPosLe)]
        exact hSl k hk
      refine ⟨⟨by rw [ha4.fp, hfa3], by rw [ha4.hp, hhp3, ha2.hp, ha1.hp, hB.hp, hhp], by rw [ha4.cs, hcs3, ha2.cs, ha1.cs, hB.cs, hcs],
        by rw [ha4.bank0, hBk3, ha2.bank0, ha1.bank0, hB.bank0, hBk],
        by rw [ha4sc]; exact hilt,
        by rw [ha4.regNe (scratch + 1) add_ne_sc, hRg3 (scratch + 1) add_lt_add (add_ne_r hp'), ha2_ne (scratch + 1) add_ne_add, hSc1],
        by rw [ha4.regNe (scratch + 2) add_ne_sc, ha32],
        by rw [ha4.regNe (scratch + 3) add_ne_sc, hRg3 (scratch + 3) add_lt_add (add_ne_r hp'), ha2_ne (scratch + 3) add_ne_add, hSc3],
        by rw [ha4.regNe posReg (r_ne_sc hp'), h3P, ha4sc]; exact efbl_pos_succ.symm,
        presOutside2_trans hPrA2 <| presOutside2_trans (by rw [← hfa2]; exact hPr3) (presOutside2_empty_right ha4Pr),
        fun r hr hne => by
          rw [ha4.regNe r (r_ne_sc hr), hRg3 r (lt_add hr) hne, ha2_ne r (r_ne_add hr)]; exact hRg r hr hne,
        fun j hj => by rw [hBufEq4 j hj]; exact hF3 j hj,
        by rw [ha4sc, efbl_pos_succ]
           exact fun k hk1 hk2 => by rw [memBit, hBufEq4 _ (div_lt_nw hk2 (Nat.le_refl _))]; exact hZ3 k hk1 hk2,
        by rw [ha4sc]
           exact bufSliceEq_agree hSl3' fun k hk => hBufEq4 _ (div_lt_nw (efbl_k_lt (by rw [flatMap_encode_uint8_length, List.length_take, hLen] at hk; exact hk) hPosLe) (Nat.le_refl _)),
        fun k hk => by
          have hDiv : k / w < nWords := div_lt_nw_add hk hPosLe
          rw [memBit, hBufEq4 _ hDiv]; change memBit w a3.mem buf k = _
          rw [hOld3 k (Nat.lt_of_lt_of_le hk (Nat.le_add_right pos0 _)), memBit, hBufEq2 _ hDiv]; exact hOld k hk⟩,
        by rw [ha4sc]; exact efbl_sub_lt hilt,
        by rw [ha4sc]; exact efbl_step hilt,
        Nat.le_refl _, fun _ hp => hp⟩)
    hInv0 hFn hPC) (by rw [hV.1, Nat.sub_zero]) (Nat.le_refl _) (fun _ h => h)

private theorem encStepBaseBranches_getElem? {bs : List WireSchema} {t : Nat} {s : WireSchema}
    (h : bs[t]? = some s) :
    encStepBase s ≤ encStepBaseBranches bs ∧ encStepPerBit s ≤ encStepPerBitBranches bs ∧
    1 + encScratchRegs s ≤ encScratchRegsBranches bs := by
  induction bs generalizing t with
  | nil => simp at h
  | cons x xs ih =>
      cases t with
      | zero =>
          simp only [List.getElem?_cons_zero, Option.some.injEq] at h; subst h
          exact ⟨Nat.le_max_left _ _, Nat.le_max_left _ _, Nat.le_max_left _ _⟩
      | succ t' =>
          simp only [List.getElem?_cons_succ] at h; obtain ⟨h1, h2, h3⟩ := ih h
          exact ⟨Nat.le_trans h1 (Nat.le_max_right _ _), Nat.le_trans h2 (Nat.le_max_right _ _),
            Nat.le_trans h3 (Nat.le_max_right _ _)⟩

private theorem fitsWList_getElem? {w : Nat} {bs : List WireSchema} {t : Nat} {s : WireSchema}
    (hFL : WireSchema.fitsWList w bs) (h : bs[t]? = some s) : s.fitsW w := by
  induction bs generalizing t with
  | nil => simp at h
  | cons x xs ih =>
      cases t with
      | zero => simp only [List.getElem?_cons_zero, Option.some.injEq] at h; subst h; exact hFL.1
      | succ t' => simp only [List.getElem?_cons_succ] at h; exact ih hFL.2 h

private inductive EncListInv (w maxR posReg scratch lo hp buf pos0 nWords : Nat)
    (elem : WireSchema) (bits : List Bool) (st0 st : VMState) : Prop where
  | mk (ys : List FVal) (pre brem : List Bool) :
    st.fp = st0.fp → st.hp = st0.hp → st.callStack = st0.callStack → st.bank0 = st0.bank0 →
    st.reg (scratch + 1) = 0 →
    PresOutside2 st0.mem st.mem st0.fp (st0.fp + maxR) buf (buf + nWords) →
    (∀ r < scratch, r ≠ posReg → st.reg r = st0.reg r) →
    BufFits w st.mem buf nWords →
    (∀ k < pos0, memBit w st.mem buf k = memBit w st0.mem buf k) →
    ReprFVal w st.mem lo hp (st.reg scratch) (.list ys) →
    encodeListAux (encode elem) ys = some brem →
    bits = pre ++ brem → st.reg posReg = pos0 + pre.length →
    BufZeroTail w st.mem buf (pos0 + pre.length) nWords →
    BufSliceEq w st.mem buf pos0 pre →
    EncListInv w maxR posReg scratch lo hp buf pos0 nWords elem bits st0 st

private theorem EncListInv.iff_mk_pc {w maxR posReg scratch lo hp buf pos0 nWords pc' s' : Nat}
    {elem : WireSchema} {bits : List Bool} {st0 st : VMState} :
    EncListInv w maxR posReg scratch lo hp buf pos0 nWords elem bits st0 { st with pc := pc', steps := s' } ↔
      EncListInv w maxR posReg scratch lo hp buf pos0 nWords elem bits st0 st :=
  ⟨fun h => by rcases h with ⟨ys,pre,brem,a,b,c,d,e,f,g,i,j,k,l,m,n,o,p⟩; exact ⟨ys,pre,brem,a,b,c,d,e,f,g,i,j,k,l,m,n,o,p⟩,
   fun h => by rcases h with ⟨ys,pre,brem,a,b,c,d,e,f,g,i,j,k,l,m,n,o,p⟩; exact ⟨ys,pre,brem,a,b,c,d,e,f,g,i,j,k,l,m,n,o,p⟩⟩

private inductive EncListPost (w maxR scratch posReg buf pos0 nWords : Nat)
    (bits : List Bool) (st0 st1 : VMState) : Prop where
  | mk :
    st1.hp = st0.hp → st1.bank0 = st0.bank0 →
    PresOutside2 st0.mem st1.mem st0.fp (st0.fp + maxR) buf (buf + nWords) →
    (∀ r < scratch, r ≠ posReg → st1.reg r = st0.reg r) →
    st1.reg (scratch + 1) = 0 → st1.reg posReg = pos0 + (bits.length - 1) →
    BufFits w st1.mem buf nWords → BufZeroTail w st1.mem buf (pos0 + (bits.length - 1)) nWords →
    BufSliceEq w st1.mem buf pos0 bits.dropLast → bits.getLast? = some false → 1 ≤ bits.length →
    (∀ k < pos0, memBit w st1.mem buf k = memBit w st0.mem buf k) →
    EncListPost w maxR scratch posReg buf pos0 nWords bits st0 st1

private theorem EncListPost.of_mk_pc {w maxR scratch posReg buf pos0 nWords pc' s' : Nat}
    {bits : List Bool} {st0 st1 : VMState} (h : EncListPost w maxR scratch posReg buf pos0 nWords bits st0 st1) :
    EncListPost w maxR scratch posReg buf pos0 nWords bits st0 { st1 with pc := pc', steps := s' } := by
  rcases h with ⟨a,b,c,d,e,f,g,i,j,k,l,m⟩; exact ⟨a,b,c,d,e,f,g,i,j,k,l,m⟩

private theorem exec_encListLoop {w fba csc : Nat} {prog : VMProg} {rt : WireRTIds}
    {fnId basePC maxR bufReg posReg scratch lo hp buf pos0 nWords : Nat}
    {elem : WireSchema} {xs : List FVal} {bits : List Bool} {st0 : VMState}
    (hLoadW : prog[rt.writeBitId]? = some (compileFunc (rtWriteBitBody w))) (hw : 64 ≤ w)
    (hElem : ∀ {basePC' pos' : Nat} {x : FVal} {bx : List Bool} {st : VMState},
      CodeAt prog fnId basePC' (compileStmt basePC' (compileEncSchema rt elem (scratch + 2) bufReg posReg (scratch + 3))) →
      st.curFn = fnId → st.pc = basePC' →
      Fits w (fba + st.fp + maxR) → 3 * (st.callStack.length + 1) ≤ csc →
      (hp ≤ st.fp ∨ st.fp + maxR ≤ lo) → (buf + nWords ≤ st.fp ∨ st.fp + maxR ≤ buf) →
      st.reg bufReg = buf → st.reg posReg = pos' →
      ReprFVal w st.mem lo hp (st.reg (scratch + 2)) x → encode elem x = some bx →
      Fits w (pos' + bx.length) → pos' + bx.length ≤ nWords * w →
      BufFits w st.mem buf nWords → BufZeroTail w st.mem buf pos' nWords →
      ExecAt w fba csc prog fnId basePC' (compileEncSchema rt elem (scratch + 2) bufReg posReg (scratch + 3)) st
        (encStepBase elem + encStepPerBit elem * bx.length) 0
        (EncPost w maxR (scratch + 3) posReg buf pos' nWords bx st))
    (hC : CodeAt prog fnId basePC (compileStmt basePC (.whileNeq scratch (scratch + 1) (.const (scratch + 2) 1 ;; call3Ret1 rt.writeBitId (scratch + 3) bufReg posReg (scratch + 2) posReg ;; .load (scratch + 2) scratch 1 ;; compileEncSchema rt elem (scratch + 2) bufReg posReg (scratch + 3) ;; .load scratch scratch 2))))
    (hFn : st0.curFn = fnId) (hPC : st0.pc = basePC)
    (hb : bufReg < scratch) (hp' : posReg < scratch) (hbne : bufReg ≠ posReg)
    (hMax : scratch + 3 + encScratchRegs elem + rtMaxRegs ≤ maxR) (hFr : Fits w (fba + st0.fp + maxR))
    (hCS : 3 * (st0.callStack.length + 1) ≤ csc)
    (hLo1 : 1 ≤ lo) (hHpFit : Fits w (fba + hp)) (hHpFp : hp ≤ st0.fp ∨ st0.fp + maxR ≤ lo) (hHpBuf : hp ≤ buf ∨ buf + nWords ≤ lo)
    (hBufFit : Fits w (fba + (buf + nWords))) (hDisj : buf + nWords ≤ st0.fp ∨ st0.fp + maxR ≤ buf)
    (hV : st0.reg (scratch + 1) = 0 ∧ st0.reg bufReg = buf ∧ st0.reg posReg = pos0)
    (hRepr : ReprFVal w st0.mem lo hp (st0.reg scratch) (.list xs))
    (hEnc : encodeListAux (encode elem) xs = some bits)
    (hPosF : Fits w (pos0 + bits.length)) (hPosLe : pos0 + bits.length ≤ nWords * w)
    (hFits : BufFits w st0.mem buf nWords) (hZero : BufZeroTail w st0.mem buf pos0 nWords) :
    ExecAt w fba csc prog fnId basePC
      (.whileNeq scratch (scratch + 1) (.const (scratch + 2) 1 ;; call3Ret1 rt.writeBitId (scratch + 3) bufReg posReg (scratch + 2) posReg ;; .load (scratch + 2) scratch 1 ;; compileEncSchema rt elem (scratch + 2) bufReg posReg (scratch + 3) ;; .load scratch scratch 2))
      st0 (encStepPerBit (.list elem) * (bits.length - 1) + 1) 0
      (EncListPost w maxR scratch posReg buf pos0 nWords bits st0) := by
  have hCS0 : 3 * st0.callStack.length ≤ csc := cs_le hCS
  have hMax0 : scratch + (3 + encScratchRegs elem) + rtMaxRegs ≤ maxR := by rw [← Nat.add_assoc]; exact hMax
  have hListProps : ∀ (ys : List FVal) (bs : List Bool), encodeListAux (encode elem) ys = some bs →
      1 ≤ bs.length ∧ bs.getLast? = some false := by
    intro ys; induction ys with
    | nil => intro bs h; simp only [encodeListAux, Option.some.injEq] at h; subst h; simp
    | cons y ys ih =>
        intro bs h; simp only [encodeListAux] at h
        cases hx : encode elem y with
        | none => rw [hx] at h; simp at h
        | some bx =>
            rw [hx] at h; cases htl : encodeListAux (encode elem) ys with
            | none => rw [htl] at h; simp at h
            | some btl =>
                rw [htl] at h; simp only [Option.map_some, Option.some.injEq] at h; subst h
                obtain ⟨h1, h2⟩ := ih btl htl
                have hne : btl ≠ [] := by intro he; rw [he] at h1; simp at h1
                refine ⟨by simp, ?_⟩
                rw [List.getLast?_append_of_ne_nil _ hne]
                exact h2
  obtain ⟨hBitsPos, hBitsLast⟩ := hListProps xs bits hEnc
  have hInv0 : EncListInv w maxR posReg scratch lo hp buf pos0 nWords elem bits st0 st0 :=
    ⟨xs, [], bits, rfl, rfl, rfl, rfl, hV.1, presOutside2_refl _ _ _ _ _, fun _ _ _ => rfl, hFits,
     fun _ _ => rfl, hRepr, hEnc, rfl, by rw [hV.2.2]; simp, by simpa using hZero, bufSliceEq_nil _ _ _ _⟩
  let stepF : VMState → Nat := fun st => encStepPerBit (.list elem) * ((pos0 + bits.length - 1) - st.reg posReg) + 1
  refine exec_weaken (s_whileNeq_b (EncListInv w maxR posReg scratch lo hp buf pos0 nWords elem bits st0)
    (fun st => (pos0 + bits.length) - st.reg posReg) stepF (fun _ => 0)
    (fun _ => EncListPost w maxR scratch posReg buf pos0 nWords bits st0)
    (fun _ _ _ => EncListInv.iff_mk_pc) (fun _ _ _ => rfl) (fun _ _ _ => rfl) (fun _ _ _ => rfl)
    (fun _ _ _ _ => Iff.rfl) (fun _ _ _ _ h => h.of_mk_pc) hC
    (fun st hI => by rcases hI with ⟨_, _, _, hfp, _, hcs, _⟩; exact ⟨by rw [hfp]; exact fit_fp hFr, by rw [hcs]; exact hCS0,
      by rw [hfp]; exact fit_reg hFr (sc_le0 hMax0), by rw [hfp]; exact fit_reg hFr (sc_le hMax0)⟩)
    (fun st hI heq => by
      rcases hI with ⟨ys, pre, brem, _, hhp, _, hBk, hSc1, hPr, hRg, hF, hOld, hR, hE, hEqB, hP, hZ, hSl⟩
      have h0 : st.reg scratch = 0 := heq.trans hSc1
      have hNil : ys = [] := by
        have := (ReprFVal.ptr_eq_zero_iff hR hLo1).mp h0; injection this
      subst hNil; simp only [encodeListAux, Option.some.injEq] at hE; subst hE
      have hLenB : bits.length = pre.length + 1 := by rw [hEqB]; simp
      have hSub1 : bits.length - 1 = pre.length := by rw [hLenB, Nat.add_sub_cancel]
      have hDropL : bits.dropLast = pre := by rw [hEqB]; exact List.dropLast_concat
      refine ⟨by dsimp only [stepF]; exact Nat.le_add_left 1 _, hhp, hBk, hPr, hRg, hSc1, by rwa [hSub1], hF,
        by rwa [hSub1], by rwa [hDropL], hBitsLast, hBitsPos, hOld⟩)
    (fun st hI hne => by
      rcases hI with ⟨ys, pre, brem, hfp, hhp, hcs, hBk, hSc1, hPr, hRg, hF, hOld, hR, hE, hEqB, hP, hZ, hSl⟩
      have hNe0 : st.reg scratch ≠ 0 := by rwa [hSc1] at hne
      cases ys with
      | nil => exact absurd ((ReprFVal.ptr_eq_zero_iff hR hLo1).mpr rfl) hNe0
      | cons x ys' =>
          simp only [encodeListAux] at hE
          cases hEx : encode elem x with
          | none => rw [hEx] at hE; simp at hE
          | some bx =>
              rw [hEx] at hE
              cases hEtl : encodeListAux (encode elem) ys' with
              | none => rw [hEtl] at hE; simp at hE
              | some btl =>
                  rw [hEtl] at hE; simp only [Option.map_some, Option.some.injEq] at hE; subst hE
                  obtain ⟨hBtlPos, _⟩ := hListProps ys' btl hEtl
                  obtain ⟨hLoC, hHiC, _, hHeadR, hTailR⟩ := ReprFVal.cons_iff.mp hR
                  have hLenB : bits.length = pre.length + 1 + bx.length + btl.length := by
                    rw [hEqB, List.length_append, List.length_append, List.length_cons, Nat.add_comm bx.length 1, ← Nat.add_assoc, ← Nat.add_assoc]
                  have hPosF' : Fits w (pos0 + (pre.length + 1 + bx.length + btl.length)) := by rwa [← hLenB]
                  have hPosLe' : pos0 + (pre.length + 1 + bx.length + btl.length) ≤ nWords * w := by rwa [← hLenB]
                  set p := pos0 + pre.length
                  refine ⟨25 + encStepBase elem + encStepPerBit elem * bx.length, 0, fun stB hB hCB => ?_⟩
                  have hfpB : stB.fp = st0.fp := hB.fp.trans hfp
                  refine exec_weaken (s_const (maxR := maxR) (k2 := 24 + encStepBase elem + encStepPerBit elem * bx.length) (h2 := 0)
                    hCB hB.fn rfl (by rw [hfpB]; exact hFr) (by rw [hB.cs, hcs]; exact hCS0) (sc_lt hMax0) (fit15 hw 1)
                    fun a1 ha1 hFr1 _ hC1 => ?_) add1_l2 (Nat.le_refl _) (fun _ h => h)
                  have hfa1 : a1.fp = st0.fp := ha1.fp.trans hfpB
                  have hPr1 : PresOutside2 st.mem a1.mem st0.fp (st0.fp + maxR) 0 0 := by rw [← hfpB, ← hB.mem]; exact ha1.pres (sc_lt hMax0)
                  have hBufEq1 : ∀ j < nWords, a1.mem (buf + j) = st.mem (buf + j) := fun j hj =>
                    pres_buf_frame hPr1 (Nat.le_refl _) hDisj hj
                  have ha1_r : ∀ r, r ≠ scratch + 2 → a1.reg r = st.reg r := fun r hr => (ha1.regNe r hr).trans (hB.reg r)
                  refine exec_weaken (s_seq (maxR := maxR) (k1 := 22) (h1 := 0) (k2 := 2 + encStepBase elem + encStepPerBit elem * bx.length) (h2 := 0)
                    hC1 hFr1 (by rw [ha1.cs, hB.cs, hcs]; exact hCS0)
                    (fun hCW => exec_call_writeBit (buf := buf) (pos := p) (bitVal := 1) (nWords := nWords)
                      hLoadW hw hCW ha1.fn ha1.pc hFr1 (sc_max_shift hMax0) (by rw [ha1.cs, hB.cs, hcs]; exact hCS)
                      (lt_add hb) (lt_add hp') add_lt_add hBufFit (by rw [hfa1]; exact hDisj)
                      ((ha1_r bufReg (r_ne_add hb)).trans ((hRg bufReg hb hbne).trans hV.2.1))
                      ((ha1_r posReg (r_ne_add hp')).trans hP) ha1.regSelf (Nat.le_refl _)
                      (ell_p_lt hBtlPos hPosLe') (Nat.lt_of_le_of_lt (ell_p1_le (Nat.le_refl _)) hPosF')
                      (fun j hj => by rw [hBufEq1 j hj]; exact hF j hj)
                      (fun k hk1 hk2 => by rw [memBit, hBufEq1 _ (div_lt_nw hk2 (Nat.le_refl _))]; exact hZ k hk1 hk2))
                    fun a2 hA2 hFn2 hPC2 hfp2 hcs2 _ _ _ _ _ hFr2 hCS2 hC2 => ?_) add_l2 (Nat.le_refl _) (fun _ h => h)
                  rcases hA2 with ⟨hhp2, hBk2, hPr2, hRg2, h2P, hF2, hBit2, hZ2, hOld2⟩
                  have hfa2 : a2.fp = st0.fp := hfp2.trans hfa1
                  have hPr02 : PresOutside2 st.mem a2.mem st0.fp (st0.fp + maxR) buf (buf + nWords) :=
                    presOutside2_trans (presOutside2_empty_right hPr1) (by rw [← hfa1]; exact hPr2)
                  have ha2sc : a2.reg scratch = st.reg scratch := (hRg2 scratch sc_lt_add (sc_ne_r hp')).trans (ha1_r scratch sc_ne_add)
                  refine exec_weaken (s_load (maxR := maxR) (k2 := 1 + encStepBase elem + encStepPerBit elem * bx.length) (h2 := 0)
                    hC2 hFn2 hPC2 hFr2 hCS2 (sc_lt hMax0) (sc_lt0 hMax0)
                    (by rw [ha2sc]; exact enc_hp_fit (by decide : 1 < 3) hHiC hHpFit) fun a3 ha3 hFr3 _ hC3 => ?_) add1_l2 (Nat.le_refl _) (fun _ h => h)
                  have hfa3 : a3.fp = st0.fp := ha3.fp.trans hfa2
                  have hPr03 : PresOutside2 st.mem a3.mem st0.fp (st0.fp + maxR) buf (buf + nWords) :=
                    presOutside2_trans hPr02 (presOutside2_empty_right (by rw [← hfa2]; exact ha3.pres (sc_lt hMax0)))
                  have hHead3 : ReprFVal w a3.mem lo hp (a3.reg (scratch + 2)) x := by
                    rw [ha3.regSelf, ha2sc, pres_outside_range (a := st.reg scratch + 1) hPr02 hHpFp hHpBuf (Nat.le_trans hLoC (Nat.le_succ _)) (Nat.lt_of_lt_of_le (Nat.add_lt_add_left (by decide : 1 < 3) _) hHiC)]
                    exact pres_repr_outside hHeadR hPr03 hHpFp hHpBuf
                  have hBufEq3 : ∀ j < nWords, a3.mem (buf + j) = a2.mem (buf + j) := fun j hj =>
                    pres_buf_frame (by rw [← hfa2]; exact ha3.pres (sc_lt hMax0)) (Nat.le_refl _) hDisj hj
                  refine exec_weaken (s_seq (maxR := maxR) (k1 := encStepBase elem + encStepPerBit elem * bx.length) (h1 := 0) (k2 := 1) (h2 := 0)
                    hC3 hFr3 (by rw [ha3.cs, hcs2, ha1.cs, hB.cs, hcs]; exact hCS0)
                    (fun hCE => hElem (pos' := p + 1) hCE ha3.fn ha3.pc hFr3 (by rw [ha3.cs, hcs2, ha1.cs, hB.cs, hcs]; exact hCS)
                      (by rw [hfa3]; exact hHpFp) (by rw [hfa3]; exact hDisj)
                      ((ha3.regNe bufReg (r_ne_add hb)).trans ((hRg2 bufReg (lt_add hb) hbne).trans ((ha1_r bufReg (r_ne_add hb)).trans ((hRg bufReg hb hbne).trans hV.2.1))))
                      ((ha3.regNe posReg (r_ne_add hp')).trans h2P) hHead3 hEx
                      (Nat.lt_of_le_of_lt (ell_p1bx_le (Nat.le_refl _)) hPosF') (ell_p1bx_le hPosLe')
                      (fun j hj => by rw [hBufEq3 j hj]; exact hF2 j hj)
                      (fun k hk1 hk2 => by rw [memBit, hBufEq3 _ (div_lt_nw hk2 (Nat.le_refl _))]; exact hZ2 k hk1 hk2))
                    fun a4 hA4 hFn4 hPC4 hfp4 hcs4 _ _ _ _ _ hFr4 hCS4 hC4 => ?_) (by rw [Nat.add_comm _ 1, ← Nat.add_assoc]) (Nat.le_refl _) (fun _ h => h)
                  rcases hA4 with ⟨hhp4, hBk4, hPr4, hRg4, h4P, hF4, hZ4, hSl4, hOld4⟩
                  have hfa4 : a4.fp = st0.fp := hfp4.trans hfa3
                  have hPr04 : PresOutside2 st.mem a4.mem st0.fp (st0.fp + maxR) buf (buf + nWords) :=
                    presOutside2_trans hPr03 (by rw [← hfa3]; exact hPr4)
                  have ha4sc : a4.reg scratch = st.reg scratch := (hRg4 scratch sc_lt_add (sc_ne_r hp')).trans ((ha3.regNe scratch sc_ne_add).trans ha2sc)
                  refine e_load (maxR := maxR) hC4 hFn4 hPC4 hFr4 hCS4 (sc_lt0 hMax0) (sc_lt0 hMax0)
                    (by rw [ha4sc]; exact enc_hp_fit (by decide : 2 < 3) hHiC hHpFit) fun a5 ha5 => ?_
                  have hPr05 : PresOutside2 st.mem a5.mem st0.fp (st0.fp + maxR) buf (buf + nWords) :=
                    presOutside2_trans hPr04 (presOutside2_empty_right (by rw [← hfa4]; exact ha5.pres (sc_lt0 hMax0)))
                  have hBufEq5 : ∀ j < nWords, a5.mem (buf + j) = a4.mem (buf + j) := fun j hj =>
                    pres_buf_frame (by rw [← hfa4]; exact ha5.pres (sc_lt0 hMax0)) (Nat.le_refl _) hDisj hj
                  have hSl5 : BufSliceEq w a5.mem buf pos0 (pre ++ (true :: bx)) := by
                    have hSl4' : BufSliceEq w a4.mem buf pos0 (pre ++ (true :: bx)) := by
                      refine bufSliceEq_append (fun k hk => ?_) (bufSliceEq_cons ?_ hSl4)
                      · have hkp : pos0 + k < p := Nat.add_lt_add_left hk pos0
                        have hDiv : (pos0 + k) / w < nWords := div_lt_nw (Nat.lt_trans hkp (ell_p_lt hBtlPos hPosLe')) (Nat.le_refl _)
                        rw [hOld4 (pos0 + k) (Nat.lt_succ_of_lt hkp), memBit, hBufEq3 _ hDiv]
                        change memBit w a2.mem buf (pos0 + k) = _
                        rw [hOld2 (pos0 + k) hkp, memBit, hBufEq1 _ hDiv]
                        exact hSl k hk
                      · rw [hOld4 p (Nat.lt_succ_self p), memBit, hBufEq3 _ (div_lt_nw (ell_p_lt hBtlPos hPosLe') (Nat.le_refl _))]
                        exact hBit2
                    exact bufSliceEq_agree hSl4' fun k hk => hBufEq5 _ (div_lt_nw (ell_k_lt (by simpa only [List.length_append, List.length_cons] using hk) hPosLe') (Nat.le_refl _))
                  have h5P : a5.reg posReg = pos0 + (pre ++ (true :: bx)).length := by
                    rw [ha5.regNe posReg (r_ne_sc hp'), h4P, List.length_append, List.length_cons]; exact ell_pos_eq
                  refine ⟨⟨ys', pre ++ (true :: bx), btl,
                    by rw [ha5.fp, hfa4], by rw [ha5.hp, hhp4, ha3.hp, hhp2, ha1.hp, hB.hp, hhp],
                    by rw [ha5.cs, hcs4, ha3.cs, hcs2, ha1.cs, hB.cs, hcs], by rw [ha5.bank0, hBk4, ha3.bank0, hBk2, ha1.bank0, hB.bank0, hBk],
                    by rw [ha5.regNe (scratch + 1) add_ne_sc, hRg4 (scratch + 1) add_lt_add (add_ne_r hp'), ha3.regNe (scratch + 1) add_ne_add, hRg2 (scratch + 1) add_lt_add (add_ne_r hp'), ha1_r (scratch + 1) add_ne_add]; exact hSc1,
                    presOutside2_trans hPr hPr05,
                    fun r hr hne => by
                      rw [ha5.regNe r (r_ne_sc hr), hRg4 r (lt_add hr) hne, ha3.regNe r (r_ne_add hr), hRg2 r (lt_add hr) hne, ha1_r r (r_ne_add hr)]; exact hRg r hr hne,
                    fun j hj => by rw [hBufEq5 j hj]; exact hF4 j hj,
                    fun k hk => by
                      have hDiv : k / w < nWords := div_lt_nw_add hk hPosLe
                      have hkp : k < p := Nat.lt_of_lt_of_le hk (Nat.le_add_right pos0 _)
                      rw [memBit, hBufEq5 _ hDiv]; change memBit w a4.mem buf k = _
                      rw [hOld4 k (Nat.lt_succ_of_lt hkp), memBit, hBufEq3 _ hDiv]; change memBit w a2.mem buf k = _
                      rw [hOld2 k hkp, memBit, hBufEq1 _ hDiv]; exact hOld k hk,
                    by rw [ha5.regSelf, ha4sc, pres_outside_range (a := st.reg scratch + 2) hPr04 hHpFp hHpBuf (Nat.le_trans hLoC (Nat.le_add_right _ 2)) (Nat.lt_of_lt_of_le (Nat.add_lt_add_left (by decide : 2 < 3) _) hHiC)]
                       exact pres_repr_outside hTailR hPr05 hHpFp hHpBuf,
                    hEtl, by rw [hEqB]; simp, h5P,
                    by rw [List.length_append, List.length_cons, ← ell_pos_eq]
                       exact fun k hk1 hk2 => by rw [memBit, hBufEq5 _ (div_lt_nw hk2 (Nat.le_refl _))]; exact hZ4 k hk1 hk2,
                    hSl5⟩,
                    by rw [h5P, hP, hLenB, List.length_append, List.length_cons]; exact ell_var_lt hBtlPos,
                    by dsimp only [stepF, encStepPerBit]; rw [h5P, hP, hLenB, List.length_append, List.length_cons]
                       exact ell_step (Nat.le_max_left _ _) (Nat.le_max_right _ _) hBtlPos,
                    Nat.le_refl _, fun _ hp => hp⟩)
    hInv0 hFn hPC) (by dsimp only [stepF]; rw [hV.2.2, ell_sub0 hBitsPos]) (Nat.le_refl _) (fun _ h => h)

private theorem exec_encBranches {w fba csc : Nat} {prog : VMProg} {rt : WireRTIds}
    {fnId maxR tagReg payReg bufReg posReg scratch lo hp buf nWords : Nat}
    (bs : List WireSchema)
    (hElem : ∀ x ∈ bs, ∀ {basePC' pos' : Nat} {v : FVal} {bx : List Bool} {st : VMState},
      CodeAt prog fnId basePC' (compileStmt basePC' (compileEncSchema rt x payReg bufReg posReg (scratch + 1))) →
      st.curFn = fnId → st.pc = basePC' →
      SchemaFitsW w x → Fits w (fba + st.fp + maxR) → 3 * (st.callStack.length + 1) ≤ csc →
      (hp ≤ st.fp ∨ st.fp + maxR ≤ lo) → (buf + nWords ≤ st.fp ∨ st.fp + maxR ≤ buf) →
      st.reg bufReg = buf → st.reg posReg = pos' →
      ReprFVal w st.mem lo hp (st.reg payReg) v → encode x v = some bx →
      Fits w (pos' + bx.length) → pos' + bx.length ≤ nWords * w →
      BufFits w st.mem buf nWords → BufZeroTail w st.mem buf pos' nWords →
      ExecAt w fba csc prog fnId basePC' (compileEncSchema rt x payReg bufReg posReg (scratch + 1)) st
        (encStepBase x + encStepPerBit x * bx.length) 0
        (EncPost w maxR (scratch + 1) posReg buf pos' nWords bx st)) :
    ∀ {idx t basePC pos0 : Nat} {s : WireSchema} {v : FVal} {bits : List Bool} {st0 : VMState},
      CodeAt prog fnId basePC (compileStmt basePC (compileEncBranches rt bs idx tagReg payReg bufReg posReg scratch)) →
      st0.curFn = fnId → st0.pc = basePC →
      Fits w (idx + bs.length) → WireSchema.fitsWList w bs → bs[t]? = some s →
      tagReg < scratch → payReg < scratch → bufReg < scratch → posReg < scratch →
      scratch + encScratchRegsBranches bs + rtMaxRegs ≤ maxR →
      Fits w (fba + st0.fp + maxR) → 3 * (st0.callStack.length + 1) ≤ csc →
      (hp ≤ st0.fp ∨ st0.fp + maxR ≤ lo) → (hp ≤ buf ∨ buf + nWords ≤ lo) →
      (buf + nWords ≤ st0.fp ∨ st0.fp + maxR ≤ buf) →
      st0.reg tagReg = idx + t → st0.reg bufReg = buf → st0.reg posReg = pos0 →
      ReprFVal w st0.mem lo hp (st0.reg payReg) v → encode s v = some bits →
      Fits w (pos0 + bits.length) → pos0 + bits.length ≤ nWords * w →
      BufFits w st0.mem buf nWords → BufZeroTail w st0.mem buf pos0 nWords →
      ExecAt w fba csc prog fnId basePC (compileEncBranches rt bs idx tagReg payReg bufReg posReg scratch) st0
        (3 * bs.length + encStepBaseBranches bs + encStepPerBitBranches bs * bits.length) 0
        (EncPost w maxR scratch posReg buf pos0 nWords bits st0) := by
  induction bs with
  | nil => intro _ _ _ _ _ _ _ _ _ _ _ _ _ hget; simp at hget
  | cons x xs ih =>
      intro idx t basePC pos0 s v bits st0 hC hFn hPC hIdxLen hFL hGet hTag hPay hBuf hPos hMax hFr hCS hHpFp hHpBuf hDisj hRtag hRbuf hRpos hRepr hEnc hPosF hPosLe hFits hZero
      have hCS0 : 3 * st0.callStack.length ≤ csc := cs_le hCS
      dsimp only [encScratchRegsBranches] at hMax
      refine exec_weaken (s_const (maxR := maxR) (k2 := 3 * (xs.length + 1) + encStepBaseBranches (x :: xs) + encStepPerBitBranches (x :: xs) * bits.length - 1) (h2 := 0)
        hC hFn hPC hFr hCS0 (sc_lt0 hMax) (Nat.lt_of_le_of_lt (Nat.le_add_right _ _) hIdxLen) fun s1 h1 hFr1 _ hC1 => ?_)
        (by simp only [List.length_cons]; exact eb_sconst) (Nat.le_refl _) (fun _ h => h)
      have hBufEq1 : ∀ j < nWords, s1.mem (buf + j) = st0.mem (buf + j) := fun j hj =>
        pres_buf_frame (h1.pres (sc_lt0 hMax)) (Nat.le_refl _) hDisj hj
      have hPr1 : PresOutside2 st0.mem s1.mem st0.fp (st0.fp + maxR) buf (buf + nWords) :=
        presOutside2_empty_right (h1.pres (sc_lt0 hMax))
      have hRepr1 : ReprFVal w s1.mem lo hp (s1.reg payReg) v := by
        rw [h1.regNe payReg (r_ne_sc hPay)]; exact pres_repr_outside hRepr hPr1 hHpFp hHpBuf
      have hF1 : BufFits w s1.mem buf nWords := fun j hj => by rw [hBufEq1 j hj]; exact hFits j hj
      have hZ1 : BufZeroTail w s1.mem buf pos0 nWords := fun k hk1 hk2 => by
        rw [memBit, hBufEq1 _ (div_lt_nw hk2 (Nat.le_refl _))]; exact hZero k hk1 hk2
      have hTag1 : s1.reg tagReg = idx + t := (h1.regNe tagReg (r_ne_sc hTag)).trans hRtag
      cases t with
      | zero =>
          simp only [List.getElem?_cons_zero, Option.some.injEq] at hGet; subst hGet
          refine exec_weaken (s_iteEq_then (maxR := maxR) (kT := encStepBase x + encStepPerBit x * bits.length) (hT := 0)
            hC1 h1.fn h1.pc hFr1 (by rw [h1.cs]; exact hCS0) (r_le hMax hTag) (sc_le0 hMax)
            (by rw [hTag1, h1.regSelf, Nat.add_zero])
            fun stT hB hFrT _ hCT => exec_weaken (hElem x (List.mem_cons_self ..) hCT hB.fn rfl hFL.1 hFrT (by rw [hB.cs, h1.cs]; exact hCS)
              (by rw [hB.fp, h1.fp]; exact hHpFp) (by rw [hB.fp, h1.fp]; exact hDisj)
              ((hB.reg bufReg).trans ((h1.regNe bufReg (r_ne_sc hBuf)).trans hRbuf))
              ((hB.reg posReg).trans ((h1.regNe posReg (r_ne_sc hPos)).trans hRpos))
              (by rw [hB.mem, hB.reg]; exact hRepr1) hEnc hPosF hPosLe
              (by rw [hB.mem]; exact hF1) (by rw [hB.mem]; exact hZ1)) (Nat.le_refl _) (Nat.le_refl _)
              fun st1 h_pat_ => by
                rcases h_pat_ with ⟨hhp, hBk, hPr, hRg, hP, hF, hZ, hSl, hOld⟩
                exact ⟨by rw [hhp, hB.hp, h1.hp], by rw [hBk, hB.bank0, h1.bank0], presOutside2_trans hPr1 (by rw [← h1.fp, ← hB.fp, ← hB.mem]; exact hPr),
                 fun r hr hne => (hRg r (lt_add hr) hne).trans ((hB.reg r).trans (h1.regNe r (r_ne_sc hr))), hP, hF, hZ, hSl,
                 fun k hk => by rw [hOld k hk, hB.mem, memBit, hBufEq1 _ (div_lt_nw_add hk hPosLe)]; rfl⟩)
            (by simp only [encStepBaseBranches, encStepPerBitBranches]
                exact eb_step_z (Nat.le_max_left _ _) (Nat.mul_le_mul_right _ (Nat.le_max_left _ _)))
            (Nat.le_refl _) (fun _ h => h)
      | succ t' =>
          simp only [List.getElem?_cons_succ] at hGet
          refine exec_weaken (s_iteEq_else (maxR := maxR) (kE := 3 * xs.length + encStepBaseBranches xs + encStepPerBitBranches xs * bits.length) (hE := 0)
            hC1 h1.fn h1.pc hFr1 (by rw [h1.cs]; exact hCS0) (r_le hMax hTag) (sc_le0 hMax)
            (by rw [hTag1, h1.regSelf]; exact eb_add_ne) (fun _ _ _ h => h.of_mk_pc)
            fun stE hB hFrE _ hCE => exec_weaken (ih (fun y hy => hElem y (List.mem_cons_of_mem _ hy)) hCE hB.fn rfl
              (by simp only [List.length_cons] at hIdxLen; rwa [Nat.add_right_comm idx 1 xs.length, Nat.add_assoc])
              hFL.2 hGet hTag hPay hBuf hPos (Nat.le_trans (Nat.add_le_add_right (Nat.add_le_add_left (Nat.le_max_right _ _) scratch) rtMaxRegs) hMax) hFrE (by rw [hB.cs, h1.cs]; exact hCS)
              (by rw [hB.fp, h1.fp]; exact hHpFp) hHpBuf (by rw [hB.fp, h1.fp]; exact hDisj)
              (by rw [hB.reg, hTag1, Nat.add_right_comm idx 1 t', Nat.add_assoc])
              ((hB.reg bufReg).trans ((h1.regNe bufReg (r_ne_sc hBuf)).trans hRbuf))
              ((hB.reg posReg).trans ((h1.regNe posReg (r_ne_sc hPos)).trans hRpos))
              (by rw [hB.mem, hB.reg]; exact hRepr1) hEnc hPosF hPosLe
              (by rw [hB.mem]; exact hF1) (by rw [hB.mem]; exact hZ1)) (Nat.le_refl _) (Nat.le_refl _)
              fun st1 h_pat_ => by
                rcases h_pat_ with ⟨hhp, hBk, hPr, hRg, hP, hF, hZ, hSl, hOld⟩
                exact ⟨by rw [hhp, hB.hp, h1.hp], by rw [hBk, hB.bank0, h1.bank0], presOutside2_trans hPr1 (by rw [← h1.fp, ← hB.fp, ← hB.mem]; exact hPr),
                 fun r hr hne => (hRg r hr hne).trans ((hB.reg r).trans (h1.regNe r (r_ne_sc hr))), hP, hF, hZ, hSl,
                 fun k hk => by rw [hOld k hk, hB.mem, memBit, hBufEq1 _ (div_lt_nw_add hk hPosLe)]; rfl⟩)
            (by simp only [encStepBaseBranches, encStepPerBitBranches]
                exact eb_step_s (Nat.le_max_right _ _) (Nat.mul_le_mul_right _ (Nat.le_max_right _ _)))
            (Nat.le_refl _) (fun _ h => h)

private theorem enc_nat_step {n : Nat} : (11 * n + 13) + 1 ≤ 14 + 11 * n := by
  rw [Nat.add_assoc, Nat.add_comm]
private theorem enc_bytes_step {len : Nat} : 136 * len + 18 ≤ 18 + 16 * (9 * len + 1) := by
  rw [Nat.mul_add, ← Nat.mul_assoc, Nat.add_comm 18, Nat.add_assoc]; exact Nat.add_le_add (Nat.mul_le_mul_right len (by decide)) (by decide)
private theorem enc_fb_step {len : Nat} : (139 * len + 5) + 1 ≤ 6 + 18 * (8 * len) := by
  rw [Nat.add_assoc, Nat.add_comm _ 6, ← Nat.mul_assoc]; exact Nat.add_le_add_left (Nat.mul_le_mul_right len (by decide)) 6
private theorem enc_opt_none_step {sb sp : Nat} : 22 + 1 ≤ 26 + sb + sp * 1 :=
  Nat.le_trans (by decide : 22 + 1 ≤ 26) (Nat.le_trans (Nat.le_add_right 26 sb) (Nat.le_add_right _ (sp * 1)))
private theorem enc_opt_some_step {sb sp b : Nat} : (23 + sb + sp * b) + 2 ≤ 26 + sb + sp * (b + 1) := by
  rw [Nat.add_right_comm (23 + sb) (sp * b) 2, Nat.add_right_comm 23 sb 2]
  exact Nat.add_le_add (Nat.add_le_add_right (by decide : 23 + 2 ≤ 26) sb) (Nat.mul_le_mul_left sp (Nat.le_add_right b 1))
private theorem enc_sum_step {sb1 sb2 sp1 sp2 b c : Nat} (hc : c ≤ 2 := by decide) (h1 : sb1 ≤ sb2) (h2 : sp1 * b ≤ sp2 * b) :
    sb1 + sp1 * b + c ≤ 3 + sb2 + sp2 * (b + 1) := by
  rw [Nat.add_right_comm sb1, Nat.add_comm sb1 c]
  exact Nat.add_le_add (Nat.add_le_add (Nat.le_trans hc (by decide : 2 ≤ 3)) h1) (Nat.le_trans h2 (Nat.mul_le_mul_left sp2 (Nat.le_add_right b 1)))
private theorem enc_pair_step {sba sbb spa spb spM a b : Nat} (ha : spa ≤ spM) (hb : spb ≤ spM) :
    (1 + sba + sbb + spa * a + spb * b) + 1 ≤ 2 + sba + sbb + spM * (a + b) := by
  rw [Nat.mul_add, Nat.add_assoc (1 + sba + sbb), Nat.add_right_comm (1 + sba + sbb) _ 1,
    Nat.add_right_comm (1 + sba) sbb 1, Nat.add_right_comm 1 sba 1]
  exact Nat.add_le_add_left (Nat.add_le_add (Nat.mul_le_mul_right a ha) (Nat.mul_le_mul_right b hb)) _
private theorem enc_pair_seq {sba sbb pa pb : Nat} : (sba + pa) + (1 + sbb + pb) ≤ 1 + sba + sbb + pa + pb := by
  rw [Nat.add_assoc 1 sbb pb, Nat.add_left_comm (sba + pa) 1, ← Nat.add_assoc 1, ← Nat.add_assoc 1 sba pa, ← Nat.add_assoc (1 + sba + pa) sbb pb, Nat.add_right_comm (1 + sba) pa sbb]
private theorem enc_list_step {sp b : Nat} : (sp * (b - 1) + 24) + 1 ≤ 26 + sp * b := by
  rw [Nat.add_assoc, Nat.add_comm]; exact Nat.add_le_add (by decide : 24 + 1 ≤ 26) (Nat.mul_le_mul_left sp (Nat.sub_le b 1))
private theorem enc_nt_step {bl sbb spb spM t bv : Nat} (h1 : 11 ≤ spM) (h2 : spb ≤ spM) :
    (14 + 3 * bl + sbb + 11 * t + spb * bv) + 1 ≤ 18 + 3 * bl + sbb + spM * (t + bv) := by
  rw [Nat.mul_add, Nat.add_assoc (14 + 3 * bl + sbb), Nat.add_right_comm (14 + 3 * bl + sbb) _ 1,
    Nat.add_right_comm (14 + 3 * bl) sbb 1, Nat.add_right_comm 14 (3 * bl) 1]
  exact Nat.add_le_add (Nat.add_le_add_right (Nat.add_le_add_right (by decide : 14 + 1 ≤ 18) (3 * bl)) sbb)
    (Nat.add_le_add (Nat.mul_le_mul_right t h1) (Nat.mul_le_mul_right bv h2))
private theorem enc_add1_lt_add21 {sc : Nat} : sc + 1 < sc + 2 + 1 :=
  Nat.add_assoc sc 2 1 ▸ Nat.add_lt_add_left (by decide : 1 < 3) sc
private theorem enc_r_lt_add21 {r sc : Nat} (hr : r < sc) : r < sc + 2 + 1 :=
  Nat.lt_of_lt_of_le hr (Nat.le_trans (Nat.le_add_right sc 2) (Nat.le_succ _))
private theorem enc_nt_seq {bl sbb pt pb : Nat} : (pt + 13) + (1 + 3 * bl + sbb + pb) ≤ 14 + 3 * bl + sbb + pt + pb := by
  rw [Nat.add_comm pt 13, ← Nat.add_assoc, ← Nat.add_assoc, ← Nat.add_assoc, Nat.add_assoc 13 pt 1, Nat.add_comm pt 1, ← Nat.add_assoc 13 1 pt, Nat.add_right_comm 14 pt (3 * bl), Nat.add_right_comm (14 + 3 * bl) pt sbb]
private theorem enc_pos_add1 {pos0 n : Nat} : pos0 + 1 + n = pos0 + (n + 1) := by rw [Nat.add_assoc, Nat.add_comm 1 n]
private theorem enc_sub1_add1 {pos0 b : Nat} (hb : 1 ≤ b) : pos0 + (b - 1) + 1 = pos0 + b := by rw [Nat.add_assoc, Nat.sub_add_cancel hb]
private theorem enc_lt_sub1_pos {pos0 b m : Nat} (hb : 1 ≤ b) (h : pos0 + b ≤ m) : pos0 + (b - 1) < m :=
  Nat.lt_of_lt_of_le (Nat.add_lt_add_left (Nat.sub_lt hb (by decide : 0 < 1)) pos0) h
private theorem enc_lt_of_1_le {pos0 b m : Nat} (hb : 1 ≤ b) (h : pos0 + b ≤ m) : pos0 < m :=
  Nat.lt_of_lt_of_le (Nat.lt_add_of_pos_right hb) h
private theorem enc_add1_le {pos0 b m : Nat} (hb : 1 ≤ b) (h : pos0 + b ≤ m) : pos0 + 1 ≤ m :=
  Nat.le_trans (Nat.add_le_add_left hb pos0) h
private theorem enc_sc_max_br {sc m : Nat} {x : WireSchema} {xs : List WireSchema}
    (h : sc + (2 + encScratchRegsBranches xs) + rtMaxRegs ≤ m)
    (hx : 1 + encScratchRegs x ≤ encScratchRegsBranches xs) : sc + 2 + 1 + encScratchRegs x + rtMaxRegs ≤ m :=
  Nat.le_trans (by rw [Nat.add_assoc (sc + 2) 1, Nat.add_assoc sc 2]; exact Nat.add_le_add_right (Nat.add_le_add_left (Nat.add_le_add_left hx 2) sc) rtMaxRegs) h

private def EncExecSpec (w fba csc : Nat) (prog : VMProg) (rt : WireRTIds) (s : WireSchema) : Prop :=
  ∀ {fnId basePC valReg bufReg posReg scratch maxR lo hp buf pos0 nWords : Nat}
    {v : FVal} {bits : List Bool} {st0 : VMState},
    CodeAt prog fnId basePC (compileStmt basePC (compileEncSchema rt s valReg bufReg posReg scratch)) →
    st0.curFn = fnId → st0.pc = basePC → SchemaFitsW w s →
    valReg < scratch → bufReg < scratch → posReg < scratch → valReg ≠ posReg → bufReg ≠ posReg →
    scratch + encScratchRegs s + rtMaxRegs ≤ maxR → Fits w (fba + st0.fp + maxR) →
    3 * (st0.callStack.length + 1) ≤ csc → 1 ≤ lo → lo ≤ hp → Fits w (fba + hp) →
    (hp ≤ st0.fp ∨ st0.fp + maxR ≤ lo) → (hp ≤ buf ∨ buf + nWords ≤ lo) →
    Fits w (fba + (buf + nWords)) → (buf + nWords ≤ st0.fp ∨ st0.fp + maxR ≤ buf) →
    st0.reg bufReg = buf → st0.reg posReg = pos0 →
    ReprFVal w st0.mem lo hp (st0.reg valReg) v → encode s v = some bits →
    Fits w (pos0 + bits.length) → pos0 + bits.length ≤ nWords * w →
    BufFits w st0.mem buf nWords → BufZeroTail w st0.mem buf pos0 nWords →
    ExecAt w fba csc prog fnId basePC (compileEncSchema rt s valReg bufReg posReg scratch) st0
      (encStepBase s + encStepPerBit s * bits.length) 0
      (EncPost w maxR scratch posReg buf pos0 nWords bits st0)

private theorem exec_encNat {w fba csc : Nat} {prog : VMProg} {rt : WireRTIds}
    {fnId basePC valReg bufReg posReg scratch maxR lo hp buf pos0 nWords n : Nat} {st0 : VMState}
    (hLoad : prog[rt.encNatId]? = some (compileFunc (rtEncNatBody w))) (hw : 64 ≤ w)
    (hC : CodeAt prog fnId basePC (compileStmt basePC (.load scratch valReg 1 ;; call3Ret1 rt.encNatId (scratch + 1) scratch bufReg posReg posReg)))
    (hFn : st0.curFn = fnId) (hPC : st0.pc = basePC)
    (hv : valReg < scratch) (hb : bufReg < scratch) (hp' : posReg < scratch)
    (hMax : scratch + 1 + rtMaxRegs ≤ maxR) (hFr : Fits w (fba + st0.fp + maxR))
    (hCS : 3 * (st0.callStack.length + 1) ≤ csc) (hHpFit : Fits w (fba + hp))
    (hBufFit : Fits w (fba + (buf + nWords))) (hDisj : buf + nWords ≤ st0.fp ∨ st0.fp + maxR ≤ buf)
    (hRb : st0.reg bufReg = buf) (hRp : st0.reg posReg = pos0)
    (hRepr : ReprFVal w st0.mem lo hp (st0.reg valReg) (.nat n))
    (hPosF : Fits w (pos0 + (BitCodec.encode n).length)) (hPosLe : pos0 + (BitCodec.encode n).length ≤ nWords * w)
    (hFits : BufFits w st0.mem buf nWords) (hZero : BufZeroTail w st0.mem buf pos0 nWords) :
    ExecAt w fba csc prog fnId basePC (.load scratch valReg 1 ;; call3Ret1 rt.encNatId (scratch + 1) scratch bufReg posReg posReg)
      st0 (14 + 11 * (BitCodec.encode n).length) 0 (EncPost w maxR scratch posReg buf pos0 nWords (BitCodec.encode n) st0) := by
  obtain ⟨_, hHi, _, hVal, hFitN⟩ := ReprFVal.nat_iff.mp hRepr
  refine exec_weaken (s_load (maxR := maxR) (k2 := 11 * (BitCodec.encode n).length + 13) (h2 := 0) hC hFn hPC hFr (cs_le hCS) (sc_lt0 hMax) (r_lt hMax hv)
    (enc_hp_fit (by decide : 1 < 2) hHi hHpFit) fun s1 h1 hFr1 _ hC1 => ?_) enc_nat_step (Nat.le_refl _) (fun _ h => h)
  have hBufEq1 : ∀ j < nWords, s1.mem (buf + j) = st0.mem (buf + j) := fun j hj => pres_buf_frame (h1.pres (sc_lt0 hMax)) (Nat.le_refl _) hDisj hj
  refine exec_weaken (exec_call_encNat (val := n) (buf := buf) (pos := pos0) (nWords := nWords)
    hLoad hw hC1 h1.fn h1.pc hFr1 hMax (by rw [h1.cs]; exact hCS) sc_lt_add (lt_add hb) (lt_add hp')
    hBufFit (by rw [h1.fp]; exact hDisj) (h1.regSelf.trans hVal) ((h1.regNe bufReg (r_ne_sc hb)).trans hRb)
    ((h1.regNe posReg (r_ne_sc hp')).trans hRp) hFitN hPosF hPosLe
    (fun j hj => by rw [hBufEq1 j hj]; exact hFits j hj)
    (fun k hk1 hk2 => by rw [memBit, hBufEq1 _ (div_lt_nw hk2 (Nat.le_refl _))]; exact hZero k hk1 hk2))
    (Nat.le_refl _) (Nat.le_refl _) fun st1 h_pat_ => by
      rcases h_pat_ with ⟨hhp, hBk, hPr, hRg, hP, hF, hZ, hSl, hOld⟩
      exact ⟨hhp.trans h1.hp, hBk.trans h1.bank0, presOutside2_trans (presOutside2_empty_right (h1.pres (sc_lt0 hMax))) (by rw [← h1.fp]; exact hPr),
       fun r hr hne => (hRg r (lt_add hr) hne).trans (h1.regNe r (r_ne_sc hr)), hP, hF, hZ, hSl,
       fun k hk => by rw [hOld k hk, memBit, hBufEq1 _ (div_lt_nw_add hk hPosLe)]; rfl⟩

private theorem exec_encFixedUint {w fba csc : Nat} {prog : VMProg} {rt : WireRTIds}
    {fnId basePC valReg bufReg posReg scratch maxR lo hp buf pos0 nWords n nBits : Nat} {bits : List Bool} {st0 : VMState}
    (hLoad : prog[rt.encFixedBitsId]? = some (compileFunc (rtEncFixedBitsBody w))) (hw : 64 ≤ w)
    (hC : CodeAt prog fnId basePC (compileStmt basePC (.load scratch valReg 1 ;; .const (scratch + 1) nBits ;; call4Ret1 rt.encFixedBitsId (scratch + 2) scratch (scratch + 1) bufReg posReg posReg)))
    (hFn : st0.curFn = fnId) (hPC : st0.pc = basePC)
    (hv : valReg < scratch) (hb : bufReg < scratch) (hp' : posReg < scratch)
    (hMax : scratch + 2 + rtMaxRegs ≤ maxR) (hFr : Fits w (fba + st0.fp + maxR))
    (hCS : 3 * (st0.callStack.length + 1) ≤ csc) (hHpFit : Fits w (fba + hp))
    (hBufFit : Fits w (fba + (buf + nWords))) (hDisj : buf + nWords ≤ st0.fp ∨ st0.fp + maxR ≤ buf)
    (hRb : st0.reg bufReg = buf) (hRp : st0.reg posReg = pos0)
    (hRepr : ReprFVal w st0.mem lo hp (st0.reg valReg) (.nat n))
    (hNBitFit : Fits w nBits) (hBitsEq : bits = List.ofFn fun j : Fin nBits => n.testBit j.val)
    (hPosF : Fits w (pos0 + bits.length)) (hPosLe : pos0 + bits.length ≤ nWords * w)
    (hFits : BufFits w st0.mem buf nWords) (hZero : BufZeroTail w st0.mem buf pos0 nWords) :
    ExecAt w fba csc prog fnId basePC
      (.load scratch valReg 1 ;; .const (scratch + 1) nBits ;; call4Ret1 rt.encFixedBitsId (scratch + 2) scratch (scratch + 1) bufReg posReg posReg)
      st0 (15 * nBits + 16) 0 (EncPost w maxR scratch posReg buf pos0 nWords bits st0) := by
  obtain ⟨_, hHi, _, hVal, hFitN⟩ := ReprFVal.nat_iff.mp hRepr
  have hLen : bits.length = nBits := by rw [hBitsEq, List.length_ofFn]
  refine s_load (maxR := maxR) (k2 := 15 * nBits + 15) (h2 := 0) hC hFn hPC hFr (cs_le hCS) (sc_lt0 hMax) (r_lt hMax hv)
    (enc_hp_fit (by decide : 1 < 2) hHi hHpFit) fun s1 h1 hFr1 hCS1 hC1 => ?_
  refine s_const (maxR := maxR) (k2 := 15 * nBits + 14) (h2 := 0) hC1 h1.fn h1.pc hFr1 hCS1 (sc_lt hMax) hNBitFit fun s2 h2 hFr2 _ hC2 => ?_
  have hPr12 : PresOutside2 st0.mem s2.mem st0.fp (st0.fp + maxR) 0 0 :=
    presOutside2_trans (h1.pres (sc_lt0 hMax)) (by rw [← h1.fp]; exact h2.pres (sc_lt hMax))
  have hBufEq2 : ∀ j < nWords, s2.mem (buf + j) = st0.mem (buf + j) := fun j hj => pres_buf_frame hPr12 (Nat.le_refl _) hDisj hj
  refine exec_weaken (exec_call_encFixedBits (val := n) (nBits := nBits) (buf := buf) (pos := pos0) (nWords := nWords)
    hLoad hw hC2 h2.fn h2.pc hFr2 hMax (by rw [h2.cs, h1.cs]; exact hCS)
    sc_lt_add add_lt_add (lt_add hb) (lt_add hp') hBufFit (by rw [h2.fp, h1.fp]; exact hDisj)
    ((h2.regNe scratch sc_ne_add).trans (h1.regSelf.trans hVal)) h2.regSelf
    ((h2.regNe bufReg (r_ne_add hb)).trans ((h1.regNe bufReg (r_ne_sc hb)).trans hRb))
    ((h2.regNe posReg (r_ne_add hp')).trans ((h1.regNe posReg (r_ne_sc hp')).trans hRp))
    hFitN (by rwa [← hLen]) (by rwa [← hLen])
    (fun j hj => by rw [hBufEq2 j hj]; exact hFits j hj)
    (fun k hk1 hk2 => by rw [memBit, hBufEq2 _ (div_lt_nw hk2 (Nat.le_refl _))]; exact hZero k hk1 hk2))
    (Nat.le_refl _) (Nat.le_refl _) fun st1 h_pat_ => by
      rcases h_pat_ with ⟨hhp, hBk, hPr, hRg, hP, hF, hZ, hSl, hOld⟩
      exact ⟨by rw [hhp, h2.hp, h1.hp], by rw [hBk, h2.bank0, h1.bank0],
       presOutside2_trans (presOutside2_empty_right hPr12) (by rw [← h1.fp, ← h2.fp]; exact hPr),
       fun r hr hne => (hRg r (lt_add hr) hne).trans ((h2.regNe r (r_ne_add hr)).trans (h1.regNe r (r_ne_sc hr))),
       by rw [hLen]; exact hP, hF, by rw [hLen]; exact hZ, by rw [hBitsEq]; exact hSl,
       fun k hk => by rw [hOld k hk, memBit, hBufEq2 _ (div_lt_nw_add hk hPosLe)]; rfl⟩

private theorem compileEncSchema_spec_core {w fba csc : Nat} {prog : VMProg} {rt : WireRTIds}
    (hRT : WireRTLoaded w prog rt) (hw : 64 ≤ w) (s : WireSchema) :
    EncExecSpec w fba csc prog rt s := by
  refine wireSchema_ind (P := EncExecSpec w fba csc prog rt) (fun s ih => ?_) s
  cases s with
  | unit =>
      intro fnId basePC valReg bufReg posReg scratch maxR lo hp buf pos0 nWords v bits st0 hC hFn hPC _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ hRp _ hEnc _ _ hFits hZero
      cases v <;> simp only [encode, Option.some.injEq, reduceCtorEq] at hEnc; subst hEnc
      exact exec_skip hFn hPC ⟨rfl, rfl, presOutside2_refl _ _ _ _ _, fun _ _ _ => rfl, hRp, hFits, hZero, bufSliceEq_nil _ _ _ _, fun _ _ => rfl⟩
  | bool =>
      intro fnId basePC valReg bufReg posReg scratch maxR lo hp buf pos0 nWords v bits st0 hC hFn hPC _ hv hb hp' _ _ hMax hFr hCS _ _ hHpFit hHpFp _ hBufFit hDisj hRb hRp hRepr hEnc hPosF hPosLe hFits hZero
      cases v with
      | bool b =>
          simp only [encode, Option.some.injEq] at hEnc; subst hEnc
          obtain ⟨hLo, hHi, _, hVal⟩ := ReprFVal.bool_iff.mp hRepr
          dsimp only [encScratchRegs, encStepBase, encStepPerBit] at hMax ⊢
          refine exec_weaken (s_load (maxR := maxR) (k2 := 22) (h2 := 0) hC hFn hPC hFr (cs_le hCS) (sc_lt0 hMax) (r_lt hMax hv)
            (enc_hp_fit (by decide : 1 < 2) hHi hHpFit) fun s1 h1 hFr1 _ hC1 => ?_) (by simp) (Nat.le_refl _) (fun _ h => h)
          have hBufEq1 : ∀ j < nWords, s1.mem (buf + j) = st0.mem (buf + j) := fun j hj => pres_buf_frame (h1.pres (sc_lt0 hMax)) (Nat.le_refl _) hDisj hj
          refine exec_weaken (exec_call_writeBit (buf := buf) (pos := pos0) (bitVal := if b then 1 else 0) (nWords := nWords)
            hRT.writeBit hw hC1 h1.fn h1.pc hFr1 hMax (by rw [h1.cs]; exact hCS) (lt_add hb) (lt_add hp') sc_lt_add
            hBufFit (by rw [h1.fp]; exact hDisj) ((h1.regNe bufReg (r_ne_sc hb)).trans hRb) ((h1.regNe posReg (r_ne_sc hp')).trans hRp)
            (h1.regSelf.trans hVal) (by split_ifs <;> decide) (enc_lt_of_1_le (by simp) hPosLe) (by simpa using hPosF)
            (fun j hj => by rw [hBufEq1 j hj]; exact hFits j hj)
            (fun k hk1 hk2 => by rw [memBit, hBufEq1 _ (div_lt_nw hk2 (Nat.le_refl _))]; exact hZero k hk1 hk2))
            (Nat.le_refl _) (Nat.le_refl _) fun st1 h_pat_ => by
              rcases h_pat_ with ⟨hhp, hBk, hPr, hRg, hP, hF, hB, hZ, hOld⟩
              exact ⟨hhp.trans h1.hp, hBk.trans h1.bank0, presOutside2_trans (presOutside2_empty_right (h1.pres (sc_lt0 hMax))) (by rw [← h1.fp]; exact hPr),
               fun r hr hne => (hRg r (lt_add hr) hne).trans (h1.regNe r (r_ne_sc hr)), by simpa using hP, hF, by simpa using hZ,
               bufSliceEq_cons (by cases b <;> simpa using hB) (bufSliceEq_nil _ _ _ _),
               fun k hk => by rw [hOld k hk, memBit, hBufEq1 _ (div_lt_nw_add hk hPosLe)]; rfl⟩
      | _ => simp [encode] at hEnc
  | nat =>
      intro fnId basePC valReg bufReg posReg scratch maxR lo hp buf pos0 nWords v bits st0 hC hFn hPC _ hv hb hp' _ _ hMax hFr hCS _ _ hHpFit _ _ hBufFit hDisj hRb hRp hRepr hEnc hPosF hPosLe hFits hZero
      cases v with
      | nat n =>
          simp only [encode, Option.some.injEq] at hEnc; subst hEnc
          exact exec_encNat hRT.encNat hw hC hFn hPC hv hb hp' hMax hFr hCS hHpFit hBufFit hDisj hRb hRp hRepr hPosF hPosLe hFits hZero
      | _ => simp [encode] at hEnc
  | fin bound =>
      intro fnId basePC valReg bufReg posReg scratch maxR lo hp buf pos0 nWords v bits st0 hC hFn hPC _ hv hb hp' _ _ hMax hFr hCS _ _ hHpFit _ _ hBufFit hDisj hRb hRp hRepr hEnc hPosF hPosLe hFits hZero
      cases v with
      | nat n =>
          simp only [encode] at hEnc; split_ifs at hEnc with hlt; simp only [Option.some.injEq] at hEnc; subst hEnc
          exact exec_encNat hRT.encNat hw hC hFn hPC hv hb hp' hMax hFr hCS hHpFit hBufFit hDisj hRb hRp hRepr hPosF hPosLe hFits hZero
      | _ => simp [encode] at hEnc
  | uint8 =>
      intro fnId basePC valReg bufReg posReg scratch maxR lo hp buf pos0 nWords v bits st0 hC hFn hPC _ hv hb hp' _ _ hMax hFr hCS _ _ hHpFit _ _ hBufFit hDisj hRb hRp hRepr hEnc hPosF hPosLe hFits hZero
      cases v with
      | nat n =>
          simp only [encode] at hEnc; split_ifs at hEnc with hlt; simp only [Option.some.injEq] at hEnc; subst hEnc
          have hBitsEq : BitCodec.encode (UInt8.ofNat n) = List.ofFn fun j : Fin 8 => n.testBit j.val := by
            rw [bitCodec_encode_uint8_eq, UInt8.toNat_ofNat', Nat.mod_eq_of_lt hlt]
          exact exec_weaken (exec_encFixedUint hRT.encFixedBits hw hC hFn hPC hv hb hp' hMax hFr hCS hHpFit hBufFit hDisj hRb hRp hRepr (fit15 hw 8) hBitsEq hPosF hPosLe hFits hZero)
            (by rw [hBitsEq, List.length_ofFn]; decide) (Nat.le_refl _) (fun _ h => h)
      | _ => simp [encode] at hEnc
  | uint32 =>
      intro fnId basePC valReg bufReg posReg scratch maxR lo hp buf pos0 nWords v bits st0 hC hFn hPC _ hv hb hp' _ _ hMax hFr hCS _ _ hHpFit _ _ hBufFit hDisj hRb hRp hRepr hEnc hPosF hPosLe hFits hZero
      cases v with
      | nat n =>
          simp only [encode] at hEnc; split_ifs at hEnc with hlt; simp only [Option.some.injEq] at hEnc; subst hEnc
          have hBitsEq : BitCodec.encode (UInt32.ofNat n) = List.ofFn fun j : Fin 32 => n.testBit j.val := by
            rw [bitCodec_encode_uint32_eq, UInt32.toNat_ofNat', Nat.mod_eq_of_lt hlt]
          exact exec_weaken (exec_encFixedUint hRT.encFixedBits hw hC hFn hPC hv hb hp' hMax hFr hCS hHpFit hBufFit hDisj hRb hRp hRepr (fit_const hw (by decide)) hBitsEq hPosF hPosLe hFits hZero)
            (by rw [hBitsEq, List.length_ofFn]; decide) (Nat.le_refl _) (fun _ h => h)
      | _ => simp [encode] at hEnc
  | bytes =>
      intro fnId basePC valReg bufReg posReg scratch maxR lo hp buf pos0 nWords v bits st0 hC hFn hPC _ hv hb hp' _ _ hMax hFr hCS _ _ hHpFit hHpFp hHpBuf hBufFit hDisj hRb hRp hRepr hEnc hPosF hPosLe hFits hZero
      cases v with
      | bytes bs =>
          simp only [encode, Option.some.injEq] at hEnc; subst hEnc
          dsimp only [encScratchRegs, encStepBase, encStepPerBit] at hMax ⊢
          refine exec_weaken (exec_call_encBytes hRT.encBytes hw hC hFn hPC hFr hMax hCS hv hb hp'
            hHpFit hHpFp hHpBuf hBufFit hDisj hRb hRp hRepr hPosF hPosLe hFits hZero)
            (by rw [encode_bytes_length]; exact enc_bytes_step) (Nat.le_refl _) (fun _ h => h)
      | _ => simp [encode] at hEnc
  | fixedBytes len =>
      intro fnId basePC valReg bufReg posReg scratch maxR lo hp buf pos0 nWords v bits st0 hC hFn hPC hSFit hv hb hp' hvne hbne hMax hFr hCS _ _ hHpFit hHpFp hHpBuf hBufFit hDisj hRb hRp hRepr hEnc hPosF hPosLe hFits hZero
      cases v with
      | bytes bs =>
          simp only [encode] at hEnc; split_ifs at hEnc with hLen; simp only [Option.some.injEq] at hEnc; subst hEnc
          have hBitsLen : (bs.flatMap BitCodec.encode).length = 8 * len := encode_fixedBytes_length hLen
          rw [hBitsLen] at hPosF hPosLe
          dsimp only [encScratchRegs, encStepBase, encStepPerBit] at hMax ⊢
          dsimp only [SchemaFitsW, WireSchema.fitsW] at hSFit
          refine exec_weaken (s_const (maxR := maxR) (k2 := 139 * len + 5) (h2 := 0) hC hFn hPC hFr (cs_le hCS) (sc_lt0 hMax) (fit15 hw 0) fun s1 h1 hFr1 hCS1 hC1 => ?_)
            (by rw [hBitsLen]; exact enc_fb_step) (Nat.le_refl _) (fun _ h => h)
          refine s_const (maxR := maxR) (k2 := 139 * len + 4) (h2 := 0) hC1 h1.fn h1.pc hFr1 hCS1 (sc_lt hMax) hSFit fun s2 h2 hFr2 hCS2 hC2 => ?_
          refine s_const (maxR := maxR) (k2 := 139 * len + 3) (h2 := 0) hC2 h2.fn h2.pc hFr2 hCS2 (sc_lt hMax) (fit15 hw 1) fun s3 h3 hFr3 hCS3 hC3 => ?_
          refine s_const (maxR := maxR) (k2 := 139 * len + 2) (h2 := 0) hC3 h3.fn h3.pc hFr3 hCS3 (sc_lt hMax) (fit15 hw 8) fun s4 h4 hFr4 _ hC4 => ?_
          have hfp4 : s4.fp = st0.fp := by rw [h4.fp, h3.fp, h2.fp, h1.fp]
          have hPr4 : PresOutside2 st0.mem s4.mem st0.fp (st0.fp + maxR) 0 0 :=
            presOutside2_trans (h1.pres (sc_lt0 hMax)) <| presOutside2_trans (by rw [← h1.fp]; exact h2.pres (sc_lt hMax)) <|
            presOutside2_trans (by rw [← h1.fp, ← h2.fp]; exact h3.pres (sc_lt hMax)) (by rw [← h1.fp, ← h2.fp, ← h3.fp]; exact h4.pres (sc_lt hMax))
          have hBufEq4 : ∀ j < nWords, s4.mem (buf + j) = st0.mem (buf + j) := fun j hj => pres_buf_frame hPr4 (Nat.le_refl _) hDisj hj
          have hs4_lt : ∀ r < scratch, s4.reg r = st0.reg r := fun r hr =>
            (h4.regNe r (r_ne_add hr)).trans <| (h3.regNe r (r_ne_add hr)).trans <| (h2.regNe r (r_ne_add hr)).trans (h1.regNe r (r_ne_sc hr))
          have hs4V : s4.reg scratch = 0 ∧ s4.reg (scratch + 1) = len ∧ s4.reg (scratch + 2) = 1 ∧ s4.reg (scratch + 3) = 8 ∧ s4.reg bufReg = buf ∧ s4.reg posReg = pos0 :=
            ⟨by rw [h4.regNe scratch sc_ne_add, h3.regNe scratch sc_ne_add, h2.regNe scratch sc_ne_add, h1.regSelf],
             by rw [h4.regNe (scratch + 1) add_ne_add, h3.regNe (scratch + 1) add_ne_add, h2.regSelf],
             by rw [h4.regNe (scratch + 2) add_ne_add, h3.regSelf], h4.regSelf,
             (hs4_lt bufReg hb).trans hRb, (hs4_lt posReg hp').trans hRp⟩
          refine exec_weaken (exec_encFixedBytesLoop hRT.encFixedBits hw hC4 h4.fn h4.pc hv hb hp' hvne hbne hMax hFr4
            (by rw [h4.cs, h3.cs, h2.cs, h1.cs]; exact hCS) hHpFit (by rw [hfp4]; exact hHpFp) hHpBuf hBufFit
            (by rw [hfp4]; exact hDisj) hLen hs4V (by rw [hs4_lt valReg hv]; exact pres_repr_outside hRepr (presOutside2_empty_right hPr4) hHpFp hHpBuf)
            hPosF hPosLe (fun j hj => by rw [hBufEq4 j hj]; exact hFits j hj)
            (fun k hk1 hk2 => by rw [memBit, hBufEq4 _ (div_lt_nw hk2 (Nat.le_refl _))]; exact hZero k hk1 hk2))
            (Nat.le_refl _) (Nat.le_refl _) fun st1 h_pat_ => by
              rcases h_pat_ with ⟨hhp, hBk, hPr, hRg, hP, hF, hZ, hSl, hOld⟩
              exact ⟨by rw [hhp, h4.hp, h3.hp, h2.hp, h1.hp], by rw [hBk, h4.bank0, h3.bank0, h2.bank0, h1.bank0],
               presOutside2_trans (presOutside2_empty_right hPr4) (by rw [← hfp4]; exact hPr),
               fun r hr hne => (hRg r hr hne).trans (hs4_lt r hr), by rw [hBitsLen]; exact hP, hF, by rw [hBitsLen]; exact hZ, hSl,
               fun k hk => by rw [hOld k hk, memBit, hBufEq4 _ (div_lt_nw_add hk hPosLe)]; rfl⟩
      | _ => simp [encode] at hEnc
  | opt inner =>
      intro fnId basePC valReg bufReg posReg scratch maxR lo hp buf pos0 nWords v bits st0 hC hFn hPC hSFit hv hb hp' hvne hbne hMax hFr hCS hLo1 hLoHp hHpFit hHpFp hHpBuf hBufFit hDisj hRb hRp hRepr hEnc hPosF hPosLe hFits hZero
      cases v with
      | tagged t pay =>
          obtain ⟨hLo, hHi, _, hTag, _, hPayR⟩ := ReprFVal.tagged_iff.mp hRepr
          dsimp only [encScratchRegs, encStepBase, encStepPerBit] at hMax ⊢
          dsimp only [SchemaFitsW, WireSchema.fitsW] at hSFit
          refine exec_weaken (s_load (maxR := maxR) (k2 := 27 + encStepBase inner + encStepPerBit inner * bits.length) (h2 := 0)
            hC hFn hPC hFr (cs_le hCS) (sc_lt0 hMax) (r_lt hMax hv) (enc_hp_fit (by decide : 1 < 3) hHi hHpFit) fun s1 h1 hFr1 hCS1 hC1 => ?_)
            add1_l2 (Nat.le_refl _) (fun _ h => h)
          refine exec_weaken (s_const (maxR := maxR) (k2 := 26 + encStepBase inner + encStepPerBit inner * bits.length) (h2 := 0)
            hC1 h1.fn h1.pc hFr1 hCS1 (sc_lt hMax) (fit15 hw 0) fun s2 h2 hFr2 hCS2 hC2 => ?_)
            add1_l2 (Nat.le_refl _) (fun _ h => h)
          have hfp2 : s2.fp = st0.fp := by rw [h2.fp, h1.fp]
          have hPr12 : PresOutside2 st0.mem s2.mem st0.fp (st0.fp + maxR) 0 0 :=
            presOutside2_trans (h1.pres (sc_lt0 hMax)) (by rw [← h1.fp]; exact h2.pres (sc_lt hMax))
          have hBufEq2 : ∀ j < nWords, s2.mem (buf + j) = st0.mem (buf + j) := fun j hj => pres_buf_frame hPr12 (Nat.le_refl _) hDisj hj
          have hs2t : s2.reg scratch = t := (h2.regNe scratch sc_ne_add).trans (h1.regSelf.trans hTag)
          have hs2_lt : ∀ r < scratch, s2.reg r = st0.reg r := fun r hr => (h2.regNe r (r_ne_add hr)).trans (h1.regNe r (r_ne_sc hr))
          cases t with
          | zero =>
              cases pay <;> simp only [encode, Option.some.injEq, reduceCtorEq] at hEnc; subst hEnc
              refine exec_weaken (s_iteEq_then (maxR := maxR) (kT := 22) (hT := 0)
                hC2 h2.fn h2.pc hFr2 hCS2 (sc_le0 hMax) (sc_le hMax) (by rw [hs2t, h2.regSelf])
                fun stT hB hFrT _ hCT => exec_weaken (exec_call_writeBit (buf := buf) (pos := pos0) (bitVal := 0) (nWords := nWords)
                  hRT.writeBit hw hCT hB.fn rfl hFrT (sc_max_shift_le hMax) (by rw [hB.cs, h2.cs, h1.cs]; exact hCS)
                  (lt_add hb) (lt_add hp') sc_lt_add hBufFit (by rw [hB.fp, hfp2]; exact hDisj)
                  ((hB.reg bufReg).trans ((hs2_lt bufReg hb).trans hRb)) ((hB.reg posReg).trans ((hs2_lt posReg hp').trans hRp))
                  ((hB.reg scratch).trans hs2t) (by decide)
                  (enc_lt_of_1_le (by simp) hPosLe) (by simpa using hPosF)
                  (fun j hj => by rw [hB.mem, hBufEq2 j hj]; exact hFits j hj)
                  (fun k hk1 hk2 => by rw [memBit, hB.mem, hBufEq2 _ (div_lt_nw hk2 (Nat.le_refl _))]; exact hZero k hk1 hk2))
                  (Nat.le_refl _) (Nat.le_refl _) fun st1 h_pat_ => by
                    rcases h_pat_ with ⟨hhp, hBk, hPr, hRg, hP, hF, hB', hZ, hOld⟩
                    exact ⟨by rw [hhp, hB.hp, h2.hp, h1.hp], by rw [hBk, hB.bank0, h2.bank0, h1.bank0],
                     presOutside2_trans (presOutside2_empty_right hPr12) (by rw [← hfp2, ← hB.fp, ← hB.mem]; exact hPr),
                     fun r hr hne => (hRg r (lt_add hr) hne).trans ((hB.reg r).trans (hs2_lt r hr)), by simpa using hP, hF, by simpa using hZ,
                     bufSliceEq_cons (by simpa using hB') (bufSliceEq_nil _ _ _ _),
                     fun k hk => by rw [hOld k hk, hB.mem, memBit, hBufEq2 _ (div_lt_nw_add hk hPosLe)]; rfl⟩)
                (by simp only [List.length_singleton]; exact enc_opt_none_step) (Nat.le_refl _) (fun _ h => h)
          | succ t' =>
              cases t' with
              | succ _ => simp [encode] at hEnc
              | zero =>
                  change encode inner.opt (.tagged 1 pay) = some bits at hEnc
                  simp only [encode] at hEnc
                  cases hEi : encode inner pay with
                  | none => rw [hEi] at hEnc; simp at hEnc
                  | some bi =>
                      rw [hEi] at hEnc; simp only [Option.map_some, Option.some.injEq] at hEnc; subst hEnc
                      refine exec_weaken (s_iteEq_else (maxR := maxR) (kE := 23 + encStepBase inner + encStepPerBit inner * bi.length) (hE := 0)
                        hC2 h2.fn h2.pc hFr2 hCS2 (sc_le0 hMax) (sc_le hMax)
                        (by rw [hs2t, h2.regSelf]; decide) (fun _ _ _ h => h.of_mk_pc)
                        fun stE hB hFrE hCSE hCE => by
                          refine exec_weaken (s_seq (maxR := maxR) (k1 := 22) (h1 := 0) (k2 := 1 + encStepBase inner + encStepPerBit inner * bi.length) (h2 := 0)
                            hCE hFrE hCSE
                            (fun hCW => exec_call_writeBit (buf := buf) (pos := pos0) (bitVal := 1) (nWords := nWords)
                              hRT.writeBit hw hCW hB.fn rfl hFrE (sc_max_shift_le hMax) (by rw [hB.cs, h2.cs, h1.cs]; exact hCS)
                              (lt_add hb) (lt_add hp') sc_lt_add hBufFit (by rw [hB.fp, hfp2]; exact hDisj)
                              ((hB.reg bufReg).trans ((hs2_lt bufReg hb).trans hRb)) ((hB.reg posReg).trans ((hs2_lt posReg hp').trans hRp))
                              ((hB.reg scratch).trans hs2t) (Nat.le_refl _)
                              (enc_lt_of_1_le (by simp) hPosLe) (Nat.lt_of_le_of_lt (by simp) hPosF)
                              (fun j hj => by rw [hB.mem, hBufEq2 j hj]; exact hFits j hj)
                              (fun k hk1 hk2 => by rw [memBit, hB.mem, hBufEq2 _ (div_lt_nw hk2 (Nat.le_refl _))]; exact hZero k hk1 hk2))
                            fun s3 hS3 hFn3 hPC3 hfp3 hcs3 _ _ _ _ _ hFr3 hCS3 hC3 => ?_) add_l2 (Nat.le_refl _) (fun _ h => h)
                          rcases hS3 with ⟨hhp3, hBk3, hPr3, hRg3, h3P, hF3, hB3, hZ3, hOld3⟩
                          have hfp3' : s3.fp = st0.fp := hfp3.trans (hB.fp.trans hfp2)
                          have hPr03 : PresOutside2 st0.mem s3.mem st0.fp (st0.fp + maxR) buf (buf + nWords) :=
                            presOutside2_trans (presOutside2_empty_right hPr12) (by rw [← hfp2, ← hB.fp, ← hB.mem]; exact hPr3)
                          have hs3v : s3.reg valReg = st0.reg valReg := (hRg3 valReg (lt_add hv) hvne).trans ((hB.reg valReg).trans (hs2_lt valReg hv))
                          refine exec_weaken (s_load (maxR := maxR) (k2 := encStepBase inner + encStepPerBit inner * bi.length) (h2 := 0)
                            hC3 hFn3 hPC3 hFr3 hCS3 (sc_lt hMax) (r_lt hMax hv) (by rw [hs3v]; exact enc_hp_fit (by decide : 2 < 3) hHi hHpFit)
                            fun s4 h4 hFr4 _ hC4 => ?_) (by rw [Nat.add_comm _ 1, ← Nat.add_assoc]) (Nat.le_refl _) (fun _ h => h)
                          have hfp4 : s4.fp = st0.fp := h4.fp.trans hfp3'
                          have hPr04 : PresOutside2 st0.mem s4.mem st0.fp (st0.fp + maxR) buf (buf + nWords) :=
                            presOutside2_trans hPr03 (presOutside2_empty_right (by rw [← hfp3']; exact h4.pres (sc_lt hMax)))
                          have hPay4 : ReprFVal w s4.mem lo hp (s4.reg (scratch + 1)) pay := by
                            rw [h4.regSelf, hs3v, pres_outside_range (a := st0.reg valReg + 2) hPr03 hHpFp hHpBuf (Nat.le_trans hLo (Nat.le_add_right _ 2)) (Nat.lt_of_lt_of_le (Nat.add_lt_add_left (by decide : 2 < 3) _) hHi)]
                            exact pres_repr_outside hPayR hPr04 hHpFp hHpBuf
                          have hBufEq4 : ∀ j < nWords, s4.mem (buf + j) = s3.mem (buf + j) := fun j hj =>
                            pres_buf_frame (by rw [← hfp3']; exact h4.pres (sc_lt hMax)) (Nat.le_refl _) hDisj hj
                          refine exec_weaken (ih inner (by simp [WireSchema.size]) hC4 h4.fn h4.pc hSFit
                            add_lt_add (lt_add hb) (lt_add hp') (add_ne_r hp') hbne (sc_max_add hMax) hFr4 (by rw [h4.cs, hcs3, hB.cs, h2.cs, h1.cs]; exact hCS)
                            hLo1 hLoHp hHpFit (by rw [hfp4]; exact hHpFp) hHpBuf hBufFit (by rw [hfp4]; exact hDisj)
                            ((h4.regNe bufReg (r_ne_add hb)).trans ((hRg3 bufReg (lt_add hb) hbne).trans ((hB.reg bufReg).trans ((hs2_lt bufReg hb).trans hRb))))
                            ((h4.regNe posReg (r_ne_add hp')).trans h3P) hPay4 hEi
                            (by simp only [List.length_cons] at hPosF; rwa [enc_pos_add1])
                            (by simp only [List.length_cons] at hPosLe; rwa [enc_pos_add1])
                            (fun j hj => by rw [hBufEq4 j hj]; exact hF3 j hj)
                            (fun k hk1 hk2 => by rw [memBit, hBufEq4 _ (div_lt_nw hk2 (Nat.le_refl _))]; exact hZ3 k hk1 hk2))
                            (Nat.le_refl _) (Nat.le_refl _) fun st1 h_pat_ => by
                              rcases h_pat_ with ⟨hhp, hBk, hPr, hRg, hP, hF, hZ, hSl, hOld⟩
                              exact ⟨by rw [hhp, h4.hp, hhp3, hB.hp, h2.hp, h1.hp], by rw [hBk, h4.bank0, hBk3, hB.bank0, h2.bank0, h1.bank0],
                               presOutside2_trans hPr04 (by rw [← hfp4]; exact hPr),
                               fun r hr hne => (hRg r (lt_add hr) hne).trans ((h4.regNe r (r_ne_add hr)).trans ((hRg3 r (lt_add hr) hne).trans ((hB.reg r).trans (hs2_lt r hr)))),
                               by simp only [List.length_cons]; rw [hP, enc_pos_add1], hF,
                               by rw [enc_pos_add1] at hZ; rw [List.length_cons]; exact hZ,
                               bufSliceEq_cons (by rw [hOld pos0 (Nat.lt_succ_self pos0), memBit, hBufEq4 _ (div_lt_nw (enc_lt_of_1_le (by simp) hPosLe) (Nat.le_refl _))]; change memBit w s3.mem buf pos0 = _; rw [hB3]; rfl) hSl,
                               fun k hk => by
                                 have hDiv : k / w < nWords := div_lt_nw_add hk hPosLe
                                 rw [hOld k (Nat.lt_succ_of_lt hk), memBit, hBufEq4 _ hDiv]; change memBit w s3.mem buf k = _
                                 rw [hOld3 k hk, hB.mem, memBit, hBufEq2 _ hDiv]; rfl⟩)
                        (by simp only [List.length_cons]; exact enc_opt_some_step)
                        (Nat.le_refl _) (fun _ h => h)
      | _ => simp [encode] at hEnc
  | sum a b =>
      intro fnId basePC valReg bufReg posReg scratch maxR lo hp buf pos0 nWords v bits st0 hC hFn hPC hSFit hv hb hp' hvne hbne hMax hFr hCS hLo1 hLoHp hHpFit hHpFp hHpBuf hBufFit hDisj hRb hRp hRepr hEnc hPosF hPosLe hFits hZero
      cases v with
      | tagged t pay =>
          obtain ⟨hLo, hHi, _, hTag, _, hPayR⟩ := ReprFVal.tagged_iff.mp hRepr
          dsimp only [encScratchRegs, encStepBase, encStepPerBit] at hMax ⊢
          dsimp only [SchemaFitsW, WireSchema.fitsW] at hSFit
          have ht01 : (t = 0 ∧ ∃ ba, encode a pay = some ba ∧ bits = false :: ba) ∨
              (t = 1 ∧ ∃ bb, encode b pay = some bb ∧ bits = true :: bb) := by
            cases t with
            | zero =>
                simp only [encode] at hEnc
                cases hEa : encode a pay with | none => rw [hEa] at hEnc; simp at hEnc | some ba => rw [hEa] at hEnc; simp at hEnc; exact Or.inl ⟨rfl, ba, rfl, hEnc.symm⟩
            | succ t' =>
                cases t' with
                | zero =>
                    change encode (.sum a b) (.tagged 1 pay) = some bits at hEnc
                    simp only [encode] at hEnc
                    cases hEb : encode b pay with | none => rw [hEb] at hEnc; simp at hEnc | some bb => rw [hEb] at hEnc; simp at hEnc; exact Or.inr ⟨rfl, bb, rfl, hEnc.symm⟩
                | succ _ => simp [encode] at hEnc
          have htLe1 : t ≤ 1 := by rcases ht01 with ⟨rfl, _⟩ | ⟨rfl, _⟩ <;> decide
          have hBitsPos : 1 ≤ bits.length := by rcases ht01 with ⟨_, _, _, rfl⟩ | ⟨_, _, _, rfl⟩ <;> simp
          refine exec_weaken (s_load (maxR := maxR) (k2 := 27 + max (encStepBase a) (encStepBase b) + max (encStepPerBit a) (encStepPerBit b) * bits.length) (h2 := 0)
            hC hFn hPC hFr (cs_le hCS) (sc_lt0 hMax) (r_lt hMax hv) (enc_hp_fit (by decide : 1 < 3) hHi hHpFit) fun s1 h1 hFr1 _ hC1 => ?_)
            add1_l2 (Nat.le_refl _) (fun _ h => h)
          have hBufEq1 : ∀ j < nWords, s1.mem (buf + j) = st0.mem (buf + j) := fun j hj => pres_buf_frame (h1.pres (sc_lt0 hMax)) (Nat.le_refl _) hDisj hj
          refine exec_weaken (s_seq (maxR := maxR) (k1 := 22) (h1 := 0) (k2 := 5 + max (encStepBase a) (encStepBase b) + max (encStepPerBit a) (encStepPerBit b) * bits.length) (h2 := 0)
            hC1 hFr1 (by rw [h1.cs]; exact cs_le hCS)
            (fun hCW => exec_call_writeBit (buf := buf) (pos := pos0) (bitVal := t) (nWords := nWords)
              hRT.writeBit hw hCW h1.fn h1.pc hFr1 (sc_max_shift_le hMax) (by rw [h1.cs]; exact hCS) (lt_add hb) (lt_add hp') sc_lt_add
              hBufFit (by rw [h1.fp]; exact hDisj) ((h1.regNe bufReg (r_ne_sc hb)).trans hRb)
              ((h1.regNe posReg (r_ne_sc hp')).trans hRp) (h1.regSelf.trans hTag) htLe1
              (enc_lt_of_1_le hBitsPos hPosLe) (Nat.lt_of_le_of_lt (enc_add1_le hBitsPos (Nat.le_refl _)) hPosF)
              (fun j hj => by rw [hBufEq1 j hj]; exact hFits j hj)
              (fun k hk1 hk2 => by rw [memBit, hBufEq1 _ (div_lt_nw hk2 (Nat.le_refl _))]; exact hZero k hk1 hk2))
            fun s2 hS2 hFn2 hPC2 hfp2 hcs2 _ _ _ _ _ hFr2 hCS2 hC2 => ?_) add_l2 (Nat.le_refl _) (fun _ h => h)
          rcases hS2 with ⟨hhp2, hBk2, hPr2, hRg2, h2P, hF2, hB2, hZ2, hOld2⟩
          have hfp2' : s2.fp = st0.fp := hfp2.trans h1.fp
          have hPr02 : PresOutside2 st0.mem s2.mem st0.fp (st0.fp + maxR) buf (buf + nWords) :=
            presOutside2_trans (presOutside2_empty_right (h1.pres (sc_lt0 hMax))) (by rw [← h1.fp]; exact hPr2)
          have hs2v : s2.reg valReg = st0.reg valReg := (hRg2 valReg (lt_add hv) hvne).trans (h1.regNe valReg (r_ne_sc hv))
          refine exec_weaken (s_load (maxR := maxR) (k2 := 4 + max (encStepBase a) (encStepBase b) + max (encStepPerBit a) (encStepPerBit b) * bits.length) (h2 := 0)
            hC2 hFn2 hPC2 hFr2 hCS2 (sc_lt hMax) (r_lt hMax hv) (by rw [hs2v]; exact enc_hp_fit (by decide : 2 < 3) hHi hHpFit)
            fun s3 h3 hFr3 hCS3 hC3 => ?_) add1_l2 (Nat.le_refl _) (fun _ h => h)
          refine exec_weaken (s_const (maxR := maxR) (k2 := 3 + max (encStepBase a) (encStepBase b) + max (encStepPerBit a) (encStepPerBit b) * bits.length) (h2 := 0)
            hC3 h3.fn h3.pc hFr3 hCS3 (sc_lt hMax) (fit15 hw 0) fun s4 h4 hFr4 hCS4 hC4 => ?_) add1_l2 (Nat.le_refl _) (fun _ h => h)
          have hfp4 : s4.fp = st0.fp := by rw [h4.fp, h3.fp, hfp2']
          have hPr24 : PresOutside2 s2.mem s4.mem st0.fp (st0.fp + maxR) 0 0 :=
            presOutside2_trans (by rw [← hfp2']; exact h3.pres (sc_lt hMax)) (by rw [← hfp2', ← h3.fp]; exact h4.pres (sc_lt hMax))
          have hPr04 : PresOutside2 st0.mem s4.mem st0.fp (st0.fp + maxR) buf (buf + nWords) :=
            presOutside2_trans hPr02 (presOutside2_empty_right hPr24)
          have hBufEq4 : ∀ j < nWords, s4.mem (buf + j) = s2.mem (buf + j) := fun j hj => pres_buf_frame hPr24 (Nat.le_refl _) hDisj hj
          have hPay4 : ReprFVal w s4.mem lo hp (s4.reg (scratch + 1)) pay := by
            rw [h4.regNe (scratch + 1) add_ne_add, h3.regSelf, hs2v,
              pres_outside_range (a := st0.reg valReg + 2) hPr02 hHpFp hHpBuf (Nat.le_trans hLo (Nat.le_add_right _ 2)) (Nat.lt_of_lt_of_le (Nat.add_lt_add_left (by decide : 2 < 3) _) hHi)]
            exact pres_repr_outside hPayR hPr04 hHpFp hHpBuf
          have hs4t : s4.reg scratch = t :=
            (h4.regNe scratch sc_ne_add).trans <| (h3.regNe scratch sc_ne_add).trans <| (hRg2 scratch sc_lt_add (sc_ne_r hp')).trans (h1.regSelf.trans hTag)
          have hs4b : s4.reg bufReg = buf :=
            (h4.regNe bufReg (r_ne_add hb)).trans <| (h3.regNe bufReg (r_ne_add hb)).trans <| (hRg2 bufReg (lt_add hb) hbne).trans ((h1.regNe bufReg (r_ne_sc hb)).trans hRb)
          have hs4p : s4.reg posReg = pos0 + 1 :=
            (h4.regNe posReg (r_ne_add hp')).trans <| (h3.regNe posReg (r_ne_add hp')).trans h2P
          have hs4_lt : ∀ r < scratch, r ≠ posReg → s4.reg r = st0.reg r := fun r hr hne =>
            (h4.regNe r (r_ne_add hr)).trans <| (h3.regNe r (r_ne_add hr)).trans <| (hRg2 r (lt_add hr) hne).trans (h1.regNe r (r_ne_sc hr))
          rcases ht01 with ⟨rfl, ba, hEa, rfl⟩ | ⟨rfl, bb, hEb, rfl⟩
          · refine exec_weaken (s_iteEq_then (maxR := maxR) (kT := encStepBase a + encStepPerBit a * ba.length) (hT := 0)
              hC4 h4.fn h4.pc hFr4 hCS4 (sc_le0 hMax) (sc_le hMax) (by rw [hs4t, h4.regSelf])
              fun stT hB hFrT _ hCT => exec_weaken (ih a (sz_sum_l a b) hCT hB.fn rfl hSFit.1
                add_lt_add (lt_add hb) (lt_add hp') (add_ne_r hp') hbne (sc_max_maxL hMax) hFrT (by rw [hB.cs, h4.cs, h3.cs, hcs2, h1.cs]; exact hCS)
                hLo1 hLoHp hHpFit (by rw [hB.fp, hfp4]; exact hHpFp) hHpBuf hBufFit (by rw [hB.fp, hfp4]; exact hDisj)
                ((hB.reg bufReg).trans hs4b) ((hB.reg posReg).trans hs4p) (by rw [hB.mem, hB.reg]; exact hPay4) hEa
                (by simp only [List.length_cons] at hPosF; rwa [enc_pos_add1])
                (by simp only [List.length_cons] at hPosLe; rwa [enc_pos_add1])
                (fun j hj => by rw [hB.mem, hBufEq4 j hj]; exact hF2 j hj)
                (fun k hk1 hk2 => by rw [memBit, hB.mem, hBufEq4 _ (div_lt_nw hk2 (Nat.le_refl _))]; exact hZ2 k hk1 hk2))
                (Nat.le_refl _) (Nat.le_refl _) fun st1 h_pat_ => by
                  rcases h_pat_ with ⟨hhp, hBk, hPr, hRg, hP, hF, hZ, hSl, hOld⟩
                  exact ⟨by rw [hhp, hB.hp, h4.hp, h3.hp, hhp2, h1.hp], by rw [hBk, hB.bank0, h4.bank0, h3.bank0, hBk2, h1.bank0],
                   presOutside2_trans hPr04 (by rw [← hfp4, ← hB.fp, ← hB.mem]; exact hPr),
                   fun r hr hne => (hRg r (lt_add hr) hne).trans ((hB.reg r).trans (hs4_lt r hr hne)),
                   by simp only [List.length_cons]; rw [hP, enc_pos_add1], hF,
                   by rw [List.length_cons, ← enc_pos_add1]; exact hZ,
                   bufSliceEq_cons (by rw [hOld pos0 (Nat.lt_succ_self pos0), hB.mem, memBit, hBufEq4 _ (div_lt_nw (enc_lt_of_1_le hBitsPos hPosLe) (Nat.le_refl _))]; change memBit w s2.mem buf pos0 = _; rw [hB2]; rfl) hSl,
                   fun k hk => by
                     have hDiv : k / w < nWords := div_lt_nw_add hk hPosLe
                     rw [hOld k (Nat.lt_succ_of_lt hk), hB.mem, memBit, hBufEq4 _ hDiv]; change memBit w s2.mem buf k = _
                     rw [hOld2 k hk, memBit, hBufEq1 _ hDiv]; rfl⟩)
              (by simp only [List.length_cons]
                  exact enc_sum_step (by decide : 1 ≤ 2) (Nat.le_max_left _ _) (Nat.mul_le_mul_right _ (Nat.le_max_left _ _)))
              (Nat.le_refl _) (fun _ h => h)
          · refine exec_weaken (s_iteEq_else (maxR := maxR) (kE := encStepBase b + encStepPerBit b * bb.length) (hE := 0)
              hC4 h4.fn h4.pc hFr4 hCS4 (sc_le0 hMax) (sc_le hMax)
              (by rw [hs4t, h4.regSelf]; decide) (fun _ _ _ h => h.of_mk_pc)
              fun stE hB hFrE _ hCE => exec_weaken (ih b (sz_sum_r a b) hCE hB.fn rfl hSFit.2
                add_lt_add (lt_add hb) (lt_add hp') (add_ne_r hp') hbne (sc_max_maxR hMax) hFrE (by rw [hB.cs, h4.cs, h3.cs, hcs2, h1.cs]; exact hCS)
                hLo1 hLoHp hHpFit (by rw [hB.fp, hfp4]; exact hHpFp) hHpBuf hBufFit (by rw [hB.fp, hfp4]; exact hDisj)
                ((hB.reg bufReg).trans hs4b) ((hB.reg posReg).trans hs4p) (by rw [hB.mem, hB.reg]; exact hPay4) hEb
                (by simp only [List.length_cons] at hPosF; rwa [enc_pos_add1])
                (by simp only [List.length_cons] at hPosLe; rwa [enc_pos_add1])
                (fun j hj => by rw [hB.mem, hBufEq4 j hj]; exact hF2 j hj)
                (fun k hk1 hk2 => by rw [memBit, hB.mem, hBufEq4 _ (div_lt_nw hk2 (Nat.le_refl _))]; exact hZ2 k hk1 hk2))
                (Nat.le_refl _) (Nat.le_refl _) fun st1 h_pat_ => by
                  rcases h_pat_ with ⟨hhp, hBk, hPr, hRg, hP, hF, hZ, hSl, hOld⟩
                  exact ⟨by rw [hhp, hB.hp, h4.hp, h3.hp, hhp2, h1.hp], by rw [hBk, hB.bank0, h4.bank0, h3.bank0, hBk2, h1.bank0],
                   presOutside2_trans hPr04 (by rw [← hfp4, ← hB.fp, ← hB.mem]; exact hPr),
                   fun r hr hne => (hRg r (lt_add hr) hne).trans ((hB.reg r).trans (hs4_lt r hr hne)),
                   by simp only [List.length_cons]; rw [hP, enc_pos_add1], hF,
                   by rw [enc_pos_add1] at hZ; rw [List.length_cons]; exact hZ,
                   bufSliceEq_cons (by rw [hOld pos0 (Nat.lt_succ_self pos0), hB.mem, memBit, hBufEq4 _ (div_lt_nw (enc_lt_of_1_le hBitsPos hPosLe) (Nat.le_refl _))]; change memBit w s2.mem buf pos0 = _; rw [hB2]; rfl) hSl,
                   fun k hk => by
                     have hDiv : k / w < nWords := div_lt_nw_add hk hPosLe
                     rw [hOld k (Nat.lt_succ_of_lt hk), hB.mem, memBit, hBufEq4 _ hDiv]; change memBit w s2.mem buf k = _
                     rw [hOld2 k hk, memBit, hBufEq1 _ hDiv]; rfl⟩)
              (by simp only [List.length_cons]
                  exact enc_sum_step (by decide : 2 ≤ 2) (Nat.le_max_right _ _) (Nat.mul_le_mul_right _ (Nat.le_max_right _ _)))
              (Nat.le_refl _) (fun _ h => h)
      | _ => simp [encode] at hEnc
  | pair a b =>
      intro fnId basePC valReg bufReg posReg scratch maxR lo hp buf pos0 nWords v bits st0 hC hFn hPC hSFit hv hb hp' hvne hbne hMax hFr hCS hLo1 hLoHp hHpFit hHpFp hHpBuf hBufFit hDisj hRb hRp hRepr hEnc hPosF hPosLe hFits hZero
      cases v with
      | tuple vs =>
          cases vs with
          | nil => simp [encode] at hEnc
          | cons va rest =>
              cases rest with
              | nil => simp [encode] at hEnc
              | cons vb rest2 =>
                  cases rest2 with
                  | cons _ _ => simp [encode] at hEnc
                  | nil =>
                      simp only [encode] at hEnc
                      cases hEa : encode a va with
                      | none => rw [hEa] at hEnc; simp at hEnc
                      | some ba =>
                          rw [hEa] at hEnc
                          cases hEb : encode b vb with
                          | none => rw [hEb] at hEnc; simp at hEnc
                          | some bb =>
                              rw [hEb] at hEnc; simp only [Option.map_some, Option.some.injEq] at hEnc; subst hEnc
                              obtain ⟨hLo, hHi, _, _, _, hElems⟩ := ReprFVal.tuple_iff.mp hRepr
                              have hHi4 : st0.reg valReg + 4 ≤ hp := by simpa using hHi
                              have hVaR : ReprFVal w st0.mem lo hp (st0.mem (st0.reg valReg + 2)) va := by simpa using hElems 0 (by simp)
                              have hVbR : ReprFVal w st0.mem lo hp (st0.mem (st0.reg valReg + 3)) vb := by simpa using hElems 1 (by simp)
                              dsimp only [encScratchRegs, encStepBase, encStepPerBit] at hMax ⊢
                              dsimp only [SchemaFitsW, WireSchema.fitsW] at hSFit
                              have hLenAB : (ba ++ bb).length = ba.length + bb.length := List.length_append
                              refine exec_weaken (s_load (maxR := maxR) (k2 := 1 + encStepBase a + encStepBase b + encStepPerBit a * ba.length + encStepPerBit b * bb.length) (h2 := 0)
                                hC hFn hPC hFr (cs_le hCS) (sc_lt0 hMax) (r_lt hMax hv) (enc_hp_fit (by decide : 2 < 4) hHi4 hHpFit)
                                fun s1 h1 hFr1 _ hC1 => ?_)
                                (by rw [hLenAB]; exact enc_pair_step (Nat.le_max_left _ _) (Nat.le_max_right _ _))
                                (Nat.le_refl _) (fun _ h => h)
                              have hBufEq1 : ∀ j < nWords, s1.mem (buf + j) = st0.mem (buf + j) := fun j hj => pres_buf_frame (h1.pres (sc_lt0 hMax)) (Nat.le_refl _) hDisj hj
                              have hPr1 : PresOutside2 st0.mem s1.mem st0.fp (st0.fp + maxR) buf (buf + nWords) := presOutside2_empty_right (h1.pres (sc_lt0 hMax))
                              refine exec_weaken (s_seq (maxR := maxR) (k1 := encStepBase a + encStepPerBit a * ba.length) (h1 := 0)
                                (k2 := 1 + encStepBase b + encStepPerBit b * bb.length) (h2 := 0) hC1 hFr1 (by rw [h1.cs]; exact cs_le hCS)
                                (fun hCA => ih a (sz_pair_l a b) hCA h1.fn h1.pc hSFit.1
                                  sc_lt_add (lt_add hb) (lt_add hp') (sc_ne_r hp') hbne (sc_max_maxL hMax) hFr1 (by rw [h1.cs]; exact hCS)
                                  hLo1 hLoHp hHpFit (by rw [h1.fp]; exact hHpFp) hHpBuf hBufFit (by rw [h1.fp]; exact hDisj)
                                  ((h1.regNe bufReg (r_ne_sc hb)).trans hRb) ((h1.regNe posReg (r_ne_sc hp')).trans hRp)
                                  (by rw [h1.regSelf]; exact pres_repr_outside hVaR hPr1 hHpFp hHpBuf) hEa
                                  (Nat.lt_of_le_of_lt (Nat.add_le_add_left (by rw [hLenAB]; exact Nat.le_add_right _ _) pos0) hPosF)
                                  (Nat.le_trans (Nat.add_le_add_left (by rw [hLenAB]; exact Nat.le_add_right _ _) pos0) hPosLe)
                                  (fun j hj => by rw [hBufEq1 j hj]; exact hFits j hj)
                                  (fun k hk1 hk2 => by rw [memBit, hBufEq1 _ (div_lt_nw hk2 (Nat.le_refl _))]; exact hZero k hk1 hk2))
                                fun s2 hS2 hFn2 hPC2 hfp2 hcs2 _ _ _ _ _ hFr2 hCS2 hC2 => ?_) enc_pair_seq (Nat.le_refl _) (fun _ h => h)
                              rcases hS2 with ⟨hhp2, hBk2, hPr2, hRg2, h2P, hF2, hZ2, hSl2, hOld2⟩
                              have hfp2' : s2.fp = st0.fp := hfp2.trans h1.fp
                              have hPr02 : PresOutside2 st0.mem s2.mem st0.fp (st0.fp + maxR) buf (buf + nWords) :=
                                presOutside2_trans hPr1 (by rw [← h1.fp]; exact hPr2)
                              have hs2v : s2.reg valReg = st0.reg valReg := (hRg2 valReg (lt_add hv) hvne).trans (h1.regNe valReg (r_ne_sc hv))
                              refine exec_weaken (s_load (maxR := maxR) (k2 := encStepBase b + encStepPerBit b * bb.length) (h2 := 0)
                                hC2 hFn2 hPC2 hFr2 hCS2 (sc_lt0 hMax) (r_lt hMax hv) (by rw [hs2v]; exact enc_hp_fit (by decide : 3 < 4) hHi4 hHpFit)
                                fun s3 h3 hFr3 _ hC3 => ?_) (by rw [Nat.add_comm _ 1, ← Nat.add_assoc]) (Nat.le_refl _) (fun _ h => h)
                              have hfp3 : s3.fp = st0.fp := h3.fp.trans hfp2'
                              have hPr03 : PresOutside2 st0.mem s3.mem st0.fp (st0.fp + maxR) buf (buf + nWords) :=
                                presOutside2_trans hPr02 (presOutside2_empty_right (by rw [← hfp2']; exact h3.pres (sc_lt0 hMax)))
                              have hBufEq3 : ∀ j < nWords, s3.mem (buf + j) = s2.mem (buf + j) := fun j hj =>
                                pres_buf_frame (by rw [← hfp2']; exact h3.pres (sc_lt0 hMax)) (Nat.le_refl _) hDisj hj
                              have hVb3 : ReprFVal w s3.mem lo hp (s3.reg scratch) vb := by
                                rw [h3.regSelf, hs2v, pres_outside_range (a := st0.reg valReg + 3) hPr02 hHpFp hHpBuf (Nat.le_trans hLo (Nat.le_add_right _ 3)) (Nat.lt_of_lt_of_le (Nat.add_lt_add_left (by decide : 3 < 4) _) hHi4)]
                                exact pres_repr_outside hVbR hPr03 hHpFp hHpBuf
                              refine exec_weaken (ih b (sz_pair_r a b) hC3 h3.fn h3.pc hSFit.2
                                sc_lt_add (lt_add hb) (lt_add hp') (sc_ne_r hp') hbne (sc_max_maxR hMax) hFr3 (by rw [h3.cs, hcs2, h1.cs]; exact hCS)
                                hLo1 hLoHp hHpFit (by rw [hfp3]; exact hHpFp) hHpBuf hBufFit (by rw [hfp3]; exact hDisj)
                                ((h3.regNe bufReg (r_ne_sc hb)).trans ((hRg2 bufReg (lt_add hb) hbne).trans ((h1.regNe bufReg (r_ne_sc hb)).trans hRb)))
                                ((h3.regNe posReg (r_ne_sc hp')).trans h2P) hVb3 hEb
                                (by rwa [Nat.add_assoc, ← hLenAB]) (by rw [Nat.add_assoc, ← hLenAB]; exact hPosLe)
                                (fun j hj => by rw [hBufEq3 j hj]; exact hF2 j hj)
                                (fun k hk1 hk2 => by rw [memBit, hBufEq3 _ (div_lt_nw hk2 (Nat.le_refl _))]; exact hZ2 k hk1 hk2))
                                (Nat.le_refl _) (Nat.le_refl _) fun st1 h_pat_ => by
                                  rcases h_pat_ with ⟨hhp, hBk, hPr, hRg, hP, hF, hZ, hSl, hOld⟩
                                  exact ⟨by rw [hhp, h3.hp, hhp2, h1.hp], by rw [hBk, h3.bank0, hBk2, h1.bank0],
                                   presOutside2_trans hPr03 (by rw [← hfp3]; exact hPr),
                                   fun r hr hne => (hRg r (lt_add hr) hne).trans ((h3.regNe r (r_ne_sc hr)).trans ((hRg2 r (lt_add hr) hne).trans (h1.regNe r (r_ne_sc hr)))),
                                   by rw [hLenAB, ← Nat.add_assoc]; exact hP, hF, by rw [hLenAB, ← Nat.add_assoc]; exact hZ,
                                   bufSliceEq_append (fun k hk => by
                                     rw [hOld (pos0 + k) (Nat.add_lt_add_left hk pos0), memBit, hBufEq3 _ (div_lt_nw_mid (Nat.lt_of_lt_of_le hk (by rw [hLenAB]; exact Nat.le_add_right _ _)) hPosLe)]
                                     change memBit w s2.mem buf (pos0 + k) = _; exact hSl2 k hk) hSl,
                                   fun k hk => by
                                     have hDiv : k / w < nWords := div_lt_nw_add hk hPosLe
                                     rw [hOld k (Nat.lt_of_lt_of_le hk (Nat.le_add_right pos0 _)), memBit, hBufEq3 _ hDiv]; change memBit w s2.mem buf k = _
                                     rw [hOld2 k hk, memBit, hBufEq1 _ hDiv]; rfl⟩
      | _ => simp [encode] at hEnc
  | list elem =>
      intro fnId basePC valReg bufReg posReg scratch maxR lo hp buf pos0 nWords v bits st0 hC hFn hPC hSFit hv hb hp' hvne hbne hMax hFr hCS hLo1 hLoHp hHpFit hHpFp hHpBuf hBufFit hDisj hRb hRp hRepr hEnc hPosF hPosLe hFits hZero
      cases v with
      | list xs =>
          simp only [encode] at hEnc
          dsimp only [encScratchRegs, encStepBase] at hMax ⊢
          dsimp only [SchemaFitsW, WireSchema.fitsW] at hSFit
          refine exec_weaken (s_mov (maxR := maxR) (k2 := encStepPerBit (.list elem) * (bits.length - 1) + 24) (h2 := 0)
            hC hFn hPC hFr (cs_le hCS) (sc_lt0 hMax) (r_lt hMax hv) fun s1 h1 hFr1 hCS1 hC1 => ?_)
            enc_list_step (Nat.le_refl _) (fun _ h => h)
          refine s_const (maxR := maxR) (k2 := encStepPerBit (.list elem) * (bits.length - 1) + 23) (h2 := 0)
            hC1 h1.fn h1.pc hFr1 hCS1 (sc_lt hMax) (fit15 hw 0) fun s2 h2 hFr2 hCS2 hC2 => ?_
          have hfp2 : s2.fp = st0.fp := by rw [h2.fp, h1.fp]
          have hPr12 : PresOutside2 st0.mem s2.mem st0.fp (st0.fp + maxR) 0 0 :=
            presOutside2_trans (h1.pres (sc_lt0 hMax)) (by rw [← h1.fp]; exact h2.pres (sc_lt hMax))
          have hBufEq2 : ∀ j < nWords, s2.mem (buf + j) = st0.mem (buf + j) := fun j hj => pres_buf_frame hPr12 (Nat.le_refl _) hDisj hj
          have hs2_lt : ∀ r < scratch, s2.reg r = st0.reg r := fun r hr => (h2.regNe r (r_ne_add hr)).trans (h1.regNe r (r_ne_sc hr))
          refine s_seq (maxR := maxR) (k1 := encStepPerBit (.list elem) * (bits.length - 1) + 1) (h1 := 0) (k2 := 22) (h2 := 0)
            hC2 hFr2 hCS2
            (fun hCL => exec_encListLoop (elem := elem) (xs := xs) (bits := bits) hRT.writeBit hw
              (fun hCE hFnE hPCE hFrE hCSE hHpFpE hDisjE hRbE hRpE hReprE hEncE hPosFE hPosLeE hFitsE hZeroE =>
                ih elem (by simp [WireSchema.size]) hCE hFnE hPCE hSFit add_lt_add (lt_add hb) (lt_add hp') (add_ne_r hp') hbne
                  (sc_max_add hMax) hFrE hCSE hLo1 hLoHp hHpFit hHpFpE hHpBuf hBufFit hDisjE hRbE hRpE hReprE hEncE hPosFE hPosLeE hFitsE hZeroE)
              hCL h2.fn h2.pc hb hp' hbne (sc_max_add hMax) hFr2 (by rw [h2.cs, h1.cs]; exact hCS) hLo1 hHpFit
              (by rw [hfp2]; exact hHpFp) hHpBuf hBufFit (by rw [hfp2]; exact hDisj)
              ⟨h2.regSelf, (hs2_lt bufReg hb).trans hRb, (hs2_lt posReg hp').trans hRp⟩
              (by rw [h2.regNe scratch sc_ne_add, h1.regSelf]; exact pres_repr_outside hRepr (presOutside2_empty_right hPr12) hHpFp hHpBuf)
              hEnc hPosF hPosLe (fun j hj => by rw [hBufEq2 j hj]; exact hFits j hj)
              (fun k hk1 hk2 => by rw [memBit, hBufEq2 _ (div_lt_nw hk2 (Nat.le_refl _))]; exact hZero k hk1 hk2))
            fun s3 hS3 hFn3 hPC3 hfp3 hcs3 _ _ _ _ _ hFr3 _ hC3 => ?_
          rcases hS3 with ⟨hhp3, hBk3, hPr3, hRg3, h3Sc1, h3P, hF3, hZ3, hSl3, hLast, hPos1, hOld3⟩
          have hfp3' : s3.fp = st0.fp := hfp3.trans hfp2
          refine exec_weaken (exec_call_writeBit (buf := buf) (pos := pos0 + (bits.length - 1)) (bitVal := 0) (nWords := nWords)
            hRT.writeBit hw hC3 hFn3 hPC3 hFr3 (sc_max_shift_le hMax) (by rw [hcs3, h2.cs, h1.cs]; exact hCS)
            (lt_add hb) (lt_add hp') add_lt_add hBufFit (by rw [hfp3']; exact hDisj)
            ((hRg3 bufReg hb hbne).trans ((hs2_lt bufReg hb).trans hRb)) h3P h3Sc1 (by decide)
            (enc_lt_sub1_pos hPos1 hPosLe) (by rwa [enc_sub1_add1 hPos1]) hF3 hZ3)
            (Nat.le_refl _) (Nat.le_refl _) fun st1 h_pat_ => by
              rcases h_pat_ with ⟨hhp, hBk, hPr, hRg, hP, hF, hB, hZ, hOld⟩
              exact ⟨by rw [hhp, hhp3, h2.hp, h1.hp], by rw [hBk, hBk3, h2.bank0, h1.bank0],
               presOutside2_trans (presOutside2_empty_right hPr12) <| presOutside2_trans (by rw [← hfp2]; exact hPr3) (by rw [← hfp3']; exact hPr),
               fun r hr hne => (hRg r (lt_add hr) hne).trans ((hRg3 r hr hne).trans (hs2_lt r hr)),
               by rw [hP, enc_sub1_add1 hPos1], hF, by rwa [← enc_sub1_add1 hPos1],
               by have hEqBits : bits = bits.dropLast ++ [false] := by
                    have hne : bits ≠ [] := by intro h; rw [h] at hPos1; simp at hPos1
                    have hgl : bits.getLast hne = false := by
                      rw [List.getLast?_eq_some_getLast hne] at hLast; exact Option.some.inj hLast
                    conv_lhs => rw [← List.dropLast_append_getLast hne, hgl]
                  conv_rhs => rw [hEqBits]
                  refine bufSliceEq_append (fun k hk => ?_) ?_
                  · rw [hOld (pos0 + k) (Nat.add_lt_add_left (by simpa only [List.length_dropLast] using hk) pos0)]; exact hSl3 k hk
                  · rw [List.length_dropLast]; exact bufSliceEq_cons (by simpa using hB) (bufSliceEq_nil _ _ _ _),
               fun k hk => by
                 rw [hOld k (Nat.lt_of_lt_of_le hk (Nat.le_add_right pos0 _)), hOld3 k hk, memBit, hBufEq2 _ (div_lt_nw_add hk hPosLe)]; rfl⟩
      | _ => simp [encode] at hEnc
  | natTagged branches =>
      intro fnId basePC valReg bufReg posReg scratch maxR lo hp buf pos0 nWords v bits st0 hC hFn hPC hSFit hv hb hp' hvne hbne hMax hFr hCS hLo1 hLoHp hHpFit hHpFp hHpBuf hBufFit hDisj hRb hRp hRepr hEnc hPosF hPosLe hFits hZero
      cases v with
      | tagged t pay =>
          simp only [encode, encodeBranch_eq] at hEnc
          cases hGet : branches[t]? with
          | none => rw [hGet] at hEnc; simp at hEnc
          | some s_t =>
              rw [hGet] at hEnc; dsimp only at hEnc
              cases hEv : encode s_t pay with
              | none => rw [hEv] at hEnc; simp at hEnc
              | some bv =>
                  rw [hEv] at hEnc; simp only [Option.map_some, Option.some.injEq] at hEnc; subst hEnc
                  obtain ⟨hLo, hHi, _, hTag, hFitT, hPayR⟩ := ReprFVal.tagged_iff.mp hRepr
                  dsimp only [encScratchRegs, encStepBase, encStepPerBit] at hMax ⊢
                  dsimp only [SchemaFitsW, WireSchema.fitsW] at hSFit
                  have hLenTB : (BitCodec.encode t ++ bv).length = (BitCodec.encode t).length + bv.length := List.length_append
                  refine exec_weaken (s_load (maxR := maxR)
                    (k2 := 14 + 3 * branches.length + encStepBaseBranches branches + 11 * (BitCodec.encode t).length + encStepPerBitBranches branches * bv.length)
                    (h2 := 0) hC hFn hPC hFr (cs_le hCS) (sc_lt0 hMax) (r_lt hMax hv) (enc_hp_fit (by decide : 1 < 3) hHi hHpFit)
                    fun s1 h1 hFr1 _ hC1 => ?_)
                    (by rw [hLenTB]; exact enc_nt_step (Nat.le_max_left _ _) (Nat.le_max_right _ _))
                    (Nat.le_refl _) (fun _ h => h)
                  have hBufEq1 : ∀ j < nWords, s1.mem (buf + j) = st0.mem (buf + j) := fun j hj => pres_buf_frame (h1.pres (sc_lt0 hMax)) (Nat.le_refl _) hDisj hj
                  have hPr1 : PresOutside2 st0.mem s1.mem st0.fp (st0.fp + maxR) buf (buf + nWords) := presOutside2_empty_right (h1.pres (sc_lt0 hMax))
                  refine exec_weaken (s_seq (maxR := maxR) (k1 := 11 * (BitCodec.encode t).length + 13) (h1 := 0)
                    (k2 := 1 + 3 * branches.length + encStepBaseBranches branches + encStepPerBitBranches branches * bv.length) (h2 := 0)
                    hC1 hFr1 (by rw [h1.cs]; exact cs_le hCS)
                    (fun hCN => exec_call_encNat (val := t) (buf := buf) (pos := pos0) (nWords := nWords)
                      hRT.encNat hw hCN h1.fn h1.pc hFr1 (sc_max_shift_le hMax) (by rw [h1.cs]; exact hCS) sc_lt_add (lt_add hb) (lt_add hp')
                      hBufFit (by rw [h1.fp]; exact hDisj) (h1.regSelf.trans hTag)
                      ((h1.regNe bufReg (r_ne_sc hb)).trans hRb) ((h1.regNe posReg (r_ne_sc hp')).trans hRp)
                      hFitT (Nat.lt_of_le_of_lt (Nat.add_le_add_left (by rw [hLenTB]; exact Nat.le_add_right _ _) pos0) hPosF)
                      (Nat.le_trans (Nat.add_le_add_left (by rw [hLenTB]; exact Nat.le_add_right _ _) pos0) hPosLe)
                      (fun j hj => by rw [hBufEq1 j hj]; exact hFits j hj)
                      (fun k hk1 hk2 => by rw [memBit, hBufEq1 _ (div_lt_nw hk2 (Nat.le_refl _))]; exact hZero k hk1 hk2))
                    fun s2 hS2 hFn2 hPC2 hfp2 hcs2 _ _ _ _ _ hFr2 hCS2 hC2 => ?_) enc_nt_seq (Nat.le_refl _) (fun _ h => h)
                  rcases hS2 with ⟨hhp2, hBk2, hPr2, hRg2, h2P, hF2, hZ2, hSl2, hOld2⟩
                  have hfp2' : s2.fp = st0.fp := hfp2.trans h1.fp
                  have hPr02 : PresOutside2 st0.mem s2.mem st0.fp (st0.fp + maxR) buf (buf + nWords) :=
                    presOutside2_trans hPr1 (by rw [← h1.fp]; exact hPr2)
                  have hs2v : s2.reg valReg = st0.reg valReg := (hRg2 valReg (lt_add hv) hvne).trans (h1.regNe valReg (r_ne_sc hv))
                  refine exec_weaken (s_load (maxR := maxR) (k2 := 3 * branches.length + encStepBaseBranches branches + encStepPerBitBranches branches * bv.length) (h2 := 0)
                    hC2 hFn2 hPC2 hFr2 hCS2 (sc_lt hMax) (r_lt hMax hv) (by rw [hs2v]; exact enc_hp_fit (by decide : 2 < 3) hHi hHpFit)
                    fun s3 h3 hFr3 _ hC3 => ?_) (by rw [Nat.add_comm _ 1, ← Nat.add_assoc, ← Nat.add_assoc]) (Nat.le_refl _) (fun _ h => h)
                  have hfp3 : s3.fp = st0.fp := h3.fp.trans hfp2'
                  have hPr03 : PresOutside2 st0.mem s3.mem st0.fp (st0.fp + maxR) buf (buf + nWords) :=
                    presOutside2_trans hPr02 (presOutside2_empty_right (by rw [← hfp2']; exact h3.pres (sc_lt hMax)))
                  have hBufEq3 : ∀ j < nWords, s3.mem (buf + j) = s2.mem (buf + j) := fun j hj =>
                    pres_buf_frame (by rw [← hfp2']; exact h3.pres (sc_lt hMax)) (Nat.le_refl _) hDisj hj
                  have hPay3 : ReprFVal w s3.mem lo hp (s3.reg (scratch + 1)) pay := by
                    rw [h3.regSelf, hs2v, pres_outside_range (a := st0.reg valReg + 2) hPr02 hHpFp hHpBuf (Nat.le_trans hLo (Nat.le_add_right _ 2)) (Nat.lt_of_lt_of_le (Nat.add_lt_add_left (by decide : 2 < 3) _) hHi)]
                    exact pres_repr_outside hPayR hPr03 hHpFp hHpBuf
                  refine exec_weaken (exec_encBranches branches
                    (fun x hx {_ _ _ _ _} hCE hFnE hPCE hSFx hFrE hCSE hHpFpE hDisjE hRbE hRpE hReprE hEncE hPosFE hPosLeE hFitsE hZeroE =>
                      ih x (wireSchema_size_lt_of_mem hx) hCE hFnE hPCE hSFx enc_add1_lt_add21 (enc_r_lt_add21 hb) (enc_r_lt_add21 hp') (add_ne_r hp') hbne
                        (enc_sc_max_br hMax (by
                          obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.mp hx
                          exact (encStepBaseBranches_getElem? (List.getElem?_eq_getElem hi)).2.2)) hFrE hCSE hLo1 hLoHp hHpFit hHpFpE hHpBuf hBufFit hDisjE hRbE hRpE hReprE hEncE hPosFE hPosLeE hFitsE hZeroE)
                    (idx := 0) (t := t)
                    hC3 h3.fn h3.pc (by rw [Nat.zero_add]; exact hSFit.1) hSFit.2 hGet sc_lt_add add_lt_add (lt_add hb) (lt_add hp')
                    (sc_max_add hMax) hFr3 (by rw [h3.cs, hcs2, h1.cs]; exact hCS) (by rw [hfp3]; exact hHpFp) hHpBuf (by rw [hfp3]; exact hDisj)
                    (by rw [h3.regNe scratch sc_ne_add, hRg2 scratch sc_lt_add (sc_ne_r hp'), h1.regSelf, hTag, Nat.zero_add])
                    ((h3.regNe bufReg (r_ne_add hb)).trans ((hRg2 bufReg (lt_add hb) hbne).trans ((h1.regNe bufReg (r_ne_sc hb)).trans hRb)))
                    ((h3.regNe posReg (r_ne_add hp')).trans h2P) hPay3 hEv
                    (by rwa [Nat.add_assoc, ← hLenTB]) (by rw [Nat.add_assoc, ← hLenTB]; exact hPosLe)
                    (fun j hj => by rw [hBufEq3 j hj]; exact hF2 j hj)
                    (fun k hk1 hk2 => by rw [memBit, hBufEq3 _ (div_lt_nw hk2 (Nat.le_refl _))]; exact hZ2 k hk1 hk2))
                    (Nat.le_refl _) (Nat.le_refl _) fun st1 h_pat_ => by
                      rcases h_pat_ with ⟨hhp, hBk, hPr, hRg, hP, hF, hZ, hSl, hOld⟩
                      exact ⟨by rw [hhp, h3.hp, hhp2, h1.hp], by rw [hBk, h3.bank0, hBk2, h1.bank0],
                       presOutside2_trans hPr03 (by rw [← hfp3]; exact hPr),
                       fun r hr hne => (hRg r (lt_add hr) hne).trans ((h3.regNe r (r_ne_add hr)).trans ((hRg2 r (lt_add hr) hne).trans (h1.regNe r (r_ne_sc hr)))),
                       by rw [hLenTB, ← Nat.add_assoc]; exact hP, hF, by rw [hLenTB, ← Nat.add_assoc]; exact hZ,
                       bufSliceEq_append (fun k hk => by
                         rw [hOld (pos0 + k) (Nat.add_lt_add_left hk pos0), memBit, hBufEq3 _ (div_lt_nw_mid (Nat.lt_of_lt_of_le hk (by rw [hLenTB]; exact Nat.le_add_right _ _)) hPosLe)]
                         change memBit w s2.mem buf (pos0 + k) = _; exact hSl2 k hk) hSl,
                       fun k hk => by
                         have hDiv : k / w < nWords := div_lt_nw_add hk hPosLe
                         rw [hOld k (Nat.lt_of_lt_of_le hk (Nat.le_add_right pos0 _)), memBit, hBufEq3 _ hDiv]; change memBit w s2.mem buf k = _
                         rw [hOld2 k hk, memBit, hBufEq1 _ hDiv]; rfl⟩
      | _ => simp [encode] at hEnc

/-- Generic soundness, safety, framing, and linear step-bound theorem for `compileEncSchema`. -/
theorem compileEncSchema_spec {w fba csc : Nat} {prog : VMProg} {rt : WireRTIds}
    (hRT : WireRTLoaded w prog rt) (hw : 64 ≤ w) (s : WireSchema) :
    ∀ {fnId basePC valReg bufReg posReg scratch maxR lo hp buf pos0 nWords : Nat}
      {v : FVal} {bits : List Bool} {st0 : VMState},
      CodeAt prog fnId basePC (compileStmt basePC (compileEncSchema rt s valReg bufReg posReg scratch)) →
      st0.curFn = fnId → st0.pc = basePC →
      SchemaFitsW w s →
      valReg < scratch → bufReg < scratch → posReg < scratch →
      valReg ≠ posReg → bufReg ≠ posReg →
      scratch + encScratchRegs s + rtMaxRegs ≤ maxR →
      Fits w (fba + st0.fp + maxR) →
      3 * (st0.callStack.length + 1) ≤ csc →
      1 ≤ lo → lo ≤ hp → Fits w (fba + hp) →
      (hp ≤ st0.fp ∨ st0.fp + maxR ≤ lo) →
      (hp ≤ buf ∨ buf + nWords ≤ lo) →
      Fits w (fba + (buf + nWords)) →
      (buf + nWords ≤ st0.fp ∨ st0.fp + maxR ≤ buf) →
      st0.reg bufReg = buf → st0.reg posReg = pos0 →
      ReprFVal w st0.mem lo hp (st0.reg valReg) v →
      encode s v = some bits →
      Fits w (pos0 + bits.length) → pos0 + bits.length ≤ nWords * w →
      BufFits w st0.mem buf nWords → BufZeroTail w st0.mem buf pos0 nWords →
      ExecAt w fba csc prog fnId basePC (compileEncSchema rt s valReg bufReg posReg scratch) st0
        (encStepBase s + encStepPerBit s * bits.length) 0
        (fun st1 => st1.hp = st0.hp ∧ st1.bank0 = st0.bank0 ∧
          PresOutside2 st0.mem st1.mem st0.fp (st0.fp + maxR) buf (buf + nWords) ∧
          (∀ r < scratch, r ≠ posReg → st1.reg r = st0.reg r) ∧
          st1.reg posReg = pos0 + bits.length ∧
          BufFits w st1.mem buf nWords ∧ BufZeroTail w st1.mem buf (pos0 + bits.length) nWords ∧
          BufSliceEq w st1.mem buf pos0 bits ∧
          ∀ k < pos0, memBit w st1.mem buf k = memBit w st0.mem buf k) :=
  fun hC hFn hPC hSFit hv hb hp' hvne hbne hMax hFr hCS hLo1 hLoHp hHpFit hHpFp hHpBuf hBufFit hDisj hRb hRp hRepr hEnc hPosF hPosLe hFits hZero =>
    exec_weaken
      (compileEncSchema_spec_core hRT hw s hC hFn hPC hSFit hv hb hp' hvne hbne hMax hFr hCS hLo1 hLoHp hHpFit hHpFp hHpBuf hBufFit hDisj hRb hRp hRepr hEnc hPosF hPosLe hFits hZero)
      (Nat.le_refl _) (Nat.le_refl _) (fun _ h => h.toAnd)

/-! ### Decoder Soundness Helpers & `compileDecSchema_spec` -/

private theorem decRemUsed_le (w : Nat) (s : WireSchema) (bs : List Bool) :
    decRemUsed w s bs ≤ bs.length := by
  unfold decRemUsed; cases decodeW w s bs with
  | none => exact Nat.le_refl _
  | some p => exact Nat.sub_le _ _

theorem decHeap_used_le_bound (w : Nat) (s : WireSchema) (bs : List Bool) :
    decHeapBase s + decHeapPerBit s * decRemUsed w s bs ≤ decHeapBound s bs.length :=
  Nat.add_le_add_left (Nat.mul_le_mul_left _ (decRemUsed_le w s bs)) _

private theorem decodeW_nat_eq_decNatLoop (w : Nat) (bs : List Bool) :
    decodeW w .nat bs = (decNatLoop w 0 0 bs).map fun (n, rest) => (.nat n, rest) := by
  simp only [decodeW, decodeCore, decNatLoop_eq_decodeNatW]
  cases BitCodec.decode (α := Nat) bs with
  | none => rfl
  | some p => dsimp only; split_ifs <;> rfl

private theorem decRemUsed_nat_eq (w : Nat) (bs : List Bool) :
    decRemUsed w .nat bs = decNatRem w 0 0 bs := by
  unfold decRemUsed decNatRem; rw [decodeW_nat_eq_decNatLoop]
  cases decNatLoop w 0 0 bs <;> rfl

private theorem decodeW_fin_eq_decNatLoop {w bound : Nat} (bs : List Bool) (hB : Fits w bound) :
    decodeW w (.fin bound) bs =
      match decNatLoop w 0 0 bs with
      | none => none
      | some (n, rest) => if n < bound then some (.nat n, rest) else none := by
  simp only [decodeW, decodeCore, decNatLoop_eq_decodeNatW]
  cases BitCodec.decode (α := Nat) bs with
  | none => rfl
  | some p =>
      obtain ⟨n, rest⟩ := p; dsimp only
      by_cases hnw : n < 2 ^ w
      · simp only [hnw, ↓reduceIte]
      · have hnb : ¬ n < bound := fun h => hnw (Nat.lt_trans h hB)
        simp only [hnw, hnb, ↓reduceIte]

private theorem decNatRem_le_decRemUsed_fin {w bound : Nat} (bs : List Bool) (hB : Fits w bound) :
    decNatRem w 0 0 bs ≤ decRemUsed w (.fin bound) bs := by
  unfold decNatRem decRemUsed; rw [decodeW_fin_eq_decNatLoop bs hB]
  cases decNatLoop w 0 0 bs with
  | none => exact Nat.le_refl _
  | some p => dsimp only; split_ifs <;> simp

private theorem decodeW_natTagged_eq_decNatLoop {w : Nat} {branches : List WireSchema} (bs : List Bool)
    (hB : Fits w branches.length) :
    decodeW w (.natTagged branches) bs =
      match decNatLoop w 0 0 bs with
      | none => none
      | some (t, r1) =>
          match branches[t]? with
          | none => none
          | some s => (decodeW w s r1).map fun (v, r2) => (.tagged t v, r2) := by
  simp only [decodeW, decodeCore, decodeCoreBranch_eq, decNatLoop_eq_decodeNatW]
  cases BitCodec.decode (α := Nat) bs with
  | none => rfl
  | some p =>
      obtain ⟨t, r1⟩ := p; dsimp only
      by_cases htw : t < 2 ^ w
      · simp only [htw, ↓reduceIte]; cases branches[t]? <;> rfl
      · have hge : branches.length ≤ t := Nat.le_trans (Nat.le_of_lt hB) (Nat.not_lt.mp htw)
        simp only [htw, ↓reduceIte, List.getElem?_eq_none hge, Option.map_none]

private theorem decRemUsed_bytes_eq (w : Nat) (bs : List Bool) :
    decRemUsed w .bytes bs = decBytesRem bs := by
  unfold decRemUsed decBytesRem decodeW decodeCore
  change (match (MainSecurity.instBitCodecList.decodeList (α := UInt8) bs.length bs).map (fun (xs, rest) => (FVal.bytes xs, rest)) with
    | some (_, rest) => bs.length - rest.length | none => bs.length) = _
  rw [decodeList_uint8_eq_scanBytesLen]
  cases scanBytesLen bs.length bs <;> rfl

private theorem sub_add_sub_cancel' {a b c : Nat} (h1 : b ≤ a) (h2 : c ≤ b) :
    (a - b) + (b - c) = a - c := by
  rw [← Nat.add_sub_assoc h2, Nat.sub_add_cancel h1]

private theorem decBytesHeap_le (bs : List Bool) : decBytesHeap bs ≤ 2 + decBytesRem bs := by
  unfold decBytesHeap
  cases h : scanBytesLen bs.length bs with
  | none => simp
  | some p =>
      obtain ⟨cnt, rest⟩ := p; dsimp only; rw [decBytesRem_some h, Nat.add_comm cnt 2]
      exact Nat.add_le_add_left (Nat.le_trans (Nat.le_mul_of_pos_left cnt (by decide : 0 < 9)) (Nat.le_succ _)) 2

private theorem decRemUsed_fixedBytes_ge {w len : Nat} {bs : List Bool} (h : 8 * len ≤ bs.length) :
    decRemUsed w (.fixedBytes len) bs = 8 * len := by
  simp only [decRemUsed, decodeW, decodeCore, decode_fixedBytes_eq_ofFn, Nat.not_lt.mpr h, ↓reduceIte, Option.map_some, List.length_drop]
  exact Nat.sub_sub_self h

private theorem decRemUsed_opt_true (w : Nat) (inner : WireSchema) (tail : List Bool) :
    decRemUsed w (.opt inner) (true :: tail) = 1 + decRemUsed w inner tail := by
  unfold decRemUsed
  rw [show decodeW w (.opt inner) (true :: tail) = (decodeW w inner tail).map fun (v, r) => (.tagged 1 v, r) from rfl]
  cases h : decodeW w inner tail with
  | none => simp only [Option.map_none, List.length_cons]; exact Nat.add_comm _ _
  | some p =>
      obtain ⟨v, r⟩ := p
      have hle := decodeCore_len_le h
      simp only [Option.map_some, List.length_cons]; rw [Nat.sub_add_comm hle, Nat.add_comm]

private theorem decRemUsed_sum_false (w : Nat) (a b : WireSchema) (tail : List Bool) :
    decRemUsed w (.sum a b) (false :: tail) = 1 + decRemUsed w a tail := by
  unfold decRemUsed
  rw [show decodeW w (.sum a b) (false :: tail) = (decodeW w a tail).map fun (v, r) => (.tagged 0 v, r) from rfl]
  cases h : decodeW w a tail with
  | none => simp only [Option.map_none, List.length_cons]; exact Nat.add_comm _ _
  | some p =>
      obtain ⟨v, r⟩ := p
      have hle := decodeCore_len_le h
      simp only [Option.map_some, List.length_cons]; rw [Nat.sub_add_comm hle, Nat.add_comm]

private theorem decRemUsed_sum_true (w : Nat) (a b : WireSchema) (tail : List Bool) :
    decRemUsed w (.sum a b) (true :: tail) = 1 + decRemUsed w b tail := by
  unfold decRemUsed
  rw [show decodeW w (.sum a b) (true :: tail) = (decodeW w b tail).map fun (v, r) => (.tagged 1 v, r) from rfl]
  cases h : decodeW w b tail with
  | none => simp only [Option.map_none, List.length_cons]; exact Nat.add_comm _ _
  | some p =>
      obtain ⟨v, r⟩ := p
      have hle := decodeCore_len_le h
      simp only [Option.map_some, List.length_cons]; rw [Nat.sub_add_comm hle, Nat.add_comm]

private theorem decRemUsed_pair_some {w : Nat} {a b : WireSchema} {bs r1 : List Bool} {va : FVal}
    (ha : decodeW w a bs = some (va, r1)) :
    decRemUsed w a bs + decRemUsed w b r1 = decRemUsed w (.pair a b) bs := by
  have hle1 := decodeCore_len_le ha
  have hPair : decodeW w (.pair a b) bs = (decodeW w b r1).map fun (vb, r2) => (.tuple [va, vb], r2) := by
    simp only [decodeW, decodeCore] at ha ⊢; rw [ha]
  unfold decRemUsed; rw [ha, hPair]
  cases hb : decodeW w b r1 with
  | none => simp only [Option.map_none]; exact Nat.sub_add_cancel hle1
  | some p =>
      obtain ⟨vb, r2⟩ := p
      have hle2 := decodeCore_len_le hb
      simp only [Option.map_some]; exact sub_add_sub_cancel' hle1 hle2

private theorem decRemUsed_pair_none {w : Nat} {a b : WireSchema} {bs : List Bool}
    (ha : decodeW w a bs = none) :
    decRemUsed w (.pair a b) bs = decRemUsed w a bs := by
  unfold decRemUsed; rw [ha]; simp only [decodeW, decodeCore] at ha ⊢; rw [ha]

private theorem decRemUsed_natTagged_none {w : Nat} {branches : List WireSchema} {bs : List Bool}
    (hB : Fits w branches.length) (hN : decNatLoop w 0 0 bs = none) :
    decNatRem w 0 0 bs = decRemUsed w (.natTagged branches) bs := by
  unfold decNatRem decRemUsed; rw [decodeW_natTagged_eq_decNatLoop bs hB, hN]

private theorem decRemUsed_natTagged_miss {w : Nat} {branches : List WireSchema} {bs r1 : List Bool} {t : Nat}
    (hB : Fits w branches.length) (hN : decNatLoop w 0 0 bs = some (t, r1)) (hG : branches[t]? = none) :
    decNatRem w 0 0 bs ≤ decRemUsed w (.natTagged branches) bs := by
  unfold decNatRem decRemUsed; rw [decodeW_natTagged_eq_decNatLoop bs hB, hN]; dsimp only; rw [hG]
  exact Nat.sub_le _ _

private theorem decRemUsed_natTagged_some {w : Nat} {branches : List WireSchema} {bs r1 : List Bool} {t : Nat} {s : WireSchema}
    (hB : Fits w branches.length) (hN : decNatLoop w 0 0 bs = some (t, r1)) (hG : branches[t]? = some s) :
    decNatRem w 0 0 bs + decRemUsed w s r1 = decRemUsed w (.natTagged branches) bs := by
  have hle1 : r1.length ≤ bs.length := Nat.le_trans (Nat.le_add_right _ 2) (decNatLoop_len_le hN)
  unfold decNatRem decRemUsed; rw [decodeW_natTagged_eq_decNatLoop bs hB, hN]; dsimp only; rw [hG]
  cases hs : decodeW w s r1 with
  | none => dsimp only [Option.map]; rw [hs]; dsimp only; exact Nat.sub_add_cancel hle1
  | some p =>
      obtain ⟨v, r2⟩ := p
      have hle2 := decodeCore_len_le hs
      dsimp only [Option.map]; rw [hs]; dsimp only; exact sub_add_sub_cancel' hle1 hle2

private def listOutLen (w : Nat) (elem : WireSchema) (bs : List Bool) : Nat :=
  match decodeListAux (decodeW w elem) bs.length bs with
  | some (xs, _) => xs.length
  | none => 0

private theorem decodeListAux_len_add {dec : List Bool → Option (FVal × List Bool)}
    (hDec : ∀ bs v rest, dec bs = some (v, rest) → rest.length ≤ bs.length) :
    ∀ {fuel : Nat} {bs rest : List Bool} {xs : List FVal},
      decodeListAux dec fuel bs = some (xs, rest) → xs.length + 1 + rest.length ≤ bs.length := by
  intro fuel; induction fuel with
  | zero => intro _ _ _ h; simp [decodeListAux] at h
  | succ f ih =>
      intro bs rest xs h
      cases bs with
      | nil => simp [decodeListAux] at h
      | cons b tail =>
          cases b with
          | false =>
              simp only [decodeListAux, Option.some.injEq, Prod.mk.injEq] at h
              rcases h with ⟨rfl, rfl⟩; simp only [List.length_nil, List.length_cons]; rw [Nat.zero_add, Nat.add_comm]
          | true =>
              simp only [decodeListAux] at h
              cases hd : dec tail with
              | none => rw [hd] at h; simp at h
              | some p =>
                  obtain ⟨x, r1⟩ := p; rw [hd] at h; dsimp only at h
                  cases htl : decodeListAux dec f r1 with
                  | none => rw [htl] at h; simp at h
                  | some q =>
                      obtain ⟨ys, r2⟩ := q; rw [htl] at h
                      simp only [Option.map_some, Option.some.injEq, Prod.mk.injEq] at h
                      rcases h with ⟨rfl, rfl⟩
                      have h1 := hDec tail x r1 hd
                      have h2 := ih htl
                      simp only [List.length_cons]; rw [Nat.add_right_comm (ys.length + 1) 1 r2.length]
                      exact Nat.add_le_add_right (Nat.le_trans h2 h1) 1

private theorem listOutLen_le_rem (w : Nat) (elem : WireSchema) (bs : List Bool) :
    listOutLen w elem bs ≤ decRemUsed w (.list elem) bs := by
  unfold listOutLen decRemUsed
  rw [show decodeW w (.list elem) bs = (decodeListAux (decodeW w elem) bs.length bs).map fun (xs, r) => (.list xs, r) from rfl]
  cases h : decodeListAux (decodeW w elem) bs.length bs with
  | none => simp only [Option.map_none]; exact Nat.zero_le _
  | some p =>
      obtain ⟨xs, rest⟩ := p
      have hlen := decodeListAux_len_add (fun _ _ _ hd => decodeCore_len_le hd) h
      simp only [Option.map_some]
      exact Nat.le_sub_of_add_le (Nat.le_trans (Nat.add_le_add_right (Nat.le_succ _) _) hlen)

private theorem decodeListAux_true_eq (w : Nat) (elem : WireSchema) (tail : List Bool) :
    decodeListAux (decodeW w elem) (true :: tail).length (true :: tail) =
      match decodeW w elem tail with
      | none => none
      | some (x, r1) => (decodeListAux (decodeW w elem) r1.length r1).map fun (xs, r2) => (x :: xs, r2) := by
  simp only [List.length_cons, decodeListAux]
  cases hd : decodeW w elem tail with
  | none => rfl
  | some p =>
      obtain ⟨x, r1⟩ := p; dsimp only; congr 1
      exact decodeListAux_fuel_irrel (fun _ _ _ h => decodeCore_len_le h) (decodeCore_len_le hd) (Nat.le_refl _)

private theorem decRemUsed_list_true_none {w : Nat} {elem : WireSchema} {tail : List Bool}
    (hd : decodeW w elem tail = none) :
    decRemUsed w (.list elem) (true :: tail) = 1 + decRemUsed w elem tail := by
  unfold decRemUsed; rw [hd]
  rw [show decodeW w (.list elem) (true :: tail) = (decodeListAux (decodeW w elem) (true :: tail).length (true :: tail)).map fun (xs, r) => (.list xs, r) from rfl]
  rw [decodeListAux_true_eq, hd]
  simp only [Option.map_none, List.length_cons]; exact Nat.add_comm _ _

private theorem decRemUsed_list_true_some {w : Nat} {elem : WireSchema} {tail r1 : List Bool} {x : FVal}
    (hd : decodeW w elem tail = some (x, r1)) :
    decRemUsed w (.list elem) (true :: tail) = 1 + decRemUsed w elem tail + decRemUsed w (.list elem) r1 := by
  have hle1 := decodeCore_len_le hd
  unfold decRemUsed; rw [hd]
  rw [show decodeW w (.list elem) (true :: tail) = (decodeListAux (decodeW w elem) (true :: tail).length (true :: tail)).map fun (xs, r) => (.list xs, r) from rfl]
  rw [show decodeW w (.list elem) r1 = (decodeListAux (decodeW w elem) r1.length r1).map fun (xs, r) => (.list xs, r) from rfl]
  rw [decodeListAux_true_eq, hd]; dsimp only
  cases htl : decodeListAux (decodeW w elem) r1.length r1 with
  | none => simp only [Option.map_none, List.length_cons]; rw [Nat.add_assoc, Nat.sub_add_cancel hle1, Nat.add_comm]
  | some p =>
      obtain ⟨xs, r2⟩ := p
      have hle2 := decodeListAux_len_add (fun _ _ _ h => decodeCore_len_le h) htl
      have hr2 : r2.length ≤ r1.length := Nat.le_trans (Nat.le_add_left _ _) hle2
      simp only [Option.map_some, List.length_cons]
      rw [Nat.add_assoc, sub_add_sub_cancel' hle1 hr2, Nat.sub_add_comm (Nat.le_trans hr2 hle1), Nat.add_comm]

private theorem listOutLen_true_some {w : Nat} {elem : WireSchema} {tail r1 : List Bool} {x : FVal}
    (hd : decodeW w elem tail = some (x, r1)) :
    match decodeListAux (decodeW w elem) r1.length r1 with
    | some (xs, _) => listOutLen w elem (true :: tail) = 1 + xs.length ∧ listOutLen w elem r1 = xs.length
    | none => listOutLen w elem (true :: tail) = 0 ∧ listOutLen w elem r1 = 0 := by
  cases htl : decodeListAux (decodeW w elem) r1.length r1 with
  | none => unfold listOutLen; rw [decodeListAux_true_eq, hd]; dsimp only; rw [htl]; exact ⟨rfl, rfl⟩
  | some p =>
      obtain ⟨xs, r2⟩ := p; dsimp only; unfold listOutLen
      rw [decodeListAux_true_eq, hd]; dsimp only; rw [htl]
      dsimp only [Option.map]; simp only [List.length_cons]; exact ⟨Nat.add_comm _ _, trivial⟩

private theorem decStepBaseBranches_getElem? {bs : List WireSchema} {t : Nat} {s : WireSchema}
    (h : bs[t]? = some s) :
    decStepBase s ≤ decStepBaseBranches bs ∧ decStepPerBit s ≤ decStepPerBitBranches bs ∧
    decHeapBase s ≤ decHeapBaseBranches bs ∧ decHeapPerBit s ≤ decHeapPerBitBranches bs ∧
    1 + decScratchRegs s ≤ decScratchRegsBranches bs := by
  induction bs generalizing t with
  | nil => simp at h
  | cons x xs ih =>
      cases t with
      | zero =>
          simp only [List.getElem?_cons_zero, Option.some.injEq] at h; subst h
          exact ⟨Nat.le_max_left _ _, Nat.le_max_left _ _, Nat.le_max_left _ _, Nat.le_max_left _ _, Nat.le_max_left _ _⟩
      | succ t' =>
          simp only [List.getElem?_cons_succ] at h; obtain ⟨h1, h2, h3, h4, h5⟩ := ih h
          exact ⟨Nat.le_trans h1 (Nat.le_max_right _ _), Nat.le_trans h2 (Nat.le_max_right _ _),
            Nat.le_trans h3 (Nat.le_max_right _ _), Nat.le_trans h4 (Nat.le_max_right _ _),
            Nat.le_trans h5 (Nat.le_max_right _ _)⟩

private theorem reg_mk_pc (st : VMState) (pc' steps' r : Nat) :
    ({ st with pc := pc', steps := steps' } : VMState).reg r = st.reg r := rfl

private theorem pres_buf_hp {m0 m1 : Nat → Nat} {fp maxR hp0 hp1 buf nWords : Nat}
    (hP : PresOutside2 m0 m1 fp (fp + maxR) hp0 hp1)
    (hDisj : buf + nWords ≤ fp ∨ fp + maxR ≤ buf) (hHpBuf : hp1 ≤ buf ∨ buf + nWords ≤ hp0) :
    ∀ j < nWords, m1 (buf + j) = m0 (buf + j) := fun j hj =>
  hP (buf + j)
    (hDisj.elim (fun h => Or.inl (Nat.lt_of_lt_of_le (Nat.add_lt_add_left hj buf) h)) (fun h => Or.inr (Nat.le_trans h (Nat.le_add_right buf j))))
    (hHpBuf.elim (fun h => Or.inr (Nat.le_trans h (Nat.le_add_right buf j))) (fun h => Or.inl (Nat.lt_of_lt_of_le (Nat.add_lt_add_left hj buf) h)))

private theorem pres_repr_hp {w lo hp0 hp1 fp maxR ptr : Nat} {m0 m1 : Nat → Nat} {v : FVal}
    (hR : ReprFVal w m0 lo hp0 ptr v) (hP : PresOutside2 m0 m1 fp (fp + maxR) hp0 hp1)
    (hHpLe : hp0 ≤ hp1) (hDisj : hp0 ≤ fp ∨ fp + maxR ≤ lo) :
    ReprFVal w m1 lo hp1 ptr v :=
  hR.mono_hp hHpLe fun a ha1 ha2 =>
    hP a (hDisj.elim (fun h => Or.inl (Nat.lt_of_lt_of_le ha2 h)) (fun h => Or.inr (Nat.le_trans h ha1))) (Or.inl ha2)

private structure CallReadBitPost (maxR frameOff okReg bitReg posReg pos : Nat) (allBits : List Bool) (st0 st1 : VMState) : Prop where
  hp : st1.hp = st0.hp
  bank0 : st1.bank0 = st0.bank0
  pres : PresOutside2 st0.mem st1.mem st0.fp (st0.fp + maxR) 0 0
  reg : ∀ r < frameOff, r ≠ okReg → r ≠ bitReg → r ≠ posReg → st1.reg r = st0.reg r
  res : if h : pos < allBits.length then
    st1.reg okReg = 1 ∧ st1.reg bitReg = (if allBits[pos]'h then 1 else 0) ∧ st1.reg posReg = pos + 1
  else st1.reg okReg = 0 ∧ st1.reg bitReg = 0 ∧ st1.reg posReg = pos

private structure CallDecNatPost (w maxR frameOff okReg valReg posReg pos0 : Nat) (allBits : List Bool) (st0 st1 : VMState) : Prop where
  hp : st1.hp = st0.hp
  bank0 : st1.bank0 = st0.bank0
  pres : PresOutside2 st0.mem st1.mem st0.fp (st0.fp + maxR) 0 0
  reg : ∀ r < frameOff, r ≠ okReg → r ≠ valReg → r ≠ posReg → st1.reg r = st0.reg r
  res : match decNatLoop w 0 0 (allBits.drop pos0) with
    | some (n, rest) => st1.reg okReg = 1 ∧ st1.reg valReg = n ∧ st1.reg posReg = allBits.length - rest.length ∧ Fits w n
    | none => st1.reg okReg = 0

private structure CallDecFixedBitsPost (maxR frameOff okReg valReg posReg nBits pos : Nat) (allBits : List Bool) (st0 st1 : VMState) : Prop where
  hp : st1.hp = st0.hp
  bank0 : st1.bank0 = st0.bank0
  pres : PresOutside2 st0.mem st1.mem st0.fp (st0.fp + maxR) 0 0
  reg : ∀ r < frameOff, r ≠ okReg → r ≠ valReg → r ≠ posReg → st1.reg r = st0.reg r
  res : if pos + nBits ≤ allBits.length then
    st1.reg okReg = 1 ∧ st1.reg valReg = bitsToNat ((allBits.drop pos).take nBits) ∧ st1.reg posReg = pos + nBits
  else st1.reg okReg = 0 ∧ st1.reg valReg = 0 ∧ st1.reg posReg = pos

private structure CallDecBytesPost (w maxR frameOff okReg dstReg posReg pos0 : Nat) (allBits : List Bool) (st0 st1 : VMState) : Prop where
  hpLe : st0.hp ≤ st1.hp
  hpSub : st1.hp - st0.hp ≤ decBytesHeap (allBits.drop pos0)
  bank0 : st1.bank0 = st0.bank0
  pres : PresOutside2 st0.mem st1.mem st0.fp (st0.fp + maxR) st0.hp st1.hp
  reg : ∀ r < frameOff, r ≠ okReg → r ≠ dstReg → r ≠ posReg → st1.reg r = st0.reg r
  res : match BitCodec.decode (α := List UInt8) (allBits.drop pos0) with
    | some (bs, rest) =>
        st1.hp = st0.hp + bs.length + 2 ∧ st1.reg okReg = 1 ∧ st1.reg dstReg = st0.hp ∧
        st1.reg posReg = allBits.length - rest.length ∧ ReprFVal w st1.mem st0.hp st1.hp st0.hp (.bytes bs)
    | none => st1.hp = st0.hp ∧ st1.reg okReg = 0 ∧ st1.reg dstReg = 0 ∧ st1.reg posReg = pos0

private theorem exec_call_readBit {w fba csc : Nat} {prog : VMProg} {rt : WireRTIds}
    {fnId basePC maxR frameOff bufReg posReg endReg okReg bitReg buf pos nWords : Nat}
    {allBits : List Bool} {st0 : VMState}
    (hLoad : prog[rt.readBitId]? = some (compileFunc (rtReadBitBody w))) (hw : 64 ≤ w)
    (hC : CodeAt prog fnId basePC (compileStmt basePC (call3Ret3 rt.readBitId frameOff bufReg posReg endReg okReg bitReg posReg)))
    (hFn : st0.curFn = fnId) (hPC : st0.pc = basePC)
    (hFr : Fits w (fba + st0.fp + maxR)) (hMax : frameOff + rtMaxRegs ≤ maxR)
    (hCS : 3 * (st0.callStack.length + 1) ≤ csc)
    (hb : bufReg < frameOff) (hp : posReg < frameOff) (he : endReg < frameOff)
    (hok : okReg < frameOff) (hbit : bitReg < frameOff)
    (hokb : okReg ≠ bitReg) (hokp : okReg ≠ posReg) (hbp : bitReg ≠ posReg)
    (hBufFit : Fits w (fba + (buf + nWords))) (hDisj : buf + nWords ≤ st0.fp ∨ st0.fp + maxR ≤ buf)
    (hRb : st0.reg bufReg = buf) (hRp : st0.reg posReg = pos) (hRe : st0.reg endReg = allBits.length)
    (hPosLe : pos ≤ allBits.length) (hAllLen : allBits.length ≤ nWords * w) (hEndFit : Fits w allBits.length)
    (hFits : BufFits w st0.mem buf nWords) (hSlice : BufSliceEq w st0.mem buf 0 allBits) :
    ExecAt w fba csc prog fnId basePC (call3Ret3 rt.readBitId frameOff bufReg posReg endReg okReg bitReg posReg) st0 24 0
      (CallReadBitPost maxR frameOff okReg bitReg posReg pos allBits st0) := by
  let spec := rtReadBitSpec (fba := fba) (csc := csc) hLoad hw buf pos nWords allBits
  refine exec_weaken (exec_call3Ret3 (maxR := maxR) (lo2 := 0) (hi2 := 0) (kCal := 17) (hCal := 0) spec
    hC hFn hPC hFr hMax hCS hb hp he hok hbit hp hokb hokp hbp (Or.inl (Nat.zero_le _))
    (fun stA hAfp _ hAcs hPr0A hA0 hA1 hA2 => by
      have hBufEq : ∀ j < nWords, stA.mem (buf + j) = st0.mem (buf + j) := fun j hj => call_buf_eq hPr0A hDisj hMax hj
      refine ⟨⟨by rw [hAfp]; exact call_fr_sub hFr hMax, by rw [hAcs]; exact hCS, hBufFit,
        by rw [hAfp]; exact call_disj_shift hDisj hMax,
        hA0.trans hRb, hA1.trans hRp, hA2.trans hRe, hPosLe, hAllLen, hEndFit,
        fun j hj => by rw [hBufEq j hj]; exact hFits j hj,
        bufSliceEq_agree hSlice fun k hk => hBufEq _ (div_lt_nw0 hk hAllLen)⟩,
        Nat.le_refl _, Nat.le_refl _⟩)
    (fun _ _ _ _ _ hP => hP.2.1)) (Nat.le_refl _) (Nat.le_refl _)
    fun st1 h_pat_ => by
      rcases h_pat_ with ⟨_, hBk, hPr, hRg, stA, memC, hAfp, hAhp, _, hPost, _, hD0, hD1, hD2⟩
      obtain ⟨hhp, _, hRes⟩ := hPost
      refine ⟨hhp.trans hAhp, hBk, call_pres_mono2 hPr hMax, hRg, ?_⟩
      rw [hD0, hD1, hD2, ← Nat.add_zero (st0.fp + frameOff), ← hAfp]; exact hRes

private theorem exec_call_decNat {w fba csc : Nat} {prog : VMProg} {rt : WireRTIds}
    {fnId basePC maxR frameOff bufReg posReg endReg okReg valReg buf pos0 nWords : Nat}
    {allBits : List Bool} {st0 : VMState}
    (hLoad : prog[rt.decNatId]? = some (compileFunc (rtDecNatBody w))) (hw : 64 ≤ w)
    (hC : CodeAt prog fnId basePC (compileStmt basePC (call3Ret3 rt.decNatId frameOff bufReg posReg endReg okReg valReg posReg)))
    (hFn : st0.curFn = fnId) (hPC : st0.pc = basePC)
    (hFr : Fits w (fba + st0.fp + maxR)) (hMax : frameOff + rtMaxRegs ≤ maxR)
    (hCS : 3 * (st0.callStack.length + 1) ≤ csc)
    (hb : bufReg < frameOff) (hp : posReg < frameOff) (he : endReg < frameOff)
    (hok : okReg < frameOff) (hv : valReg < frameOff)
    (hokv : okReg ≠ valReg) (hokp : okReg ≠ posReg) (hvp : valReg ≠ posReg)
    (hBufFit : Fits w (fba + (buf + nWords))) (hDisj : buf + nWords ≤ st0.fp ∨ st0.fp + maxR ≤ buf)
    (hRb : st0.reg bufReg = buf) (hRp : st0.reg posReg = pos0) (hRe : st0.reg endReg = allBits.length)
    (hPosLe : pos0 ≤ allBits.length) (hAllLen : allBits.length ≤ nWords * w) (hEndFit : Fits w allBits.length)
    (hFits : BufFits w st0.mem buf nWords) (hSlice : BufSliceEq w st0.mem buf 0 allBits) :
    ExecAt w fba csc prog fnId basePC (call3Ret3 rt.decNatId frameOff bufReg posReg endReg okReg valReg posReg) st0
      (14 * decNatRem w 0 0 (allBits.drop pos0) + 29) 0
      (CallDecNatPost w maxR frameOff okReg valReg posReg pos0 allBits st0) := by
  let spec := rtDecNatSpec (fba := fba) (csc := csc) hLoad hw buf pos0 nWords allBits
  refine exec_weaken (exec_call3Ret3 (maxR := maxR) (lo2 := 0) (hi2 := 0)
    (kCal := 14 * decNatRem w 0 0 (allBits.drop pos0) + 22) (hCal := 0) spec
    hC hFn hPC hFr hMax hCS hb hp he hok hv hp hokv hokp hvp (Or.inl (Nat.zero_le _))
    (fun stA hAfp _ hAcs hPr0A hA0 hA1 hA2 => by
      have hBufEq : ∀ j < nWords, stA.mem (buf + j) = st0.mem (buf + j) := fun j hj => call_buf_eq hPr0A hDisj hMax hj
      refine ⟨⟨by rw [hAfp]; exact call_fr_sub hFr hMax, by rw [hAcs]; exact hCS, hBufFit,
        by rw [hAfp]; exact call_disj_shift hDisj hMax,
        hA0.trans hRb, hA1.trans hRp, hA2.trans hRe, hPosLe, hAllLen, hEndFit,
        fun j hj => by rw [hBufEq j hj]; exact hFits j hj,
        bufSliceEq_agree hSlice fun k hk => hBufEq _ (div_lt_nw0 hk hAllLen)⟩,
        Nat.le_refl _, Nat.le_refl _⟩)
    (fun _ _ _ _ _ hP => hP.2.1)) add_l_r (Nat.le_refl _)
    fun st1 h_pat_ => by
      rcases h_pat_ with ⟨_, hBk, hPr, hRg, stA, memC, hAfp, hAhp, _, hPost, _, hD0, hD1, hD2⟩
      obtain ⟨hhp, _, hRes⟩ := hPost
      refine ⟨hhp.trans hAhp, hBk, call_pres_mono2 hPr hMax, hRg, ?_⟩
      cases hL : decNatLoop w 0 0 (allBits.drop pos0) with
      | none => rw [hL] at hRes; rw [hD0, ← Nat.add_zero (st0.fp + frameOff), ← hAfp]; exact hRes
      | some p =>
          rw [hL] at hRes; rcases hRes with ⟨r0, r1, r2, hF⟩
          rw [hD0, hD1, hD2, ← Nat.add_zero (st0.fp + frameOff), ← hAfp]; exact ⟨r0, r1, r2, hF⟩

private theorem exec_call_decFixedBits {w fba csc : Nat} {prog : VMProg} {rt : WireRTIds}
    {fnId basePC maxR frameOff nReg bufReg posReg endReg okReg valReg nBits buf pos nWords : Nat}
    {allBits : List Bool} {st0 : VMState}
    (hLoad : prog[rt.decFixedBitsId]? = some (compileFunc (rtDecFixedBitsBody w))) (hw : 64 ≤ w)
    (hC : CodeAt prog fnId basePC (compileStmt basePC (call4Ret3 rt.decFixedBitsId frameOff nReg bufReg posReg endReg okReg valReg posReg)))
    (hFn : st0.curFn = fnId) (hPC : st0.pc = basePC)
    (hFr : Fits w (fba + st0.fp + maxR)) (hMax : frameOff + rtMaxRegs ≤ maxR)
    (hCS : 3 * (st0.callStack.length + 1) ≤ csc)
    (hn : nReg < frameOff) (hb : bufReg < frameOff) (hp : posReg < frameOff) (he : endReg < frameOff)
    (hok : okReg < frameOff) (hv : valReg < frameOff)
    (hokv : okReg ≠ valReg) (hokp : okReg ≠ posReg) (hvp : valReg ≠ posReg)
    (hBufFit : Fits w (fba + (buf + nWords))) (hDisj : buf + nWords ≤ st0.fp ∨ st0.fp + maxR ≤ buf)
    (hRn : st0.reg nReg = nBits) (hRb : st0.reg bufReg = buf) (hRp : st0.reg posReg = pos) (hRe : st0.reg endReg = allBits.length)
    (hnw : nBits ≤ w) (hPosLe : pos ≤ allBits.length) (hAllLen : allBits.length ≤ nWords * w) (hEndFit : Fits w allBits.length)
    (hFits : BufFits w st0.mem buf nWords) (hSlice : BufSliceEq w st0.mem buf 0 allBits) :
    ExecAt w fba csc prog fnId basePC (call4Ret3 rt.decFixedBitsId frameOff nReg bufReg posReg endReg okReg valReg posReg) st0
      (12 * (if pos + nBits ≤ allBits.length then nBits else 0) + 20) 0
      (CallDecFixedBitsPost maxR frameOff okReg valReg posReg nBits pos allBits st0) := by
  let spec := rtDecFixedBitsSpec (fba := fba) (csc := csc) hLoad hw nBits buf pos nWords allBits
  refine exec_weaken (exec_call4Ret3 (maxR := maxR) (lo2 := 0) (hi2 := 0)
    (kCal := 12 * (if pos + nBits ≤ allBits.length then nBits else 0) + 12) (hCal := 0) spec
    hC hFn hPC hFr hMax hCS hn hb hp he hok hv hp hokv hokp hvp (Or.inl (Nat.zero_le _))
    (fun stA hAfp _ hAcs hPr0A hA0 hA1 hA2 hA3 => by
      have hBufEq : ∀ j < nWords, stA.mem (buf + j) = st0.mem (buf + j) := fun j hj => call_buf_eq hPr0A hDisj hMax hj
      refine ⟨⟨by rw [hAfp]; exact call_fr_sub hFr hMax, by rw [hAcs]; exact hCS, hBufFit,
        by rw [hAfp]; exact call_disj_shift hDisj hMax,
        hA0.trans hRn, hA1.trans hRb, hA2.trans hRp, hA3.trans hRe, hnw, hPosLe, hAllLen, hEndFit,
        fun j hj => by rw [hBufEq j hj]; exact hFits j hj,
        bufSliceEq_agree hSlice fun k hk => hBufEq _ (div_lt_nw0 hk hAllLen)⟩,
        Nat.le_refl _, Nat.le_refl _⟩)
    (fun _ _ _ _ _ hP => hP.2.1)) add_l_r (Nat.le_refl _)
    fun st1 h_pat_ => by
      rcases h_pat_ with ⟨_, hBk, hPr, hRg, stA, memC, hAfp, hAhp, _, hPost, _, hD0, hD1, hD2⟩
      obtain ⟨hhp, _, hRes⟩ := hPost
      refine ⟨hhp.trans hAhp, hBk, call_pres_mono2 hPr hMax, hRg, ?_⟩
      rw [hD0, hD1, hD2, ← Nat.add_zero (st0.fp + frameOff), ← hAfp]; exact hRes

private theorem exec_call_decBytes {w fba csc : Nat} {prog : VMProg} {rt : WireRTIds}
    {fnId basePC maxR frameOff bufReg posReg endReg okReg dstReg buf pos0 nWords : Nat}
    {allBits : List Bool} {st0 : VMState}
    (hLoad : prog[rt.decBytesId]? = some (compileFunc (rtDecBytesBody w))) (hw : 64 ≤ w)
    (hC : CodeAt prog fnId basePC (compileStmt basePC (call3Ret3 rt.decBytesId frameOff bufReg posReg endReg okReg dstReg posReg)))
    (hFn : st0.curFn = fnId) (hPC : st0.pc = basePC)
    (hFr : Fits w (fba + st0.fp + maxR)) (hMax : frameOff + rtMaxRegs ≤ maxR)
    (hCS : 3 * (st0.callStack.length + 1) ≤ csc)
    (hb : bufReg < frameOff) (hp : posReg < frameOff) (he : endReg < frameOff)
    (hok : okReg < frameOff) (hd : dstReg < frameOff)
    (hokd : okReg ≠ dstReg) (hokp : okReg ≠ posReg) (hdp : dstReg ≠ posReg)
    (hBufFit : Fits w (fba + (buf + nWords))) (hDisj : buf + nWords ≤ st0.fp ∨ st0.fp + maxR ≤ buf)
    (hHpFit : Fits w (fba + (st0.hp + decBytesHeap (allBits.drop pos0))))
    (hHpFp : st0.hp + decBytesHeap (allBits.drop pos0) ≤ st0.fp ∨ st0.fp + maxR ≤ st0.hp)
    (hHpBuf : st0.hp + decBytesHeap (allBits.drop pos0) ≤ buf ∨ buf + nWords ≤ st0.hp)
    (hRb : st0.reg bufReg = buf) (hRp : st0.reg posReg = pos0) (hRe : st0.reg endReg = allBits.length)
    (hPosLe : pos0 ≤ allBits.length) (hAllLen : allBits.length ≤ nWords * w) (hEndFit : Fits w allBits.length)
    (hFits : BufFits w st0.mem buf nWords) (hSlice : BufSliceEq w st0.mem buf 0 allBits) :
    ExecAt w fba csc prog fnId basePC (call3Ret3 rt.decBytesId frameOff bufReg posReg endReg okReg dstReg posReg) st0
      (14 * decBytesRem (allBits.drop pos0) + 50) (decBytesHeap (allBits.drop pos0))
      (CallDecBytesPost w maxR frameOff okReg dstReg posReg pos0 allBits st0) := by
  let hB := decBytesHeap (allBits.drop pos0)
  let spec := rtDecBytesSpec (fba := fba) (csc := csc) hLoad hw buf pos0 nWords allBits
  refine exec_weaken (exec_call3Ret3 (maxR := maxR) (lo2 := st0.hp) (hi2 := st0.hp + hB)
    (kCal := 14 * decBytesRem (allBits.drop pos0) + 43) (hCal := hB) spec
    hC hFn hPC hFr hMax hCS hb hp he hok hd hp hokd hokp hdp
    (call_disj_frame hHpFp hMax)
    (fun stA hAfp hAhp hAcs hPr0A hA0 hA1 hA2 => by
      have hBufEq : ∀ j < nWords, stA.mem (buf + j) = st0.mem (buf + j) := fun j hj => call_buf_eq hPr0A hDisj hMax hj
      refine ⟨⟨by rw [hAfp]; exact call_fr_sub hFr hMax, by rw [hAcs]; exact hCS, hBufFit,
        by rw [hAfp]; exact call_disj_shift hDisj hMax,
        by rw [hAhp]; exact hHpFit,
        by rw [hAfp, hAhp]; exact call_disj_shift hHpFp hMax,
        by rw [hAhp]; exact hHpBuf,
        hA0.trans hRb, hA1.trans hRp, hA2.trans hRe, hPosLe, hAllLen, hEndFit,
        fun j hj => by rw [hBufEq j hj]; exact hFits j hj,
        bufSliceEq_agree hSlice fun k hk => hBufEq _ (div_lt_nw0 hk hAllLen)⟩,
        Nat.le_refl _, Nat.le_refl _⟩)
    (fun stA _ _ hAhp _ hP => by rw [← hAhp]; exact hP.1)) add_l_r (Nat.le_refl _)
    fun st1 h_pat_ => by
      rcases h_pat_ with ⟨hhpLe, hBk, hPr, hRg, stA, memC, hAfp, hAhp, _, hPost, hPrC1, hD0, hD1, hD2⟩
      obtain ⟨_, hRes⟩ := hPost
      have hScanEq : BitCodec.decode (α := List UInt8) (allBits.drop pos0) =
          (scanBytesLen (allBits.drop pos0).length (allBits.drop pos0)).map fun (len, rest) =>
            (List.ofFn (fun i : Fin len => UInt8.ofNat (bitsToNat (((allBits.drop pos0).drop (9 * i.val + 1)).take 8))), rest) :=
        decodeList_uint8_eq_scanBytesLen (allBits.drop pos0).length (allBits.drop pos0)
      have hHpEqB : st1.hp = st0.hp + hB := by
        dsimp only [hB, decBytesHeap]; rw [hScanEq] at hRes
        cases hS : scanBytesLen (allBits.drop pos0).length (allBits.drop pos0) with
        | none => rw [hS] at hRes; simp only [Option.map_none] at hRes; exact hRes.1.trans hAhp
        | some p =>
            obtain ⟨cnt, rest⟩ := p; rw [hS] at hRes
            simp only [Option.map_some, List.length_ofFn] at hRes
            dsimp only; rw [hRes.1, hAhp, Nat.add_assoc]
      refine ⟨hhpLe, by rw [hHpEqB, Nat.add_sub_cancel_left], hBk,
        by rw [hHpEqB]; exact call_pres_mono2 hPr hMax, hRg, ?_⟩
      cases hDec : BitCodec.decode (α := List UInt8) (allBits.drop pos0) with
      | none =>
          rw [hDec] at hRes; obtain ⟨hhp1, r0, r1, r2⟩ := hRes
          rw [hD0, hD1, hD2, ← Nat.add_zero (st0.fp + frameOff), ← hAfp]
          exact ⟨hhp1.trans hAhp, r0, r1, r2⟩
      | some p =>
          obtain ⟨bs, rest⟩ := p; rw [hDec] at hRes; obtain ⟨hhp1, r0, r1, r2, hReprC⟩ := hRes
          rw [hAhp] at hhp1 r1 hReprC
          rw [hD0, hD1, hD2, ← Nat.add_zero (st0.fp + frameOff), ← hAfp]
          refine ⟨hhp1, r0, r1, r2, hReprC.agree (fun a ha1 ha2 => ?_) (Nat.le_refl _)⟩
          exact hPrC1 a (disj_out_fp (call_disj_frame hHpFp hMax) ha1 (by rwa [← hHpEqB])) (Or.inr (Nat.zero_le _))

private theorem decNatLoop_rest_eq_drop {w acc k : Nat} {bs rest : List Bool} {n : Nat}
    (h : decNatLoop w acc k bs = some (n, rest)) : rest = bs.drop (bs.length - rest.length) := by
  match bs with
  | [] | [_] => simp [decNatLoop] at h
  | false :: false :: tail =>
      simp only [decNatLoop, Option.some.injEq, Prod.mk.injEq] at h
      rcases h with ⟨_, rfl⟩
      rw [show (false :: false :: tail).length - tail.length = 2 by simp only [List.length_cons, Nat.add_assoc, Nat.add_sub_cancel_left]]; rfl
  | false :: true :: _ => simp [decNatLoop] at h
  | true :: b :: tail =>
      simp only [decNatLoop] at h
      by_cases hk : k < w
      · simp only [hk, ↓reduceIte] at h
        have hle := decNatLoop_len_le h; have hih := decNatLoop_rest_eq_drop h
        simp only [List.length_cons]
        rw [show tail.length + 1 + 1 - rest.length = (tail.length - rest.length) + 2 by rw [Nat.add_assoc, Nat.sub_add_comm (Nat.le_trans (Nat.le_add_right _ 2) hle)]]
        exact hih
      · simp only [hk, ↓reduceIte] at h
        cases b
        · simp only [Bool.false_eq_true, ↓reduceIte] at h
          have hle := decNatLoop_len_le h; have hih := decNatLoop_rest_eq_drop h
          simp only [List.length_cons]
          rw [show tail.length + 1 + 1 - rest.length = (tail.length - rest.length) + 2 by rw [Nat.add_assoc, Nat.sub_add_comm (Nat.le_trans (Nat.le_add_right _ 2) hle)]]
          exact hih
        · simp at h

private theorem scanBytesLen_rest_eq_drop {fuel : Nat} {bs rest : List Bool} {cnt : Nat}
    (h : scanBytesLen fuel bs = some (cnt, rest)) : rest = bs.drop (bs.length - rest.length) := by
  induction fuel generalizing bs cnt with
  | zero => simp [scanBytesLen] at h
  | succ f ih =>
      cases bs with
      | nil => simp [scanBytesLen] at h
      | cons b tail =>
          cases b with
          | false =>
              simp only [scanBytesLen, Option.some.injEq, Prod.mk.injEq] at h
              rcases h with ⟨_, rfl⟩; simp
          | true =>
              simp only [scanBytesLen] at h
              by_cases hlt : tail.length < 8
              · simp only [hlt, ↓reduceIte] at h; cases h
              · simp only [hlt, ↓reduceIte] at h
                cases hs : scanBytesLen f (tail.drop 8) with
                | none => rw [hs] at h; simp at h
                | some p =>
                    obtain ⟨n', r'⟩ := p; rw [hs] at h
                    simp only [Option.map_some, Option.some.injEq, Prod.mk.injEq] at h
                    rcases h with ⟨_, rfl⟩
                    have hprops := (scanBytesLen_props hs).1
                    have hih := ih hs
                    rw [List.length_drop] at hprops hih
                    have hle : r'.length ≤ tail.length - 8 := hprops ▸ Nat.le_add_left r'.length _
                    rw [show (true :: tail).length - r'.length = (8 + (tail.length - 8 - r'.length)) + 1 by
                      simp only [List.length_cons]
                      rw [← Nat.add_sub_assoc hle, Nat.add_comm 8 (tail.length - 8), Nat.sub_add_cancel (Nat.le_of_not_lt hlt),
                        Nat.sub_add_comm (Nat.le_trans hle (Nat.sub_le tail.length 8))]]
                    rw [List.drop_succ_cons, ← List.drop_drop]; exact hih

private theorem decodeListAux_rest_eq_drop {dec : List Bool → Option (FVal × List Bool)}
    (hDecLen : ∀ bs v rest, dec bs = some (v, rest) → rest.length ≤ bs.length)
    (hDecDrop : ∀ bs v rest, dec bs = some (v, rest) → rest = bs.drop (bs.length - rest.length)) :
    ∀ {fuel : Nat} {bs rest : List Bool} {xs : List FVal},
      decodeListAux dec fuel bs = some (xs, rest) → rest = bs.drop (bs.length - rest.length) := by
  intro fuel; induction fuel with
  | zero => intro _ _ _ h; simp [decodeListAux] at h
  | succ f ih =>
      intro bs rest xs h
      cases bs with
      | nil => simp [decodeListAux] at h
      | cons b tail =>
          cases b with
          | false =>
              simp only [decodeListAux, Option.some.injEq, Prod.mk.injEq] at h
              rcases h with ⟨_, rfl⟩; simp
          | true =>
              simp only [decodeListAux] at h
              cases hd : dec tail with
              | none => rw [hd] at h; simp at h
              | some p =>
                  obtain ⟨x, r1⟩ := p; rw [hd] at h; dsimp only at h
                  cases htl : decodeListAux dec f r1 with
                  | none => rw [htl] at h; simp at h
                  | some q =>
                      obtain ⟨ys, r2⟩ := q; rw [htl] at h
                      simp only [Option.map_some, Option.some.injEq, Prod.mk.injEq] at h
                      rcases h with ⟨_, rfl⟩
                      have hl1 := hDecLen tail x r1 hd
                      have hl2 := decodeListAux_len_add hDecLen htl
                      have hd1 := hDecDrop tail x r1 hd
                      have hd2 := ih htl
                      have hr2 : r2.length ≤ r1.length := Nat.le_trans (Nat.le_add_left _ _) hl2
                      rw [show (true :: tail).length - r2.length = (tail.length - r1.length + (r1.length - r2.length)) + 1 by
                        simp only [List.length_cons]; rw [sub_add_sub_cancel' hl1 hr2, Nat.sub_add_comm (Nat.le_trans hr2 hl1)]]
                      rw [List.drop_succ_cons, ← List.drop_drop, ← hd1]; exact hd2

private theorem decodeW_rest_eq_drop {w : Nat} {s : WireSchema} (hS : SchemaFitsW w s) :
    ∀ {bs rest : List Bool} {v : FVal}, decodeW w s bs = some (v, rest) → rest = bs.drop (bs.length - rest.length) := by
  refine wireSchema_ind (P := fun s => SchemaFitsW w s → ∀ {bs rest : List Bool} {v : FVal},
      decodeW w s bs = some (v, rest) → rest = bs.drop (bs.length - rest.length)) (fun s ih hS => ?_) s hS
  cases s with
  | unit =>
      intro bs rest v h; simp only [decodeW, decodeCore, Option.some.injEq, Prod.mk.injEq] at h
      rcases h with ⟨_, rfl⟩; simp
  | bool =>
      intro bs rest v h; cases bs with
      | nil => simp [decodeW, decodeCore] at h
      | cons b tail =>
          simp only [decodeW, decodeCore, Option.some.injEq, Prod.mk.injEq] at h
          rcases h with ⟨_, rfl⟩; simp
  | nat =>
      intro bs rest v h; rw [decodeW_nat_eq_decNatLoop] at h
      cases hl : decNatLoop w 0 0 bs with
      | none => rw [hl] at h; simp at h
      | some p =>
          obtain ⟨_, r⟩ := p
          rw [hl] at h; simp only [Option.map_some, Option.some.injEq, Prod.mk.injEq] at h
          rcases h with ⟨_, rfl⟩; exact decNatLoop_rest_eq_drop hl
  | fin bound =>
      intro bs rest v h; rw [decodeW_fin_eq_decNatLoop bs hS] at h
      cases hl : decNatLoop w 0 0 bs with
      | none => rw [hl] at h; cases h
      | some p =>
          obtain ⟨_, r⟩ := p; rw [hl] at h; dsimp only at h; split_ifs at h
          simp only [Option.some.injEq, Prod.mk.injEq] at h
          rcases h with ⟨_, rfl⟩; exact decNatLoop_rest_eq_drop hl
  | uint8 =>
      intro bs rest v h; simp only [decodeW, decodeCore] at h; split_ifs at h with hlt
      simp only [Option.some.injEq, Prod.mk.injEq] at h; rcases h with ⟨_, rfl⟩
      rw [List.length_drop]; congr 1; exact (Nat.sub_sub_self (Nat.le_of_not_lt hlt)).symm
  | uint32 =>
      intro bs rest v h; simp only [decodeW, decodeCore] at h; split_ifs at h with hlt
      simp only [Option.some.injEq, Prod.mk.injEq] at h; rcases h with ⟨_, rfl⟩
      rw [List.length_drop]; congr 1; exact (Nat.sub_sub_self (Nat.le_of_not_lt hlt)).symm
  | bytes =>
      intro bs rest v h; simp only [decodeW, decodeCore] at h
      change (MainSecurity.instBitCodecList.decodeList (α := UInt8) bs.length bs).map _ = some (v, rest) at h
      rw [decodeList_uint8_eq_scanBytesLen] at h
      cases hs : scanBytesLen bs.length bs with
      | none => rw [hs] at h; simp at h
      | some p =>
          obtain ⟨_, r⟩ := p
          rw [hs] at h; simp only [Option.map_some, Option.some.injEq, Prod.mk.injEq] at h
          rcases h with ⟨_, rfl⟩; exact scanBytesLen_rest_eq_drop hs
  | fixedBytes len =>
      intro bs rest v h; simp only [decodeW, decodeCore, decode_fixedBytes_eq_ofFn] at h
      split_ifs at h with hlt
      · simp at h
      · simp only [Option.map_some, Option.some.injEq, Prod.mk.injEq] at h; rcases h with ⟨_, rfl⟩
        rw [List.length_drop]; congr 1; exact (Nat.sub_sub_self (Nat.le_of_not_lt hlt)).symm
  | opt inner =>
      intro bs rest v h; cases bs with
      | nil => simp [decodeW, decodeCore] at h
      | cons b tail =>
          cases b with
          | false =>
              simp only [decodeW, decodeCore, Option.some.injEq, Prod.mk.injEq] at h
              rcases h with ⟨_, rfl⟩; simp
          | true =>
              simp only [decodeW, decodeCore] at h
              cases hi : decodeCore (some w) inner tail with
              | none => rw [hi] at h; simp at h
              | some p =>
                  obtain ⟨_, r⟩ := p
                  rw [hi] at h; simp only [Option.map_some, Option.some.injEq, Prod.mk.injEq] at h
                  rcases h with ⟨_, rfl⟩
                  have hle := decodeCore_len_le hi
                  have hih := ih inner (by simp [WireSchema.size]) hS hi
                  simp only [List.length_cons]
                  rw [Nat.sub_add_comm hle]
                  exact hih
  | sum a b =>
      intro bs rest v h; cases bs with
      | nil => simp [decodeW, decodeCore] at h
      | cons c tail =>
          cases c with
          | false =>
              simp only [decodeW, decodeCore] at h
              cases hi : decodeCore (some w) a tail with
              | none => rw [hi] at h; simp at h
              | some p =>
                  obtain ⟨_, r⟩ := p
                  rw [hi] at h; simp only [Option.map_some, Option.some.injEq, Prod.mk.injEq] at h
                  rcases h with ⟨_, rfl⟩
                  have hle := decodeCore_len_le hi
                  have hih := ih a (sz_sum_l a b) hS.1 hi
                  simp only [List.length_cons]
                  rw [Nat.sub_add_comm hle]
                  exact hih
          | true =>
              simp only [decodeW, decodeCore] at h
              cases hi : decodeCore (some w) b tail with
              | none => rw [hi] at h; simp at h
              | some p =>
                  obtain ⟨_, r⟩ := p
                  rw [hi] at h; simp only [Option.map_some, Option.some.injEq, Prod.mk.injEq] at h
                  rcases h with ⟨_, rfl⟩
                  have hle := decodeCore_len_le hi
                  have hih := ih b (sz_sum_r a b) hS.2 hi
                  simp only [List.length_cons]
                  rw [Nat.sub_add_comm hle]
                  exact hih
  | pair a b =>
      intro bs rest v h; simp only [decodeW, decodeCore] at h
      cases ha : decodeCore (some w) a bs with
      | none => rw [ha] at h; cases h
      | some p1 =>
          obtain ⟨va, r1⟩ := p1; rw [ha] at h; dsimp only at h
          cases hb : decodeCore (some w) b r1 with
          | none => rw [hb] at h; simp at h
          | some p2 =>
              obtain ⟨_, r2⟩ := p2
              rw [hb] at h; simp only [Option.map_some, Option.some.injEq, Prod.mk.injEq] at h
              rcases h with ⟨_, rfl⟩
              have hl1 := decodeCore_len_le ha; have hl2 := decodeCore_len_le hb
              have hd1 := ih a (Nat.lt_of_lt_of_le (Nat.lt_add_of_pos_left (by decide : 0 < 1)) (Nat.le_add_right _ _)) hS.1 ha
              have hd2 := ih b (Nat.lt_add_of_pos_left (Nat.lt_of_lt_of_le (by decide : 0 < 1) (Nat.le_add_right 1 a.size))) hS.2 hb
              rw [← sub_add_sub_cancel' hl1 hl2, ← List.drop_drop, ← hd1]
              exact hd2
  | list elem =>
      intro bs rest v h; simp only [decodeW, decodeCore] at h
      cases hl : decodeListAux (decodeCore (some w) elem) bs.length bs with
      | none => rw [hl] at h; simp at h
      | some p =>
          obtain ⟨_, r⟩ := p
          rw [hl] at h; simp only [Option.map_some, Option.some.injEq, Prod.mk.injEq] at h
          rcases h with ⟨_, rfl⟩
          exact decodeListAux_rest_eq_drop (fun _ _ _ hd => decodeCore_len_le hd)
            (fun _ _ _ hd => ih elem (by simp [WireSchema.size]) hS hd) hl
  | natTagged branches =>
      intro bs rest v h; rw [decodeW_natTagged_eq_decNatLoop bs hS.1] at h
      cases hn : decNatLoop w 0 0 bs with
      | none => rw [hn] at h; cases h
      | some p1 =>
          obtain ⟨t, r1⟩ := p1; rw [hn] at h; dsimp only at h
          cases hg : branches[t]? with
          | none => rw [hg] at h; cases h
          | some s_t =>
              rw [hg] at h; dsimp only at h
              cases hs : decodeW w s_t r1 with
              | none => rw [hs] at h; simp at h
              | some p2 =>
                  obtain ⟨_, r2⟩ := p2
                  rw [hs] at h; simp only [Option.map_some, Option.some.injEq, Prod.mk.injEq] at h
                  rcases h with ⟨_, rfl⟩
                  have hl1 : r1.length ≤ bs.length := Nat.le_trans (Nat.le_add_right _ 2) (decNatLoop_len_le hn)
                  have hl2 := decodeCore_len_le hs
                  have hd1 := decNatLoop_rest_eq_drop hn
                  have hx : s_t ∈ branches := List.mem_of_getElem? hg
                  have hd2 := ih s_t (wireSchema_size_lt_of_mem hx) (fitsWList_getElem? hS.2 hg) hs
                  rw [← sub_add_sub_cancel' hl1 hl2, ← List.drop_drop, ← hd1]
                  exact hd2

private theorem rest_eq_allBits_drop {allBits rest : List Bool} {pos : Nat}
    (hPos : pos ≤ allBits.length) (hLe : rest.length ≤ (allBits.drop pos).length)
    (hEq : rest = (allBits.drop pos).drop ((allBits.drop pos).length - rest.length)) :
    rest = allBits.drop (allBits.length - rest.length) := by
  rw [List.length_drop] at hLe hEq
  rw [show allBits.length - rest.length = pos + (allBits.length - pos - rest.length) by rw [← Nat.add_sub_assoc hLe, Nat.add_sub_of_le hPos]]
  rw [← List.drop_drop]; exact hEq

private theorem ll1_sub_split {A B c d : Nat} (hc : c ≤ A) (hd : d ≤ B) :
    A + B - (c + d) = (A - c) + (B - d) := by
  rw [← Nat.sub_sub, Nat.sub_add_comm hc, Nat.add_sub_assoc hd]

private theorem fbl_pos8 {pos0 i len allLen : Nat} (hi : i < len) (h : pos0 + 8 * len ≤ allLen) : pos0 + 8 * i + 8 ≤ allLen :=
  efbl_pos8 hi h
private theorem fbl_pos {pos0 i len allLen : Nat} (hi : i < len) (h : pos0 + 8 * len ≤ allLen) : pos0 + 8 * i ≤ allLen :=
  Nat.le_trans (Nat.add_le_add_left (Nat.mul_le_mul_left 8 (Nat.le_of_lt hi)) pos0) h
private theorem fbl_step {len i : Nat} (hi : i < len) : 119 + 2 + (121 * (len - (i + 1)) + 2) ≤ 121 * (len - i) + 2 :=
  step_mul_dec_r hi (Nat.le_refl 121)
private theorem fbl_sub_lt {len i : Nat} (hi : i < len) : len - (i + 1) < len - i := rt_add_sub_lt hi
private theorem fbl_ptr_lt {ptr i len : Nat} (hi : i < len) : ptr + i < ptr + 2 + len :=
  Nat.lt_of_lt_of_le (Nat.add_lt_add_left hi ptr) (Nat.add_le_add_right (Nat.le_add_right ptr 2) len)
private theorem fbl_ptr2_lt {ptr i len : Nat} (hi : i < len) : ptr + 2 + i < ptr + 2 + len :=
  Nat.add_lt_add_left hi (ptr + 2)
private theorem fbl_pos_succ {pos0 i : Nat} : pos0 + 8 * i + 8 = pos0 + 8 * (i + 1) := by rw [Nat.mul_succ, Nat.add_assoc]
private theorem fbl_lt_of_ne {j i : Nat} (hj : j < i + 1) (hne : j ≠ i) : j < i := rt_lt_of_le_ne hj hne
private theorem fbl_ptr_add2 {ptr i : Nat} : ptr + 2 + i = (ptr + i) + 2 := (Nat.add_right_comm ptr i 2).symm
private theorem fbl_ne_add2 {ptr j i : Nat} (hne : j ≠ i) : ptr + 2 + j ≠ (ptr + i) + 2 :=
  fun heq => hne (Nat.add_left_cancel (Nat.add_right_cancel (Nat.add_right_comm ptr j 2 ▸ heq)))
private theorem fbl_i_lt_ptr {fba ptr i len : Nat} (hi : i < len) : i + 1 ≤ fba + (ptr + 2 + len) := encBytes_i1_le hi

private theorem ll2_hp_next {hp0 sthp rlen m : Nat} (hLe : m + 1 ≤ rlen) (hHp : sthp = hp0 + 3 * (rlen - (m + 1))) : sthp + 3 = hp0 + 3 * (rlen - m) := by
  rw [hHp, Nat.add_assoc, ← Nat.mul_succ, Nat.succ_eq_add_one, Nat.sub_add_eq, Nat.sub_add_cancel (Nat.sub_pos_of_lt hLe)]
private theorem ll2_hp3 {hp0 sthp rlen m : Nat} (hLe : m + 1 ≤ rlen) (hHp : sthp = hp0 + 3 * (rlen - (m + 1))) : sthp + 3 ≤ hp0 + 3 * rlen := by
  rw [ll2_hp_next hLe hHp]; exact Nat.add_le_add_left (Nat.mul_le_mul_left 3 (Nat.sub_le rlen m)) hp0
private theorem ll2_var_lt {hp0 sthp rlen m : Nat} (hLe : m + 1 ≤ rlen) (hHp : sthp = hp0 + 3 * (rlen - (m + 1))) : hp0 + 3 * rlen - (sthp + 3) < hp0 + 3 * rlen - sthp := by
  rw [ll2_hp_next hLe hHp, hHp, Nat.add_sub_add_left, Nat.add_sub_add_left]
  exact Nat.sub_lt_sub_left (Nat.mul_lt_mul_of_pos_left (Nat.sub_lt (Nat.lt_of_lt_of_le (Nat.succ_pos m) hLe) (Nat.succ_pos m)) (by decide : 0 < 3))
    (Nat.mul_lt_mul_of_pos_left (Nat.sub_lt_sub_left hLe (Nat.lt_succ_self m)) (by decide : 0 < 3))
private theorem ll2_step {hp0 rlen m : Nat} (hLe : m + 1 ≤ rlen) :
    9 + 2 + (11 * ((hp0 + 3 * rlen - (hp0 + 3 * (rlen - (m + 1)) + 3)) / 3) + 1) ≤
    11 * ((hp0 + 3 * rlen - (hp0 + 3 * (rlen - (m + 1)))) / 3) + 1 := by
  have hSub1 : rlen - (m + 1) + 1 = rlen - m := by rw [Nat.sub_add_eq, Nat.sub_add_cancel (Nat.sub_pos_of_lt hLe)]
  have h1 : hp0 + 3 * rlen - (hp0 + 3 * (rlen - (m + 1)) + 3) = 3 * m := by
    rw [Nat.add_assoc hp0, ← Nat.mul_succ, Nat.succ_eq_add_one, hSub1, Nat.add_sub_add_left, ← Nat.mul_sub, Nat.sub_sub_self (Nat.le_of_lt hLe)]
  have h2 : hp0 + 3 * rlen - (hp0 + 3 * (rlen - (m + 1))) = 3 * (m + 1) := by
    rw [Nat.add_sub_add_left, ← Nat.mul_sub, Nat.sub_sub_self hLe]
  rw [h1, h2, Nat.mul_div_right _ (by decide : 0 < 3), Nat.mul_div_right _ (by decide : 0 < 3), Nat.mul_succ,
    Nat.add_comm (9 + 2), Nat.add_assoc]
private theorem ll2_heap {hp0 sthp rlen m : Nat} (hLe : m + 1 ≤ rlen) (hHp : sthp = hp0 + 3 * (rlen - (m + 1))) :
    3 + (hp0 + 3 * rlen - (sthp + 3)) ≤ hp0 + 3 * rlen - sthp := by
  rw [ll2_hp_next hLe hHp, hHp, Nat.add_sub_add_left, Nat.add_sub_add_left, ← Nat.mul_sub, ← Nat.mul_sub,
    Nat.sub_sub_self (Nat.le_of_lt hLe), Nat.sub_sub_self hLe, Nat.mul_succ, Nat.add_comm]

private theorem ll1_hp_room_none {hb hpB sH remE : Nat} (h2 : 6 + hb ≤ sH) (hM : hpB * remE ≤ sH * remE) :
    hb + hpB * remE + 3 ≤ sH + sH * remE - 3 * 0 := by
  rw [Nat.mul_zero, Nat.sub_zero, Nat.add_right_comm hb]
  exact Nat.add_le_add (Nat.le_trans (by rw [Nat.add_comm hb 3]; exact Nat.add_le_add_right (by decide : 3 ≤ 6) hb) h2) hM
private theorem ll1_hp_room_some_none {hb hpB sH remE remR : Nat} (h2 : 6 + hb ≤ sH) (hM : hpB * remE ≤ sH * remE) :
    hb + hpB * remE + 3 ≤ sH + sH * remE + sH * remR - 3 * 0 :=
  Nat.le_trans (ll1_hp_room_none h2 hM) (by rw [Nat.mul_zero, Nat.sub_zero, Nat.sub_zero]; exact Nat.le_add_right _ _)
private theorem ll1_hp_step_some {hb hpB sH remE remR q : Nat} (h2 : 6 + hb ≤ sH) (hM : hpB * remE ≤ sH * remE) (hBR : 3 * q ≤ sH * remR) :
    hb + hpB * remE + 3 + (sH * remR - 3 * q) ≤ sH + sH * remE + sH * remR - 3 * (1 + q) := by
  rw [Nat.mul_add, Nat.mul_one, ll1_sub_split (Nat.le_trans (Nat.le_trans (by decide : 3 ≤ 6) (Nat.le_trans (Nat.le_add_right 6 hb) h2)) (Nat.le_add_right _ _)) hBR]
  refine Nat.add_le_add_right (Nat.le_sub_of_add_le ?_) _
  rw [Nat.add_right_comm hb, Nat.add_right_comm (hb + 3), Nat.add_assoc hb 3 3, Nat.add_comm hb 6]
  exact Nat.add_le_add h2 hM
private theorem ll1_hp_room_some_some {hb hpB sH remE remR q : Nat} (h2 : 6 + hb ≤ sH) (hM : hpB * remE ≤ sH * remE) (hBR : 3 * q ≤ sH * remR) :
    hb + hpB * remE + 3 ≤ sH + sH * remE + sH * remR - 3 * (1 + q) :=
  Nat.le_trans (Nat.le_add_right _ (sH * remR - 3 * q)) (ll1_hp_step_some h2 hM hBR)
private theorem ll1_hp_step_none {hb hpB sH remE remR : Nat} (h2 : 6 + hb ≤ sH) (hM : hpB * remE ≤ sH * remE) :
    hb + hpB * remE + 3 + (sH * remR - 3 * 0) ≤ sH + sH * remE + sH * remR - 3 * 0 := by
  rw [Nat.mul_zero, Nat.sub_zero, Nat.sub_zero]
  exact Nat.add_le_add_right (by simpa only [Nat.mul_zero, Nat.sub_zero] using ll1_hp_room_none h2 hM) _
private theorem ll1_st_step_none {sb spB sS remE remR : Nat} (h2 : 49 + sb ≤ sS) (hM : spB * remE ≤ sS * remE) :
    24 + (11 + sb + spB * remE + 1) + 2 + (32 + sS * remR - 11 * 0) ≤ 32 + (sS + sS * remE + sS * remR) - 11 * 0 := by
  rw [Nat.mul_zero, Nat.sub_zero, Nat.sub_zero, ← Nat.add_assoc 32, Nat.add_left_comm _ 32, ← Nat.add_assoc 32]
  refine Nat.add_le_add_right (Nat.add_le_add_left ?_ 32) _
  rw [Nat.add_right_comm (11 + sb) (spB * remE) 1, ← Nat.add_assoc 24, Nat.add_right_comm (24 + (11 + sb + 1)) (spB * remE) 2,
    ← Nat.add_assoc 24 (11 + sb) 1, ← Nat.add_assoc 24 11 sb, Nat.add_right_comm (24 + 11) sb 1, Nat.add_right_comm (24 + 11 + 1) sb 2]
  exact Nat.add_le_add (Nat.le_trans (Nat.add_le_add_right (by decide : 24 + 11 + 1 + 2 ≤ 49) sb) h2) hM
private theorem ll1_st_step_some {sb spB sS remE remR q : Nat} (h2 : 49 + sb ≤ sS) (hM : spB * remE ≤ sS * remE) (hBR : 11 * q ≤ sS * remR) :
    24 + (11 + sb + spB * remE + 1) + 2 + (32 + sS * remR - 11 * q) ≤ 32 + (sS + sS * remE + sS * remR) - 11 * (1 + q) := by
  rw [Nat.mul_add, Nat.mul_one, ← Nat.add_assoc 32, ← Nat.add_assoc 32,
    ll1_sub_split (Nat.le_trans (by decide : 11 ≤ 32) (Nat.le_trans (Nat.le_add_right 32 sS) (Nat.le_add_right _ _))) hBR,
    Nat.add_sub_assoc hBR, ← Nat.add_assoc]
  refine Nat.add_le_add_right (Nat.le_sub_of_add_le ?_) _
  rw [Nat.add_right_comm (11 + sb) (spB * remE) 1, ← Nat.add_assoc 24, Nat.add_right_comm (24 + (11 + sb + 1)) (spB * remE) 2,
    Nat.add_right_comm _ 32 11, Nat.add_comm _ 32, ← Nat.add_assoc 32,
    ← Nat.add_assoc 24 (11 + sb) 1, ← Nat.add_assoc 24 11 sb, Nat.add_right_comm (24 + 11) sb 1,
    Nat.add_right_comm (24 + 11 + 1) sb 2, Nat.add_assoc 32, Nat.add_assoc 32 sS, Nat.add_right_comm (24 + 11 + 1 + 2 + sb) (spB * remE) 11,
    Nat.add_right_comm (24 + 11 + 1 + 2) sb 11]
  exact Nat.add_le_add_left (Nat.add_le_add h2 hM) 32
private theorem ll1_st_false {sS : Nat} (_h2 : 49 ≤ sS) : 24 + (3 + 1) + 2 + 1 ≤ 32 + sS * 1 - 11 * 0 := by
  rw [Nat.mul_zero, Nat.sub_zero, Nat.mul_one]
  exact Nat.le_trans (by decide : 24 + (3 + 1) + 2 + 1 ≤ 32) (Nat.le_add_right 32 sS)
private theorem ll1_st_true_none {sb spB sS remE : Nat} (h2 : 49 + sb ≤ sS) (hM : spB * remE ≤ sS * remE) :
    24 + (6 + sb + spB * remE + 1) + 2 + 1 ≤ 32 + (sS + sS * remE) - 11 * 0 := by
  rw [Nat.mul_zero, Nat.sub_zero, ← Nat.add_assoc 32]
  rw [Nat.add_right_comm (6 + sb) (spB * remE) 1, ← Nat.add_assoc 24, Nat.add_right_comm (24 + (6 + sb + 1)) (spB * remE) 2,
    Nat.add_right_comm (24 + (6 + sb + 1) + 2) (spB * remE) 1,
    ← Nat.add_assoc 24 (6 + sb) 1, ← Nat.add_assoc 24 6 sb, Nat.add_right_comm (24 + 6) sb 1,
    Nat.add_right_comm (24 + 6 + 1) sb 2, Nat.add_right_comm (24 + 6 + 1 + 2) sb 1]
  exact Nat.add_le_add (Nat.le_trans (Nat.le_trans (Nat.add_le_add_right (by decide : 24 + 6 + 1 + 2 + 1 ≤ 49) sb) h2) (Nat.le_add_left sS 32)) hM
private theorem ll1_hp_cap_add {hp1 hp0 h0 h1 cap lim : Nat} (hLe : hp0 ≤ hp1) (hD : hp1 - hp0 ≤ h0) (hStep : h0 + h1 ≤ cap) (hCap : hp0 + cap ≤ lim) :
    hp1 + h1 ≤ lim :=
  Nat.le_trans (Nat.add_le_add_right (Nat.le_trans (Nat.le_of_eq (Nat.add_sub_of_le hLe).symm) (Nat.add_le_add_left hD hp0)) h1)
    (by rw [Nat.add_assoc]; exact Nat.le_trans (Nat.add_le_add_left hStep hp0) hCap)
private theorem ll1_var_lt {len p r1 : Nat} (hp : p < len) (hr : r1 ≤ len - (p + 1)) : len - (len - r1) + 1 < len - p + 1 := by
  rw [Nat.sub_sub_self (Nat.le_trans hr (Nat.sub_le _ _))]
  exact Nat.add_lt_add_right (Nat.lt_of_le_of_lt hr (Nat.sub_lt_sub_left hp (Nat.lt_succ_self p))) 1
private theorem ll1_done0 {x : Nat} (hle : x ≤ 1) (hne : x ≠ 1) : x = 0 := decNat_reg13_zero hle hne
private theorem ll1_sub_sub_succ {len p : Nat} (hp : p < len) : len - (len - (p + 1)) = p + 1 := Nat.sub_sub_self hp
private theorem ll1_sub_sub_1 {len p : Nat} (hp : p < len) : len - p - (len - (p + 1)) = 1 := by
  rw [Nat.sub_add_eq, Nat.sub_sub_self (Nat.sub_pos_of_lt hp)]

private theorem db_step_z {xsLen sb1 sb2 sp1 sp2 r : Nat} (h1 : sb1 ≤ sb2) (h2 : sp1 * r ≤ sp2 * r) :
    sb1 + sp1 * r + 1 ≤ 3 * (xsLen + 1) + sb2 + sp2 * r := by
  rw [Nat.add_comm (sb1 + sp1 * r) 1, Nat.add_assoc (3 * (xsLen + 1))]
  exact Nat.add_le_add (Nat.le_trans (by decide : 1 ≤ 3) (Nat.le_mul_of_pos_right 3 (Nat.succ_pos xsLen))) (Nat.add_le_add h1 h2)
private theorem db_step_s {xsLen sb1 sb2 sp1 sp2 r : Nat} (h1 : sb1 ≤ sb2) (h2 : sp1 * r ≤ sp2 * r) :
    (1 + 3 * xsLen + sb1 + sp1 * r) + 2 ≤ 3 * (xsLen + 1) + sb2 + sp2 * r := by
  rw [Nat.mul_succ, Nat.add_assoc (1 + 3 * xsLen), Nat.add_right_comm (1 + 3 * xsLen) (sb1 + sp1 * r) 2,
    Nat.add_comm 1 (3 * xsLen), Nat.add_assoc (3 * xsLen) 1 2, Nat.add_assoc (3 * xsLen + 3)]
  exact Nat.add_le_add_left (Nat.add_le_add h1 h2) _
private theorem db_add_ne {idx t' : Nat} : idx + (t' + 1) ≠ idx := eb_add_ne

private inductive DecFBInv (maxR posReg okReg scratch len pos0 ptr : Nat)
    (allBits : List Bool) (st0 st : VMState) : Prop where
  | mk :
    st.fp = st0.fp → st.hp = st0.hp → st.callStack = st0.callStack → st.bank0 = st0.bank0 →
    st.reg scratch ≤ len → st.reg (scratch + 1) = len → st.reg (scratch + 3) = 8 → st.reg (scratch + 5) = 1 →
    st.reg posReg = pos0 + 8 * st.reg scratch →
    PresOutside2 st0.mem st.mem st0.fp (st0.fp + maxR) (ptr + 2) (ptr + 2 + len) →
    (∀ r < scratch, r ≠ posReg → r ≠ okReg → st.reg r = st0.reg r) →
    (∀ j < st.reg scratch, st.mem (ptr + 2 + j) = bitsToNat ((allBits.drop (pos0 + 8 * j)).take 8)) →
    DecFBInv maxR posReg okReg scratch len pos0 ptr allBits st0 st

private theorem DecFBInv.iff_mk_pc {maxR posReg okReg scratch len pos0 ptr pc' s' : Nat}
    {allBits : List Bool} {st0 st : VMState} :
    DecFBInv maxR posReg okReg scratch len pos0 ptr allBits st0 { st with pc := pc', steps := s' } ↔
      DecFBInv maxR posReg okReg scratch len pos0 ptr allBits st0 st :=
  ⟨fun h => by rcases h with ⟨a,b,c,d,e,f,g,i,j,k,l,m⟩; exact ⟨a,b,c,d,e,f,g,i,j,k,l,m⟩,
   fun h => by rcases h with ⟨a,b,c,d,e,f,g,i,j,k,l,m⟩; exact ⟨a,b,c,d,e,f,g,i,j,k,l,m⟩⟩

private inductive DecFBPost (maxR posReg okReg scratch len pos0 ptr : Nat)
    (allBits : List Bool) (st0 st1 : VMState) : Prop where
  | mk :
    st1.hp = st0.hp → st1.bank0 = st0.bank0 →
    PresOutside2 st0.mem st1.mem st0.fp (st0.fp + maxR) (ptr + 2) (ptr + 2 + len) →
    (∀ r < scratch, r ≠ posReg → r ≠ okReg → st1.reg r = st0.reg r) →
    st1.reg posReg = pos0 + 8 * len →
    (∀ j < len, st1.mem (ptr + 2 + j) = bitsToNat ((allBits.drop (pos0 + 8 * j)).take 8)) →
    DecFBPost maxR posReg okReg scratch len pos0 ptr allBits st0 st1

private theorem DecFBPost.of_mk_pc {maxR posReg okReg scratch len pos0 ptr pc' s' : Nat}
    {allBits : List Bool} {st0 st1 : VMState} (h : DecFBPost maxR posReg okReg scratch len pos0 ptr allBits st0 st1) :
    DecFBPost maxR posReg okReg scratch len pos0 ptr allBits st0 { st1 with pc := pc', steps := s' } := by
  rcases h with ⟨a,b,c,d,e,f⟩; exact ⟨a,b,c,d,e,f⟩

private theorem exec_decFixedBytesLoop {w fba csc : Nat} {prog : VMProg} {rt : WireRTIds}
    {fnId basePC maxR bufReg posReg endReg okReg dstReg scratch len buf pos0 ptr nWords : Nat}
    {allBits : List Bool} {st0 : VMState}
    (hLoad : prog[rt.decFixedBitsId]? = some (compileFunc (rtDecFixedBitsBody w))) (hw : 64 ≤ w)
    (hC : CodeAt prog fnId basePC (compileStmt basePC (.whileLt scratch (scratch + 1) (call4Ret3 rt.decFixedBitsId (scratch + 6) (scratch + 3) bufReg posReg endReg okReg (scratch + 4) posReg ;; .bin .add (scratch + 2) dstReg scratch ;; .store (scratch + 2) 2 (scratch + 4) ;; .bin .add scratch scratch (scratch + 5)))))
    (hFn : st0.curFn = fnId) (hPC : st0.pc = basePC)
    (hb : bufReg < scratch) (hp : posReg < scratch) (he : endReg < scratch)
    (hok : okReg < scratch) (hd : dstReg < scratch)
    (hbp : bufReg ≠ posReg) (hbo : bufReg ≠ okReg) (hep : endReg ≠ posReg) (heo : endReg ≠ okReg)
    (hdp : dstReg ≠ posReg) (hdo : dstReg ≠ okReg) (hop : okReg ≠ posReg)
    (hMax : scratch + 6 + rtMaxRegs ≤ maxR) (hFr : Fits w (fba + st0.fp + maxR))
    (hCS : 3 * (st0.callStack.length + 1) ≤ csc)
    (hBufFit : Fits w (fba + (buf + nWords))) (hDisj : buf + nWords ≤ st0.fp ∨ st0.fp + maxR ≤ buf)
    (hPtrFit : Fits w (fba + (ptr + 2 + len)))
    (hPtrFp : ptr + 2 + len ≤ st0.fp ∨ st0.fp + maxR ≤ ptr)
    (hPtrBuf : ptr + 2 + len ≤ buf ∨ buf + nWords ≤ ptr)
    (hV : st0.reg scratch = 0 ∧ st0.reg (scratch + 1) = len ∧ st0.reg (scratch + 3) = 8 ∧
      st0.reg (scratch + 5) = 1 ∧ st0.reg bufReg = buf ∧ st0.reg posReg = pos0 ∧
      st0.reg endReg = allBits.length ∧ st0.reg dstReg = ptr)
    (hLen8 : pos0 + 8 * len ≤ allBits.length) (hAllLen : allBits.length ≤ nWords * w) (hEndFit : Fits w allBits.length)
    (hFits : BufFits w st0.mem buf nWords) (hSlice : BufSliceEq w st0.mem buf 0 allBits) :
    ExecAt w fba csc prog fnId basePC
      (.whileLt scratch (scratch + 1) (call4Ret3 rt.decFixedBitsId (scratch + 6) (scratch + 3) bufReg posReg endReg okReg (scratch + 4) posReg ;; .bin .add (scratch + 2) dstReg scratch ;; .store (scratch + 2) 2 (scratch + 4) ;; .bin .add scratch scratch (scratch + 5)))
      st0 (121 * len + 2) 0 (DecFBPost maxR posReg okReg scratch len pos0 ptr allBits st0) := by
  have hCS0 : 3 * st0.callStack.length ≤ csc := cs_le hCS
  have hInv0 : DecFBInv maxR posReg okReg scratch len pos0 ptr allBits st0 st0 :=
    ⟨rfl, rfl, rfl, rfl, by rw [hV.1]; exact Nat.zero_le _, hV.2.1, hV.2.2.1, hV.2.2.2.1,
     by rw [hV.1, hV.2.2.2.2.2.1]; simp, presOutside2_refl _ _ _ _ _, fun _ _ _ _ => rfl,
     fun _ hj => by rw [hV.1] at hj; exact absurd hj (Nat.not_lt_zero _)⟩
  refine exec_weaken (s_whileLt_b (DecFBInv maxR posReg okReg scratch len pos0 ptr allBits st0)
    (fun st => len - st.reg scratch) (fun st => 121 * (len - st.reg scratch) + 2) (fun _ => 0)
    (fun _ => DecFBPost maxR posReg okReg scratch len pos0 ptr allBits st0)
    (fun _ _ _ => DecFBInv.iff_mk_pc) (fun _ _ _ => rfl) (fun _ _ _ => rfl) (fun _ _ _ => rfl)
    (fun _ _ _ _ => Iff.rfl) (fun _ _ _ _ h => h.of_mk_pc) hC
    (fun st hI => by rcases hI with ⟨hfp, _, hcs, _⟩; exact ⟨by rw [hfp]; exact fit_fp hFr, by rw [hcs]; exact hCS0,
      by rw [hfp]; exact fit_reg hFr (sc_le0 hMax), by rw [hfp]; exact fit_reg hFr (sc_le hMax)⟩)
    (fun st hI hge => by
      rcases hI with ⟨_, hhp, _, hBk, hLe, hSc1, _, _, hP, hPr, hRg, hData⟩
      have hEq : st.reg scratch = len := Nat.le_antisymm hLe (by rw [← hSc1]; exact Nat.not_lt.mp hge)
      exact ⟨by rw [hEq, Nat.sub_self], hhp, hBk, hPr, hRg, by rw [hP, hEq], fun j hj => hData j (by rw [hEq]; exact hj)⟩)
    (fun st hI hlt => by
      rcases hI with ⟨hfp, hhp, hcs, hBk, _, hSc1, hSc3, hSc5, hP, hPr, hRg, hData⟩
      set i := st.reg scratch
      have hilt : i < len := by rwa [hSc1] at hlt
      set p := pos0 + 8 * i
      have hBufEq0 : ∀ j < nWords, st.mem (buf + j) = st0.mem (buf + j) :=
        pres_buf_hp hPr hDisj (hPtrBuf.elim Or.inl (fun h => Or.inr (Nat.le_trans h (Nat.le_add_right ptr 2))))
      have hPos8i : p + 8 ≤ allBits.length := fbl_pos8 hilt hLen8
      refine ⟨119, 0, fun stB hB hCB => ?_⟩
      have hfpB : stB.fp = st0.fp := hB.fp.trans hfp
      refine exec_weaken (s_seq (maxR := maxR) (k1 := 116) (h1 := 0) (k2 := 3) (h2 := 0)
        hCB (by rw [hfpB]; exact hFr) (by rw [hB.cs, hcs]; exact hCS0)
        (fun hCF => exec_weaken (exec_call_decFixedBits (csc := csc) (nBits := 8) (buf := buf) (pos := p) (nWords := nWords) (allBits := allBits)
          hLoad hw hCF hB.fn rfl (by rw [hfpB]; exact hFr) hMax (by rw [hB.cs, hcs]; exact hCS)
          add_lt_add (lt_add hb) (lt_add hp) (lt_add he) (lt_add hok) add_lt_add (r_ne_add hok) hop (add_ne_r hp)
          hBufFit (by rw [hfpB]; exact hDisj) ((hB.reg (scratch + 3)).trans hSc3)
          ((hB.reg bufReg).trans ((hRg bufReg hb hbp hbo).trans hV.2.2.2.2.1)) ((hB.reg posReg).trans hP)
          ((hB.reg endReg).trans ((hRg endReg he hep heo).trans hV.2.2.2.2.2.2.1))
          (Nat.le_trans (by decide : 8 ≤ 64) hw) (fbl_pos hilt hLen8) hAllLen hEndFit
          (fun j hj => by rw [hB.mem, hBufEq0 j hj]; exact hFits j hj)
          (bufSliceEq_agree hSlice fun k hk => by rw [hB.mem]; exact hBufEq0 _ (div_lt_nw0 hk hAllLen)))
          (by simp only [hPos8i, ↓reduceIte]; decide) (Nat.le_refl _) (fun _ h => h))
        fun a1 hA1 hFn1 hPC1 hfp1 hcs1 _ _ _ _ _ hFr1 hCS1 hC1 => ?_) (by decide) (Nat.le_refl _) (fun _ h => h)
      rcases hA1 with ⟨hhp1, hBk1, hPr1, hRg1, hRes1⟩
      simp only [hPos8i, ↓reduceIte] at hRes1
      rcases hRes1 with ⟨_, h14, h1P⟩
      have hfa1 : a1.fp = st0.fp := hfp1.trans hfpB
      have ha1sc : a1.reg scratch = i := (hRg1 scratch sc_lt_add (sc_ne_r hok) sc_ne_add (sc_ne_r hp)).trans (hB.reg scratch)
      have ha1d : a1.reg dstReg = ptr := (hRg1 dstReg (lt_add hd) hdo (r_ne_add hd) hdp).trans ((hB.reg dstReg).trans ((hRg dstReg hd hdp hdo).trans hV.2.2.2.2.2.2.2))
      refine exec_weaken (s_bin (maxR := maxR) (k2 := 2) (h2 := 0) hC1 hFn1 hPC1 hFr1 hCS1 (sc_lt hMax) (r_lt hMax hd) (sc_lt0 hMax)
        (by rw [RAMBinOp.eval, ha1d, ha1sc]; exact Nat.lt_of_lt_of_le (fbl_ptr_lt hilt) (Nat.le_trans (Nat.le_add_left _ fba) (Nat.le_of_lt hPtrFit))) fun a2 ha2 hFr2 hCS2 hC2 => ?_)
        (by decide) (Nat.le_refl _) (fun _ h => h)
      have ha22 : a2.reg (scratch + 2) = ptr + i := by rw [ha2.regSelf, RAMBinOp.eval, ha1d, ha1sc]
      refine exec_weaken (s_store (maxR := maxR) (k2 := 1) (h2 := 0) hC2 ha2.fn ha2.pc hFr2 hCS2 (sc_lt hMax) (sc_lt hMax)
        (by rw [ha22, ← fbl_ptr_add2]; exact fit_fba_lt (fbl_ptr2_lt hilt) hPtrFit) fun a3 ha3 hFr3 hCS3 hC3 => ?_)
        (by decide) (Nat.le_refl _) (fun _ h => h)
      have hfa2 : a2.fp = st0.fp := ha2.fp.trans hfa1
      have hfa3 : a3.fp = st0.fp := ha3.fp.trans hfa2
      have ha3Reg : ∀ r < maxR, a3.reg r = a2.reg r := fun r hr => by
        simp only [VMState.reg, ha3.fp, hfa2]
        rw [ha3.memNe _ (by rw [ha22, ← fbl_ptr_add2]; exact (disj_ne_fp_range hPtrFp (Nat.le_trans (Nat.le_add_right ptr 2) (Nat.le_add_right _ i)) (fbl_ptr2_lt hilt) hr).symm)]
      have ha3sc : a3.reg scratch = i := (ha3Reg scratch (sc_lt0 hMax)).trans ((ha2.regNe scratch sc_ne_add).trans ha1sc)
      have ha35 : a3.reg (scratch + 5) = 1 := (ha3Reg (scratch + 5) (sc_lt hMax)).trans ((ha2.regNe (scratch + 5) add_ne_add).trans ((hRg1 (scratch + 5) add_lt_add (add_ne_r hok) add_ne_add (add_ne_r hp)).trans ((hB.reg (scratch + 5)).trans hSc5)))
      refine e_bin (maxR := maxR) hC3 ha3.fn ha3.pc hFr3 hCS3 (sc_lt0 hMax) (sc_lt0 hMax) (sc_lt hMax)
        (by rw [RAMBinOp.eval, ha3sc, ha35]; exact Nat.lt_of_le_of_lt (fbl_i_lt_ptr hilt) hPtrFit) fun a4 ha4 => ?_
      have hPrSt4 : PresOutside2 st.mem a4.mem st0.fp (st0.fp + maxR) (ptr + 2) (ptr + 2 + len) :=
        presOutside2_trans (presOutside2_empty_right (by rw [← hfpB, ← hB.mem]; exact hPr1)) <|
        presOutside2_trans (presOutside2_empty_right (by rw [← hfa1]; exact ha2.pres (sc_lt hMax))) <|
        presOutside2_trans (fun a _ ha2' => ha3.memNe a (by rw [ha22, ← fbl_ptr_add2]; exact memNe_out ha2' (Nat.le_add_right _ i) (fbl_ptr2_lt hilt)))
          (presOutside2_empty_right (by rw [← hfa3]; exact ha4.pres (sc_lt0 hMax)))
      have ha4sc : a4.reg scratch = i + 1 := by rw [ha4.regSelf, RAMBinOp.eval, ha3sc, ha35]
      refine ⟨⟨by rw [ha4.fp, hfa3], by rw [ha4.hp, ha3.hp, ha2.hp, hhp1, hB.hp, hhp],
        by rw [ha4.cs, ha3.cs, ha2.cs, hcs1, hB.cs, hcs], by rw [ha4.bank0, ha3.bank0, ha2.bank0, hBk1, hB.bank0, hBk],
        by rw [ha4sc]; exact hilt,
        by rw [ha4.regNe (scratch + 1) add_ne_sc, ha3Reg (scratch + 1) (sc_lt hMax), ha2.regNe (scratch + 1) add_ne_add, hRg1 (scratch + 1) add_lt_add (add_ne_r hok) add_ne_add (add_ne_r hp), hB.reg (scratch + 1)]; exact hSc1,
        by rw [ha4.regNe (scratch + 3) add_ne_sc, ha3Reg (scratch + 3) (sc_lt hMax), ha2.regNe (scratch + 3) add_ne_add, hRg1 (scratch + 3) add_lt_add (add_ne_r hok) add_ne_add (add_ne_r hp), hB.reg (scratch + 3)]; exact hSc3,
        by rw [ha4.regNe (scratch + 5) add_ne_sc, ha35],
        by rw [ha4.regNe posReg (r_ne_sc hp), ha3Reg posReg (r_lt hMax hp), ha2.regNe posReg (r_ne_add hp), h1P, ha4sc]; exact fbl_pos_succ,
        presOutside2_trans hPr hPrSt4,
        fun r hr hrp hro => by
          rw [ha4.regNe r (r_ne_sc hr), ha3Reg r (r_lt hMax hr), ha2.regNe r (r_ne_add hr), hRg1 r (lt_add hr) hro (r_ne_add hr) hrp, hB.reg r]
          exact hRg r hr hrp hro,
        fun j hj => by
          rw [ha4sc] at hj
          have hjl : j < len := Nat.lt_of_lt_of_le hj hilt
          have h43 : a4.mem (ptr + 2 + j) = a3.mem (ptr + 2 + j) :=
            ha4.memNe (ptr + 2 + j) (by rw [hfa3]; exact disj_ne_fp_range hPtrFp (Nat.le_trans (Nat.le_add_right ptr 2) (Nat.le_add_right _ j)) (fbl_ptr2_lt hjl) (sc_lt0 hMax))
          rw [h43]
          by_cases hje : j = i
          · subst hje; rw [show ptr + 2 + i = a2.reg (scratch + 2) + 2 by rw [ha22]; exact fbl_ptr_add2, ha3.memSelf, ha2.regNe (scratch + 4) add_ne_add, h14]
          · rw [ha3.memNe (ptr + 2 + j) (by rw [ha22]; exact fbl_ne_add2 hje),
                ha2.memNe (ptr + 2 + j) (by rw [hfa1]; exact disj_ne_fp_range hPtrFp (Nat.le_trans (Nat.le_add_right ptr 2) (Nat.le_add_right _ j)) (fbl_ptr2_lt hjl) (sc_lt hMax)),
                hPr1 (ptr + 2 + j) (by rw [hfpB]; exact disj_out_fp hPtrFp (Nat.le_trans (Nat.le_add_right ptr 2) (Nat.le_add_right _ j)) (fbl_ptr2_lt hjl)) (Or.inr (Nat.zero_le _)),
                hB.mem]
            exact hData j (fbl_lt_of_ne hj hje)⟩,
        by rw [ha4sc]; exact efbl_sub_lt hilt,
        by rw [ha4sc]; exact fbl_step hilt,
        Nat.le_refl _, fun _ hp => hp⟩)
    hInv0 hFn hPC) (by rw [hV.1, Nat.sub_zero]) (Nat.le_refl _) (fun _ h => h)

private inductive DecList2Inv (w maxR dstReg scratch lo : Nat)
    (revXs accXs : List FVal) (st0 st : VMState) : Prop where
  | mk (rem acc : List FVal) :
    st.fp = st0.fp → st.callStack = st0.callStack → st.bank0 = st0.bank0 → st.reg (scratch + 4) = 0 →
    revXs.reverse ++ accXs = rem.reverse ++ acc →
    rem.length ≤ revXs.length → st.hp = st0.hp + 3 * (revXs.length - rem.length) →
    PresOutside2 st0.mem st.mem st0.fp (st0.fp + maxR) st0.hp st.hp →
    (∀ r < scratch, r ≠ dstReg → st.reg r = st0.reg r) →
    ReprFVal w st.mem lo st.hp (st.reg scratch) (.list rem) →
    ReprFVal w st.mem lo st.hp (st.reg dstReg) (.list acc) →
    DecList2Inv w maxR dstReg scratch lo revXs accXs st0 st

private theorem DecList2Inv.iff_mk_pc {w maxR dstReg scratch lo pc' s' : Nat}
    {revXs accXs : List FVal} {st0 st : VMState} :
    DecList2Inv w maxR dstReg scratch lo revXs accXs st0 { st with pc := pc', steps := s' } ↔
      DecList2Inv w maxR dstReg scratch lo revXs accXs st0 st :=
  ⟨fun h => by rcases h with ⟨rem,acc,a,b,c,d,e,f,g,i,j,k,l⟩; exact ⟨rem,acc,a,b,c,d,e,f,g,i,j,k,l⟩,
   fun h => by rcases h with ⟨rem,acc,a,b,c,d,e,f,g,i,j,k,l⟩; exact ⟨rem,acc,a,b,c,d,e,f,g,i,j,k,l⟩⟩

private inductive DecList2Post (w maxR dstReg scratch lo : Nat)
    (revXs accXs : List FVal) (st0 st1 : VMState) : Prop where
  | mk :
    st1.hp = st0.hp + 3 * revXs.length → st1.bank0 = st0.bank0 →
    PresOutside2 st0.mem st1.mem st0.fp (st0.fp + maxR) st0.hp st1.hp →
    (∀ r < scratch, r ≠ dstReg → st1.reg r = st0.reg r) →
    ReprFVal w st1.mem lo st1.hp (st1.reg dstReg) (.list (revXs.reverse ++ accXs)) →
    DecList2Post w maxR dstReg scratch lo revXs accXs st0 st1

private theorem DecList2Post.of_mk_pc {w maxR dstReg scratch lo pc' s' : Nat}
    {revXs accXs : List FVal} {st0 st1 : VMState} (h : DecList2Post w maxR dstReg scratch lo revXs accXs st0 st1) :
    DecList2Post w maxR dstReg scratch lo revXs accXs st0 { st1 with pc := pc', steps := s' } := by
  rcases h with ⟨a,b,c,d,e⟩; exact ⟨a,b,c,d,e⟩

private theorem exec_decListLoop2 {w fba csc : Nat} {prog : VMProg}
    {fnId basePC maxR dstReg scratch lo : Nat} {revXs accXs : List FVal} {st0 : VMState}
    (hw : 64 ≤ w)
    (hC : CodeAt prog fnId basePC (compileStmt basePC (.whileNeq scratch (scratch + 4) (.load (scratch + 3) scratch 1 ;; alloc3Stmt (scratch + 1) (scratch + 5) 6 (scratch + 3) dstReg ;; .mov dstReg (scratch + 1) ;; .load scratch scratch 2))))
    (hFn : st0.curFn = fnId) (hPC : st0.pc = basePC)
    (hd : dstReg < scratch) (hMax : scratch + 6 ≤ maxR)
    (hFr : Fits w (fba + st0.fp + maxR)) (hCS : 3 * st0.callStack.length ≤ csc)
    (hLo1 : 1 ≤ lo) (hLoHp : lo ≤ st0.hp)
    (hHpFit : Fits w (fba + (st0.hp + 3 * revXs.length)))
    (hHpFp : st0.hp + 3 * revXs.length ≤ st0.fp ∨ st0.fp + maxR ≤ lo)
    (hSc4 : st0.reg (scratch + 4) = 0)
    (hRev : ReprFVal w st0.mem lo st0.hp (st0.reg scratch) (.list revXs))
    (hAcc : ReprFVal w st0.mem lo st0.hp (st0.reg dstReg) (.list accXs)) :
    ExecAt w fba csc prog fnId basePC
      (.whileNeq scratch (scratch + 4) (.load (scratch + 3) scratch 1 ;; alloc3Stmt (scratch + 1) (scratch + 5) 6 (scratch + 3) dstReg ;; .mov dstReg (scratch + 1) ;; .load scratch scratch 2))
      st0 (11 * revXs.length + 1) (3 * revXs.length)
      (DecList2Post w maxR dstReg scratch lo revXs accXs st0) := by
  have hInv0 : DecList2Inv w maxR dstReg scratch lo revXs accXs st0 st0 :=
    ⟨revXs, accXs, rfl, rfl, rfl, hSc4, rfl, Nat.le_refl _, by simp,
     presOutside2_refl _ _ _ _ _, fun _ _ _ => rfl, hRev, hAcc⟩
  let varF : VMState → Nat := fun st => st0.hp + 3 * revXs.length - st.hp
  let stepF : VMState → Nat := fun st => 11 * ((st0.hp + 3 * revXs.length - st.hp) / 3) + 1
  let heapF : VMState → Nat := fun st => st0.hp + 3 * revXs.length - st.hp
  refine exec_weaken (s_whileNeq_b (DecList2Inv w maxR dstReg scratch lo revXs accXs st0) varF stepF heapF
    (fun _ => DecList2Post w maxR dstReg scratch lo revXs accXs st0)
    (fun _ _ _ => DecList2Inv.iff_mk_pc) (fun _ _ _ => rfl) (fun _ _ _ => rfl) (fun _ _ _ => rfl)
    (fun _ _ _ _ => Iff.rfl) (fun _ _ _ _ h => h.of_mk_pc) hC
    (fun st hI => by rcases hI with ⟨_, _, hfp, hcs, _⟩; exact ⟨by rw [hfp]; exact fit_fp hFr, by rw [hcs]; exact hCS,
      by rw [hfp]; exact fit_reg hFr (sc_le0_m hMax), by rw [hfp]; exact fit_reg hFr (sc_le_m hMax)⟩)
    (fun st hI heq => by
      rcases hI with ⟨rem, acc, _, _, hBk, hS4, hEqList, _, hHp, hPr, hRg, hRem, hAc⟩
      have h0 : st.reg scratch = 0 := heq.trans hS4
      have hNil : rem = [] := by have := (ReprFVal.ptr_eq_zero_iff hRem hLo1).mp h0; injection this
      subst hNil; simp only [List.reverse_nil, List.nil_append] at hEqList; simp only [List.length_nil, Nat.sub_zero] at hHp
      exact ⟨by dsimp only [stepF]; exact Nat.le_add_left 1 _, hHp, hBk, hPr, hRg, by rw [hEqList]; exact hAc⟩)
    (fun st hI hne => by
      rcases hI with ⟨rem, acc, hfp, hcs, hBk, hS4, hEqList, hRemLe, hHp, hPr, hRg, hRem, hAc⟩
      have hNe0 : st.reg scratch ≠ 0 := by rwa [hS4] at hne
      cases rem with
      | nil => exact absurd ((ReprFVal.ptr_eq_zero_iff hRem hLo1).mpr rfl) hNe0
      | cons x rem' =>
          obtain ⟨hLoC, hHiC, _, hHeadR, hTailR⟩ := ReprFVal.cons_iff.mp hRem
          simp only [List.length_cons] at hRemLe hHp
          have hHp3 : st.hp + 3 ≤ st0.hp + 3 * revXs.length := ll2_hp3 hRemLe hHp
          have hStHp0 : st0.hp ≤ st.hp := by rw [hHp]; exact Nat.le_add_right _ _
          have hStHpLe : st.hp ≤ st0.hp + 3 * revXs.length := Nat.le_trans (Nat.le_add_right _ 3) hHp3
          have hDisjSt : st.hp + 3 ≤ st0.fp ∨ st0.fp + maxR ≤ st.hp :=
            hHpFp.elim (fun h => Or.inl (Nat.le_trans hHp3 h)) (fun h => Or.inr (Nat.le_trans h (Nat.le_trans hLoHp hStHp0)))
          have hDisjLo : st.hp ≤ st0.fp ∨ st0.fp + maxR ≤ lo :=
            hHpFp.elim (fun h => Or.inl (Nat.le_trans hStHpLe h)) Or.inr
          refine ⟨9, 3, fun stB hB hCB => ?_⟩
          have hfpB : stB.fp = st0.fp := hB.fp.trans hfp
          refine exec_weaken (s_load (maxR := maxR) (k2 := 8) (h2 := 3) hCB
            hB.fn rfl (by rw [hfpB]; exact hFr) (by rw [hB.cs, hcs]; exact hCS) (sc_lt_m hMax) (sc_lt0_m hMax)
            (by rw [hB.reg scratch]; exact fit_fba_le (Nat.le_trans (Nat.add_le_add_left (by decide : 1 ≤ 3) _) (Nat.le_trans hHiC hStHpLe)) hHpFit) fun a1 ha1 hFr1 hCS1 hC1 => ?_)
            (by decide) (Nat.le_refl _) (fun _ h => h)
          have hfa1 : a1.fp = st0.fp := ha1.fp.trans hfpB
          have hhp1 : a1.hp = st.hp := ha1.hp.trans hB.hp
          have hPr1 : PresOutside2 st.mem a1.mem st0.fp (st0.fp + maxR) 0 0 := by rw [← hfpB, ← hB.mem]; exact ha1.pres (sc_lt_m hMax)
          refine exec_weaken (s_seq (maxR := maxR) (k1 := 6) (h1 := 3) (k2 := 2) (h2 := 0) hC1 hFr1 hCS1
            (fun hCA => exec_alloc3 (maxR := maxR) hCA ha1.fn ha1.pc hw hCS1 hFr1
              (sc_lt_m hMax) (sc_lt_m hMax) (sc_lt_m hMax) (r_lt_m hMax hd)
              add_ne_add add_ne_add add_ne_add (r_ne_add hd) (r_ne_add hd)
              (fit15 hw 6) (by rw [hhp1]; exact fit_fba_le hHp3 hHpFit)
              (by rw [hfa1, hhp1]; exact hDisjSt))
            fun a2 hA2 hFn2 hPC2 hfp2 hcs2 _ _ _ _ _ hFr2 hCS2 hC2 => ?_) (by decide) add0_r (fun _ h => h)
          rcases hA2 with ⟨hhp2, hBk2, hPr2, hRg2, h2Ptr, h2M0, h2M1, h2M2⟩
          have hfa2 : a2.fp = st0.fp := hfp2.trans hfa1
          have ha2sc : a2.reg scratch = st.reg scratch := (hRg2 scratch (sc_lt0_m hMax) sc_ne_add sc_ne_add).trans ((ha1.regNe scratch sc_ne_add).trans (hB.reg scratch))
          refine exec_weaken (s_mov (maxR := maxR) (k2 := 1) (h2 := 0) hC2 hFn2 hPC2 hFr2 hCS2 (r_lt_m hMax hd) (sc_lt_m hMax)
            fun a3 ha3 hFr3 hCS3 hC3 => ?_) (by decide) (Nat.le_refl _) (fun _ h => h)
          have hfa3 : a3.fp = st0.fp := ha3.fp.trans hfa2
          have ha3sc : a3.reg scratch = st.reg scratch := (ha3.regNe scratch (sc_ne_r hd)).trans ha2sc
          refine e_load (maxR := maxR) hC3 ha3.fn ha3.pc hFr3 hCS3 (sc_lt0_m hMax) (sc_lt0_m hMax)
            (by rw [ha3sc]; exact fit_fba_le (Nat.le_trans (Nat.add_le_add_left (by decide : 2 ≤ 3) _) (Nat.le_trans hHiC hStHpLe)) hHpFit) fun a4 ha4 => ?_
          have hfa4 : a4.fp = st0.fp := ha4.fp.trans hfa3
          have hhp4 : a4.hp = st.hp + 3 := by rw [ha4.hp, ha3.hp, hhp2, hhp1]
          have hPrSt4 : PresOutside2 st.mem a4.mem st0.fp (st0.fp + maxR) st.hp a4.hp :=
            presOutside2_trans (presOutside2_empty_right hPr1) <|
            presOutside2_trans (by rw [hhp4, ← hfa1, ← hhp1]; exact hPr2) <|
            presOutside2_trans (presOutside2_empty_right (by rw [← hfa2]; exact ha3.pres (maxR := maxR) (r_lt_m hMax hd)))
              (presOutside2_empty_right (by rw [← hfa3]; exact ha4.pres (maxR := maxR) (sc_lt0_m hMax)))
          have hPr24 : PresOutside2 a2.mem a4.mem st0.fp (st0.fp + maxR) 0 0 :=
            presOutside2_trans (by rw [← hfa2]; exact ha3.pres (r_lt_m hMax hd)) (by rw [← hfa3]; exact ha4.pres (sc_lt0_m hMax))
          have hMem24 : ∀ a, st.hp ≤ a → a < st.hp + 3 → a4.mem a = a2.mem a := fun a ha1' ha2' =>
            hPr24 a (disj_out_fp hDisjSt ha1' ha2') (Or.inr (Nat.zero_le _))
          have hHead4 : ReprFVal w a4.mem lo a4.hp (st.mem (st.reg scratch + 1)) x :=
            pres_repr_hp hHeadR hPrSt4 (by rw [hhp4]; exact Nat.le_add_right _ 3) hDisjLo
          have hAc4 : ReprFVal w a4.mem lo a4.hp (st.reg dstReg) (.list acc) :=
            pres_repr_hp hAc hPrSt4 (by rw [hhp4]; exact Nat.le_add_right _ 3) hDisjLo
          have hTail4 : ReprFVal w a4.mem lo a4.hp (a4.reg scratch) (.list rem') := by
            rw [ha4.regSelf, ha3sc]
            have hEqT : a3.mem (st.reg scratch + 2) = st.mem (st.reg scratch + 2) := by
              have hPrSt3 : PresOutside2 st.mem a3.mem st0.fp (st0.fp + maxR) st.hp (st.hp + 3) :=
                presOutside2_trans (presOutside2_empty_right hPr1) <|
                presOutside2_trans (by rw [← hfa1, ← hhp1]; exact hPr2)
                  (presOutside2_empty_right (by rw [← hfa2]; exact ha3.pres (maxR := maxR) (r_lt_m hMax hd)))
              exact hPrSt3 (st.reg scratch + 2) (disj_out_fp hDisjLo (Nat.le_trans hLoC (Nat.le_add_right _ 2)) (Nat.lt_of_lt_of_le (Nat.add_lt_add_left (by decide : 2 < 3) _) hHiC)) (Or.inl (Nat.lt_of_lt_of_le (Nat.add_lt_add_left (by decide : 2 < 3) _) hHiC))
            rw [hEqT]; exact pres_repr_hp hTailR hPrSt4 (by rw [hhp4]; exact Nat.le_add_right _ 3) hDisjLo
          have hNewCons : ReprFVal w a4.mem lo a4.hp (a4.reg dstReg) (.list (x :: acc)) := by
            rw [ReprFVal.cons_iff]
            have h4d : a4.reg dstReg = st.hp := by rw [ha4.regNe dstReg (r_ne_sc hd), ha3.regSelf, h2Ptr, hhp1]
            rw [h4d]
            refine ⟨Nat.le_trans hLoHp hStHp0, by rw [hhp4], by rw [hMem24 st.hp (Nat.le_refl _) (Nat.lt_add_of_pos_right (by decide : 0 < 3)), ← hhp1, h2M0], ?_, ?_⟩
            · rw [hMem24 (st.hp + 1) (Nat.le_succ _) (Nat.add_lt_add_left (by decide : 1 < 3) _), ← hhp1, h2M1, ha1.regSelf, hB.mem, hB.reg scratch]; exact hHead4
            · rw [hMem24 (st.hp + 2) (Nat.le_add_right _ 2) (Nat.add_lt_add_left (by decide : 2 < 3) _), ← hhp1, h2M2, ha1.regNe dstReg (r_ne_add hd), hB.reg dstReg]; exact hAc4
          dsimp only [varF, stepF, heapF]
          refine ⟨⟨rem', x :: acc, hfa4, by rw [ha4.cs, ha3.cs, hcs2, ha1.cs, hB.cs, hcs], by rw [ha4.bank0, ha3.bank0, hBk2, ha1.bank0, hB.bank0, hBk],
            (ha4.regNe (scratch + 4) add_ne_sc).trans ((ha3.regNe (scratch + 4) (add_ne_r hd)).trans ((hRg2 (scratch + 4) (sc_lt_m hMax) add_ne_add add_ne_add).trans ((ha1.regNe (scratch + 4) add_ne_add).trans ((hB.reg (scratch + 4)).trans hS4)))),
            by rw [hEqList, List.reverse_cons, List.append_assoc]; rfl, Nat.le_trans (Nat.le_succ _) hRemLe,
            by rw [hhp4]; exact ll2_hp_next hRemLe hHp,
            pres2_trans_hp hPr hPrSt4 hStHp0 (by rw [hhp4]; exact Nat.le_add_right _ 3),
            fun r hr hrd =>
              (ha4.regNe r (r_ne_sc hr)).trans ((ha3.regNe r hrd).trans ((hRg2 r (r_lt_m hMax hr) (r_ne_add hr) (r_ne_add hr)).trans ((ha1.regNe r (r_ne_add hr)).trans ((hB.reg r).trans (hRg r hr hrd))))),
            hTail4, hNewCons⟩,
            by rw [hhp4]; exact ll2_var_lt hRemLe hHp,
            by rw [hhp4, hHp]; exact ll2_step hRemLe,
            by rw [hhp4]; exact ll2_heap hRemLe hHp, fun _ hp => hp⟩)
    hInv0 hFn hPC)
    (by dsimp only [stepF]; rw [Nat.add_sub_cancel_left, Nat.mul_div_right _ (by decide : 0 < 3)])
    (by dsimp only [heapF]; rw [Nat.add_sub_cancel_left]) (fun _ h => h)

private structure DecPost (w maxR scratch posReg okReg dstReg heapB : Nat)
    (allBits : List Bool) (res : Option (FVal × List Bool)) (st0 st1 : VMState) : Prop where
  hpLe : st0.hp ≤ st1.hp
  hpSub : st1.hp - st0.hp ≤ heapB
  bank0 : st1.bank0 = st0.bank0
  pres : PresOutside2 st0.mem st1.mem st0.fp (st0.fp + maxR) st0.hp st1.hp
  reg : ∀ r < scratch, r ≠ posReg → r ≠ okReg → r ≠ dstReg → st1.reg r = st0.reg r
  resOk : match res with
    | some (v, rest) => st1.reg okReg = 1 ∧ st1.reg posReg = allBits.length - rest.length ∧
        ReprFVal w st1.mem st0.hp st1.hp (st1.reg dstReg) v
    | none => st1.reg okReg = 0

private theorem DecPost.of_mk_pc {w maxR scratch posReg okReg dstReg heapB pc' steps' : Nat}
    {allBits : List Bool} {res : Option (FVal × List Bool)} {st0 st1 : VMState}
    (h : DecPost w maxR scratch posReg okReg dstReg heapB allBits res st0 st1) :
    DecPost w maxR scratch posReg okReg dstReg heapB allBits res st0 { st1 with pc := pc', steps := steps' } :=
  ⟨h.hpLe, h.hpSub, h.bank0, h.pres, h.reg, h.resOk⟩

private theorem DecPost.from_mk_pc {w maxR scratch posReg okReg dstReg heapB pc' steps' : Nat}
    {allBits : List Bool} {res : Option (FVal × List Bool)} {st0 st1 : VMState}
    (h : DecPost w maxR scratch posReg okReg dstReg heapB allBits res { st0 with pc := pc', steps := steps' } st1) :
    DecPost w maxR scratch posReg okReg dstReg heapB allBits res st0 st1 :=
  ⟨h.hpLe, h.hpSub, h.bank0, h.pres, h.reg, h.resOk⟩

private theorem DecPost.toAnd {w maxR scratch posReg okReg dstReg heapB : Nat}
    {allBits : List Bool} {res : Option (FVal × List Bool)} {st0 st1 : VMState} :
    DecPost w maxR scratch posReg okReg dstReg heapB allBits res st0 st1 →
    st0.hp ≤ st1.hp ∧ st1.hp - st0.hp ≤ heapB ∧ st1.bank0 = st0.bank0 ∧
    PresOutside2 st0.mem st1.mem st0.fp (st0.fp + maxR) st0.hp st1.hp ∧
    (∀ r < scratch, r ≠ posReg → r ≠ okReg → r ≠ dstReg → st1.reg r = st0.reg r) ∧
    match res with
    | some (v, rest) => st1.reg okReg = 1 ∧ st1.reg posReg = allBits.length - rest.length ∧
        ReprFVal w st1.mem st0.hp st1.hp (st1.reg dstReg) v
    | none => st1.reg okReg = 0 :=
  fun h => ⟨h.hpLe, h.hpSub, h.bank0, h.pres, h.reg, h.resOk⟩

private inductive DecList1TailPost (w maxR posReg okReg scratch p : Nat) (elem : WireSchema)
    (allBits : List Bool) (b : Bool) (st0 st1 : VMState) : Prop where
  | mk
    (hpLe : st0.hp ≤ st1.hp)
    (bank0 : st1.bank0 = st0.bank0)
    (pres : PresOutside2 st0.mem st1.mem st0.fp (st0.fp + maxR) st0.hp st1.hp)
    (reg : ∀ r < scratch, r ≠ posReg → r ≠ okReg → st1.reg r = st0.reg r)
    (sc2 : st1.reg (scratch + 2) = 1)
    (res : if b = false then
        st1.hp = st0.hp ∧ st1.reg (scratch + 1) = 1 ∧ st1.reg okReg = 1 ∧ st1.reg posReg = p + 1 ∧ st1.reg scratch = st0.reg scratch
      else match decodeW w elem (allBits.drop (p + 1)) with
        | none => st1.hp - st0.hp ≤ decHeapBase elem + decHeapPerBit elem * decRemUsed w elem (allBits.drop (p + 1)) ∧
            st1.reg (scratch + 1) = 1 ∧ st1.reg okReg = 0
        | some (x, r1) => st1.hp - st0.hp ≤ decHeapBase elem + decHeapPerBit elem * decRemUsed w elem (allBits.drop (p + 1)) + 3 ∧
            st1.reg (scratch + 1) = 0 ∧ st1.reg okReg = 1 ∧ st1.reg posReg = allBits.length - r1.length ∧
            ∃ hpM, st0.hp ≤ hpM ∧ st1.hp = hpM + 3 ∧ st1.reg scratch = hpM ∧
              st1.mem hpM = 6 ∧ st1.mem (hpM + 2) = st0.reg scratch ∧
              ReprFVal w st1.mem st0.hp hpM (st1.mem (hpM + 1)) x)

private theorem DecList1TailPost.of_mk_pc {w maxR posReg okReg scratch p pc' s' : Nat} {elem : WireSchema}
    {allBits : List Bool} {b : Bool} {st0 st1 : VMState}
    (h : DecList1TailPost w maxR posReg okReg scratch p elem allBits b st0 st1) :
    DecList1TailPost w maxR posReg okReg scratch p elem allBits b st0 { st1 with pc := pc', steps := s' } := by
  rcases h with ⟨a, b, c, d, e, f⟩; exact ⟨a, b, c, d, e, f⟩

private theorem exec_decListLoop1Tail {w fba csc : Nat} {prog : VMProg} {rt : WireRTIds}
    {fnId basePC maxR bufReg posReg endReg okReg scratch buf p nWords : Nat}
    {elem : WireSchema} {allBits : List Bool} {b : Bool} {st0 : VMState}
    (hw : 64 ≤ w)
    (hElem : ∀ {basePC' pos' : Nat} {st : VMState},
      CodeAt prog fnId basePC' (compileStmt basePC' (compileDecSchema rt elem bufReg posReg endReg okReg (scratch + 3) (scratch + 4))) →
      st.curFn = fnId → st.pc = basePC' →
      Fits w (fba + st.fp + maxR) → 3 * (st.callStack.length + 1) ≤ csc → 1 ≤ st.hp →
      Fits w (fba + (st.hp + decHeapBase elem + decHeapPerBit elem * decRemUsed w elem (allBits.drop pos'))) →
      (st.hp + decHeapBase elem + decHeapPerBit elem * decRemUsed w elem (allBits.drop pos') ≤ st.fp ∨ st.fp + maxR ≤ st.hp) →
      (st.hp + decHeapBase elem + decHeapPerBit elem * decRemUsed w elem (allBits.drop pos') ≤ buf ∨ buf + nWords ≤ st.hp) →
      (buf + nWords ≤ st.fp ∨ st.fp + maxR ≤ buf) →
      st.reg bufReg = buf → st.reg posReg = pos' → st.reg endReg = allBits.length →
      pos' ≤ allBits.length → BufFits w st.mem buf nWords → BufSliceEq w st.mem buf 0 allBits →
      ExecAt w fba csc prog fnId basePC' (compileDecSchema rt elem bufReg posReg endReg okReg (scratch + 3) (scratch + 4)) st
        (decStepBase elem + decStepPerBit elem * decRemUsed w elem (allBits.drop pos'))
        (decHeapBase elem + decHeapPerBit elem * decRemUsed w elem (allBits.drop pos'))
        (DecPost w maxR (scratch + 4) posReg okReg (scratch + 3)
          (decHeapBase elem + decHeapPerBit elem * decRemUsed w elem (allBits.drop pos'))
          allBits (decodeW w elem (allBits.drop pos')) st))
    (hC : CodeAt prog fnId basePC (compileStmt basePC (.const (scratch + 4) 0 ;; .iteEq (scratch + 3) (scratch + 4) (.const (scratch + 1) 1) (compileDecSchema rt elem bufReg posReg endReg okReg (scratch + 3) (scratch + 4) ;; .iteEq okReg (scratch + 2) (alloc3Stmt (scratch + 4) (scratch + 5) 6 (scratch + 3) scratch ;; .mov scratch (scratch + 4)) (.const (scratch + 1) 1)))))
    (hFn : st0.curFn = fnId) (hPC : st0.pc = basePC)
    (hb : bufReg < scratch) (hp : posReg < scratch) (he : endReg < scratch) (hok : okReg < scratch)
    (hMax : scratch + 6 ≤ maxR) (hFr : Fits w (fba + st0.fp + maxR))
    (hCS : 3 * (st0.callStack.length + 1) ≤ csc) (hHp1 : 1 ≤ st0.hp)
    (hHpFit : b = true → Fits w (fba + (st0.hp + decHeapBase elem + decHeapPerBit elem * decRemUsed w elem (allBits.drop (p + 1)) + 3)))
    (hHpFp : b = true → (st0.hp + decHeapBase elem + decHeapPerBit elem * decRemUsed w elem (allBits.drop (p + 1)) + 3 ≤ st0.fp ∨ st0.fp + maxR ≤ st0.hp))
    (hHpBuf : b = true → (st0.hp + decHeapBase elem + decHeapPerBit elem * decRemUsed w elem (allBits.drop (p + 1)) + 3 ≤ buf ∨ buf + nWords ≤ st0.hp))
    (hDisj : buf + nWords ≤ st0.fp ∨ st0.fp + maxR ≤ buf)
    (hV : st0.reg (scratch + 1) = 0 ∧ st0.reg (scratch + 2) = 1 ∧ st0.reg (scratch + 3) = (if b then 1 else 0) ∧
      st0.reg okReg = 1 ∧ st0.reg bufReg = buf ∧ st0.reg posReg = p + 1 ∧ st0.reg endReg = allBits.length)
    (hPlt : p < allBits.length) (hAllLen : allBits.length ≤ nWords * w)
    (hFits : BufFits w st0.mem buf nWords) (hSlice : BufSliceEq w st0.mem buf 0 allBits) :
    ExecAt w fba csc prog fnId basePC
      (.const (scratch + 4) 0 ;; .iteEq (scratch + 3) (scratch + 4) (.const (scratch + 1) 1) (compileDecSchema rt elem bufReg posReg endReg okReg (scratch + 3) (scratch + 4) ;; .iteEq okReg (scratch + 2) (alloc3Stmt (scratch + 4) (scratch + 5) 6 (scratch + 3) scratch ;; .mov scratch (scratch + 4)) (.const (scratch + 1) 1)))
      st0
      (if b = false then 3
       else match decodeW w elem (allBits.drop (p + 1)) with
            | none => 6 + decStepBase elem + decStepPerBit elem * decRemUsed w elem (allBits.drop (p + 1))
            | some _ => 11 + decStepBase elem + decStepPerBit elem * decRemUsed w elem (allBits.drop (p + 1)))
      (if b = false then 0
       else match decodeW w elem (allBits.drop (p + 1)) with
            | none => decHeapBase elem + decHeapPerBit elem * decRemUsed w elem (allBits.drop (p + 1))
            | some _ => decHeapBase elem + decHeapPerBit elem * decRemUsed w elem (allBits.drop (p + 1)) + 3)
      (DecList1TailPost w maxR posReg okReg scratch p elem allBits b st0) := by
  have hCS0 : 3 * st0.callStack.length ≤ csc := cs_le hCS
  cases b with
  | false =>
      simp only [↓reduceIte]
      refine exec_weaken (s_const (maxR := maxR) (k2 := 2) (h2 := 0) hC hFn hPC hFr hCS0 (sc_lt_m hMax) (fit15 hw 0)
        fun a1 ha1 hFr1 hCS1 hC1 => ?_) (by decide) (Nat.le_refl _) (fun _ h => h)
      have h1bit : a1.reg (scratch + 3) = 0 := (ha1.regNe (scratch + 3) add_ne_add).trans hV.2.2.1
      refine exec_weaken (s_iteEq_then (maxR := maxR) (kT := 1) (hT := 0)
        hC1 ha1.fn ha1.pc hFr1 hCS1 (sc_le_m hMax) (sc_le_m hMax) (by rw [h1bit, ha1.regSelf])
        fun stT hB hFrT hCST hCT => e_const (maxR := maxR) hCT hB.fn rfl hFrT hCST (sc_lt_m hMax) (fit15 hw 1) fun a2 ha2 => by
          have hhp2 : a2.hp = st0.hp := ha2.hp.trans (hB.hp.trans ha1.hp)
          have hPr02 : PresOutside2 st0.mem a2.mem st0.fp (st0.fp + maxR) 0 0 :=
            presOutside2_trans (ha1.pres (maxR := maxR) (sc_lt_m hMax)) (by rw [← ha1.fp, ← hB.fp, ← hB.mem]; exact ha2.pres (maxR := maxR) (sc_lt_m hMax))
          exact ⟨by rw [hhp2], ha2.bank0.trans (hB.bank0.trans ha1.bank0), presOutside2_empty_right hPr02,
            fun r hr _ _ => (ha2.regNe r (r_ne_add hr)).trans ((hB.reg r).trans (ha1.regNe r (r_ne_add hr))),
            (ha2.regNe (scratch + 2) add_ne_add).trans ((hB.reg (scratch + 2)).trans ((ha1.regNe (scratch + 2) add_ne_add).trans hV.2.1)),
            by simp only [↓reduceIte]; exact ⟨hhp2, ha2.regSelf,
              (ha2.regNe okReg (r_ne_add hok)).trans ((hB.reg okReg).trans ((ha1.regNe okReg (r_ne_add hok)).trans hV.2.2.2.1)),
              (ha2.regNe posReg (r_ne_add hp)).trans ((hB.reg posReg).trans ((ha1.regNe posReg (r_ne_add hp)).trans hV.2.2.2.2.2.1)),
              (ha2.regNe scratch sc_ne_add).trans ((hB.reg scratch).trans (ha1.regNe scratch sc_ne_add))⟩⟩)
        (Nat.le_refl _) (Nat.le_refl _) (fun _ h => h)
  | true =>
      simp only [Bool.true_eq_false, ↓reduceIte]
      have hHpFitT := hHpFit rfl; have hHpFpT := hHpFp rfl; have hHpBufT := hHpBuf rfl
      set remE := decRemUsed w elem (allBits.drop (p + 1))
      dsimp only [remE] at hHpFitT hHpFpT hHpBufT
      cases hEd : decodeW w elem (allBits.drop (p + 1)) with
      | none =>
          dsimp only
          refine exec_weaken (s_const (maxR := maxR) (k2 := 5 + decStepBase elem + decStepPerBit elem * remE)
            (h2 := decHeapBase elem + decHeapPerBit elem * remE) hC hFn hPC hFr hCS0 (sc_lt_m hMax) (fit15 hw 0)
            fun a1 ha1 hFr1 hCS1 hC1 => ?_) add1_l2 (Nat.le_refl _) (fun _ h => h)
          have h1bit : a1.reg (scratch + 3) = 1 := (ha1.regNe (scratch + 3) add_ne_add).trans hV.2.2.1
          have hPr1 : PresOutside2 st0.mem a1.mem st0.fp (st0.fp + maxR) 0 0 := ha1.pres (maxR := maxR) (sc_lt_m hMax)
          have hBufEq1 : ∀ j < nWords, a1.mem (buf + j) = st0.mem (buf + j) := fun j hj => pres_buf_frame hPr1 (Nat.le_refl _) hDisj hj
          refine exec_weaken (s_iteEq_else (maxR := maxR) (kE := 3 + decStepBase elem + decStepPerBit elem * remE)
            (hE := decHeapBase elem + decHeapPerBit elem * remE)
            hC1 ha1.fn ha1.pc hFr1 hCS1 (sc_le_m hMax) (sc_le_m hMax)
            (by rw [h1bit, ha1.regSelf]; decide) (fun _ _ _ h => h.of_mk_pc)
            fun stE hB hFrE hCSE hCE => by
              refine exec_weaken (s_seq (maxR := maxR) (k1 := decStepBase elem + decStepPerBit elem * remE)
                (h1 := decHeapBase elem + decHeapPerBit elem * remE) (k2 := 3) (h2 := 0)
                hCE hFrE hCSE
                (fun hCE' => hElem (pos' := p + 1) hCE' hB.fn rfl hFrE (by rw [hB.cs, ha1.cs]; exact hCS) (by rw [hB.hp, ha1.hp]; exact hHp1)
                  (by rw [hB.hp, ha1.hp]; exact fit_fba_le (Nat.le_add_right _ 3) hHpFitT)
                  (by rw [hB.fp, ha1.fp, hB.hp, ha1.hp]; exact hHpFpT.elim (fun h => Or.inl (Nat.le_trans (Nat.le_add_right _ 3) h)) Or.inr)
                  (by rw [hB.hp, ha1.hp]; exact hHpBufT.elim (fun h => Or.inl (Nat.le_trans (Nat.le_add_right _ 3) h)) Or.inr)
                  (by rw [hB.fp, ha1.fp]; exact hDisj)
                  ((hB.reg bufReg).trans ((ha1.regNe bufReg (r_ne_add hb)).trans hV.2.2.2.2.1))
                  ((hB.reg posReg).trans ((ha1.regNe posReg (r_ne_add hp)).trans hV.2.2.2.2.2.1))
                  ((hB.reg endReg).trans ((ha1.regNe endReg (r_ne_add he)).trans hV.2.2.2.2.2.2)) hPlt
                  (fun j hj => by rw [hB.mem, hBufEq1 j hj]; exact hFits j hj)
                  (bufSliceEq_agree hSlice fun k hk => by rw [hB.mem]; exact hBufEq1 _ (div_lt_nw0 hk hAllLen)))
                fun a2 hA2 hFn2 hPC2 hfp2 hcs2 _ _ _ _ _ hFr2 hCS2 hC2 => ?_)
                (by rw [Nat.add_comm _ 3, ← Nat.add_assoc]) add0_r (fun _ h => h)
              rcases hA2 with ⟨hhp2a, hhp2b, hBk2, hPr2, hRg2, hRes2⟩
              rw [hEd] at hRes2
              have hfa2 : a2.fp = st0.fp := hfp2.trans (hB.fp.trans ha1.fp)
              have h2sc2 : a2.reg (scratch + 2) = 1 := (hRg2 (scratch + 2) add_lt_add (add_ne_r hp) (add_ne_r hok) add_ne_add).trans ((hB.reg (scratch + 2)).trans ((ha1.regNe (scratch + 2) add_ne_add).trans hV.2.1))
              exact s_iteEq_else (maxR := maxR) (kE := 1) (hE := 0)
                hC2 hFn2 hPC2 hFr2 hCS2 (r_le_m hMax hok) (sc_le_m hMax)
                (by rw [hRes2, h2sc2]; decide) (fun _ _ _ h => h.of_mk_pc)
                fun stE2 hB2 hFrE2 hCSE2 hCE2 => e_const (maxR := maxR) hCE2 hB2.fn rfl hFrE2 hCSE2 (sc_lt_m hMax) (fit15 hw 1) fun a3 ha3 => by
                  have hhp3 : a3.hp = a2.hp := ha3.hp.trans hB2.hp
                  have hPr03 : PresOutside2 st0.mem a3.mem st0.fp (st0.fp + maxR) st0.hp a3.hp :=
                    presOutside2_trans (presOutside2_empty_right hPr1) <|
                    presOutside2_trans (by rw [hhp3, ← ha1.fp, ← ha1.hp, ← hB.fp, ← hB.hp, ← hB.mem]; exact hPr2)
                      (presOutside2_empty_right (by rw [← hfa2, ← hB2.fp, ← hB2.mem]; exact ha3.pres (maxR := maxR) (sc_lt_m hMax)))
                  exact ⟨by rw [hhp3, ← ha1.hp, ← hB.hp]; exact hhp2a, ha3.bank0.trans (hB2.bank0.trans (hBk2.trans (hB.bank0.trans ha1.bank0))), hPr03,
                    fun r hr hrp hro => (ha3.regNe r (r_ne_add hr)).trans ((hB2.reg r).trans ((hRg2 r (lt_add hr) hrp hro (r_ne_add hr)).trans ((hB.reg r).trans (ha1.regNe r (r_ne_add hr))))),
                    (ha3.regNe (scratch + 2) add_ne_add).trans ((hB2.reg (scratch + 2)).trans h2sc2),
                    by simp only [Bool.true_eq_false, ↓reduceIte, hEd]
                       exact ⟨by rw [hhp3, ← ha1.hp, ← hB.hp]; exact hhp2b, ha3.regSelf, (ha3.regNe okReg (r_ne_add hok)).trans ((hB2.reg okReg).trans hRes2)⟩⟩)
            add_r2 (Nat.le_refl _) (fun _ h => h)
      | some pE =>
          obtain ⟨x, r1⟩ := pE; dsimp only
          refine exec_weaken (s_const (maxR := maxR) (k2 := 10 + decStepBase elem + decStepPerBit elem * remE)
            (h2 := decHeapBase elem + decHeapPerBit elem * remE + 3) hC hFn hPC hFr hCS0 (sc_lt_m hMax) (fit15 hw 0)
            fun a1 ha1 hFr1 hCS1 hC1 => ?_) add1_l2 (Nat.le_refl _) (fun _ h => h)
          have h1bit : a1.reg (scratch + 3) = 1 := (ha1.regNe (scratch + 3) add_ne_add).trans hV.2.2.1
          have hPr1 : PresOutside2 st0.mem a1.mem st0.fp (st0.fp + maxR) 0 0 := ha1.pres (maxR := maxR) (sc_lt_m hMax)
          have hBufEq1 : ∀ j < nWords, a1.mem (buf + j) = st0.mem (buf + j) := fun j hj => pres_buf_frame hPr1 (Nat.le_refl _) hDisj hj
          refine exec_weaken (s_iteEq_else (maxR := maxR) (kE := 8 + decStepBase elem + decStepPerBit elem * remE)
            (hE := decHeapBase elem + decHeapPerBit elem * remE + 3)
            hC1 ha1.fn ha1.pc hFr1 hCS1 (sc_le_m hMax) (sc_le_m hMax)
            (by rw [h1bit, ha1.regSelf]; decide) (fun _ _ _ h => h.of_mk_pc)
            fun stE hB hFrE hCSE hCE => by
              refine exec_weaken (s_seq (maxR := maxR) (k1 := decStepBase elem + decStepPerBit elem * remE)
                (h1 := decHeapBase elem + decHeapPerBit elem * remE) (k2 := 8) (h2 := 3)
                hCE hFrE hCSE
                (fun hCE' => hElem (pos' := p + 1) hCE' hB.fn rfl hFrE (by rw [hB.cs, ha1.cs]; exact hCS) (by rw [hB.hp, ha1.hp]; exact hHp1)
                  (by rw [hB.hp, ha1.hp]; exact fit_fba_le (Nat.le_add_right _ 3) hHpFitT)
                  (by rw [hB.fp, ha1.fp, hB.hp, ha1.hp]; exact hHpFpT.elim (fun h => Or.inl (Nat.le_trans (Nat.le_add_right _ 3) h)) Or.inr)
                  (by rw [hB.hp, ha1.hp]; exact hHpBufT.elim (fun h => Or.inl (Nat.le_trans (Nat.le_add_right _ 3) h)) Or.inr)
                  (by rw [hB.fp, ha1.fp]; exact hDisj)
                  ((hB.reg bufReg).trans ((ha1.regNe bufReg (r_ne_add hb)).trans hV.2.2.2.2.1))
                  ((hB.reg posReg).trans ((ha1.regNe posReg (r_ne_add hp)).trans hV.2.2.2.2.2.1))
                  ((hB.reg endReg).trans ((ha1.regNe endReg (r_ne_add he)).trans hV.2.2.2.2.2.2)) hPlt
                  (fun j hj => by rw [hB.mem, hBufEq1 j hj]; exact hFits j hj)
                  (bufSliceEq_agree hSlice fun k hk => by rw [hB.mem]; exact hBufEq1 _ (div_lt_nw0 hk hAllLen)))
                fun a2 hA2 hFn2 hPC2 hfp2 hcs2 _ _ _ _ _ hFr2 hCS2 hC2 => ?_)
                (by rw [Nat.add_comm _ 8, ← Nat.add_assoc]) (Nat.le_refl _) (fun _ h => h)
              rcases hA2 with ⟨hhp2a, hhp2b, hBk2, hPr2, hRg2, hRes2⟩
              rw [hEd] at hRes2; rcases hRes2 with ⟨h2ok, h2p, hX2⟩
              have hfa2 : a2.fp = st0.fp := hfp2.trans (hB.fp.trans ha1.fp)
              have hhp2a' : st0.hp ≤ a2.hp := by rwa [hB.hp, ha1.hp] at hhp2a
              have hhp2b' : a2.hp - st0.hp ≤ decHeapBase elem + decHeapPerBit elem * remE := by rwa [hB.hp, ha1.hp] at hhp2b
              have h2hpLe : a2.hp ≤ st0.hp + decHeapBase elem + decHeapPerBit elem * remE := by
                rw [Nat.add_assoc]; exact hp_add_le_of_sub hhp2a' hhp2b'
              have h2hp3Le : a2.hp + 3 ≤ st0.hp + decHeapBase elem + decHeapPerBit elem * remE + 3 := Nat.add_le_add_right h2hpLe 3
              have h2sc2 : a2.reg (scratch + 2) = 1 := (hRg2 (scratch + 2) add_lt_add (add_ne_r hp) (add_ne_r hok) add_ne_add).trans ((hB.reg (scratch + 2)).trans ((ha1.regNe (scratch + 2) add_ne_add).trans hV.2.1))
              have h2sc1 : a2.reg (scratch + 1) = 0 := (hRg2 (scratch + 1) add_lt_add (add_ne_r hp) (add_ne_r hok) add_ne_add).trans ((hB.reg (scratch + 1)).trans ((ha1.regNe (scratch + 1) add_ne_add).trans hV.1))
              have h2sc0 : a2.reg scratch = st0.reg scratch := (hRg2 scratch sc_lt_add (sc_ne_r hp) (sc_ne_r hok) sc_ne_add).trans ((hB.reg scratch).trans (ha1.regNe scratch sc_ne_add))
              exact s_iteEq_then (maxR := maxR) (kT := 7) (hT := 3)
                hC2 hFn2 hPC2 hFr2 hCS2 (r_le_m hMax hok) (sc_le_m hMax) (by rw [h2ok, h2sc2])
                fun stT2 hB2 hFrT2 hCST2 hCT2 => by
                  refine exec_weaken (s_seq (maxR := maxR) (k1 := 6) (h1 := 3) (k2 := 1) (h2 := 0)
                    hCT2 hFrT2 hCST2
                    (fun hCA => exec_alloc3 (maxR := maxR) hCA hB2.fn rfl hw hCST2 hFrT2
                      (sc_lt_m hMax) (sc_lt_m hMax) (sc_lt_m hMax) (sc_lt0_m hMax)
                      add_ne_add add_ne_add add_ne_add sc_ne_add sc_ne_add
                      (fit15 hw 6) (by rw [hB2.hp]; exact fit_fba_le h2hp3Le hHpFitT)
                      (by rw [hB2.fp, hB2.hp, hfa2]; exact disj_shift_g hHpFpT hhp2a' h2hp3Le))
                    fun a3 hA3 hFn3 hPC3 hfp3 _ _ _ _ _ _ hFr3 hCS3 hC3 => ?_) (by decide) add0_r (fun _ h => h)
                  rcases hA3 with ⟨hhp3, hBk3, hPr3, hRg3, h3Ptr, h3M0, h3M1, h3M2⟩
                  have hfa3 : a3.fp = st0.fp := hfp3.trans (hB2.fp.trans hfa2)
                  refine e_mov (maxR := maxR) hC3 hFn3 hPC3 hFr3 hCS3 (sc_lt0_m hMax) (sc_lt_m hMax) fun a4 ha4 => ?_
                  have hhp4 : a4.hp = a2.hp + 3 := ha4.hp.trans (hhp3.trans (by rw [hB2.hp]))
                  have hPr24 : PresOutside2 a2.mem a4.mem st0.fp (st0.fp + maxR) a2.hp a4.hp :=
                    presOutside2_trans (by rw [hhp4, ← hfa2, ← hB2.fp, ← hB2.hp, ← hB2.mem]; exact hPr3) (presOutside2_empty_right (by rw [← hfa3]; exact ha4.pres (maxR := maxR) (sc_lt0_m hMax)))
                  have hPr04 : PresOutside2 st0.mem a4.mem st0.fp (st0.fp + maxR) st0.hp a4.hp := by
                    rw [hB.fp, hB.hp, hB.mem, ha1.fp, ha1.hp] at hPr2
                    exact presOutside2_trans (presOutside2_empty_right hPr1)
                      (pres2_trans_hp hPr2 hPr24 hhp2a' (by rw [hhp4]; exact Nat.le_add_right _ 3))
                  have hDisj2 : a2.hp + 3 ≤ st0.fp ∨ st0.fp + maxR ≤ a2.hp := disj_shift_g hHpFpT hhp2a' h2hp3Le
                  have hMem34 : ∀ a, a2.hp ≤ a → a < a2.hp + 3 → a4.mem a = a3.mem a := fun a ha1' ha2' =>
                    ha4.memNe a (by rw [hfa3]; exact disj_ne_fp_range hDisj2 ha1' ha2' (sc_lt0_m hMax))
                  have hX4 : ReprFVal w a4.mem st0.hp a2.hp (a2.reg (scratch + 3)) x := by
                    rw [hB.hp, ha1.hp] at hX2
                    exact hX2.agree (fun a ha1' ha2' => hPr24 a (disj_out_fp hHpFpT ha1' (Nat.lt_of_lt_of_le ha2' (Nat.le_trans h2hpLe (Nat.le_add_right _ 3)))) (Or.inl ha2')) (Nat.le_refl _)
                  refine ⟨Nat.le_trans hhp2a' (by rw [hhp4]; exact Nat.le_add_right _ 3), ha4.bank0.trans (hBk3.trans (hB2.bank0.trans (hBk2.trans (hB.bank0.trans ha1.bank0)))), hPr04,
                    fun r hr hrp hro => (ha4.regNe r (r_ne_sc hr)).trans ((hRg3 r (r_lt_m hMax hr) (r_ne_add hr) (r_ne_add hr)).trans ((hB2.reg r).trans ((hRg2 r (lt_add hr) hrp hro (r_ne_add hr)).trans ((hB.reg r).trans (ha1.regNe r (r_ne_add hr)))))),
                    (ha4.regNe (scratch + 2) add_ne_sc).trans ((hRg3 (scratch + 2) (sc_lt_m hMax) add_ne_add add_ne_add).trans ((hB2.reg (scratch + 2)).trans h2sc2)),
                    by simp only [Bool.true_eq_false, ↓reduceIte, hEd]
                       refine ⟨by rw [hhp4]; exact hp_sub_le (by rw [← Nat.add_assoc st0.hp, ← Nat.add_assoc st0.hp]; exact h2hp3Le),
                         (ha4.regNe (scratch + 1) add_ne_sc).trans ((hRg3 (scratch + 1) (sc_lt_m hMax) add_ne_add add_ne_add).trans ((hB2.reg (scratch + 1)).trans h2sc1)),
                         (ha4.regNe okReg (r_ne_sc hok)).trans ((hRg3 okReg (r_lt_m hMax hok) (r_ne_add hok) (r_ne_add hok)).trans ((hB2.reg okReg).trans h2ok)),
                         (ha4.regNe posReg (r_ne_sc hp)).trans ((hRg3 posReg (r_lt_m hMax hp) (r_ne_add hp) (r_ne_add hp)).trans ((hB2.reg posReg).trans h2p)),
                         a2.hp, hhp2a', hhp4, ha4.regSelf.trans (h3Ptr.trans hB2.hp),
                         by rw [hMem34 a2.hp (Nat.le_refl _) (Nat.lt_add_of_pos_right (by decide : 0 < 3)), ← hB2.hp, h3M0],
                         by rw [hMem34 (a2.hp + 2) (Nat.le_add_right _ 2) (Nat.add_lt_add_left (by decide : 2 < 3) _), ← hB2.hp, h3M2, hB2.reg, h2sc0],
                         by rw [hMem34 (a2.hp + 1) (Nat.le_succ _) (Nat.add_lt_add_left (by decide : 1 < 3) _), ← hB2.hp, h3M1, hB2.reg, hB2.hp]; exact hX4⟩⟩)
            add_r2 (Nat.le_refl _) (fun _ h => h)

private inductive DecList1Inv (w maxR posReg okReg scratch pos0 : Nat) (elem : WireSchema)
    (allBits : List Bool) (st0 st : VMState) : Prop where
  | mk
    (fp : st.fp = st0.fp)
    (cs : st.callStack = st0.callStack)
    (bank0 : st.bank0 = st0.bank0)
    (hpLe : st0.hp ≤ st.hp)
    (hpB : st.hp + (if st.reg (scratch + 1) = 1 then 0 else decHeapPerBit (.list elem) * decRemUsed w (.list elem) (allBits.drop (st.reg posReg)) - 3 * listOutLen w elem (allBits.drop (st.reg posReg))) ≤
      st0.hp + (decHeapPerBit (.list elem) * decRemUsed w (.list elem) (allBits.drop pos0) - 3 * listOutLen w elem (allBits.drop pos0)))
    (doneLe : st.reg (scratch + 1) ≤ 1)
    (sc2 : st.reg (scratch + 2) = 1)
    (pres : PresOutside2 st0.mem st.mem st0.fp (st0.fp + maxR) st0.hp st.hp)
    (reg : ∀ r < scratch, r ≠ posReg → r ≠ okReg → st.reg r = st0.reg r)
    (stProp : if st.reg (scratch + 1) = 0 then
        st.reg okReg = 1 ∧ st.reg posReg ≤ allBits.length ∧
        ∃ accRev : List FVal,
          ReprFVal w st.mem st0.hp st.hp (st.reg scratch) (.list accRev) ∧
          decodeListAux (decodeW w elem) (allBits.drop pos0).length (allBits.drop pos0) =
            (decodeListAux (decodeW w elem) (allBits.drop (st.reg posReg)).length (allBits.drop (st.reg posReg))).map
              fun (xs, r) => (accRev.reverse ++ xs, r)
      else
        match decodeListAux (decodeW w elem) (allBits.drop pos0).length (allBits.drop pos0) with
        | some (xs, rest) => st.reg okReg = 1 ∧ st.reg posReg = allBits.length - rest.length ∧
            ReprFVal w st.mem st0.hp st.hp (st.reg scratch) (.list xs.reverse)
        | none => st.reg okReg = 0)

private inductive DecList1Post (w maxR posReg okReg scratch pos0 : Nat) (elem : WireSchema)
    (allBits : List Bool) (st0 st1 : VMState) : Prop where
  | mk
    (hpLe : st0.hp ≤ st1.hp)
    (hpSub : st1.hp - st0.hp ≤ decHeapPerBit (.list elem) * decRemUsed w (.list elem) (allBits.drop pos0) - 3 * listOutLen w elem (allBits.drop pos0))
    (bank0 : st1.bank0 = st0.bank0)
    (pres : PresOutside2 st0.mem st1.mem st0.fp (st0.fp + maxR) st0.hp st1.hp)
    (reg : ∀ r < scratch, r ≠ posReg → r ≠ okReg → st1.reg r = st0.reg r)
    (sc2 : st1.reg (scratch + 2) = 1)
    (res : match decodeListAux (decodeW w elem) (allBits.drop pos0).length (allBits.drop pos0) with
      | some (xs, rest) => st1.reg okReg = 1 ∧ st1.reg posReg = allBits.length - rest.length ∧
          ReprFVal w st1.mem st0.hp st1.hp (st1.reg scratch) (.list xs.reverse)
      | none => st1.reg okReg = 0)

private theorem DecList1Inv.iff_mk_pc {w maxR posReg okReg scratch pos0 pc' s' : Nat} {elem : WireSchema}
    {allBits : List Bool} {st0 st : VMState} :
    DecList1Inv w maxR posReg okReg scratch pos0 elem allBits st0 { st with pc := pc', steps := s' } ↔
    DecList1Inv w maxR posReg okReg scratch pos0 elem allBits st0 st :=
  ⟨fun h => by rcases h with ⟨a,b,c,d,e,f,g,i,j,k⟩; exact ⟨a,b,c,d,e,f,g,i,j,k⟩,
   fun h => by rcases h with ⟨a,b,c,d,e,f,g,i,j,k⟩; exact ⟨a,b,c,d,e,f,g,i,j,k⟩⟩

private theorem DecList1Post.of_mk_pc {w maxR posReg okReg scratch pos0 pc' s' : Nat} {elem : WireSchema}
    {allBits : List Bool} {st0 st1 : VMState}
    (h : DecList1Post w maxR posReg okReg scratch pos0 elem allBits st0 st1) :
    DecList1Post w maxR posReg okReg scratch pos0 elem allBits st0 { st1 with pc := pc', steps := s' } := by
  rcases h with ⟨a,b,c,d,e,f,g⟩; exact ⟨a,b,c,d,e,f,g⟩

private theorem exec_decListLoop1 {w fba csc : Nat} {prog : VMProg} {rt : WireRTIds}
    {fnId basePC maxR bufReg posReg endReg okReg scratch buf pos0 nWords : Nat}
    {elem : WireSchema} {allBits : List Bool} {st0 : VMState}
    (hLoadR : prog[rt.readBitId]? = some (compileFunc (rtReadBitBody w))) (hw : 64 ≤ w)
    (hElem : ∀ {basePC' pos' : Nat} {st : VMState},
      CodeAt prog fnId basePC' (compileStmt basePC' (compileDecSchema rt elem bufReg posReg endReg okReg (scratch + 3) (scratch + 4))) →
      st.curFn = fnId → st.pc = basePC' →
      Fits w (fba + st.fp + maxR) → 3 * (st.callStack.length + 1) ≤ csc → 1 ≤ st.hp →
      Fits w (fba + (st.hp + decHeapBase elem + decHeapPerBit elem * decRemUsed w elem (allBits.drop pos'))) →
      (st.hp + decHeapBase elem + decHeapPerBit elem * decRemUsed w elem (allBits.drop pos') ≤ st.fp ∨ st.fp + maxR ≤ st.hp) →
      (st.hp + decHeapBase elem + decHeapPerBit elem * decRemUsed w elem (allBits.drop pos') ≤ buf ∨ buf + nWords ≤ st.hp) →
      (buf + nWords ≤ st.fp ∨ st.fp + maxR ≤ buf) →
      st.reg bufReg = buf → st.reg posReg = pos' → st.reg endReg = allBits.length →
      pos' ≤ allBits.length → BufFits w st.mem buf nWords → BufSliceEq w st.mem buf 0 allBits →
      ExecAt w fba csc prog fnId basePC' (compileDecSchema rt elem bufReg posReg endReg okReg (scratch + 3) (scratch + 4)) st
        (decStepBase elem + decStepPerBit elem * decRemUsed w elem (allBits.drop pos'))
        (decHeapBase elem + decHeapPerBit elem * decRemUsed w elem (allBits.drop pos'))
        (DecPost w maxR (scratch + 4) posReg okReg (scratch + 3)
          (decHeapBase elem + decHeapPerBit elem * decRemUsed w elem (allBits.drop pos'))
          allBits (decodeW w elem (allBits.drop pos')) st))
    (hElemFit : SchemaFitsW w elem)
    (hC : CodeAt prog fnId basePC (compileStmt basePC (.whileNeq (scratch + 1) (scratch + 2) (call3Ret3 rt.readBitId (scratch + 4) bufReg posReg endReg okReg (scratch + 3) posReg ;; .iteEq okReg (scratch + 2) (.const (scratch + 4) 0 ;; .iteEq (scratch + 3) (scratch + 4) (.const (scratch + 1) 1) (compileDecSchema rt elem bufReg posReg endReg okReg (scratch + 3) (scratch + 4) ;; .iteEq okReg (scratch + 2) (alloc3Stmt (scratch + 4) (scratch + 5) 6 (scratch + 3) scratch ;; .mov scratch (scratch + 4)) (.const (scratch + 1) 1))) (.const (scratch + 1) 1)))))
    (hFn : st0.curFn = fnId) (hPC : st0.pc = basePC)
    (hb : bufReg < scratch) (hp : posReg < scratch) (he : endReg < scratch) (hok : okReg < scratch)
    (hbp : bufReg ≠ posReg) (hbo : bufReg ≠ okReg) (hep : endReg ≠ posReg) (heo : endReg ≠ okReg) (hop : okReg ≠ posReg)
    (hMax : scratch + 6 + decScratchRegs elem + rtMaxRegs ≤ maxR) (hFr : Fits w (fba + st0.fp + maxR))
    (hCS : 3 * (st0.callStack.length + 1) ≤ csc) (hHp1 : 1 ≤ st0.hp)
    (hHpFit : Fits w (fba + (st0.hp + decHeapPerBit (.list elem) * decRemUsed w (.list elem) (allBits.drop pos0))))
    (hHpFp : st0.hp + decHeapPerBit (.list elem) * decRemUsed w (.list elem) (allBits.drop pos0) ≤ st0.fp ∨ st0.fp + maxR ≤ st0.hp)
    (hHpBuf : st0.hp + decHeapPerBit (.list elem) * decRemUsed w (.list elem) (allBits.drop pos0) ≤ buf ∨ buf + nWords ≤ st0.hp)
    (hBufFit : Fits w (fba + (buf + nWords))) (hDisj : buf + nWords ≤ st0.fp ∨ st0.fp + maxR ≤ buf)
    (hV : st0.reg scratch = 0 ∧ st0.reg (scratch + 1) = 0 ∧ st0.reg (scratch + 2) = 1 ∧ st0.reg okReg = 1 ∧
      st0.reg bufReg = buf ∧ st0.reg posReg = pos0 ∧ st0.reg endReg = allBits.length)
    (hPosLe : pos0 ≤ allBits.length) (hAllLen : allBits.length ≤ nWords * w) (hEndFit : Fits w allBits.length)
    (hFits : BufFits w st0.mem buf nWords) (hSlice : BufSliceEq w st0.mem buf 0 allBits) :
    ExecAt w fba csc prog fnId basePC
      (.whileNeq (scratch + 1) (scratch + 2) (call3Ret3 rt.readBitId (scratch + 4) bufReg posReg endReg okReg (scratch + 3) posReg ;; .iteEq okReg (scratch + 2) (.const (scratch + 4) 0 ;; .iteEq (scratch + 3) (scratch + 4) (.const (scratch + 1) 1) (compileDecSchema rt elem bufReg posReg endReg okReg (scratch + 3) (scratch + 4) ;; .iteEq okReg (scratch + 2) (alloc3Stmt (scratch + 4) (scratch + 5) 6 (scratch + 3) scratch ;; .mov scratch (scratch + 4)) (.const (scratch + 1) 1))) (.const (scratch + 1) 1)))
      st0
      (32 + decStepPerBit (.list elem) * decRemUsed w (.list elem) (allBits.drop pos0) - 11 * listOutLen w elem (allBits.drop pos0))
      (decHeapPerBit (.list elem) * decRemUsed w (.list elem) (allBits.drop pos0) - 3 * listOutLen w elem (allBits.drop pos0))
      (DecList1Post w maxR posReg okReg scratch pos0 elem allBits st0) := by
  have hCS0 : 3 * st0.callStack.length ≤ csc := cs_le hCS
  have hMax0 : scratch + (6 + decScratchRegs elem) + rtMaxRegs ≤ maxR := by rw [← Nat.add_assoc]; exact hMax
  have hMax6 : scratch + 6 ≤ maxR := sc_le hMax0
  set slopeS := decStepPerBit (.list elem)
  set slopeH := decHeapPerBit (.list elem)
  set rem0 := decRemUsed w (.list elem) (allBits.drop pos0)
  set ol0 := listOutLen w elem (allBits.drop pos0)
  set res0 := decodeListAux (decodeW w elem) (allBits.drop pos0).length (allBits.drop pos0)
  have hSlopeS1 : decStepPerBit elem ≤ slopeS := Nat.le_max_left _ _
  have hSlopeS2 : 49 + decStepBase elem ≤ slopeS := Nat.le_max_right _ _
  have hSlopeH1 : decHeapPerBit elem ≤ slopeH := Nat.le_max_left _ _
  have hSlopeH2 : 6 + decHeapBase elem ≤ slopeH := Nat.le_max_right _ _
  have hSubBnd : ∀ bs, 11 * listOutLen w elem bs ≤ slopeS * decRemUsed w (.list elem) bs ∧
      3 * listOutLen w elem bs ≤ slopeH * decRemUsed w (.list elem) bs := fun bs =>
    ⟨Nat.mul_le_mul (Nat.le_trans (le_const_add_r (by decide : 11 ≤ 49)) hSlopeS2) (listOutLen_le_rem w elem bs),
     Nat.mul_le_mul (Nat.le_trans (le_const_add_r (by decide : 3 ≤ 6)) hSlopeH2) (listOutLen_le_rem w elem bs)⟩
  let varF : VMState → Nat := fun st => if st.reg (scratch + 1) = 1 then 0 else allBits.length - st.reg posReg + 1
  let stepF : VMState → Nat := fun st =>
    if st.reg (scratch + 1) = 1 then 1
    else 32 + slopeS * decRemUsed w (.list elem) (allBits.drop (st.reg posReg)) - 11 * listOutLen w elem (allBits.drop (st.reg posReg))
  let heapF : VMState → Nat := fun st =>
    if st.reg (scratch + 1) = 1 then 0
    else slopeH * decRemUsed w (.list elem) (allBits.drop (st.reg posReg)) - 3 * listOutLen w elem (allBits.drop (st.reg posReg))
  have hInv0 : DecList1Inv w maxR posReg okReg scratch pos0 elem allBits st0 st0 := by
    refine ⟨rfl, rfl, rfl, Nat.le_refl _, ?_, by rw [hV.2.1]; decide, hV.2.2.1, presOutside2_refl _ _ _ _ _, fun _ _ _ _ => rfl, ?_⟩
    · simp only [hV.2.1, hV.2.2.2.2.2.1, (by decide : (0 : Nat) ≠ 1), ↓reduceIte]; exact Nat.le_refl _
    · simp only [hV.2.1, ↓reduceIte]; refine ⟨hV.2.2.2.1, by rw [hV.2.2.2.2.2.1]; exact hPosLe, [], ?_, ?_⟩
      · rw [ReprFVal.nil_iff]; exact hV.1
      · rw [hV.2.2.2.2.2.1]; change res0 = res0.map _; cases res0 <;> simp
  have hInvMk : ∀ st' pc' s', DecList1Inv w maxR posReg okReg scratch pos0 elem allBits st0 { st' with pc := pc', steps := s' } ↔
      DecList1Inv w maxR posReg okReg scratch pos0 elem allBits st0 st' := fun _ _ _ => DecList1Inv.iff_mk_pc
  have hVarMk : ∀ st' pc' s', varF { st' with pc := pc', steps := s' } = varF st' := fun _ _ _ => rfl
  have hStepMk : ∀ st' pc' s', stepF { st' with pc := pc', steps := s' } = stepF st' := fun _ _ _ => rfl
  have hHeapMk : ∀ st' pc' s', heapF { st' with pc := pc', steps := s' } = heapF st' := fun _ _ _ => rfl
  refine exec_weaken (s_whileNeq_b (DecList1Inv w maxR posReg okReg scratch pos0 elem allBits st0) varF stepF heapF
    (fun _ st1 => DecList1Post w maxR posReg okReg scratch pos0 elem allBits st0 st1)
    hInvMk hVarMk hStepMk hHeapMk (fun _ _ _ _ => Iff.rfl) (fun _ _ _ _ h => h.of_mk_pc) hC
    (fun st hI => by obtain ⟨hfp, hcs, _⟩ := hI; exact ⟨by rw [hfp]; exact fit_fp hFr, by rw [hcs]; exact hCS0,
      by rw [hfp]; exact fit_reg hFr (sc_le hMax0), by rw [hfp]; exact fit_reg hFr (sc_le hMax0)⟩)
    (fun st hI heq => by
      obtain ⟨_, _, hBk, hHpLe, hHpB, _, hSc2, hPr, hRg, hSt⟩ := hI
      have h1 : st.reg (scratch + 1) = 1 := heq.trans hSc2
      simp only [h1, (by decide : (1 : Nat) ≠ 0), ↓reduceIte] at hSt
      have hSF : stepF st = 1 := by dsimp only [stepF]; simp only [h1, ↓reduceIte]
      refine ⟨by rw [hSF], hHpLe, hp_sub_le (by simp only [h1, ↓reduceIte, Nat.add_zero] at hHpB; exact hHpB), hBk, hPr, hRg, hSc2, hSt⟩)
    (fun st hI hne => by
      obtain ⟨hfp, hcs, hBk, hHpLe, hHpB, hDoneLe, hSc2, hPr, hRg, hSt⟩ := hI
      have hDone0 : st.reg (scratch + 1) = 0 := ll1_done0 hDoneLe (by rw [hSc2] at hne; exact hne)
      simp only [hDone0, ↓reduceIte] at hSt
      obtain ⟨hOk1, hPosSt, accRev, hAccR, hResEq⟩ := hSt
      set p := st.reg posReg
      have hHF0 : heapF st = slopeH * decRemUsed w (.list elem) (allBits.drop p) - 3 * listOutLen w elem (allBits.drop p) := by
        dsimp only [heapF, p]; simp only [hDone0, (by decide : (0 : Nat) ≠ 1), ↓reduceIte]
      have hSF0 : stepF st = 32 + slopeS * decRemUsed w (.list elem) (allBits.drop p) - 11 * listOutLen w elem (allBits.drop p) := by
        dsimp only [stepF, p]; simp only [hDone0, (by decide : (0 : Nat) ≠ 1), ↓reduceIte]
      have hHpCap : st.hp + heapF st ≤ st0.hp + decHeapPerBit (.list elem) * decRemUsed w (.list elem) (allBits.drop pos0) :=
        Nat.le_trans hHpB (Nat.add_le_add_left (Nat.sub_le _ _) _)
      have hStHpCap : st.hp ≤ st0.hp + decHeapPerBit (.list elem) * decRemUsed w (.list elem) (allBits.drop pos0) :=
        Nat.le_trans (Nat.le_add_right _ _) hHpCap
      have hBufEq0 : ∀ j < nWords, st.mem (buf + j) = st0.mem (buf + j) :=
        pres_buf_hp hPr hDisj (hHpBuf.elim (fun h => Or.inl (Nat.le_trans hStHpCap h)) Or.inr)
      by_cases hPlt : p < allBits.length
      · have hDropCons : allBits.drop p = allBits[p]'hPlt :: allBits.drop (p + 1) := drop_eq_cons_at hPlt
        set b := allBits[p]'hPlt
        set kTail := if b = false then 3 else match decodeW w elem (allBits.drop (p + 1)) with
          | none => 6 + decStepBase elem + decStepPerBit elem * decRemUsed w elem (allBits.drop (p + 1))
          | some _ => 11 + decStepBase elem + decStepPerBit elem * decRemUsed w elem (allBits.drop (p + 1))
        set hTail := if b = false then 0 else match decodeW w elem (allBits.drop (p + 1)) with
          | none => decHeapBase elem + decHeapPerBit elem * decRemUsed w elem (allBits.drop (p + 1))
          | some _ => decHeapBase elem + decHeapPerBit elem * decRemUsed w elem (allBits.drop (p + 1)) + 3
        have hHpRoom : b = true → decHeapBase elem + decHeapPerBit elem * decRemUsed w elem (allBits.drop (p + 1)) + 3 ≤ heapF st := by
          intro hbT
          rw [hHF0, hDropCons, hbT]
          have hM1 := Nat.mul_le_mul_right (decRemUsed w elem (allBits.drop (p + 1))) hSlopeH1
          cases hEd : decodeW w elem (allBits.drop (p + 1)) with
          | none =>
              have hR := decRemUsed_list_true_none hEd
              have hO : listOutLen w elem (true :: allBits.drop (p + 1)) = 0 := by unfold listOutLen; rw [decodeListAux_true_eq, hEd]
              rw [hR, hO, Nat.mul_add, Nat.mul_one]; exact ll1_hp_room_none hSlopeH2 hM1
          | some pE =>
              obtain ⟨x, r1⟩ := pE
              have hR := decRemUsed_list_true_some hEd
              have hOl := listOutLen_true_some hEd
              have hBR := (hSubBnd r1).2
              rw [hR, Nat.mul_add, Nat.mul_add, Nat.mul_one]
              cases htl : decodeListAux (decodeW w elem) r1.length r1 with
              | none => rw [htl] at hOl; rw [hOl.1]; exact ll1_hp_room_some_none hSlopeH2 hM1
              | some q =>
                  rw [htl] at hOl
                  have hBR2 : 3 * q.1.length ≤ slopeH * decRemUsed w (.list elem) r1 := by rw [← hOl.2]; exact hBR
                  rw [hOl.1]; exact ll1_hp_room_some_some hSlopeH2 hM1 hBR2
        refine ⟨24 + (kTail + 1), hTail, fun stB hB hCB => ?_⟩
        refine exec_weaken (s_seq (maxR := maxR) (k1 := 24) (h1 := 0) (k2 := kTail + 1) (h2 := hTail)
          hCB (by rw [hB.fp, hfp]; exact hFr) (by rw [hB.cs, hcs]; exact hCS0)
          (fun hCR => exec_call_readBit (buf := buf) (pos := p) (nWords := nWords) (allBits := allBits)
            hLoadR hw hCR hB.fn rfl (by rw [hB.fp, hfp]; exact hFr) (sc_max_shift_le hMax0) (by rw [hB.cs, hcs]; exact hCS)
            (lt_add hb) (lt_add hp) (lt_add he) (lt_add hok) add_lt_add (r_ne_add hok) hop (add_ne_r hp)
            hBufFit (by rw [hB.fp, hfp]; exact hDisj) ((hB.reg bufReg).trans ((hRg bufReg hb hbp hbo).trans hV.2.2.2.2.1))
            (hB.reg posReg) ((hB.reg endReg).trans ((hRg endReg he hep heo).trans hV.2.2.2.2.2.2)) hPosSt hAllLen hEndFit
            (fun j hj => by rw [hB.mem, hBufEq0 j hj]; exact hFits j hj)
            (bufSliceEq_agree hSlice fun k hk => by rw [hB.mem]; exact hBufEq0 _ (div_lt_nw0 hk hAllLen)))
          fun a1 hA1 hFn1 hPC1 hfp1 hcs1 _ _ _ _ _ hFr1 hCS1 hC1 => ?_) (Nat.le_refl _) add0_l (fun _ h => h)
        rcases hA1 with ⟨hhp1, hBk1, hPr1, hRg1, hRes1⟩
        simp only [hPlt, ↓reduceDIte] at hRes1; rcases hRes1 with ⟨h1ok, h1bit, h1p⟩
        have hfa1 : a1.fp = st0.fp := hfp1.trans (hB.fp.trans hfp)
        have hhp1' : a1.hp = st.hp := hhp1.trans hB.hp
        have h1sc2 : a1.reg (scratch + 2) = 1 := (hRg1 (scratch + 2) add_lt_add (add_ne_r hok) add_ne_add (add_ne_r hp)).trans ((hB.reg (scratch + 2)).trans hSc2)
        have hBufEq1 : ∀ j < nWords, a1.mem (buf + j) = st0.mem (buf + j) := fun j hj =>
          (pres_buf_hp (by rw [← hfp, ← hB.fp, ← hB.mem]; exact hPr1) hDisj (Or.inl (Nat.zero_le _)) j hj).trans (hBufEq0 j hj)
        exact s_iteEq_then (maxR := maxR) (kT := kTail) (hT := hTail)
          hC1 hFn1 hPC1 hFr1 hCS1 (r_le hMax0 hok) (sc_le hMax0) (by rw [h1ok, h1sc2])
          fun stT hBT hFrT _ hCT => exec_map (exec_decListLoop1Tail (b := b) (p := p) (buf := buf) (nWords := nWords) (allBits := allBits)
            hw hElem hCT hBT.fn rfl hb hp he hok hMax6 hFrT (by rw [hBT.cs, hcs1, hB.cs, hcs]; exact hCS)
            (by rw [hBT.hp, hhp1']; exact Nat.le_trans hHp1 hHpLe)
            (fun hbT => by rw [hBT.hp, hhp1']; exact fit_fba_le (Nat.le_trans (by rw [Nat.add_assoc st.hp, Nat.add_assoc st.hp]; exact Nat.add_le_add_left (hHpRoom hbT) st.hp) hHpCap) hHpFit)
            (fun hbT => by rw [hBT.fp, hfa1, hBT.hp, hhp1', Nat.add_assoc st.hp, Nat.add_assoc st.hp]; exact disj_shift_g hHpFp hHpLe (Nat.le_trans (Nat.add_le_add_left (hHpRoom hbT) st.hp) hHpCap))
            (fun hbT => by rw [hBT.hp, hhp1', Nat.add_assoc st.hp, Nat.add_assoc st.hp]; exact disj_shift_g hHpBuf hHpLe (Nat.le_trans (Nat.add_le_add_left (hHpRoom hbT) st.hp) hHpCap))
            (by rw [hBT.fp, hfa1]; exact hDisj)
            ⟨(hBT.reg (scratch + 1)).trans ((hRg1 (scratch + 1) add_lt_add (add_ne_r hok) add_ne_add (add_ne_r hp)).trans ((hB.reg (scratch + 1)).trans hDone0)),
             (hBT.reg (scratch + 2)).trans h1sc2, (hBT.reg (scratch + 3)).trans h1bit, (hBT.reg okReg).trans h1ok,
             (hBT.reg bufReg).trans ((hRg1 bufReg (lt_add hb) hbo (r_ne_add hb) hbp).trans ((hB.reg bufReg).trans ((hRg bufReg hb hbp hbo).trans hV.2.2.2.2.1))),
             (hBT.reg posReg).trans h1p,
             (hBT.reg endReg).trans ((hRg1 endReg (lt_add he) heo (r_ne_add he) hep).trans ((hB.reg endReg).trans ((hRg endReg he hep heo).trans hV.2.2.2.2.2.2)))⟩
            hPlt hAllLen (fun j hj => by rw [hBT.mem, hBufEq1 j hj]; exact hFits j hj)
            (bufSliceEq_agree hSlice fun k hk => by rw [hBT.mem]; exact hBufEq1 _ (div_lt_nw0 hk hAllLen)))
            (Nat.le_refl _) (Nat.le_refl _) fun a2 h_pat_ hfp2 hcs2 => by
              rcases h_pat_ with ⟨hhp2, hBk2, hPr2, hRg2, h2sc2, hTRes⟩
              have hfa2 : a2.fp = st0.fp := hfp2.trans (hBT.fp.trans hfa1)
              have hcs02 : a2.callStack = st0.callStack := hcs2.trans (hBT.cs.trans (hcs1.trans (hB.cs.trans hcs)))
              have hBk02 : a2.bank0 = st0.bank0 := hBk2.trans (hBT.bank0.trans (hBk1.trans (hB.bank0.trans hBk)))
              have hhp2' : st.hp ≤ a2.hp := by rwa [hBT.hp, hhp1'] at hhp2
              have hPrSt2 : PresOutside2 st.mem a2.mem st0.fp (st0.fp + maxR) st.hp a2.hp :=
                presOutside2_trans (presOutside2_empty_right (by rw [← hfp, ← hB.fp, ← hB.mem]; exact hPr1)) (by rw [← hfa1, ← hhp1', ← hBT.fp, ← hBT.hp, ← hBT.mem]; exact hPr2)
              have hPr02 : PresOutside2 st0.mem a2.mem st0.fp (st0.fp + maxR) st0.hp a2.hp :=
                pres2_trans_hp hPr hPrSt2 hHpLe hhp2'
              have hRg02 : ∀ r < scratch, r ≠ posReg → r ≠ okReg → a2.reg r = st0.reg r := fun r hr hrp hro =>
                (hRg2 r hr hrp hro).trans ((hBT.reg r).trans ((hRg1 r (lt_add hr) hro (r_ne_add hr) hrp).trans ((hB.reg r).trans (hRg r hr hrp hro))))
              dsimp only [varF, stepF, heapF]
              cases hb : b with
              | false =>
                  simp only [hb, ↓reduceIte] at hTRes
                  obtain ⟨h2hp, h2done, h2ok, h2p, h2sc0⟩ := hTRes
                  have h2hp' : a2.hp = st.hp := h2hp.trans (hBT.hp.trans hhp1')
                  have hDecF : decodeListAux (decodeW w elem) (allBits.drop p).length (allBits.drop p) = some ([], allBits.drop (p + 1)) := by
                    rw [hDropCons, hb]; simp [decodeListAux]
                  have hResF : decodeListAux (decodeW w elem) (allBits.drop pos0).length (allBits.drop pos0) = some (accRev.reverse, allBits.drop (p + 1)) := by rw [hResEq, hDecF]; simp
                  have hAcc2 : ReprFVal w a2.mem st0.hp a2.hp (a2.reg scratch) (.list accRev) := by
                    rw [h2sc0, hBT.reg, hRg1 scratch sc_lt_add (sc_ne_r hok) sc_ne_add (sc_ne_r hp), hB.reg, h2hp']
                    exact pres_repr_hp hAccR (by rw [h2hp'] at hPrSt2; exact hPrSt2) (Nat.le_refl _)
                      (hHpFp.elim (fun h => Or.inl (Nat.le_trans hStHpCap h)) Or.inr)
                  refine ⟨⟨hfa2, hcs02, hBk02, by rw [h2hp']; exact hHpLe,
                    by simp only [h2done, ↓reduceIte]; rw [h2hp', Nat.add_zero]; exact Nat.le_trans (Nat.le_add_right _ _) hHpB,
                    by rw [h2done], h2sc2, hPr02, hRg02,
                    by simp only [h2done, (by decide : (1 : Nat) ≠ 0), ↓reduceIte, hResF]
                       exact ⟨h2ok, by rw [h2p, List.length_drop]; exact (ll1_sub_sub_succ hPlt).symm, by simpa [List.reverse_reverse] using hAcc2⟩⟩,
                    by simp only [h2done, hDone0, ↓reduceIte, (by decide : (0 : Nat) ≠ 1)]; exact Nat.succ_pos _,
                    by simp only [h2done, ↓reduceIte]
                       have hRemF : decRemUsed w (.list elem) (allBits.drop p) = 1 := by
                         unfold decRemUsed
                         rw [show decodeW w (.list elem) (allBits.drop p) = (decodeListAux (decodeW w elem) (allBits.drop p).length (allBits.drop p)).map fun (xs, r) => (.list xs, r) from rfl, hDecF]
                         simp only [Option.map_some, List.length_drop]; exact ll1_sub_sub_1 hPlt
                       have hOlF : listOutLen w elem (allBits.drop p) = 0 := by unfold listOutLen; rw [hDecF]; rfl
                       dsimp only [kTail]; simp only [hb, ↓reduceIte]
                       change _ ≤ stepF st; rw [hSF0, hRemF, hOlF]; exact ll1_st_false (Nat.le_trans (Nat.le_add_right 49 _) hSlopeS2),
                    by simp only [h2done, ↓reduceIte]; dsimp only [hTail]; simp only [hb, ↓reduceIte]; exact Nat.zero_le _,
                    fun _ hp => hp⟩
              | true =>
                  simp only [hb, Bool.true_eq_false, ↓reduceIte] at hTRes
                  cases hEd : decodeW w elem (allBits.drop (p + 1)) with
                  | none =>
                      rw [hEd] at hTRes; obtain ⟨h2hpD, h2done, h2ok⟩ := hTRes
                      have h2hpD' : a2.hp - st.hp ≤ decHeapBase elem + decHeapPerBit elem * decRemUsed w elem (allBits.drop (p + 1)) := by rwa [hBT.hp, hhp1'] at h2hpD
                      have hResN : decodeListAux (decodeW w elem) (allBits.drop pos0).length (allBits.drop pos0) = none := by rw [hResEq, hDropCons, hb, decodeListAux_true_eq, hEd]; rfl
                      have hRemT : decRemUsed w (.list elem) (allBits.drop p) = 1 + decRemUsed w elem (allBits.drop (p + 1)) := by
                        rw [hDropCons, hb]; exact decRemUsed_list_true_none hEd
                      have hOlT : listOutLen w elem (allBits.drop p) = 0 := by unfold listOutLen; rw [hDropCons, hb, decodeListAux_true_eq, hEd]
                      have hRm := hHpRoom hb
                      refine ⟨⟨hfa2, hcs02, hBk02, Nat.le_trans hHpLe hhp2',
                        by simp only [h2done, ↓reduceIte, Nat.add_zero]; exact Nat.le_trans (hp_add_le_of_sub hhp2' (Nat.le_trans h2hpD' (Nat.le_trans (Nat.le_add_right _ 3) hRm))) hHpB,
                        by rw [h2done], h2sc2, hPr02, hRg02,
                        by simp only [h2done, (by decide : (1 : Nat) ≠ 0), ↓reduceIte, hResN]; exact h2ok⟩,
                        by simp only [h2done, hDone0, ↓reduceIte, (by decide : (0 : Nat) ≠ 1)]; exact Nat.succ_pos _,
                        by simp only [h2done, ↓reduceIte]; dsimp only [kTail]; simp only [hb, Bool.true_eq_false, ↓reduceIte, hEd]
                           change 24 + (6 + decStepBase elem + decStepPerBit elem * decRemUsed w elem (allBits.drop (p + 1)) + 1) + 2 + 1 ≤ stepF st
                           rw [hSF0, hRemT, hOlT, Nat.mul_add, Nat.mul_one]
                           exact ll1_st_true_none hSlopeS2 (Nat.mul_le_mul_right _ hSlopeS1),
                        by simp only [h2done, ↓reduceIte]; dsimp only [hTail]; simp only [hb, Bool.true_eq_false, ↓reduceIte, hEd]
                           change decHeapBase elem + decHeapPerBit elem * decRemUsed w elem (allBits.drop (p + 1)) + 0 ≤ heapF st
                           rw [hHF0, hRemT, hOlT, Nat.mul_zero, Nat.sub_zero, Nat.mul_add, Nat.mul_one, Nat.add_zero]
                           exact Nat.add_le_add (Nat.le_trans (Nat.le_add_left _ 6) hSlopeH2) (Nat.mul_le_mul_right _ hSlopeH1),
                        fun _ hp => hp⟩
                  | some pE =>
                      obtain ⟨x, r1⟩ := pE; rw [hEd] at hTRes
                      obtain ⟨h2hpD, h2done, h2ok, h2p, hpM, hHpML, h2hpM, h2sc0, hM0, hM2, hXM⟩ := hTRes
                      have h2hpD' : a2.hp - st.hp ≤ decHeapBase elem + decHeapPerBit elem * decRemUsed w elem (allBits.drop (p + 1)) + 3 := by rwa [hBT.hp, hhp1'] at h2hpD
                      have hR1Len : r1.length ≤ (allBits.drop (p + 1)).length := decodeCore_len_le hEd
                      have hR1Drop : r1 = allBits.drop (allBits.length - r1.length) :=
                        rest_eq_allBits_drop hPlt hR1Len (decodeW_rest_eq_drop hElemFit hEd)
                      have hRemT : decRemUsed w (.list elem) (allBits.drop p) =
                          1 + decRemUsed w elem (allBits.drop (p + 1)) + decRemUsed w (.list elem) r1 := by
                        rw [hDropCons, hb]; exact decRemUsed_list_true_some hEd
                      have hOlRel := listOutLen_true_some hEd
                      set remE := decRemUsed w elem (allBits.drop (p + 1))
                      set remR := decRemUsed w (.list elem) r1
                      have hBndR := hSubBnd r1
                      have hHeapStep : decHeapBase elem + decHeapPerBit elem * remE + 3 +
                          (slopeH * remR - 3 * listOutLen w elem r1) ≤ heapF st := by
                        rw [hHF0, hRemT, hDropCons, hb]
                        have hM1 := Nat.mul_le_mul_right remE hSlopeH1
                        rw [Nat.mul_add, Nat.mul_add, Nat.mul_one]
                        cases htl : decodeListAux (decodeW w elem) r1.length r1 with
                        | none => rw [htl] at hOlRel; rw [hOlRel.1, hOlRel.2]; exact ll1_hp_step_none hSlopeH2 hM1
                        | some q =>
                            rw [htl] at hOlRel
                            have hBR2 : 3 * q.1.length ≤ slopeH * remR := by rw [← hOlRel.2]; exact hBndR.2
                            rw [hOlRel.1, hOlRel.2]; exact ll1_hp_step_some hSlopeH2 hM1 hBR2
                      have hStepStep : 24 + (11 + decStepBase elem + decStepPerBit elem * remE + 1) + 2 +
                          (32 + slopeS * remR - 11 * listOutLen w elem r1) ≤ stepF st := by
                        rw [hSF0, hRemT, hDropCons, hb]
                        have hM1 := Nat.mul_le_mul_right remE hSlopeS1
                        rw [Nat.mul_add, Nat.mul_add, Nat.mul_one]
                        cases htl : decodeListAux (decodeW w elem) r1.length r1 with
                        | none => rw [htl] at hOlRel; rw [hOlRel.1, hOlRel.2]; exact ll1_st_step_none hSlopeS2 hM1
                        | some q =>
                            rw [htl] at hOlRel
                            have hBR1 : 11 * q.1.length ≤ slopeS * remR := by rw [← hOlRel.2]; exact hBndR.1
                            rw [hOlRel.1, hOlRel.2]; exact ll1_st_step_some hSlopeS2 hM1 hBR1
                      have hNewR : ReprFVal w a2.mem st0.hp a2.hp (a2.reg scratch) (.list (x :: accRev)) := by
                        rw [ReprFVal.cons_iff, h2sc0]
                        rw [hBT.hp, hhp1'] at hHpML hXM
                        refine ⟨Nat.le_trans hHpLe hHpML, by rw [h2hpM], hM0, (hXM.mono_lo hHpLe).mono_hp_same (by rw [h2hpM]; exact Nat.le_add_right _ 3), ?_⟩
                        rw [hM2, hBT.reg, hRg1 scratch sc_lt_add (sc_ne_r hok) sc_ne_add (sc_ne_r hp), hB.reg]
                        exact pres_repr_hp hAccR hPrSt2 hhp2' (hHpFp.elim (fun h => Or.inl (Nat.le_trans hStHpCap h)) Or.inr)
                      refine ⟨⟨hfa2, hcs02, hBk02, Nat.le_trans hHpLe hhp2',
                        by simp only [h2done, (by decide : (0 : Nat) ≠ 1), ↓reduceIte, h2p, ← hR1Drop]
                           change a2.hp + (slopeH * remR - 3 * listOutLen w elem r1) ≤ _
                           exact ll1_hp_cap_add hhp2' h2hpD' hHeapStep hHpB,
                        by rw [h2done]; decide, h2sc2, hPr02, hRg02,
                        by simp only [h2done, ↓reduceIte]
                           refine ⟨h2ok, by rw [h2p]; exact Nat.sub_le _ _, x :: accRev, hNewR, ?_⟩
                           rw [h2p, ← hR1Drop, hResEq, hDropCons, hb, decodeListAux_true_eq, hEd]
                           cases htl : decodeListAux (decodeW w elem) r1.length r1 <;> simp [htl, List.reverse_cons, List.append_assoc]⟩,
                        by simp only [h2done, hDone0, (by decide : (0 : Nat) ≠ 1), ↓reduceIte, h2p]
                           rw [List.length_drop] at hR1Len; exact ll1_var_lt hPlt hR1Len,
                        by simp only [h2done, (by decide : (0 : Nat) ≠ 1), ↓reduceIte, h2p, ← hR1Drop]
                           dsimp only [kTail]; simp only [hb, Bool.true_eq_false, ↓reduceIte, hEd]
                           change _ ≤ stepF st; exact hStepStep,
                        by simp only [h2done, (by decide : (0 : Nat) ≠ 1), ↓reduceIte, h2p, ← hR1Drop]
                           dsimp only [hTail]; simp only [hb, Bool.true_eq_false, ↓reduceIte, hEd]
                           change _ ≤ heapF st; exact hHeapStep,
                        fun _ hp => hp⟩
      · have hDropNil : allBits.drop p = [] := List.drop_eq_nil_of_le (Nat.not_lt.mp hPlt)
        have hResN : decodeListAux (decodeW w elem) (allBits.drop pos0).length (allBits.drop pos0) = none := by rw [hResEq, hDropNil]; simp [decodeListAux]
        refine ⟨27, 0, fun stB hB hCB => ?_⟩
        refine exec_weaken (s_seq (maxR := maxR) (k1 := 24) (h1 := 0) (k2 := 3) (h2 := 0)
          hCB (by rw [hB.fp, hfp]; exact hFr) (by rw [hB.cs, hcs]; exact hCS0)
          (fun hCR => exec_call_readBit (buf := buf) (pos := p) (nWords := nWords) (allBits := allBits)
            hLoadR hw hCR hB.fn rfl (by rw [hB.fp, hfp]; exact hFr) (sc_max_shift_le hMax0) (by rw [hB.cs, hcs]; exact hCS)
            (lt_add hb) (lt_add hp) (lt_add he) (lt_add hok) add_lt_add (r_ne_add hok) hop (add_ne_r hp)
            hBufFit (by rw [hB.fp, hfp]; exact hDisj) ((hB.reg bufReg).trans ((hRg bufReg hb hbp hbo).trans hV.2.2.2.2.1))
            (hB.reg posReg) ((hB.reg endReg).trans ((hRg endReg he hep heo).trans hV.2.2.2.2.2.2)) hPosSt hAllLen hEndFit
            (fun j hj => by rw [hB.mem, hBufEq0 j hj]; exact hFits j hj)
            (bufSliceEq_agree hSlice fun k hk => by rw [hB.mem]; exact hBufEq0 _ (div_lt_nw0 hk hAllLen)))
          fun a1 hA1 hFn1 hPC1 hfp1 hcs1 _ _ _ _ _ hFr1 hCS1 hC1 => ?_) (by decide) (Nat.le_refl _) (fun _ h => h)
        rcases hA1 with ⟨hhp1, hBk1, hPr1, hRg1, hRes1⟩
        simp only [hPlt, ↓reduceDIte] at hRes1; rcases hRes1 with ⟨h1ok, _, _⟩
        have hfa1 : a1.fp = st0.fp := hfp1.trans (hB.fp.trans hfp)
        have h1sc2 : a1.reg (scratch + 2) = 1 := (hRg1 (scratch + 2) add_lt_add (add_ne_r hok) add_ne_add (add_ne_r hp)).trans ((hB.reg (scratch + 2)).trans hSc2)
        exact s_iteEq_else (maxR := maxR) (kE := 1) (hE := 0)
          hC1 hFn1 hPC1 hFr1 hCS1 (r_le hMax0 hok) (sc_le hMax0)
          (by rw [h1ok, h1sc2]; decide)
          (fun _ _ _ h => WhileStepPlain.of_mk_pc hInvMk hVarMk hStepMk hHeapMk (fun _ _ _ _ => Iff.rfl) h)
          fun stE hBE hFrE hCSE hCE => e_const (maxR := maxR) hCE hBE.fn rfl hFrE hCSE (sc_lt hMax0) (fit15 hw 1) fun a2 ha2 => by
            have hfa2 : a2.fp = st0.fp := ha2.fp.trans (hBE.fp.trans hfa1)
            have hhp2 : a2.hp = st.hp := ha2.hp.trans (hBE.hp.trans (hhp1.trans hB.hp))
            have hPrSt2 : PresOutside2 st.mem a2.mem st0.fp (st0.fp + maxR) 0 0 :=
              presOutside2_trans (by rw [← hfp, ← hB.fp, ← hB.mem]; exact hPr1) (by rw [← hfa1, ← hBE.fp, ← hBE.mem]; exact ha2.pres (maxR := maxR) (sc_lt hMax0))
            dsimp only [varF, stepF, heapF]
            refine ⟨⟨hfa2, by rw [ha2.cs, hBE.cs, hcs1, hB.cs, hcs], by rw [ha2.bank0, hBE.bank0, hBk1, hB.bank0, hBk],
              by rw [hhp2]; exact hHpLe, by simp only [ha2.regSelf, ↓reduceIte]; rw [hhp2, Nat.add_zero]; exact Nat.le_trans (Nat.le_add_right _ _) hHpB,
              by rw [ha2.regSelf],
              (ha2.regNe (scratch + 2) add_ne_add).trans ((hBE.reg (scratch + 2)).trans h1sc2),
              presOutside2_trans (by rw [hhp2]; exact hPr) (presOutside2_empty_right hPrSt2),
              fun r hr hrp hro => (ha2.regNe r (r_ne_add hr)).trans ((hBE.reg r).trans ((hRg1 r (lt_add hr) hro (r_ne_add hr) hrp).trans ((hB.reg r).trans (hRg r hr hrp hro)))),
              by simp only [ha2.regSelf, (by decide : (1 : Nat) ≠ 0), ↓reduceIte, hResN]
                 exact (ha2.regNe okReg (r_ne_add hok)).trans ((hBE.reg okReg).trans h1ok)⟩,
              by simp only [ha2.regSelf, hDone0, ↓reduceIte, (by decide : (0 : Nat) ≠ 1)]; exact Nat.succ_pos _,
              by simp only [ha2.regSelf, ↓reduceIte]
                 have hOl0 : listOutLen w elem (allBits.drop p) = 0 := by unfold listOutLen; rw [hDropNil]; simp [decodeListAux]
                 change _ ≤ stepF st; rw [hSF0, hOl0, Nat.mul_zero, Nat.sub_zero]; exact le_const_add_r (by decide : 27 + 2 + 1 ≤ 32),
              by simp only [ha2.regSelf, ↓reduceIte]; exact Nat.zero_le _, fun _ hp => hp⟩)
    hInv0 hFn hPC)
    (by dsimp only [stepF]; simp only [hV.2.1, hV.2.2.2.2.2.1, (by decide : (0 : Nat) ≠ 1), ↓reduceIte]; exact Nat.le_refl _)
    (by dsimp only [heapF]; simp only [hV.2.1, hV.2.2.2.2.2.1, (by decide : (0 : Nat) ≠ 1), ↓reduceIte]; exact Nat.le_refl _)
    (fun _ h => h)

private theorem exec_decBranches {w fba csc : Nat} {prog : VMProg} {rt : WireRTIds}
    {fnId maxR tagReg bufReg posReg endReg okReg payReg scratch buf nWords : Nat}
    {allBits : List Bool} (bs : List WireSchema)
    (hElem : ∀ x ∈ bs, ∀ {basePC' pos' : Nat} {st : VMState},
      CodeAt prog fnId basePC' (compileStmt basePC' (compileDecSchema rt x bufReg posReg endReg okReg payReg (scratch + 1))) →
      st.curFn = fnId → st.pc = basePC' → SchemaFitsW w x →
      Fits w (fba + st.fp + maxR) → 3 * (st.callStack.length + 1) ≤ csc → 1 ≤ st.hp →
      Fits w (fba + (st.hp + decHeapBase x + decHeapPerBit x * decRemUsed w x (allBits.drop pos'))) →
      (st.hp + decHeapBase x + decHeapPerBit x * decRemUsed w x (allBits.drop pos') ≤ st.fp ∨ st.fp + maxR ≤ st.hp) →
      (st.hp + decHeapBase x + decHeapPerBit x * decRemUsed w x (allBits.drop pos') ≤ buf ∨ buf + nWords ≤ st.hp) →
      (buf + nWords ≤ st.fp ∨ st.fp + maxR ≤ buf) →
      st.reg bufReg = buf → st.reg posReg = pos' → st.reg endReg = allBits.length →
      pos' ≤ allBits.length → BufFits w st.mem buf nWords → BufSliceEq w st.mem buf 0 allBits →
      ExecAt w fba csc prog fnId basePC' (compileDecSchema rt x bufReg posReg endReg okReg payReg (scratch + 1)) st
        (decStepBase x + decStepPerBit x * decRemUsed w x (allBits.drop pos'))
        (decHeapBase x + decHeapPerBit x * decRemUsed w x (allBits.drop pos'))
        (DecPost w maxR (scratch + 1) posReg okReg payReg
          (decHeapBase x + decHeapPerBit x * decRemUsed w x (allBits.drop pos'))
          allBits (decodeW w x (allBits.drop pos')) st)) :
    ∀ {idx t basePC pos0 : Nat} {st0 : VMState},
      CodeAt prog fnId basePC (compileStmt basePC (compileDecBranches rt bs idx tagReg bufReg posReg endReg okReg payReg scratch)) →
      st0.curFn = fnId → st0.pc = basePC →
      Fits w (idx + bs.length) → WireSchema.fitsWList w bs →
      tagReg < scratch → bufReg < scratch → posReg < scratch → endReg < scratch → okReg < scratch → payReg < scratch →
      scratch + decScratchRegsBranches bs + rtMaxRegs ≤ maxR →
      Fits w (fba + st0.fp + maxR) → 3 * (st0.callStack.length + 1) ≤ csc → 1 ≤ st0.hp →
      Fits w (fba + (st0.hp + decHeapBaseBranches bs + decHeapPerBitBranches bs * (match bs[t]? with | some s => decRemUsed w s (allBits.drop pos0) | none => 0))) →
      (st0.hp + decHeapBaseBranches bs + decHeapPerBitBranches bs * (match bs[t]? with | some s => decRemUsed w s (allBits.drop pos0) | none => 0) ≤ st0.fp ∨ st0.fp + maxR ≤ st0.hp) →
      (st0.hp + decHeapBaseBranches bs + decHeapPerBitBranches bs * (match bs[t]? with | some s => decRemUsed w s (allBits.drop pos0) | none => 0) ≤ buf ∨ buf + nWords ≤ st0.hp) →
      (buf + nWords ≤ st0.fp ∨ st0.fp + maxR ≤ buf) →
      st0.reg tagReg = idx + t → st0.reg bufReg = buf → st0.reg posReg = pos0 → st0.reg endReg = allBits.length →
      pos0 ≤ allBits.length → allBits.length ≤ nWords * w → BufFits w st0.mem buf nWords → BufSliceEq w st0.mem buf 0 allBits →
      ExecAt w fba csc prog fnId basePC (compileDecBranches rt bs idx tagReg bufReg posReg endReg okReg payReg scratch) st0
        (1 + 3 * bs.length + decStepBaseBranches bs + decStepPerBitBranches bs * (match bs[t]? with | some s => decRemUsed w s (allBits.drop pos0) | none => 0))
        (decHeapBaseBranches bs + decHeapPerBitBranches bs * (match bs[t]? with | some s => decRemUsed w s (allBits.drop pos0) | none => 0))
        (DecPost w maxR scratch posReg okReg payReg
          (decHeapBaseBranches bs + decHeapPerBitBranches bs * (match bs[t]? with | some s => decRemUsed w s (allBits.drop pos0) | none => 0))
          allBits (match bs[t]? with | none => none | some s => decodeW w s (allBits.drop pos0)) st0) := by
  induction bs with
  | nil =>
      intro idx t basePC pos0 st0 hC hFn hPC hIdxLen _ _ _ _ _ hok _ hMax hFr hCS _ _ _ _ _ _ _ _ _ _ _ _ _
      refine exec_weaken (e_const (maxR := maxR) hC hFn hPC hFr (cs_le hCS) (r_lt hMax hok) (Nat.lt_of_le_of_lt (Nat.zero_le _) hIdxLen) fun s1 h1 => ?_)
        (by simp) (Nat.zero_le _) (fun _ h => h)
      exact ⟨by rw [h1.hp], by rw [h1.hp]; simp, h1.bank0, presOutside2_empty_right (h1.pres (r_lt hMax hok)),
        fun r _ _ hro _ => h1.regNe r hro, by simp [h1.regSelf]⟩
  | cons x xs ih =>
      intro idx t basePC pos0 st0 hC hFn hPC hIdxLen hFL hTag hBuf hPos hEnd hOk hPay hMax hFr hCS hHp1 hHpFit hHpFp hHpBuf hDisj hRtag hRbuf hRpos hRend hPosLe hAllLen hFits hSlice
      have hCS0 : 3 * st0.callStack.length ≤ csc := cs_le hCS
      dsimp only [decScratchRegsBranches] at hMax
      set remB := match (x :: xs)[t]? with | some s => decRemUsed w s (allBits.drop pos0) | none => 0
      refine exec_weaken (s_const (maxR := maxR)
        (k2 := 3 * (xs.length + 1) + decStepBaseBranches (x :: xs) + decStepPerBitBranches (x :: xs) * remB)
        (h2 := decHeapBaseBranches (x :: xs) + decHeapPerBitBranches (x :: xs) * remB)
        hC hFn hPC hFr hCS0 (sc_lt0 hMax) (Nat.lt_of_le_of_lt (Nat.le_add_right _ _) hIdxLen) fun s1 h1 hFr1 _ hC1 => ?_)
        (by simp only [List.length_cons]; exact Nat.le_of_eq (by rw [Nat.add_comm _ 1, ← Nat.add_assoc, ← Nat.add_assoc])) (Nat.le_refl _) (fun _ h => h)
      have hBufEq1 : ∀ j < nWords, s1.mem (buf + j) = st0.mem (buf + j) := fun j hj =>
        pres_buf_frame (h1.pres (sc_lt0 hMax)) (Nat.le_refl _) hDisj hj
      have hPr1 : PresOutside2 st0.mem s1.mem st0.fp (st0.fp + maxR) 0 0 := h1.pres (sc_lt0 hMax)
      cases t with
      | zero =>
          have hMaxB : decHeapBase x + decHeapPerBit x * decRemUsed w x (allBits.drop pos0) ≤
              decHeapBaseBranches (x :: xs) + decHeapPerBitBranches (x :: xs) * remB :=
            Nat.add_le_add (Nat.le_max_left _ _) (Nat.mul_le_mul_right _ (Nat.le_max_left _ _))
          have hMaxB' : st0.hp + decHeapBase x + decHeapPerBit x * decRemUsed w x (allBits.drop pos0) ≤
              st0.hp + decHeapBaseBranches (x :: xs) + decHeapPerBitBranches (x :: xs) * remB := by
            rw [Nat.add_assoc, Nat.add_assoc]; exact Nat.add_le_add_left hMaxB st0.hp
          refine exec_weaken (s_iteEq_then (maxR := maxR)
            (kT := decStepBase x + decStepPerBit x * decRemUsed w x (allBits.drop pos0))
            (hT := decHeapBase x + decHeapPerBit x * decRemUsed w x (allBits.drop pos0))
            hC1 h1.fn h1.pc hFr1 (by rw [h1.cs]; exact hCS0) (r_le hMax hTag) (sc_le0 hMax)
            (by rw [h1.regNe tagReg (r_ne_sc hTag), hRtag, h1.regSelf, Nat.add_zero])
            fun stT hB hFrT _ hCT => exec_weaken (hElem x (List.mem_cons_self ..) hCT hB.fn rfl hFL.1
              hFrT (by rw [hB.cs, h1.cs]; exact hCS) (by rw [hB.hp, h1.hp]; exact hHp1)
              (by rw [hB.hp, h1.hp]; exact Nat.lt_of_le_of_lt (Nat.add_le_add_left hMaxB' fba) hHpFit)
              (by rw [hB.fp, h1.fp, hB.hp, h1.hp]; rcases hHpFp with h | h <;> [exact Or.inl (Nat.le_trans hMaxB' h); exact Or.inr h])
              (by rw [hB.hp, h1.hp]; rcases hHpBuf with h | h <;> [exact Or.inl (Nat.le_trans hMaxB' h); exact Or.inr h])
              (by rw [hB.fp, h1.fp]; exact hDisj)
              ((hB.reg bufReg).trans ((h1.regNe bufReg (r_ne_sc hBuf)).trans hRbuf))
              ((hB.reg posReg).trans ((h1.regNe posReg (r_ne_sc hPos)).trans hRpos))
              ((hB.reg endReg).trans ((h1.regNe endReg (r_ne_sc hEnd)).trans hRend)) hPosLe
              (fun j hj => by rw [hB.mem, hBufEq1 j hj]; exact hFits j hj)
              (bufSliceEq_agree hSlice fun k hk => by rw [hB.mem]; exact hBufEq1 _ (div_lt_nw0 hk hAllLen)))
              (Nat.le_refl _) (Nat.le_refl _) fun st1 h_pat_ => by
                rcases h_pat_ with ⟨hhpLe, hhpD, hBk, hPr, hRg, hRes⟩
                have hhpT : stT.hp = st0.hp := hB.hp.trans h1.hp
                exact ⟨by rw [← hhpT]; exact hhpLe, by rw [← hhpT]; exact Nat.le_trans hhpD hMaxB,
                 hBk.trans (hB.bank0.trans h1.bank0),
                 presOutside2_trans (presOutside2_empty_right hPr1) (by rw [← h1.fp, ← hB.fp, ← hB.mem, ← hhpT]; exact hPr),
                 fun r hr hrp hro hrpay => (hRg r (lt_add hr) hrp hro hrpay).trans ((hB.reg r).trans (h1.regNe r (r_ne_sc hr))),
                 by rw [← hhpT]; exact hRes⟩)
            (by dsimp only [decStepBaseBranches, decStepPerBitBranches, remB]; simp only [List.getElem?_cons_zero]
                exact db_step_z (Nat.le_max_left _ _) (Nat.mul_le_mul_right _ (Nat.le_max_left _ _)))
            hMaxB (fun _ h => h)
      | succ t' =>
          set remXs := match xs[t']? with | some s => decRemUsed w s (allBits.drop pos0) | none => 0
          have hMaxB : decHeapBaseBranches xs + decHeapPerBitBranches xs * remXs ≤
              decHeapBaseBranches (x :: xs) + decHeapPerBitBranches (x :: xs) * remB :=
            Nat.add_le_add (Nat.le_max_right _ _) (Nat.mul_le_mul_right _ (Nat.le_max_right _ _))
          have hMaxB' : st0.hp + decHeapBaseBranches xs + decHeapPerBitBranches xs * remXs ≤
              st0.hp + decHeapBaseBranches (x :: xs) + decHeapPerBitBranches (x :: xs) * remB := by
            rw [Nat.add_assoc, Nat.add_assoc]; exact Nat.add_le_add_left hMaxB st0.hp
          refine exec_weaken (s_iteEq_else (maxR := maxR)
            (kE := 1 + 3 * xs.length + decStepBaseBranches xs + decStepPerBitBranches xs * remXs)
            (hE := decHeapBaseBranches xs + decHeapPerBitBranches xs * remXs)
            hC1 h1.fn h1.pc hFr1 (by rw [h1.cs]; exact hCS0) (r_le hMax hTag) (sc_le0 hMax)
            (by rw [h1.regNe tagReg (r_ne_sc hTag), hRtag, h1.regSelf]; exact db_add_ne)
            (fun _ _ _ h => h.of_mk_pc)
            fun stE hB hFrE _ hCE => exec_weaken (ih (fun y hy => hElem y (List.mem_cons_of_mem x hy)) (idx := idx + 1) (t := t')
              hCE hB.fn rfl
              (by simp only [List.length_cons] at hIdxLen; rwa [Nat.add_right_comm idx 1 xs.length, Nat.add_assoc])
              hFL.2 hTag hBuf hPos hEnd hOk hPay (Nat.le_trans (Nat.add_le_add_right (Nat.add_le_add_left (Nat.le_max_right _ _) scratch) rtMaxRegs) hMax) hFrE (by rw [hB.cs, h1.cs]; exact hCS) (by rw [hB.hp, h1.hp]; exact hHp1)
              (by rw [hB.hp, h1.hp]; exact Nat.lt_of_le_of_lt (Nat.add_le_add_left hMaxB' fba) hHpFit)
              (by rw [hB.fp, h1.fp, hB.hp, h1.hp]; rcases hHpFp with h | h <;> [exact Or.inl (Nat.le_trans hMaxB' h); exact Or.inr h])
              (by rw [hB.hp, h1.hp]; rcases hHpBuf with h | h <;> [exact Or.inl (Nat.le_trans hMaxB' h); exact Or.inr h])
              (by rw [hB.fp, h1.fp]; exact hDisj)
              (by rw [hB.reg tagReg, h1.regNe tagReg (r_ne_sc hTag), hRtag, Nat.add_right_comm idx 1 t', Nat.add_assoc])
              ((hB.reg bufReg).trans ((h1.regNe bufReg (r_ne_sc hBuf)).trans hRbuf))
              ((hB.reg posReg).trans ((h1.regNe posReg (r_ne_sc hPos)).trans hRpos))
              ((hB.reg endReg).trans ((h1.regNe endReg (r_ne_sc hEnd)).trans hRend)) hPosLe hAllLen
              (fun j hj => by rw [hB.mem, hBufEq1 j hj]; exact hFits j hj)
              (bufSliceEq_agree hSlice fun k hk => by rw [hB.mem]; exact hBufEq1 _ (div_lt_nw0 hk hAllLen)))
              (Nat.le_refl _) (Nat.le_refl _) fun st1 h_pat_ => by
                rcases h_pat_ with ⟨hhpLe, hhpD, hBk, hPr, hRg, hRes⟩
                have hhpE : stE.hp = st0.hp := hB.hp.trans h1.hp
                exact ⟨by rw [← hhpE]; exact hhpLe, by rw [← hhpE]; exact Nat.le_trans hhpD hMaxB,
                 hBk.trans (hB.bank0.trans h1.bank0),
                 presOutside2_trans (presOutside2_empty_right hPr1) (by rw [← h1.fp, ← hB.fp, ← hB.mem, ← hhpE]; exact hPr),
                 fun r hr hrp hro hrpay => (hRg r hr hrp hro hrpay).trans ((hB.reg r).trans (h1.regNe r (r_ne_sc hr))),
                 by rw [← hhpE]; exact hRes⟩)
            (by dsimp only [decStepBaseBranches, decStepPerBitBranches, remB, remXs]; simp only [List.getElem?_cons_succ]
                exact db_step_s (Nat.le_max_right _ _) (Nat.mul_le_mul_right _ (Nat.le_max_right _ _)))
            hMaxB (fun _ h => h)

private theorem fb_step_le {len : Nat} : (12 + 121 * len) + 2 ≤ 14 + 16 * (8 * len) := by
  rw [Nat.add_right_comm 12, ← Nat.mul_assoc]; exact Nat.add_le_add_left (Nat.mul_le_mul_right len (by decide : 121 ≤ 16 * 8)) 14
private theorem fb_hp_le {hp len : Nat} : hp + 2 + len ≤ hp + 2 + 8 * len :=
  Nat.add_le_add_left (Nat.le_mul_of_pos_left len (by decide : 0 < 8)) (hp + 2)

private theorem exec_decFixedUint {w fba csc : Nat} {prog : VMProg} {rt : WireRTIds}
    {fnId basePC bufReg posReg endReg okReg dstReg scratch maxR buf pos0 nWords nBits : Nat}
    {allBits : List Bool} {st0 : VMState}
    (hLoad : prog[rt.decFixedBitsId]? = some (compileFunc (rtDecFixedBitsBody w))) (hw : 64 ≤ w)
    (hnBits : nBits ≤ 32)
    (hC : CodeAt prog fnId basePC (compileStmt basePC (.const scratch nBits ;; call4Ret3 rt.decFixedBitsId (scratch + 1) scratch bufReg posReg endReg okReg scratch posReg ;; .const (scratch + 1) 1 ;; .iteEq okReg (scratch + 1) (alloc2Stmt dstReg (scratch + 1) 2 scratch) .skip)))
    (hFn : st0.curFn = fnId) (hPC : st0.pc = basePC)
    (hb : bufReg < scratch) (hp : posReg < scratch) (he : endReg < scratch) (hok : okReg < scratch) (hd : dstReg < scratch)
    (_hbp : bufReg ≠ posReg) (_hbo : bufReg ≠ okReg) (_hbd : bufReg ≠ dstReg)
    (hpo : posReg ≠ okReg) (hpd : posReg ≠ dstReg) (_hep : endReg ≠ posReg) (_heo : endReg ≠ okReg) (_hed : endReg ≠ dstReg)
    (hod : okReg ≠ dstReg)
    (hMax : scratch + 2 + rtMaxRegs ≤ maxR) (hFr : Fits w (fba + st0.fp + maxR))
    (hCS : 3 * (st0.callStack.length + 1) ≤ csc)
    (hHpFit : Fits w (fba + (st0.hp + 2))) (hHpFp : st0.hp + 2 ≤ st0.fp ∨ st0.fp + maxR ≤ st0.hp)
    (hBufFit : Fits w (fba + (buf + nWords))) (hDisj : buf + nWords ≤ st0.fp ∨ st0.fp + maxR ≤ buf)
    (hRb : st0.reg bufReg = buf) (hRp : st0.reg posReg = pos0) (hRe : st0.reg endReg = allBits.length)
    (hPosLe : pos0 ≤ allBits.length) (hAllLen : allBits.length ≤ nWords * w) (hEndFit : Fits w allBits.length)
    (hFits : BufFits w st0.mem buf nWords) (hSlice : BufSliceEq w st0.mem buf 0 allBits) :
    ExecAt w fba csc prog fnId basePC
      (.const scratch nBits ;; call4Ret3 rt.decFixedBitsId (scratch + 1) scratch bufReg posReg endReg okReg scratch posReg ;; .const (scratch + 1) 1 ;; .iteEq okReg (scratch + 1) (alloc2Stmt dstReg (scratch + 1) 2 scratch) .skip)
      st0 (12 * nBits + 28) 2
      (fun st1 => st0.hp ≤ st1.hp ∧ st1.hp - st0.hp ≤ 2 ∧ st1.bank0 = st0.bank0 ∧
        PresOutside2 st0.mem st1.mem st0.fp (st0.fp + maxR) st0.hp st1.hp ∧
        (∀ r < scratch, r ≠ posReg → r ≠ okReg → r ≠ dstReg → st1.reg r = st0.reg r) ∧
        if (allBits.drop pos0).length < nBits then st1.reg okReg = 0
        else st1.reg okReg = 1 ∧ st1.reg posReg = allBits.length - ((allBits.drop pos0).drop nBits).length ∧
          ReprFVal w st1.mem st0.hp st1.hp (st1.reg dstReg) (.nat (bitsToNat ((allBits.drop pos0).take nBits)))) := by
  have hCS0 : 3 * st0.callStack.length ≤ csc := cs_le hCS
  have hNBfit : Fits w nBits := fit_const hw (Nat.lt_of_le_of_lt hnBits (by decide))
  refine exec_weaken (s_const (maxR := maxR) (k2 := 12 * nBits + 27) (h2 := 2) hC hFn hPC hFr hCS0 (sc_lt0 hMax) hNBfit
    fun s1 h1 hFr1 _ hC1 => ?_) (Nat.le_refl _) (Nat.le_refl _) (fun _ h => h)
  have hPr1 : PresOutside2 st0.mem s1.mem st0.fp (st0.fp + maxR) 0 0 := h1.pres (maxR := maxR) (sc_lt0 hMax)
  have hBufEq1 : ∀ j < nWords, s1.mem (buf + j) = st0.mem (buf + j) := fun j hj => pres_buf_frame hPr1 (Nat.le_refl _) hDisj hj
  refine exec_weaken (s_seq (maxR := maxR) (k1 := 12 * (if pos0 + nBits ≤ allBits.length then nBits else 0) + 20) (h1 := 0)
    (k2 := 7) (h2 := 2) hC1 hFr1 (by rw [h1.cs]; exact hCS0)
    (fun hCF => exec_call_decFixedBits (nBits := nBits) (buf := buf) (pos := pos0) (nWords := nWords) (allBits := allBits)
      hLoad hw hCF h1.fn h1.pc hFr1 (sc_max_le hMax) (by rw [h1.cs]; exact hCS)
      sc_lt_add (lt_add hb) (lt_add hp) (lt_add he) (lt_add hok) sc_lt_add (r_ne_sc hok) hpo.symm (sc_ne_r hp)
      hBufFit (by rw [h1.fp]; exact hDisj) h1.regSelf ((h1.regNe bufReg (r_ne_sc hb)).trans hRb)
      ((h1.regNe posReg (r_ne_sc hp)).trans hRp) ((h1.regNe endReg (r_ne_sc he)).trans hRe)
      (Nat.le_trans hnBits (Nat.le_trans (by decide : 32 ≤ 64) hw)) hPosLe hAllLen hEndFit (fun j hj => by rw [hBufEq1 j hj]; exact hFits j hj)
      (bufSliceEq_agree hSlice fun k hk => hBufEq1 _ (div_lt_nw0 hk hAllLen)))
    fun s2 hS2 hFn2 hPC2 hfp2 _ _ _ _ _ _ hFr2 hCS2 hC2 => ?_)
    (by split_ifs; exact Nat.le_refl _; exact Nat.le_add_left 27 _) add0_l (fun _ h => h)
  rcases hS2 with ⟨hhp2, hBk2, hPr2, hRg2, hRes2⟩
  have hfp2' : s2.fp = st0.fp := hfp2.trans h1.fp
  have hhp2' : s2.hp = st0.hp := hhp2.trans h1.hp
  have hPr02 : PresOutside2 st0.mem s2.mem st0.fp (st0.fp + maxR) 0 0 :=
    presOutside2_trans hPr1 (by rw [← h1.fp]; exact hPr2)
  refine exec_weaken (s_const (maxR := maxR) (k2 := 6) (h2 := 2) hC2 hFn2 hPC2 hFr2 hCS2 (sc_lt hMax) (fit15 hw 1)
    fun s3 h3 hFr3 hCS3 hC3 => ?_) (Nat.le_refl _) (Nat.le_refl _) (fun _ h => h)
  have hfp3 : s3.fp = st0.fp := h3.fp.trans hfp2'
  have hhp3 : s3.hp = st0.hp := h3.hp.trans hhp2'
  have hPr03 : PresOutside2 st0.mem s3.mem st0.fp (st0.fp + maxR) 0 0 :=
    presOutside2_trans hPr02 (by rw [← hfp2']; exact h3.pres (maxR := maxR) (sc_lt hMax))
  by_cases hle : pos0 + nBits ≤ allBits.length
  · simp only [hle, ↓reduceIte] at hRes2; rcases hRes2 with ⟨h2ok, h2v, h2p⟩
    have h3ok : s3.reg okReg = 1 := (h3.regNe okReg (r_ne_add hok)).trans h2ok
    have h3v : s3.reg scratch = bitsToNat ((allBits.drop pos0).take nBits) := (h3.regNe scratch sc_ne_add).trans h2v
    have h3p : s3.reg posReg = pos0 + nBits := (h3.regNe posReg (r_ne_add hp)).trans h2p
    refine s_iteEq_then (maxR := maxR) (kT := 5) (hT := 2)
      hC3 h3.fn h3.pc hFr3 hCS3 (r_le hMax hok) (sc_le hMax) (h3ok.trans h3.regSelf.symm)
      fun stT hB hFrT hCST hCT => exec_weaken (exec_alloc2 (maxR := maxR) hCT hB.fn rfl hw hCST hFrT
        (r_lt hMax hd) (sc_lt hMax) (sc_lt0 hMax) (r_ne_add hd) (sc_ne_r hd) sc_ne_add (fit15 hw 2)
        (by rw [hB.hp, hhp3]; exact hHpFit) (by rw [hB.fp, hfp3, hB.hp, hhp3]; exact hHpFp))
        (Nat.le_refl _) (Nat.le_refl _) fun s4 h_pat_ => by
          rcases h_pat_ with ⟨hhp4, hBk4, hPr4, hRg4, h4d, h4m0, h4m1⟩
          have hhpT : stT.hp = st0.hp := hB.hp.trans hhp3
          rw [hhpT] at hhp4 hPr4 h4d h4m0 h4m1
          refine ⟨by rw [hhp4]; exact Nat.le_add_right _ 2, by rw [hhp4, Nat.add_sub_cancel_left], hBk4.trans (hB.bank0.trans (h3.bank0.trans (hBk2.trans h1.bank0))),
            presOutside2_trans (presOutside2_empty_right hPr03) (by rw [hhp4, ← hfp3, ← hB.fp, ← hB.mem]; exact hPr4),
            fun r hr hrp hro hrd => (hRg4 r (r_lt hMax hr) hrd (r_ne_add hr)).trans ((hB.reg r).trans ((h3.regNe r (r_ne_add hr)).trans ((hRg2 r (lt_add hr) hro (r_ne_sc hr) hrp).trans (h1.regNe r (r_ne_sc hr))))), ?_⟩
          have hGe : nBits ≤ allBits.length - pos0 := Nat.le_sub_of_add_le' hle
          simp only [List.length_drop, Nat.not_lt.mpr hGe, ↓reduceIte]
          refine ⟨(hRg4 okReg (r_lt hMax hok) hod (r_ne_add hok)).trans ((hB.reg okReg).trans h3ok),
            by rw [hRg4 posReg (r_lt hMax hp) hpd (r_ne_add hp), hB.reg posReg, h3p, Nat.sub_sub, Nat.sub_sub_self hle], ?_⟩
          rw [ReprFVal.nat_iff, h4d]
          refine ⟨Nat.le_refl _, by rw [hhp4], h4m0, h4m1.trans ((hB.reg scratch).trans h3v), ?_⟩
          have hLt : bitsToNat ((allBits.drop pos0).take nBits) < 2 ^ nBits :=
            Nat.lt_of_lt_of_le (bitsToNat_lt_pow _) (Nat.pow_le_pow_right (by decide : 0 < 2) (List.length_take_le _ _))
          exact Nat.lt_of_lt_of_le hLt (Nat.pow_le_pow_right (by decide : 0 < 2) (Nat.le_trans hnBits (Nat.le_trans (by decide : 32 ≤ 64) hw)))
  · simp only [hle, ↓reduceIte] at hRes2; rcases hRes2 with ⟨h2ok, _, _⟩
    have h3ok : s3.reg okReg = 0 := (h3.regNe okReg (r_ne_add hok)).trans h2ok
    refine exec_weaken (s_iteEq_else_skip (maxR := maxR) hC3 h3.fn h3.pc hFr3 hCS3 (r_le hMax hok) (sc_le hMax)
      (by rw [h3ok, h3.regSelf]; decide) (fun _ _ _ h => h) (by
        refine ⟨by rw [hhp3], by rw [hhp3]; simp, h3.bank0.trans (hBk2.trans h1.bank0),
          presOutside2_empty_right hPr03,
          fun r hr hrp hro _ => (h3.regNe r (r_ne_add hr)).trans ((hRg2 r (lt_add hr) hro (r_ne_sc hr) hrp).trans (h1.regNe r (r_ne_sc hr))), ?_⟩
        have hLtSub : allBits.length - pos0 < nBits := Nat.sub_lt_left_of_lt_add hPosLe (Nat.lt_of_not_le hle)
        simp only [List.length_drop, hLtSub, ↓reduceIte]; exact h3ok))
      (by decide) (by decide) (fun _ h => h)

private theorem exec_decFixedBytes {w fba csc : Nat} {prog : VMProg} {rt : WireRTIds}
    {fnId basePC bufReg posReg endReg okReg dstReg scratch maxR buf pos0 nWords len : Nat}
    {allBits : List Bool} {st0 : VMState}
    (hLoad : prog[rt.decFixedBitsId]? = some (compileFunc (rtDecFixedBitsBody w))) (hw : 64 ≤ w)
    (hC : CodeAt prog fnId basePC (compileStmt basePC (compileDecSchema rt (.fixedBytes len) bufReg posReg endReg okReg dstReg scratch)))
    (hFn : st0.curFn = fnId) (hPC : st0.pc = basePC) (hSFit : Fits w len)
    (hb : bufReg < scratch) (hp : posReg < scratch) (he : endReg < scratch) (hok : okReg < scratch) (hd : dstReg < scratch)
    (hbp : bufReg ≠ posReg) (hbo : bufReg ≠ okReg) (hbd : bufReg ≠ dstReg)
    (hpo : posReg ≠ okReg) (hpd : posReg ≠ dstReg) (hep : endReg ≠ posReg) (heo : endReg ≠ okReg) (hed : endReg ≠ dstReg)
    (hod : okReg ≠ dstReg)
    (hMax : scratch + 6 + rtMaxRegs ≤ maxR) (hFr : Fits w (fba + st0.fp + maxR))
    (hCS : 3 * (st0.callStack.length + 1) ≤ csc)
    (hHpFit : Fits w (fba + (st0.hp + 2 + decRemUsed w (.fixedBytes len) (allBits.drop pos0))))
    (hHpFp : st0.hp + 2 + decRemUsed w (.fixedBytes len) (allBits.drop pos0) ≤ st0.fp ∨ st0.fp + maxR ≤ st0.hp)
    (hHpBuf : st0.hp + 2 + decRemUsed w (.fixedBytes len) (allBits.drop pos0) ≤ buf ∨ buf + nWords ≤ st0.hp)
    (hBufFit : Fits w (fba + (buf + nWords))) (hDisj : buf + nWords ≤ st0.fp ∨ st0.fp + maxR ≤ buf)
    (hRb : st0.reg bufReg = buf) (hRp : st0.reg posReg = pos0) (hRe : st0.reg endReg = allBits.length)
    (hPosLe : pos0 ≤ allBits.length) (hAllLen : allBits.length ≤ nWords * w) (hEndFit : Fits w allBits.length)
    (hFits : BufFits w st0.mem buf nWords) (hSlice : BufSliceEq w st0.mem buf 0 allBits) :
    ExecAt w fba csc prog fnId basePC (compileDecSchema rt (.fixedBytes len) bufReg posReg endReg okReg dstReg scratch) st0
      (18 + 16 * decRemUsed w (.fixedBytes len) (allBits.drop pos0))
      (2 + decRemUsed w (.fixedBytes len) (allBits.drop pos0))
      (DecPost w maxR scratch posReg okReg dstReg
        (2 + decRemUsed w (.fixedBytes len) (allBits.drop pos0))
        allBits (decodeW w (.fixedBytes len) (allBits.drop pos0)) st0) := by
  have hCS0 : 3 * st0.callStack.length ≤ csc := cs_le hCS
  set rem := decRemUsed w (.fixedBytes len) (allBits.drop pos0)
  dsimp only [compileDecSchema] at hC ⊢
  refine exec_weaken ?_ (Nat.le_of_eq (Nat.add_comm _ 18)) (Nat.le_refl _) (fun _ h => h)
  refine s_bin (maxR := maxR) (k2 := 16 * rem + 17) (h2 := 2 + rem) hC hFn hPC hFr hCS0 (sc_lt0 hMax) (r_lt hMax he) (r_lt hMax hp)
    (by rw [RAMBinOp.eval, hRe, hRp]; exact Nat.lt_of_le_of_lt (Nat.sub_le _ _) hEndFit) fun s1 h1 hFr1 hCS1 hC1 => ?_
  refine s_const (maxR := maxR) (k2 := 16 * rem + 16) (h2 := 2 + rem) hC1 h1.fn h1.pc hFr1 hCS1 (sc_lt hMax) (fit15 hw 3)
    fun s2 h2 hFr2 hCS2 hC2 => ?_
  have h2sc0 : s2.reg scratch = allBits.length - pos0 := by rw [h2.regNe scratch sc_ne_add, h1.regSelf, RAMBinOp.eval, hRe, hRp]
  refine s_bin (maxR := maxR) (k2 := 16 * rem + 15) (h2 := 2 + rem) hC2 h2.fn h2.pc hFr2 hCS2 (sc_lt0 hMax) (sc_lt0 hMax) (sc_lt hMax)
    (by rw [RAMBinOp.eval, h2sc0, h2.regSelf, Nat.shiftRight_eq_div_pow]; exact Nat.lt_of_le_of_lt (Nat.le_trans (Nat.div_le_self _ _) (Nat.sub_le _ _)) hEndFit)
    fun s3 h3 hFr3 hCS3 hC3 => ?_
  refine s_const (maxR := maxR) (k2 := 16 * rem + 14) (h2 := 2 + rem) hC3 h3.fn h3.pc hFr3 hCS3 (sc_lt hMax) hSFit
    fun s4 h4 hFr4 hCS4 hC4 => ?_
  have hfp2 : s2.fp = st0.fp := h2.fp.trans h1.fp
  have hfp3 : s3.fp = st0.fp := h3.fp.trans hfp2
  have hfp4 : s4.fp = st0.fp := h4.fp.trans hfp3
  have hhp4 : s4.hp = st0.hp := by rw [h4.hp, h3.hp, h2.hp, h1.hp]
  have hcs4 : s4.callStack = st0.callStack := by rw [h4.cs, h3.cs, h2.cs, h1.cs]
  have hbk4 : s4.bank0 = st0.bank0 := by rw [h4.bank0, h3.bank0, h2.bank0, h1.bank0]
  have hPr04 : PresOutside2 st0.mem s4.mem st0.fp (st0.fp + maxR) 0 0 :=
    h4.pres_chain (h3.pres_chain (h2.pres_chain (h1.pres (sc_lt0 hMax)) h1.fp (sc_lt hMax)) hfp2 (sc_lt0 hMax)) hfp3 (sc_lt hMax)
  have hs4_lt : ∀ r < scratch, s4.reg r = st0.reg r := fun r hr =>
    (h4.regNe r (r_ne_add hr)).trans ((h3.regNe r (r_ne_sc hr)).trans ((h2.regNe r (r_ne_add hr)).trans (h1.regNe r (r_ne_sc hr))))
  have h4sc0 : s4.reg scratch = (allBits.length - pos0) / 8 := by
    rw [h4.regNe scratch sc_ne_add, h3.regSelf, RAMBinOp.eval, h2sc0, h2.regSelf, Nat.shiftRight_eq_div_pow]
  have h4sc1 : s4.reg (scratch + 1) = len := h4.regSelf
  by_cases hlt : (allBits.length - pos0) < 8 * len
  · have hDivLt : s4.reg scratch < s4.reg (scratch + 1) := by rw [h4sc0, h4sc1]; exact Nat.div_lt_of_lt_mul hlt
    have hDecN : decodeW w (.fixedBytes len) (allBits.drop pos0) = none := by
      simp only [decodeW, decodeCore, decode_fixedBytes_eq_ofFn, List.length_drop, hlt, ↓reduceIte, Option.map_none]
    refine exec_weaken (s_iteLt_then (maxR := maxR) (kT := 1) (hT := 0)
      hC4 h4.fn h4.pc hFr4 hCS4 (sc_le0 hMax) (sc_le hMax) hDivLt
      fun stT hB hFrT hCST hCT => e_const (maxR := maxR) hCT hB.fn rfl hFrT hCST (r_lt hMax hok) (fit15 hw 0) fun s5 h5 =>
        ⟨by rw [h5.hp, hB.hp, hhp4], by rw [h5.hp, hB.hp, hhp4]; simp, h5.bank0.trans (hB.bank0.trans hbk4),
          presOutside2_empty_right (presOutside2_trans hPr04 (by rw [← hfp4, ← hB.fp, ← hB.mem]; exact h5.pres (maxR := maxR) (r_lt hMax hok))),
          fun r hr _ hro _ => (h5.regNe r hro).trans ((hB.reg r).trans (hs4_lt r hr)), by rw [hDecN]; exact h5.regSelf⟩)
      (Nat.le_trans (by decide : 2 ≤ 14) (Nat.le_add_left 14 _)) (Nat.zero_le _) (fun _ h => h)
  · have hGe8 : 8 * len ≤ (allBits.drop pos0).length := by rw [List.length_drop]; exact Nat.not_lt.mp hlt
    have hRemEq : rem = 8 * len := decRemUsed_fixedBytes_ge hGe8
    have hNotLt : ¬ s4.reg scratch < s4.reg (scratch + 1) := by
      rw [h4sc0, h4sc1]; exact Nat.not_lt.mpr (Nat.le_div_iff_mul_le (by decide : 0 < 8) |>.mpr (by rw [Nat.mul_comm]; exact Nat.not_lt.mp hlt))
    have hDecS : decodeW w (.fixedBytes len) (allBits.drop pos0) =
        some (.bytes (List.ofFn (fun i : Fin len => UInt8.ofNat (bitsToNat (((allBits.drop pos0).drop (8 * i.val)).take 8)))),
          (allBits.drop pos0).drop (8 * len)) := by
      simp only [decodeW, decodeCore, decode_fixedBytes_eq_ofFn, List.length_drop, hlt, ↓reduceIte, Option.map_some]; rfl
    have hHpFit8 : Fits w (fba + (st0.hp + 2 + len)) :=
      fit_fba_le fb_hp_le (by rw [hRemEq] at hHpFit; exact hHpFit)
    have hHpFp8 : st0.hp + 2 + len ≤ st0.fp ∨ st0.fp + maxR ≤ st0.hp :=
      (by rw [hRemEq] at hHpFp; exact hHpFp : st0.hp + 2 + 8 * len ≤ st0.fp ∨ _).elim (fun h => Or.inl (Nat.le_trans fb_hp_le h)) Or.inr
    have hHpBuf8 : st0.hp + 2 + len ≤ buf ∨ buf + nWords ≤ st0.hp :=
      (by rw [hRemEq] at hHpBuf; exact hHpBuf : st0.hp + 2 + 8 * len ≤ buf ∨ _).elim (fun h => Or.inl (Nat.le_trans fb_hp_le h)) Or.inr
    refine exec_weaken (s_iteLt_else (maxR := maxR) (kE := 121 * len + 12) (hE := 2 + len)
      hC4 h4.fn h4.pc hFr4 hCS4 (sc_le0 hMax) (sc_le hMax) hNotLt (fun _ _ _ h => h.of_mk_pc)
      fun stE hB hFrE hCSE hCE => by
        have hfpE : stE.fp = st0.fp := hB.fp.trans hfp4
        have hhpE : stE.hp = st0.hp := hB.hp.trans hhp4
        refine s_const (maxR := maxR) (k2 := 121 * len + 11) (h2 := 2 + len) hCE hB.fn rfl hFrE hCSE (sc_lt hMax) (fit15 hw 2)
          fun a1 ha1 hFr1 hCS1 hC1 => ?_
        have ha11 : a1.reg (scratch + 1) = len := (ha1.regNe (scratch + 1) add_ne_add).trans ((hB.reg (scratch + 1)).trans h4sc1)
        refine s_bin (maxR := maxR) (k2 := 121 * len + 10) (h2 := 2 + len) hC1 ha1.fn ha1.pc hFr1 hCS1 (sc_lt hMax) (sc_lt hMax) (sc_lt hMax)
          (by rw [RAMBinOp.eval, ha11, ha1.regSelf]; exact Nat.lt_of_le_of_lt (Nat.le_trans (Nat.le_of_eq (Nat.add_comm len 2)) (Nat.le_trans (Nat.le_add_left _ st0.hp) (Nat.le_trans (Nat.le_of_eq (Nat.add_assoc st0.hp 2 len).symm) (Nat.le_add_left _ fba)))) hHpFit8)
          fun a2 ha2 hFr2 hCS2 hC2 => ?_
        have ha22 : a2.reg (scratch + 2) = len + 2 := by rw [ha2.regSelf, RAMBinOp.eval, ha11, ha1.regSelf]
        have ha2hp : a2.hp = st0.hp := by rw [ha2.hp, ha1.hp, hhpE]
        refine exec_weaken (s_alloc (maxR := maxR) (k2 := 121 * len + 9) (h2 := 0) hC2 ha2.fn ha2.pc hFr2 hCS2 (r_lt hMax hd) (sc_lt hMax)
          (by rw [ha2hp, ha22]; exact Nat.lt_of_le_of_lt (Nat.le_trans (Nat.le_of_eq (by rw [Nat.add_comm len 2, ← Nat.add_assoc])) (Nat.le_add_left _ fba)) hHpFit8)
          fun a3 ha3 hFr3 hCS3 hC3 => ?_) (Nat.le_refl _) (by rw [ha22, Nat.add_zero, Nat.add_comm]) (fun _ h => h)
        refine s_const (maxR := maxR) (k2 := 121 * len + 8) (h2 := 0) hC3 ha3.fn ha3.pc hFr3 hCS3 (sc_lt hMax) (fit15 hw 3)
          fun a4 ha4 hFr4' hCS4' hC4' => ?_
        have ha4d : a4.reg dstReg = st0.hp := by rw [ha4.regNe dstReg (r_ne_add hd), ha3.regSelf, ha2hp]
        refine s_store (maxR := maxR) (k2 := 121 * len + 7) (h2 := 0) hC4' ha4.fn ha4.pc hFr4' hCS4' (r_lt hMax hd) (sc_lt hMax)
          (by rw [ha4d, Nat.add_zero]; exact fit_fba_le (Nat.le_trans (Nat.le_add_right st0.hp 2) (Nat.le_add_right _ len)) hHpFit8)
          fun a5 ha5 hFr5 hCS5 hC5 => ?_
        have hfa1 : a1.fp = st0.fp := ha1.fp.trans hfpE
        have hfa2 : a2.fp = st0.fp := ha2.fp.trans hfa1
        have hfa3 : a3.fp = st0.fp := ha3.fp.trans hfa2
        have hfa4 : a4.fp = st0.fp := ha4.fp.trans hfa3
        have ha5Reg : ∀ r < maxR, a5.reg r = a4.reg r := fun r hr => by
          simp only [VMState.reg, ha5.fp, hfa4]
          rw [ha5.memNe _ (by rw [ha4d, Nat.add_zero]; exact disj_ne_fp0 (by rw [Nat.add_assoc] at hHpFp8; exact hHpFp8) (Nat.lt_of_lt_of_le (by decide : 0 < 2) (Nat.le_add_right 2 len)) hr)]
        have ha5d : a5.reg dstReg = st0.hp := (ha5Reg dstReg (r_lt hMax hd)).trans ha4d
        refine s_store (maxR := maxR) (k2 := 121 * len + 6) (h2 := 0) hC5 ha5.fn ha5.pc hFr5 hCS5 (r_lt hMax hd) (sc_lt hMax)
          (by rw [ha5d]; exact fit_fba_le (Nat.le_trans (Nat.add_le_add_left (by decide : 1 ≤ 2) st0.hp) (Nat.le_add_right _ len)) hHpFit8)
          fun a6 ha6 hFr6 hCS6 hC6 => ?_
        have hfa5 : a5.fp = st0.fp := ha5.fp.trans hfa4
        have hfa6 : a6.fp = st0.fp := ha6.fp.trans hfa5
        have ha6Reg : ∀ r < maxR, a6.reg r = a4.reg r := fun r hr => by
          rw [← ha5Reg r hr]; simp only [VMState.reg, ha6.fp, hfa5]
          rw [ha6.memNe _ (by rw [ha5d]; exact disj_ne_fp (by rw [Nat.add_assoc] at hHpFp8; exact hHpFp8) (Nat.lt_of_lt_of_le (by decide : 1 < 2) (Nat.le_add_right 2 len)) hr)]
        refine s_const (maxR := maxR) (k2 := 121 * len + 5) (h2 := 0) hC6 ha6.fn ha6.pc hFr6 hCS6 (sc_lt0 hMax) (fit15 hw 0)
          fun a7 ha7 hFr7 hCS7 hC7 => ?_
        refine s_const (maxR := maxR) (k2 := 121 * len + 4) (h2 := 0) hC7 ha7.fn ha7.pc hFr7 hCS7 (sc_lt hMax) (fit15 hw 8)
          fun a8 ha8 hFr8 hCS8 hC8 => ?_
        refine s_const (maxR := maxR) (k2 := 121 * len + 3) (h2 := 0) hC8 ha8.fn ha8.pc hFr8 hCS8 (sc_lt hMax) (fit15 hw 1)
          fun a9 ha9 hFr9 hCS9 hC9 => ?_
        have hfa7 : a7.fp = st0.fp := ha7.fp.trans hfa6
        have hfa8 : a8.fp = st0.fp := ha8.fp.trans hfa7
        have hfa9 : a9.fp = st0.fp := ha9.fp.trans hfa8
        have ha9hp : a9.hp = st0.hp + 2 + len := by rw [ha9.hp, ha8.hp, ha7.hp, ha6.hp, ha5.hp, ha4.hp, ha3.hp, ha2hp, ha22, Nat.add_comm len 2, ← Nat.add_assoc]
        have hcs9 : a9.callStack = st0.callStack := by rw [ha9.cs, ha8.cs, ha7.cs, ha6.cs, ha5.cs, ha4.cs, ha3.cs, ha2.cs, ha1.cs, hB.cs, hcs4]
        have hbk9 : a9.bank0 = st0.bank0 := by rw [ha9.bank0, ha8.bank0, ha7.bank0, ha6.bank0, ha5.bank0, ha4.bank0, ha3.bank0, ha2.bank0, ha1.bank0, hB.bank0, hbk4]
        have hPr69 : PresOutside2 a6.mem a9.mem st0.fp (st0.fp + maxR) 0 0 :=
          ha9.pres_chain (ha8.pres_chain (by rw [← hfa6]; exact ha7.pres (maxR := maxR) (sc_lt0 hMax)) hfa7 (sc_lt hMax)) hfa8 (sc_lt hMax)
        have hPr04' : PresOutside2 st0.mem a4.mem st0.fp (st0.fp + maxR) st0.hp (st0.hp + 2 + len) :=
          ha4.pres_chain (ha3.pres_chain (ha2.pres_chain (ha1.pres_chain (by rw [hB.mem]; exact presOutside2_empty_right hPr04) hfpE (sc_lt hMax)) hfa1 (sc_lt hMax)) hfa2 (r_lt hMax hd)) hfa3 (sc_lt hMax)
        have hPr09 : PresOutside2 st0.mem a9.mem st0.fp (st0.fp + maxR) st0.hp (st0.hp + 2 + len) :=
          presOutside2_trans hPr04' <|
          presOutside2_trans (fun a _ ha2' => ha5.memNe a (by rw [ha4d, Nat.add_zero]; exact memNe_out0 ha2' (Nat.lt_of_lt_of_le (Nat.lt_add_of_pos_right (by decide : 0 < 2)) (Nat.le_add_right _ len)))) <|
          presOutside2_trans (fun a _ ha2' => ha6.memNe a (by rw [ha5d]; exact memNe_out ha2' (Nat.le_succ _) (Nat.lt_of_lt_of_le (Nat.add_lt_add_left (by decide : 1 < 2) st0.hp) (Nat.le_add_right _ len))))
            (presOutside2_empty_right hPr69)
        have ha9_lt : ∀ r < scratch, r ≠ dstReg → a9.reg r = st0.reg r := fun r hr hrd =>
          (ha9.regNe r (r_ne_add hr)).trans ((ha8.regNe r (r_ne_add hr)).trans ((ha7.regNe r (r_ne_sc hr)).trans
            ((ha6Reg r (r_lt hMax hr)).trans ((ha4.regNe r (r_ne_add hr)).trans ((ha3.regNe r hrd).trans
              ((ha2.regNe r (r_ne_add hr)).trans ((ha1.regNe r (r_ne_add hr)).trans ((hB.reg r).trans (hs4_lt r hr)))))))))
        have ha9d : a9.reg dstReg = st0.hp :=
          (ha9.regNe dstReg (r_ne_add hd)).trans ((ha8.regNe dstReg (r_ne_add hd)).trans ((ha7.regNe dstReg (r_ne_sc hd)).trans ((ha6Reg dstReg (r_lt hMax hd)).trans ha4d)))
        have ha9sc1 : a9.reg (scratch + 1) = len :=
          (ha9.regNe (scratch + 1) add_ne_add).trans ((ha8.regNe (scratch + 1) add_ne_add).trans ((ha7.regNe (scratch + 1) add_ne_sc).trans
            ((ha6Reg (scratch + 1) (sc_lt hMax)).trans ((ha4.regNe (scratch + 1) add_ne_add).trans ((ha3.regNe (scratch + 1) (add_ne_r hd)).trans ((ha2.regNe (scratch + 1) add_ne_add).trans ha11))))))
        have hBufEq9 : ∀ j < nWords, a9.mem (buf + j) = st0.mem (buf + j) :=
          pres_buf_hp hPr09 hDisj hHpBuf8
        have ha9m0 : a9.mem st0.hp = 3 := by
          rw [hPr69 st0.hp (disj_out_fp hHpFp8 (Nat.le_refl _) (Nat.lt_of_lt_of_le (Nat.lt_add_of_pos_right (by decide : 0 < 2)) (Nat.le_add_right _ len))) (Or.inr (Nat.zero_le _)),
              ha6.memNe st0.hp (by rw [ha5d]; exact Nat.ne_of_lt (Nat.lt_succ_self _)),
              show st0.hp = a4.reg dstReg + 0 by rw [ha4d, Nat.add_zero], ha5.memSelf, ha4.regSelf]
        have ha9m1 : a9.mem (st0.hp + 1) = len := by
          rw [hPr69 (st0.hp + 1) (disj_out_fp hHpFp8 (Nat.le_succ _) (Nat.lt_of_lt_of_le (Nat.add_lt_add_left (by decide : 1 < 2) st0.hp) (Nat.le_add_right _ len))) (Or.inr (Nat.zero_le _)),
              show st0.hp + 1 = a5.reg dstReg + 1 by rw [ha5d], ha6.memSelf, ha5Reg (scratch + 1) (sc_lt hMax),
              ha4.regNe (scratch + 1) add_ne_add, ha3.regNe (scratch + 1) (add_ne_r hd), ha2.regNe (scratch + 1) add_ne_add, ha11]
        have hPos8 : pos0 + 8 * len ≤ allBits.length := add_le_of_not_lt_sub hPosLe hlt
        refine s_seq (maxR := maxR) (k1 := 121 * len + 2) (h1 := 0) (k2 := 1) (h2 := 0)
          hC9 hFr9 hCS9
          (fun hCW => exec_decFixedBytesLoop (len := len) (buf := buf) (pos0 := pos0) (ptr := st0.hp) (nWords := nWords) (allBits := allBits)
            hLoad hw hCW ha9.fn ha9.pc hb hp he hok hd hbp hbo hep heo hpd.symm hod.symm hpo.symm hMax hFr9 (by rw [hcs9]; exact hCS)
            hBufFit (by rw [hfa9]; exact hDisj) hHpFit8 (by rw [hfa9]; exact hHpFp8) hHpBuf8
            ⟨(ha9.regNe scratch sc_ne_add).trans ((ha8.regNe scratch sc_ne_add).trans ha7.regSelf),
             ha9sc1, (ha9.regNe (scratch + 3) add_ne_add).trans ha8.regSelf, ha9.regSelf,
             (ha9_lt bufReg hb hbd).trans hRb, (ha9_lt posReg hp hpd).trans hRp,
             (ha9_lt endReg he hed).trans hRe, ha9d⟩
            hPos8 hAllLen hEndFit (fun j hj => by rw [hBufEq9 j hj]; exact hFits j hj)
            (bufSliceEq_agree hSlice fun k hk => hBufEq9 _ (div_lt_nw0 hk hAllLen)))
          fun a10 hA10 hFn10 hPC10 hfp10 _ _ _ _ _ _ hFr10 hCS10 hC10 => ?_
        rcases hA10 with ⟨hhp10, hBk10, hPr10, hRg10, h10p, h10data⟩
        have hfa10 : a10.fp = st0.fp := hfp10.trans hfa9
        refine e_const (maxR := maxR) hC10 hFn10 hPC10 hFr10 hCS10 (r_lt hMax hok) (fit15 hw 1) fun a11 ha11' => ?_
        have hhp11 : a11.hp = st0.hp + 2 + len := by rw [ha11'.hp, hhp10, ha9hp]
        have hPr011 : PresOutside2 st0.mem a11.mem st0.fp (st0.fp + maxR) st0.hp a11.hp := by
          rw [hhp11]; rw [hfa9] at hPr10
          exact ha11'.pres_chain (presOutside2_trans hPr09 (pres2_mono_lo hPr10 (Nat.le_add_right st0.hp 2))) hfa10 (r_lt hMax hok)
        refine ⟨by rw [hhp11]; exact Nat.le_trans (Nat.le_add_right _ 2) (Nat.le_add_right _ len),
          by rw [hhp11, hRemEq]; exact hp_sub_le (by rw [← Nat.add_assoc]; exact fb_hp_le),
          ha11'.bank0.trans (hBk10.trans hbk9), hPr011,
          fun r hr hrp hro hrd => (ha11'.regNe r hro).trans ((hRg10 r hr hrp hro).trans (ha9_lt r hr hrd)), ?_⟩
        rw [hDecS]
        refine ⟨ha11'.regSelf, by rw [ha11'.regNe posReg hpo, h10p, List.length_drop, List.length_drop, Nat.sub_sub, Nat.sub_sub_self hPos8], ?_⟩
        rw [ReprFVal.bytes_iff, ha11'.regNe dstReg hod.symm, hRg10 dstReg hd hpd.symm hod.symm, ha9d]
        have h11Mem : ∀ a, st0.hp ≤ a → a < st0.hp + 2 + len → a11.mem a = a10.mem a := fun a ha1' ha2' =>
          ha11'.memNe a (by rw [hfa10]; exact disj_ne_fp_range hHpFp8 ha1' ha2' (r_lt hMax hok))
        refine ⟨Nat.le_refl _, by rw [List.length_ofFn, hhp11],
          by rw [h11Mem st0.hp (Nat.le_refl _) (Nat.lt_of_lt_of_le (Nat.lt_add_of_pos_right (by decide : 0 < 2)) (Nat.le_add_right _ len)),
                 hPr10 st0.hp (by rw [hfa9]; exact disj_out_fp hHpFp8 (Nat.le_refl _) (Nat.lt_of_lt_of_le (Nat.lt_add_of_pos_right (by decide : 0 < 2)) (Nat.le_add_right _ len))) (Or.inl (Nat.lt_add_of_pos_right (by decide : 0 < 2))), ha9m0],
          by rw [h11Mem (st0.hp + 1) (Nat.le_succ _) (Nat.lt_of_lt_of_le (Nat.add_lt_add_left (by decide : 1 < 2) st0.hp) (Nat.le_add_right _ len)),
                 hPr10 (st0.hp + 1) (by rw [hfa9]; exact disj_out_fp hHpFp8 (Nat.le_succ _) (Nat.lt_of_lt_of_le (Nat.add_lt_add_left (by decide : 1 < 2) st0.hp) (Nat.le_add_right _ len))) (Or.inl (Nat.add_lt_add_left (by decide : 1 < 2) st0.hp)), ha9m1, List.length_ofFn],
          by rw [List.length_ofFn]; exact hSFit,
          fun i hi => by
            have hi' : i < len := by rw [List.length_ofFn] at hi; exact hi
            rw [h11Mem (st0.hp + 2 + i) (Nat.le_trans (Nat.le_add_right _ 2) (Nat.le_add_right _ i)) (Nat.add_lt_add_left hi' _), h10data i hi', List.getElem_ofFn, List.drop_drop]
            have hLt256 : bitsToNat ((allBits.drop (pos0 + 8 * i)).take 8) < 256 :=
              Nat.lt_of_lt_of_le (bitsToNat_lt_pow _) (Nat.pow_le_pow_right (by decide : 0 < 2) (List.length_take_le _ _))
            rw [UInt8.toNat_ofNat', Nat.mod_eq_of_lt hLt256]⟩)
      (by rw [hRemEq, ← Nat.mul_assoc]; exact Nat.add_le_add_right (Nat.mul_le_mul_right len (by decide : 121 ≤ 16 * 8)) 14)
      (by rw [hRemEq]; exact Nat.add_le_add_left (Nat.le_mul_of_pos_left len (by decide : 0 < 8)) 2) (fun _ h => h)

private def DecExecSpec (w fba csc : Nat) (prog : VMProg) (rt : WireRTIds) (s : WireSchema) : Prop :=
  ∀ {fnId basePC bufReg posReg endReg okReg dstReg scratch maxR buf pos0 nWords : Nat}
    {allBits : List Bool} {st0 : VMState},
    CodeAt prog fnId basePC (compileStmt basePC (compileDecSchema rt s bufReg posReg endReg okReg dstReg scratch)) →
    st0.curFn = fnId → st0.pc = basePC → SchemaFitsW w s →
    bufReg < scratch → posReg < scratch → endReg < scratch → okReg < scratch → dstReg < scratch →
    bufReg ≠ posReg → bufReg ≠ okReg → bufReg ≠ dstReg →
    posReg ≠ okReg → posReg ≠ dstReg → endReg ≠ posReg → endReg ≠ okReg → endReg ≠ dstReg →
    okReg ≠ dstReg →
    scratch + decScratchRegs s + rtMaxRegs ≤ maxR →
    Fits w (fba + st0.fp + maxR) → 3 * (st0.callStack.length + 1) ≤ csc → 1 ≤ st0.hp →
    Fits w (fba + (st0.hp + decHeapBase s + decHeapPerBit s * decRemUsed w s (allBits.drop pos0))) →
    (st0.hp + decHeapBase s + decHeapPerBit s * decRemUsed w s (allBits.drop pos0) ≤ st0.fp ∨ st0.fp + maxR ≤ st0.hp) →
    (st0.hp + decHeapBase s + decHeapPerBit s * decRemUsed w s (allBits.drop pos0) ≤ buf ∨ buf + nWords ≤ st0.hp) →
    Fits w (fba + (buf + nWords)) → (buf + nWords ≤ st0.fp ∨ st0.fp + maxR ≤ buf) →
    st0.reg bufReg = buf → st0.reg posReg = pos0 → st0.reg endReg = allBits.length →
    pos0 ≤ allBits.length → allBits.length ≤ nWords * w → Fits w allBits.length →
    BufFits w st0.mem buf nWords → BufSliceEq w st0.mem buf 0 allBits →
    ExecAt w fba csc prog fnId basePC (compileDecSchema rt s bufReg posReg endReg okReg dstReg scratch) st0
      (decStepBase s + decStepPerBit s * decRemUsed w s (allBits.drop pos0))
      (decHeapBase s + decHeapPerBit s * decRemUsed w s (allBits.drop pos0))
      (DecPost w maxR scratch posReg okReg dstReg
        (decHeapBase s + decHeapPerBit s * decRemUsed w s (allBits.drop pos0))
        allBits (decodeW w s (allBits.drop pos0)) st0)

private theorem exec_decUnit {w fba csc : Nat} {prog : VMProg} {rt : WireRTIds} (hw : 64 ≤ w) :
    DecExecSpec w fba csc prog rt .unit := by
      intro fnId basePC bufReg posReg endReg okReg dstReg scratch maxR buf pos0 nWords allBits st0 hC hFn hPC _ hb hp he hok hd hbp hbo hbd hpo hpd hep heo hed hod hMax hFr hCS hHp1 hHpFit hHpFp _ _ _ _ hRp _ hPosLe _ _ _ _
      simp only [decScratchRegs, decStepBase, decStepPerBit, decHeapBase, decHeapPerBit, Nat.zero_mul, Nat.add_zero] at hMax hHpFit hHpFp ⊢
      refine s_seq (maxR := maxR) (k1 := 4) (h1 := 1) (k2 := 1) (h2 := 0) hC hFr (cs_le hCS)
        (fun hCA => exec_alloc1 (maxR := maxR) hCA hFn hPC hw (cs_le hCS) hFr (r_lt hMax hd) (sc_lt0 hMax) (r_ne_sc hd) (fit15 hw 0) hHpFit hHpFp)
        fun s1 hS1 hFn1 hPC1 hfp1 _ _ _ _ _ _ hFr1 hCS1 hC1 => ?_
      rcases hS1 with ⟨hhp1, hBk1, hPr1, hRg1, h1d, h1m0⟩
      refine e_const (maxR := maxR) hC1 hFn1 hPC1 hFr1 hCS1 (r_lt hMax hok) (fit15 hw 1) fun s2 h2 => ?_
      have hhp2 : s2.hp = st0.hp + 1 := h2.hp.trans hhp1
      refine ⟨by rw [hhp2]; exact Nat.le_succ _, by rw [hhp2, Nat.add_sub_cancel_left], h2.bank0.trans hBk1,
        presOutside2_trans (by rw [hhp2]; exact hPr1) (presOutside2_empty_right (by rw [← hfp1]; exact h2.pres (maxR := maxR) (r_lt hMax hok))),
        fun r hr _ hro hrd => (h2.regNe r hro).trans (hRg1 r (r_lt hMax hr) hrd (r_ne_sc hr)), ?_⟩
      simp only [decodeW, decodeCore]
      refine ⟨h2.regSelf, by rw [h2.regNe posReg hpo, hRg1 posReg (r_lt hMax hp) hpd (r_ne_sc hp), hRp, List.length_drop, Nat.sub_sub_self hPosLe], ?_⟩
      rw [ReprFVal.unit_iff, h2.regNe dstReg hod.symm, h1d]
      exact ⟨Nat.le_refl _, by rw [hhp2], by rw [h2.memNe st0.hp (by rw [hfp1]; exact (disj_ne_fp0 hHpFp (by decide) (r_lt hMax hok)).symm), h1m0]⟩
private theorem exec_decBool {w fba csc : Nat} {prog : VMProg} {rt : WireRTIds}
    (hRT : WireRTLoaded w prog rt) (hw : 64 ≤ w) :
    DecExecSpec w fba csc prog rt .bool := by
      intro fnId basePC bufReg posReg endReg okReg dstReg scratch maxR buf pos0 nWords allBits st0 hC hFn hPC _ hb hp he hok hd hbp hbo hbd hpo hpd hep heo hed hod hMax hFr hCS hHp1 hHpFit hHpFp _ hBufFit hDisj hRb hRp hRe hPosLe hAllLen hEndFit hFits hSlice
      simp only [decScratchRegs, decStepBase, decStepPerBit, decHeapBase, decHeapPerBit, Nat.zero_mul, Nat.add_zero] at hMax hHpFit hHpFp ⊢
      refine exec_weaken (s_seq (maxR := maxR) (k1 := 24) (h1 := 0) (k2 := 7) (h2 := 2) hC hFr (cs_le hCS)
        (fun hCR => exec_call_readBit (buf := buf) (pos := pos0) (nWords := nWords) (allBits := allBits)
          hRT.readBit hw hCR hFn hPC hFr (sc_max_le hMax) hCS (lt_add hb) (lt_add hp) (lt_add he) (lt_add hok) sc_lt_add
          (r_ne_sc hok) hpo.symm (sc_ne_r hp) hBufFit hDisj hRb hRp hRe hPosLe hAllLen hEndFit hFits hSlice)
        fun s1 hS1 hFn1 hPC1 hfp1 _ _ _ _ _ _ hFr1 hCS1 hC1 => ?_) (by decide) add0_l (fun _ h => h)
      rcases hS1 with ⟨hhp1, hBk1, hPr1, hRg1, hRes1⟩
      refine exec_weaken (s_const (maxR := maxR) (k2 := 6) (h2 := 2) hC1 hFn1 hPC1 hFr1 hCS1 (sc_lt hMax) (fit15 hw 1)
        fun s2 h2 hFr2 hCS2 hC2 => ?_) (Nat.le_refl _) (Nat.le_refl _) (fun _ h => h)
      have hfp2 : s2.fp = st0.fp := h2.fp.trans hfp1
      have hhp2 : s2.hp = st0.hp := h2.hp.trans hhp1
      have hPr02 : PresOutside2 st0.mem s2.mem st0.fp (st0.fp + maxR) 0 0 :=
        presOutside2_trans hPr1 (by rw [← hfp1]; exact h2.pres (maxR := maxR) (sc_lt hMax))
      by_cases hlt : pos0 < allBits.length
      · simp only [hlt, ↓reduceDIte] at hRes1; rcases hRes1 with ⟨h1ok, h1b, h1p⟩
        have h2ok : s2.reg okReg = 1 := (h2.regNe okReg (r_ne_add hok)).trans h1ok
        have h2b : s2.reg scratch = if allBits[pos0]'hlt then 1 else 0 := (h2.regNe scratch sc_ne_add).trans h1b
        have h2p : s2.reg posReg = pos0 + 1 := (h2.regNe posReg (r_ne_add hp)).trans h1p
        refine s_iteEq_then (maxR := maxR) (kT := 5) (hT := 2)
          hC2 h2.fn h2.pc hFr2 hCS2 (r_le hMax hok) (sc_le hMax) (h2ok.trans h2.regSelf.symm)
          fun stT hB hFrT hCST hCT => exec_weaken (exec_alloc2 (maxR := maxR) hCT hB.fn rfl hw hCST hFrT
            (r_lt hMax hd) (sc_lt hMax) (sc_lt0 hMax) (r_ne_add hd) (sc_ne_r hd) sc_ne_add (fit15 hw 1)
            (by rw [hB.hp, hhp2]; exact hHpFit) (by rw [hB.fp, hfp2, hB.hp, hhp2]; exact hHpFp))
            (Nat.le_refl _) (Nat.le_refl _) fun s3 h_pat_ => by
              rcases h_pat_ with ⟨hhp3, hBk3, hPr3, hRg3, h3d, h3m0, h3m1⟩
              have hhpT : stT.hp = st0.hp := hB.hp.trans hhp2
              rw [hhpT] at hhp3 hPr3 h3d h3m0 h3m1
              refine ⟨by rw [hhp3]; exact Nat.le_add_right _ 2, by rw [hhp3, Nat.add_sub_cancel_left], hBk3.trans (hB.bank0.trans (h2.bank0.trans hBk1)),
                presOutside2_trans (presOutside2_empty_right hPr02) (by rw [hhp3, ← hfp2, ← hB.fp, ← hB.mem]; exact hPr3),
                fun r hr hrp hro hrd => (hRg3 r (r_lt hMax hr) hrd (r_ne_add hr)).trans ((hB.reg r).trans ((h2.regNe r (r_ne_add hr)).trans (hRg1 r (lt_add hr) hro (r_ne_sc hr) hrp))), ?_⟩
              rw [drop_eq_cons_at hlt]; simp only [decodeW, decodeCore]
              refine ⟨(hRg3 okReg (r_lt hMax hok) hod (r_ne_add hok)).trans ((hB.reg okReg).trans h2ok),
                by rw [hRg3 posReg (r_lt hMax hp) hpd (r_ne_add hp), hB.reg posReg, h2p, List.length_drop, Nat.sub_sub_self hlt], ?_⟩
              rw [ReprFVal.bool_iff, h3d]
              exact ⟨Nat.le_refl _, by rw [hhp3], h3m0, h3m1.trans ((hB.reg scratch).trans h2b)⟩
      · simp only [hlt, ↓reduceDIte] at hRes1; rcases hRes1 with ⟨h1ok, _, _⟩
        have h2ok : s2.reg okReg = 0 := (h2.regNe okReg (r_ne_add hok)).trans h1ok
        refine exec_weaken (s_iteEq_else_skip (maxR := maxR) hC2 h2.fn h2.pc hFr2 hCS2 (r_le hMax hok) (sc_le hMax)
          (by rw [h2ok, h2.regSelf]; decide) (fun _ _ _ h => h.of_mk_pc) (by
            refine ⟨by rw [hhp2], by rw [hhp2]; simp, h2.bank0.trans hBk1, presOutside2_empty_right hPr02,
              fun r hr hrp hro _ => (h2.regNe r (r_ne_add hr)).trans (hRg1 r (lt_add hr) hro (r_ne_sc hr) hrp), ?_⟩
            rw [List.drop_eq_nil_of_le (Nat.not_lt.mp hlt)]; exact h2ok))
          (by decide) (by decide) (fun _ h => h)
private theorem exec_decNat {w fba csc : Nat} {prog : VMProg} {rt : WireRTIds}
    (hRT : WireRTLoaded w prog rt) (hw : 64 ≤ w) :
    DecExecSpec w fba csc prog rt .nat := by
      intro fnId basePC bufReg posReg endReg okReg dstReg scratch maxR buf pos0 nWords allBits st0 hC hFn hPC _ hb hp he hok hd hbp hbo hbd hpo hpd hep heo hed hod hMax hFr hCS hHp1 hHpFit hHpFp _ hBufFit hDisj hRb hRp hRe hPosLe hAllLen hEndFit hFits hSlice
      simp only [decScratchRegs, decStepBase, decStepPerBit, decHeapBase, decHeapPerBit, Nat.zero_mul, Nat.add_zero] at hMax hHpFit hHpFp ⊢
      rw [decRemUsed_nat_eq]
      refine exec_weaken (s_seq (maxR := maxR) (k1 := 14 * decNatRem w 0 0 (allBits.drop pos0) + 29) (h1 := 0) (k2 := 7) (h2 := 2)
        hC hFr (cs_le hCS)
        (fun hCN => exec_call_decNat (buf := buf) (pos0 := pos0) (nWords := nWords) (allBits := allBits)
          hRT.decNat hw hCN hFn hPC hFr (sc_max_le hMax) hCS (lt_add hb) (lt_add hp) (lt_add he) (lt_add hok) sc_lt_add
          (r_ne_sc hok) hpo.symm (sc_ne_r hp) hBufFit hDisj hRb hRp hRe hPosLe hAllLen hEndFit hFits hSlice)
        fun s1 hS1 hFn1 hPC1 hfp1 _ _ _ _ _ _ hFr1 hCS1 hC1 => ?_)
        (by rw [Nat.add_assoc, Nat.add_comm _ 36]) add0_l (fun _ h => h)
      rcases hS1 with ⟨hhp1, hBk1, hPr1, hRg1, hRes1⟩
      refine s_const (maxR := maxR) (k2 := 6) (h2 := 2) hC1 hFn1 hPC1 hFr1 hCS1 (sc_lt hMax) (fit15 hw 1)
        fun s2 h2 hFr2 hCS2 hC2 => ?_
      have hfp2 : s2.fp = st0.fp := h2.fp.trans hfp1
      have hhp2 : s2.hp = st0.hp := h2.hp.trans hhp1
      have hPr02 : PresOutside2 st0.mem s2.mem st0.fp (st0.fp + maxR) 0 0 :=
        presOutside2_trans hPr1 (by rw [← hfp1]; exact h2.pres (maxR := maxR) (sc_lt hMax))
      cases hL : decNatLoop w 0 0 (allBits.drop pos0) with
      | none =>
          rw [hL] at hRes1
          have h2ok : s2.reg okReg = 0 := (h2.regNe okReg (r_ne_add hok)).trans hRes1
          refine exec_weaken (s_iteEq_else_skip (maxR := maxR) hC2 h2.fn h2.pc hFr2 hCS2 (r_le hMax hok) (sc_le hMax)
            (by rw [h2ok, h2.regSelf]; decide) (fun _ _ _ h => h.of_mk_pc) (by
              refine ⟨by rw [hhp2], by rw [hhp2]; simp, h2.bank0.trans hBk1, presOutside2_empty_right hPr02,
                fun r hr hrp hro _ => (h2.regNe r (r_ne_add hr)).trans (hRg1 r (lt_add hr) hro (r_ne_sc hr) hrp), ?_⟩
              rw [decodeW_nat_eq_decNatLoop, hL]; exact h2ok))
            (by decide) (by decide) (fun _ h => h)
      | some pN =>
          obtain ⟨n, rest⟩ := pN; rw [hL] at hRes1; rcases hRes1 with ⟨h1ok, h1n, h1p, hFitN⟩
          have h2ok : s2.reg okReg = 1 := (h2.regNe okReg (r_ne_add hok)).trans h1ok
          have h2n : s2.reg scratch = n := (h2.regNe scratch sc_ne_add).trans h1n
          have h2p : s2.reg posReg = allBits.length - rest.length := (h2.regNe posReg (r_ne_add hp)).trans h1p
          refine s_iteEq_then (maxR := maxR) (kT := 5) (hT := 2)
            hC2 h2.fn h2.pc hFr2 hCS2 (r_le hMax hok) (sc_le hMax) (h2ok.trans h2.regSelf.symm)
            fun stT hB hFrT hCST hCT => exec_weaken (exec_alloc2 (maxR := maxR) hCT hB.fn rfl hw hCST hFrT
              (r_lt hMax hd) (sc_lt hMax) (sc_lt0 hMax) (r_ne_add hd) (sc_ne_r hd) sc_ne_add (fit15 hw 2)
              (by rw [hB.hp, hhp2]; exact hHpFit) (by rw [hB.fp, hfp2, hB.hp, hhp2]; exact hHpFp))
              (Nat.le_refl _) (Nat.le_refl _) fun s3 h_pat_ => by
                rcases h_pat_ with ⟨hhp3, hBk3, hPr3, hRg3, h3d, h3m0, h3m1⟩
                have hhpT : stT.hp = st0.hp := hB.hp.trans hhp2
                rw [hhpT] at hhp3 hPr3 h3d h3m0 h3m1
                refine ⟨by rw [hhp3]; exact Nat.le_add_right _ 2, by rw [hhp3, Nat.add_sub_cancel_left], hBk3.trans (hB.bank0.trans (h2.bank0.trans hBk1)),
                  presOutside2_trans (presOutside2_empty_right hPr02) (by rw [hhp3, ← hfp2, ← hB.fp, ← hB.mem]; exact hPr3),
                  fun r hr hrp hro hrd => (hRg3 r (r_lt hMax hr) hrd (r_ne_add hr)).trans ((hB.reg r).trans ((h2.regNe r (r_ne_add hr)).trans (hRg1 r (lt_add hr) hro (r_ne_sc hr) hrp))), ?_⟩
                rw [decodeW_nat_eq_decNatLoop, hL]; dsimp only
                refine ⟨(hRg3 okReg (r_lt hMax hok) hod (r_ne_add hok)).trans ((hB.reg okReg).trans h2ok),
                  (hRg3 posReg (r_lt hMax hp) hpd (r_ne_add hp)).trans ((hB.reg posReg).trans h2p), ?_⟩
                rw [ReprFVal.nat_iff, h3d]
                exact ⟨Nat.le_refl _, by rw [hhp3], h3m0, h3m1.trans ((hB.reg scratch).trans h2n), hFitN⟩
private theorem exec_decFin {w fba csc : Nat} {prog : VMProg} {rt : WireRTIds}
    (hRT : WireRTLoaded w prog rt) (hw : 64 ≤ w) (bound : Nat) :
    DecExecSpec w fba csc prog rt (.fin bound) := by
      intro fnId basePC bufReg posReg endReg okReg dstReg scratch maxR buf pos0 nWords allBits st0 hC hFn hPC hSFit hb hp he hok hd hbp hbo hbd hpo hpd hep heo hed hod hMax hFr hCS hHp1 hHpFit hHpFp _ hBufFit hDisj hRb hRp hRe hPosLe hAllLen hEndFit hFits hSlice
      simp only [decScratchRegs, decStepBase, decStepPerBit, decHeapBase, decHeapPerBit, Nat.zero_mul, Nat.add_zero] at hMax hHpFit hHpFp ⊢
      dsimp only [SchemaFitsW, WireSchema.fitsW] at hSFit
      have hRemLe := decNatRem_le_decRemUsed_fin (allBits.drop pos0) hSFit
      refine exec_weaken (s_seq (maxR := maxR) (k1 := 14 * decNatRem w 0 0 (allBits.drop pos0) + 29) (h1 := 0) (k2 := 9) (h2 := 2)
        hC hFr (cs_le hCS)
        (fun hCN => exec_call_decNat (buf := buf) (pos0 := pos0) (nWords := nWords) (allBits := allBits)
          hRT.decNat hw hCN hFn hPC hFr (sc_max_le hMax) hCS (lt_add hb) (lt_add hp) (lt_add he) (lt_add hok) sc_lt_add
          (r_ne_sc hok) hpo.symm (sc_ne_r hp) hBufFit hDisj hRb hRp hRe hPosLe hAllLen hEndFit hFits hSlice)
        fun s1 hS1 hFn1 hPC1 hfp1 _ _ _ _ _ _ hFr1 hCS1 hC1 => ?_)
        (by rw [Nat.add_assoc, Nat.add_comm _ 38]; exact Nat.add_le_add_left (Nat.mul_le_mul_left 14 hRemLe) 38) add0_l (fun _ h => h)
      rcases hS1 with ⟨hhp1, hBk1, hPr1, hRg1, hRes1⟩
      refine s_const (maxR := maxR) (k2 := 8) (h2 := 2) hC1 hFn1 hPC1 hFr1 hCS1 (sc_lt hMax) (fit15 hw 1)
        fun s2 h2 hFr2 hCS2 hC2 => ?_
      have hfp2 : s2.fp = st0.fp := h2.fp.trans hfp1
      have hhp2 : s2.hp = st0.hp := h2.hp.trans hhp1
      have hPr02 : PresOutside2 st0.mem s2.mem st0.fp (st0.fp + maxR) 0 0 :=
        presOutside2_trans hPr1 (by rw [← hfp1]; exact h2.pres (maxR := maxR) (sc_lt hMax))
      cases hL : decNatLoop w 0 0 (allBits.drop pos0) with
      | none =>
          rw [hL] at hRes1
          have h2ok : s2.reg okReg = 0 := (h2.regNe okReg (r_ne_add hok)).trans hRes1
          refine exec_weaken (s_iteEq_else_skip (maxR := maxR) hC2 h2.fn h2.pc hFr2 hCS2 (r_le hMax hok) (sc_le hMax)
            (by rw [h2ok, h2.regSelf]; decide) (fun _ _ _ h => h.of_mk_pc) (by
              refine ⟨by rw [hhp2], by rw [hhp2]; simp, h2.bank0.trans hBk1, presOutside2_empty_right hPr02,
                fun r hr hrp hro _ => (h2.regNe r (r_ne_add hr)).trans (hRg1 r (lt_add hr) hro (r_ne_sc hr) hrp), ?_⟩
              rw [decodeW_fin_eq_decNatLoop _ hSFit, hL]; exact h2ok))
            (by decide) (by decide) (fun _ h => h)
      | some pN =>
          obtain ⟨n, rest⟩ := pN; rw [hL] at hRes1; rcases hRes1 with ⟨h1ok, h1n, h1p, hFitN⟩
          have h2ok : s2.reg okReg = 1 := (h2.regNe okReg (r_ne_add hok)).trans h1ok
          have h2n : s2.reg scratch = n := (h2.regNe scratch sc_ne_add).trans h1n
          have h2p : s2.reg posReg = allBits.length - rest.length := (h2.regNe posReg (r_ne_add hp)).trans h1p
          refine s_iteEq_then (maxR := maxR) (kT := 7) (hT := 2)
            hC2 h2.fn h2.pc hFr2 hCS2 (r_le hMax hok) (sc_le hMax) (h2ok.trans h2.regSelf.symm)
            fun stT hBT hFrT hCST hCT => by
              refine s_const (maxR := maxR) (k2 := 6) (h2 := 2) hCT hBT.fn rfl hFrT hCST (sc_lt hMax) hSFit
                fun s3 h3 hFr3 hCS3 hC3 => ?_
              have hfpT : stT.fp = st0.fp := hBT.fp.trans hfp2
              have hfp3 : s3.fp = st0.fp := h3.fp.trans hfpT
              have hhp3 : s3.hp = st0.hp := h3.hp.trans (hBT.hp.trans hhp2)
              have hPr03 : PresOutside2 st0.mem s3.mem st0.fp (st0.fp + maxR) 0 0 :=
                presOutside2_trans hPr02 (by rw [← hfpT, ← hBT.mem]; exact h3.pres (maxR := maxR) (sc_lt hMax))
              have h3n : s3.reg scratch = n := (h3.regNe scratch sc_ne_add).trans ((hBT.reg scratch).trans h2n)
              have hbk3 : s3.bank0 = st0.bank0 := h3.bank0.trans (hBT.bank0.trans (h2.bank0.trans hBk1))
              have hs3_r : ∀ r < scratch, r ≠ posReg → r ≠ okReg → s3.reg r = st0.reg r := fun r hr hrp hro =>
                (h3.regNe r (r_ne_add hr)).trans ((hBT.reg r).trans ((h2.regNe r (r_ne_add hr)).trans (hRg1 r (lt_add hr) hro (r_ne_sc hr) hrp)))
              by_cases hnb : n < bound
              · have h3lt : s3.reg scratch < s3.reg (scratch + 1) := by rw [h3n, h3.regSelf]; exact hnb
                refine s_iteLt_then (maxR := maxR) (kT := 5) (hT := 2)
                  hC3 h3.fn h3.pc hFr3 hCS3 (sc_le0 hMax) (sc_le hMax) h3lt
                  fun stT2 hBT2 hFrT2 hCST2 hCT2 => exec_weaken (exec_alloc2 (maxR := maxR) hCT2 hBT2.fn rfl hw hCST2 hFrT2
                    (r_lt hMax hd) (sc_lt hMax) (sc_lt0 hMax) (r_ne_add hd) (sc_ne_r hd) sc_ne_add (fit15 hw 2)
                    (by rw [hBT2.hp, hhp3]; exact hHpFit) (by rw [hBT2.fp, hfp3, hBT2.hp, hhp3]; exact hHpFp))
                    (Nat.le_refl _) (Nat.le_refl _) fun s4 h_pat_ => by
                      rcases h_pat_ with ⟨hhp4, hBk4, hPr4, hRg4, h4d, h4m0, h4m1⟩
                      have hhpT2 : stT2.hp = st0.hp := hBT2.hp.trans hhp3
                      rw [hhpT2] at hhp4 hPr4 h4d h4m0 h4m1
                      refine ⟨by rw [hhp4]; exact Nat.le_add_right _ 2, by rw [hhp4, Nat.add_sub_cancel_left], hBk4.trans (hBT2.bank0.trans hbk3),
                        presOutside2_trans (presOutside2_empty_right hPr03) (by rw [hhp4, ← hfp3, ← hBT2.fp, ← hBT2.mem]; exact hPr4),
                        fun r hr hrp hro hrd => (hRg4 r (r_lt hMax hr) hrd (r_ne_add hr)).trans ((hBT2.reg r).trans (hs3_r r hr hrp hro)), ?_⟩
                      rw [decodeW_fin_eq_decNatLoop _ hSFit, hL]; simp only [hnb, ↓reduceIte]
                      refine ⟨(hRg4 okReg (r_lt hMax hok) hod (r_ne_add hok)).trans ((hBT2.reg okReg).trans ((h3.regNe okReg (r_ne_add hok)).trans ((hBT.reg okReg).trans h2ok))),
                        (hRg4 posReg (r_lt hMax hp) hpd (r_ne_add hp)).trans ((hBT2.reg posReg).trans ((h3.regNe posReg (r_ne_add hp)).trans ((hBT.reg posReg).trans h2p))), ?_⟩
                      rw [ReprFVal.nat_iff, h4d]
                      exact ⟨Nat.le_refl _, by rw [hhp4], h4m0, h4m1.trans ((hBT2.reg scratch).trans h3n), hFitN⟩
              · have h3nlt : ¬ s3.reg scratch < s3.reg (scratch + 1) := by rw [h3n, h3.regSelf]; exact hnb
                refine exec_weaken (s_iteLt_else (maxR := maxR) (kE := 1) (hE := 0)
                  hC3 h3.fn h3.pc hFr3 hCS3 (sc_le0 hMax) (sc_le hMax) h3nlt (fun _ _ _ h => h.of_mk_pc)
                  fun stE hBE hFrE hCSE hCE => e_const (maxR := maxR) hCE hBE.fn rfl hFrE hCSE (r_lt hMax hok) (fit15 hw 0) fun s4 h4 => by
                    refine ⟨by rw [h4.hp, hBE.hp, hhp3], by rw [h4.hp, hBE.hp, hhp3]; simp, h4.bank0.trans (hBE.bank0.trans hbk3),
                      presOutside2_empty_right (presOutside2_trans hPr03 (by rw [← hfp3, ← hBE.fp, ← hBE.mem]; exact h4.pres (maxR := maxR) (r_lt hMax hok))),
                      fun r hr hrp hro _ => (h4.regNe r hro).trans ((hBE.reg r).trans (hs3_r r hr hrp hro)), ?_⟩
                    rw [decodeW_fin_eq_decNatLoop _ hSFit, hL]; simp only [hnb, ↓reduceIte]; exact h4.regSelf)
                  (by decide) (by decide) (fun _ h => h)
private theorem exec_decBytes {w fba csc : Nat} {prog : VMProg} {rt : WireRTIds}
    (hRT : WireRTLoaded w prog rt) (hw : 64 ≤ w) :
    DecExecSpec w fba csc prog rt .bytes := by
      intro fnId basePC bufReg posReg endReg okReg dstReg scratch maxR buf pos0 nWords allBits st0 hC hFn hPC _ hb hp he hok hd hbp hbo hbd hpo hpd hep heo hed hod hMax hFr hCS hHp1 hHpFit hHpFp hHpBuf hBufFit hDisj hRb hRp hRe hPosLe hAllLen hEndFit hFits hSlice
      simp only [decScratchRegs, decStepBase, decStepPerBit, decHeapBase, decHeapPerBit, Nat.one_mul, Nat.add_zero] at hMax hHpFit hHpFp hHpBuf ⊢
      rw [decRemUsed_bytes_eq] at hHpFit hHpFp hHpBuf ⊢
      have hHB := decBytesHeap_le (allBits.drop pos0)
      refine exec_weaken (exec_call_decBytes (buf := buf) (pos0 := pos0) (nWords := nWords) (allBits := allBits)
        hRT.decBytes hw hC hFn hPC hFr hMax hCS hb hp he hok hd hod hpo.symm hpd.symm hBufFit hDisj
        (fit_fba_le (Nat.add_le_add_left hHB st0.hp) (by rw [Nat.add_assoc] at hHpFit; exact hHpFit))
        (by rw [Nat.add_assoc] at hHpFp; exact disj_le hHpFp hHB)
        (by rw [Nat.add_assoc] at hHpBuf; exact disj_le hHpBuf hHB)
        hRb hRp hRe hPosLe hAllLen hEndFit hFits hSlice)
        (Nat.le_of_eq (Nat.add_comm _ 50)) hHB
        fun st1 h_pat_ => by
          rcases h_pat_ with ⟨hhpLe, hhpD, hBk, hPr, hRg, hRes⟩
          exact ⟨hhpLe, Nat.le_trans hhpD hHB, hBk, hPr, fun r hr hrp hro hrd => hRg r hr hro hrd hrp, by
            simp only [decodeW, decodeCore]
            cases hD : BitCodec.decode (α := List UInt8) (allBits.drop pos0) with
            | none => rw [hD] at hRes; exact hRes.2.1
            | some pB =>
                obtain ⟨bs, rest⟩ := pB; rw [hD] at hRes; rcases hRes with ⟨_, rok, rdst, rpos, hR⟩
                exact ⟨rok, rpos, by rw [rdst]; exact hR⟩⟩
private theorem dec_hp_step_le {hp0 hp1 hp2 b1 b2 : Nat}
    (h01 : hp0 ≤ hp1) (h12 : hp1 ≤ hp2) (hb1 : hp1 - hp0 ≤ b1) (hb2 : hp2 - hp1 ≤ b2) :
    hp2 - hp0 ≤ b1 + b2 := by
  have h1 := hp_add_le_of_sub h01 hb1
  have h2 := hp_add_le_of_sub h12 hb2
  exact hp_sub_le (Nat.le_trans h2 (by rw [← Nat.add_assoc]; exact Nat.add_le_add_right h1 b2))

private theorem dec_hp_add_le {hp0 hp1 b1 d : Nat} (h01 : hp0 ≤ hp1) (hb1 : hp1 - hp0 ≤ b1) :
    hp1 + d ≤ hp0 + (d + b1) := by
  rw [Nat.add_comm d b1, ← Nat.add_assoc]; exact Nat.add_le_add_right (hp_add_le_of_sub h01 hb1) d

private theorem dec_hp_add_le2 {hp0 hp1 b1 b2 d : Nat} (h01 : hp0 ≤ hp1) (hb1 : hp1 - hp0 ≤ b1) (hb2 : b1 ≤ b2) :
    hp1 + d ≤ hp0 + (d + b2) :=
  Nat.le_trans (dec_hp_add_le h01 hb1) (Nat.add_le_add_left (Nat.add_le_add_left hb2 d) hp0)

private theorem dec_hp_add3_le {hp0 hp1 c1 c2 b1 b2 r1 r2 : Nat}
    (h01 : hp0 ≤ hp1) (hb : hp1 - hp0 ≤ b1 + r1) (hc : c1 ≤ c2) (hb' : b1 ≤ b2) (hr : r1 ≤ r2) :
    hp1 + c1 ≤ hp0 + (c2 + b2) + r2 := by
  have h1 := hp_add_le_of_sub h01 hb
  have h2 : hp1 + c1 ≤ hp0 + (b1 + r1) + c1 := Nat.add_le_add_right h1 c1
  refine Nat.le_trans h2 ?_
  rw [Nat.add_assoc hp0 (c2 + b2) r2, Nat.add_assoc hp0 (b1 + r1) c1, Nat.add_comm (b1 + r1) c1, ← Nat.add_assoc c1 b1 r1]
  exact Nat.add_le_add_left (Nat.add_le_add (Nat.add_le_add hc hb') hr) hp0

private theorem dec_hp_sub3_le {hp0 hp1 hp2 c1 c2 b1 b2 r1 r2 : Nat}
    (h01 : hp0 ≤ hp1) (h12 : hp2 = hp1 + c1) (hb : hp1 - hp0 ≤ b1 + r1) (hc : c1 ≤ c2) (hb' : b1 ≤ b2) (hr : r1 ≤ r2) :
    hp2 - hp0 ≤ (c2 + b2) + r2 := by
  subst h12; exact hp_sub_le (by rw [← Nat.add_assoc]; exact dec_hp_add3_le h01 hb hc hb' hr)

private theorem dec_hp_le_base2 {hp c b1 b2 r1 r2 : Nat} (hb : b1 ≤ b2) (hr : r1 ≤ r2) :
    hp + b1 + r1 ≤ hp + (c + b2) + r2 :=
  Nat.add_le_add (Nat.add_le_add_left (Nat.le_trans hb (Nat.le_add_left b2 c)) hp) hr

private theorem dec_hp_le_const {hp c1 c2 b r : Nat} (hc : c1 ≤ c2 := by decide) :
    hp + c1 ≤ hp + (c2 + b) + r :=
  Nat.le_trans (Nat.add_le_add_left (Nat.le_trans hc (Nat.le_add_right c2 b)) hp) (Nat.le_add_right _ r)

private theorem dec_hp_le_const_shift {hp c1 c2 c3 b r : Nat} (hc : c1 + c2 ≤ c3 := by decide) :
    hp + c1 + c2 ≤ hp + (c3 + b) + r := by
  rw [Nat.add_assoc]; exact dec_hp_le_const hc

private theorem dec_hp_le_sub_const {hp c1 c2 b r : Nat} (hc : c1 ≤ c2 := by decide) :
    hp + c1 - hp ≤ (c2 + b) + r := by
  rw [Nat.add_sub_cancel_left]; exact Nat.le_trans (Nat.le_trans hc (Nat.le_add_right c2 b)) (Nat.le_add_right _ r)

private theorem dec_hp_sub_le_split {hp0 hp1 c b1 b2 r1 r2 : Nat} (hb : hp1 - hp0 ≤ b1 + r1) (hb' : b1 ≤ b2) (hr : r1 ≤ r2) :
    hp1 - hp0 ≤ (c + b2) + r2 :=
  Nat.le_trans hb (Nat.add_le_add (Nat.le_trans hb' (Nat.le_add_left b2 c)) hr)

private theorem dec_add_l2_mono {a1 a2 b1 x1 x2 y1 y2 : Nat}
    (ha : a1 + a2 ≤ b1 := by decide) (hx : x1 ≤ x2) (hy : y1 ≤ y2) :
    a1 + (a2 + x1 + y1) ≤ b1 + x2 + y2 := by
  rw [← Nat.add_assoc, ← Nat.add_assoc]; exact Nat.add_le_add (Nat.add_le_add ha hx) hy

private theorem dec_add_r_l2 {a b c x y : Nat} (h : a + b ≤ c := by decide) :
    (a + x + y) + b ≤ c + x + y := add_r2 h

private theorem pair_split_le {a b ra rab m1 m2 : Nat} (h1 : m1 * ra ≤ m2 * ra) (hle : ra ≤ rab) (c : Nat) :
    (a + m1 * ra) + (c + b + m2 * (rab - ra)) ≤ c + a + b + m2 * rab := by
  have hAdd : m2 * ra + m2 * (rab - ra) = m2 * rab := by rw [← Nat.mul_add, Nat.add_sub_of_le hle]
  rw [← hAdd, Nat.add_left_comm (a + m1 * ra) (c + b), ← Nat.add_assoc (c + b), ← Nat.add_assoc (c + b) a (m1 * ra),
    Nat.add_right_comm c b a, Nat.add_assoc (c + a + b) (m1 * ra)]
  exact Nat.add_le_add_left (Nat.add_le_add_right h1 _) (c + a + b)

private theorem nt_split_le {b l rn rnt m : Nat} (h1 : 14 * rn ≤ m * rn) (hle : rn ≤ rnt) :
    (14 * rn + 29) + (13 + 3 * l + b + m * (rnt - rn)) ≤ 42 + 3 * l + b + m * rnt := by
  rw [Nat.add_comm (14 * rn) 29]
  have h := pair_split_le (a := 29) (b := b) h1 hle (13 + 3 * l)
  rwa [Nat.add_right_comm 13 (3 * l) 29] at h

private theorem add_r_l2_mono {a b c x1 x2 y1 y2 : Nat}
    (h : a + b ≤ c := by decide) (hx : x1 ≤ x2) (hy : y1 ≤ y2) :
    (a + x1 + y1) + b ≤ c + x2 + y2 := by
  rw [Nat.add_right_comm, Nat.add_right_comm a x1 b]; exact Nat.add_le_add (Nat.add_le_add h hx) hy

private theorem add_r_l3_mono {a b c x y z1 z2 : Nat}
    (h : a + b ≤ c := by decide) (hz : z1 ≤ z2) :
    (a + x + y + z1) + b ≤ c + x + y + z2 := by
  rw [Nat.add_right_comm, Nat.add_right_comm (a + x) y b, Nat.add_right_comm a x b]
  exact Nat.add_le_add (Nat.add_le_add_right (Nat.add_le_add_right h x) y) hz

private theorem xy_add_le {a b x y : Nat} (h : a ≤ b := by decide) : (x + y) + a ≤ b + x + y := by
  rw [Nat.add_comm (x + y) a, ← Nat.add_assoc]; exact Nat.add_le_add_right (Nat.add_le_add_right h x) y

private theorem hp_pair_sub {hp0 hp1 hp2 a b r R : Nat}
    (h0 : hp1 ≤ hp2) (h1 : hp2 - hp1 ≤ 4 + b + r) (h2 : hp1 + b + r + 4 ≤ hp0 + (4 + a + b) + R) :
    hp2 - hp0 ≤ (4 + a + b) + R := by
  refine Nat.sub_le_of_le_add (Nat.add_comm hp0 _ ▸ ?_)
  have hLe : hp2 ≤ hp1 + (4 + b + r) := Nat.add_sub_of_le h0 ▸ Nat.add_le_add_left h1 hp1
  rw [Nat.add_assoc 4 b r, Nat.add_comm 4 (b + r), ← Nat.add_assoc hp1 (b + r) 4, ← Nat.add_assoc hp1 b r] at hLe
  rw [← Nat.add_assoc hp0 (4 + a + b) R]
  exact Nat.le_trans hLe h2

private theorem exec_decOpt {w fba csc : Nat} {prog : VMProg} {rt : WireRTIds}
    (hRT : WireRTLoaded w prog rt) (hw : 64 ≤ w) (inner : WireSchema)
    (hInner : DecExecSpec w fba csc prog rt inner) :
    DecExecSpec w fba csc prog rt (.opt inner) := by
      intro fnId basePC bufReg posReg endReg okReg dstReg scratch maxR buf pos0 nWords allBits st0 hC hFn hPC hSFit hb hp he hok hd hbp hbo hbd hpo hpd hep heo hed hod hMax hFr hCS hHp1 hHpFit hHpFp hHpBuf hBufFit hDisj hRb hRp hRe hPosLe hAllLen hEndFit hFits hSlice
      dsimp only [decScratchRegs, decStepBase, decStepPerBit, decHeapBase, decHeapPerBit] at hMax hHpFit hHpFp hHpBuf ⊢
      dsimp only [SchemaFitsW, WireSchema.fitsW] at hSFit
      set rem := decRemUsed w (.opt inner) (allBits.drop pos0)
      refine exec_weaken (s_seq (maxR := maxR) (k1 := 24) (h1 := 0) (k2 := 14 + decStepBase inner + decStepPerBit inner * rem) (h2 := 4 + decHeapBase inner + decHeapPerBit inner * rem)
        hC hFr (cs_le hCS)
        (fun hCR => exec_call_readBit (buf := buf) (pos := pos0) (nWords := nWords) (allBits := allBits)
          hRT.readBit hw hCR hFn hPC hFr (sc_max_shift_le hMax) hCS (lt_add hb) (lt_add hp) (lt_add he) (lt_add hok) sc_lt_add
          (r_ne_sc hok) hpo.symm (sc_ne_r hp) hBufFit hDisj hRb hRp hRe hPosLe hAllLen hEndFit hFits hSlice)
        fun s1 hS1 hFn1 hPC1 hfp1 hcs1 _ _ _ _ _ hFr1 hCS1 hC1 => ?_)
        add_l2 add0_l (fun _ h => h)
      rcases hS1 with ⟨hhp1, hBk1, hPr1, hRg1, hRes1⟩
      refine exec_weaken (s_const (maxR := maxR) (k2 := 13 + decStepBase inner + decStepPerBit inner * rem) (h2 := 4 + decHeapBase inner + decHeapPerBit inner * rem)
        hC1 hFn1 hPC1 hFr1 hCS1 (sc_lt hMax) (fit15 hw 1) fun s2 h2 hFr2 hCS2 hC2 => ?_) add1_l2 (Nat.le_refl _) (fun _ h => h)
      have hfp2 : s2.fp = st0.fp := h2.fp.trans hfp1
      have hhp2 : s2.hp = st0.hp := h2.hp.trans hhp1
      have hcs2 : s2.callStack = st0.callStack := h2.cs.trans hcs1
      have hbk2 : s2.bank0 = st0.bank0 := h2.bank0.trans hBk1
      have hPr02 : PresOutside2 st0.mem s2.mem st0.fp (st0.fp + maxR) 0 0 :=
        presOutside2_trans hPr1 (by rw [← hfp1]; exact h2.pres (maxR := maxR) (sc_lt hMax))
      have hs2_lt : ∀ r < scratch, r ≠ posReg → r ≠ okReg → s2.reg r = st0.reg r := fun r hr hrp hro =>
        (h2.regNe r (r_ne_add hr)).trans (hRg1 r (lt_add hr) hro (r_ne_sc hr) hrp)
      by_cases hlt : pos0 < allBits.length
      · simp only [hlt, ↓reduceDIte] at hRes1; rcases hRes1 with ⟨h1ok, h1b, h1p⟩
        have h2ok : s2.reg okReg = 1 := (h2.regNe okReg (r_ne_add hok)).trans h1ok
        have h2b : s2.reg scratch = if allBits[pos0]'hlt then 1 else 0 := (h2.regNe scratch sc_ne_add).trans h1b
        have h2p : s2.reg posReg = pos0 + 1 := (h2.regNe posReg (r_ne_add hp)).trans h1p
        refine exec_weaken (s_iteEq_then (maxR := maxR) (kT := 12 + decStepBase inner + decStepPerBit inner * rem) (hT := 4 + decHeapBase inner + decHeapPerBit inner * rem)
          hC2 h2.fn h2.pc hFr2 hCS2 (r_le hMax hok) (sc_le hMax) (by rw [h2ok, h2.regSelf])
          fun stT hBT hFrT hCST hCT => by
            refine exec_weaken (s_const (maxR := maxR) (k2 := 11 + decStepBase inner + decStepPerBit inner * rem) (h2 := 4 + decHeapBase inner + decHeapPerBit inner * rem)
              hCT hBT.fn rfl hFrT hCST (sc_lt hMax) (fit15 hw 0) fun s3 h3 hFr3 hCS3 hC3 => ?_) add1_l2 (Nat.le_refl _) (fun _ h => h)
            have hfp3 : s3.fp = st0.fp := h3.fp.trans (hBT.fp.trans hfp2)
            have hhp3 : s3.hp = st0.hp := h3.hp.trans (hBT.hp.trans hhp2)
            have hcs3 : s3.callStack = st0.callStack := h3.cs.trans (hBT.cs.trans hcs2)
            have hbk3 : s3.bank0 = st0.bank0 := h3.bank0.trans (hBT.bank0.trans hbk2)
            have hPr03 : PresOutside2 st0.mem s3.mem st0.fp (st0.fp + maxR) 0 0 :=
              presOutside2_trans hPr02 (by rw [← hfp2, ← hBT.fp, ← hBT.mem]; exact h3.pres (maxR := maxR) (sc_lt hMax))
            have h3b : s3.reg scratch = if allBits[pos0]'hlt then 1 else 0 := (h3.regNe scratch sc_ne_add).trans ((hBT.reg scratch).trans h2b)
            have hs3_lt : ∀ r < scratch, r ≠ posReg → r ≠ okReg → s3.reg r = st0.reg r := fun r hr hrp hro =>
              (h3.regNe r (r_ne_add hr)).trans ((hBT.reg r).trans (hs2_lt r hr hrp hro))
            have h3ok : s3.reg okReg = 1 := (h3.regNe okReg (r_ne_add hok)).trans ((hBT.reg okReg).trans h2ok)
            have h3p : s3.reg posReg = pos0 + 1 := (h3.regNe posReg (r_ne_add hp)).trans ((hBT.reg posReg).trans h2p)
            cases hBit : allBits[pos0]'hlt with
            | false =>
                simp only [hBit, Bool.false_eq_true, ↓reduceIte] at h3b
                refine exec_weaken (s_iteEq_then (maxR := maxR) (kT := 10) (hT := 4)
                  hC3 h3.fn h3.pc hFr3 hCS3 (sc_le0 hMax) (sc_le hMax) (by rw [h3b, h3.regSelf])
                  fun stT2 hBT2 hFrT2 hCST2 hCT2 => by
                    refine s_seq (maxR := maxR) (k1 := 4) (h1 := 1) (k2 := 6) (h2 := 3) hCT2 hFrT2 hCST2
                      (fun hCA => exec_alloc1 (maxR := maxR) hCA hBT2.fn rfl hw hCST2 hFrT2 (sc_lt hMax) (sc_lt hMax) add_ne_add (fit15 hw 0)
                        (by rw [hBT2.hp, hhp3]; exact fit_fba_le dec_hp_le_const hHpFit)
                        (by rw [hBT2.fp, hfp3, hBT2.hp, hhp3]; exact hHpFp.elim (fun h => Or.inl (Nat.le_trans dec_hp_le_const h)) Or.inr))
                      fun s4 hS4 hFn4 hPC4 hfp4 _ _ _ _ _ _ hFr4 hCS4 hC4 => ?_
                    rcases hS4 with ⟨hhp4, hBk4, hPr4, hRg4, h4p, h4m0⟩
                    rw [hBT2.hp, hhp3] at hhp4 hPr4 h4p h4m0
                    have hfp4' : s4.fp = st0.fp := hfp4.trans (hBT2.fp.trans hfp3)
                    refine exec_weaken (exec_alloc3 (maxR := maxR) hC4 hFn4 hPC4 hw hCS4 hFr4
                      (r_lt hMax hd) (sc_lt hMax) (sc_lt0 hMax) (sc_lt hMax) (r_ne_add hd) (sc_ne_r hd) sc_ne_add (add_ne_r hd) add_ne_add (fit15 hw 5)
                      (by rw [hhp4]; exact fit_fba_le dec_hp_le_const_shift hHpFit)
                      (by rw [hfp4', hhp4]; exact disj_shift_g hHpFp (Nat.le_succ _) dec_hp_le_const_shift))
                      (Nat.le_refl _) (Nat.le_refl _) fun s5 h_pat_ => by
                        rcases h_pat_ with ⟨hhp5, hBk5, hPr5, hRg5, h5d, h5m0, h5m1, h5m2⟩
                        have hhp5' : s5.hp = st0.hp + 4 := by rw [hhp5, hhp4]
                        have hPr05 : PresOutside2 st0.mem s5.mem st0.fp (st0.fp + maxR) st0.hp s5.hp :=
                          presOutside2_trans (presOutside2_empty_right hPr03)
                            (pres2_join_hp (by rw [← hBT2.mem]; exact hPr4) hPr5 (hBT2.fp.trans hfp3) hfp4' hhp4 hhp5.symm (Nat.le_succ _) (by rw [hhp5, hhp4]; exact Nat.le_add_right _ 3))
                        refine ⟨by rw [hhp5']; exact Nat.le_add_right _ 4,
                          by rw [hhp5']; exact dec_hp_le_sub_const,
                          hBk5.trans (hBk4.trans (hBT2.bank0.trans hbk3)), hPr05,
                          fun r hr hrp hro hrd => (hRg5 r (r_lt hMax hr) hrd (r_ne_add hr)).trans ((hRg4 r (r_lt hMax hr) (r_ne_add hr) (r_ne_add hr)).trans ((hBT2.reg r).trans (hs3_lt r hr hrp hro))), ?_⟩
                        rw [drop_eq_cons_at hlt, hBit]; simp only [decodeW, decodeCore]
                        refine ⟨(hRg5 okReg (r_lt hMax hok) hod (r_ne_add hok)).trans ((hRg4 okReg (r_lt hMax hok) (r_ne_add hok) (r_ne_add hok)).trans ((hBT2.reg okReg).trans h3ok)),
                          by rw [hRg5 posReg (r_lt hMax hp) hpd (r_ne_add hp), hRg4 posReg (r_lt hMax hp) (r_ne_add hp) (r_ne_add hp), hBT2.reg, h3p, List.length_drop, Nat.sub_sub_self hlt], ?_⟩
                        rw [ReprFVal.tagged_iff, h5d]
                        refine ⟨by rw [hhp4]; exact Nat.le_succ _, by rw [hhp5', hhp4], h5m0,
                          by rw [h5m1, hRg4 scratch (sc_lt0 hMax) sc_ne_add sc_ne_add, hBT2.reg, h3b], fit15 hw 0, ?_⟩
                        rw [ReprFVal.unit_iff, h5m2, h4p]
                        exact ⟨Nat.le_refl _, by rw [hhp5']; exact Nat.le_add_right _ 3,
                          by rw [hPr5 st0.hp (by rw [hfp4']; exact disj_out_fp hHpFp (Nat.le_refl _) (Nat.lt_of_lt_of_le (Nat.lt_succ_self _) (dec_hp_le_const (hc := (by decide : 1 ≤ 4))))) (Or.inl (by rw [hhp4]; exact Nat.lt_succ_self _)), h4m0]⟩)
                  le_const_add2 le_const_add2 (fun _ h => h)
            | true =>
                simp only [hBit, ↓reduceIte] at h3b
                have hRemT : rem = 1 + decRemUsed w inner (allBits.drop (pos0 + 1)) := by
                  dsimp only [rem]; rw [drop_eq_cons_at hlt, hBit]; exact decRemUsed_opt_true w inner _
                set remI := decRemUsed w inner (allBits.drop (pos0 + 1))
                have hRemLe : remI ≤ rem := by rw [hRemT]; exact Nat.le_add_left _ 1
                have hBufEq3 : ∀ j < nWords, s3.mem (buf + j) = st0.mem (buf + j) := fun j hj => pres_buf_frame hPr03 (Nat.le_refl _) hDisj hj
                refine exec_weaken (s_iteEq_else (maxR := maxR) (kE := 8 + decStepBase inner + decStepPerBit inner * remI) (hE := 3 + decHeapBase inner + decHeapPerBit inner * remI)
                  hC3 h3.fn h3.pc hFr3 hCS3 (sc_le0 hMax) (sc_le hMax)
                  (by rw [h3b, h3.regSelf]; decide) (fun _ _ _ h => h.of_mk_pc)
                  fun stE hBE hFrE hCSE hCE => by
                    have hIHle : decHeapPerBit inner * remI ≤ decHeapPerBit inner * rem := Nat.mul_le_mul_left _ hRemLe
                    refine exec_weaken (s_seq (maxR := maxR) (k1 := decStepBase inner + decStepPerBit inner * remI) (h1 := decHeapBase inner + decHeapPerBit inner * remI)
                      (k2 := 8) (h2 := 3) hCE hFrE hCSE
                      (fun hCI => hInner hCI hBE.fn rfl hSFit
                        (lt_add hb) (lt_add hp) (lt_add he) (lt_add hok) add_lt_add hbp hbo (r_ne_add hb) hpo (r_ne_add hp) hep heo (r_ne_add he) (r_ne_add hok)
                        (sc_max_add_le hMax (Nat.add_le_add_right (by decide : 2 ≤ 3) _)) hFrE (by rw [hBE.cs, hcs3]; exact hCS) (by rw [hBE.hp, hhp3]; exact hHp1)
                        (by rw [hBE.hp, hhp3]; exact fit_fba_le (dec_hp_le_base2 (Nat.le_refl _) hIHle) hHpFit)
                        (by rw [hBE.fp, hfp3, hBE.hp, hhp3]; exact hHpFp.elim (fun h => Or.inl (Nat.le_trans (dec_hp_le_base2 (Nat.le_refl _) hIHle) h)) Or.inr)
                        (by rw [hBE.hp, hhp3]; exact hHpBuf.elim (fun h => Or.inl (Nat.le_trans (dec_hp_le_base2 (Nat.le_refl _) hIHle) h)) Or.inr)
                        hBufFit (by rw [hBE.fp, hfp3]; exact hDisj)
                        ((hBE.reg bufReg).trans ((hs3_lt bufReg hb hbp hbo).trans hRb))
                        ((hBE.reg posReg).trans h3p)
                        ((hBE.reg endReg).trans ((hs3_lt endReg he hep heo).trans hRe))
                        hlt hAllLen hEndFit (fun j hj => by rw [hBE.mem, hBufEq3 j hj]; exact hFits j hj)
                        (bufSliceEq_agree hSlice fun k hk => by rw [hBE.mem]; exact hBufEq3 _ (div_lt_nw0 hk hAllLen)))
                      fun s4 hS4 hFn4 hPC4 hfp4 _ _ _ _ _ _ hFr4 hCS4 hC4 => ?_)
                      (by rw [Nat.add_comm _ 8, ← Nat.add_assoc])
                      (by rw [Nat.add_comm _ 3, ← Nat.add_assoc]) (fun _ h => h)
                    rcases hS4 with ⟨hhp4a, hhp4b, hBk4, hPr4, hRg4, hRes4⟩
                    rw [hBE.hp, hhp3] at hhp4a hhp4b hPr4 hRes4
                    have hfp4' : s4.fp = st0.fp := hfp4.trans (hBE.fp.trans hfp3)
                    refine exec_weaken (s_const (maxR := maxR) (k2 := 7) (h2 := 3) hC4 hFn4 hPC4 hFr4 hCS4 (sc_lt hMax) (fit15 hw 1)
                      fun s5 h5 hFr5 hCS5 hC5 => ?_) (by decide) (Nat.le_refl _) (fun _ h => h)
                    have hfp5 : s5.fp = st0.fp := h5.fp.trans hfp4'
                    have hhp5 : s5.hp = s4.hp := h5.hp
                    have hPr05 : PresOutside2 st0.mem s5.mem st0.fp (st0.fp + maxR) st0.hp s5.hp :=
                      presOutside2_trans (presOutside2_empty_right hPr03) <|
                      presOutside2_trans (by rw [hhp5, ← hfp3, ← hBE.fp, ← hBE.mem]; exact hPr4) (presOutside2_empty_right (by rw [← hfp4']; exact h5.pres (maxR := maxR) (sc_lt hMax)))
                    cases hDI : decodeW w inner (allBits.drop (pos0 + 1)) with
                    | none =>
                        rw [hDI] at hRes4
                        have h5ok : s5.reg okReg = 0 := (h5.regNe okReg (r_ne_add hok)).trans hRes4
                        refine exec_weaken (s_iteEq_else_skip (maxR := maxR)
                          hC5 h5.fn h5.pc hFr5 hCS5 (r_le hMax hok) (sc_le hMax)
                          (by rw [h5ok, h5.regSelf]; decide) (fun _ _ _ h => h.of_mk_pc) (by
                            refine ⟨by rw [hhp5]; exact hhp4a,
                              by rw [hhp5]; exact dec_hp_sub_le_split hhp4b (Nat.le_refl _) hIHle,
                              h5.bank0.trans (hBk4.trans (hBE.bank0.trans hbk3)), hPr05,
                              fun r hr hrp hro _ => (h5.regNe r (r_ne_add hr)).trans ((hRg4 r (lt_add hr) hrp hro (r_ne_add hr)).trans ((hBE.reg r).trans (hs3_lt r hr hrp hro))), ?_⟩
                            have hEq : decodeW w (.opt inner) (allBits.drop pos0) = none := by
                              rw [drop_eq_cons_at hlt, hBit]; simp only [decodeW, decodeCore]
                              rw [show decodeCore (some w) inner (allBits.drop (pos0 + 1)) = none from hDI]; rfl
                            rw [hEq]; exact h5ok))
                          (by decide) (Nat.zero_le _) (fun _ h => h)
                    | some pI =>
                        obtain ⟨vi, restI⟩ := pI; rw [hDI] at hRes4; rcases hRes4 with ⟨h4ok, h4p, hVI⟩
                        have h5ok : s5.reg okReg = 1 := (h5.regNe okReg (r_ne_add hok)).trans h4ok
                        have h4p3Le : s4.hp + 3 ≤ st0.hp + (4 + decHeapBase inner) + decHeapPerBit inner * rem :=
                          dec_hp_add3_le hhp4a hhp4b (by decide) (Nat.le_refl _) hIHle
                        exact s_iteEq_then (maxR := maxR) (kT := 6) (hT := 3)
                          hC5 h5.fn h5.pc hFr5 hCS5 (r_le hMax hok) (sc_le hMax) (by rw [h5ok, h5.regSelf])
                          fun stT3 hBT3 hFrT3 hCST3 hCT3 => exec_weaken (exec_alloc3 (maxR := maxR) hCT3 hBT3.fn rfl hw hCST3 hFrT3
                            (r_lt hMax hd) (sc_lt hMax) (sc_lt0 hMax) (sc_lt hMax) (r_ne_add hd) (sc_ne_r hd) sc_ne_add (add_ne_r hd) add_ne_add (fit15 hw 5)
                            (by rw [hBT3.hp, hhp5]; exact fit_fba_le h4p3Le hHpFit)
                            (by rw [hBT3.fp, hfp5, hBT3.hp, hhp5]; exact disj_shift_g hHpFp hhp4a h4p3Le))
                            (Nat.le_refl _) (Nat.le_refl _) fun s6 h_pat_ => by
                              rcases h_pat_ with ⟨hhp6, hBk6, hPr6, hRg6, h6d, h6m0, h6m1, h6m2⟩
                              rw [hBT3.hp, hhp5] at hhp6 hPr6 h6d h6m0 h6m1 h6m2
                              have hPr46 : PresOutside2 s4.mem s6.mem st0.fp (st0.fp + maxR) s4.hp s6.hp :=
                                presOutside2_trans (presOutside2_empty_right (by rw [← hfp4']; exact h5.pres (maxR := maxR) (sc_lt hMax)))
                                  (by rw [hhp6, ← hfp5, ← hBT3.fp, ← hBT3.mem]; exact hPr6)
                              have hPr06 : PresOutside2 st0.mem s6.mem st0.fp (st0.fp + maxR) st0.hp s6.hp :=
                                pres2_join_hp hPr05 (by rw [← hBT3.mem]; exact hPr6) rfl (hBT3.fp.trans hfp5) hhp5.symm hhp6.symm (by rw [hhp5]; exact hhp4a) (by rw [hhp5, hhp6]; exact Nat.le_add_right _ 3)
                              refine ⟨Nat.le_trans hhp4a (by rw [hhp6]; exact Nat.le_add_right _ 3),
                                dec_hp_sub3_le hhp4a hhp6 hhp4b (by decide) (Nat.le_refl _) hIHle,
                                hBk6.trans (hBT3.bank0.trans (h5.bank0.trans (hBk4.trans (hBE.bank0.trans hbk3)))), hPr06,
                                fun r hr hrp hro hrd => (hRg6 r (r_lt hMax hr) hrd (r_ne_add hr)).trans ((hBT3.reg r).trans ((h5.regNe r (r_ne_add hr)).trans ((hRg4 r (lt_add hr) hrp hro (r_ne_add hr)).trans ((hBE.reg r).trans (hs3_lt r hr hrp hro))))), ?_⟩
                              rw [drop_eq_cons_at hlt, hBit]; simp only [decodeW, decodeCore]
                              rw [show decodeCore (some w) inner (allBits.drop (pos0 + 1)) = some (vi, restI) from hDI]; simp only [Option.map_some]
                              refine ⟨(hRg6 okReg (r_lt hMax hok) hod (r_ne_add hok)).trans ((hBT3.reg okReg).trans h5ok),
                                (hRg6 posReg (r_lt hMax hp) hpd (r_ne_add hp)).trans ((hBT3.reg posReg).trans ((h5.regNe posReg (r_ne_add hp)).trans h4p)), ?_⟩
                              rw [ReprFVal.tagged_iff, h6d]
                              refine ⟨hhp4a, by rw [hhp6], h6m0,
                                by rw [h6m1, hBT3.reg, h5.regNe scratch sc_ne_add, hRg4 scratch sc_lt_add (sc_ne_r hp) (sc_ne_r hok) sc_ne_add, hBE.reg, h3b], fit15 hw 1, ?_⟩
                              rw [h6m2, hBT3.reg, h5.regNe (scratch + 1) add_ne_add]
                              exact pres_repr_hp hVI hPr46 (by rw [hhp6]; exact Nat.le_add_right _ 3)
                                (hHpFp.elim (fun h => Or.inl (Nat.le_trans (Nat.le_trans (Nat.le_add_right _ 3) h4p3Le) h)) Or.inr))
                  (add_r_l2_mono (by decide) (Nat.le_refl _) (Nat.mul_le_mul_left _ hRemLe))
                  (Nat.add_le_add (Nat.add_le_add_right (by decide : 3 ≤ 4) _) (Nat.mul_le_mul_left _ hRemLe)) (fun _ h => h))
          add1_l2 (Nat.le_refl _) (fun _ h => h)
      · simp only [hlt, ↓reduceDIte] at hRes1; rcases hRes1 with ⟨h1ok, _, _⟩
        have h2ok : s2.reg okReg = 0 := (h2.regNe okReg (r_ne_add hok)).trans h1ok
        refine exec_weaken (s_iteEq_else_skip (maxR := maxR)
          hC2 h2.fn h2.pc hFr2 hCS2 (r_le hMax hok) (sc_le hMax)
          (by rw [h2ok, h2.regSelf]; decide) (fun _ _ _ h => h.of_mk_pc) (by
            refine ⟨by rw [hhp2], by rw [hhp2]; simp, hbk2, presOutside2_empty_right hPr02,
              fun r hr hrp hro _ => hs2_lt r hr hrp hro, ?_⟩
            rw [List.drop_eq_nil_of_le (Nat.not_lt.mp hlt)]; exact h2ok))
          le_const_add2 (Nat.zero_le _) (fun _ h => h)
private theorem exec_decSumBranch {w fba csc : Nat} {prog : VMProg} {rt : WireRTIds}
    {fnId basePC bufReg posReg endReg okReg scratch maxR buf pos1 nWords : Nat}
    {allBits : List Bool} {st0 : VMState} (a b : WireSchema) (bit : Bool)
    (hA : DecExecSpec w fba csc prog rt a) (hB : DecExecSpec w fba csc prog rt b)
    (hC : CodeAt prog fnId basePC (compileStmt basePC (.iteEq scratch (scratch + 1)
      (compileDecSchema rt a bufReg posReg endReg okReg (scratch + 1) (scratch + 2))
      (compileDecSchema rt b bufReg posReg endReg okReg (scratch + 1) (scratch + 2)))))
    (hFn : st0.curFn = fnId) (hPC : st0.pc = basePC) (hSa : SchemaFitsW w a) (hSb : SchemaFitsW w b)
    (hb : bufReg < scratch) (hp : posReg < scratch) (he : endReg < scratch) (hok : okReg < scratch)
    (hbp : bufReg ≠ posReg) (hbo : bufReg ≠ okReg) (hpo : posReg ≠ okReg) (hep : endReg ≠ posReg) (heo : endReg ≠ okReg)
    (hMax : scratch + (3 + max (decScratchRegs a) (decScratchRegs b)) + rtMaxRegs ≤ maxR)
    (hFr : Fits w (fba + st0.fp + maxR)) (hCS : 3 * (st0.callStack.length + 1) ≤ csc) (hHp1 : 1 ≤ st0.hp)
    (hHpFit : Fits w (fba + (st0.hp + decHeapBase (if bit then b else a) + decHeapPerBit (if bit then b else a) * decRemUsed w (if bit then b else a) (allBits.drop pos1))))
    (hHpFp : st0.hp + decHeapBase (if bit then b else a) + decHeapPerBit (if bit then b else a) * decRemUsed w (if bit then b else a) (allBits.drop pos1) ≤ st0.fp ∨ st0.fp + maxR ≤ st0.hp)
    (hHpBuf : st0.hp + decHeapBase (if bit then b else a) + decHeapPerBit (if bit then b else a) * decRemUsed w (if bit then b else a) (allBits.drop pos1) ≤ buf ∨ buf + nWords ≤ st0.hp)
    (hBufFit : Fits w (fba + (buf + nWords))) (hDisj : buf + nWords ≤ st0.fp ∨ st0.fp + maxR ≤ buf)
    (hR0 : st0.reg scratch = if bit then 1 else 0) (hR1 : st0.reg (scratch + 1) = 0)
    (hRb : st0.reg bufReg = buf) (hRp : st0.reg posReg = pos1) (hRe : st0.reg endReg = allBits.length)
    (hPosLe : pos1 ≤ allBits.length) (hAllLen : allBits.length ≤ nWords * w) (hEndFit : Fits w allBits.length)
    (hFits : BufFits w st0.mem buf nWords) (hSlice : BufSliceEq w st0.mem buf 0 allBits) :
    ExecAt w fba csc prog fnId basePC (.iteEq scratch (scratch + 1)
        (compileDecSchema rt a bufReg posReg endReg okReg (scratch + 1) (scratch + 2))
        (compileDecSchema rt b bufReg posReg endReg okReg (scratch + 1) (scratch + 2))) st0
      (2 + decStepBase (if bit then b else a) + decStepPerBit (if bit then b else a) * decRemUsed w (if bit then b else a) (allBits.drop pos1))
      (decHeapBase (if bit then b else a) + decHeapPerBit (if bit then b else a) * decRemUsed w (if bit then b else a) (allBits.drop pos1))
      (DecPost w maxR (scratch + 2) posReg okReg (scratch + 1)
        (decHeapBase (if bit then b else a) + decHeapPerBit (if bit then b else a) * decRemUsed w (if bit then b else a) (allBits.drop pos1))
        allBits (decodeW w (if bit then b else a) (allBits.drop pos1)) st0) := by
  have hCS0 : 3 * st0.callStack.length ≤ csc := cs_le hCS
  cases bit with
  | false =>
      simp only [Bool.false_eq_true, ↓reduceIte] at hHpFit hHpFp hHpBuf hR0 ⊢
      refine exec_weaken (exec_iteEq (kT := decStepBase a + decStepPerBit a * decRemUsed w a (allBits.drop pos1))
        (hT := decHeapBase a + decHeapPerBit a * decRemUsed w a (allBits.drop pos1)) (kE := 0) (hE := 0)
        hC hFn hPC (fit_fp hFr) hCS0 (fit_reg hFr (sc_le0 hMax)) (fit_reg hFr (sc_le hMax))
        (fun _ => hA (CodeAt_iteEq_then hC) hFn rfl hSa
          (lt_add hb) (lt_add hp) (lt_add he) (lt_add hok) add_lt_add hbp hbo (r_ne_add hb) hpo (r_ne_add hp) hep heo (r_ne_add he) (r_ne_add hok)
          (sc_max_add_le hMax (Nat.add_le_add (by decide : 2 ≤ 3) (Nat.le_max_left _ _)))
          hFr hCS hHp1 hHpFit hHpFp hHpBuf hBufFit hDisj hRb hRp hRe hPosLe hAllLen hEndFit hFits hSlice)
        (fun hne => by rw [hR0, hR1] at hne; exact absurd rfl hne))
        (by simp only [hR0, hR1, ↓reduceIte]; exact xy_add_le)
        (by simp only [hR0, hR1, ↓reduceIte]; exact Nat.le_refl _)
        (fun _ h => h.from_mk_pc)
  | true =>
      simp only [↓reduceIte] at hHpFit hHpFp hHpBuf hR0 ⊢
      refine exec_weaken (exec_iteEq (kT := 0) (hT := 0)
        (kE := decStepBase b + decStepPerBit b * decRemUsed w b (allBits.drop pos1))
        (hE := decHeapBase b + decHeapPerBit b * decRemUsed w b (allBits.drop pos1))
        hC hFn hPC (fit_fp hFr) hCS0 (fit_reg hFr (sc_le0 hMax)) (fit_reg hFr (sc_le hMax))
        (fun heq => by rw [hR0, hR1] at heq; exact absurd heq (by decide))
        (fun _ => exec_weaken (hB (CodeAt_iteEq_else hC) hFn rfl hSb
          (lt_add hb) (lt_add hp) (lt_add he) (lt_add hok) add_lt_add hbp hbo (r_ne_add hb) hpo (r_ne_add hp) hep heo (r_ne_add he) (r_ne_add hok)
          (sc_max_add_le hMax (Nat.add_le_add (by decide : 2 ≤ 3) (Nat.le_max_right _ _)))
          hFr hCS hHp1 hHpFit hHpFp hHpBuf hBufFit hDisj hRb hRp hRe hPosLe hAllLen hEndFit hFits hSlice)
          (Nat.le_refl _) (Nat.le_refl _)
          (fun _ h => h.from_mk_pc.of_mk_pc)))
        (by simp only [hR0, hR1, (by decide : (1 : Nat) ≠ 0), ↓reduceIte]; exact xy_add_le)
        (by simp only [hR0, hR1, (by decide : (1 : Nat) ≠ 0), ↓reduceIte]; exact Nat.le_refl _)
        (fun _ h => h)

private theorem exec_decSumWrap {w fba csc : Nat} {prog : VMProg}
    {fnId basePC posReg okReg dstReg scratch maxR tagVal allLen : Nat}
    {decRes : Option (FVal × List Bool)} {st0 : VMState} (hw : 64 ≤ w)
    (hC : CodeAt prog fnId basePC (compileStmt basePC
      (.const (scratch + 2) 1 ;; .iteEq okReg (scratch + 2) (alloc3Stmt dstReg (scratch + 2) 5 scratch (scratch + 1)) .skip)))
    (hFn : st0.curFn = fnId) (hPC : st0.pc = basePC)
    (hp : posReg < scratch) (hok : okReg < scratch) (hd : dstReg < scratch)
    (_hpo : posReg ≠ okReg) (hpd : posReg ≠ dstReg) (hod : okReg ≠ dstReg)
    (hMax : scratch + 3 ≤ maxR) (hFr : Fits w (fba + st0.fp + maxR))
    (hCS : 3 * st0.callStack.length ≤ csc)
    (hHpFit : Fits w (fba + (st0.hp + 3))) (hHpFp : st0.hp + 3 ≤ st0.fp ∨ st0.fp + maxR ≤ st0.hp)
    (hTag : st0.reg scratch = tagVal) (hTagFit : Fits w tagVal)
    {lo0 : Nat} (hLoLe : lo0 ≤ st0.hp) (hHpFpLo : st0.hp + 3 ≤ st0.fp ∨ st0.fp + maxR ≤ lo0)
    (hResLo : match decRes with
      | some (v, rest) => st0.reg okReg = 1 ∧ st0.reg posReg = allLen - rest.length ∧
          ReprFVal w st0.mem lo0 st0.hp (st0.reg (scratch + 1)) v
      | none => st0.reg okReg = 0) :
    ExecAt w fba csc prog fnId basePC
      (.const (scratch + 2) 1 ;; .iteEq okReg (scratch + 2) (alloc3Stmt dstReg (scratch + 2) 5 scratch (scratch + 1)) .skip) st0 8 3
      (fun st1 => st0.hp ≤ st1.hp ∧ st1.hp - st0.hp ≤ 3 ∧ st1.bank0 = st0.bank0 ∧
        PresOutside2 st0.mem st1.mem st0.fp (st0.fp + maxR) st0.hp st1.hp ∧
        (∀ r < scratch, r ≠ posReg → r ≠ okReg → r ≠ dstReg → st1.reg r = st0.reg r) ∧
        match decRes.map fun (v, r) => (.tagged tagVal v, r) with
        | some (v, rest) => st1.reg okReg = 1 ∧ st1.reg posReg = allLen - rest.length ∧
            ReprFVal w st1.mem lo0 st1.hp (st1.reg dstReg) v
        | none => st1.reg okReg = 0) := by
  refine exec_weaken (s_const (maxR := maxR) (k2 := 7) (h2 := 3) hC hFn hPC hFr hCS (sc_lt_m hMax) (fit15 hw 1)
    fun s5 h5 hFr5 hCS5 hC5 => ?_) (Nat.le_refl _) (Nat.le_refl _) (fun _ h => h)
  cases decRes with
  | none =>
      have h5ok : s5.reg okReg = 0 := (h5.regNe okReg (r_ne_add hok)).trans hResLo
      refine exec_weaken (exec_iteEq (kT := 0) (hT := 0) (kE := 0) (hE := 0)
        hC5 h5.fn h5.pc (fit_fp hFr5) hCS5 (fit_reg hFr5 (r_le_m hMax hok)) (fit_reg hFr5 (sc_le_m hMax))
        (fun heq => by rw [h5ok, h5.regSelf] at heq; exact absurd heq (by decide))
        (fun _ => exec_skip h5.fn rfl (by
          dsimp only; simp only [reg_mk_pc]
          exact ⟨by rw [h5.hp], by rw [h5.hp]; simp, h5.bank0, presOutside2_empty_right (h5.pres (maxR := maxR) (sc_lt_m hMax)),
            fun r hr _ _ _ => h5.regNe r (r_ne_add hr), h5ok⟩)))
        (by simp only [h5ok, h5.regSelf, (by decide : (0 : Nat) ≠ 1), ↓reduceIte]; decide)
        (by simp only [h5ok, h5.regSelf, (by decide : (0 : Nat) ≠ 1), ↓reduceIte]; decide) (fun _ h => h)
  | some pC =>
      obtain ⟨vc, restC⟩ := pC; rcases hResLo with ⟨h4ok, h4p, hVC⟩
      have h5ok : s5.reg okReg = 1 := (h5.regNe okReg (r_ne_add hok)).trans h4ok
      refine exec_weaken (exec_iteEq (kT := 6) (hT := 3) (kE := 0) (hE := 0)
        hC5 h5.fn h5.pc (fit_fp hFr5) hCS5 (fit_reg hFr5 (r_le_m hMax hok)) (fit_reg hFr5 (sc_le_m hMax))
        (fun _ => exec_weaken (exec_alloc3 (maxR := maxR) (CodeAt_iteEq_then hC5) h5.fn rfl hw hCS5 hFr5
          (r_lt_m hMax hd) (sc_lt_m hMax) (sc_lt0_m hMax) (sc_lt_m hMax) (r_ne_add hd) (sc_ne_r hd) sc_ne_add (add_ne_r hd) add_ne_add (fit15 hw 5)
          (by dsimp only; rw [h5.hp]; exact hHpFit)
          (by dsimp only; rw [h5.fp, h5.hp]; exact hHpFp))
          (Nat.le_refl _) (Nat.le_refl _) fun s6 h_pat_ => by
            rcases h_pat_ with ⟨hhp6, hBk6, hPr6, hRg6, h6d, h6m0, h6m1, h6m2⟩
            dsimp only at hhp6 hPr6 hRg6 h6d h6m0 h6m1 h6m2; simp only [reg_mk_pc] at hRg6 h6m1 h6m2
            rw [h5.hp] at hhp6 hPr6 h6d h6m0 h6m1 h6m2
            have hPr06 : PresOutside2 st0.mem s6.mem st0.fp (st0.fp + maxR) st0.hp s6.hp :=
              presOutside2_trans (presOutside2_empty_right (h5.pres (maxR := maxR) (sc_lt_m hMax)))
                (by rw [hhp6, ← h5.fp]; exact hPr6)
            refine ⟨by rw [hhp6]; exact Nat.le_add_right _ 3, by rw [hhp6, Nat.add_sub_cancel_left], hBk6.trans h5.bank0, hPr06,
              fun r hr _ _ hrd => (hRg6 r (r_lt_m hMax hr) hrd (r_ne_add hr)).trans (h5.regNe r (r_ne_add hr)), ?_⟩
            simp only [Option.map_some]
            refine ⟨(hRg6 okReg (r_lt_m hMax hok) hod (r_ne_add hok)).trans h5ok,
              (hRg6 posReg (r_lt_m hMax hp) hpd (r_ne_add hp)).trans ((h5.regNe posReg (r_ne_add hp)).trans h4p), ?_⟩
            rw [ReprFVal.tagged_iff, h6d]
            refine ⟨hLoLe, by rw [hhp6], h6m0, by rw [h6m1, h5.regNe scratch sc_ne_add, hTag], hTagFit, ?_⟩
            rw [h6m2, h5.regNe (scratch + 1) add_ne_add]
            exact pres_repr_hp hVC hPr06 (by rw [hhp6]; exact Nat.le_add_right _ 3)
              (hHpFpLo.elim (fun h => Or.inl (Nat.le_trans (Nat.le_add_right _ 3) h)) Or.inr))
        (fun hne => by rw [h5ok, h5.regSelf] at hne; exact absurd rfl hne))
        (by simp only [h5ok, h5.regSelf, ↓reduceIte]; decide) (by simp only [h5ok, h5.regSelf, ↓reduceIte]; decide) (fun _ h => h)

private theorem exec_decSum {w fba csc : Nat} {prog : VMProg} {rt : WireRTIds}
    (hRT : WireRTLoaded w prog rt) (hw : 64 ≤ w) (a b : WireSchema)
    (hA : DecExecSpec w fba csc prog rt a) (hB : DecExecSpec w fba csc prog rt b) :
    DecExecSpec w fba csc prog rt (.sum a b) := by
      intro fnId basePC bufReg posReg endReg okReg dstReg scratch maxR buf pos0 nWords allBits st0 hC hFn hPC hSFit hb hp he hok hd hbp hbo hbd hpo hpd hep heo hed hod hMax hFr hCS hHp1 hHpFit hHpFp hHpBuf hBufFit hDisj hRb hRp hRe hPosLe hAllLen hEndFit hFits hSlice
      dsimp only [decScratchRegs, decStepBase, decStepPerBit, decHeapBase, decHeapPerBit] at hMax hHpFit hHpFp hHpBuf ⊢
      dsimp only [SchemaFitsW, WireSchema.fitsW] at hSFit
      set rem := decRemUsed w (.sum a b) (allBits.drop pos0)
      refine exec_weaken (s_seq (maxR := maxR) (k1 := 24) (h1 := 0)
        (k2 := 14 + max (decStepBase a) (decStepBase b) + max (decStepPerBit a) (decStepPerBit b) * rem)
        (h2 := 3 + max (decHeapBase a) (decHeapBase b) + max (decHeapPerBit a) (decHeapPerBit b) * rem)
        hC hFr (cs_le hCS)
        (fun hCR => exec_call_readBit (buf := buf) (pos := pos0) (nWords := nWords) (allBits := allBits)
          hRT.readBit hw hCR hFn hPC hFr (sc_max_shift_le hMax) hCS (lt_add hb) (lt_add hp) (lt_add he) (lt_add hok) sc_lt_add
          (r_ne_sc hok) hpo.symm (sc_ne_r hp) hBufFit hDisj hRb hRp hRe hPosLe hAllLen hEndFit hFits hSlice)
        fun s1 hS1 hFn1 hPC1 hfp1 hcs1 _ _ _ _ _ hFr1 hCS1 hC1 => ?_)
        add_l2 add0_l (fun _ h => h)
      rcases hS1 with ⟨hhp1, hBk1, hPr1, hRg1, hRes1⟩
      refine exec_weaken (s_const (maxR := maxR)
        (k2 := 13 + max (decStepBase a) (decStepBase b) + max (decStepPerBit a) (decStepPerBit b) * rem)
        (h2 := 3 + max (decHeapBase a) (decHeapBase b) + max (decHeapPerBit a) (decHeapPerBit b) * rem)
        hC1 hFn1 hPC1 hFr1 hCS1 (sc_lt hMax) (fit15 hw 1) fun s2 h2 hFr2 hCS2 hC2 => ?_) add1_l2 (Nat.le_refl _) (fun _ h => h)
      have hfp2 : s2.fp = st0.fp := h2.fp.trans hfp1
      have hhp2 : s2.hp = st0.hp := h2.hp.trans hhp1
      have hcs2 : s2.callStack = st0.callStack := h2.cs.trans hcs1
      have hbk2 : s2.bank0 = st0.bank0 := h2.bank0.trans hBk1
      have hPr02 : PresOutside2 st0.mem s2.mem st0.fp (st0.fp + maxR) 0 0 :=
        presOutside2_trans hPr1 (by rw [← hfp1]; exact h2.pres (maxR := maxR) (sc_lt hMax))
      have hs2_lt : ∀ r < scratch, r ≠ posReg → r ≠ okReg → s2.reg r = st0.reg r := fun r hr hrp hro =>
        (h2.regNe r (r_ne_add hr)).trans (hRg1 r (lt_add hr) hro (r_ne_sc hr) hrp)
      by_cases hlt : pos0 < allBits.length
      · simp only [hlt, ↓reduceDIte] at hRes1; rcases hRes1 with ⟨h1ok, h1b, h1p⟩
        have h2ok : s2.reg okReg = 1 := (h2.regNe okReg (r_ne_add hok)).trans h1ok
        have h2b : s2.reg scratch = if allBits[pos0]'hlt then 1 else 0 := (h2.regNe scratch sc_ne_add).trans h1b
        have h2p : s2.reg posReg = pos0 + 1 := (h2.regNe posReg (r_ne_add hp)).trans h1p
        refine exec_weaken (exec_iteEq
          (kT := 12 + max (decStepBase a) (decStepBase b) + max (decStepPerBit a) (decStepPerBit b) * rem)
          (hT := 3 + max (decHeapBase a) (decHeapBase b) + max (decHeapPerBit a) (decHeapPerBit b) * rem) (kE := 0) (hE := 0)
          hC2 h2.fn h2.pc (fit_fp hFr2) hCS2 (fit_reg hFr2 (r_le hMax hok)) (fit_reg hFr2 (sc_le hMax))
          (fun _ => by
            refine exec_weaken (s_const (maxR := maxR)
              (k2 := 11 + max (decStepBase a) (decStepBase b) + max (decStepPerBit a) (decStepPerBit b) * rem)
              (h2 := 3 + max (decHeapBase a) (decHeapBase b) + max (decHeapPerBit a) (decHeapPerBit b) * rem)
              (CodeAt_iteEq_then hC2) h2.fn rfl hFr2 hCS2 (sc_lt hMax) (fit15 hw 0) fun s3 h3 hFr3 hCS3 hC3 => ?_) add1_l2 (Nat.le_refl _) (fun _ h => h)
            have hfp3 : s3.fp = st0.fp := h3.fp.trans hfp2
            have hhp3 : s3.hp = st0.hp := h3.hp.trans hhp2
            have hcs3 : s3.callStack = st0.callStack := h3.cs.trans hcs2
            have hbk3 : s3.bank0 = st0.bank0 := h3.bank0.trans hbk2
            have hPr03 : PresOutside2 st0.mem s3.mem st0.fp (st0.fp + maxR) 0 0 :=
              presOutside2_trans hPr02 (by rw [← hfp2]; exact h3.pres (maxR := maxR) (sc_lt hMax))
            have h3b : s3.reg scratch = if allBits[pos0]'hlt then 1 else 0 := (h3.regNe scratch sc_ne_add).trans h2b
            have hBufEq3 : ∀ j < nWords, s3.mem (buf + j) = st0.mem (buf + j) := fun j hj => pres_buf_frame hPr03 (Nat.le_refl _) hDisj hj
            set chosen : WireSchema := if allBits[pos0]'hlt then b else a
            have hChRem : decRemUsed w chosen (allBits.drop (pos0 + 1)) + 1 = rem := by
              dsimp only [chosen, rem]; rw [drop_eq_cons_at hlt]
              cases hBit : allBits[pos0]'hlt with
              | false => simp only [Bool.false_eq_true, ↓reduceIte]; rw [decRemUsed_sum_false, Nat.add_comm]
              | true => simp only [↓reduceIte]; rw [decRemUsed_sum_true, Nat.add_comm]
            have hChRemLe : decRemUsed w chosen (allBits.drop (pos0 + 1)) ≤ rem := by
              rw [← hChRem]; exact Nat.le_succ _
            have hChH : decHeapBase chosen + decHeapPerBit chosen * decRemUsed w chosen (allBits.drop (pos0 + 1)) ≤
                max (decHeapBase a) (decHeapBase b) + max (decHeapPerBit a) (decHeapPerBit b) * rem := by
              cases hBit : allBits[pos0]'hlt with
              | false =>
                  have hR : decRemUsed w a (allBits.drop (pos0 + 1)) ≤ rem := by
                    simpa only [chosen, hBit, Bool.false_eq_true, ↓reduceIte] using hChRemLe
                  simp only [chosen, hBit, Bool.false_eq_true, ↓reduceIte]
                  exact Nat.add_le_add (Nat.le_max_left _ _) (Nat.le_trans (Nat.mul_le_mul_right _ (Nat.le_max_left _ _)) (Nat.mul_le_mul_left _ hR))
              | true =>
                  have hR : decRemUsed w b (allBits.drop (pos0 + 1)) ≤ rem := by
                    simpa only [chosen, hBit, ↓reduceIte] using hChRemLe
                  simp only [chosen, hBit, ↓reduceIte]
                  exact Nat.add_le_add (Nat.le_max_right _ _) (Nat.le_trans (Nat.mul_le_mul_right _ (Nat.le_max_right _ _)) (Nat.mul_le_mul_left _ hR))
            have hChS : decStepBase chosen + decStepPerBit chosen * decRemUsed w chosen (allBits.drop (pos0 + 1)) ≤
                max (decStepBase a) (decStepBase b) + max (decStepPerBit a) (decStepPerBit b) * rem := by
              cases hBit : allBits[pos0]'hlt with
              | false =>
                  have hR : decRemUsed w a (allBits.drop (pos0 + 1)) ≤ rem := by
                    simpa only [chosen, hBit, Bool.false_eq_true, ↓reduceIte] using hChRemLe
                  simp only [chosen, hBit, Bool.false_eq_true, ↓reduceIte]
                  exact Nat.add_le_add (Nat.le_max_left _ _) (Nat.le_trans (Nat.mul_le_mul_right _ (Nat.le_max_left _ _)) (Nat.mul_le_mul_left _ hR))
              | true =>
                  have hR : decRemUsed w b (allBits.drop (pos0 + 1)) ≤ rem := by
                    simpa only [chosen, hBit, ↓reduceIte] using hChRemLe
                  simp only [chosen, hBit, ↓reduceIte]
                  exact Nat.add_le_add (Nat.le_max_right _ _) (Nat.le_trans (Nat.mul_le_mul_right _ (Nat.le_max_right _ _)) (Nat.mul_le_mul_left _ hR))
            dsimp only [chosen] at hChH hChS
            have hChHLe : st0.hp + decHeapBase (if allBits[pos0]'hlt then b else a) + decHeapPerBit (if allBits[pos0]'hlt then b else a) * decRemUsed w (if allBits[pos0]'hlt then b else a) (allBits.drop (pos0 + 1)) ≤
                st0.hp + (3 + max (decHeapBase a) (decHeapBase b)) + max (decHeapPerBit a) (decHeapPerBit b) * rem := by
              rw [Nat.add_assoc st0.hp, Nat.add_assoc st0.hp, Nat.add_assoc 3]
              exact Nat.add_le_add_left (Nat.le_trans hChH (Nat.le_add_left _ 3)) st0.hp
            refine exec_weaken (s_seq (maxR := maxR)
              (k1 := 2 + decStepBase (if allBits[pos0]'hlt then b else a) + decStepPerBit (if allBits[pos0]'hlt then b else a) * decRemUsed w (if allBits[pos0]'hlt then b else a) (allBits.drop (pos0 + 1)))
              (h1 := decHeapBase (if allBits[pos0]'hlt then b else a) + decHeapPerBit (if allBits[pos0]'hlt then b else a) * decRemUsed w (if allBits[pos0]'hlt then b else a) (allBits.drop (pos0 + 1)))
              (k2 := 8) (h2 := 3) hC3 hFr3 hCS3
              (fun hCI => exec_decSumBranch a b (allBits[pos0]'hlt) hA hB hCI h3.fn h3.pc hSFit.1 hSFit.2
                hb hp he hok hbp hbo hpo hep heo hMax hFr3 (by rw [hcs3]; exact hCS) (by rw [hhp3]; exact hHp1)
                (by rw [hhp3]; exact fit_fba_le hChHLe hHpFit)
                (by rw [hfp3, hhp3]; exact hHpFp.elim (fun h => Or.inl (Nat.le_trans hChHLe h)) Or.inr)
                (by rw [hhp3]; exact hHpBuf.elim (fun h => Or.inl (Nat.le_trans hChHLe h)) Or.inr)
                hBufFit (by rw [hfp3]; exact hDisj) h3b h3.regSelf
                ((h3.regNe bufReg (r_ne_add hb)).trans ((hs2_lt bufReg hb hbp hbo).trans hRb))
                ((h3.regNe posReg (r_ne_add hp)).trans h2p)
                ((h3.regNe endReg (r_ne_add he)).trans ((hs2_lt endReg he hep heo).trans hRe))
                hlt hAllLen hEndFit (fun j hj => by rw [hBufEq3 j hj]; exact hFits j hj)
                (bufSliceEq_agree hSlice fun k hk => hBufEq3 _ (div_lt_nw0 hk hAllLen)))
              fun s4 hS4 hFn4 hPC4 hfp4 _ _ _ _ _ _ hFr4 hCS4 hC4 => ?_)
              (by rw [Nat.add_right_comm, Nat.add_right_comm 2, Nat.add_assoc _ (decStepBase _), Nat.add_assoc 11]; exact Nat.add_le_add (by decide : 2 + 8 ≤ 11) hChS)
              (by rw [Nat.add_comm _ 3, Nat.add_assoc 3]; exact Nat.add_le_add_left hChH 3) (fun _ h => h)
            rcases hS4 with ⟨hhp4a, hhp4b, hBk4, hPr4, hRg4, hRes4⟩
            rw [hhp3] at hhp4a hhp4b hPr4 hRes4
            have hfp4' : s4.fp = st0.fp := hfp4.trans hfp3
            have h4p3Le : s4.hp + 3 ≤ st0.hp + (3 + max (decHeapBase a) (decHeapBase b)) + max (decHeapPerBit a) (decHeapPerBit b) * rem :=
              dec_hp_add3_le hhp4a (Nat.le_trans hhp4b hChH) (Nat.le_refl 3) (Nat.le_refl _) (Nat.le_refl _)
            have hDecEq : decodeW w (.sum a b) (allBits.drop pos0) =
                (decodeW w (if allBits[pos0]'hlt then b else a) (allBits.drop (pos0 + 1))).map fun (v, r) => (.tagged (if allBits[pos0]'hlt then 1 else 0) v, r) := by
              rw [drop_eq_cons_at hlt]; cases allBits[pos0]'hlt <;> rfl
            refine exec_weaken (exec_decSumWrap (lo0 := st0.hp) (tagVal := if allBits[pos0]'hlt then 1 else 0)
              (allLen := allBits.length) (decRes := decodeW w (if allBits[pos0]'hlt then b else a) (allBits.drop (pos0 + 1)))
              hw hC4 hFn4 hPC4 hp hok hd hpo hpd hod (sc_max_m hMax) hFr4 hCS4
              (fit_fba_le h4p3Le hHpFit)
              (by rw [hfp4']; exact disj_shift_g hHpFp hhp4a h4p3Le)
              ((hRg4 scratch sc_lt_add (sc_ne_r hp) (sc_ne_r hok) sc_ne_add).trans h3b)
              (by split_ifs <;> exact fit15 hw _)
              hhp4a (by rw [hfp4']; exact hHpFp.elim (fun h => Or.inl (Nat.le_trans h4p3Le h)) Or.inr)
              (by cases hDC : decodeW w (if allBits[pos0]'hlt then b else a) (allBits.drop (pos0 + 1)) with
                  | none => rw [hDC] at hRes4; exact hRes4
                  | some p => rw [hDC] at hRes4; exact hRes4))
              (Nat.le_refl _) (Nat.le_refl _) fun s6 h_pat_ => by
                rcases h_pat_ with ⟨hhp6a, hhp6b, hBk6, hPr6, hRg6, hRes6⟩
                exact ⟨Nat.le_trans hhp4a hhp6a,
                 by have := dec_hp_step_le hhp4a hhp6a (Nat.le_trans hhp4b hChH) hhp6b
                    rw [Nat.add_comm _ 3, ← Nat.add_assoc] at this; exact this,
                 hBk6.trans (hBk4.trans hbk3),
                 presOutside2_trans (presOutside2_empty_right hPr03)
                   (pres2_join_hp hPr4 hPr6 hfp3 hfp4' rfl rfl hhp4a hhp6a),
                 fun r hr hrp hro hrd => (hRg6 r hr hrp hro hrd).trans ((hRg4 r (lt_add hr) hrp hro (r_ne_add hr)).trans ((h3.regNe r (r_ne_add hr)).trans (hs2_lt r hr hrp hro))),
                 by rw [hDecEq]; exact hRes6⟩)
          (fun hne => by rw [h2ok, h2.regSelf] at hne; exact absurd rfl hne))
          (by simp only [h2ok, h2.regSelf, ↓reduceIte]; exact add1_l2)
          (by simp only [h2ok, h2.regSelf, ↓reduceIte]; exact Nat.le_refl _) (fun _ h => h)
      · simp only [hlt, ↓reduceDIte] at hRes1; rcases hRes1 with ⟨h1ok, _, _⟩
        have h2ok : s2.reg okReg = 0 := (h2.regNe okReg (r_ne_add hok)).trans h1ok
        refine exec_weaken (exec_iteEq (kT := 0) (hT := 0) (kE := 0) (hE := 0)
          hC2 h2.fn h2.pc (fit_fp hFr2) hCS2 (fit_reg hFr2 (r_le hMax hok)) (fit_reg hFr2 (sc_le hMax))
          (fun heq => by rw [h2ok, h2.regSelf] at heq; exact absurd heq (by decide))
          (fun _ => exec_skip h2.fn rfl (by
            refine DecPost.of_mk_pc ?_
            refine ⟨by rw [hhp2], by rw [hhp2]; simp, hbk2, presOutside2_empty_right hPr02,
              fun r hr hrp hro _ => hs2_lt r hr hrp hro, ?_⟩
            rw [List.drop_eq_nil_of_le (Nat.not_lt.mp hlt)]; exact h2ok)))
          (by simp only [h2ok, h2.regSelf, (by decide : (0 : Nat) ≠ 1), ↓reduceIte]; exact le_const_add2)
          (by simp only [h2ok, h2.regSelf, (by decide : (0 : Nat) ≠ 1), ↓reduceIte]; exact Nat.zero_le _) (fun _ h => h)
private theorem exec_decPairSecond {w fba csc : Nat} {prog : VMProg} {rt : WireRTIds}
    {fnId basePC bufReg posReg endReg okReg dstReg scratch maxR buf nWords lo0 : Nat}
    {allBits r1 : List Bool} {va : FVal} {st0 : VMState} (hw : 64 ≤ w) (b : WireSchema)
    (hB : DecExecSpec w fba csc prog rt b)
    (hC : CodeAt prog fnId basePC (compileStmt basePC
      (compileDecSchema rt b bufReg posReg endReg okReg (scratch + 1) (scratch + 2) ;;
       .const (scratch + 2) 1 ;;
       .iteEq okReg (scratch + 2) (alloc4Stmt dstReg (scratch + 2) 4 2 scratch (scratch + 1)) .skip)))
    (hFn : st0.curFn = fnId) (hPC : st0.pc = basePC) (hSb : SchemaFitsW w b)
    (hb : bufReg < scratch) (hp : posReg < scratch) (he : endReg < scratch) (hok : okReg < scratch) (hd : dstReg < scratch)
    (hbp : bufReg ≠ posReg) (hbo : bufReg ≠ okReg) (_hbd : bufReg ≠ dstReg)
    (hpo : posReg ≠ okReg) (hpd : posReg ≠ dstReg) (hep : endReg ≠ posReg) (heo : endReg ≠ okReg) (_hed : endReg ≠ dstReg)
    (hod : okReg ≠ dstReg)
    (hMax : scratch + 2 + decScratchRegs b + rtMaxRegs ≤ maxR) (hFr : Fits w (fba + st0.fp + maxR))
    (hCS : 3 * (st0.callStack.length + 1) ≤ csc) (hLo1 : 1 ≤ lo0) (hLoHp : lo0 ≤ st0.hp)
    (hHpFit : Fits w (fba + (st0.hp + decHeapBase b + decHeapPerBit b * decRemUsed w b r1 + 4)))
    (hHpFp : st0.hp + decHeapBase b + decHeapPerBit b * decRemUsed w b r1 + 4 ≤ st0.fp ∨ st0.fp + maxR ≤ lo0)
    (hHpBuf : st0.hp + decHeapBase b + decHeapPerBit b * decRemUsed w b r1 + 4 ≤ buf ∨ buf + nWords ≤ lo0)
    (hBufFit : Fits w (fba + (buf + nWords))) (hDisj : buf + nWords ≤ st0.fp ∨ st0.fp + maxR ≤ buf)
    (hRb : st0.reg bufReg = buf) (hRp : st0.reg posReg = allBits.length - r1.length) (hRe : st0.reg endReg = allBits.length)
    (hR1Drop : r1 = allBits.drop (allBits.length - r1.length))
    (hAllLen : allBits.length ≤ nWords * w) (hEndFit : Fits w allBits.length)
    (hFits : BufFits w st0.mem buf nWords) (hSlice : BufSliceEq w st0.mem buf 0 allBits)
    (hVA : ReprFVal w st0.mem lo0 st0.hp (st0.reg scratch) va) :
    ExecAt w fba csc prog fnId basePC
      (compileDecSchema rt b bufReg posReg endReg okReg (scratch + 1) (scratch + 2) ;;
       .const (scratch + 2) 1 ;;
       .iteEq okReg (scratch + 2) (alloc4Stmt dstReg (scratch + 2) 4 2 scratch (scratch + 1)) .skip) st0
      (10 + decStepBase b + decStepPerBit b * decRemUsed w b r1)
      (4 + decHeapBase b + decHeapPerBit b * decRemUsed w b r1)
      (fun st1 => st0.hp ≤ st1.hp ∧
        st1.hp - st0.hp ≤ 4 + decHeapBase b + decHeapPerBit b * decRemUsed w b r1 ∧
        st1.bank0 = st0.bank0 ∧
        PresOutside2 st0.mem st1.mem st0.fp (st0.fp + maxR) st0.hp st1.hp ∧
        (∀ r < scratch, r ≠ posReg → r ≠ okReg → r ≠ dstReg → st1.reg r = st0.reg r) ∧
        match decodeW w b r1 with
        | some (vb, r2) => st1.reg okReg = 1 ∧ st1.reg posReg = allBits.length - r2.length ∧
            ReprFVal w st1.mem lo0 st1.hp (st1.reg dstReg) (.tuple [va, vb])
        | none => st1.reg okReg = 0) := by
  have hCS0 : 3 * st0.callStack.length ≤ csc := cs_le hCS
  have hMax' : scratch + (2 + decScratchRegs b) + rtMaxRegs ≤ maxR := by rw [← Nat.add_assoc]; exact hMax
  have hDropB : allBits.drop (allBits.length - r1.length) = r1 := hR1Drop.symm
  refine exec_weaken (s_seq (maxR := maxR)
    (k1 := decStepBase b + decStepPerBit b * decRemUsed w b (allBits.drop (allBits.length - r1.length)))
    (h1 := decHeapBase b + decHeapPerBit b * decRemUsed w b (allBits.drop (allBits.length - r1.length)))
    (k2 := 10) (h2 := 4) hC hFr hCS0
    (fun hCB => hB hCB hFn hPC hSb
      (lt_add hb) (lt_add hp) (lt_add he) (lt_add hok) add_lt_add hbp hbo (r_ne_add hb) hpo (r_ne_add hp) hep heo (r_ne_add he) (r_ne_add hok)
      hMax hFr hCS (Nat.le_trans hLo1 hLoHp)
      (by rw [hDropB]; exact fit_fba_le (Nat.le_add_right _ 4) hHpFit)
      (by rw [hDropB]; exact hHpFp.elim (fun h => Or.inl (Nat.le_trans (Nat.le_add_right _ 4) h)) (fun h => Or.inr (Nat.le_trans h hLoHp)))
      (by rw [hDropB]; exact hHpBuf.elim (fun h => Or.inl (Nat.le_trans (Nat.le_add_right _ 4) h)) (fun h => Or.inr (Nat.le_trans h hLoHp)))
      hBufFit hDisj hRb hRp hRe (Nat.sub_le _ _) hAllLen hEndFit hFits hSlice)
    fun s3 hS3 hFn3 hPC3 hfp3 _ _ _ _ _ _ hFr3 hCS3 hC3 => ?_)
    (by rw [hDropB, Nat.add_comm _ 10, ← Nat.add_assoc])
    (by rw [hDropB, Nat.add_comm _ 4, ← Nat.add_assoc]) (fun _ h => h)
  rcases hS3 with ⟨hhp3a, hhp3b, hBk3, hPr3, hRg3, hRes3⟩
  rw [hDropB] at hhp3b hRes3
  refine exec_weaken (s_const (maxR := maxR) (k2 := 9) (h2 := 4) hC3 hFn3 hPC3 hFr3 hCS3 (sc_lt hMax') (fit15 hw 1)
    fun s4 h4 hFr4 hCS4 hC4 => ?_) (Nat.le_refl _) (Nat.le_refl _) (fun _ h => h)
  have hfp4 : s4.fp = st0.fp := h4.fp.trans hfp3
  have hhp4 : s4.hp = s3.hp := h4.hp
  have hPr04 : PresOutside2 st0.mem s4.mem st0.fp (st0.fp + maxR) st0.hp s4.hp :=
    presOutside2_trans (by rw [hhp4]; exact hPr3) (presOutside2_empty_right (by rw [← hfp3]; exact h4.pres (maxR := maxR) (sc_lt hMax')))
  cases hDb : decodeW w b r1 with
  | none =>
      rw [hDb] at hRes3
      have h4ok : s4.reg okReg = 0 := (h4.regNe okReg (r_ne_add hok)).trans hRes3
      refine exec_weaken (exec_iteEq (kT := 0) (hT := 0) (kE := 0) (hE := 0)
        hC4 h4.fn h4.pc (fit_fp hFr4) hCS4 (fit_reg hFr4 (r_le hMax' hok)) (fit_reg hFr4 (sc_le hMax'))
        (fun heq => by rw [h4ok, h4.regSelf] at heq; exact absurd heq (by decide))
        (fun _ => exec_skip h4.fn rfl (by
          dsimp only; simp only [reg_mk_pc]
          exact ⟨by rw [hhp4]; exact hhp3a,
            by rw [hhp4]; exact Nat.le_trans hhp3b (Nat.add_le_add_right (Nat.le_add_left _ 4) _),
            h4.bank0.trans hBk3, hPr04,
            fun r hr hrp hro _ => (h4.regNe r (r_ne_add hr)).trans (hRg3 r (lt_add hr) hrp hro (r_ne_add hr)), h4ok⟩)))
        (by simp only [h4ok, h4.regSelf, (by decide : (0 : Nat) ≠ 1), ↓reduceIte]; decide)
        (by simp only [h4ok, h4.regSelf, (by decide : (0 : Nat) ≠ 1), ↓reduceIte]; decide) (fun _ h => h)
  | some pB =>
      obtain ⟨vb, r2⟩ := pB; rw [hDb] at hRes3; rcases hRes3 with ⟨h3ok, h3p, hVB⟩
      have h4ok : s4.reg okReg = 1 := (h4.regNe okReg (r_ne_add hok)).trans h3ok
      have h3p4Le : s3.hp + 4 ≤ st0.hp + decHeapBase b + decHeapPerBit b * decRemUsed w b r1 + 4 :=
        Nat.add_le_add_right (by rw [Nat.add_assoc]; exact hp_add_le_of_sub hhp3a hhp3b) 4
      refine exec_weaken (exec_iteEq (kT := 8) (hT := 4) (kE := 0) (hE := 0)
        hC4 h4.fn h4.pc (fit_fp hFr4) hCS4 (fit_reg hFr4 (r_le hMax' hok)) (fit_reg hFr4 (sc_le hMax'))
        (fun _ => exec_weaken (exec_alloc4 (maxR := maxR) (CodeAt_iteEq_then hC4) h4.fn rfl hw hCS4 hFr4
          (r_lt hMax' hd) (sc_lt hMax') (sc_lt0 hMax') (sc_lt hMax') (r_ne_add hd) (sc_ne_r hd) sc_ne_add (add_ne_r hd) add_ne_add (fit15 hw 4) (fit15 hw 2)
          (by dsimp only; rw [hhp4]; exact fit_fba_le h3p4Le hHpFit)
          (by dsimp only; rw [hfp4, hhp4]; exact hHpFp.elim (fun h => Or.inl (Nat.le_trans h3p4Le h)) (fun h => Or.inr (Nat.le_trans h (Nat.le_trans hLoHp hhp3a)))))
          (Nat.le_refl _) (Nat.le_refl _) fun s5 h_pat_ => by
            rcases h_pat_ with ⟨hhp5, hBk5, hPr5, hRg5, h5d, h5m0, h5m1, h5m2, h5m3⟩
            dsimp only at hhp5 hPr5 hRg5 h5d h5m0 h5m1 h5m2 h5m3; simp only [reg_mk_pc] at hRg5 h5m2 h5m3
            rw [hhp4] at hhp5 hPr5 h5d h5m0 h5m1 h5m2 h5m3
            have hPr35 : PresOutside2 s3.mem s5.mem st0.fp (st0.fp + maxR) s3.hp s5.hp :=
              presOutside2_trans (presOutside2_empty_right (by rw [← hfp3]; exact h4.pres (maxR := maxR) (sc_lt hMax')))
                (by rw [hhp5, ← hfp4]; exact hPr5)
            have hPr05 : PresOutside2 st0.mem s5.mem st0.fp (st0.fp + maxR) st0.hp s5.hp :=
              pres2_join_hp hPr04 hPr5 rfl hfp4 hhp4.symm hhp5.symm (by rw [hhp4]; exact hhp3a) (by rw [hhp4, hhp5]; exact Nat.le_add_right _ 4)
            refine ⟨Nat.le_trans hhp3a (by rw [hhp5]; exact Nat.le_add_right _ 4),
              dec_hp_sub3_le hhp3a hhp5 hhp3b (Nat.le_refl 4) (Nat.le_refl _) (Nat.le_refl _),
              hBk5.trans (h4.bank0.trans hBk3), hPr05,
              fun r hr hrp hro hrd => (hRg5 r (r_lt hMax' hr) hrd (r_ne_add hr)).trans ((h4.regNe r (r_ne_add hr)).trans (hRg3 r (lt_add hr) hrp hro (r_ne_add hr))),
              (hRg5 okReg (r_lt hMax' hok) hod (r_ne_add hok)).trans h4ok,
              (hRg5 posReg (r_lt hMax' hp) hpd (r_ne_add hp)).trans ((h4.regNe posReg (r_ne_add hp)).trans h3p), ?_⟩
            rw [ReprFVal.tuple_iff, h5d]
            refine ⟨Nat.le_trans hLoHp hhp3a, by rw [hhp5]; exact Nat.le_refl _, h5m0, h5m1, fit15 hw 2, fun i hi => ?_⟩
            cases i with
            | zero =>
                simp only [Nat.add_zero, List.getElem_cons_zero]
                rw [h5m2, h4.regNe scratch sc_ne_add, hRg3 scratch sc_lt_add (sc_ne_r hp) (sc_ne_r hok) sc_ne_add]
                exact pres_repr_hp hVA hPr05 (Nat.le_trans hhp3a (by rw [hhp5]; exact Nat.le_add_right _ 4))
                  (hHpFp.elim (fun h => Or.inl (Nat.le_trans (Nat.le_trans hhp3a (Nat.le_trans (Nat.le_add_right _ 4) h3p4Le)) h)) Or.inr)
            | succ i' =>
                cases i' with
                | zero =>
                    simp only [List.getElem_cons_succ, List.getElem_cons_zero]
                    rw [show s3.hp + 2 + 1 = s3.hp + 3 from Nat.add_assoc s3.hp 2 1, h5m3, h4.regNe (scratch + 1) add_ne_add]
                    exact (pres_repr_hp hVB hPr35 (by rw [hhp5]; exact Nat.le_add_right _ 4)
                      (hHpFp.elim (fun h => Or.inl (Nat.le_trans (Nat.le_trans (Nat.le_add_right _ 4) h3p4Le) h)) (fun h => Or.inr (Nat.le_trans h hLoHp)))).mono_lo hLoHp
                | succ _ => simp at hi)
        (fun hne => by rw [h4ok, h4.regSelf] at hne; exact absurd rfl hne))
        (by simp only [h4ok, h4.regSelf, ↓reduceIte]; decide) (by simp only [h4ok, h4.regSelf, ↓reduceIte]; decide) (fun _ h => h)

private theorem exec_decPair {w fba csc : Nat} {prog : VMProg} {rt : WireRTIds}
    (hw : 64 ≤ w) (a b : WireSchema)
    (hA : DecExecSpec w fba csc prog rt a) (hB : DecExecSpec w fba csc prog rt b) :
    DecExecSpec w fba csc prog rt (.pair a b) := by
      intro fnId basePC bufReg posReg endReg okReg dstReg scratch maxR buf pos0 nWords allBits st0 hC hFn hPC hSFit hb hp he hok hd hbp hbo hbd hpo hpd hep heo hed hod hMax hFr hCS hHp1 hHpFit hHpFp hHpBuf hBufFit hDisj hRb hRp hRe hPosLe hAllLen hEndFit hFits hSlice
      dsimp only [decScratchRegs, decStepBase, decStepPerBit, decHeapBase, decHeapPerBit] at hMax hHpFit hHpFp hHpBuf ⊢
      dsimp only [SchemaFitsW, WireSchema.fitsW] at hSFit
      set remA := decRemUsed w a (allBits.drop pos0)
      set remAB := decRemUsed w (.pair a b) (allBits.drop pos0)
      have hRemALe : remA ≤ remAB := by
        dsimp only [remA, remAB]; cases ha : decodeW w a (allBits.drop pos0) with
        | none => rw [decRemUsed_pair_none ha]
        | some p1 => rw [← decRemUsed_pair_some ha]; exact Nat.le_add_right _ _
      have hMA_H : decHeapPerBit a * remA ≤ max (decHeapPerBit a) (decHeapPerBit b) * remA :=
        Nat.mul_le_mul_right remA (Nat.le_max_left _ _)
      have hMA_S : decStepPerBit a * remA ≤ max (decStepPerBit a) (decStepPerBit b) * remA :=
        Nat.mul_le_mul_right remA (Nat.le_max_left _ _)
      have hHA : decHeapBase a + decHeapPerBit a * remA ≤
          4 + decHeapBase a + decHeapBase b + max (decHeapPerBit a) (decHeapPerBit b) * remAB := by
        have hM := Nat.le_trans hMA_H (Nat.mul_le_mul_left _ hRemALe)
        exact Nat.add_le_add (Nat.le_trans (Nat.le_add_left _ 4) (Nat.le_add_right _ _)) hM
      have hHALe : st0.hp + decHeapBase a + decHeapPerBit a * remA ≤
          st0.hp + (4 + decHeapBase a + decHeapBase b) + max (decHeapPerBit a) (decHeapPerBit b) * remAB := by
        rw [Nat.add_assoc st0.hp, Nat.add_assoc st0.hp]; exact Nat.add_le_add_left hHA st0.hp
      refine exec_weaken (s_seq (maxR := maxR) (k1 := decStepBase a + decStepPerBit a * remA) (h1 := decHeapBase a + decHeapPerBit a * remA)
        (k2 := 12 + decStepBase b + max (decStepPerBit a) (decStepPerBit b) * (remAB - remA))
        (h2 := 4 + decHeapBase b + max (decHeapPerBit a) (decHeapPerBit b) * (remAB - remA))
        hC hFr (cs_le hCS)
        (fun hCA => hA hCA hFn hPC hSFit.1
          (lt_add hb) (lt_add hp) (lt_add he) (lt_add hok) sc_lt_add hbp hbo (r_ne_sc hb) hpo (r_ne_sc hp) hep heo (r_ne_sc he) (r_ne_sc hok)
          (sc_max_add_le hMax (Nat.add_le_add (by decide : 2 ≤ 3) (Nat.le_max_left _ _)))
          hFr hCS hHp1 (fit_fba_le hHALe hHpFit)
          (hHpFp.elim (fun h => Or.inl (Nat.le_trans hHALe h)) Or.inr)
          (hHpBuf.elim (fun h => Or.inl (Nat.le_trans hHALe h)) Or.inr)
          hBufFit hDisj hRb hRp hRe hPosLe hAllLen hEndFit hFits hSlice)
        fun s1 hS1 hFn1 hPC1 hfp1 hcs1 _ _ _ _ _ hFr1 hCS1 hC1 => ?_)
        (pair_split_le hMA_S hRemALe 12)
        (pair_split_le hMA_H hRemALe 4) (fun _ h => h)
      rcases hS1 with ⟨hhp1a, hhp1b, hBk1, hPr1, hRg1, hRes1⟩
      refine exec_weaken (s_const (maxR := maxR)
        (k2 := 11 + decStepBase b + max (decStepPerBit a) (decStepPerBit b) * (remAB - remA))
        (h2 := 4 + decHeapBase b + max (decHeapPerBit a) (decHeapPerBit b) * (remAB - remA))
        hC1 hFn1 hPC1 hFr1 hCS1 (sc_lt hMax) (fit15 hw 1) fun s2 h2 hFr2 hCS2 hC2 => ?_) add1_l2 (Nat.le_refl _) (fun _ h => h)
      have hfp2 : s2.fp = st0.fp := h2.fp.trans hfp1
      have hhp2 : s2.hp = s1.hp := h2.hp
      have hcs2 : s2.callStack = st0.callStack := h2.cs.trans hcs1
      have hbk2 : s2.bank0 = st0.bank0 := h2.bank0.trans hBk1
      have hPr02 : PresOutside2 st0.mem s2.mem st0.fp (st0.fp + maxR) st0.hp s2.hp :=
        presOutside2_trans (by rw [hhp2]; exact hPr1) (presOutside2_empty_right (by rw [← hfp1]; exact h2.pres (maxR := maxR) (sc_lt hMax)))
      cases hDa : decodeW w a (allBits.drop pos0) with
      | none =>
          rw [hDa] at hRes1
          have h2ok : s2.reg okReg = 0 := (h2.regNe okReg (r_ne_add hok)).trans hRes1
          refine exec_weaken (exec_iteEq (kT := 0) (hT := 0) (kE := 0) (hE := 0)
            hC2 h2.fn h2.pc (fit_fp hFr2) hCS2 (fit_reg hFr2 (r_le hMax hok)) (fit_reg hFr2 (sc_le hMax))
            (fun heq => by rw [h2ok, h2.regSelf] at heq; exact absurd heq (by decide))
            (fun _ => exec_skip h2.fn rfl (by
              refine DecPost.of_mk_pc ?_
              refine ⟨by rw [hhp2]; exact hhp1a, by rw [hhp2]; exact Nat.le_trans hhp1b hHA, hbk2, hPr02,
                fun r hr hrp hro _ => (h2.regNe r (r_ne_add hr)).trans (hRg1 r (lt_add hr) hrp hro (r_ne_sc hr)), ?_⟩
              simp only [decodeW, decodeCore]; rw [show decodeCore (some w) a (allBits.drop pos0) = none from hDa]; exact h2ok)))
            (by simp only [h2ok, h2.regSelf, (by decide : (0 : Nat) ≠ 1), ↓reduceIte]; exact le_const_add2)
            (by simp only [h2ok, h2.regSelf, (by decide : (0 : Nat) ≠ 1), ↓reduceIte]; exact Nat.zero_le _) (fun _ h => h)
      | some pA =>
          obtain ⟨va, r1⟩ := pA; rw [hDa] at hRes1; rcases hRes1 with ⟨h1ok, h1p, hVA⟩
          have hR1Len : r1.length ≤ (allBits.drop pos0).length := decodeCore_len_le hDa
          have hR1Drop : r1 = allBits.drop (allBits.length - r1.length) :=
            rest_eq_allBits_drop hPosLe hR1Len (decodeW_rest_eq_drop hSFit.1 hDa)
          have hRemSum : remA + decRemUsed w b r1 = remAB := decRemUsed_pair_some hDa
          set remB := decRemUsed w b r1
          have hSubRem : remB = remAB - remA := by rw [← hRemSum, Nat.add_sub_cancel_left]
          have h2ok : s2.reg okReg = 1 := (h2.regNe okReg (r_ne_add hok)).trans h1ok
          have h2p : s2.reg posReg = allBits.length - r1.length := (h2.regNe posReg (r_ne_add hp)).trans h1p
          have h1HpLe : s1.hp ≤ st0.hp + (4 + decHeapBase a + decHeapBase b) + max (decHeapPerBit a) (decHeapPerBit b) * remAB := by
            rw [Nat.add_assoc st0.hp]; exact hp_add_le_of_sub hhp1a (Nat.le_trans hhp1b hHA)
          have hBufEq2 : ∀ j < nWords, s2.mem (buf + j) = st0.mem (buf + j) :=
            pres_buf_hp hPr02 hDisj (hHpBuf.elim (fun h => Or.inl (Nat.le_trans (by rw [hhp2]; exact h1HpLe) h)) Or.inr)
          have hHRem : s1.hp + decHeapBase b + decHeapPerBit b * remB + 4 ≤
              st0.hp + (4 + decHeapBase a + decHeapBase b) + max (decHeapPerBit a) (decHeapPerBit b) * remAB := by
            have hM2 := Nat.mul_le_mul_right remB (Nat.le_max_right (decHeapPerBit a) (decHeapPerBit b))
            have hAdd : max (decHeapPerBit a) (decHeapPerBit b) * remA + max (decHeapPerBit a) (decHeapPerBit b) * remB =
                max (decHeapPerBit a) (decHeapPerBit b) * remAB := by rw [← Nat.mul_add, hRemSum]
            have h1 := hp_add_le_of_sub hhp1a hhp1b
            have hStep1 : s1.hp + decHeapBase b + decHeapPerBit b * remB + 4 ≤
                st0.hp + (decHeapBase a + decHeapPerBit a * remA) + decHeapBase b + decHeapPerBit b * remB + 4 :=
              Nat.add_le_add_right (Nat.add_le_add_right (Nat.add_le_add_right h1 _) _) 4
            refine Nat.le_trans hStep1 ?_
            have hM := Nat.add_le_add hMA_H hM2
            rw [hAdd] at hM
            rw [Nat.add_right_comm _ (decHeapPerBit b * remB) 4, ← Nat.add_assoc st0.hp (decHeapBase a),
              Nat.add_right_comm (st0.hp + decHeapBase a) _ (decHeapBase b),
              Nat.add_right_comm (st0.hp + decHeapBase a + decHeapBase b) _ 4,
              Nat.add_assoc (st0.hp + decHeapBase a + decHeapBase b + 4),
              Nat.add_assoc st0.hp (decHeapBase a) (decHeapBase b),
              Nat.add_assoc st0.hp (decHeapBase a + decHeapBase b) 4,
              Nat.add_comm (decHeapBase a + decHeapBase b) 4, ← Nat.add_assoc 4 (decHeapBase a) (decHeapBase b)]
            exact Nat.add_le_add_left hM _
          refine exec_weaken (exec_iteEq (kT := 10 + decStepBase b + decStepPerBit b * remB) (hT := 4 + decHeapBase b + decHeapPerBit b * remB) (kE := 0) (hE := 0)
            hC2 h2.fn h2.pc (fit_fp hFr2) hCS2 (fit_reg hFr2 (r_le hMax hok)) (fit_reg hFr2 (sc_le hMax))
            (fun _ => exec_weaken (exec_decPairSecond (lo0 := st0.hp) (allBits := allBits) (r1 := r1) (va := va) hw b hB
              (CodeAt_iteEq_then hC2) h2.fn rfl hSFit.2 hb hp he hok hd hbp hbo hbd hpo hpd hep heo hed hod
              (sc_max_add_le hMax (Nat.add_le_add (by decide : 2 ≤ 3) (Nat.le_max_right _ _)))
              hFr2 (by rw [hcs2]; exact hCS) hHp1 (by dsimp only; rw [hhp2]; exact hhp1a)
              (by dsimp only; rw [hhp2]; exact fit_fba_le hHRem hHpFit)
              (by dsimp only; rw [hfp2, hhp2]; exact hHpFp.elim (fun h => Or.inl (Nat.le_trans hHRem h)) Or.inr)
              (by dsimp only; rw [hhp2]; exact hHpBuf.elim (fun h => Or.inl (Nat.le_trans hHRem h)) Or.inr)
              hBufFit (by dsimp only; rw [hfp2]; exact hDisj)
              ((h2.regNe bufReg (r_ne_add hb)).trans ((hRg1 bufReg (lt_add hb) hbp hbo (r_ne_sc hb)).trans hRb))
              h2p ((h2.regNe endReg (r_ne_add he)).trans ((hRg1 endReg (lt_add he) hep heo (r_ne_sc he)).trans hRe))
              hR1Drop hAllLen hEndFit (fun j hj => by rw [hBufEq2 j hj]; exact hFits j hj)
              (bufSliceEq_agree hSlice fun k hk => hBufEq2 _ (div_lt_nw0 hk hAllLen))
              (by dsimp only; simp only [reg_mk_pc]; rw [hhp2, h2.regNe scratch sc_ne_add]
                  have hPr12 : PresOutside2 s1.mem s2.mem st0.fp (st0.fp + maxR) 0 0 := by rw [← hfp1]; exact h2.pres (maxR := maxR) (sc_lt hMax)
                  exact pres_repr_hp hVA (presOutside2_empty_right hPr12) (Nat.le_refl _)
                    (hHpFp.elim (fun h => Or.inl (Nat.le_trans h1HpLe h)) Or.inr)))
              (Nat.le_refl _) (Nat.le_refl _) fun s5 h_pat_ => by
                rcases h_pat_ with ⟨hhp5a, hhp5b, hBk5, hPr5, hRg5, hRes5⟩
                dsimp only at hhp5a hhp5b hPr5 hRg5 hRes5; simp only [reg_mk_pc] at hRg5
                rw [hhp2] at hhp5a hhp5b hPr5
                have hPr05 : PresOutside2 st0.mem s5.mem st0.fp (st0.fp + maxR) st0.hp s5.hp :=
                  pres2_join_hp hPr02 hPr5 rfl hfp2 hhp2.symm rfl (by rw [hhp2]; exact hhp1a) (by rw [hhp2]; exact hhp5a)
                refine ⟨Nat.le_trans hhp1a hhp5a,
                  hp_pair_sub hhp5a hhp5b hHRem,
                  hBk5.trans hbk2, hPr05,
                  fun r hr hrp hro hrd => (hRg5 r hr hrp hro hrd).trans ((h2.regNe r (r_ne_add hr)).trans (hRg1 r (lt_add hr) hrp hro (r_ne_sc hr))), ?_⟩
                have hPairEq : decodeW w (.pair a b) (allBits.drop pos0) =
                    (decodeW w b r1).map fun (vb, r2) => (.tuple [va, vb], r2) := by
                  simp only [decodeW, decodeCore] at hDa ⊢; rw [hDa]
                rw [hPairEq]; cases hDb : decodeW w b r1 with
                | none => rw [hDb] at hRes5; simp only [Option.map_none]; exact hRes5
                | some pB => obtain ⟨vb, r2⟩ := pB; rw [hDb] at hRes5; simp only [Option.map_some]; exact hRes5)
            (fun hne => by rw [h2ok, h2.regSelf] at hne; exact absurd rfl hne))
            (by simp only [h2ok, h2.regSelf, ↓reduceIte, ← hSubRem]; exact add_r_l2_mono (by decide) (Nat.le_refl _) (Nat.mul_le_mul_right remB (Nat.le_max_right _ _)))
            (by simp only [h2ok, h2.regSelf, ↓reduceIte, ← hSubRem]; exact Nat.add_le_add_left (Nat.mul_le_mul_right remB (Nat.le_max_right _ _)) _) (fun _ h => h)
private theorem exec_decList {w fba csc : Nat} {prog : VMProg} {rt : WireRTIds}
    (hRT : WireRTLoaded w prog rt) (hw : 64 ≤ w) (elem : WireSchema)
    (hElem : DecExecSpec w fba csc prog rt elem) :
    DecExecSpec w fba csc prog rt (.list elem) := by
      intro fnId basePC bufReg posReg endReg okReg dstReg scratch maxR buf pos0 nWords allBits st0 hC hFn hPC hSFit hb hp he hok hd hbp hbo hbd hpo hpd hep heo hed hod hMax hFr hCS hHp1 hHpFit hHpFp hHpBuf hBufFit hDisj hRb hRp hRe hPosLe hAllLen hEndFit hFits hSlice
      simp only [decScratchRegs, decStepBase, decHeapBase, Nat.zero_add] at hMax hHpFit hHpFp hHpBuf ⊢
      dsimp only [SchemaFitsW, WireSchema.fitsW] at hSFit
      set rem0 := decRemUsed w (.list elem) (allBits.drop pos0)
      set ol0 := listOutLen w elem (allBits.drop pos0)
      have hOlBnd : 11 * ol0 ≤ decStepPerBit (.list elem) * rem0 ∧ 3 * ol0 ≤ decHeapPerBit (.list elem) * rem0 := by
        have hlo := listOutLen_le_rem w elem (allBits.drop pos0)
        have hs : 49 + decStepBase elem ≤ decStepPerBit (.list elem) := Nat.le_max_right _ _
        have hh : 6 + decHeapBase elem ≤ decHeapPerBit (.list elem) := Nat.le_max_right _ _
        exact ⟨Nat.mul_le_mul (Nat.le_trans (le_const_add_r (by decide : 11 ≤ 49)) hs) hlo,
          Nat.mul_le_mul (Nat.le_trans (le_const_add_r (by decide : 3 ≤ 6)) hh) hlo⟩
      refine exec_weaken (s_const (maxR := maxR) (k2 := 41 + decStepPerBit (.list elem) * rem0) (h2 := decHeapPerBit (.list elem) * rem0)
        hC hFn hPC hFr (cs_le hCS) (sc_lt0 hMax) (fit15 hw 0) fun s1 h1 hFr1 hCS1 hC1 => ?_) add1_l (Nat.le_refl _) (fun _ h => h)
      refine exec_weaken (s_const (maxR := maxR) (k2 := 40 + decStepPerBit (.list elem) * rem0) (h2 := decHeapPerBit (.list elem) * rem0)
        hC1 h1.fn h1.pc hFr1 hCS1 (sc_lt hMax) (fit15 hw 0) fun s2 h2 hFr2 hCS2 hC2 => ?_) add1_l (Nat.le_refl _) (fun _ h => h)
      refine exec_weaken (s_const (maxR := maxR) (k2 := 39 + decStepPerBit (.list elem) * rem0) (h2 := decHeapPerBit (.list elem) * rem0)
        hC2 h2.fn h2.pc hFr2 hCS2 (sc_lt hMax) (fit15 hw 1) fun s3 h3 hFr3 hCS3 hC3 => ?_) add1_l (Nat.le_refl _) (fun _ h => h)
      refine exec_weaken (s_const (maxR := maxR) (k2 := 38 + decStepPerBit (.list elem) * rem0) (h2 := decHeapPerBit (.list elem) * rem0)
        hC3 h3.fn h3.pc hFr3 hCS3 (r_lt hMax hok) (fit15 hw 1) fun s4 h4 hFr4 hCS4 hC4 => ?_) add1_l (Nat.le_refl _) (fun _ h => h)
      have hfp4 : s4.fp = st0.fp := by rw [h4.fp, h3.fp, h2.fp, h1.fp]
      have hhp4 : s4.hp = st0.hp := by rw [h4.hp, h3.hp, h2.hp, h1.hp]
      have hcs4 : s4.callStack = st0.callStack := by rw [h4.cs, h3.cs, h2.cs, h1.cs]
      have hbk4 : s4.bank0 = st0.bank0 := by rw [h4.bank0, h3.bank0, h2.bank0, h1.bank0]
      have hPr04 : PresOutside2 st0.mem s4.mem st0.fp (st0.fp + maxR) 0 0 :=
        presOutside2_trans (h1.pres (maxR := maxR) (sc_lt0 hMax)) <|
        presOutside2_trans (by rw [← h1.fp]; exact h2.pres (maxR := maxR) (sc_lt hMax)) <|
        presOutside2_trans (by rw [← h1.fp, ← h2.fp]; exact h3.pres (maxR := maxR) (sc_lt hMax))
          (by rw [← h1.fp, ← h2.fp, ← h3.fp]; exact h4.pres (maxR := maxR) (r_lt hMax hok))
      have hs4_lt : ∀ r < scratch, r ≠ okReg → s4.reg r = st0.reg r := fun r hr hro =>
        (h4.regNe r hro).trans ((h3.regNe r (r_ne_add hr)).trans ((h2.regNe r (r_ne_add hr)).trans (h1.regNe r (r_ne_sc hr))))
      have hBufEq4 : ∀ j < nWords, s4.mem (buf + j) = st0.mem (buf + j) := fun j hj => pres_buf_frame hPr04 (Nat.le_refl _) hDisj hj
      refine exec_weaken (s_seq (maxR := maxR)
        (k1 := 32 + decStepPerBit (.list elem) * rem0 - 11 * ol0) (h1 := decHeapPerBit (.list elem) * rem0 - 3 * ol0)
        (k2 := 6 + 11 * ol0) (h2 := 3 * ol0) hC4 hFr4 hCS4
        (fun hCL => exec_decListLoop1 (elem := elem) (buf := buf) (pos0 := pos0) (nWords := nWords) (allBits := allBits)
          hRT.readBit hw
          (fun hCE hFnE hPCE hFrE hCSE hHp1E hHpFitE hHpFpE hHpBufE hDisjE hRbE hRpE hReE hPosE hFitsE hSliceE =>
            hElem hCE hFnE hPCE hSFit
              (lt_add hb) (lt_add hp) (lt_add he) (lt_add hok) add_lt_add hbp hbo (r_ne_add hb) hpo (r_ne_add hp) hep heo (r_ne_add he) (r_ne_add hok)
              (sc_max_add_le hMax (Nat.add_le_add_right (by decide : 4 ≤ 6) _))
              hFrE hCSE hHp1E hHpFitE hHpFpE hHpBufE hBufFit hDisjE hRbE hRpE hReE hPosE hAllLen hEndFit hFitsE hSliceE)
          hSFit hCL h4.fn h4.pc hb hp he hok hbp hbo hep heo hpo.symm (sc_max_add hMax) hFr4 (by rw [hcs4]; exact hCS)
          (by rw [hhp4]; exact hHp1) (by rw [hhp4]; exact hHpFit) (by rw [hfp4, hhp4]; exact hHpFp) (by rw [hhp4]; exact hHpBuf)
          hBufFit (by rw [hfp4]; exact hDisj)
          ⟨(h4.regNe scratch (sc_ne_r hok)).trans ((h3.regNe scratch sc_ne_add).trans ((h2.regNe scratch sc_ne_add).trans h1.regSelf)),
           (h4.regNe (scratch + 1) (add_ne_r hok)).trans ((h3.regNe (scratch + 1) add_ne_add).trans h2.regSelf),
           (h4.regNe (scratch + 2) (add_ne_r hok)).trans h3.regSelf, h4.regSelf,
           (hs4_lt bufReg hb hbo).trans hRb, (hs4_lt posReg hp hpo).trans hRp, (hs4_lt endReg he heo).trans hRe⟩
          hPosLe hAllLen hEndFit (fun j hj => by rw [hBufEq4 j hj]; exact hFits j hj)
          (bufSliceEq_agree hSlice fun k hk => hBufEq4 _ (div_lt_nw0 hk hAllLen)))
        fun s5 hS5 hFn5 hPC5 hfp5 _ _ _ _ _ _ hFr5 hCS5 hC5 => ?_)
        (by rw [Nat.add_comm 6, ← Nat.add_assoc, Nat.sub_add_cancel (Nat.le_trans hOlBnd.1 (Nat.le_add_left _ 32)), Nat.add_right_comm])
        (Nat.le_of_eq (Nat.sub_add_cancel hOlBnd.2)) (fun _ h => h)
      rcases hS5 with ⟨hhp5a, hhp5b, hBk5, hPr5, hRg5, h5sc2, hRes5⟩
      rw [hhp4] at hhp5a hhp5b hPr5 hRes5
      have hfp5' : s5.fp = st0.fp := hfp5.trans hfp4
      have hPr05 : PresOutside2 st0.mem s5.mem st0.fp (st0.fp + maxR) st0.hp s5.hp :=
        presOutside2_trans (presOutside2_empty_right hPr04) (by rw [← hfp4]; exact hPr5)
      cases hDL : decodeListAux (decodeW w elem) (allBits.drop pos0).length (allBits.drop pos0) with
      | none =>
          rw [hDL] at hRes5
          refine exec_weaken (exec_iteEq (kT := 0) (hT := 0) (kE := 0) (hE := 0)
            hC5 hFn5 hPC5 (fit_fp hFr5) hCS5 (fit_reg hFr5 (r_le hMax hok)) (fit_reg hFr5 (sc_le hMax))
            (fun heq => by rw [hRes5, h5sc2] at heq; exact absurd heq (by decide))
            (fun _ => exec_skip hFn5 rfl (by
              refine DecPost.of_mk_pc ?_
              refine ⟨hhp5a, Nat.le_trans hhp5b (Nat.sub_le _ _), hBk5.trans hbk4, hPr05,
                fun r hr hrp hro _ => (hRg5 r hr hrp hro).trans (hs4_lt r hr hro), ?_⟩
              have hEq : decodeW w (.list elem) (allBits.drop pos0) = none := by
                simp only [decodeW, decodeCore]
                rw [show decodeListAux (decodeCore (some w) elem) (allBits.drop pos0).length (allBits.drop pos0) = none from hDL]; rfl
              rw [hEq]; exact hRes5)))
            (by simp only [hRes5, h5sc2, (by decide : (0 : Nat) ≠ 1), ↓reduceIte]; exact le_const_add_r (by decide : 2 ≤ 6))
            (by simp only [hRes5, h5sc2, (by decide : (0 : Nat) ≠ 1), ↓reduceIte]; exact Nat.zero_le _) (fun _ h => h)
      | some pL =>
          obtain ⟨xs, rest⟩ := pL; rw [hDL] at hRes5; rcases hRes5 with ⟨h5ok, h5p, hRevR⟩
          have hOlEq : ol0 = xs.length := by dsimp only [ol0, listOutLen]; rw [hDL]
          have hHp5Le : s5.hp - st0.hp ≤ decHeapPerBit (.list elem) * rem0 - 3 * xs.length := by rw [← hOlEq]; exact hhp5b
          have hHp5p3 : s5.hp + 3 * xs.length ≤ st0.hp + decHeapPerBit (.list elem) * rem0 := by
            have h1 := Nat.add_le_add_right (hp_add_le_of_sub hhp5a hHp5Le) (3 * xs.length)
            rw [Nat.add_assoc, Nat.sub_add_cancel (by rw [← hOlEq]; exact hOlBnd.2)] at h1; exact h1
          refine exec_weaken (exec_iteEq (kT := 3 + 11 * xs.length) (hT := 3 * xs.length) (kE := 0) (hE := 0)
            hC5 hFn5 hPC5 (fit_fp hFr5) hCS5 (fit_reg hFr5 (r_le hMax hok)) (fit_reg hFr5 (sc_le hMax))
            (fun _ => by
              refine exec_weaken (s_const (maxR := maxR) (k2 := 2 + 11 * xs.length) (h2 := 3 * xs.length)
                (CodeAt_iteEq_then hC5) hFn5 rfl hFr5 hCS5 (r_lt hMax hd) (fit15 hw 0) fun s6 h6 hFr6 hCS6 hC6 => ?_) add1_l (Nat.le_refl _) (fun _ h => h)
              refine exec_weaken (s_const (maxR := maxR) (k2 := 1 + 11 * xs.length) (h2 := 3 * xs.length)
                hC6 h6.fn h6.pc hFr6 hCS6 (sc_lt hMax) (fit15 hw 0) fun s7 h7 hFr7 hCS7 hC7 => ?_) add1_l (Nat.le_refl _) (fun _ h => h)
              have hfp7 : s7.fp = st0.fp := by rw [h7.fp, h6.fp, hfp5']
              have hhp7 : s7.hp = s5.hp := by rw [h7.hp, h6.hp]
              have hPr57 : PresOutside2 s5.mem s7.mem st0.fp (st0.fp + maxR) 0 0 :=
                presOutside2_trans (by rw [← hfp5']; exact h6.pres (maxR := maxR) (r_lt hMax hd)) (by rw [← hfp5', ← h6.fp]; exact h7.pres (maxR := maxR) (sc_lt hMax))
              have hRev7 : ReprFVal w s7.mem st0.hp s7.hp (s7.reg scratch) (.list xs.reverse) := by
                rw [h7.regNe scratch sc_ne_add, h6.regNe scratch (sc_ne_r hd), hhp7]
                exact pres_repr_hp hRevR (presOutside2_empty_right hPr57) (Nat.le_refl _)
                  (hHpFp.elim (fun h => Or.inl (Nat.le_trans (Nat.le_trans (Nat.le_add_right _ _) hHp5p3) h)) Or.inr)
              have hAcc7 : ReprFVal w s7.mem st0.hp s7.hp (s7.reg dstReg) (.list []) := by
                rw [ReprFVal.nil_iff, h7.regNe dstReg (r_ne_add hd), h6.regSelf]
              refine exec_weaken (exec_decListLoop2 (revXs := xs.reverse) (accXs := []) (lo := st0.hp) hw hC7 h7.fn h7.pc hd (sc_max_m hMax) hFr7 hCS7
                hHp1 (by rw [hhp7]; exact hhp5a) (by rw [hhp7, List.length_reverse]; exact fit_fba_le hHp5p3 hHpFit)
                (by rw [hfp7, hhp7, List.length_reverse]; exact hHpFp.elim (fun h => Or.inl (Nat.le_trans hHp5p3 h)) Or.inr)
                h7.regSelf hRev7 hAcc7)
                (by simp only [List.length_reverse, Nat.add_comm]; exact Nat.le_refl _)
                (by simp only [List.length_reverse]; exact Nat.le_refl _)
                fun s8 h_pat_ => by
                  rcases h_pat_ with ⟨hhp8, hBk8, hPr8, hRg8, hListR⟩
                  rw [hhp7] at hhp8 hPr8; rw [List.length_reverse] at hhp8
                  have hPr08 : PresOutside2 st0.mem s8.mem st0.fp (st0.fp + maxR) st0.hp s8.hp :=
                    pres2_join_hp (presOutside2_trans hPr05 (presOutside2_empty_right hPr57)) hPr8 rfl hfp7 rfl rfl hhp5a (by rw [hhp8]; exact Nat.le_add_right _ _)
                  refine ⟨Nat.le_trans hhp5a (by rw [hhp8]; exact Nat.le_add_right _ _),
                    by rw [hhp8]; exact hp_sub_le hHp5p3,
                    hBk8.trans (h7.bank0.trans (h6.bank0.trans (hBk5.trans hbk4))), hPr08,
                    fun r hr hrp hro hrd => (hRg8 r hr hrd).trans ((h7.regNe r (r_ne_add hr)).trans ((h6.regNe r hrd).trans ((hRg5 r hr hrp hro).trans (hs4_lt r hr hro)))), ?_⟩
                  simp only [decodeW, decodeCore]
                  rw [show decodeListAux (decodeCore (some w) elem) (allBits.drop pos0).length (allBits.drop pos0) = some (xs, rest) from hDL]; simp only [Option.map_some]
                  exact ⟨(hRg8 okReg hok hod).trans ((h7.regNe okReg (r_ne_add hok)).trans ((h6.regNe okReg hod).trans h5ok)),
                    (hRg8 posReg hp hpd).trans ((h7.regNe posReg (r_ne_add hp)).trans ((h6.regNe posReg hpd).trans h5p)),
                    by simpa only [List.reverse_reverse, List.append_nil] using hListR⟩)
            (fun hne => by rw [h5ok, h5sc2] at hne; exact absurd rfl hne))
            (by simp only [h5ok, h5sc2, ↓reduceIte, hOlEq]; exact add_r (h := (by decide : 3 + 1 ≤ 6)))
            (by simp only [h5ok, h5sc2, ↓reduceIte, hOlEq]; exact Nat.le_refl _) (fun _ h => h)
private theorem exec_decNatTagged {w fba csc : Nat} {prog : VMProg} {rt : WireRTIds}
    (hRT : WireRTLoaded w prog rt) (hw : 64 ≤ w) (branches : List WireSchema)
    (hBr : ∀ x ∈ branches, DecExecSpec w fba csc prog rt x) :
    DecExecSpec w fba csc prog rt (.natTagged branches) := by
      intro fnId basePC bufReg posReg endReg okReg dstReg scratch maxR buf pos0 nWords allBits st0 hC hFn hPC hSFit hb hp he hok hd hbp hbo hbd hpo hpd hep heo hed hod hMax hFr hCS hHp1 hHpFit hHpFp hHpBuf hBufFit hDisj hRb hRp hRe hPosLe hAllLen hEndFit hFits hSlice
      dsimp only [decScratchRegs, decStepBase, decStepPerBit, decHeapBase, decHeapPerBit] at hMax hHpFit hHpFp hHpBuf ⊢
      dsimp only [SchemaFitsW, WireSchema.fitsW] at hSFit
      set remNT := decRemUsed w (.natTagged branches) (allBits.drop pos0)
      set remN := decNatRem w 0 0 (allBits.drop pos0)
      have hRemNLe : remN ≤ remNT := by
        dsimp only [remN, remNT]; cases hn : decNatLoop w 0 0 (allBits.drop pos0) with
        | none => rw [decRemUsed_natTagged_none hSFit.1 hn]
        | some p1 =>
            obtain ⟨t, r1⟩ := p1; cases hg : branches[t]? with
            | none => exact decRemUsed_natTagged_miss hSFit.1 hn hg
            | some s_t => rw [← decRemUsed_natTagged_some hSFit.1 hn hg]; exact Nat.le_add_right _ _
      refine exec_weaken (s_seq (maxR := maxR) (k1 := 14 * remN + 29) (h1 := 0)
        (k2 := 13 + 3 * branches.length + decStepBaseBranches branches + max 14 (decStepPerBitBranches branches) * (remNT - remN))
        (h2 := 3 + decHeapBaseBranches branches + decHeapPerBitBranches branches * remNT)
        hC hFr (cs_le hCS)
        (fun hCN => exec_call_decNat (buf := buf) (pos0 := pos0) (nWords := nWords) (allBits := allBits)
          hRT.decNat hw hCN hFn hPC hFr (sc_max_shift_le hMax) hCS (lt_add hb) (lt_add hp) (lt_add he) (lt_add hok) sc_lt_add
          (r_ne_sc hok) hpo.symm (sc_ne_r hp) hBufFit hDisj hRb hRp hRe hPosLe hAllLen hEndFit hFits hSlice)
        fun s1 hS1 hFn1 hPC1 hfp1 hcs1 _ _ _ _ _ hFr1 hCS1 hC1 => ?_)
        (nt_split_le (Nat.mul_le_mul_right remN (Nat.le_max_left 14 _)) hRemNLe)
        add0_l (fun _ h => h)
      rcases hS1 with ⟨hhp1, hBk1, hPr1, hRg1, hRes1⟩
      refine exec_weaken (s_const (maxR := maxR)
        (k2 := 12 + 3 * branches.length + decStepBaseBranches branches + max 14 (decStepPerBitBranches branches) * (remNT - remN))
        (h2 := 3 + decHeapBaseBranches branches + decHeapPerBitBranches branches * remNT)
        hC1 hFn1 hPC1 hFr1 hCS1 (sc_lt hMax) (fit15 hw 1) fun s2 h2 hFr2 hCS2 hC2 => ?_) add1_l3 (Nat.le_refl _) (fun _ h => h)
      have hfp2 : s2.fp = st0.fp := h2.fp.trans hfp1
      have hhp2 : s2.hp = st0.hp := h2.hp.trans hhp1
      have hcs2 : s2.callStack = st0.callStack := h2.cs.trans hcs1
      have hbk2 : s2.bank0 = st0.bank0 := h2.bank0.trans hBk1
      have hPr02 : PresOutside2 st0.mem s2.mem st0.fp (st0.fp + maxR) 0 0 :=
        presOutside2_trans hPr1 (by rw [← hfp1]; exact h2.pres (maxR := maxR) (sc_lt hMax))
      have hs2_lt : ∀ r < scratch, r ≠ posReg → r ≠ okReg → s2.reg r = st0.reg r := fun r hr hrp hro =>
        (h2.regNe r (r_ne_add hr)).trans (hRg1 r (lt_add hr) hro (r_ne_sc hr) hrp)
      cases hN : decNatLoop w 0 0 (allBits.drop pos0) with
      | none =>
          rw [hN] at hRes1
          have h2ok : s2.reg okReg = 0 := (h2.regNe okReg (r_ne_add hok)).trans hRes1
          refine exec_weaken (s_iteEq_else_skip (maxR := maxR)
            hC2 h2.fn h2.pc hFr2 hCS2 (r_le hMax hok) (sc_le hMax)
            (by rw [h2ok, h2.regSelf]; decide) (fun _ _ _ h => h.of_mk_pc) (by
              refine ⟨by rw [hhp2], by rw [hhp2]; simp, hbk2, presOutside2_empty_right hPr02,
                fun r hr hrp hro _ => hs2_lt r hr hrp hro, ?_⟩
              rw [decodeW_natTagged_eq_decNatLoop _ hSFit.1, hN]; exact h2ok))
            le_const_add3 (Nat.zero_le _) (fun _ h => h)
      | some pN =>
          obtain ⟨t, r1⟩ := pN; rw [hN] at hRes1; rcases hRes1 with ⟨h1ok, h1t, h1p, hFitT⟩
          have hR1Len : r1.length ≤ (allBits.drop pos0).length := Nat.le_trans (Nat.le_add_right _ 2) (decNatLoop_len_le hN)
          have hR1Drop : r1 = allBits.drop (allBits.length - r1.length) :=
            rest_eq_allBits_drop hPosLe hR1Len (decNatLoop_rest_eq_drop hN)
          have h2ok : s2.reg okReg = 1 := (h2.regNe okReg (r_ne_add hok)).trans h1ok
          have h2t : s2.reg scratch = t := (h2.regNe scratch sc_ne_add).trans h1t
          have h2p : s2.reg posReg = allBits.length - r1.length := (h2.regNe posReg (r_ne_add hp)).trans h1p
          have hBufEq2 : ∀ j < nWords, s2.mem (buf + j) = st0.mem (buf + j) := fun j hj => pres_buf_frame hPr02 (Nat.le_refl _) hDisj hj
          set remB := match branches[t]? with | some s => decRemUsed w s r1 | none => 0
          have hRemBLe : remB ≤ remNT - remN := by
            dsimp only [remB, remNT, remN]; cases hg : branches[t]? with
            | none => exact Nat.zero_le _
            | some s_t => dsimp only; rw [← decRemUsed_natTagged_some hSFit.1 hN hg, Nat.add_sub_cancel_left]
          have hRemBLeNT : remB ≤ remNT := Nat.le_trans hRemBLe (Nat.sub_le _ _)
          have hHBLe : decHeapPerBitBranches branches * remB ≤ decHeapPerBitBranches branches * remNT :=
            Nat.mul_le_mul_left _ hRemBLeNT
          refine exec_weaken (s_iteEq_then (maxR := maxR)
            (kT := 9 + 3 * branches.length + decStepBaseBranches branches + decStepPerBitBranches branches * remB)
            (hT := 3 + decHeapBaseBranches branches + decHeapPerBitBranches branches * remB)
            hC2 h2.fn h2.pc hFr2 hCS2 (r_le hMax hok) (sc_le hMax) (by rw [h2ok, h2.regSelf])
            fun stT hBT hFrT hCST hCT => by
              refine exec_weaken (s_seq (maxR := maxR)
                (k1 := 1 + 3 * branches.length + decStepBaseBranches branches + decStepPerBitBranches branches *
                  (match branches[t]? with | some s => decRemUsed w s (allBits.drop (allBits.length - r1.length)) | none => 0))
                (h1 := decHeapBaseBranches branches + decHeapPerBitBranches branches *
                  (match branches[t]? with | some s => decRemUsed w s (allBits.drop (allBits.length - r1.length)) | none => 0))
                (k2 := 8) (h2 := 3) hCT hFrT hCST
                (fun hCB => by
                  have hDropB : allBits.drop (allBits.length - r1.length) = r1 := hR1Drop.symm
                  refine exec_decBranches branches
                    (fun x hx {_ _ _} hCE hFnE hPCE hSFx hFrE hCSE hHp1E hHpFitE hHpFpE hHpBufE hDisjE hRbE hRpE hReE hPosE hFitsE hSliceE =>
                      hBr x hx hCE hFnE hPCE hSFx
                        (lt_add (lt_add hb)) (lt_add (lt_add hp)) (lt_add (lt_add he)) (lt_add (lt_add hok)) (lt_add add_lt_add)
                        hbp hbo (r_ne_add hb) hpo (r_ne_add hp) hep heo (r_ne_add he) (r_ne_add hok)
                        (by have hLx : 1 + decScratchRegs x ≤ decScratchRegsBranches branches := by
                              obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.mp hx
                              exact (decStepBaseBranches_getElem? (List.getElem?_eq_getElem hi)).2.2.2.2
                            rw [Nat.add_assoc scratch 2 1]
                            exact sc_max_add_le hMax (by rw [Nat.add_assoc 2 1]; exact Nat.add_le_add_left hLx 2 |>.trans (Nat.add_le_add_right (by decide : 2 ≤ 3) _)))
                        hFrE hCSE hHp1E hHpFitE hHpFpE hHpBufE hBufFit hDisjE hRbE hRpE hReE hPosE hAllLen hEndFit hFitsE hSliceE)
                    (idx := 0) (t := t) hCB hBT.fn rfl (by simpa using hSFit.1) hSFit.2
                    sc_lt_add (lt_add hb) (lt_add hp) (lt_add he) (lt_add hok) add_lt_add
                    (sc_max_add_le hMax (Nat.add_le_add_right (by decide : 2 ≤ 3) _))
                    hFrT (by rw [hBT.cs, hcs2]; exact hCS) (by rw [hBT.hp, hhp2]; exact hHp1)
                    (by rw [hBT.hp, hhp2, hDropB]; exact fit_fba_le (dec_hp_le_base2 (Nat.le_refl _) hHBLe) hHpFit)
                    (by rw [hBT.fp, hfp2, hBT.hp, hhp2, hDropB]; exact hHpFp.elim (fun h => Or.inl (Nat.le_trans (dec_hp_le_base2 (Nat.le_refl _) hHBLe) h)) Or.inr)
                    (by rw [hBT.hp, hhp2, hDropB]; exact hHpBuf.elim (fun h => Or.inl (Nat.le_trans (dec_hp_le_base2 (Nat.le_refl _) hHBLe) h)) Or.inr)
                    (by rw [hBT.fp, hfp2]; exact hDisj)
                    (by rw [hBT.reg, Nat.zero_add]; exact h2t) ((hBT.reg bufReg).trans ((hs2_lt bufReg hb hbp hbo).trans hRb))
                    ((hBT.reg posReg).trans h2p)
                    ((hBT.reg endReg).trans ((hs2_lt endReg he hep heo).trans hRe)) (Nat.sub_le _ _) hAllLen
                    (fun j hj => by rw [hBT.mem, hBufEq2 j hj]; exact hFits j hj)
                    (bufSliceEq_agree hSlice fun k hk => by rw [hBT.mem]; exact hBufEq2 _ (div_lt_nw0 hk hAllLen)))
                fun s3 hS3 hFn3 hPC3 hfp3 _ _ _ _ _ _ hFr3 hCS3 hC3 => ?_)
                (by rw [← hR1Drop]; dsimp only [remB]; rw [Nat.add_right_comm, Nat.add_right_comm (1 + _), Nat.add_right_comm 1])
                (by rw [← hR1Drop]; dsimp only [remB]; rw [Nat.add_comm _ 3, ← Nat.add_assoc]) (fun _ h => h)
              rcases hS3 with ⟨hhp3a, hhp3b, hBk3, hPr3, hRg3, hRes3⟩
              rw [hBT.hp, hhp2] at hhp3a hhp3b hPr3 hRes3; rw [← hR1Drop] at hhp3b hRes3
              have hfp3' : s3.fp = st0.fp := hfp3.trans (hBT.fp.trans hfp2)
              refine exec_weaken (s_const (maxR := maxR) (k2 := 7) (h2 := 3) hC3 hFn3 hPC3 hFr3 hCS3 (sc_lt hMax) (fit15 hw 1)
                fun s4 h4 hFr4 hCS4 hC4 => ?_) (Nat.le_refl _) (Nat.le_refl _) (fun _ h => h)
              have hfp4 : s4.fp = st0.fp := h4.fp.trans hfp3'
              have hhp4 : s4.hp = s3.hp := h4.hp
              have hPr04 : PresOutside2 st0.mem s4.mem st0.fp (st0.fp + maxR) st0.hp s4.hp :=
                presOutside2_trans (presOutside2_empty_right hPr02) <|
                presOutside2_trans (by rw [hhp4, ← hfp2, ← hBT.fp, ← hBT.mem]; exact hPr3) (presOutside2_empty_right (by rw [← hfp3']; exact h4.pres (maxR := maxR) (sc_lt hMax)))
              cases hG : branches[t]? with
              | none =>
                  rw [hG] at hRes3
                  have h4ok : s4.reg okReg = 0 := (h4.regNe okReg (r_ne_add hok)).trans hRes3
                  refine exec_weaken (s_iteEq_else_skip (maxR := maxR)
                    hC4 h4.fn h4.pc hFr4 hCS4 (r_le hMax hok) (sc_le hMax)
                    (by rw [h4ok, h4.regSelf]; decide) (fun _ _ _ h => h.of_mk_pc) (by
                      refine ⟨by rw [hhp4]; exact hhp3a,
                        by rw [hhp4]; exact dec_hp_sub_le_split hhp3b (Nat.le_refl _) hHBLe,
                        h4.bank0.trans (hBk3.trans (hBT.bank0.trans hbk2)), hPr04,
                        fun r hr hrp hro _ => (h4.regNe r (r_ne_add hr)).trans ((hRg3 r (lt_add hr) hrp hro (r_ne_add hr)).trans ((hBT.reg r).trans (hs2_lt r hr hrp hro))), ?_⟩
                      rw [decodeW_natTagged_eq_decNatLoop _ hSFit.1, hN]; dsimp only; rw [hG]; exact h4ok))
                    (by decide) (Nat.zero_le _) (fun _ h => h)
              | some s_t =>
                  rw [hG] at hRes3; dsimp only at hRes3
                  cases hDs : decodeW w s_t r1 with
                  | none =>
                      rw [hDs] at hRes3
                      have h4ok : s4.reg okReg = 0 := (h4.regNe okReg (r_ne_add hok)).trans hRes3
                      refine exec_weaken (s_iteEq_else_skip (maxR := maxR)
                        hC4 h4.fn h4.pc hFr4 hCS4 (r_le hMax hok) (sc_le hMax)
                        (by rw [h4ok, h4.regSelf]; decide) (fun _ _ _ h => h.of_mk_pc) (by
                          refine ⟨by rw [hhp4]; exact hhp3a,
                            by rw [hhp4]; exact dec_hp_sub_le_split hhp3b (Nat.le_refl _) hHBLe,
                            h4.bank0.trans (hBk3.trans (hBT.bank0.trans hbk2)), hPr04,
                            fun r hr hrp hro _ => (h4.regNe r (r_ne_add hr)).trans ((hRg3 r (lt_add hr) hrp hro (r_ne_add hr)).trans ((hBT.reg r).trans (hs2_lt r hr hrp hro))), ?_⟩
                          have hEq : decodeW w (.natTagged branches) (allBits.drop pos0) = none := by
                            rw [decodeW_natTagged_eq_decNatLoop _ hSFit.1, hN]; simp only [hG, hDs, Option.map_none]
                          rw [hEq]; exact h4ok))
                        (by decide) (Nat.zero_le _) (fun _ h => h)
                  | some pV =>
                      obtain ⟨vv, r2⟩ := pV; rw [hDs] at hRes3; rcases hRes3 with ⟨h3ok, h3p, hVV⟩
                      have h4ok : s4.reg okReg = 1 := (h4.regNe okReg (r_ne_add hok)).trans h3ok
                      have h3p3Le : s3.hp + 3 ≤ st0.hp + (3 + decHeapBaseBranches branches) + decHeapPerBitBranches branches * remNT :=
                        dec_hp_add3_le hhp3a hhp3b (Nat.le_refl 3) (Nat.le_refl _) hHBLe
                      exact s_iteEq_then (maxR := maxR) (kT := 6) (hT := 3)
                        hC4 h4.fn h4.pc hFr4 hCS4 (r_le hMax hok) (sc_le hMax) (by rw [h4ok, h4.regSelf])
                        fun stT2 hBT2 hFrT2 hCST2 hCT2 => exec_weaken (exec_alloc3 (maxR := maxR) hCT2 hBT2.fn rfl hw hCST2 hFrT2
                          (r_lt hMax hd) (sc_lt hMax) (sc_lt0 hMax) (sc_lt hMax) (r_ne_add hd) (sc_ne_r hd) sc_ne_add (add_ne_r hd) add_ne_add (fit15 hw 5)
                          (by rw [hBT2.hp, hhp4]; exact fit_fba_le h3p3Le hHpFit)
                          (by rw [hBT2.fp, hfp4, hBT2.hp, hhp4]; exact disj_shift_g hHpFp hhp3a h3p3Le))
                          (Nat.le_refl _) (Nat.le_refl _) fun s5 h_pat_ => by
                            rcases h_pat_ with ⟨hhp5, hBk5, hPr5, hRg5, h5d, h5m0, h5m1, h5m2⟩
                            rw [hBT2.hp, hhp4] at hhp5 hPr5 h5d h5m0 h5m1 h5m2
                            have hPr35 : PresOutside2 s3.mem s5.mem st0.fp (st0.fp + maxR) s3.hp s5.hp :=
                              presOutside2_trans (presOutside2_empty_right (by rw [← hfp3']; exact h4.pres (maxR := maxR) (sc_lt hMax)))
                                (by rw [hhp5, ← hfp4, ← hBT2.fp, ← hBT2.mem]; exact hPr5)
                            have hPr05 : PresOutside2 st0.mem s5.mem st0.fp (st0.fp + maxR) st0.hp s5.hp :=
                              pres2_join_hp hPr04 (by rw [← hBT2.mem]; exact hPr5) rfl (hBT2.fp.trans hfp4) hhp4.symm hhp5.symm (by rw [hhp4]; exact hhp3a) (by rw [hhp4, hhp5]; exact Nat.le_add_right _ 3)
                            refine ⟨Nat.le_trans hhp3a (by rw [hhp5]; exact Nat.le_add_right _ 3),
                              dec_hp_sub3_le hhp3a hhp5 hhp3b (Nat.le_refl 3) (Nat.le_refl _) hHBLe,
                              hBk5.trans (hBT2.bank0.trans (h4.bank0.trans (hBk3.trans (hBT.bank0.trans hbk2)))), hPr05,
                              fun r hr hrp hro hrd => (hRg5 r (r_lt hMax hr) hrd (r_ne_add hr)).trans ((hBT2.reg r).trans ((h4.regNe r (r_ne_add hr)).trans ((hRg3 r (lt_add hr) hrp hro (r_ne_add hr)).trans ((hBT.reg r).trans (hs2_lt r hr hrp hro))))), ?_⟩
                            have hEq : decodeW w (.natTagged branches) (allBits.drop pos0) = some (.tagged t vv, r2) := by
                              rw [decodeW_natTagged_eq_decNatLoop _ hSFit.1, hN]; simp only [hG, hDs, Option.map_some]
                            rw [hEq]
                            refine ⟨(hRg5 okReg (r_lt hMax hok) hod (r_ne_add hok)).trans ((hBT2.reg okReg).trans h4ok),
                              (hRg5 posReg (r_lt hMax hp) hpd (r_ne_add hp)).trans ((hBT2.reg posReg).trans ((h4.regNe posReg (r_ne_add hp)).trans h3p)), ?_⟩
                            rw [ReprFVal.tagged_iff, h5d]
                            refine ⟨hhp3a, by rw [hhp5], h5m0,
                              by rw [h5m1, hBT2.reg, h4.regNe scratch sc_ne_add, hRg3 scratch sc_lt_add (sc_ne_r hp) (sc_ne_r hok) sc_ne_add, hBT.reg, h2t], hFitT, ?_⟩
                            rw [h5m2, hBT2.reg, h4.regNe (scratch + 1) add_ne_add]
                            exact pres_repr_hp hVV hPr35 (by rw [hhp5]; exact Nat.le_add_right _ 3)
                              (hHpFp.elim (fun h => Or.inl (Nat.le_trans (Nat.le_trans (Nat.le_add_right _ 3) h3p3Le) h)) Or.inr))
            (by have hM := Nat.le_trans (Nat.mul_le_mul_right remB (Nat.le_max_right 14 (decStepPerBitBranches branches)))
                  (Nat.mul_le_mul_left _ hRemBLe)
                exact add_r_l3_mono (by decide) hM)
            (Nat.add_le_add_left hHBLe _) (fun _ h => h)

private theorem compileDecSchema_spec_core {w fba csc : Nat} {prog : VMProg} {rt : WireRTIds}
    (hRT : WireRTLoaded w prog rt) (hw : 64 ≤ w) (s : WireSchema) :
    DecExecSpec w fba csc prog rt s := by
  refine wireSchema_ind (P := DecExecSpec w fba csc prog rt) (fun s ih => ?_) s
  cases s with
  | unit => exact exec_decUnit hw
  | bool => exact exec_decBool hRT hw
  | nat => exact exec_decNat hRT hw
  | fin bound => exact exec_decFin hRT hw bound
  | uint8 =>
      intro fnId basePC bufReg posReg endReg okReg dstReg scratch maxR buf pos0 nWords allBits st0 hC hFn hPC _ hb hp he hok hd hbp hbo hbd hpo hpd hep heo hed hod hMax hFr hCS _ hHpFit hHpFp _ hBufFit hDisj hRb hRp hRe hPosLe hAllLen hEndFit hFits hSlice
      simp only [decScratchRegs, decStepBase, decStepPerBit, decHeapBase, decHeapPerBit, Nat.zero_mul, Nat.add_zero] at hMax hHpFit hHpFp ⊢
      refine exec_weaken (exec_decFixedUint (nBits := 8) hRT.decFixedBits hw (by decide) hC hFn hPC hb hp he hok hd hbp hbo hbd hpo hpd hep heo hed hod hMax hFr hCS hHpFit hHpFp hBufFit hDisj hRb hRp hRe hPosLe hAllLen hEndFit hFits hSlice)
        (by decide) (Nat.le_refl _) fun st1 h_pat_ => by
          rcases h_pat_ with ⟨h1, h2, h3, h4, h5, h6⟩
          exact ⟨h1, h2, h3, h4, h5, by simp only [decodeW, decodeCore]; split_ifs at h6 ⊢ <;> exact h6⟩
  | uint32 =>
      intro fnId basePC bufReg posReg endReg okReg dstReg scratch maxR buf pos0 nWords allBits st0 hC hFn hPC _ hb hp he hok hd hbp hbo hbd hpo hpd hep heo hed hod hMax hFr hCS _ hHpFit hHpFp _ hBufFit hDisj hRb hRp hRe hPosLe hAllLen hEndFit hFits hSlice
      simp only [decScratchRegs, decStepBase, decStepPerBit, decHeapBase, decHeapPerBit, Nat.zero_mul, Nat.add_zero] at hMax hHpFit hHpFp ⊢
      refine exec_weaken (exec_decFixedUint (nBits := 32) hRT.decFixedBits hw (by decide) hC hFn hPC hb hp he hok hd hbp hbo hbd hpo hpd hep heo hed hod hMax hFr hCS hHpFit hHpFp hBufFit hDisj hRb hRp hRe hPosLe hAllLen hEndFit hFits hSlice)
        (by decide) (Nat.le_refl _) fun st1 h_pat_ => by
          rcases h_pat_ with ⟨h1, h2, h3, h4, h5, h6⟩
          exact ⟨h1, h2, h3, h4, h5, by simp only [decodeW, decodeCore]; split_ifs at h6 ⊢ <;> exact h6⟩
  | bytes => exact exec_decBytes hRT hw
  | fixedBytes len =>
      intro fnId basePC bufReg posReg endReg okReg dstReg scratch maxR buf pos0 nWords allBits st0 hC hFn hPC hSFit hb hp he hok hd hbp hbo hbd hpo hpd hep heo hed hod hMax hFr hCS _ hHpFit hHpFp hHpBuf hBufFit hDisj hRb hRp hRe hPosLe hAllLen hEndFit hFits hSlice
      simp only [decScratchRegs, decStepBase, decStepPerBit, decHeapBase, decHeapPerBit, Nat.one_mul] at hMax hHpFit hHpFp hHpBuf ⊢
      exact exec_decFixedBytes hRT.decFixedBits hw hC hFn hPC hSFit hb hp he hok hd hbp hbo hbd hpo hpd hep heo hed hod hMax hFr hCS hHpFit hHpFp hHpBuf hBufFit hDisj hRb hRp hRe hPosLe hAllLen hEndFit hFits hSlice
  | opt inner => exact exec_decOpt hRT hw inner (ih inner (by simp [WireSchema.size]))
  | sum a b => exact exec_decSum hRT hw a b (ih a (sz_sum_l a b)) (ih b (sz_sum_r a b))
  | pair a b => exact exec_decPair hw a b (ih a (sz_pair_l a b)) (ih b (sz_pair_r a b))
  | list elem => exact exec_decList hRT hw elem (ih elem (by simp [WireSchema.size]))
  | natTagged branches => exact exec_decNatTagged hRT hw branches (fun x hx => ih x (wireSchema_size_lt_of_mem hx))

/-- Generic total soundness, fuel-free safety, and linear step/heap bound for `compileDecSchema`. -/
theorem compileDecSchema_spec {w fba csc : Nat} {prog : VMProg} {rt : WireRTIds}
    (hRT : WireRTLoaded w prog rt) (hw : 64 ≤ w) (s : WireSchema) :
    ∀ {fnId basePC bufReg posReg endReg okReg dstReg scratch maxR buf pos0 nWords : Nat}
      {allBits : List Bool} {st0 : VMState},
      CodeAt prog fnId basePC (compileStmt basePC (compileDecSchema rt s bufReg posReg endReg okReg dstReg scratch)) →
      st0.curFn = fnId → st0.pc = basePC → SchemaFitsW w s →
      bufReg < scratch → posReg < scratch → endReg < scratch → okReg < scratch → dstReg < scratch →
      bufReg ≠ posReg → bufReg ≠ okReg → bufReg ≠ dstReg →
      posReg ≠ okReg → posReg ≠ dstReg → endReg ≠ posReg → endReg ≠ okReg → endReg ≠ dstReg →
      okReg ≠ dstReg →
      scratch + decScratchRegs s + rtMaxRegs ≤ maxR →
      Fits w (fba + st0.fp + maxR) → 3 * (st0.callStack.length + 1) ≤ csc → 1 ≤ st0.hp →
      Fits w (fba + (st0.hp + decHeapBase s + decHeapPerBit s * decRemUsed w s (allBits.drop pos0))) →
      (st0.hp + decHeapBase s + decHeapPerBit s * decRemUsed w s (allBits.drop pos0) ≤ st0.fp ∨ st0.fp + maxR ≤ st0.hp) →
      (st0.hp + decHeapBase s + decHeapPerBit s * decRemUsed w s (allBits.drop pos0) ≤ buf ∨ buf + nWords ≤ st0.hp) →
      Fits w (fba + (buf + nWords)) → (buf + nWords ≤ st0.fp ∨ st0.fp + maxR ≤ buf) →
      st0.reg bufReg = buf → st0.reg posReg = pos0 → st0.reg endReg = allBits.length →
      pos0 ≤ allBits.length → allBits.length ≤ nWords * w → Fits w allBits.length →
      BufFits w st0.mem buf nWords → BufSliceEq w st0.mem buf 0 allBits →
      ExecAt w fba csc prog fnId basePC (compileDecSchema rt s bufReg posReg endReg okReg dstReg scratch) st0
        (decStepBase s + decStepPerBit s * decRemUsed w s (allBits.drop pos0))
        (decHeapBase s + decHeapPerBit s * decRemUsed w s (allBits.drop pos0))
        (fun st1 => st0.hp ≤ st1.hp ∧
          st1.hp - st0.hp ≤ decHeapBase s + decHeapPerBit s * decRemUsed w s (allBits.drop pos0) ∧
          st1.bank0 = st0.bank0 ∧
          PresOutside2 st0.mem st1.mem st0.fp (st0.fp + maxR) st0.hp st1.hp ∧
          (∀ r < scratch, r ≠ posReg → r ≠ okReg → r ≠ dstReg → st1.reg r = st0.reg r) ∧
          match decodeW w s (allBits.drop pos0) with
          | some (v, rest) => st1.reg okReg = 1 ∧ st1.reg posReg = allBits.length - rest.length ∧
              ReprFVal w st1.mem st0.hp st1.hp (st1.reg dstReg) v
          | none => st1.reg okReg = 0) :=
  fun hC hFn hPC hSFit hb hp he hok hd hbp hbo hbd hpo hpd hep heo hed hod hMax hFr hCS hHp1 hHpFit hHpFp hHpBuf hBufFit hDisj hRb hRp hRe hPosLe hAllLen hEndFit hFits hSlice =>
    exec_weaken
      (compileDecSchema_spec_core hRT hw s hC hFn hPC hSFit hb hp he hok hd hbp hbo hbd hpo hpd hep heo hed hod hMax hFr hCS hHp1 hHpFit hHpFp hHpBuf hBufFit hDisj hRb hRp hRe hPosLe hAllLen hEndFit hFits hSlice)
      (Nat.le_refl _) (Nat.le_refl _) (fun _ h => h.toAnd)

/-! ### `FrameRel` Preservation Corollaries & `rtAllocZeroBufSpec` Field Lemmas -/

/-- Encoding preserves `FrameRel` on all local slots `< nLocals` (disjoint from `posReg` and buffer). -/
theorem frameRel_pres_compileEnc {w lo hp nLocals scratch maxR posReg buf nWords : Nat}
    {st0 st1 : VMState} {env : FunVM.Syntax.FEnv}
    (hFR : FunVM.Repr.FrameRel w st0.mem st0.fp lo hp nLocals env)
    (hLocSc : nLocals ≤ scratch) (hPosOut : nLocals ≤ posReg)
    (hFp : st1.fp = st0.fp)
    (hPr : PresOutside2 st0.mem st1.mem st0.fp (st0.fp + maxR) buf (buf + nWords))
    (hRg : ∀ r < scratch, r ≠ posReg → st1.reg r = st0.reg r)
    (hHpFp : hp ≤ st0.fp ∨ st0.fp + maxR ≤ lo) (hHpBuf : hp ≤ buf ∨ buf + nWords ≤ lo) :
    FunVM.Repr.FrameRel w st1.mem st1.fp lo hp nLocals env := by
  rw [hFp]
  exact hFR.mono_heap (Nat.le_refl _)
    (fun a ha1 ha2 => pres_outside_range hPr hHpFp hHpBuf ha1 ha2)
    (fun i hi => by have := hRg i (Nat.lt_of_lt_of_le hi hLocSc) (Nat.ne_of_lt (Nat.lt_of_lt_of_le hi hPosOut)); simp only [VMState.reg, hFp] at this; exact this)

/-- Successful decoding preserves `FrameRel` on existing locals and updates `dstReg` to `v`. -/
theorem frameRel_update_compileDec {w lo nLocals scratch maxR posReg okReg dstReg : Nat}
    {st0 st1 : VMState} {env : FunVM.Syntax.FEnv} {v : FVal}
    (hFR : FunVM.Repr.FrameRel w st0.mem st0.fp lo st0.hp nLocals env)
    (hLoHp : lo ≤ st0.hp) (hLocSc : nLocals ≤ scratch)
    (hPosOut : nLocals ≤ posReg) (hOkOut : nLocals ≤ okReg)
    (hFp : st1.fp = st0.fp) (hHpLe : st0.hp ≤ st1.hp)
    (hPr : PresOutside2 st0.mem st1.mem st0.fp (st0.fp + maxR) st0.hp st1.hp)
    (hRg : ∀ r < scratch, r ≠ posReg → r ≠ okReg → r ≠ dstReg → st1.reg r = st0.reg r)
    (hHpFp : st0.hp ≤ st0.fp ∨ st0.fp + maxR ≤ lo)
    (hV : ReprFVal w st1.mem st0.hp st1.hp (st1.reg dstReg) v) :
    FunVM.Repr.FrameRel w st1.mem st1.fp lo st1.hp nLocals (Function.update env dstReg v) := by
  rw [hFp]
  exact hFR.update_with_heap hHpLe
    (fun a ha1 ha2 => hPr a (disj_out_fp hHpFp ha1 ha2) (Or.inl ha2))
    (fun i hi hne => by have := hRg i (Nat.lt_of_lt_of_le hi hLocSc) (Nat.ne_of_lt (Nat.lt_of_lt_of_le hi hPosOut)) (Nat.ne_of_lt (Nat.lt_of_lt_of_le hi hOkOut)) hne; simp only [VMState.reg, hFp] at this; exact this)
    (by simp only [VMState.reg, hFp]) (hV.mono_lo hLoHp)

/-- Failed (or non-local-writing) decoding preserves `FrameRel` on all local slots `< nLocals`. -/
theorem frameRel_pres_compileDec {w lo nLocals scratch maxR posReg okReg dstReg : Nat}
    {st0 st1 : VMState} {env : FunVM.Syntax.FEnv}
    (hFR : FunVM.Repr.FrameRel w st0.mem st0.fp lo st0.hp nLocals env)
    (hLocSc : nLocals ≤ scratch) (hPosOut : nLocals ≤ posReg) (hOkOut : nLocals ≤ okReg) (hDstOut : nLocals ≤ dstReg)
    (hFp : st1.fp = st0.fp) (hHpLe : st0.hp ≤ st1.hp)
    (hPr : PresOutside2 st0.mem st1.mem st0.fp (st0.fp + maxR) st0.hp st1.hp)
    (hRg : ∀ r < scratch, r ≠ posReg → r ≠ okReg → r ≠ dstReg → st1.reg r = st0.reg r)
    (hHpFp : st0.hp ≤ st0.fp ∨ st0.fp + maxR ≤ lo) :
    FunVM.Repr.FrameRel w st1.mem st1.fp lo st1.hp nLocals env := by
  rw [hFp]
  exact hFR.mono_heap hHpLe
    (fun a ha1 ha2 => hPr a (disj_out_fp hHpFp ha1 ha2) (Or.inl ha2))
    (fun i hi => by have := hRg i (Nat.lt_of_lt_of_le hi hLocSc) (Nat.ne_of_lt (Nat.lt_of_lt_of_le hi hPosOut)) (Nat.ne_of_lt (Nat.lt_of_lt_of_le hi hOkOut)) (Nat.ne_of_lt (Nat.lt_of_lt_of_le hi hDstOut)); simp only [VMState.reg, hFp] at this; exact this)

theorem rtAllocZeroBufSpec_stepB {w fba csc : Nat} {prog : VMProg} {rt : WireRTIds}
    (hLoad : prog[rt.allocZeroBufId]? = some (compileFunc rtAllocZeroBufBody)) (hw : 64 ≤ w) (nWords : Nat) (st0 : VMState) :
    (rtAllocZeroBufSpec (fba := fba) (csc := csc) hLoad hw nWords).stepB st0 = 5 * nWords + 8 := by
  unfold rtAllocZeroBufSpec mkRtFnSpec; rfl

theorem rtAllocZeroBufSpec_heapB {w fba csc : Nat} {prog : VMProg} {rt : WireRTIds}
    (hLoad : prog[rt.allocZeroBufId]? = some (compileFunc rtAllocZeroBufBody)) (hw : 64 ≤ w) (nWords : Nat) (st0 : VMState) :
    (rtAllocZeroBufSpec (fba := fba) (csc := csc) hLoad hw nWords).heapB st0 = nWords := by
  unfold rtAllocZeroBufSpec mkRtFnSpec; rfl

theorem rtAllocZeroBufSpec_Pre {w fba csc : Nat} {prog : VMProg} {rt : WireRTIds}
    (hLoad : prog[rt.allocZeroBufId]? = some (compileFunc rtAllocZeroBufBody)) (hw : 64 ≤ w) (nWords : Nat) (st0 : VMState) :
    (rtAllocZeroBufSpec (fba := fba) (csc := csc) hLoad hw nWords).Pre st0 ↔
      Fits w (fba + st0.fp + rtMaxRegs) ∧ 3 * st0.callStack.length ≤ csc ∧ st0.reg 0 = nWords ∧
      Fits w (fba + (st0.hp + nWords)) ∧ (st0.hp + nWords ≤ st0.fp ∨ st0.fp + rtMaxRegs ≤ st0.hp) := Iff.rfl

theorem rtAllocZeroBufSpec_Post {w fba csc : Nat} {prog : VMProg} {rt : WireRTIds}
    (hLoad : prog[rt.allocZeroBufId]? = some (compileFunc rtAllocZeroBufBody)) (hw : 64 ≤ w) (nWords : Nat)
    (st0 : VMState) (mem1 : Nat → Nat) (hp1 : Nat) :
    (rtAllocZeroBufSpec (fba := fba) (csc := csc) hLoad hw nWords).Post st0 mem1 hp1 ↔
      hp1 = st0.hp + nWords ∧ mem1 (st0.fp + 0) = st0.hp ∧
      PresOutside2 st0.mem mem1 st0.fp (st0.fp + rtMaxRegs) st0.hp (st0.hp + nWords) ∧
      BufFits w mem1 st0.hp nWords ∧ BufZeroTail w mem1 st0.hp 0 nWords := Iff.rfl

end Computational.Proofs.WordRAMVM.FunVM.WireCodecRT
