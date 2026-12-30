/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import Computational.Specifications.MainSecurity.OracleWordRAM

/-!
# Register-Frame Bytecode VM ISA and Small-Step Semantics (`WordRAMVM.ISA`)

Non-dependent 16-opcode register-frame bytecode VM ISA, 4-word encoding (`encodeVMInstr`),
pure mathematical `VMState`, and small-step/multi-step operational semantics (`vmStep`, `vmRun`)
over `OracleComp (unifSpec + W)`.

Functions live in a flat table `VMProg := Array VMFunc` addressed by `fnId`, with `call fnId`
entering `prog[fnId]` at `pc = 0` and pushing `(retFn, retPC, oldFP)` onto `callStack`, avoiding
all code relocation.
-/

public section

set_option autoImplicit false

namespace Computational.Proofs.WordRAMVM.ISA

open MainSecurity (Fits RAMBinOp wordsFor packBits unpackWords writeWords BitCodec)
open OracleComp OracleSpec

/-! ## 1. Opcodes, Instructions, and Programs -/

/-- Bulk memory operations supported by `VMInstr.bulk`. -/
inductive VMBulkOp where
  | memcpy
  | copyFromBank0
  | copyToBank0
  | memEq
  | memLt
  deriving DecidableEq, Repr

/-- Termination kind for `VMInstr.stop`. -/
inductive VMStopKind where
  | halt
  | pause
  deriving DecidableEq, Repr

/-- Non-dependent 16-opcode register-frame VM instruction set. -/
inductive VMInstr where
  | const (d imm : Nat)
  | mov (d s : Nat)
  | bin (op : RAMBinOp) (d a b : Nat)
  | load (d base off : Nat)
  | store (base off val : Nat)
  | alloc (d nReg : Nat)
  | jmp (tgt : Nat)
  | brEq (a b tgt : Nat)
  | brLt (a b tgt : Nat)
  | call (fnId frameOff : Nat)
  | ret
  | rand (d boundReg : Nat)
  | query (ptrReg lenReg outReg outLenReg : Nat)
  | yieldAdv
  | bulk (op : VMBulkOp) (dstReg srcReg lenReg : Nat)
  | stop (kind : VMStopKind) (ptrReg lenReg : Nat)
  deriving DecidableEq, Repr

/-- A single VM function: a flat array of `VMInstr`s starting at local `pc = 0`. -/
abbrev VMFunc := Array VMInstr

/-- A VM program: a flat table of functions indexed by `fnId`. -/
abbrev VMProg := Array VMFunc

/-! ## 2. 4-Word Encoding and Word-Width Fit Predicate -/

/-- Numeric code `0..9` for `RAMBinOp`. -/
@[expose] def ramBinOpToNat : RAMBinOp → Nat
  | .add => 0
  | .sub => 1
  | .mul => 2
  | .div => 3
  | .mod => 4
  | .and => 5
  | .or => 6
  | .xor => 7
  | .shiftLeft => 8
  | .shiftRight => 9

/-- Decode `0..9` back to `RAMBinOp`. -/
@[expose] def ramBinOpOfNat? : Nat → Option RAMBinOp
  | 0 => some .add
  | 1 => some .sub
  | 2 => some .mul
  | 3 => some .div
  | 4 => some .mod
  | 5 => some .and
  | 6 => some .or
  | 7 => some .xor
  | 8 => some .shiftLeft
  | 9 => some .shiftRight
  | _ => none

/-- Numeric code `0..4` for `VMBulkOp`. -/
@[expose] def VMBulkOp.toNat : VMBulkOp → Nat
  | .memcpy => 0
  | .copyFromBank0 => 1
  | .copyToBank0 => 2
  | .memEq => 3
  | .memLt => 4

/-- Decode `0..4` back to `VMBulkOp`. -/
@[expose] def VMBulkOp.ofNat? : Nat → Option VMBulkOp
  | 0 => some .memcpy
  | 1 => some .copyFromBank0
  | 2 => some .copyToBank0
  | 3 => some .memEq
  | 4 => some .memLt
  | _ => none

/-- Numeric code `0..1` for `VMStopKind`. -/
@[expose] def VMStopKind.toNat : VMStopKind → Nat
  | .halt => 0
  | .pause => 1

/-- Decode `0..1` back to `VMStopKind`. -/
@[expose] def VMStopKind.ofNat? : Nat → Option VMStopKind
  | 0 => some .halt
  | 1 => some .pause
  | _ => none

/-- Opcode `0..15` of a `VMInstr`. -/
@[expose] def VMInstr.opcode : VMInstr → Nat
  | .const _ _ => 0
  | .mov _ _ => 1
  | .bin _ _ _ _ => 2
  | .load _ _ _ => 3
  | .store _ _ _ => 4
  | .alloc _ _ => 5
  | .jmp _ => 6
  | .brEq _ _ _ => 7
  | .brLt _ _ _ => 8
  | .call _ _ => 9
  | .ret => 10
  | .rand _ _ => 11
  | .query _ _ _ _ => 12
  | .yieldAdv => 13
  | .bulk _ _ _ _ => 14
  | .stop _ _ _ => 15

/-- Exact 4-word encoding `(op, w1, w2, w3)` of a `VMInstr` with `op < 16`.
Instructions with 4 operands (`bin`, `query`, `bulk`) pack the fourth small field in the upper
bits of `w3` at shift `2^32`, so all four words fit in any word width `64 ≤ w ≤ 192`. -/
@[expose] def encodeVMInstr : VMInstr → Nat × Nat × Nat × Nat
  | .const d imm => (0, d, imm, 0)
  | .mov d s => (1, d, s, 0)
  | .bin op d a b => (2, d, a, b + 2 ^ 32 * ramBinOpToNat op)
  | .load d base off => (3, d, base, off)
  | .store base off val => (4, base, off, val)
  | .alloc d nReg => (5, d, nReg, 0)
  | .jmp tgt => (6, tgt, 0, 0)
  | .brEq a b tgt => (7, a, b, tgt)
  | .brLt a b tgt => (8, a, b, tgt)
  | .call fnId frameOff => (9, fnId, frameOff, 0)
  | .ret => (10, 0, 0, 0)
  | .rand d boundReg => (11, d, boundReg, 0)
  | .query p l o ol => (12, p, l, o + 2 ^ 32 * ol)
  | .yieldAdv => (13, 0, 0, 0)
  | .bulk op d s l => (14, d, s, l + 2 ^ 32 * op.toNat)
  | .stop kind p l => (15, kind.toNat, p, l)

/-- Exact inverse of `encodeVMInstr`. -/
@[expose] def decodeVMInstr (enc : Nat × Nat × Nat × Nat) : Option VMInstr :=
  let (op, w1, w2, w3) := enc
  match op with
  | 0 => if w3 = 0 then some (.const w1 w2) else none
  | 1 => if w3 = 0 then some (.mov w1 w2) else none
  | 2 => (ramBinOpOfNat? (w3 / 2 ^ 32)).map fun b => .bin b w1 w2 (w3 % 2 ^ 32)
  | 3 => some (.load w1 w2 w3)
  | 4 => some (.store w1 w2 w3)
  | 5 => if w3 = 0 then some (.alloc w1 w2) else none
  | 6 => if w2 = 0 ∧ w3 = 0 then some (.jmp w1) else none
  | 7 => some (.brEq w1 w2 w3)
  | 8 => some (.brLt w1 w2 w3)
  | 9 => if w3 = 0 then some (.call w1 w2) else none
  | 10 => if w1 = 0 ∧ w2 = 0 ∧ w3 = 0 then some .ret else none
  | 11 => if w3 = 0 then some (.rand w1 w2) else none
  | 12 => some (.query w1 w2 (w3 % 2 ^ 32) (w3 / 2 ^ 32))
  | 13 => if w1 = 0 ∧ w2 = 0 ∧ w3 = 0 then some .yieldAdv else none
  | 14 => (VMBulkOp.ofNat? (w3 / 2 ^ 32)).map fun b => .bulk b w1 w2 (w3 % 2 ^ 32)
  | 15 => (VMStopKind.ofNat? w1).map fun k => .stop k w2 w3
  | _ => none

/-- Word-width fit predicate ensuring every encoded field of `ins` fits in a `w`-bit word
(for `64 ≤ w`). -/
@[expose] def instrFitsW (w : Nat) : VMInstr → Prop
  | .const d imm => Fits w d ∧ Fits w imm
  | .mov d s => Fits w d ∧ Fits w s
  | .bin _ d a b => Fits w d ∧ Fits w a ∧ b < 2 ^ 32
  | .load d base off => Fits w d ∧ Fits w base ∧ Fits w off
  | .store base off val => Fits w base ∧ Fits w off ∧ Fits w val
  | .alloc d nReg => Fits w d ∧ Fits w nReg
  | .jmp tgt => Fits w tgt
  | .brEq a b tgt => Fits w a ∧ Fits w b ∧ Fits w tgt
  | .brLt a b tgt => Fits w a ∧ Fits w b ∧ Fits w tgt
  | .call fnId frameOff => Fits w fnId ∧ Fits w frameOff
  | .ret => True
  | .rand d boundReg => Fits w d ∧ Fits w boundReg
  | .query p l o ol => Fits w p ∧ Fits w l ∧ o < 2 ^ 32 ∧ ol < 2 ^ 32
  | .yieldAdv => True
  | .bulk _ d s l => Fits w d ∧ Fits w s ∧ l < 2 ^ 32
  | .stop _ p l => Fits w p ∧ Fits w l

theorem ramBinOp_roundtrip (op : RAMBinOp) : ramBinOpOfNat? (ramBinOpToNat op) = some op := by
  cases op <;> rfl

theorem ramBinOpToNat_lt (op : RAMBinOp) : ramBinOpToNat op < 10 := by
  cases op <;> decide

theorem bulkOp_roundtrip (op : VMBulkOp) : VMBulkOp.ofNat? op.toNat = some op := by
  cases op <;> rfl

theorem bulkOp_toNat_lt (op : VMBulkOp) : op.toNat < 5 := by
  cases op <;> decide

theorem stopKind_roundtrip (k : VMStopKind) : VMStopKind.ofNat? k.toNat = some k := by
  cases k <;> rfl

theorem encodeVMInstr_opcode_eq (ins : VMInstr) : (encodeVMInstr ins).1 = ins.opcode := by
  cases ins <;> rfl

theorem encodeVMInstr_opcode_lt (ins : VMInstr) : (encodeVMInstr ins).1 < 16 := by
  cases ins <;> simp [encodeVMInstr]

private theorem pow2_le_of_le {a b : Nat} (h : a ≤ b) : 2 ^ a ≤ 2 ^ b :=
  Nat.pow_le_pow_right (by omega) h

theorem encodeVMInstr_fits {w : Nat} (hw : 64 ≤ w) {ins : VMInstr} (hf : instrFitsW w ins) :
    let e := encodeVMInstr ins
    Fits w e.1 ∧ Fits w e.2.1 ∧ Fits w e.2.2.1 ∧ Fits w e.2.2.2 := by
  have h64 : 2 ^ 64 ≤ 2 ^ w := pow2_le_of_le hw
  cases ins with
  | const d imm => rcases hf with ⟨hd, hi⟩; refine ⟨?_, hd, hi, ?_⟩ <;> (simp only [encodeVMInstr, Fits]; omega)
  | mov d s => rcases hf with ⟨hd, hs⟩; refine ⟨?_, hd, hs, ?_⟩ <;> (simp only [encodeVMInstr, Fits]; omega)
  | bin op d a b =>
      rcases hf with ⟨hd, ha, hb⟩; have hop := ramBinOpToNat_lt op
      refine ⟨?_, hd, ha, ?_⟩ <;> (simp only [encodeVMInstr, Fits]; omega)
  | load d base off => rcases hf with ⟨hd, hb, ho⟩; exact ⟨by simp only [encodeVMInstr, Fits]; omega, hd, hb, ho⟩
  | store base off val => rcases hf with ⟨hb, ho, hv⟩; exact ⟨by simp only [encodeVMInstr, Fits]; omega, hb, ho, hv⟩
  | alloc d nReg => rcases hf with ⟨hd, hn⟩; refine ⟨?_, hd, hn, ?_⟩ <;> (simp only [encodeVMInstr, Fits]; omega)
  | jmp tgt => refine ⟨?_, hf, ?_, ?_⟩ <;> (simp only [encodeVMInstr, Fits]; omega)
  | brEq a b tgt => rcases hf with ⟨ha, hb, ht⟩; exact ⟨by simp only [encodeVMInstr, Fits]; omega, ha, hb, ht⟩
  | brLt a b tgt => rcases hf with ⟨ha, hb, ht⟩; exact ⟨by simp only [encodeVMInstr, Fits]; omega, ha, hb, ht⟩
  | call fnId frameOff => rcases hf with ⟨h1, h2⟩; refine ⟨?_, h1, h2, ?_⟩ <;> (simp only [encodeVMInstr, Fits]; omega)
  | ret => refine ⟨?_, ?_, ?_, ?_⟩ <;> (simp only [encodeVMInstr, Fits]; omega)
  | rand d boundReg => rcases hf with ⟨hd, hb⟩; refine ⟨?_, hd, hb, ?_⟩ <;> (simp only [encodeVMInstr, Fits]; omega)
  | query p l o ol => rcases hf with ⟨hp, hl, ho, hol⟩; refine ⟨?_, hp, hl, ?_⟩ <;> (simp only [encodeVMInstr, Fits]; omega)
  | yieldAdv => refine ⟨?_, ?_, ?_, ?_⟩ <;> (simp only [encodeVMInstr, Fits]; omega)
  | bulk op d s l =>
      rcases hf with ⟨hd, hs, hl⟩; have hop := bulkOp_toNat_lt op
      refine ⟨?_, hd, hs, ?_⟩ <;> (simp only [encodeVMInstr, Fits]; omega)
  | stop kind p l =>
      rcases hf with ⟨hp, hl⟩; have hk : kind.toNat < 2 := by cases kind <;> decide
      refine ⟨?_, ?_, hp, hl⟩ <;> (simp only [encodeVMInstr, Fits]; omega)

theorem decodeVMInstr_encodeVMInstr {w : Nat} {ins : VMInstr} (hf : instrFitsW w ins) :
    decodeVMInstr (encodeVMInstr ins) = some ins := by
  cases ins with
  | bin op d a b =>
      rcases hf with ⟨_, _, hb⟩
      have hdiv : (b + 2 ^ 32 * ramBinOpToNat op) / 2 ^ 32 = ramBinOpToNat op := by omega
      have hmod : (b + 2 ^ 32 * ramBinOpToNat op) % 2 ^ 32 = b := by omega
      dsimp only [encodeVMInstr, decodeVMInstr]
      rw [hdiv, hmod, ramBinOp_roundtrip]
      rfl
  | query p l o ol =>
      rcases hf with ⟨_, _, ho, _⟩
      have hdiv : (o + 2 ^ 32 * ol) / 2 ^ 32 = ol := by omega
      have hmod : (o + 2 ^ 32 * ol) % 2 ^ 32 = o := by omega
      dsimp only [encodeVMInstr, decodeVMInstr]
      rw [hdiv, hmod]
      rfl
  | bulk op d s l =>
      rcases hf with ⟨_, _, hl⟩
      have hdiv : (l + 2 ^ 32 * op.toNat) / 2 ^ 32 = op.toNat := by omega
      have hmod : (l + 2 ^ 32 * op.toNat) % 2 ^ 32 = l := by omega
      dsimp only [encodeVMInstr, decodeVMInstr]
      rw [hdiv, hmod, bulkOp_roundtrip]
      rfl
  | stop kind p l =>
      dsimp only [encodeVMInstr, decodeVMInstr]
      rw [stopKind_roundtrip]
      rfl
  | _ => rfl

/-! ## 3. Pure Mathematical VM State and Bulk Helpers -/

/-- Pure mathematical state of the register-frame bytecode VM. -/
structure VMState where
  curFn : Nat
  pc : Nat
  fp : Nat
  hp : Nat
  mem : Nat → Nat
  callStack : List (Nat × Nat × Nat)
  bank0 : Nat → Nat
  advSite : Nat
  qPtr : Nat
  qLen : Nat
  outPtr : Nat
  outLen : Nat
  steps : Nat
  bulkWords : Nat
  queries : Nat

/-- Outcome of executing `vmStep` or `vmRun`. -/
inductive VMResult where
  | running (st : VMState)
  | halted (st : VMState) (ptr len : Nat)
  | paused (st : VMState) (ptr len : Nat)
  | yielded (st : VMState)

/-- Read frame register `r` at `mem (fp + r)`. -/
@[expose] def VMState.reg (st : VMState) (r : Nat) : Nat :=
  st.mem (st.fp + r)

/-- Write value `v` to frame register `r` at `mem (fp + r)`. -/
@[expose] def VMState.setReg (st : VMState) (r v : Nat) : VMState :=
  { st with mem := Function.update st.mem (st.fp + r) v }

/-- Write value `v` to memory address `addr`. -/
@[expose] def VMState.writeMem (st : VMState) (addr v : Nat) : VMState :=
  { st with mem := Function.update st.mem addr v }

/-- Fetch instruction `(curFn, pc)` from `prog`. -/
@[expose] def fetchInstr (prog : VMProg) (fnId pc : Nat) : Option VMInstr :=
  prog[fnId]? >>= fun fn => fn[pc]?

/-- Closed-form range copy from `srcMem[src .. src + len)` into `dstMem[dst .. dst + len)`. -/
@[expose] def memCopyRange (dstMem srcMem : Nat → Nat) (dst src len : Nat) : Nat → Nat :=
  fun addr => if dst ≤ addr ∧ addr < dst + len then srcMem (src + (addr - dst)) else dstMem addr

/-- Wordwise equality of `mem[a .. a + len)` and `mem[b .. b + len)`. -/
@[expose] def memEqRange (mem : Nat → Nat) (a b : Nat) : Nat → Bool
  | 0 => true
  | n + 1 => memEqRange mem a b n && decide (mem (a + n) = mem (b + n))

/-- Lexicographic `<` comparison of `mem[a + idx .. a + idx + rem)` and
`mem[b + idx .. b + idx + rem)`. -/
@[expose] def memLtRangeFrom (mem : Nat → Nat) (a b : Nat) : Nat → Nat → Bool
  | _, 0 => false
  | idx, rem + 1 =>
      if mem (a + idx) < mem (b + idx) then true
      else if mem (a + idx) = mem (b + idx) then memLtRangeFrom mem a b (idx + 1) rem
      else false

/-- Lexicographic `<` comparison of `mem[a .. a + len)` and `mem[b .. b + len)`. -/
@[expose] def memLtRange (mem : Nat → Nat) (a b len : Nat) : Bool :=
  memLtRangeFrom mem a b 0 len

theorem memCopyRange_in (dstMem srcMem : Nat → Nat) (dst src len i : Nat) (hi : i < len) :
    memCopyRange dstMem srcMem dst src len (dst + i) = srcMem (src + i) := by
  unfold memCopyRange
  have hcond : dst ≤ dst + i ∧ dst + i < dst + len := by omega
  simp [hcond]

theorem memCopyRange_out (dstMem srcMem : Nat → Nat) (dst src len addr : Nat)
    (hout : addr < dst ∨ dst + len ≤ addr) :
    memCopyRange dstMem srcMem dst src len addr = dstMem addr := by
  unfold memCopyRange
  have hcond : ¬ (dst ≤ addr ∧ addr < dst + len) := by omega
  simp [hcond]

theorem memEqRange_eq_true (mem : Nat → Nat) (a b n : Nat) :
    memEqRange mem a b n = true ↔ ∀ i < n, mem (a + i) = mem (b + i) := by
  induction n with
  | zero => simp [memEqRange]
  | succ n ih =>
      simp only [memEqRange, Bool.and_eq_true, decide_eq_true_eq, ih]
      constructor
      · rintro ⟨hprev, hlast⟩ i hi
        by_cases h : i < n
        · exact hprev i h
        · have : i = n := by omega
          subst this; exact hlast
      · intro h
        exact ⟨fun i hi => h i (by omega), h n (by omega)⟩

theorem memLtRangeFrom_eq_true (mem : Nat → Nat) (a b idx rem : Nat) :
    memLtRangeFrom mem a b idx rem = true ↔
      ∃ k < rem,
        (∀ j < k, mem (a + (idx + j)) = mem (b + (idx + j))) ∧
        mem (a + (idx + k)) < mem (b + (idx + k)) := by
  induction rem generalizing idx with
  | zero => simp [memLtRangeFrom]
  | succ rem ih =>
      unfold memLtRangeFrom
      split_ifs with hlt heq
      · constructor
        · intro _
          exact ⟨0, by omega, fun j hj => by omega, by simpa using hlt⟩
        · intro _; rfl
      · rw [ih (idx + 1)]
        constructor
        · rintro ⟨k, hk, hpre, hlt'⟩
          refine ⟨k + 1, by omega, ?_, ?_⟩
          · intro j hj
            cases j with
            | zero => simpa using heq
            | succ j =>
                have := hpre j (by omega)
                simpa [Nat.add_assoc, Nat.add_left_comm, Nat.add_comm] using this
          · simpa [Nat.add_assoc, Nat.add_left_comm, Nat.add_comm] using hlt'
        · rintro ⟨k, hk, hpre, hlt'⟩
          cases k with
          | zero =>
              have : mem (a + idx) < mem (b + idx) := by simpa using hlt'
              omega
          | succ k =>
              refine ⟨k, by omega, ?_, ?_⟩
              · intro j hj
                have := hpre (j + 1) (by omega)
                simpa [Nat.add_assoc, Nat.add_left_comm, Nat.add_comm] using this
              · simpa [Nat.add_assoc, Nat.add_left_comm, Nat.add_comm] using hlt'
      · constructor
        · intro h; cases h
        · rintro ⟨k, _, hpre, hlt'⟩
          cases k with
          | zero => exact absurd (by simpa using hlt') hlt
          | succ k => exact absurd (by simpa using hpre 0 (by omega)) heq

theorem memLtRange_eq_true (mem : Nat → Nat) (a b len : Nat) :
    memLtRange mem a b len = true ↔
      ∃ k < len, (∀ j < k, mem (a + j) = mem (b + j)) ∧ mem (a + k) < mem (b + k) := by
  simpa [memLtRange] using memLtRangeFrom_eq_true mem a b 0 len

/-- State transition of a `VMInstr.bulk` instruction. -/
@[expose] def vmBulkState (op : VMBulkOp) (dstReg srcReg lenReg : Nat) (st : VMState) : VMState :=
  let dst := st.reg dstReg
  let src := st.reg srcReg
  let len := st.reg lenReg
  let base := { st with pc := st.pc + 1, steps := st.steps + 1, bulkWords := st.bulkWords + len }
  match op with
  | .memcpy => { base with mem := memCopyRange st.mem st.mem dst src len }
  | .copyFromBank0 => { base with mem := memCopyRange st.mem st.bank0 dst src len }
  | .copyToBank0 => { base with bank0 := memCopyRange st.bank0 st.mem dst src len }
  | .memEq => base.setReg dstReg (if memEqRange st.mem dst src len then 1 else 0)
  | .memLt => base.setReg dstReg (if memLtRange st.mem dst src len then 1 else 0)

/-- State transition of `VMInstr.call calleeId frameOff`. -/
@[expose] def vmCallEnter (calleeId frameOff : Nat) (st : VMState) : VMState :=
  { st with
    curFn := calleeId
    pc := 0
    fp := st.fp + frameOff
    callStack := (st.curFn, st.pc + 1, st.fp) :: st.callStack
    steps := st.steps + 1 }

/-- Monadic state transition of `VMInstr.query ptrReg lenReg outReg outLenReg`. -/
@[expose] def vmQueryStep {ι : Type} {W : OracleSpec ι}
    [BitCodec W.Domain] [BitCodec (Σ q : W.Domain, W.Range q)]
    (w : Nat) (ptrReg lenReg outReg outLenReg : Nat) (st : VMState) :
    OracleComp (unifSpec + W) (Option VMState) :=
  let a := st.reg ptrReg
  let n := st.reg lenReg
  let nw := wordsFor w n
  if Fits w (a + nw) then
    match BitCodec.decode (α := W.Domain) (unpackWords w st.mem a n) with
    | none => pure none
    | some (q, _) => do
        let ans ← (query (spec := unifSpec + W) (.inr q) :
          OracleComp (unifSpec + W) (W.Range q))
        let bits := BitCodec.encode (⟨q, ans⟩ : Σ q' : W.Domain, W.Range q')
        let ws := packBits w bits
        let o := st.reg outReg
        if Fits w bits.length ∧ Fits w (o + ws.length) then
          let mem1 := writeWords st.mem o ws
          let mem2 := Function.update mem1 (st.fp + outLenReg) bits.length
          pure (some { st with
            pc := st.pc + 1
            mem := mem2
            steps := st.steps + 1
            bulkWords := st.bulkWords + nw
            queries := st.queries + 1 })
        else pure none
  else pure none

/-! ## 4. Small-Step and Multi-Step Operational Semantics -/

/-- Execute one VM instruction at `(st.curFn, st.pc)`. Returns `none` on fault (out-of-bounds PC,
empty call stack on `ret`, word overflow on `const`/`bin`, or invalid/oversized `query`). -/
@[expose] def vmStep {ι : Type} {W : OracleSpec ι}
    [BitCodec W.Domain] [BitCodec (Σ q : W.Domain, W.Range q)]
    (w : Nat) (prog : VMProg) (st : VMState) :
    OracleComp (unifSpec + W) (Option VMResult) :=
  match fetchInstr prog st.curFn st.pc with
  | none => pure none
  | some ins =>
      match ins with
      | .const d imm =>
          if Fits w imm then
            pure (some (.running { st.setReg d imm with pc := st.pc + 1, steps := st.steps + 1 }))
          else pure none
      | .mov d s =>
          pure (some (.running
            { st.setReg d (st.reg s) with pc := st.pc + 1, steps := st.steps + 1 }))
      | .bin op d a b =>
          let v := op.eval (st.reg a) (st.reg b)
          if Fits w v then
            pure (some (.running { st.setReg d v with pc := st.pc + 1, steps := st.steps + 1 }))
          else pure none
      | .load d base off =>
          let v := st.mem (st.reg base + off)
          pure (some (.running { st.setReg d v with pc := st.pc + 1, steps := st.steps + 1 }))
      | .store base off val =>
          let st' := st.writeMem (st.reg base + off) (st.reg val)
          pure (some (.running { st' with pc := st.pc + 1, steps := st.steps + 1 }))
      | .alloc d nReg =>
          let n := st.reg nReg
          let ptr := st.hp
          pure (some (.running
            { st.setReg d ptr with pc := st.pc + 1, hp := ptr + n, steps := st.steps + 1 }))
      | .jmp tgt =>
          pure (some (.running { st with pc := tgt, steps := st.steps + 1 }))
      | .brEq a b tgt =>
          let pc' := if st.reg a = st.reg b then tgt else st.pc + 1
          pure (some (.running { st with pc := pc', steps := st.steps + 1 }))
      | .brLt a b tgt =>
          let pc' := if st.reg a < st.reg b then tgt else st.pc + 1
          pure (some (.running { st with pc := pc', steps := st.steps + 1 }))
      | .call fnId frameOff =>
          pure (some (.running (vmCallEnter fnId frameOff st)))
      | .ret =>
          match st.callStack with
          | [] => pure none
          | (retFn, retPC, oldFP) :: rest =>
              pure (some (.running { st with
                curFn := retFn
                pc := retPC
                fp := oldFP
                callStack := rest
                steps := st.steps + 1 }))
      | .rand d boundReg => do
          let bound := st.reg boundReg
          let v ← (query (spec := unifSpec + W) (.inl bound) :
            OracleComp (unifSpec + W) (Fin (bound + 1)))
          pure (some (.running { st.setReg d v.val with pc := st.pc + 1, steps := st.steps + 1 }))
      | .query ptrReg lenReg outReg outLenReg =>
          (vmQueryStep (W := W) w ptrReg lenReg outReg outLenReg st) >>= fun r =>
            pure (r.map VMResult.running)
      | .yieldAdv =>
          pure (some (.yielded { st with
            pc := st.pc + 1
            advSite := st.reg 0
            qPtr := st.reg 1
            qLen := st.reg 2
            outPtr := st.reg 3
            outLen := st.reg 4
            steps := st.steps + 1 }))
      | .bulk op dstReg srcReg lenReg =>
          pure (some (.running (vmBulkState op dstReg srcReg lenReg st)))
      | .stop kind ptrReg lenReg =>
          let ptr := st.reg ptrReg
          let len := st.reg lenReg
          let st' := { st with
            steps := st.steps + 1
            bulkWords := st.bulkWords + wordsFor w len }
          match kind with
          | .halt => pure (some (.halted st' ptr len))
          | .pause => pure (some (.paused st' ptr len))

/-- Execute up to `fuel` VM steps from `st`, stopping early on fault, `halted`, `paused`, or
`yielded`. With `fuel = 0`, returns `some (.running st)`. -/
@[expose] def vmRun {ι : Type} {W : OracleSpec ι}
    [BitCodec W.Domain] [BitCodec (Σ q : W.Domain, W.Range q)]
    (w : Nat) (prog : VMProg) :
    Nat → VMState → OracleComp (unifSpec + W) (Option VMResult)
  | 0, st => pure (some (.running st))
  | fuel + 1, st => do
      match ← vmStep (W := W) w prog st with
      | none => pure none
      | some (.running st') => vmRun (W := W) w prog fuel st'
      | some res => pure (some res)

/-! ## 5. Basic Algebraic Lemmas -/

theorem vmRun_zero {ι : Type} {W : OracleSpec ι}
    [BitCodec W.Domain] [BitCodec (Σ q : W.Domain, W.Range q)]
    (w : Nat) (prog : VMProg) (st : VMState) :
    vmRun (W := W) w prog 0 st = pure (some (.running st)) := rfl

theorem vmRun_succ {ι : Type} {W : OracleSpec ι}
    [BitCodec W.Domain] [BitCodec (Σ q : W.Domain, W.Range q)]
    (w : Nat) (prog : VMProg) (fuel : Nat) (st : VMState) :
    vmRun (W := W) w prog (fuel + 1) st =
      (vmStep (W := W) w prog st) >>= fun
        | none => pure none
        | some (.running st') => vmRun (W := W) w prog fuel st'
        | some res => pure (some res) := rfl

theorem vmRun_add {ι : Type} {W : OracleSpec ι}
    [BitCodec W.Domain] [BitCodec (Σ q : W.Domain, W.Range q)]
    (w : Nat) (prog : VMProg) (m n : Nat) (st : VMState) :
    vmRun (W := W) w prog (m + n) st =
      (vmRun (W := W) w prog m st) >>= fun
        | none => pure none
        | some (.running st') => vmRun (W := W) w prog n st'
        | some res => pure (some res) := by
  induction m generalizing st with
  | zero =>
      simp [vmRun_zero]
  | succ m ih =>
      rw [Nat.succ_add, vmRun_succ, vmRun_succ, bind_assoc]
      congr 1
      funext r
      cases r with
      | none => simp
      | some res =>
          cases res with
          | running st' => exact ih st'
          | halted _ _ _ => simp
          | paused _ _ _ => simp
          | yielded _ => simp

end Computational.Proofs.WordRAMVM.ISA
