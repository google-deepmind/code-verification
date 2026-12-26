/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import ProofLib.Arm64
public import ProofLib.Core.V4.Core.IR
public import ProofLib.Core.V4.WP.Refinement
public import ProofLib.Arm64.V4.Arm64V4Arch
public import LibsignalBinary.Proofs.Crypto.MlKem.KeccakNeonDefs -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Crypto.MlKem.KeccakNeonPermuteBase -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Crypto.MlKem.KeccakNeonPermute -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Crypto.MlKem.KeccakNeon72Pad -- proof-setup: allow-public-import
import ProofLib.Arm64.V5
import ProofLib.Arm64.V4.Arm64WpSteps
import ProofLib.Arm64.IPM

/-!
# Reflective Straight-Line V5 Block Simulator for NEON Keccak (`KeccakNeonBlockSim`)

Computational-reflection symbolic executor for straight-line V5 `V4Fn` blocks (and `.br` chains)
across `keccak2<136, 0x06>`, `keccak2<136, 0x1f>`, and `keccak2<72, 0x06>` (zeroing, lane
loads/stores, final-block padding + rate XOR, `ld2` deinterleaving, and output squeezing),
discharging 40–220 op blocks via `decide +kernel` (`LibsignalBinary`).
-/

set_option autoImplicit false

public section

namespace LibsignalBinary.Proofs.Crypto.MlKem.KeccakNeonBlockSim

open Arm64 (leBytes64 leBytes128 word64OfBytesLE word128OfBytesLE)
open Arm64.Process (ProcessOutcome)
open AtomSep (
  Dfrac SepProp Entails emp ptsTo ptsToUninit ptsTo_append ptsToUninit_add
  sepConj_assoc sepConj_comm sepConj_emp
)
open ProofLib.V4 (
  BlockId AllocaId VarId RawId CorePureOp Op Term V4Block V4Fn Val
  envGet envGetList evalCorePureOp evalCmpPred evalOvfPred wpOps wpTerm wpBlockTerm
)
open ProofLib.Arm64.V4 (
  Arm64EnvCtx Arm64CallCfg arm64V4Arch arm64RawTable SimdRawKey arm64RawSimdEval evalSimdThreeSameVal
)
open LibsignalBinary.Proofs.HookDischarge.CryptoMlKem.Spec.Keccak (
  KeccakState keccakZeroState keccakExtractRate unpackLane64
)
open LibsignalBinary.Proofs.Crypto.MlKem.KeccakNeonDefs (
  keccakXorBlock dualLane dualLane_zero packDualState
)
open LibsignalBinary.Proofs.Crypto.MlKem.KeccakNeonPermuteBase (
  keccakLastBlock keccakLastBlock_length
)
open LibsignalBinary.Proofs.Crypto.MlKem.KeccakNeonPermute (
  KParamDesc KExitDesc evalLoopParams evalLoopExitArgs
  scratchSlot128 ptsTo_to_scratchSlot128 scratchSlot128_bupd_uninit loopSlotsProp
)
open LibsignalBinary.Proofs.Crypto.MlKem.KeccakNeon72Pad (
  padPreLast padPreLast_length padPreLast_or_eq_keccakLastBlock word128OfBytesLE_padPreLast_take
  ptsTo_split_drop dualLane_keccakXorBlock_ge xor_zip1_dualLane_comm xor_zip2_dualLane
  xor_ld1_dualLane_comm ld2_2d_s0_eq_zip1 ld2_2d_s1_eq_zip2 zip_dualLanes_eq uninit16_elim_scratch
  leBytes128_zero_eq leBytes64_zero_eq
)

/-! ## 1. Generic `ptsToUninit` Chunks & Rate-Parametric Tail Merge -/

theorem ipm_cut (P : SepProp) {Q : SepProp} : (P ∗ (P -∗ Q)) ⊢ Q := by
  ipm enter as [hp, hq]; ipm goal apply hyp hq; ipm goal exact hp

/-- Contiguous list of `ptsToUninit` chunks starting at `base + off`. -/
@[expose] def uninitChunks (base : BitVec 64) (off : Nat) : List Nat → SepProp
  | [] => emp
  | [n] => ptsToUninit (base + BitVec.ofNat 64 off) n
  | n :: m :: rest =>
    ptsToUninit (base + BitVec.ofNat 64 off) n ∗ uninitChunks base (off + n) (m :: rest)

theorem ptsToUninit_eq_chunks (base : BitVec 64) (off : Nat) :
    ∀ (sizes : List Nat), sizes ≠ [] → sizes.sum ≤ 2 ^ 64 →
      ptsToUninit (base + BitVec.ofNat 64 off) sizes.sum = uninitChunks base off sizes
  | [], hne, _ => absurd rfl hne
  | [_], _, _ => by simp [uninitChunks]
  | n :: m :: rest, _, hsum => by
    have h1 : n + (m :: rest).sum ≤ 2 ^ 64 := by simpa [List.sum_cons] using hsum
    rw [show (n :: m :: rest).sum = n + (m :: rest).sum from rfl,
      ptsToUninit_add h1, AtomSep.atomAddr_add_off_add,
      ptsToUninit_eq_chunks base (off + n) (m :: rest) (List.cons_ne_nil _ _) (by omega)]
    rfl

private theorem pad1Pre_length_eq {rateLanes : Nat} (hr : 1 ≤ rateLanes) (ds : BitVec 8)
    (msg : List (BitVec 8)) :
    let rateBytes := 8 * rateLanes
    (padPreLast rateBytes ds (msg.drop ((msg.length / rateBytes) * rateBytes))).length = rateBytes := by
  dsimp only
  have hdiv : (msg.length / (8 * rateLanes)) * (8 * rateLanes) + msg.length % (8 * rateLanes) = msg.length := by
    have := Nat.div_add_mod msg.length (8 * rateLanes); rw [Nat.mul_comm] at this; exact this
  exact padPreLast_length ds _ (by
    rw [show (msg.drop _).length = msg.length % (8 * rateLanes) by simp; omega]
    exact Nat.mod_lt _ (by omega))

private theorem pad_merge_tail8_rate {rateLanes : Nat} (hr1 : 1 ≤ rateLanes)
    (hr2 : rateLanes ≤ 25) (pad : BitVec 64) {ds : BitVec 8}
    (hds : ds &&& 0x80#8 = 0#8) (msg : List (BitVec 8)) :
    let rateBytes := 8 * rateLanes
    let lastOff := 8 * (rateLanes - 1)
    let rem := msg.drop ((msg.length / rateBytes) * rateBytes)
    let pre := padPreLast rateBytes ds rem
    (ptsTo pad .full ((pre.take (rateBytes - 1)).drop lastOff) ∗
     ptsTo (pad + 7#64) .full [pre.getD (rateBytes - 1) 0#8 ||| 0x80#8]) =
    ptsTo pad .full (leBytes64 (word64OfBytesLE (keccakLastBlock rateBytes ds msg) lastOff)) := by
  dsimp only
  set rateBytes := 8 * rateLanes
  set lastOff := 8 * (rateLanes - 1)
  set pre := padPreLast rateBytes ds (msg.drop ((msg.length / rateBytes) * rateBytes))
  have hpre_len : pre.length = rateBytes := pad1Pre_length_eq hr1 ds msg
  have h7 : ((pre.take (rateBytes - 1)).drop lastOff).length = 7 := by simp [hpre_len]; omega
  rw [show pad + 7#64 = pad + BitVec.ofNat 64 ((pre.take (rateBytes - 1)).drop lastOff).length by
      rw [h7], ← ptsTo_append (by simp [h7])]
  congr 1
  have hblk_len := keccakLastBlock_length rateBytes ds msg
  conv =>
    rhs
    rw [AtomSep.Pure.leBytes64_word64OfBytesLE (by omega),
      List.take_of_length_le (by rw [List.length_drop, hblk_len]; omega),
      ← padPreLast_or_eq_keccakLastBlock (rateBytes := rateBytes) (by omega) hds msg]
  exact (List.drop_append_of_le_length (by rw [List.length_take, hpre_len]; omega)).symm

/-! ## 2. Symbolic Value, Memory-Slot, & V5 `Op` Stepper -/

/-- Named base pointer for symbolic memory addresses. -/
inductive BBase where
  | ab0
  | pass (idx : Nat)

@[expose] def BBase.beq : BBase → BBase → Bool
  | .ab0, .ab0 => true
  | .pass i, .pass j => i == j
  | _, _ => false

instance : BEq BBase := ⟨BBase.beq⟩

instance : LawfulBEq BBase where
  eq_of_beq {a b} h := by cases a <;> cases b <;> simp [BEq.beq, BBase.beq] at h ⊢; exact h
  rfl {a} := by cases a <;> simp [BEq.beq, BBase.beq]

/-- Symbolic 128-bit NEON vector expression in non-permute Keccak blocks. -/
inductive B128 where
  | zero
  | lane (i : Nat)
  | xored (i : Nat)
  | blk (is1 : Bool) (off : Nat)
  | zip (isHi : Bool) (off : Nat)
  | blk0Tail
  | ld1Tail
  | sqz (is1 : Bool) (pair : Nat)

@[expose] def B128.beq : B128 → B128 → Bool
  | .zero, .zero | .blk0Tail, .blk0Tail | .ld1Tail, .ld1Tail => true
  | .lane i, .lane j | .xored i, .xored j => i == j
  | .blk b1 o1, .blk b2 o2 | .zip b1 o1, .zip b2 o2 | .sqz b1 o1, .sqz b2 o2 =>
    b1 == b2 && o1 == o2
  | _, _ => false

instance : BEq B128 := ⟨B128.beq⟩

instance : LawfulBEq B128 where
  eq_of_beq {a b} h := by cases a <;> cases b <;> simp [BEq.beq, B128.beq] at h ⊢ <;> exact h
  rfl {a} := by cases a <;> simp [BEq.beq, B128.beq]

/-- Symbolic V5 SSA value. -/
inductive BVal where
  | ptr (base : BBase) (off : BitVec 64)
  | const64 (v : BitVec 64)
  | const32 (v : BitVec 32)
  | const8 (v : BitVec 8)
  | rcBase
  | pass (idx : Nat)
  | passAdd (idx : Nat) (c : BitVec 64)
  | passSub (idx : Nat) (c : BitVec 64) (qIdx : Nat)
  | cmpEqSub (idx : Nat) (c : BitVec 64) (qIdx : Nat)
  | cmpNeSub (idx : Nat) (c : BitVec 64) (qIdx : Nat)
  | cmpSltSub (idx : Nat) (c : BitVec 64) (qIdx : Nat)
  | cmpUgeSub (idx : Nat) (c : BitVec 64) (qIdx : Nat)
  | ovfSub (idx : Nat) (c : BitVec 64) (qIdx : Nat)
  | pad1Byte8
  | pad1Byte64
  | pad1Byte32
  | pad1ByteOr80_32
  | pad1ByteOr80_64
  | pad1ByteOr80_8
  | blk0Tail64
  | blk1Tail64
  | v128 (e : B128)

@[expose] def BVal.beq : BVal → BVal → Bool
  | .ptr b1 o1, .ptr b2 o2 => b1 == b2 && o1 == o2
  | .const64 v1, .const64 v2 => v1 == v2
  | .const32 v1, .const32 v2 => v1 == v2
  | .const8 v1, .const8 v2 => v1 == v2
  | .rcBase, .rcBase => true
  | .pass i1, .pass i2 => i1 == i2
  | .passAdd i1 c1, .passAdd i2 c2 => i1 == i2 && c1 == c2
  | .passSub i1 c1 q1, .passSub i2 c2 q2
  | .cmpEqSub i1 c1 q1, .cmpEqSub i2 c2 q2
  | .cmpNeSub i1 c1 q1, .cmpNeSub i2 c2 q2
  | .cmpSltSub i1 c1 q1, .cmpSltSub i2 c2 q2
  | .cmpUgeSub i1 c1 q1, .cmpUgeSub i2 c2 q2
  | .ovfSub i1 c1 q1, .ovfSub i2 c2 q2 => i1 == i2 && c1 == c2 && q1 == q2
  | .pad1Byte8, .pad1Byte8 | .pad1Byte64, .pad1Byte64 | .pad1Byte32, .pad1Byte32
  | .pad1ByteOr80_32, .pad1ByteOr80_32 | .pad1ByteOr80_64, .pad1ByteOr80_64
  | .pad1ByteOr80_8, .pad1ByteOr80_8 | .blk0Tail64, .blk0Tail64 | .blk1Tail64, .blk1Tail64 => true
  | .v128 e1, .v128 e2 => e1 == e2
  | _, _ => false

instance : BEq BVal := ⟨BVal.beq⟩

instance : LawfulBEq BVal where
  eq_of_beq {a b} h := by
    change BVal.beq a b = true at h
    cases a <;> cases b <;> simp only [BVal.beq, Bool.and_eq_true, beq_iff_eq] at h <;>
      first | exact False.elim (Bool.noConfusion h) | simp [h]
  rfl {a} := by
    change BVal.beq a a = true
    cases a <;> simp only [BVal.beq, beq_self_eq_true, Bool.and_self]

/-- Symbolic memory slot contents at `(base, off)`. -/
inductive BSlot where
  | q128 (e : B128)
  | scr
  | u16
  | u8
  | z8
  | d64 (is1 : Bool)
  | ro64 (idx : Nat)
  | full64 (idx : Nat)
  | pad1PreTail

@[expose] def BSlot.beq : BSlot → BSlot → Bool
  | .q128 e1, .q128 e2 => e1 == e2
  | .scr, .scr | .u16, .u16 | .u8, .u8 | .z8, .z8 | .pad1PreTail, .pad1PreTail => true
  | .d64 b1, .d64 b2 => b1 == b2
  | .ro64 i1, .ro64 i2 | .full64 i1, .full64 i2 => i1 == i2
  | _, _ => false

instance : BEq BSlot := ⟨BSlot.beq⟩

instance : LawfulBEq BSlot where
  eq_of_beq {a b} h := by
    change BSlot.beq a b = true at h
    cases a <;> cases b <;> simp only [BSlot.beq, beq_iff_eq] at h <;>
      first | exact False.elim (Bool.noConfusion h) | simp [h]
  rfl {a} := by
    change BSlot.beq a a = true
    cases a <;> simp only [BSlot.beq, beq_self_eq_true]

/-- Concrete semantic parameters shared across a simulated block. -/
structure BSemCtx where
  rateLanes : Nat
  ds : BitVec 8
  ab0 : BitVec 64
  rcBase : BitVec 64
  dqDesc : Dfrac
  s0 : KeccakState
  s1 : KeccakState
  msg0 : List (BitVec 8)
  msg1 : List (BitVec 8)
  pass64 : List (BitVec 64)

@[expose] def BSemCtx.rateBytes (c : BSemCtx) : Nat := 8 * c.rateLanes
@[expose] def BSemCtx.lastOff (c : BSemCtx) : Nat := 8 * (c.rateLanes - 1)
@[expose] def BSemCtx.blk0 (c : BSemCtx) : List (BitVec 8) :=
  keccakLastBlock c.rateBytes c.ds c.msg0
@[expose] def BSemCtx.blk1 (c : BSemCtx) : List (BitVec 8) :=
  keccakLastBlock c.rateBytes c.ds c.msg1
@[expose] def BSemCtx.pad1Pre (c : BSemCtx) : List (BitVec 8) :=
  padPreLast c.rateBytes c.ds (c.msg1.drop ((c.msg1.length / c.rateBytes) * c.rateBytes))
@[expose] def BSemCtx.s0' (c : BSemCtx) : KeccakState := keccakXorBlock c.rateLanes c.s0 c.blk0
@[expose] def BSemCtx.s1' (c : BSemCtx) : KeccakState := keccakXorBlock c.rateLanes c.s1 c.blk1

@[expose] def BBase.denote (c : BSemCtx) : BBase → BitVec 64
  | .ab0 => c.ab0
  | .pass i => c.pass64.getD i 0#64

@[expose] def B128.denote (c : BSemCtx) : B128 → BitVec 128
  | .zero => 0#128
  | .lane i => dualLane c.s0 c.s1 i
  | .xored i => dualLane c.s0' c.s1' i
  | .blk false off => word128OfBytesLE c.blk0 off
  | .blk true off => word128OfBytesLE c.blk1 off
  | .zip isHi off =>
    AtomSep.evalSimdPermuteVal true 3#2 (if isHi then 7#3 else 3#3)
      (word128OfBytesLE c.blk0 off) (word128OfBytesLE c.blk1 off)
  | .blk0Tail => (word64OfBytesLE c.blk0 c.lastOff).zeroExtend 128
  | .ld1Tail =>
    Arm64.setSimdLane ((word64OfBytesLE c.blk0 c.lastOff).zeroExtend 128) 64 1
      ((word64OfBytesLE c.blk1 c.lastOff).zeroExtend 128)
  | .sqz is1 p =>
    AtomSep.evalSimdPermuteVal true 3#2 (if is1 then 7#3 else 3#3)
      (dualLane c.s0 c.s1 (2 * p)) (dualLane c.s0 c.s1 (2 * p + 1))

@[expose] def BVal.denote (c : BSemCtx) : BVal → Val
  | .ptr b off => .int .w64 (b.denote c + off)
  | .const64 v => .int .w64 v
  | .const32 v => .int .w32 v
  | .const8 v => .int .w8 v
  | .rcBase => .int .w64 c.rcBase
  | .pass i => .int .w64 (c.pass64.getD i 0#64)
  | .passAdd i k => .int .w64 (c.pass64.getD i 0#64 + k)
  | .passSub i k q => .int .w64 ((c.pass64.getD i 0#64 + k) - c.pass64.getD q 0#64)
  | .cmpEqSub i k q => .bool ((c.pass64.getD i 0#64 + k) == c.pass64.getD q 0#64)
  | .cmpNeSub i k q => .bool ((c.pass64.getD i 0#64 + k) != c.pass64.getD q 0#64)
  | .cmpSltSub i k q =>
    .bool (evalCmpPred .slt .w64 ((c.pass64.getD i 0#64 + k) - c.pass64.getD q 0#64) 0#64)
  | .cmpUgeSub i k q =>
    .bool (evalCmpPred .uge .w64 (c.pass64.getD i 0#64 + k) (c.pass64.getD q 0#64))
  | .ovfSub i k q =>
    .bool (evalOvfPred .subS .w64 (c.pass64.getD i 0#64 + k) (c.pass64.getD q 0#64))
  | .pad1Byte8 => .int .w8 (c.pad1Pre.getD (c.rateBytes - 1) 0#8)
  | .pad1Byte64 => .int .w64 ((c.pad1Pre.getD (c.rateBytes - 1) 0#8).zeroExtend 64)
  | .pad1Byte32 => .int .w32 ((c.pad1Pre.getD (c.rateBytes - 1) 0#8).zeroExtend 32)
  | .pad1ByteOr80_32 => .int .w32 (((c.pad1Pre.getD (c.rateBytes - 1) 0#8).zeroExtend 32) ||| 0x80#32)
  | .pad1ByteOr80_64 =>
    .int .w64 ((((c.pad1Pre.getD (c.rateBytes - 1) 0#8).zeroExtend 32) ||| 0x80#32).zeroExtend 64)
  | .pad1ByteOr80_8 => .int .w8 (c.pad1Pre.getD (c.rateBytes - 1) 0#8 ||| 0x80#8)
  | .blk0Tail64 => .int .w64 (word64OfBytesLE c.blk0 c.lastOff)
  | .blk1Tail64 => .int .w64 (word64OfBytesLE c.blk1 c.lastOff)
  | .v128 e => .v128 (e.denote c)

@[expose] def BSlot.denote (c : BSemCtx) (addr : BitVec 64) : BSlot → SepProp
  | .q128 e => ptsTo addr .full (leBytes128 (e.denote c))
  | .scr => scratchSlot128 addr
  | .u16 => ptsToUninit addr 16
  | .u8 => ptsToUninit addr 8
  | .z8 => ptsTo addr .full (List.replicate 8 0#8)
  | .d64 false => ptsTo addr .full (leBytes64 (word64OfBytesLE c.blk0 c.lastOff))
  | .d64 true => ptsTo addr .full (leBytes64 (word64OfBytesLE c.blk1 c.lastOff))
  | .ro64 i => ptsTo addr c.dqDesc (leBytes64 (c.pass64.getD i 0#64))
  | .full64 i => ptsTo addr .full (leBytes64 (c.pass64.getD i 0#64))
  | .pad1PreTail =>
    ptsTo addr .full ((c.pad1Pre.take (c.rateBytes - 1)).drop c.lastOff) ∗
    ptsTo (addr + 7#64) .full [c.pad1Pre.getD (c.rateBytes - 1) 0#8]

@[expose] def bSlotsProp (c : BSemCtx) : List (BBase × BitVec 64 × BSlot) → SepProp
  | [] => emp
  | (b, off, s) :: rest => s.denote c (b.denote c + off) ∗ bSlotsProp c rest

theorem bSlotsProp_append (c : BSemCtx) (xs ys : List (BBase × BitVec 64 × BSlot)) :
    bSlotsProp c (xs ++ ys) = (bSlotsProp c xs ∗ bSlotsProp c ys) := by
  induction xs with
  | nil => rw [List.nil_append, bSlotsProp, sepConj_comm, sepConj_emp]
  | cons hd tl ih => rcases hd with ⟨b, off, s⟩; simp only [List.cons_append, bSlotsProp, ih, sepConj_assoc]

@[expose] def bEnvGet : List BVal → Nat → BVal
  | [], _ => .const64 0#64
  | v :: _, 0 => v
  | _ :: rest, i + 1 => bEnvGet rest i

private theorem denote_bEnvGet (c : BSemCtx) (env : List BVal) (i : Nat) :
    envGet (env.map (BVal.denote c)) i = (bEnvGet env i).denote c := by
  induction env generalizing i with
  | nil => rfl
  | cons _ _ ih => cases i with | zero => rfl | succ j => exact ih j

private theorem map_bEnvGet_eq (c : BSemCtx) (env : List BVal) (idxs : List Nat) :
    (idxs.map (bEnvGet env)).map (BVal.denote c) = envGetList (env.map (BVal.denote c)) idxs := by
  induction idxs with
  | nil => rfl
  | cons _ _ ih => simp only [List.map_cons, envGetList, ih, denote_bEnvGet]

@[expose] def combineXorLane (rateLanes : Nat) (isZero : Bool) (i : Nat) : B128 → Option B128
  | .zip isHi off =>
    if isZero then
      let k := 2 * (off / 16) + if isHi then 1 else 0
      if k < rateLanes && 16 * (off / 16) == off then some (.xored k) else none
    else if i < rateLanes && 16 * (i / 2) == off && (i % 2 == 1) == isHi then some (.xored i) else none
  | .ld1Tail =>
    if isZero then if 1 ≤ rateLanes then some (.xored (rateLanes - 1)) else none
    else if i + 1 == rateLanes then some (.xored i) else none
  | _ => none

@[expose] def combineXor (rateLanes : Nat) (isZero : Bool := false) : B128 → B128 → Option B128
  | .lane i, b => combineXorLane rateLanes isZero i b
  | a, .lane i => combineXorLane rateLanes isZero i a
  | .zero, b => if isZero then combineXorLane rateLanes true 0 b else none
  | a, .zero => if isZero then combineXorLane rateLanes true 0 a else none
  | _, _ => none

@[expose] def isZero64 : BVal → Bool | .const64 v => v == 0#64 | _ => false

@[expose] def isI64Val : BVal → Bool
  | .ptr _ _ | .const64 _ | .rcBase | .pass _ | .passAdd _ _ | .passSub _ _ _
  | .pad1Byte64 | .pad1ByteOr80_64 | .blk0Tail64 | .blk1Tail64 => true
  | _ => false

@[expose] def simBlockPure (op : CorePureOp) (args : List BVal) : Option BVal :=
  match op with
  | .allocaAddr slot n =>
    if slot == 0 && args.isEmpty then some (.ptr .ab0 (BitVec.ofInt 64 n)) else none
  | .symAddr s n =>
    if s == 0 && n == 0 && args.isEmpty then some .rcBase else none
  | .const .w64 v => if args.isEmpty then some (.const64 v) else none
  | .const .w32 v => if args.isEmpty then some (.const32 v) else none
  | .const .w8 v => if args.isEmpty then some (.const8 v) else none
  | .const128 v => if v == 0#128 && args.isEmpty then some (.v128 .zero) else none
  | .bin .add .w64 =>
    match args with
    | [.ptr b off, .const64 k] | [.const64 k, .ptr b off] => some (.ptr b (off + k))
    | [.const64 a, .const64 b] => some (.const64 (a + b))
    | [.pass i, .const64 k] | [.const64 k, .pass i] =>
      some (if k == 0#64 then .pass i else .passAdd i k)
    | [.passAdd i a, .const64 k] | [.const64 k, .passAdd i a] => some (.passAdd i (a + k))
    | _ => none
  | .bin .sub .w64 =>
    match args with
    | [.ptr b off, .const64 k] => some (.ptr b (off - k))
    | [.const64 a, .const64 b] => some (.const64 (a - b))
    | [.passAdd i k, .pass q] => some (.passSub i k q)
    | [.pass i, .pass q] => some (.passSub i 0#64 q)
    | _ => none
  | .bin .or .w64 =>
    match args with
    | [a, b] =>
      if isZero64 a && isI64Val b then some b
      else if isZero64 b && isI64Val a then some a else none
    | _ => none
  | .bin .or .w32 =>
    match args with
    | [.pad1Byte32, .const32 k] | [.const32 k, .pad1Byte32] =>
      if k == 0x80#32 then some .pad1ByteOr80_32 else none
    | [.const32 a, .const32 b] => some (.const32 (a ||| b))
    | _ => none
  | .zext .w8 .w64 =>
    match args with
    | [.pad1Byte8] => some .pad1Byte64
    | [.const8 v] => some (.const64 (v.zeroExtend 64))
    | _ => none
  | .trunc .w64 .w32 =>
    match args with
    | [.pad1Byte64] => some .pad1Byte32
    | [.const64 v] => some (.const32 (v.truncate 32))
    | _ => none
  | .zext .w32 .w64 =>
    match args with
    | [.pad1ByteOr80_32] => some .pad1ByteOr80_64
    | [.const32 v] => some (.const64 (v.zeroExtend 64))
    | _ => none
  | .trunc .w64 .w8 =>
    match args with
    | [.pad1ByteOr80_64] => some .pad1ByteOr80_8
    | [.const64 v] => some (.const8 (v.truncate 8))
    | _ => none
  | .cmp .eq .w64 =>
    match args with
    | [.passSub i k q, .const64 z] | [.const64 z, .passSub i k q] =>
      if z == 0#64 then some (.cmpEqSub i k q) else none
    | [.passAdd i k, .pass q] | [.pass q, .passAdd i k] => some (.cmpEqSub i k q)
    | _ => none
  | .cmp .ne .w64 =>
    match args with
    | [.passSub i k q, .const64 z] | [.const64 z, .passSub i k q] =>
      if z == 0#64 then some (.cmpNeSub i k q) else none
    | [.passAdd i k, .pass q] | [.pass q, .passAdd i k] => some (.cmpNeSub i k q)
    | _ => none
  | .cmp .slt .w64 =>
    match args with
    | [.passSub i k q, .const64 z] => if z == 0#64 then some (.cmpSltSub i k q) else none
    | _ => none
  | .cmp .uge .w64 =>
    match args with
    | [.passAdd i k, .pass q] => some (.cmpUgeSub i k q)
    | _ => none
  | .ovf .subS .w64 =>
    match args with
    | [.passAdd i k, .pass q] => some (.ovfSub i k q)
    | _ => none
  | .boolNot =>
    match args with
    | [.cmpEqSub i k q] => some (.cmpNeSub i k q)
    | [.cmpNeSub i k q] => some (.cmpEqSub i k q)
    | _ => none
  | _ => none

@[expose] def simBlockRaw (rateLanes : Nat) (isZero : Bool) (r : RawId) (args : List BVal) :
    Option BVal :=
  if r == 0x103 then
    match args with | [.blk0Tail64] => some (.v128 .blk0Tail) | _ => none
  else if r == 0x383 then
    match args with | [.v128 a, .v128 b] => (combineXor rateLanes isZero a b).map .v128 | _ => none
  else if r == 0x83b || r == 0x83f then
    let isHi := r == 0x83f
    match args with
    | [.v128 (.blk false off1), .v128 (.blk true off2)] =>
      if off1 == off2 then some (.v128 (.zip isHi off1)) else none
    | [.v128 (.lane i), .v128 (.lane j)] =>
      if i % 2 == 0 && j == i + 1 then some (.v128 (.sqz isHi (i / 2))) else none
    | _ => none
  else if r == 0xa31 then
    match args with | [.v128 .blk0Tail, .blk1Tail64] => some (.v128 .ld1Tail) | _ => none
  else if r == 0xb70 || r == 0xb71 then
    let isHi := r == 0xb71
    match args with
    | [.v128 (.lane i), .v128 (.lane j)] =>
      if i % 2 == 0 && j == i + 1 then some (.v128 (.sqz isHi (i / 2))) else none
    | _ => none
  else none

private theorem isZero64_eq (c : BSemCtx) {v : BVal} (hv : isZero64 v = true) :
    v.denote c = .int .w64 0#64 := by
  cases v with | const64 _ => simp only [isZero64, beq_iff_eq] at hv; subst hv; rfl | _ => cases hv

private theorem isI64Val_eq (c : BSemCtx) {v : BVal} (hv : isI64Val v = true) :
    ∃ x : BitVec 64, v.denote c = .int .w64 x := by
  cases v with
  | ptr _ _ | const64 _ | rcBase | pass _ | passAdd _ _ | passSub _ _ _
  | pad1Byte64 | pad1ByteOr80_64 | blk0Tail64 | blk1Tail64 => exact ⟨_, rfl⟩
  | _ => cases hv

private theorem bv64_sub_zero_iff (a b : BitVec 64) : (a - b = 0#64) ↔ (a = b) :=
  ⟨fun hs => by have := congrArg (· + b) hs; simpa [BitVec.sub_add_cancel] using this,
   fun h => by subst h; simp⟩

private theorem dualLane_eq_of_isZero (c : BSemCtx) {isZero : Bool}
    (hz : isZero = true → c.s0 = keccakZeroState ∧ c.s1 = keccakZeroState)
    (i j : Nat) (h : (i == j || isZero) = true) :
    dualLane c.s0 c.s1 i = dualLane c.s0 c.s1 j := by
  rcases Bool.or_eq_true_iff.mp h with hij | hiz
  · rw [eq_of_beq hij]
  · rcases hz hiz with ⟨hs0, hs1⟩; simp [hs0, hs1]

private theorem combineXorLane_sound (c : BSemCtx) (hr : c.rateLanes ≤ 25) {isZero : Bool}
    (hz : isZero = true → c.s0 = keccakZeroState ∧ c.s1 = keccakZeroState)
    (i : Nat) {b res : B128} (h : combineXorLane c.rateLanes isZero i b = some res) :
    (B128.lane i).denote c ^^^ b.denote c = res.denote c := by
  cases b with
  | zip isHi off =>
    dsimp only [combineXorLane] at h
    cases isZero <;> simp only [Bool.false_eq_true, ↓reduceIte] at h
    · split at h; swap; · cases h
      rename_i hc; cases h
      dsimp only [B128.denote, BSemCtx.s0', BSemCtx.s1']; cases isHi
      · simp only [Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq, beq_eq_false_iff_ne] at hc
        exact xor_zip1_dualLane_comm hr c.s0 c.s1 c.blk0 c.blk1 off i (by omega) hc.1.1
      · simp only [Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at hc
        exact xor_zip2_dualLane hr c.s0 c.s1 c.blk0 c.blk1 off i (by omega) hc.1.1
    · cases isHi <;> simp only [Bool.false_eq_true, ↓reduceIte] at h <;> (split at h; swap; · cases h)
      · rename_i hc; cases h
        simp only [Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at hc
        dsimp only [B128.denote, BSemCtx.s0', BSemCtx.s1']
        rw [dualLane_eq_of_isZero c hz i (2 * (off / 16) + 0) (by simp)]
        exact xor_zip1_dualLane_comm hr c.s0 c.s1 c.blk0 c.blk1 off _ (by omega) hc.1
      · rename_i hc; cases h
        simp only [Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at hc
        dsimp only [B128.denote, BSemCtx.s0', BSemCtx.s1']
        rw [dualLane_eq_of_isZero c hz i (2 * (off / 16) + 1) (by simp)]
        exact xor_zip2_dualLane hr c.s0 c.s1 c.blk0 c.blk1 off _ (by omega) hc.1
  | ld1Tail =>
    dsimp only [combineXorLane] at h
    cases isZero <;> simp only [Bool.false_eq_true, ↓reduceIte] at h <;> (split at h; swap; · cases h)
    · rename_i hc; simp only [beq_iff_eq] at hc; cases h
      exact xor_ld1_dualLane_comm hr c.s0 c.s1 c.blk0 c.blk1 c.lastOff i
        (by simp [BSemCtx.lastOff]; omega) (by omega)
    · rename_i hc; cases h
      dsimp only [B128.denote, BSemCtx.s0', BSemCtx.s1']
      rw [dualLane_eq_of_isZero c hz i (c.rateLanes - 1) (by simp)]
      exact xor_ld1_dualLane_comm hr c.s0 c.s1 c.blk0 c.blk1 c.lastOff (c.rateLanes - 1)
        (by simp [BSemCtx.lastOff]) (by omega)
  | _ => cases h

private theorem combineXor_sound (c : BSemCtx) (hr : c.rateLanes ≤ 25) {isZero : Bool}
    (hz : isZero = true → c.s0 = keccakZeroState ∧ c.s1 = keccakZeroState)
    {a b res : B128} (h : combineXor c.rateLanes isZero a b = some res) :
    a.denote c ^^^ b.denote c = res.denote c := by
  cases a with
  | lane i => exact combineXorLane_sound c hr hz i h
  | zero =>
    cases b with
    | lane i => rw [BitVec.xor_comm]; exact combineXorLane_sound c hr hz i h
    | zero => simp [combineXor, combineXorLane] at h
    | _ =>
      dsimp only [combineXor] at h; split at h; swap; · cases h
      rename_i hiz; rcases hz hiz with ⟨hs0, hs1⟩
      have hz0 : (B128.zero).denote c = (B128.lane 0).denote c := by simp [B128.denote, hs0, hs1]
      rw [hz0]; exact combineXorLane_sound c hr (isZero := true) (fun _ => ⟨hs0, hs1⟩) 0 h
  | _ =>
    cases b with
    | lane i => rw [BitVec.xor_comm]; exact combineXorLane_sound c hr hz i h
    | zero =>
      dsimp only [combineXor] at h; split at h; swap; · cases h
      rename_i hiz; rcases hz hiz with ⟨hs0, hs1⟩
      have hz0 : (B128.zero).denote c = (B128.lane 0).denote c := by simp [B128.denote, hs0, hs1]
      rw [BitVec.xor_comm, hz0]; exact combineXorLane_sound c hr (isZero := true) (fun _ => ⟨hs0, hs1⟩) 0 h
    | _ => cases h

private theorem simBlockPure_sound (c : BSemCtx)
    (symAddr : ProofLib.V4.SymId → BitVec 64) (ab : AllocaId → BitVec 64) (tls : BitVec 64)
    (hab0 : ab 0 = c.ab0) (hrc0 : symAddr 0 = c.rcBase)
    {op : CorePureOp} {args : List BVal} {res : BVal}
    (hsim : simBlockPure op args = some res) :
    evalCorePureOp symAddr ab tls op (args.map (BVal.denote c)) = res.denote c := by
  cases op with
  | allocaAddr slot n =>
    dsimp only [simBlockPure] at hsim; split at hsim; swap; · cases hsim
    rename_i hc; simp only [Bool.and_eq_true, beq_iff_eq, List.isEmpty_iff] at hc
    rcases hc with ⟨rfl, rfl⟩; cases hsim
    simp [evalCorePureOp, BVal.denote, BBase.denote, hab0]
  | symAddr s n =>
    dsimp only [simBlockPure] at hsim; split at hsim; swap; · cases hsim
    rename_i hc; simp only [Bool.and_eq_true, beq_iff_eq, List.isEmpty_iff] at hc
    rcases hc with ⟨⟨rfl, rfl⟩, rfl⟩; cases hsim
    simp [evalCorePureOp, BVal.denote, hrc0]
  | const w v =>
    cases w <;> simp only [simBlockPure] at hsim <;> try cases hsim
    all_goals (split at hsim; swap; · cases hsim)
    all_goals (rename_i hc; simp only [List.isEmpty_iff] at hc; subst hc; cases hsim; rfl)
  | const128 v =>
    dsimp only [simBlockPure] at hsim; split at hsim; swap; · cases hsim
    rename_i hc; simp only [Bool.and_eq_true, beq_iff_eq, List.isEmpty_iff] at hc
    rcases hc with ⟨rfl, rfl⟩; cases hsim; rfl
  | bin bop w =>
    cases bop <;> cases w <;> simp only [simBlockPure] at hsim <;> try cases hsim
    · match args, hsim with
      | [.ptr b off, .const64 k], h' =>
        cases h'; simp [evalCorePureOp, ProofLib.V4.evalBinOp, ProofLib.V4.argAt, ProofLib.V4.Val.asInt,
          BVal.denote, BitVec.add_assoc]
      | [.const64 k, .ptr b off], h' =>
        cases h'; simp [evalCorePureOp, ProofLib.V4.evalBinOp, ProofLib.V4.argAt, ProofLib.V4.Val.asInt,
          BVal.denote, BitVec.add_comm k, BitVec.add_assoc]
      | [.const64 a, .const64 b], h' => cases h'; rfl
      | [.pass i, .const64 k], h' =>
        cases h'; split
        · rename_i hk; rw [eq_of_beq hk]; simp [evalCorePureOp, ProofLib.V4.evalBinOp, ProofLib.V4.argAt,
            ProofLib.V4.Val.asInt, BVal.denote]
        · rfl
      | [.const64 k, .pass i], h' =>
        cases h'; split
        · rename_i hk; rw [eq_of_beq hk]; simp [evalCorePureOp, ProofLib.V4.evalBinOp, ProofLib.V4.argAt,
            ProofLib.V4.Val.asInt, BVal.denote]
        · simp [evalCorePureOp, ProofLib.V4.evalBinOp, ProofLib.V4.argAt, ProofLib.V4.Val.asInt,
            BVal.denote, BitVec.add_comm]
      | [.passAdd i a, .const64 k], h' =>
        cases h'; simp [evalCorePureOp, ProofLib.V4.evalBinOp, ProofLib.V4.argAt, ProofLib.V4.Val.asInt,
          BVal.denote, BitVec.add_assoc]
      | [.const64 k, .passAdd i a], h' =>
        cases h'; simp [evalCorePureOp, ProofLib.V4.evalBinOp, ProofLib.V4.argAt, ProofLib.V4.Val.asInt,
          BVal.denote, BitVec.add_comm k, BitVec.add_assoc]
    · match args, hsim with
      | [.ptr b off, .const64 k], h' =>
        cases h'
        simp [evalCorePureOp, ProofLib.V4.evalBinOp, ProofLib.V4.argAt,
          ProofLib.V4.Val.asInt, BVal.denote, BitVec.sub_eq_add_neg, BitVec.add_assoc]
      | [.const64 a, .const64 b], h' => cases h'; rfl
      | [.passAdd i k, .pass q], h' => cases h'; rfl
      | [.pass i, .pass q], h' =>
        cases h'; simp [evalCorePureOp, ProofLib.V4.evalBinOp, ProofLib.V4.argAt, ProofLib.V4.Val.asInt, BVal.denote]
    · match args, hsim with
      | [.pad1Byte32, .const32 k], h' =>
        dsimp only at h'; split at h'; swap; · cases h'
        rename_i hk; rw [eq_of_beq hk]; cases h'; rfl
      | [.const32 k, .pad1Byte32], h' =>
        dsimp only at h'; split at h'; swap; · cases h'
        rename_i hk; rw [eq_of_beq hk]; cases h'
        simp [evalCorePureOp, ProofLib.V4.evalBinOp, ProofLib.V4.argAt, ProofLib.V4.Val.asInt,
          BVal.denote, BitVec.or_comm]
      | [.const32 a, .const32 b], h' => cases h'; rfl
    · match args, hsim with
      | [a, b], h' =>
        dsimp only at h'; split at h'
        · rename_i h1; simp only [Bool.and_eq_true] at h1; cases h'
          rcases isI64Val_eq c h1.2 with ⟨x, hx⟩
          simp [evalCorePureOp, ProofLib.V4.evalBinOp, ProofLib.V4.argAt, ProofLib.V4.Val.asInt,
            isZero64_eq c h1.1, hx]
        · split at h'; swap; · cases h'
          rename_i h2; simp only [Bool.and_eq_true] at h2; cases h'
          rcases isI64Val_eq c h2.2 with ⟨x, hx⟩
          simp [evalCorePureOp, ProofLib.V4.evalBinOp, ProofLib.V4.argAt, ProofLib.V4.Val.asInt,
            isZero64_eq c h2.1, hx]
  | zext w1 w2 =>
    cases w1 <;> cases w2 <;> simp only [simBlockPure] at hsim <;> try cases hsim
    · match args, hsim with
      | [.pad1Byte8], h' => cases h'; rfl
      | [.const8 v], h' => cases h'; rfl
    · match args, hsim with
      | [.pad1ByteOr80_32], h' => cases h'; rfl
      | [.const32 v], h' => cases h'; rfl
  | trunc w1 w2 =>
    cases w1 <;> cases w2 <;> simp only [simBlockPure] at hsim <;> try cases hsim
    · match args, hsim with
      | [.pad1ByteOr80_64], h' =>
        cases h'; simp [evalCorePureOp, ProofLib.V4.argAt, ProofLib.V4.Val.asInt, BVal.denote,
          show BitVec.setWidth ProofLib.V4.W.w8.bits 128#64 = 128#8 from rfl]
      | [.const64 v], h' => cases h'; rfl
    · match args, hsim with
      | [.pad1Byte64], h' =>
        cases h'; simp [evalCorePureOp, ProofLib.V4.argAt, ProofLib.V4.Val.asInt, BVal.denote]
      | [.const64 v], h' => cases h'; rfl
  | cmp p w =>
    cases p <;> cases w <;> simp only [simBlockPure] at hsim <;> try cases hsim
    · match args, hsim with
      | [.passSub i k q, .const64 z], h' =>
        dsimp only at h'; split at h'; swap; · cases h'
        rename_i hz; rw [eq_of_beq hz]; cases h'
        simp [evalCorePureOp, evalCmpPred, ProofLib.V4.argAt, ProofLib.V4.Val.asInt, BVal.denote, bv64_sub_zero_iff]
      | [.const64 z, .passSub i k q], h' =>
        dsimp only at h'; split at h'; swap; · cases h'
        rename_i hz; rw [eq_of_beq hz]; cases h'
        simp [evalCorePureOp, evalCmpPred, ProofLib.V4.argAt, ProofLib.V4.Val.asInt, BVal.denote,
          eq_comm (a := 0#64), bv64_sub_zero_iff]
      | [.passAdd i k, .pass q], h' => cases h'; rfl
      | [.pass q, .passAdd i k], h' =>
        cases h'; simp [evalCorePureOp, evalCmpPred, ProofLib.V4.argAt, ProofLib.V4.Val.asInt, BVal.denote, eq_comm]
    · match args, hsim with
      | [.passSub i k q, .const64 z], h' =>
        dsimp only at h'; split at h'; swap; · cases h'
        rename_i hz; rw [eq_of_beq hz]; cases h'
        simp [evalCorePureOp, evalCmpPred, ProofLib.V4.argAt, ProofLib.V4.Val.asInt, BVal.denote, bne, bv64_sub_zero_iff]
      | [.const64 z, .passSub i k q], h' =>
        dsimp only at h'; split at h'; swap; · cases h'
        rename_i hz; rw [eq_of_beq hz]; cases h'
        simp [evalCorePureOp, evalCmpPred, ProofLib.V4.argAt, ProofLib.V4.Val.asInt, BVal.denote, bne,
          eq_comm (a := 0#64), bv64_sub_zero_iff]
      | [.passAdd i k, .pass q], h' => cases h'; rfl
      | [.pass q, .passAdd i k], h' =>
        cases h'; simp [evalCorePureOp, evalCmpPred, ProofLib.V4.argAt, ProofLib.V4.Val.asInt, BVal.denote, bne, eq_comm]
    · match args, hsim with | [.passAdd i k, .pass q], h' => cases h'; rfl
    · match args, hsim with
      | [.passSub i k q, .const64 z], h' =>
        dsimp only at h'; split at h'; swap; · cases h'
        rename_i hz; rw [eq_of_beq hz]; cases h'; rfl
  | ovf p w =>
    cases p <;> cases w <;> simp only [simBlockPure] at hsim <;> try cases hsim
    match args, hsim with | [.passAdd i k, .pass q], h' => cases h'; rfl
  | boolNot =>
    dsimp only [simBlockPure] at hsim
    match args, hsim with
    | [.cmpEqSub i k q], h' => cases h'; rfl
    | [.cmpNeSub i k q], h' => cases h'; simp [evalCorePureOp, ProofLib.V4.argAt, BVal.denote, bne]
  | _ => cases hsim

private theorem simBlockRaw_sound (c : BSemCtx) (hr : c.rateLanes ≤ 25) {isZero : Bool}
    (hz : isZero = true → c.s0 = keccakZeroState ∧ c.s1 = keccakZeroState)
    {r : Nat} {args : List BVal} {res : BVal}
    (hsim : simBlockRaw c.rateLanes isZero r args = some res) :
    0x100 ≤ r ∧ r ≠ 0x118 ∧
    (∃ eff timing retTys, arm64RawTable r = some (eff, timing, retTys)) ∧
    arm64RawSimdEval r (args.map (BVal.denote c)) = some [res.denote c] := by
  unfold simBlockRaw at hsim
  split_ifs at hsim with h1 h2 h3 h4 h5
  · rw [eq_of_beq h1]
    match args, hsim with
    | [.blk0Tail64], h' =>
      cases h'; refine ⟨by decide, by decide, ⟨.pureDet, .ditSafe, [.v128], by decide⟩, ?_⟩
      have hk : (SimdRawKey.scalarToV128 .w64).toRawId = 0x103 := rfl
      simp only [List.map, BVal.denote, B128.denote]
      rw [← hk, arm64RawSimdEval, SimdRawKey.ofRawId?_toRawId]
  · rw [eq_of_beq h2]
    match args, hsim with
    | [.v128 a, .v128 b], h' =>
      cases hcx : combineXor c.rateLanes isZero a b with
      | none => simp [hcx] at h'
      | some eRes =>
        simp only [hcx, Option.map_some, Option.some.injEq] at h'; subst h'
        refine ⟨by decide, by decide, ⟨.pureDet, .ditSafe, [.v128], by decide⟩, ?_⟩
        simp only [List.map, BVal.denote]
        have hk : (SimdRawKey.threeSame true true 0#2 3#5).toRawId = 0x383 := rfl
        rw [← hk, arm64RawSimdEval, SimdRawKey.ofRawId?_toRawId]
        have hv : ProofLib.Arm64.V4.simdThreeSameValid true true 0#2 3#5 = true := by decide
        have hnr : ProofLib.Arm64.V4.simdThreeSameReadsRd true 0#2 3#5 = false := by decide
        simp only [hv, hnr, ↓reduceIte, Bool.false_eq_true, evalSimdThreeSameVal, combineXor_sound c hr hz hcx]
        simp
  · rcases Bool.or_eq_true_iff.mp h3 with hr0 | hr1
    · rw [eq_of_beq hr0] at hsim ⊢
      have hk : (SimdRawKey.permute true 3#2 3#3).toRawId = 0x83b := rfl
      have hv : ProofLib.Arm64.V4.simdPermuteValid true 3#2 3#3 = true := by decide
      match args, hsim with
      | [.v128 (.blk false off1), .v128 (.blk true off2)], h' =>
        dsimp only at h'; split at h'; swap; · cases h'
        rename_i hoff; have := eq_of_beq hoff; subst this; cases h'
        refine ⟨by decide, by decide, ⟨.pureDet, .ditSafe, [.v128], by decide⟩, ?_⟩
        simp only [List.map, BVal.denote, B128.denote, show (0x83b == 0x83f) = false from rfl,
          Bool.false_eq_true, ↓reduceIte]
        rw [← hk, arm64RawSimdEval, SimdRawKey.ofRawId?_toRawId]; simp only [hv, ↓reduceIte]
      | [.v128 (.lane i), .v128 (.lane j)], h' =>
        dsimp only at h'; split at h'; swap; · cases h'
        rename_i hp; simp only [Bool.and_eq_true, beq_iff_eq] at hp; cases h'
        have h2i : 2 * (i / 2) = i := by omega
        refine ⟨by decide, by decide, ⟨.pureDet, .ditSafe, [.v128], by decide⟩, ?_⟩
        simp only [List.map, BVal.denote, B128.denote, h2i, hp.2, show (0x83b == 0x83f) = false from rfl,
          Bool.false_eq_true, ↓reduceIte]
        rw [← hk, arm64RawSimdEval, SimdRawKey.ofRawId?_toRawId]; simp only [hv, ↓reduceIte]
    · rw [eq_of_beq hr1] at hsim ⊢
      have hk : (SimdRawKey.permute true 3#2 7#3).toRawId = 0x83f := rfl
      have hv : ProofLib.Arm64.V4.simdPermuteValid true 3#2 7#3 = true := by decide
      match args, hsim with
      | [.v128 (.blk false off1), .v128 (.blk true off2)], h' =>
        dsimp only at h'; split at h'; swap; · cases h'
        rename_i hoff; have := eq_of_beq hoff; subst this; cases h'
        refine ⟨by decide, by decide, ⟨.pureDet, .ditSafe, [.v128], by decide⟩, ?_⟩
        simp only [List.map, BVal.denote, B128.denote, beq_self_eq_true, ↓reduceIte]
        rw [← hk, arm64RawSimdEval, SimdRawKey.ofRawId?_toRawId]; simp only [hv, ↓reduceIte]
      | [.v128 (.lane i), .v128 (.lane j)], h' =>
        dsimp only at h'; split at h'; swap; · cases h'
        rename_i hp; simp only [Bool.and_eq_true, beq_iff_eq] at hp; cases h'
        have h2i : 2 * (i / 2) = i := by omega
        refine ⟨by decide, by decide, ⟨.pureDet, .ditSafe, [.v128], by decide⟩, ?_⟩
        simp only [List.map, BVal.denote, B128.denote, h2i, hp.2, beq_self_eq_true, ↓reduceIte]
        rw [← hk, arm64RawSimdEval, SimdRawKey.ofRawId?_toRawId]; simp only [hv, ↓reduceIte]
  · rw [eq_of_beq h4]
    match args, hsim with
    | [.v128 .blk0Tail, .blk1Tail64], h' =>
      cases h'; refine ⟨by decide, by decide, ⟨.pureDet, .ditSafe, [.v128], by decide⟩, ?_⟩
      have hk : (SimdRawKey.simdLaneInsert .w64 1#4).toRawId = 0xa31 := rfl
      simp only [List.map, BVal.denote, B128.denote]
      rw [← hk, arm64RawSimdEval, SimdRawKey.ofRawId?_toRawId]; rfl
  · rcases Bool.or_eq_true_iff.mp h5 with hr0 | hr1
    · rw [eq_of_beq hr0] at hsim ⊢
      have hk : (SimdRawKey.simdDeinterleave true 3#2 0#2 0#2).toRawId = 0xb70 := rfl
      have hv : ProofLib.Arm64.V4.simdMultiStructValid true 3#2 0#2 0#2 = true := by decide
      match args, hsim with
      | [.v128 (.lane i), .v128 (.lane j)], h' =>
        dsimp only at h'; split at h'; swap; · cases h'
        rename_i hp; simp only [Bool.and_eq_true, beq_iff_eq] at hp; cases h'
        have h2i : 2 * (i / 2) = i := by omega
        refine ⟨by decide, by decide, ⟨.pureDet, .ditSafe, [.v128], by decide⟩, ?_⟩
        simp only [List.map, BVal.denote, B128.denote, h2i, hp.2]
        rw [← hk, arm64RawSimdEval, SimdRawKey.ofRawId?_toRawId]
        simp only [hv, ↓reduceIte, show (0#2 : BitVec 2).toNat = 0 from rfl, ld2_2d_s0_eq_zip1]; rfl
    · rw [eq_of_beq hr1] at hsim ⊢
      have hk : (SimdRawKey.simdDeinterleave true 3#2 0#2 1#2).toRawId = 0xb71 := rfl
      have hv : ProofLib.Arm64.V4.simdMultiStructValid true 3#2 0#2 1#2 = true := by decide
      match args, hsim with
      | [.v128 (.lane i), .v128 (.lane j)], h' =>
        dsimp only at h'; split at h'; swap; · cases h'
        rename_i hp; simp only [Bool.and_eq_true, beq_iff_eq] at hp; cases h'
        have h2i : 2 * (i / 2) = i := by omega
        refine ⟨by decide, by decide, ⟨.pureDet, .ditSafe, [.v128], by decide⟩, ?_⟩
        simp only [List.map, BVal.denote, B128.denote, h2i, hp.2]
        rw [← hk, arm64RawSimdEval, SimdRawKey.ofRawId?_toRawId]
        simp only [hv, ↓reduceIte, show (1#2 : BitVec 2).toNat = 1 from rfl, ld2_2d_s1_eq_zip2]; rfl

/-- Pull a matching `(base, off)` slot out of `slots`. -/
@[expose] def bSlotPull (base : BBase) (off : BitVec 64) :
    List (BBase × BitVec 64 × BSlot) → Option (BSlot × List (BBase × BitVec 64 × BSlot))
  | [] => none
  | (b, k, s) :: tl =>
    if b == base && k == off then some (s, tl)
    else (bSlotPull base off tl).map fun (s', rem) => (s', (b, k, s) :: rem)

private theorem bSlotsProp_pull (c : BSemCtx) {base : BBase} {off : BitVec 64}
    {slots rem : List (BBase × BitVec 64 × BSlot)} {s : BSlot}
    (hpull : bSlotPull base off slots = some (s, rem)) :
    bSlotsProp c slots = (s.denote c (base.denote c + off) ∗ bSlotsProp c rem) := by
  induction slots generalizing rem with
  | nil => cases hpull
  | cons hd tl ih =>
    rcases hd with ⟨b, k, s0⟩; unfold bSlotPull at hpull; split at hpull
    · next hc =>
      simp only [Bool.and_eq_true, beq_iff_eq] at hc; rcases hc with ⟨rfl, rfl⟩
      injection hpull with hp
      have hs : s0 = s := congrArg Prod.fst hp; have hr : tl = rem := congrArg Prod.snd hp
      subst hs; subst hr; rfl
    · cases htl : bSlotPull base off tl with
      | none => simp [htl] at hpull
      | some p =>
        rcases p with ⟨s', rem'⟩
        simp only [htl, Option.map_some, Option.some.injEq, Prod.mk.injEq] at hpull
        rcases hpull with ⟨rfl, rfl⟩; simp only [bSlotsProp, ih htl]
        rw [← sepConj_assoc, sepConj_comm (s0.denote c (b.denote c + k)), sepConj_assoc]

@[expose] def BSlot.isWritable16 : BSlot → Bool | .q128 _ | .scr | .u16 => true | _ => false

/-- Symbolic stepper for a straight-line list of V5 `Op`s in NEON Keccak blocks. -/
@[expose] def simBlockOps (rateLanes : Nat) (isZero : Bool) :
    List Op → List BVal → List (BBase × BitVec 64 × BSlot) →
      Option (List BVal × List (BBase × BitVec 64 × BSlot))
  | [], env, slots => some (env, slots)
  | op :: rest, env, slots =>
    match op with
    | .pure pOp argIdxs =>
      match simBlockPure pOp (argIdxs.map (bEnvGet env)) with
      | some v => simBlockOps rateLanes isZero rest (v :: env) slots
      | none => none
    | .isaRaw r argIdxs =>
      match simBlockRaw rateLanes isZero r (argIdxs.map (bEnvGet env)) with
      | some v => simBlockOps rateLanes isZero rest (v :: env) slots
      | none => none
    | .load .w128 addrIdx =>
      match bEnvGet env addrIdx with
      | .ptr b off =>
        match bSlotPull b off slots with
        | some (.q128 e, _) => simBlockOps rateLanes isZero rest (.v128 e :: env) slots
        | _ => none
      | _ => none
    | .store .w128 addrIdx valIdx =>
      match bEnvGet env addrIdx, bEnvGet env valIdx with
      | .ptr b off, .v128 eNew =>
        match bSlotPull b off slots with
        | some (s, rem) =>
          if s.isWritable16 then simBlockOps rateLanes isZero rest env ((b, off, .q128 eNew) :: rem) else none
        | none => none
      | _, _ => none
    | .load .w64 addrIdx =>
      match bEnvGet env addrIdx with
      | .ptr b off =>
        match bSlotPull b off slots with
        | some (.d64 false, _) => simBlockOps rateLanes isZero rest (.blk0Tail64 :: env) slots
        | some (.d64 true, _) => simBlockOps rateLanes isZero rest (.blk1Tail64 :: env) slots
        | some (.ro64 i, _) | some (.full64 i, _) => simBlockOps rateLanes isZero rest (.pass i :: env) slots
        | _ => none
      | _ => none
    | .store .w64 addrIdx valIdx =>
      match bEnvGet env addrIdx, bEnvGet env valIdx with
      | .ptr b off, .const64 v =>
        if v == 0#64 then
          match bSlotPull b off slots with
          | some (.u8, rem) => simBlockOps rateLanes isZero rest env ((b, off, .z8) :: rem)
          | _ => none
        else none
      | .ptr b off, .pass i =>
        match bSlotPull b off slots with
        | some (.u8, rem) => simBlockOps rateLanes isZero rest env ((b, off, .full64 i) :: rem)
        | _ => none
      | _, _ => none
    | .load .w8 addrIdx =>
      match bEnvGet env addrIdx with
      | .ptr b off =>
        match bSlotPull b (off - 7#64) slots with
        | some (.pad1PreTail, _) => simBlockOps rateLanes isZero rest (.pad1Byte8 :: env) slots
        | _ => none
      | _ => none
    | .store .w8 addrIdx valIdx =>
      match bEnvGet env addrIdx, bEnvGet env valIdx with
      | .ptr b off, .pad1ByteOr80_8 =>
        match bSlotPull b (off - 7#64) slots with
        | some (.pad1PreTail, rem) =>
          simBlockOps rateLanes isZero rest env ((b, off - 7#64, .d64 true) :: rem)
        | _ => none
      | _, _ => none
    | _ => none

/-- Master soundness theorem for V5 `simBlockOps`. -/
theorem wpOps_of_simBlockOps
    {envCtx : Arm64EnvCtx} {cfg : Arm64CallCfg} {ab : AllocaId → BitVec 64}
    {onExit : ProcessOutcome → List (AsmCore.Effect Arm64.RegWidth) → Prop}
    (c : BSemCtx) (hab0 : ab 0 = c.ab0) (hrc0 : envCtx.symAddr 0 = c.rcBase)
    (hr1 : 1 ≤ c.rateLanes) (hr2 : c.rateLanes ≤ 25) (hds : c.ds &&& 0x80#8 = 0#8)
    {isZero : Bool} (hz : isZero = true → c.s0 = keccakZeroState ∧ c.s1 = keccakZeroState)
    {ops : List Op} {env env' : List BVal}
    {slots slots' : List (BBase × BitVec 64 × BSlot)} {K : List Val → SepProp}
    (hsim : simBlockOps c.rateLanes isZero ops env slots = some (env', slots')) :
    (bSlotsProp c slots ∗
     (bSlotsProp c slots' -∗ K (env'.map (BVal.denote c)))) ⊢
    wpOps arm64V4Arch .erased envCtx cfg ab onExit ops (env.map (BVal.denote c)) K := by
  induction ops generalizing env slots with
  | nil =>
    simp only [simBlockOps, Option.some.injEq, Prod.mk.injEq] at hsim; rcases hsim with ⟨rfl, rfl⟩
    refine ProofLib.Arm64.V4.wpOps_nil_erased ?_
    ipm enter as [hsl, hk]; ipm goal apply hyp hk; ipm goal exact hsl
  | cons op rest ih =>
    match op, hsim with
    | .pure pOp argIdxs, hsim =>
      dsimp only [simBlockOps] at hsim; split at hsim <;> try cases hsim
      rename_i v hp
      have heval := simBlockPure_sound c envCtx.symAddr ab cfg.tlsBase hab0 hrc0 hp
      rw [map_bEnvGet_eq] at heval
      exact ProofLib.Arm64.V4.wpOps_cons_pure_val_erased heval (ih hsim)
    | .isaRaw r argIdxs, hsim =>
      dsimp only [simBlockOps] at hsim; split at hsim <;> try cases hsim
      rename_i v hr
      obtain ⟨hge, hne, ⟨eff, timing, retTys, htbl⟩, hev⟩ := simBlockRaw_sound c hr2 hz hr
      rw [map_bEnvGet_eq] at hev
      exact ProofLib.Arm64.V5.wpOps_isaRaw_arm64_simd_eval1 hge hne htbl rfl hev (ih hsim)
    | .load .w128 addrIdx, hsim =>
      dsimp only [simBlockOps] at hsim; split at hsim <;> try cases hsim
      rename_i b off ha; split at hsim <;> try cases hsim
      rename_i e rem hp
      have hsp := bSlotsProp_pull c hp; dsimp only [BSlot.denote] at hsp
      refine Entails.trans (by rw [hsp]; sep_perm)
        (ProofLib.Arm64.V4.wpOps_cons_load_val_erased (w := .w128)
          (addr := b.denote c + off) (dq := .full) (bs := leBytes128 (e.denote c))
          (P := bSlotsProp c rem ∗ (bSlotsProp c slots' -∗ K (env'.map (BVal.denote c))))
          (by rw [denote_bEnvGet, ha]; rfl) (AtomSep.Pure.leBytes128_length _)
          (ProofLib.V4.Tactics.val_decodeLE_w128 _)
          (Entails.trans (by rw [hsp]; sep_perm) (ih hsim)))
    | .store .w128 addrIdx valIdx, hsim =>
      dsimp only [simBlockOps] at hsim; split at hsim <;> try cases hsim
      rename_i b off eNew ha hv; split at hsim <;> try cases hsim
      rename_i s rem hp; split at hsim; swap; · cases hsim
      rename_i hw
      have hsp := bSlotsProp_pull c hp
      cases s with
      | q128 eOld =>
        dsimp only [BSlot.denote] at hsp
        refine Entails.trans (by rw [hsp]; sep_perm)
          (ProofLib.Arm64.V4.wpOps_cons_store_full_erased (w := .w128)
            (addr := b.denote c + off) (oldBs := leBytes128 (eOld.denote c))
            (P := bSlotsProp c rem ∗ (bSlotsProp c slots' -∗ K (env'.map (BVal.denote c))))
            (by rw [denote_bEnvGet, ha]; rfl) (AtomSep.Pure.leBytes128_length _) ?_)
        rw [denote_bEnvGet, hv]; dsimp only [BVal.denote]; rw [ProofLib.V4.Tactics.val_encodeLE_w128]
        exact Entails.trans (by dsimp only [bSlotsProp, BSlot.denote]; sep_perm) (ih hsim)
      | scr =>
        dsimp only [BSlot.denote, scratchSlot128] at hsp
        ipm enter as [hsl, hk]; ipm have [exists vOld, hpt, hrem] consuming hsl by Entails.of_eq hsp
        ipm exit; refine Entails.trans (by sep_perm)
          (ProofLib.Arm64.V4.wpOps_cons_store_full_erased (w := .w128)
            (addr := b.denote c + off) (oldBs := leBytes128 vOld)
            (P := □ emp ∗ bSlotsProp c rem ∗ (bSlotsProp c slots' -∗ K (env'.map (BVal.denote c))))
            (by rw [denote_bEnvGet, ha]; rfl) (AtomSep.Pure.leBytes128_length _) ?_)
        rw [denote_bEnvGet, hv]; dsimp only [BVal.denote]; rw [ProofLib.V4.Tactics.val_encodeLE_w128]
        ipm enter as [[_, hrem, hk], hpt]
        ipm goal apply by ih hsim; dsimp only [bSlotsProp, BSlot.denote]; ipm frame
      | u16 =>
        dsimp only [BSlot.denote] at hsp
        refine Entails.trans (by rw [hsp]; sep_perm)
          (ProofLib.Arm64.V4.wpOps_cons_store_uninit_erased (w := .w128)
            (addr := b.denote c + off)
            (P := bSlotsProp c rem ∗ (bSlotsProp c slots' -∗ K (env'.map (BVal.denote c))))
            (by rw [denote_bEnvGet, ha]; rfl) ?_)
        rw [denote_bEnvGet, hv]; dsimp only [BVal.denote]; rw [ProofLib.V4.Tactics.val_encodeLE_w128]
        exact Entails.trans (by dsimp only [bSlotsProp, BSlot.denote]; sep_perm) (ih hsim)
      | _ => cases hw
    | .load .w64 addrIdx, hsim =>
      dsimp only [simBlockOps] at hsim; split at hsim <;> try cases hsim
      rename_i b off ha
      cases hpull : bSlotPull b off slots with
      | none => simp [hpull] at hsim
      | some p =>
        rcases p with ⟨s, rem⟩; simp only [hpull] at hsim
        have hsp := bSlotsProp_pull c hpull
        cases s with
        | d64 is1 =>
          cases is1 <;> (
            dsimp only [BSlot.denote] at hsp
            refine Entails.trans (by rw [hsp]; sep_perm)
              (ProofLib.Arm64.V4.wpOps_cons_load_val_erased (w := .w64)
                (addr := b.denote c + off) (dq := .full)
                (bs := leBytes64 (word64OfBytesLE _ c.lastOff))
                (P := bSlotsProp c rem ∗ (bSlotsProp c slots' -∗ K (env'.map (BVal.denote c))))
                (by rw [denote_bEnvGet, ha]; rfl) (AtomSep.Pure.leBytes64_length _)
                (ProofLib.V4.Tactics.val_decodeLE_w64 _)
                (Entails.trans (by rw [hsp]; sep_perm) (ih hsim))))
        | ro64 i =>
          dsimp only [BSlot.denote] at hsp
          refine Entails.trans (by rw [hsp]; sep_perm)
            (ProofLib.Arm64.V4.wpOps_cons_load_val_erased (w := .w64)
              (addr := b.denote c + off) (dq := c.dqDesc) (bs := leBytes64 (c.pass64.getD i 0#64))
              (P := bSlotsProp c rem ∗ (bSlotsProp c slots' -∗ K (env'.map (BVal.denote c))))
              (by rw [denote_bEnvGet, ha]; rfl) (AtomSep.Pure.leBytes64_length _)
              (ProofLib.V4.Tactics.val_decodeLE_w64 _)
              (Entails.trans (by rw [hsp]; sep_perm) (ih hsim)))
        | full64 i =>
          dsimp only [BSlot.denote] at hsp
          refine Entails.trans (by rw [hsp]; sep_perm)
            (ProofLib.Arm64.V4.wpOps_cons_load_val_erased (w := .w64)
              (addr := b.denote c + off) (dq := .full) (bs := leBytes64 (c.pass64.getD i 0#64))
              (P := bSlotsProp c rem ∗ (bSlotsProp c slots' -∗ K (env'.map (BVal.denote c))))
              (by rw [denote_bEnvGet, ha]; rfl) (AtomSep.Pure.leBytes64_length _)
              (ProofLib.V4.Tactics.val_decodeLE_w64 _)
              (Entails.trans (by rw [hsp]; sep_perm) (ih hsim)))
        | _ => cases hsim
    | .store .w64 addrIdx valIdx, hsim =>
      dsimp only [simBlockOps] at hsim; split at hsim <;> try cases hsim
      · rename_i b off v ha hv; split at hsim; swap; · cases hsim
        rename_i hv0; rw [eq_of_beq hv0] at hv
        cases hp : bSlotPull b off slots with
        | none => simp [hp] at hsim
        | some p =>
          rcases p with ⟨s, rem⟩; cases s with
          | u8 =>
            simp only [hp] at hsim
            have hsp := bSlotsProp_pull c hp; dsimp only [BSlot.denote] at hsp
            refine Entails.trans (by rw [hsp]; sep_perm)
              (ProofLib.Arm64.V4.wpOps_cons_store_uninit_erased (w := .w64)
                (addr := b.denote c + off)
                (P := bSlotsProp c rem ∗ (bSlotsProp c slots' -∗ K (env'.map (BVal.denote c))))
                (by rw [denote_bEnvGet, ha]; rfl) ?_)
            rw [denote_bEnvGet, hv]; dsimp only [BVal.denote]
            rw [ProofLib.V4.Tactics.val_encodeLE_w64, leBytes64_zero_eq]
            exact Entails.trans (by dsimp only [bSlotsProp, BSlot.denote]; sep_perm) (ih hsim)
          | _ => simp [hp] at hsim
      · rename_i b off i ha hv
        cases hp : bSlotPull b off slots with
        | none => simp [hp] at hsim
        | some p =>
          rcases p with ⟨s, rem⟩; cases s with
          | u8 =>
            simp only [hp] at hsim
            have hsp := bSlotsProp_pull c hp; dsimp only [BSlot.denote] at hsp
            refine Entails.trans (by rw [hsp]; sep_perm)
              (ProofLib.Arm64.V4.wpOps_cons_store_uninit_erased (w := .w64)
                (addr := b.denote c + off)
                (P := bSlotsProp c rem ∗ (bSlotsProp c slots' -∗ K (env'.map (BVal.denote c))))
                (by rw [denote_bEnvGet, ha]; rfl) ?_)
            rw [denote_bEnvGet, hv]; dsimp only [BVal.denote]; rw [ProofLib.V4.Tactics.val_encodeLE_w64]
            exact Entails.trans (by dsimp only [bSlotsProp, BSlot.denote]; sep_perm) (ih hsim)
          | _ => simp [hp] at hsim
    | .load .w8 addrIdx, hsim =>
      dsimp only [simBlockOps] at hsim; split at hsim <;> try cases hsim
      rename_i b off ha
      cases hp : bSlotPull b (off - 7#64) slots with
      | none => simp [hp] at hsim
      | some p =>
        rcases p with ⟨s, rem⟩; cases s with
        | pad1PreTail =>
          simp only [hp] at hsim
          have hoff : b.denote c + (off - 7#64) + 7#64 = b.denote c + off := by
            rw [BitVec.add_assoc, BitVec.sub_add_cancel]
          have hsp := bSlotsProp_pull c hp; dsimp only [BSlot.denote] at hsp; rw [hoff] at hsp
          refine Entails.trans (by rw [hsp]; sep_perm)
            (ProofLib.Arm64.V4.wpOps_cons_load_val_erased (w := .w8)
              (addr := b.denote c + off) (dq := .full) (bs := [c.pad1Pre.getD (c.rateBytes - 1) 0#8])
              (P := ptsTo (b.denote c + (off - 7#64)) .full ((c.pad1Pre.take (c.rateBytes - 1)).drop c.lastOff) ∗
                bSlotsProp c rem ∗ (bSlotsProp c slots' -∗ K (env'.map (BVal.denote c))))
              (by rw [denote_bEnvGet, ha]; rfl) rfl
              (ProofLib.V4.Tactics.val_decodeLE_w8 _)
              (Entails.trans (by rw [hsp]; sep_perm) (ih hsim)))
        | _ => simp [hp] at hsim
    | .store .w8 addrIdx valIdx, hsim =>
      dsimp only [simBlockOps] at hsim; split at hsim <;> try cases hsim
      rename_i b off ha hv
      cases hp : bSlotPull b (off - 7#64) slots with
      | none => simp [hp] at hsim
      | some p =>
        rcases p with ⟨s, rem⟩; cases s with
        | pad1PreTail =>
          simp only [hp] at hsim
          have hoff : b.denote c + (off - 7#64) + 7#64 = b.denote c + off := by
            rw [BitVec.add_assoc, BitVec.sub_add_cancel]
          have hsp := bSlotsProp_pull c hp; dsimp only [BSlot.denote] at hsp; rw [hoff] at hsp
          have hmerge :
              (ptsTo (b.denote c + (off - 7#64)) .full ((c.pad1Pre.take (c.rateBytes - 1)).drop c.lastOff) ∗
               ptsTo (b.denote c + off) .full [c.pad1Pre.getD (c.rateBytes - 1) 0#8 ||| 0x80#8]) =
              ptsTo (b.denote c + (off - 7#64)) .full (leBytes64 (word64OfBytesLE c.blk1 c.lastOff)) := by
            rw [← hoff]; exact pad_merge_tail8_rate hr1 hr2 (b.denote c + (off - 7#64)) hds c.msg1
          refine Entails.trans (by rw [hsp]; sep_perm)
            (ProofLib.Arm64.V4.wpOps_cons_store_full_erased (w := .w8)
              (addr := b.denote c + off) (oldBs := [c.pad1Pre.getD (c.rateBytes - 1) 0#8])
              (P := ptsTo (b.denote c + (off - 7#64)) .full ((c.pad1Pre.take (c.rateBytes - 1)).drop c.lastOff) ∗
                bSlotsProp c rem ∗ (bSlotsProp c slots' -∗ K (env'.map (BVal.denote c))))
              (by rw [denote_bEnvGet, ha]; rfl) rfl ?_)
          rw [denote_bEnvGet, hv]; dsimp only [BVal.denote]; rw [ProofLib.V4.Tactics.val_encodeLE_w8]
          exact Entails.trans (by dsimp only [bSlotsProp, BSlot.denote]; rw [← hmerge]; sep_perm) (ih hsim)
        | _ => simp [hp] at hsim

/-! ## 3. Permutation, Equivalence, & End-to-End V5 Block / Chain Checkers -/

@[expose] def b128Equiv (rateLanes : Nat) (isZero : Bool) (a b : B128) : Bool :=
  a == b || match a, b with
  | .zero, .lane _ | .lane _, .zero => isZero
  | .lane i, .lane j => i == j || isZero
  | .lane i, .xored j => (i == j || isZero) && rateLanes ≤ j && j < 25
  | .xored i, .lane j => (i == j || isZero) && rateLanes ≤ i && i < 25
  | .zero, .xored j => isZero && rateLanes ≤ j && j < 25
  | .xored i, .zero => isZero && rateLanes ≤ i && i < 25
  | _, _ => false

private theorem dualLane_eq_xored (c : BSemCtx) {isZero : Bool}
    (hz : isZero = true → c.s0 = keccakZeroState ∧ c.s1 = keccakZeroState)
    {i j : Nat} (h : ((i == j || isZero) && c.rateLanes ≤ j && j < 25) = true) :
    (B128.lane i).denote c = (B128.xored j).denote c := by
  simp only [Bool.and_eq_true, decide_eq_true_eq] at h
  dsimp only [B128.denote, BSemCtx.s0', BSemCtx.s1']
  rw [dualLane_eq_of_isZero c hz i j h.1.1]
  exact dualLane_keccakXorBlock_ge c.s0 c.s1 c.blk0 c.blk1 h.1.2 h.2

theorem b128Equiv_sound (c : BSemCtx) {isZero : Bool}
    (hz : isZero = true → c.s0 = keccakZeroState ∧ c.s1 = keccakZeroState)
    {a b : B128} (h : b128Equiv c.rateLanes isZero a b = true) : a.denote c = b.denote c := by
  unfold b128Equiv at h
  rcases Bool.or_eq_true_iff.mp h with heq | hm
  · rw [eq_of_beq heq]
  · match a, b, hm with
    | .zero, .lane _, hm' => rcases hz hm' with ⟨hs0, hs1⟩; simp [B128.denote, hs0, hs1]
    | .lane _, .zero, hm' => rcases hz hm' with ⟨hs0, hs1⟩; simp [B128.denote, hs0, hs1]
    | .lane i, .lane j, hm' => exact dualLane_eq_of_isZero c hz i j hm'
    | .lane _, .xored _, hm' => exact dualLane_eq_xored c hz hm'
    | .xored i, .lane j, hm' =>
      have hm'' : ((j == i || isZero) && c.rateLanes ≤ i && i < 25) = true := by
        simp only [Bool.and_eq_true, Bool.or_eq_true, beq_iff_eq, decide_eq_true_eq] at hm' ⊢
        exact ⟨⟨hm'.1.1.imp Eq.symm id, hm'.1.2⟩, hm'.2⟩
      exact (dualLane_eq_xored c hz hm'').symm
    | .zero, .xored j, hm' =>
      simp only [Bool.and_eq_true, decide_eq_true_eq] at hm'
      rcases hz hm'.1.1 with ⟨hs0, hs1⟩
      dsimp only [B128.denote, BSemCtx.s0', BSemCtx.s1']
      rw [hs0, hs1, ← dualLane_keccakXorBlock_ge keccakZeroState keccakZeroState c.blk0 c.blk1 hm'.1.2 hm'.2]
      exact (dualLane_zero j).symm
    | .xored i, .zero, hm' =>
      simp only [Bool.and_eq_true, decide_eq_true_eq] at hm'
      rcases hz hm'.1.1 with ⟨hs0, hs1⟩
      dsimp only [B128.denote, BSemCtx.s0', BSemCtx.s1']
      rw [hs0, hs1, ← dualLane_keccakXorBlock_ge keccakZeroState keccakZeroState c.blk0 c.blk1 hm'.1.2 hm'.2]
      exact dualLane_zero i

@[expose] def bValEquiv (rateLanes : Nat) (isZero : Bool) (a b : BVal) : Bool :=
  a == b || match a, b with | .v128 x, .v128 y => b128Equiv rateLanes isZero x y | _, _ => false

theorem bValEquiv_sound (c : BSemCtx) {isZero : Bool}
    (hz : isZero = true → c.s0 = keccakZeroState ∧ c.s1 = keccakZeroState)
    {a b : BVal} (h : bValEquiv c.rateLanes isZero a b = true) : a.denote c = b.denote c := by
  unfold bValEquiv at h
  rcases Bool.or_eq_true_iff.mp h with heq | hm
  · rw [eq_of_beq heq]
  · match a, b, hm with | .v128 _, .v128 _, hm' => exact congrArg Val.v128 (b128Equiv_sound c hz hm')

@[expose] def bSlotMatches (rateLanes : Nat) (isZero : Bool) (actual expected : BSlot) : Bool :=
  match actual, expected with
  | .q128 _, .scr => true
  | .q128 a, .q128 b => b128Equiv rateLanes isZero a b
  | s1, s2 => s1 == s2

private theorem bSlotMatches_sound (c : BSemCtx) (addr : BitVec 64) {isZero : Bool}
    (hz : isZero = true → c.s0 = keccakZeroState ∧ c.s1 = keccakZeroState)
    {actual expected : BSlot} (h : bSlotMatches c.rateLanes isZero actual expected = true) :
    actual.denote c addr ⊢ expected.denote c addr := by
  cases actual <;> cases expected <;> simp only [bSlotMatches] at h <;> try cases h
  · exact Entails.of_eq (by simp [BSlot.denote, b128Equiv_sound c hz h])
  · exact ptsTo_to_scratchSlot128 addr _
  · exact Entails.rfl
  · exact Entails.rfl
  · exact Entails.rfl
  · exact Entails.rfl
  · rw [eq_of_beq h]; exact Entails.rfl
  · rw [eq_of_beq h]; exact Entails.rfl
  · rw [eq_of_beq h]; exact Entails.rfl
  · exact Entails.rfl

@[expose] def checkSlotsMatch (rateLanes : Nat) (isZero : Bool)
    (actual : List (BBase × BitVec 64 × BSlot)) : List (BBase × BitVec 64 × BSlot) → Bool
  | [] => actual.isEmpty
  | (b, off, sp) :: rest =>
    match bSlotPull b off actual with
    | some (s, rem) => bSlotMatches rateLanes isZero s sp && checkSlotsMatch rateLanes isZero rem rest
    | none => false

theorem bSlotsProp_of_checkSlotsMatch (c : BSemCtx) {isZero : Bool}
    (hz : isZero = true → c.s0 = keccakZeroState ∧ c.s1 = keccakZeroState)
    {actual expected : List (BBase × BitVec 64 × BSlot)}
    (h : checkSlotsMatch c.rateLanes isZero actual expected = true) :
    bSlotsProp c actual ⊢ bSlotsProp c expected := by
  induction expected generalizing actual with
  | nil => simp only [checkSlotsMatch, List.isEmpty_iff] at h; subst h; exact Entails.rfl
  | cons hd tl ih =>
    rcases hd with ⟨b, off, sp⟩; dsimp only [checkSlotsMatch] at h
    cases hp : bSlotPull b off actual with
    | none => simp [hp] at h
    | some p =>
      rcases p with ⟨s, rem⟩; simp only [hp, Bool.and_eq_true] at h
      rw [bSlotsProp_pull c hp]; dsimp only [bSlotsProp]
      exact AtomSep.sepConj_mono (bSlotMatches_sound c _ hz h.1) (ih h.2)

@[expose] def checkEnvArgs (rateLanes : Nat) (isZero : Bool) (env : List BVal)
    (idxs : List Nat) (expected : List BVal) : Bool :=
  idxs.length == expected.length &&
  (idxs.zip expected).all fun (i, e) => bValEquiv rateLanes isZero (bEnvGet env i) e

theorem checkEnvArgs_sound (c : BSemCtx) {isZero : Bool}
    (hz : isZero = true → c.s0 = keccakZeroState ∧ c.s1 = keccakZeroState)
    {env : List BVal} {idxs : List Nat} {expected : List BVal}
    (h : checkEnvArgs c.rateLanes isZero env idxs expected = true) :
    envGetList (env.map (BVal.denote c)) idxs = expected.map (BVal.denote c) := by
  simp only [checkEnvArgs, Bool.and_eq_true, beq_iff_eq, List.all_eq_true] at h
  rcases h with ⟨hlen, hall⟩
  induction idxs generalizing expected with
  | nil => cases expected <;> [rfl; simp at hlen]
  | cons i irest ih =>
    cases expected with
    | nil => simp at hlen
    | cons e erest =>
      simp only [List.length_cons, Nat.add_right_cancel_iff] at hlen
      simp only [List.zip_cons_cons, List.mem_cons, forall_eq_or_imp] at hall
      simp only [envGetList, List.map_cons, denote_bEnvGet, bValEquiv_sound c hz hall.1, ih hlen hall.2]

@[expose] def checkKeccakBlockOps (rateLanes : Nat) (ops : List Op)
    (initEnv : List BVal) (initSlots finalSlots : List (BBase × BitVec 64 × BSlot))
    (argChecks : List (List Nat × List BVal)) (isZero : Bool := false) : Bool :=
  match simBlockOps rateLanes isZero ops initEnv initSlots with
  | none => false
  | some (env', slots') =>
    checkSlotsMatch rateLanes isZero slots' finalSlots &&
    argChecks.all fun (idxs, exp) => checkEnvArgs rateLanes isZero env' idxs exp

private theorem wpOps_of_check_gen
    {envCtx : Arm64EnvCtx} {cfg : Arm64CallCfg} {ab : AllocaId → BitVec 64}
    {onExit : ProcessOutcome → List (AsmCore.Effect Arm64.RegWidth) → Prop}
    {K : List Val → SepProp}
    (c : BSemCtx) (hab0 : ab 0 = c.ab0) (hrc0 : envCtx.symAddr 0 = c.rcBase)
    (hr1 : 1 ≤ c.rateLanes) (hr2 : c.rateLanes ≤ 25) (hds : c.ds &&& 0x80#8 = 0#8)
    {ops : List Op} {initEnv : List BVal}
    {initSlots finalSlots : List (BBase × BitVec 64 × BSlot)}
    {argChecks : List (List Nat × List BVal)} {isZero : Bool}
    (hchk : checkKeccakBlockOps c.rateLanes ops initEnv initSlots finalSlots argChecks isZero = true)
    (hz : isZero = true → c.s0 = keccakZeroState ∧ c.s1 = keccakZeroState) :
    (bSlotsProp c initSlots ∗
     (∀ₛ env' : List Val,
       ⌜∀ p ∈ argChecks, envGetList env' p.1 = p.2.map (BVal.denote c)⌝ ∗
       bSlotsProp c finalSlots -∗ K env')) ⊢
    wpOps arm64V4Arch .erased envCtx cfg ab onExit ops (initEnv.map (BVal.denote c)) K := by
  unfold checkKeccakBlockOps at hchk
  cases hsim : simBlockOps c.rateLanes isZero ops initEnv initSlots with
  | none => simp [hsim] at hchk
  | some p =>
    rcases p with ⟨env', slots'⟩
    simp only [hsim, Bool.and_eq_true, List.all_eq_true] at hchk
    ipm enter as [hsl, hcont]
    ipm goal apply by wpOps_of_simBlockOps c hab0 hrc0 hr1 hr2 hds hz hsim
    ipm goal split left [hsl]; · ipm goal exact hsl
    ipm intro hsl'
    ipm have hspec consuming hsl' by bSlotsProp_of_checkSlotsMatch c hz hchk.1
    ipm have hcont' from hyp hcont with [val (env'.map (BVal.denote c))]
    ipm goal apply hyp hcont'; ipm goal split left []
    · ipm goal pure; intro q hq; exact checkEnvArgs_sound c hz (hchk.2 q hq)
    · ipm goal exact hspec

theorem wpOps_br_of_check
    {envCtx : Arm64EnvCtx} {cfg : Arm64CallCfg} {fn : V4Fn} {ab : AllocaId → BitVec 64}
    {post tailPost : List Val → SepProp}
    {onExit : ProcessOutcome → List (AsmCore.Effect Arm64.RegWidth) → Prop}
    {curBid : BlockId}
    (c : BSemCtx) (hab0 : ab 0 = c.ab0) (hrc0 : envCtx.symAddr 0 = c.rcBase)
    (hr1 : 1 ≤ c.rateLanes) (hr2 : c.rateLanes ≤ 25) (hds : c.ds &&& 0x80#8 = 0#8)
    {ops : List Op} {tgt : BlockId} {argIdxs : List Nat} {initEnv expArgs : List BVal}
    {initSlots finalSlots : List (BBase × BitVec 64 × BSlot)} {isZero : Bool}
    (hchk : checkKeccakBlockOps c.rateLanes ops initEnv initSlots finalSlots [(argIdxs, expArgs)] isZero = true)
    (hz : isZero = true → c.s0 = keccakZeroState ∧ c.s1 = keccakZeroState := by intro h; cases h) :
    (bSlotsProp c initSlots ∗
     (bSlotsProp c finalSlots -∗
       wpBlockTerm arm64V4Arch .erased envCtx cfg fn ab post tailPost onExit tgt (expArgs.map (BVal.denote c)))) ⊢
    wpOps arm64V4Arch .erased envCtx cfg ab onExit ops (initEnv.map (BVal.denote c))
      (fun env => wpTerm arm64V4Arch .erased envCtx curBid
        (wpBlockTerm arm64V4Arch .erased envCtx cfg fn ab post tailPost onExit)
        post tailPost (.br tgt argIdxs) env) := by
  ipm enter as [hsl, hcont]
  ipm goal apply by wpOps_of_check_gen c hab0 hrc0 hr1 hr2 hds hchk hz
  ipm goal split left [hsl]; · ipm goal exact hsl
  ipm intro env', [pure hall, hspec]
  ipm exit; refine ProofLib.Arm64.V4.wpTerm_br_erased ?_
  rw [hall (argIdxs, expArgs) (by simp)]
  ipm enter as [_, hcont, hspec]; ipm goal apply hyp hcont; ipm goal exact hspec

@[expose] def checkBValList (rateLanes : Nat) (isZero : Bool) (actual expected : List BVal) : Bool :=
  actual.length == expected.length &&
  (actual.zip expected).all fun (a, e) => bValEquiv rateLanes isZero a e

private theorem checkBValList_sound (c : BSemCtx) {isZero : Bool}
    (hz : isZero = true → c.s0 = keccakZeroState ∧ c.s1 = keccakZeroState)
    {actual expected : List BVal} (h : checkBValList c.rateLanes isZero actual expected = true) :
    actual.map (BVal.denote c) = expected.map (BVal.denote c) := by
  simp only [checkBValList, Bool.and_eq_true, beq_iff_eq, List.all_eq_true] at h
  rcases h with ⟨hlen, hall⟩
  induction actual generalizing expected with
  | nil => cases expected <;> [rfl; simp at hlen]
  | cons a arest ih =>
    cases expected with
    | nil => simp at hlen
    | cons e erest =>
      simp only [List.length_cons, Nat.add_right_cancel_iff] at hlen
      simp only [List.zip_cons_cons, List.mem_cons, forall_eq_or_imp] at hall
      simp only [List.map_cons, bValEquiv_sound c hz hall.1, ih hlen hall.2]

/-- Follow a `.br`-chain of straight-line blocks in `fn` up to `tgtBid`, verifying slots and exit args. -/
@[expose] def simBlockBrChain (rateLanes : Nat) (isZero : Bool) (fn : V4Fn) (tgtBid : BlockId)
    (finalSlots : List (BBase × BitVec 64 × BSlot)) (expArgs : List BVal) :
    Nat → BlockId → List BVal → List (BBase × BitVec 64 × BSlot) → Bool
  | 0, _, _, _ => false
  | fuel + 1, bid, env, slots =>
    if bid == tgtBid then
      checkSlotsMatch rateLanes isZero slots finalSlots &&
      checkBValList rateLanes isZero env.reverse expArgs
    else
      match fn.blocks[bid]? with
      | none => false
      | some blk =>
        match simBlockOps rateLanes isZero blk.ops env slots with
        | none => false
        | some (env', slots') =>
          match blk.term with
          | .br nxt argIdxs =>
            simBlockBrChain rateLanes isZero fn tgtBid finalSlots expArgs fuel nxt
              (argIdxs.map (bEnvGet env')).reverse slots'
          | _ => false

/-- Check a prefix `ops` ending in `.br nextBid argIdxs` followed by a `.br`-chain in `fn` to `tgtBid`. -/
@[expose] def checkKeccakBrChain (rateLanes : Nat) (fn : V4Fn) (ops : List Op)
    (nextBid : BlockId) (nextArgIdxs : List Nat) (tgtBid : BlockId)
    (initEnv expArgs : List BVal)
    (initSlots finalSlots : List (BBase × BitVec 64 × BSlot))
    (isZero : Bool := false) (fuel : Nat := 4) : Bool :=
  match simBlockOps rateLanes isZero ops initEnv initSlots with
  | none => false
  | some (env', slots') =>
    simBlockBrChain rateLanes isZero fn tgtBid finalSlots expArgs fuel nextBid
      (nextArgIdxs.map (bEnvGet env')).reverse slots'

private theorem simBlockBrChain_sound
    {envCtx : Arm64EnvCtx} {cfg : Arm64CallCfg} {fn : V4Fn} {ab : AllocaId → BitVec 64}
    {post tailPost : List Val → SepProp}
    {onExit : ProcessOutcome → List (AsmCore.Effect Arm64.RegWidth) → Prop}
    (c : BSemCtx) (hab0 : ab 0 = c.ab0) (hrc0 : envCtx.symAddr 0 = c.rcBase)
    (hr1 : 1 ≤ c.rateLanes) (hr2 : c.rateLanes ≤ 25) (hds : c.ds &&& 0x80#8 = 0#8)
    {isZero : Bool} (hz : isZero = true → c.s0 = keccakZeroState ∧ c.s1 = keccakZeroState)
    {tgtBid : BlockId} {finalSlots : List (BBase × BitVec 64 × BSlot)} {expArgs : List BVal} :
    ∀ (fuel : Nat) (bid : BlockId) (sargs : List BVal) (slots : List (BBase × BitVec 64 × BSlot)),
      simBlockBrChain c.rateLanes isZero fn tgtBid finalSlots expArgs fuel bid sargs.reverse slots = true →
      (bSlotsProp c slots ∗
       (bSlotsProp c finalSlots -∗
         wpBlockTerm arm64V4Arch .erased envCtx cfg fn ab post tailPost onExit tgtBid (expArgs.map (BVal.denote c)))) ⊢
      wpBlockTerm arm64V4Arch .erased envCtx cfg fn ab post tailPost onExit bid (sargs.map (BVal.denote c))
  | 0, _, _, _, hchk => by simp [simBlockBrChain] at hchk
  | fuel + 1, bid, sargs, slots, hchk => by
    simp only [simBlockBrChain] at hchk
    split at hchk
    · rename_i heq; rw [eq_of_beq heq]
      simp only [Bool.and_eq_true, List.reverse_reverse] at hchk
      rw [checkBValList_sound c hz hchk.2]
      ipm enter as [hsl, hcont]
      ipm have hspec consuming hsl by bSlotsProp_of_checkSlotsMatch c hz hchk.1
      ipm goal apply hyp hcont; ipm goal exact hspec
    · cases hblk : fn.blocks[bid]? with
      | none => simp [hblk] at hchk
      | some blk =>
        simp only [hblk] at hchk
        cases hsim : simBlockOps c.rateLanes isZero blk.ops sargs.reverse slots with
        | none => simp [hsim] at hchk
        | some st =>
          rcases st with ⟨env', slots'⟩; simp only [hsim] at hchk
          cases hterm : blk.term with
          | br nxt argIdxs =>
            simp only [hterm] at hchk
            refine ProofLib.Arm64.V4.wpBlockTerm_step_erased hblk ?_
            rw [← List.map_reverse]
            ipm enter as [hsl, hcont]
            ipm goal apply by wpOps_of_simBlockOps c hab0 hrc0 hr1 hr2 hds hz hsim
            ipm goal split left [hsl]; · ipm goal exact hsl
            ipm intro hsl'; ipm exit; rw [hterm]
            refine ProofLib.Arm64.V4.wpTerm_br_erased ?_
            rw [← map_bEnvGet_eq]
            ipm enter as [_, hcont, hsl']
            ipm goal apply by
              simBlockBrChain_sound c hab0 hrc0 hr1 hr2 hds hz fuel nxt (argIdxs.map (bEnvGet env')) slots' hchk
            ipm frame
          | _ => simp [hterm] at hchk

theorem wpOps_brChain_of_check
    {envCtx : Arm64EnvCtx} {cfg : Arm64CallCfg} {fn : V4Fn} {ab : AllocaId → BitVec 64}
    {post tailPost : List Val → SepProp}
    {onExit : ProcessOutcome → List (AsmCore.Effect Arm64.RegWidth) → Prop}
    {curBid : BlockId}
    (c : BSemCtx) (hab0 : ab 0 = c.ab0) (hrc0 : envCtx.symAddr 0 = c.rcBase)
    (hr1 : 1 ≤ c.rateLanes) (hr2 : c.rateLanes ≤ 25) (hds : c.ds &&& 0x80#8 = 0#8)
    {ops : List Op} {nextBid tgtBid : BlockId} {nextArgIdxs : List Nat}
    {initEnv expArgs : List BVal}
    {initSlots finalSlots : List (BBase × BitVec 64 × BSlot)} {isZero : Bool} {fuel : Nat}
    (hchk : checkKeccakBrChain c.rateLanes fn ops nextBid nextArgIdxs tgtBid initEnv expArgs
      initSlots finalSlots isZero fuel = true)
    (hz : isZero = true → c.s0 = keccakZeroState ∧ c.s1 = keccakZeroState := by intro h; cases h) :
    (bSlotsProp c initSlots ∗
     (bSlotsProp c finalSlots -∗
       wpBlockTerm arm64V4Arch .erased envCtx cfg fn ab post tailPost onExit tgtBid (expArgs.map (BVal.denote c)))) ⊢
    wpOps arm64V4Arch .erased envCtx cfg ab onExit ops (initEnv.map (BVal.denote c))
      (fun env => wpTerm arm64V4Arch .erased envCtx curBid
        (wpBlockTerm arm64V4Arch .erased envCtx cfg fn ab post tailPost onExit)
        post tailPost (.br nextBid nextArgIdxs) env) := by
  unfold checkKeccakBrChain at hchk
  cases hsim : simBlockOps c.rateLanes isZero ops initEnv initSlots with
  | none => simp [hsim] at hchk
  | some st =>
    rcases st with ⟨env', slots'⟩; simp only [hsim] at hchk
    ipm enter as [hsl, hcont]
    ipm goal apply by wpOps_of_simBlockOps c hab0 hrc0 hr1 hr2 hds hz hsim
    ipm goal split left [hsl]; · ipm goal exact hsl
    ipm intro hsl'; ipm exit
    refine ProofLib.Arm64.V4.wpTerm_br_erased ?_
    rw [← map_bEnvGet_eq]
    ipm enter as [_, hcont, hsl']
    ipm goal apply by
      simBlockBrChain_sound c hab0 hrc0 hr1 hr2 hds hz fuel nextBid (nextArgIdxs.map (bEnvGet env')) slots' hchk
    ipm frame

theorem wpBlockTerm_ret_of_check
    {envCtx : Arm64EnvCtx} {cfg : Arm64CallCfg} {fn : V4Fn} {ab : AllocaId → BitVec 64}
    {post tailPost : List Val → SepProp}
    {onExit : ProcessOutcome → List (AsmCore.Effect Arm64.RegWidth) → Prop}
    (c : BSemCtx) (hab0 : ab 0 = c.ab0) (hrc0 : envCtx.symAddr 0 = c.rcBase)
    (hr1 : 1 ≤ c.rateLanes) (hr2 : c.rateLanes ≤ 25) (hds : c.ds &&& 0x80#8 = 0#8)
    {bid : BlockId} {blk : V4Block} {argIdxs : List Nat}
    (hblk : fn.blocks[bid]? = some blk) (hterm : blk.term = .ret argIdxs)
    {initArgs expRets : List BVal} {initSlots finalSlots : List (BBase × BitVec 64 × BSlot)}
    {isZero : Bool}
    (hchk : checkKeccakBlockOps c.rateLanes blk.ops initArgs.reverse initSlots finalSlots [(argIdxs, expRets)] isZero = true)
    (hz : isZero = true → c.s0 = keccakZeroState ∧ c.s1 = keccakZeroState := by intro h; cases h) :
    (bSlotsProp c initSlots ∗
     (bSlotsProp c finalSlots -∗ post (expRets.map (BVal.denote c)))) ⊢
    wpBlockTerm arm64V4Arch .erased envCtx cfg fn ab post tailPost onExit bid (initArgs.map (BVal.denote c)) := by
  refine ProofLib.Arm64.V4.wpBlockTerm_step_erased hblk ?_
  rw [← List.map_reverse]
  ipm enter as [hsl, hcont]
  ipm goal apply by wpOps_of_check_gen c hab0 hrc0 hr1 hr2 hds hchk hz
  ipm goal split left [hsl]; · ipm goal exact hsl
  ipm intro env', [pure hall, hspec]
  rw [hterm]; ipm exit
  refine ProofLib.Arm64.V4.wpTerm_ret_erased ?_
  rw [hall (argIdxs, expRets) (by simp)]
  ipm enter as [_, hcont, hspec]; ipm goal apply hyp hcont; ipm goal exact hspec

theorem wpBlockTerm_condBr_of_check
    {envCtx : Arm64EnvCtx} {cfg : Arm64CallCfg} {fn : V4Fn} {ab : AllocaId → BitVec 64}
    {post tailPost : List Val → SepProp}
    {onExit : ProcessOutcome → List (AsmCore.Effect Arm64.RegWidth) → Prop}
    (c : BSemCtx) (hab0 : ab 0 = c.ab0) (hrc0 : envCtx.symAddr 0 = c.rcBase)
    (hr1 : 1 ≤ c.rateLanes) (hr2 : c.rateLanes ≤ 25) (hds : c.ds &&& 0x80#8 = 0#8)
    {bid tBid fBid : BlockId} {condIdx : VarId} {blk : V4Block} {tIdxs fIdxs : List Nat}
    (hblk : fn.blocks[bid]? = some blk)
    (hterm : blk.term = .condBr condIdx tBid tIdxs fBid fIdxs)
    {initArgs expT expF : List BVal} {expCond : BVal}
    {initSlots finalSlots : List (BBase × BitVec 64 × BSlot)} {isZero : Bool}
    (hchk : checkKeccakBlockOps c.rateLanes blk.ops initArgs.reverse initSlots finalSlots
      [([condIdx], [expCond]), (tIdxs, expT), (fIdxs, expF)] isZero = true)
    (hz : isZero = true → c.s0 = keccakZeroState ∧ c.s1 = keccakZeroState := by intro h; cases h) :
    (bSlotsProp c initSlots ∗
     (bSlotsProp c finalSlots -∗
       if (expCond.denote c).asBool then
         wpBlockTerm arm64V4Arch .erased envCtx cfg fn ab post tailPost onExit tBid (expT.map (BVal.denote c))
       else
         wpBlockTerm arm64V4Arch .erased envCtx cfg fn ab post tailPost onExit fBid (expF.map (BVal.denote c)))) ⊢
    wpBlockTerm arm64V4Arch .erased envCtx cfg fn ab post tailPost onExit bid (initArgs.map (BVal.denote c)) := by
  refine ProofLib.Arm64.V4.wpBlockTerm_step_erased hblk ?_
  rw [← List.map_reverse]
  ipm enter as [hsl, hcont]
  ipm goal apply by wpOps_of_check_gen c hab0 hrc0 hr1 hr2 hds hchk hz
  ipm goal split left [hsl]; · ipm goal exact hsl
  ipm intro env', [pure hall, hspec]
  have hcond : envGet env' condIdx = expCond.denote c := by
    simpa [envGetList] using hall ([condIdx], [expCond]) (by simp)
  rw [hterm]; ipm exit
  refine ProofLib.Arm64.V4.wpTerm_condBr_erased ?_
  rw [hcond, hall (tIdxs, expT) (by simp), hall (fIdxs, expF) (by simp)]
  ipm enter as [_, hcont, hspec]; ipm goal apply hyp hcont; ipm goal exact hspec

theorem wpOps_prefix_of_check
    {envCtx : Arm64EnvCtx} {cfg : Arm64CallCfg} {ab : AllocaId → BitVec 64}
    {onExit : ProcessOutcome → List (AsmCore.Effect Arm64.RegWidth) → Prop}
    {K : List Val → SepProp}
    (c : BSemCtx) (hab0 : ab 0 = c.ab0) (hrc0 : envCtx.symAddr 0 = c.rcBase)
    (hr1 : 1 ≤ c.rateLanes) (hr2 : c.rateLanes ≤ 25) (hds : c.ds &&& 0x80#8 = 0#8)
    {ops : List Op} {argIdxs : List Nat} {initEnv expArgs : List BVal}
    {initSlots finalSlots : List (BBase × BitVec 64 × BSlot)} {isZero : Bool}
    (hchk : checkKeccakBlockOps c.rateLanes ops initEnv initSlots finalSlots [(argIdxs, expArgs)] isZero = true)
    (hz : isZero = true → c.s0 = keccakZeroState ∧ c.s1 = keccakZeroState := by intro h; cases h) :
    (bSlotsProp c initSlots ∗
     (∀ₛ env' : List Val,
       ⌜envGetList env' argIdxs = expArgs.map (BVal.denote c)⌝ ∗
       bSlotsProp c finalSlots -∗ K env')) ⊢
    wpOps arm64V4Arch .erased envCtx cfg ab onExit ops (initEnv.map (BVal.denote c)) K := by
  ipm enter as [hsl, hcont]
  ipm goal apply by wpOps_of_check_gen c hab0 hrc0 hr1 hr2 hds hchk hz
  ipm goal split left [hsl]; · ipm goal exact hsl
  ipm intro env', [pure hall, hspec]
  ipm have hcont' from hyp hcont with [val env']
  ipm goal apply hyp hcont'; ipm goal split left []
  · ipm goal pure; exact hall (argIdxs, expArgs) (by simp)
  · ipm goal exact hspec

/-! ## 4. Slot-List Constructors, `scratchChain`, & Semantic Bridges -/

@[expose] def dualSlotsList (base : BBase) (off : Nat) (xored : Bool := false) :
    List (BBase × BitVec 64 × BSlot) :=
  (List.range 25).map fun i => (base, BitVec.ofNat 64 (off + 16 * i), .q128 (if xored then .xored i else .lane i))

@[expose] def scratchSlotsList (base : BBase) (off n : Nat) : List (BBase × BitVec 64 × BSlot) :=
  (List.range n).map fun i => (base, BitVec.ofNat 64 (off + 16 * i), .scr)

/-- Context-independent chain of `n` consecutive 16-byte scratch slots starting at `base + off`. -/
@[expose] def scratchChain (base : BitVec 64) (off : Nat) : Nat → SepProp
  | 0 => emp
  | n + 1 => scratchSlot128 (base + BitVec.ofNat 64 off) ∗ scratchChain base (off + 16) n

@[expose] def uninit16SlotsList (base : BBase) (off n : Nat) : List (BBase × BitVec 64 × BSlot) :=
  (List.range n).map fun i => (base, BitVec.ofNat 64 (off + 16 * i), .u16)

@[expose] def zero16SlotsList (base : BBase) (off n : Nat) : List (BBase × BitVec 64 × BSlot) :=
  (List.range n).map fun i => (base, BitVec.ofNat 64 (off + 16 * i), .q128 .zero)

@[expose] def loopSlotsList (slots : List (BitVec 64 × Option Nat)) (xored : Bool := false) :
    List (BBase × BitVec 64 × BSlot) :=
  slots.map fun (off, ol) => (.ab0, off, match ol with
    | some i => .q128 (if xored then .xored i else .lane i) | none => .scr)

@[expose] def blkSlotsList (base : BBase) (off nPairs : Nat) (is1 : Bool) :
    List (BBase × BitVec 64 × BSlot) :=
  ((List.range nPairs).map fun i => (base, BitVec.ofNat 64 (off + 16 * i), .q128 (.blk is1 (16 * i)))) ++
  [(base, BitVec.ofNat 64 (off + 16 * nPairs), .d64 is1)]

@[expose] def pad1PreSlotsList (base : BBase) (off nPairs : Nat) : List (BBase × BitVec 64 × BSlot) :=
  ((List.range nPairs).map fun i => (base, BitVec.ofNat 64 (off + 16 * i), .q128 (.blk true (16 * i)))) ++
  [(base, BitVec.ofNat 64 (off + 16 * nPairs), .pad1PreTail)]

@[expose] def sqzSlotsList (base : BBase) (off nPairs : Nat) (is1 : Bool) :
    List (BBase × BitVec 64 × BSlot) :=
  (List.range nPairs).map fun p => (base, BitVec.ofNat 64 (off + 16 * p), .q128 (.sqz is1 p))

private theorem range_slots_succ (base : BBase) (off : Nat) (f : Nat → BSlot) (n : Nat) :
    ((List.range (n + 1)).map fun i => (base, BitVec.ofNat 64 (off + 16 * i), f i)) =
    (base, BitVec.ofNat 64 off, f 0) ::
      (List.range n).map fun i => (base, BitVec.ofNat 64 (off + 16 + 16 * i), f (i + 1)) := by
  rw [List.range_succ_eq_map, List.map_cons, List.map_map]; simp only [Nat.mul_zero, Nat.add_zero]
  congr 1; apply List.map_congr_left; intro i _
  simp only [Function.comp_def, show off + 16 * (i + 1) = off + 16 + 16 * i by omega]

theorem bSlotsProp_scratch_eq (c : BSemCtx) (base : BBase) :
    ∀ (off n : Nat), bSlotsProp c (scratchSlotsList base off n) = scratchChain (base.denote c) off n
  | _, 0 => rfl
  | off, n + 1 => by
    rw [scratchSlotsList, range_slots_succ]
    exact congrArg _ (bSlotsProp_scratch_eq c base (off + 16) n)

theorem uninit16s_elim_scratchChain {Q : SepProp} [AtomSep.IPM.ElimUninit Q] (base : BitVec 64) :
    ∀ (off n : Nat), 16 * n ≤ 2 ^ 64 →
      (ptsToUninit (base + BitVec.ofNat 64 off) (16 * n) ∗ (scratchChain base off n -∗ Q)) ⊢ Q
  | _, 0, _ => by
    rw [Nat.mul_zero, AtomSep.ptsToUninit_zero]; dsimp only [scratchChain]
    ipm enter as [hu, hk]; ipm goal apply hyp hk; ipm goal exact hu
  | off, n + 1, hn => by
    have hsp : ptsToUninit (base + BitVec.ofNat 64 off) (16 * (n + 1)) =
        (ptsToUninit (base + BitVec.ofNat 64 off) 16 ∗
         ptsToUninit (base + BitVec.ofNat 64 (off + 16)) (16 * n)) := by
      rw [show 16 * (n + 1) = 16 + 16 * n by omega, ptsToUninit_add (by omega),
        AtomSep.atomAddr_add_off_add]
    ipm enter as [hu, hk]; ipm have [hu1, huRest] consuming hu by Entails.of_eq hsp
    ipm goal apply by uninit16_elim_scratch (Q := Q) (base + BitVec.ofNat 64 off)
    ipm goal split left [hu1]; · ipm goal exact hu1
    ipm intro hs1; ipm goal apply by uninit16s_elim_scratchChain (Q := Q) base (off + 16) n (by omega)
    ipm goal split left [huRest]; · ipm goal exact huRest
    ipm intro hsRest; ipm goal apply hyp hk; dsimp only [scratchChain]; ipm frame

theorem scratchChain_bupd_uninit16 (base : BitVec 64) :
    ∀ (off n : Nat), 16 * n ≤ 2 ^ 64 →
      scratchChain base off n ⊢ |==> ptsToUninit (base + BitVec.ofNat 64 off) (16 * n)
  | _, 0, _ => by
    rw [Nat.mul_zero, AtomSep.ptsToUninit_zero]; exact AtomSep.bupd_intro emp
  | off, n + 1, hn => by
    dsimp only [scratchChain]; ipm enter as [h1, hrest]
    ipm update u1 consuming h1 by scratchSlot128_bupd_uninit _
    ipm update u2 consuming hrest by scratchChain_bupd_uninit16 base (off + 16) n (by omega)
    ipm update intro
    rw [show 16 * (n + 1) = 16 + 16 * n by omega, ptsToUninit_add (by omega),
      AtomSep.atomAddr_add_off_add]; ipm frame

private theorem ptsTo_range_b128 (c : BSemCtx) (base : BBase) :
    ∀ (n off : Nat) (g : Nat → B128), 16 * n ≤ 2 ^ 64 →
      ptsTo (base.denote c + BitVec.ofNat 64 off) .full
        (((List.range n).map fun i => leBytes128 ((g i).denote c)).flatten) =
      bSlotsProp c ((List.range n).map fun i => (base, BitVec.ofNat 64 (off + 16 * i), .q128 (g i)))
  | 0, _, _, _ => by simp [bSlotsProp, AtomSep.ptsTo_nil]
  | n + 1, off, g, hn => by
    have hlen : (((List.range n).map fun i => leBytes128 ((g (i + 1)).denote c)).flatten).length = 16 * n := by
      simp [List.length_flatten, List.map_map, Function.comp_def, AtomSep.Pure.leBytes128_length]; omega
    conv_lhs =>
      rw [List.range_succ_eq_map, List.map_cons, List.map_map, List.flatten_cons]
      simp only [Function.comp_def, Nat.succ_eq_add_one]
    rw [ptsTo_append (by rw [AtomSep.Pure.leBytes128_length, hlen]; omega),
      AtomSep.Pure.leBytes128_length, AtomSep.atomAddr_add_off_add, range_slots_succ]
    exact congrArg _ (ptsTo_range_b128 c base n (off + 16) (fun i => g (i + 1)) (by omega))

theorem ptsTo_packDualState_eq_bSlots (c : BSemCtx) (base : BBase) (off : Nat) (xored : Bool := false) :
    ptsTo (base.denote c + BitVec.ofNat 64 off) .full
      (packDualState (if xored then c.s0' else c.s0) (if xored then c.s1' else c.s1)) =
    bSlotsProp c (dualSlotsList base off xored) := by
  have h := ptsTo_range_b128 c base 25 off (fun i => if xored then .xored i else .lane i) (by decide)
  cases xored <;> simpa [packDualState, dualSlotsList, B128.denote] using h

private theorem bSlots_range_q128_to_scratch (c : BSemCtx) (base : BBase) :
    ∀ (n off : Nat) (g : Nat → B128),
      bSlotsProp c ((List.range n).map fun i => (base, BitVec.ofNat 64 (off + 16 * i), .q128 (g i))) ⊢
      scratchChain (base.denote c) off n
  | 0, _, _ => Entails.rfl
  | n + 1, off, g => by
    rw [range_slots_succ]
    exact AtomSep.sepConj_mono (ptsTo_to_scratchSlot128 _ _)
      (bSlots_range_q128_to_scratch c base n (off + 16) (fun i => g (i + 1)))

theorem packDualState_to_scratchChain (base : BitVec 64) (off : Nat) (s0 s1 : KeccakState) :
    ptsTo (base + BitVec.ofNat 64 off) .full (packDualState s0 s1) ⊢ scratchChain base off 25 := by
  let c : BSemCtx := ⟨17, 0x06#8, base, 0#64, .full, s0, s1, [], [], []⟩
  exact Entails.trans (Entails.of_eq (by simpa [dualSlotsList, BBase.denote, c] using
    (ptsTo_packDualState_eq_bSlots c .ab0 off false))) (bSlots_range_q128_to_scratch c .ab0 25 off .lane)

theorem ptsTo_zero16s_eq_bSlots (c : BSemCtx) (base : BBase) :
    ∀ (off n : Nat), 16 * n ≤ 2 ^ 64 →
      ptsTo (base.denote c + BitVec.ofNat 64 off) .full (List.replicate (16 * n) 0#8) =
      bSlotsProp c (zero16SlotsList base off n)
  | _, 0, _ => by simp [zero16SlotsList, bSlotsProp, AtomSep.ptsTo_nil]
  | off, n + 1, hn => by
    rw [show 16 * (n + 1) = 16 + 16 * n by omega, List.replicate_add,
      ptsTo_append (by simp; omega), List.length_replicate,
      AtomSep.atomAddr_add_off_add, ptsTo_zero16s_eq_bSlots c base (off + 16) n (by omega)]
    conv_rhs => rw [zero16SlotsList, range_slots_succ (f := fun _ => .q128 .zero)]
    simp [bSlotsProp, BSlot.denote, B128.denote, leBytes128_zero_eq, zero16SlotsList]

theorem loopSlotsProp_eq_bSlots (c : BSemCtx) (slots : List (BitVec 64 × Option Nat))
    (xored : Bool := false) :
    loopSlotsProp c.ab0 (if xored then c.s0' else c.s0) (if xored then c.s1' else c.s1) slots =
    bSlotsProp c (loopSlotsList slots xored) := by
  induction slots with
  | nil => rfl
  | cons hd tl ih =>
    rcases hd with ⟨off, ol⟩; cases ol <;> cases xored <;>
      (simp only [loopSlotsProp, loopSlotsList, List.map_cons, bSlotsProp,
        BSlot.denote, BBase.denote, B128.denote, ↓reduceIte, Bool.false_eq_true]
       exact congrArg _ (by simpa [loopSlotsList] using ih))

private theorem ptsTo_split_q128_prefix (c : BSemCtx) (base : BBase) (is1 : Bool)
    (bs : List (BitVec 8)) (hbnd : bs.length ≤ 2 ^ 64) :
    ∀ (n off byteOff : Nat),
      byteOff + 16 * n ≤ bs.length →
      (∀ i < n, word128OfBytesLE bs (byteOff + 16 * i) =
        word128OfBytesLE (if is1 then c.blk1 else c.blk0) (byteOff + 16 * i)) →
      ptsTo (base.denote c + BitVec.ofNat 64 off) .full (bs.drop byteOff) =
      (bSlotsProp c ((List.range n).map fun i =>
          (base, BitVec.ofNat 64 (off + 16 * i), .q128 (.blk is1 (byteOff + 16 * i)))) ∗
       ptsTo (base.denote c + BitVec.ofNat 64 (off + 16 * n)) .full (bs.drop (byteOff + 16 * n)))
  | 0, _, _, _, _ => by simp [bSlotsProp]
  | n + 1, off, byteOff, hle, hword => by
    have hw0 := hword 0 (by omega); simp only [Nat.mul_zero, Nat.add_zero] at hw0
    rw [ptsTo_split_drop _ .full (bs.drop byteOff) 16 (by simp; omega) (by simp; omega),
      List.drop_drop, AtomSep.atomAddr_add_off_add,
      ← AtomSep.Pure.leBytes128_word128OfBytesLE (by omega), hw0, range_slots_succ]
    dsimp only [bSlotsProp, BSlot.denote]; simp only [Nat.mul_zero, Nat.add_zero, sepConj_assoc]
    rw [show word128OfBytesLE (if is1 then c.blk1 else c.blk0) byteOff =
        (B128.blk is1 byteOff).denote c by cases is1 <;> rfl]
    congr 1
    rw [ptsTo_split_q128_prefix c base is1 bs hbnd n (off + 16) (byteOff + 16) (by omega)
      (fun i hi => by
        simpa [show byteOff + 16 * (i + 1) = byteOff + 16 + 16 * i by omega] using hword (i + 1) (by omega)),
      show off + 16 + 16 * n = off + 16 * (n + 1) by omega,
      show byteOff + 16 + 16 * n = byteOff + 16 * (n + 1) by omega]
    congr 2; apply List.map_congr_left; intro i _
    rw [show byteOff + 16 * (i + 1) = byteOff + 16 + 16 * i by omega]

theorem ptsTo_blk_eq_bSlots (c : BSemCtx) (base : BBase) (off nPairs : Nat) (is1 : Bool)
    (hr : c.rateLanes = 2 * nPairs + 1) (hn : nPairs ≤ 12) :
    ptsTo (base.denote c + BitVec.ofNat 64 off) .full (if is1 then c.blk1 else c.blk0) =
    bSlotsProp c (blkSlotsList base off nPairs is1) := by
  have hlen : (if is1 then c.blk1 else c.blk0).length = c.rateBytes := by
    cases is1 <;> exact keccakLastBlock_length c.rateBytes c.ds _
  have hrb : c.rateBytes = 16 * nPairs + 8 := by simp [BSemCtx.rateBytes, hr]; omega
  have hlo : c.lastOff = 16 * nPairs := by simp [BSemCtx.lastOff, hr]; omega
  have hsp := ptsTo_split_q128_prefix c base is1 (if is1 then c.blk1 else c.blk0)
    (by omega) nPairs off 0 (by omega) (fun _ _ => rfl)
  simp only [List.drop_zero, Nat.zero_add] at hsp
  rw [hsp, blkSlotsList, bSlotsProp_append]
  dsimp only [bSlotsProp]; rw [sepConj_emp]; congr 1
  have ht : (if is1 then c.blk1 else c.blk0).drop (16 * nPairs) =
      leBytes64 (word64OfBytesLE (if is1 then c.blk1 else c.blk0) c.lastOff) := by
    rw [AtomSep.Pure.leBytes64_word64OfBytesLE (by omega), hlo,
      List.take_of_length_le (by simp [hlen, hrb])]
  rw [ht]; cases is1 <;> rfl

theorem ptsTo_pad1Pre_eq_bSlots (c : BSemCtx) (base : BBase) (off nPairs : Nat)
    (hr : c.rateLanes = 2 * nPairs + 1) (hn : nPairs ≤ 12) (hds : c.ds &&& 0x80#8 = 0#8) :
    (ptsTo (base.denote c + BitVec.ofNat 64 off) .full (c.pad1Pre.take (c.rateBytes - 1)) ∗
     ptsTo (base.denote c + BitVec.ofNat 64 (off + (c.rateBytes - 1))) .full
       [c.pad1Pre.getD (c.rateBytes - 1) 0#8]) =
    bSlotsProp c (pad1PreSlotsList base off nPairs) := by
  have hrb : c.rateBytes = 16 * nPairs + 8 := by simp [BSemCtx.rateBytes, hr]; omega
  have hlo : c.lastOff = 16 * nPairs := by simp [BSemCtx.lastOff, hr]; omega
  have hpre_len : c.pad1Pre.length = c.rateBytes := pad1Pre_length_eq (by omega) c.ds c.msg1
  have ht_len : (c.pad1Pre.take (c.rateBytes - 1)).length = c.rateBytes - 1 := by simp [hpre_len]
  have hsp := ptsTo_split_q128_prefix c base true (c.pad1Pre.take (c.rateBytes - 1))
    (by omega) nPairs off 0 (by omega) (fun i hi => by
      simp only [Nat.zero_add, ↓reduceIte]
      exact word128OfBytesLE_padPreLast_take (by omega) hds c.msg1 (by omega))
  simp only [List.drop_zero, Nat.zero_add] at hsp
  rw [hsp, pad1PreSlotsList, bSlotsProp_append, sepConj_assoc]
  dsimp only [bSlotsProp, BSlot.denote]; rw [sepConj_emp]; congr 1
  rw [hlo, show base.denote c + BitVec.ofNat 64 (off + (c.rateBytes - 1)) =
      base.denote c + BitVec.ofNat 64 (off + 16 * nPairs) + 7#64 by
    rw [AtomSep.atomAddr_add_off_add, show off + 16 * nPairs + 7 = off + (c.rateBytes - 1) by omega]]

theorem ptsToUninit16s_eq_bSlots (c : BSemCtx) (base : BBase) :
    ∀ (off n : Nat), 16 * n ≤ 2 ^ 64 →
      ptsToUninit (base.denote c + BitVec.ofNat 64 off) (16 * n) =
      bSlotsProp c (uninit16SlotsList base off n)
  | _, 0, _ => by simp [uninit16SlotsList, bSlotsProp, AtomSep.ptsToUninit_zero]
  | off, n + 1, hn => by
    rw [show 16 * (n + 1) = 16 + 16 * n by omega, ptsToUninit_add (by omega),
      AtomSep.atomAddr_add_off_add, ptsToUninit16s_eq_bSlots c base (off + 16) n (by omega)]
    conv_rhs => rw [uninit16SlotsList, range_slots_succ (f := fun _ => .u16)]
    rfl

theorem bSlots_sqz_eq_extract (c : BSemCtx) (base : BBase) (off nPairs : Nat) (is1 : Bool)
    (hle : 2 * nPairs ≤ c.rateLanes) (hn : 16 * nPairs ≤ 2 ^ 64) :
    bSlotsProp c (sqzSlotsList base off nPairs is1) =
    ptsTo (base.denote c + BitVec.ofNat 64 off) .full
      ((keccakExtractRate c.rateLanes (if is1 then c.s1 else c.s0)).take (16 * nPairs)) := by
  rw [sqzSlotsList, ← ptsTo_range_b128 c base nPairs off (.sqz is1) hn]; congr 1
  have hpair : ∀ k : Nat,
      ((List.range k).map fun p => leBytes128 ((B128.sqz is1 p).denote c)).flatten =
      ((List.range (2 * k)).map fun idx =>
        unpackLane64 ((if is1 then c.s1 else c.s0).getD idx 0#64)).flatten := by
    intro k; induction k with
    | zero => rfl
    | succ k ih =>
      rw [List.range_succ, List.map_append, List.flatten_append, ih,
        show 2 * (k + 1) = 2 * k + 1 + 1 by omega,
        List.range_succ, List.range_succ, List.append_assoc, List.map_append, List.flatten_append]
      congr 1; simp [B128.denote, zip_dualLanes_eq]
  rw [hpair nPairs]
  have hsplit : List.range c.rateLanes =
      List.range (2 * nPairs) ++ (List.range (c.rateLanes - 2 * nPairs)).map (2 * nPairs + ·) := by
    have := @List.range_add (2 * nPairs) (c.rateLanes - 2 * nPairs)
    rwa [Nat.add_sub_of_le hle] at this
  unfold keccakExtractRate; rw [hsplit, List.map_append, List.flatten_append]
  have hpfx : (((List.range (2 * nPairs)).map fun idx =>
      unpackLane64 ((if is1 then c.s1 else c.s0).getD idx 0#64)).flatten).length = 16 * nPairs := by
    simp [List.length_flatten, List.map_map, Function.comp_def,
      show ∀ w : BitVec 64, (unpackLane64 w).length = 8 from fun _ => rfl]; omega
  rw [List.take_append_of_le_length (by omega), List.take_of_length_le (by omega)]

@[expose] def loopParamsBVal (xored : Bool) (rcBaseBVal rcOffBVal : BVal) (passBVs : List BVal) :
    List KParamDesc → List BVal
  | [] => []
  | .lane k :: rest =>
    .v128 (if xored then .xored k else .lane k) :: loopParamsBVal xored rcBaseBVal rcOffBVal passBVs rest
  | .rcBase :: rest => rcBaseBVal :: loopParamsBVal xored rcBaseBVal rcOffBVal passBVs rest
  | .rcOff :: rest => rcOffBVal :: loopParamsBVal xored rcBaseBVal rcOffBVal passBVs rest
  | .abOff off :: rest => .ptr .ab0 off :: loopParamsBVal xored rcBaseBVal rcOffBVal passBVs rest
  | .pass i :: rest => passBVs.getD i (.const64 0#64) :: loopParamsBVal xored rcBaseBVal rcOffBVal passBVs rest

@[expose] def loopExitBVal (rcBaseBVal : BVal) (passBVs : List BVal) :
    List KExitDesc → List BVal
  | [] => []
  | .lane k :: rest => .v128 (.lane k) :: loopExitBVal rcBaseBVal passBVs rest
  | .rcBase :: rest => rcBaseBVal :: loopExitBVal rcBaseBVal passBVs rest
  | .abOff off :: rest => .ptr .ab0 off :: loopExitBVal rcBaseBVal passBVs rest
  | .pass i :: rest => passBVs.getD i (.const64 0#64) :: loopExitBVal rcBaseBVal passBVs rest

private theorem getD_map_bVal (c : BSemCtx) (l : List BVal) (i : Nat) :
    (l.getD i (.const64 0#64)).denote c = (l.map (BVal.denote c)).getD i (.int .w64 0#64) := by
  induction l generalizing i with
  | nil => rfl
  | cons _ _ ih => cases i with | zero => rfl | succ j => exact ih j

theorem map_loopParamsBVal (c : BSemCtx) (xored : Bool) (rcBaseBVal rcOffBVal : BVal)
    (rcBaseAddr rcOffVal : BitVec 64) (passBVs : List BVal) (params : List KParamDesc)
    (hrc : rcBaseBVal.denote c = .int .w64 rcBaseAddr)
    (hoff : rcOffBVal.denote c = .int .w64 rcOffVal) :
    (loopParamsBVal xored rcBaseBVal rcOffBVal passBVs params).map (BVal.denote c) =
      evalLoopParams c.ab0 (if xored then c.s0' else c.s0) (if xored then c.s1' else c.s1)
        rcBaseAddr rcOffVal (passBVs.map (BVal.denote c)) params := by
  induction params with
  | nil => rfl
  | cons hd tl ih =>
    cases hd with
    | lane k =>
      cases xored <;> simp [loopParamsBVal, evalLoopParams, BVal.denote, B128.denote, ih]
    | rcBase => simp [loopParamsBVal, evalLoopParams, hrc, ih]
    | rcOff => simp [loopParamsBVal, evalLoopParams, hoff, ih]
    | abOff off => simp [loopParamsBVal, evalLoopParams, BVal.denote, BBase.denote, ih]
    | pass i => rw [loopParamsBVal, List.map_cons, evalLoopParams, getD_map_bVal, ih]

theorem map_loopExitBVal (c : BSemCtx) (rcBaseBVal : BVal) (rcBaseAddr : BitVec 64)
    (passBVs : List BVal) (exitArgs : List KExitDesc)
    (hrc : rcBaseBVal.denote c = .int .w64 rcBaseAddr) :
    (loopExitBVal rcBaseBVal passBVs exitArgs).map (BVal.denote c) =
      evalLoopExitArgs c.ab0 c.s0 c.s1 rcBaseAddr (passBVs.map (BVal.denote c)) exitArgs := by
  induction exitArgs with
  | nil => rfl
  | cons hd tl ih =>
    cases hd with
    | lane k => simp [loopExitBVal, evalLoopExitArgs, BVal.denote, B128.denote, ih]
    | rcBase => simp [loopExitBVal, evalLoopExitArgs, hrc, ih]
    | abOff off => simp [loopExitBVal, evalLoopExitArgs, BVal.denote, BBase.denote, ih]
    | pass i => rw [loopExitBVal, List.map_cons, evalLoopExitArgs, getD_map_bVal, ih]

end LibsignalBinary.Proofs.Crypto.MlKem.KeccakNeonBlockSim
