/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import Computational.Proofs.WordRAMVM.ISA -- proof-setup: allow-public-import
public import Computational.Proofs.WordRAMVM.Stmt -- proof-setup: allow-public-import
public import Computational.Proofs.WordRAMVM.InterpreterBulk -- proof-setup: allow-public-import
public import Computational.Proofs.WordRAMVM.Soundness1 -- proof-setup: allow-public-import
public import Computational.Proofs.WordRAMVM.FunVM.Syntax -- proof-setup: allow-public-import
public import Computational.Proofs.WordRAMVM.FunVM.Repr -- proof-setup: allow-public-import
public import Computational.Proofs.WordRAMVM.FunVM.WireCodec -- proof-setup: allow-public-import
public import Computational.Proofs.WordRAMVM.FunVM.WireCodecRT -- proof-setup: allow-public-import
public import Computational.Proofs.WordRAMVM.FunVM.CompileOps -- proof-setup: allow-public-import
public import Computational.Proofs.WordRAMVM.FunVM.CompileBytes -- proof-setup: allow-public-import

/-!
# FunVM Full Statement & Program Compiler (`Compile.lean`)

Compiles arbitrary well-formed `FProg` programs (all 27 pure atoms, `randBytes`, `skip`, `seq`,
`ifTrue`, `whileTrue`, `call` with `frameOff = nLocals + 8`, and `oracle` via `WireCodecRT` +
`VMInstr.query`) into `VMProg` with the 9 `WireCodecRT` runtime helpers installed at `p.size`.

Exports:
- `compileFStmt`, `compileFFunc`, `compileFProg`, `FunProgLoaded`
- `stmtCodeLen_compileFStmt_le`, `totalInstrs_compileFProg_le`, `progFitsW_compileFProg`
- `execAt_to_detReach`: generic bridge from `WireCodec.ExecAt` to `CompileOps.DetReach`
- `compileFStmt_sound` and `compileFProg_sound`: single-pass structural induction giving both
  exact `OracleComp` coupling to `Syntax.evalFStmt` and fuel-free `LocalStepSafe` / `bank0`
  preservation.
-/

namespace Computational.Proofs.WordRAMVM.FunVM.Compile

open MainSecurity (BitCodec Fits RAMBinOp ShortAnsAt eqOnAnsAt packBits restrictAnsAt
  specAnsAt supportAnsAt unpackWords wordsFor writeWords)
open Computational.Proofs.WordRAMVM.ISA (VMBulkOp VMFunc VMInstr VMProg VMResult VMState
  fetchInstr instrFitsW vmCallEnter vmQueryStep vmRun vmStep)
open Computational.Proofs.WordRAMVM.Stmt (CodeAt Stmt compileFunc compileStmt stmtCodeLen)
open Computational.Proofs.WordRAMVM.InterpreterBulk (progFitsW totalInstrs)
open Computational.Proofs.WordRAMVM.FunVM.Syntax (FCost FEnv FFunc FProg FStmt FVal FVar
  OracleHandler WireSchema evalFStmt evalFStmtStep evalPureAtom fOptBind fOptMap mkCalleeEnv
  sampleBytes)
open Computational.Proofs.WordRAMVM.FunVM.Repr (FrameRel ReprFVal)
open Computational.Proofs.WordRAMVM.FunVM.WireCodec (BufFits BufSliceEq BufZeroTail ExecAt
  PresOutside2 PureInstrSafe PureStepsSafe)
open Computational.Proofs.WordRAMVM.FunVM.WireCodecRT (WireRTIds WireRTLoaded compileDecSchema
  compileEncSchema decHeapBase decHeapBound decHeapPerBit decRemUsed decScratchRegs decStepBase
  decStepPerBit encScratchRegs encStepBase encStepPerBit rtAllocZeroBufBody rtAllocZeroBufSpec
  rtDecBytesBody rtDecFixedBitsBody rtDecNatBody rtEncBytesBody rtEncFixedBitsBody rtEncNatBody
  rtMaxRegs rtReadBitBody rtWriteBitBody)
open Computational.Proofs.WordRAMVM.FunVM.CompileOps (DetReach FunPost FunStateOk FunTriple
  JointReach LocalInstrSafe LocalStepSafe PIte PSeq PWhile PureAtomPre RegionPreserved RunSafeOn
  compileIfTrue compileWhileTrue costLe costSub detRun detRunBulk detRunHeap detRunSafe detSafe1
  detStep1 fIteSem fSeqSem fWhileSem isStraightInstr straightStmt)
open Computational.Proofs.WordRAMVM.FunVM.CompileBytes (RandBytesPre compilePureAtom
  compileRandBytes isPureAtom)

local infixr:65 " ;; " => Stmt.seq

public section

/-! ## Section 1: Compiler Definitions -/

/-- The 9 `WireCodecRT` function IDs placed contiguously starting at `base`. -/
@[expose] def wireRTIdsAt (base : Nat) : WireRTIds :=
  { allocZeroBufId := base + 0
    writeBitId     := base + 1
    readBitId      := base + 2
    encNatId       := base + 3
    decNatId       := base + 4
    encFixedBitsId := base + 5
    decFixedBitsId := base + 6
    encBytesId     := base + 7
    decBytesId     := base + 8 }

/-- The 9 compiled `WireCodecRT` runtime functions. -/
@[expose] def wireRTFuncs (w : Nat) : Array VMFunc :=
  #[ compileFunc rtAllocZeroBufBody,
     compileFunc (rtWriteBitBody w),
     compileFunc (rtReadBitBody w),
     compileFunc (rtEncNatBody w),
     compileFunc (rtDecNatBody w),
     compileFunc (rtEncFixedBitsBody w),
     compileFunc (rtDecFixedBitsBody w),
     compileFunc (rtEncBytesBody w),
     compileFunc (rtDecBytesBody w) ]

/-- Copy call arguments `args` into callee slots `frameOff + 0 .. frameOff + args.length - 1`. -/
@[expose] def compileCallArgs (frameOff : Nat) : Nat → List FVar → List VMInstr
  | _, [] => []
  | i, a :: rest => .mov (frameOff + i) a :: compileCallArgs frameOff (i + 1) rest

/-- Compile `.call dst fnId args` with fixed `frameOff = nLocals + 8`. -/
@[expose] def compileCall (nLocals dst fnId : Nat) (args : List FVar) : Stmt :=
  straightStmt (compileCallArgs (nLocals + 8) 0 args) ;;
  .call fnId (nLocals + 8) ;;
  .mov dst (nLocals + 8)

/-- Compile `.oracle dst qS aS qVar qCapVar aCapVar` using `WireCodecRT` and `VMInstr.query`.
    Scratch layout at caller `fp`:
    - `nLocals + 0`: `qBuf` pointer
    - `nLocals + 1`: `pos` (encode/decode bit cursor)
    - `nLocals + 2`: `qWords` (reused as `endReg` = `ansBitLen` after `.query`)
    - `nLocals + 3`: `aBuf` pointer
    - `nLocals + 4`: `ok` flag for `compileDecSchema`
    - `nLocals + 5`, `nLocals + 6`: arithmetic temporaries
    - `nLocals + 8`: `scratch` base for `rtAllocZeroBuf`, `compileEncSchema`, `compileDecSchema`. -/
@[expose] def compileOracle (rt : WireRTIds) (w nLocals dst : Nat)
    (qS aS : WireSchema) (qVar qCapVar aCapVar : FVar) : Stmt :=
  let rQBuf   := nLocals + 0
  let rPos    := nLocals + 1
  let rQWords := nLocals + 2
  let rABuf   := nLocals + 3
  let rOk     := nLocals + 4
  let rTmp1   := nLocals + 5
  let rTmp2   := nLocals + 6
  let scratch := nLocals + 8
  straightStmt [
    .load rTmp1 qCapVar 1,
    .const rTmp2 (w - 1),
    .bin .add rTmp1 rTmp1 rTmp2,
    .const rTmp2 w,
    .bin .div rQWords rTmp1 rTmp2,
    .mov scratch rQWords
  ] ;;
  .call rt.allocZeroBufId scratch ;;
  straightStmt [
    .mov rQBuf scratch,
    .const rPos 0
  ] ;;
  compileEncSchema rt qS qVar rQBuf rPos scratch ;;
  straightStmt [
    .load rTmp1 aCapVar 1,
    .const rTmp2 (w - 1),
    .bin .add rTmp1 rTmp1 rTmp2,
    .const rTmp2 w,
    .bin .div rTmp1 rTmp1 rTmp2,
    .alloc rABuf rTmp1
  ] ;;
  .query rQBuf rPos rABuf rQWords ;;
  .const rPos 0 ;;
  compileDecSchema rt aS rABuf rPos rQWords rOk dst scratch

/-- Compile any `FStmt` into a `WordRAMVM.Stmt`. -/
@[expose] def compileFStmt (rt : WireRTIds) (w nLocals : Nat) : FStmt → Stmt
  | .skip => .skip
  | .seq s1 s2 => compileFStmt rt w nLocals s1 ;; compileFStmt rt w nLocals s2
  | .ifTrue cond sT sE =>
      compileIfTrue nLocals cond (compileFStmt rt w nLocals sT) (compileFStmt rt w nLocals sE)
  | .whileTrue cond body =>
      compileWhileTrue nLocals cond (compileFStmt rt w nLocals body)
  | .call dst fnId args => compileCall nLocals dst fnId args
  | .randBytes dst nBytes => compileRandBytes nLocals dst nBytes
  | .oracle dst qS aS qVar qCapVar aCapVar =>
      compileOracle rt w nLocals dst qS aS qVar qCapVar aCapVar
  | s => compilePureAtom nLocals s

/-- Initialize callee non-parameter locals `arity .. nLocals - 1` to the global `.unit` sentinel `lo`. -/
@[expose] def initUnitLocals (arity nLocals lo : Nat) : List VMInstr :=
  (List.range (nLocals - arity)).map (fun j => .const (arity + j) lo)

/-- Compile a single `FFunc` body (with unit-local prologue). -/
@[expose] def compileFFuncBody (rt : WireRTIds) (w lo : Nat) (f : FFunc) : Stmt :=
  straightStmt (initUnitLocals f.arity f.nLocals lo) ;;
  compileFStmt rt w f.nLocals f.body

/-- Compile a single `FFunc` into a `VMFunc` (ending in `.ret`). -/
@[expose] def compileFFunc (rt : WireRTIds) (w lo : Nat) (f : FFunc) : VMFunc :=
  compileFunc (compileFFuncBody rt w lo f)

/-- Compile a full `FProg` into a `VMProg` with the 9 `WireCodecRT` runtime functions at `Array.size p`. -/
@[expose] def compileFProg (w lo : Nat) (p : FProg) : VMProg :=
  p.map (compileFFunc (wireRTIdsAt (Array.size p)) w lo) ++ wireRTFuncs w

/-- Predicate stating that a `VMProg` contains all compiled functions of `p` at `0 .. Array.size p - 1`
    and all 9 `WireCodecRT` runtime helpers at `rt`. Preserved when appending driver entrypoints. -/
structure FunProgLoaded (w lo : Nat) (p : FProg) (rt : WireRTIds) (prog : VMProg) : Prop where
  hFn : ∀ (i : Nat) (hi : i < Array.size p), prog[i]? = some (compileFFunc rt w lo p[i])
  hRT : WireRTLoaded w prog rt

/-! ## Section 2: Static Resource & Word-Fit Parameters -/

/-- Extra scratch registers beyond `nLocals + 8` needed by `.oracle` statements inside `s`. -/
@[expose] def stmtOracleRegs : FStmt → Nat
  | .seq s1 s2 => max (stmtOracleRegs s1) (stmtOracleRegs s2)
  | .ifTrue _ sT sE => max (stmtOracleRegs sT) (stmtOracleRegs sE)
  | .whileTrue _ body => stmtOracleRegs body
  | .oracle _ qS aS _ _ _ => max (encScratchRegs qS) (decScratchRegs aS) + rtMaxRegs
  | _ => 0

/-- Own frame size (in words) required by function `f` without counting nested user `.call`s. -/
@[expose] def funcOwnRegs (f : FFunc) : Nat :=
  f.nLocals + 8 + stmtOracleRegs f.body

/-- Maximum `nLocals` across all functions in `p`. -/
@[expose] def progMaxLocals (p : FProg) : Nat :=
  p.foldl (fun acc f => max acc f.nLocals) 0

/-- Maximum `funcOwnRegs` across all functions in `p`. -/
@[expose] def progMaxOwnRegs (p : FProg) : Nat :=
  p.foldl (fun acc f => max acc (funcOwnRegs f)) 0

/-- Sum of `nLocals` across all functions in `p` (for linear `totalInstrs` bound). -/
@[expose] def progSumLocals (p : FProg) : Nat :=
  p.foldl (fun acc f => acc + f.nLocals) 0

/-- Uniform step-multiplier constant covering all pure atoms, `randBytes`, `ite`/`while`, and
    `call` + unit-local prologue. -/
@[expose] def progStepMult (p : FProg) : Nat :=
  max 24 (progMaxLocals p + 3)

/-- Exact VM step bound of `compileOracle` for schemas `(qS, aS)` and capacities `(qCap, aCap)`. -/
@[expose] def oracleSteps (w : Nat) (qS aS : WireSchema) (qCap aCap : Nat) : Nat :=
  (5 * wordsFor w qCap + 17) +
  (encStepBase qS + encStepPerBit qS * qCap) +
  8 +
  (decStepBase aS + decStepPerBit aS * aCap)

/-- Exact VM heap bound of `compileOracle`. -/
@[expose] def oracleHeap (w : Nat) (aS : WireSchema) (qCap aCap : Nat) : Nat :=
  wordsFor w qCap + wordsFor w aCap + decHeapBound aS aCap

/-- Exact VM bulk-word bound of `compileOracle`. -/
@[expose] def oracleBulk (w : Nat) (qCap : Nat) : Nat :=
  wordsFor w qCap

end

/-! ### Private Size & Layout Helpers -/

private theorem hw_pos {w : Nat} (hw : 64 ≤ w) : 1 ≤ w :=
  Nat.le_trans (by decide : 1 ≤ 64) hw

private theorem pow32_ge_256 : 256 ≤ 2 ^ 32 :=
  Nat.pow_le_pow_right (by decide : 0 < 2) (by decide : 8 ≤ 32)

private theorem lt_pow32_of_le_255 {k : Nat} (hk : k ≤ 255) : k < 2 ^ 32 :=
  Nat.lt_of_le_of_lt hk (Nat.lt_of_lt_of_le (by decide : 255 < 256) pow32_ge_256)

private theorem add_lt_add_const {n a b : Nat} (h : a < b) : n + a < n + b :=
  Nat.add_lt_add_left h n

private theorem add_le_add_const {n a b : Nat} (h : a ≤ b) : n + a ≤ n + b :=
  Nat.add_le_add_left h n

private theorem add_ne_add_const {n a b : Nat} (h : a ≠ b) : n + a ≠ n + b :=
  fun heq => h (Nat.add_left_cancel heq)

private theorem lt_add_const {x n k : Nat} (h : x < n) : x < n + k :=
  Nat.lt_of_lt_of_le h (Nat.le_add_right n k)

private theorem ne_add_const {x n k : Nat} (h : x < n) : x ≠ n + k :=
  Nat.ne_of_lt (lt_add_const h)

private theorem add_ne_const {x n k : Nat} (h : x < n) : n + k ≠ x :=
  Ne.symm (ne_add_const h)

private theorem le_trans3 {a b c d : Nat} (h1 : a ≤ b) (h2 : b ≤ c) (h3 : c ≤ d) : a ≤ d :=
  Nat.le_trans (Nat.le_trans h1 h2) h3

private theorem le_trans4 {a b c d e : Nat}
    (h1 : a ≤ b) (h2 : b ≤ c) (h3 : c ≤ d) (h4 : d ≤ e) : a ≤ e :=
  Nat.le_trans (le_trans3 h1 h2 h3) h4

private theorem add_le_left {a b c : Nat} (h : a + b ≤ c) : a ≤ c :=
  Nat.le_trans (Nat.le_add_right a b) h

private theorem add_le_right {a b c : Nat} (h : a + b ≤ c) : b ≤ c :=
  Nat.le_trans (Nat.le_add_left b a) h

private theorem lt_of_add_lt_left {a b c : Nat} (h : a + b < c) : a < c :=
  Nat.lt_of_le_of_lt (Nat.le_add_right a b) h

private theorem le_of_max_left {a b c : Nat} (h : max a b ≤ c) : a ≤ c :=
  Nat.le_trans (Nat.le_max_left a b) h

private theorem le_of_max_right {a b c : Nat} (h : max a b ≤ c) : b ≤ c :=
  Nat.le_trans (Nat.le_max_right a b) h

private theorem max2_lt_1 {a b n : Nat} (h : max a b + 1 ≤ n) : a < n :=
  Nat.lt_of_le_of_lt (Nat.le_max_left a b) h

private theorem max2_lt_2 {a b n : Nat} (h : max a b + 1 ≤ n) : b < n :=
  Nat.lt_of_le_of_lt (Nat.le_max_right a b) h

private theorem max3_lt_2 {a b c n : Nat} (h : max a (max b c) + 1 ≤ n) : b < n :=
  Nat.lt_of_le_of_lt (Nat.le_trans (Nat.le_max_left b c) (Nat.le_max_right a _)) h

private theorem max3_lt_3 {a b c n : Nat} (h : max a (max b c) + 1 ≤ n) : c < n :=
  Nat.lt_of_le_of_lt (Nat.le_trans (Nat.le_max_right b c) (Nat.le_max_right a _)) h

private theorem max4_lt_3 {a b c d n : Nat} (h : max a (max b (max c d)) + 1 ≤ n) : c < n :=
  Nat.lt_of_le_of_lt (le_trans3 (Nat.le_max_left c d) (Nat.le_max_right b _) (Nat.le_max_right a _)) h

private theorem max4_lt_4 {a b c d n : Nat} (h : max a (max b (max c d)) + 1 ≤ n) : d < n :=
  Nat.lt_of_le_of_lt (le_trans3 (Nat.le_max_right c d) (Nat.le_max_right b _) (Nat.le_max_right a _)) h

private theorem add_max_left_le {k a b c : Nat} (h : k + max a b ≤ c) : k + a ≤ c :=
  Nat.le_trans (Nat.add_le_add_left (Nat.le_max_left a b) k) h

private theorem add_max_right_le {k a b c : Nat} (h : k + max a b ≤ c) : k + b ≤ c :=
  Nat.le_trans (Nat.add_le_add_left (Nat.le_max_right a b) k) h

private theorem add_max_left_lt {k a b c : Nat} (h : k + max a b < c) : k + a < c :=
  Nat.lt_of_le_of_lt (Nat.add_le_add_left (Nat.le_max_left a b) k) h

private theorem add_max_right_lt {k a b c : Nat} (h : k + max a b < c) : k + b < c :=
  Nat.lt_of_le_of_lt (Nat.add_le_add_left (Nat.le_max_right a b) k) h

private theorem fp_off_le {fp n lo maxAddr k : Nat}
    (hDisj : fp + n + 8 ≤ lo) (hLoMax : lo ≤ maxAddr) (hk : k ≤ 8) :
    fp + (n + k) ≤ maxAddr := by
  rw [← Nat.add_assoc]
  exact le_trans3 (Nat.add_le_add_left hk (fp + n)) hDisj hLoMax

private theorem fp_off_lt_lo {fp n lo k : Nat}
    (hDisj : fp + n + 8 ≤ lo) (hk : k < 8) : fp + (n + k) < lo := by
  rw [← Nat.add_assoc]
  exact Nat.lt_of_lt_of_le (Nat.add_lt_add_left hk (fp + n)) hDisj

private theorem fp_var_le {fp n lo maxAddr v : Nat}
    (hDisj : fp + n + 8 ≤ lo) (hLoMax : lo ≤ maxAddr) (hv : v < n) :
    fp + v ≤ maxAddr :=
  le_trans4 (Nat.add_le_add_left (Nat.le_of_lt hv) fp) (Nat.le_add_right (fp + n) 8) hDisj hLoMax

private theorem ne_fp_add_of_lt {a fp n k : Nat}
    (ha : a < fp + n) (hk : n ≤ k) : a ≠ fp + k :=
  Nat.ne_of_lt (Nat.lt_of_lt_of_le ha (Nat.add_le_add_left hk fp))

private theorem ne_fp_add_of_ge {a fp lo k : Nat}
    (hk : fp + k < lo) (ha : lo ≤ a) : a ≠ fp + k :=
  Nat.ne_of_gt (Nat.lt_of_lt_of_le hk ha)

private theorem ne_fp_add_of_disj {a fp n lo k : Nat}
    (hDisj : fp + n + 8 ≤ lo) (hk1 : n ≤ k) (hk2 : k < n + 8)
    (ha : a < fp + n ∨ lo ≤ a) : a ≠ fp + k := by
  rcases ha with h1 | h2
  · exact ne_fp_add_of_lt h1 hk1
  · exact ne_fp_add_of_ge
      (Nat.lt_of_lt_of_le (Nat.add_lt_add_left hk2 fp) (Nat.add_assoc fp n 8 ▸ hDisj)) h2

private theorem mul3_succ_le {cs m : Nat} (h : cs + 1 ≤ m) : 3 * cs + 3 ≤ 3 * m := by
  rw [← Nat.mul_succ]; exact Nat.mul_le_mul_left 3 h

private theorem sub_add_sub_eq {a b c : Nat} (h1 : a ≤ b) (h2 : b ≤ c) :
    (b - a) + (c - b) = c - a :=
  Nat.add_left_cancel (n := a) (by
    rw [← Nat.add_assoc, Nat.add_sub_of_le h1, Nat.add_sub_of_le h2,
      Nat.add_sub_of_le (Nat.le_trans h1 h2)])

private theorem sub_le_add_of_le {a b c d1 d2 : Nat}
    (h1 : a ≤ b) (h2 : b ≤ c) (hb : b - a ≤ d1) (hc : c - b ≤ d2) :
    c - a ≤ d1 + d2 := by
  rw [← sub_add_sub_eq h1 h2]; exact Nat.add_le_add hb hc

private theorem sub_le_of_eq_zero {a b c d : Nat}
    (h1 : a ≤ b) (h2 : b ≤ c) (hb : b - a ≤ 0) (hc : c - b ≤ d) :
    c - a ≤ d := by
  simpa only [Nat.zero_add] using sub_le_add_of_le h1 h2 hb hc

private theorem sub_sub_sub_eq {rf a b c : Nat} (h1 : a ≤ b) (h2 : b ≤ c) :
    rf - (b - a) - (c - b) = rf - (c - a) := by
  rw [Nat.sub_sub, sub_add_sub_eq h1 h2]

private theorem sub_succ_sub_eq {rf a b c rem : Nat}
    (h1 : a ≤ b) (h2 : b + 1 ≤ c) (hRF : rf - (b - a) = rem + 1) :
    rem - (c - (b + 1)) = rf - (c - a) := by
  have hba : (b - a) + 1 = b + 1 - a := (Nat.sub_add_comm h1).symm
  have hrem : rem = rf - (b + 1 - a) := by
    rw [← hba, ← Nat.sub_sub, hRF, Nat.add_sub_cancel]
  rw [hrem, sub_sub_sub_eq (Nat.le_trans h1 (Nat.le_succ b)) h2]

private theorem sub_le_of_succ_sub {rf a b c rem : Nat}
    (h1 : a ≤ b) (h2 : b + 1 ≤ c) (hRF : rf - (b - a) = rem + 1) (h3 : c - (b + 1) ≤ rem) :
    c - a ≤ rf := by
  have hlt : (b - a) + 1 ≤ rf :=
    Nat.sub_ne_zero_iff_lt.mp (by rw [hRF]; exact Nat.succ_ne_zero rem)
  have hba1 : b + 1 - a = (b - a) + 1 := Nat.sub_add_comm h1
  have hrem : rem = rf - (b + 1 - a) := by
    rw [hba1, ← Nat.sub_sub, hRF, Nat.add_sub_cancel]
  rw [← sub_add_sub_eq (Nat.le_trans h1 (Nat.le_succ b)) h2, Nat.add_comm]
  exact Nat.add_le_of_le_sub (hba1 ▸ hlt) (hrem ▸ h3)

private theorem sub_le_of_le_sub {rf a b c : Nat}
    (h1 : a ≤ b) (h2 : b ≤ c) (hba : b - a ≤ rf) (hcb : c - b ≤ rf - (b - a)) :
    c - a ≤ rf := by
  rw [← sub_add_sub_eq h1 h2, Nat.add_comm]
  exact Nat.add_le_of_le_sub hba hcb

private theorem le_sub_of_add_le_le {a b d rf : Nat}
    (h1 : a + b ≤ rf) (h2 : d ≤ a) : b ≤ rf - d :=
  Nat.le_sub_of_add_le' (Nat.le_trans (Nat.add_le_add_right h2 b) h1)

private theorem costLe_of_add_left {c1 c2 b : FCost} (h : costLe (c1 + c2) b) : costLe c1 b :=
  ⟨Nat.le_trans (Nat.le_add_right _ _) h.1,
   Nat.le_trans (Nat.le_add_right _ _) h.2.1,
   Nat.le_trans (Nat.le_add_right _ _) h.2.2.1,
   Nat.le_trans (Nat.le_add_right _ _) h.2.2.2⟩

private theorem costLe_sub_of_add {c1 c2 b : FCost} (h : costLe (c1 + c2) b) :
    costLe c2 (costSub b c1) :=
  ⟨Nat.le_sub_of_add_le' h.1, Nat.le_sub_of_add_le' h.2.1,
   Nat.le_sub_of_add_le' h.2.2.1, Nat.le_sub_of_add_le' h.2.2.2⟩

private theorem hp_sub_le_maxAddr {hp0 hp1 cHp bHp maxAddr : Nat}
    (hHpB : hp0 + bHp ≤ maxAddr) (hHpHi : hp1 - hp0 ≤ cHp) (hcLe : cHp ≤ bHp) :
    hp1 + (bHp - cHp) ≤ maxAddr := by
  have h1 : hp1 ≤ hp0 + cHp := Nat.add_comm cHp hp0 ▸ Nat.le_add_of_sub_le hHpHi
  exact Nat.le_trans (Nat.add_le_add_right h1 _)
    (by rw [Nat.add_assoc, Nat.add_sub_of_le hcLe]; exact hHpB)

private theorem le_add_of_sub_le_left {a b c : Nat} (h : a - b ≤ c) : a ≤ b + c :=
  Nat.add_comm c b ▸ Nat.le_add_of_sub_le h

private theorem rtMaxRegs_pos : 1 ≤ rtMaxRegs := by decide

private theorem rtMaxRegs_le_add {a : Nat} : a + 1 ≤ a + rtMaxRegs :=
  Nat.add_le_add_left rtMaxRegs_pos a

private theorem foldl_max_ge_init {α : Type} (f : α → Nat) (l : List α) (init : Nat) :
    init ≤ l.foldl (fun acc x => max acc (f x)) init := by
  induction l generalizing init with
  | nil => exact Nat.le_refl _
  | cons x xs ih =>
      simp only [List.foldl_cons]
      exact Nat.le_trans (Nat.le_max_left _ _) (ih _)

private theorem foldl_max_ge_mem {α : Type} (f : α → Nat) (l : List α) (init : Nat)
    {x : α} (hx : x ∈ l) :
    f x ≤ l.foldl (fun acc y => max acc (f y)) init := by
  induction l generalizing init with
  | nil => cases hx
  | cons y ys ih =>
      simp only [List.foldl_cons]
      rcases List.mem_cons.mp hx with rfl | hmem
      · exact Nat.le_trans (Nat.le_max_right _ _) (foldl_max_ge_init f ys _)
      · exact ih _ hmem

private theorem foldl_add_eq_sum {α : Type} (f : α → Nat) (l : List α) (init : Nat) :
    l.foldl (fun acc x => acc + f x) init = init + (l.map f).sum := by
  induction l generalizing init with
  | nil => simp
  | cons x xs ih =>
      simp only [List.foldl_cons, List.map_cons, List.sum_cons, ih, Nat.add_assoc]

private theorem compileCallArgs_length (frameOff start : Nat) (args : List FVar) :
    (compileCallArgs frameOff start args).length = args.length := by
  induction args generalizing start with
  | nil => rfl
  | cons a rest ih => simp [compileCallArgs, ih]

private theorem compileCallArgs_straight (frameOff start : Nat) (args : List FVar) :
    ∀ ins ∈ compileCallArgs frameOff start args, isStraightInstr ins := by
  induction args generalizing start with
  | nil => intro _ h; cases h
  | cons a rest ih =>
      intro ins h
      rcases List.mem_cons.mp h with rfl | hmem
      · trivial
      · exact ih _ ins hmem

private theorem initUnitLocals_straight (arity nLocals lo : Nat) :
    ∀ ins ∈ initUnitLocals arity nLocals lo, isStraightInstr ins := by
  intro ins h
  simp only [initUnitLocals, List.mem_map] at h
  rcases h with ⟨_, _, rfl⟩
  trivial

private theorem initUnitLocals_length (arity nLocals lo : Nat) :
    (initUnitLocals arity nLocals lo).length = nLocals - arity := by
  simp [initUnitLocals]

private def isNotCtrlStmt : FStmt → Prop
  | .skip | .seq _ _ | .ifTrue _ _ _ | .whileTrue _ _ | .call _ _ _ | .randBytes _ _
  | .oracle _ _ _ _ _ _ => False
  | _ => True

private theorem isPureAtom_of_wf {arities : Array Nat} {w nLocals : Nat} {s : FStmt}
    (hWF : s.wf arities w nLocals) (hNotCtrl : isNotCtrlStmt s) :
    isPureAtom w nLocals s := by
  rcases hWF with ⟨hMax, hMeta⟩
  cases s with
  | skip | seq _ _ | ifTrue _ _ _ | whileTrue _ _ | call _ _ _ | randBytes _ _
  | oracle _ _ _ _ _ _ => exact False.elim hNotCtrl
  | mkTuple d args =>
      simp only [FStmt.maxVar] at hMax
      exact ⟨le_of_max_left hMax,
             (Syntax.listVarBound_le_iff args nLocals).mp (le_of_max_right hMax),
             hMeta⟩
  | setField d src idx val =>
      simp only [FStmt.maxVar] at hMax
      exact ⟨max2_lt_1 hMax, max3_lt_2 hMax, max3_lt_3 hMax, hMeta⟩
  | constZeroBytes d lv | bytesLen d lv | bytesOfByte d lv | mov d lv | boolNot d lv
  | getTag d lv | getPay d lv | isNil d lv | head d lv | tail d lv =>
      simp only [FStmt.maxVar] at hMax
      exact ⟨max2_lt_1 hMax, max2_lt_2 hMax⟩
  | constBytesLit d bs | constNat d bs =>
      simp only [FStmt.maxVar] at hMax
      exact ⟨hMax, hMeta⟩
  | constUnit d | constBool d _ | mkNil d =>
      simp only [FStmt.maxVar] at hMax
      exact hMax
  | getField d src idx | mkTag d idx src =>
      simp only [FStmt.maxVar] at hMax
      exact ⟨max2_lt_1 hMax, max2_lt_2 hMax, hMeta⟩
  | natOp d _ a b | mkCons d a b | bytesEq d a b | bytesLt d a b | bytesConcat d a b
  | bytesXor d a b | bytesAt d a b =>
      simp only [FStmt.maxVar] at hMax
      exact ⟨max2_lt_1 hMax, max3_lt_2 hMax, max3_lt_3 hMax⟩
  | bytesSlice d src off len =>
      simp only [FStmt.maxVar] at hMax
      exact ⟨max2_lt_1 hMax, max3_lt_2 hMax, max4_lt_3 hMax, max4_lt_4 hMax⟩

public section

theorem funProgLoaded_compileFProg (w lo : Nat) (p : FProg) :
    FunProgLoaded w lo p (wireRTIdsAt (Array.size p)) (compileFProg w lo p) := by
  have hMapSz : (p.map (compileFFunc (wireRTIdsAt (Array.size p)) w lo)).size = Array.size p := by
    simp
  have hRTAt : ∀ k < 9, (compileFProg w lo p)[Array.size p + k]? = (wireRTFuncs w)[k]? := by
    intro k hk
    simp only [compileFProg, Array.getElem?_append, hMapSz]
    rw [ite_eq_right (Nat.not_lt.mpr (Nat.le_add_right _ _))]
    simp
  constructor
  · intro i hi
    simp only [compileFProg, Array.getElem?_append, hMapSz]
    rw [ite_eq_left hi]
    simp [Array.getElem?_eq_getElem hi]
  · refine ⟨hRTAt 0 (by decide), hRTAt 1 (by decide), hRTAt 2 (by decide),
      hRTAt 3 (by decide), hRTAt 4 (by decide), hRTAt 5 (by decide),
      hRTAt 6 (by decide), hRTAt 7 (by decide), hRTAt 8 (by decide)⟩

theorem funProgLoaded_append {w lo : Nat} {p : FProg} {rt : WireRTIds} {prog extra : VMProg}
    (h : FunProgLoaded w lo p rt prog) :
    FunProgLoaded w lo p rt (prog ++ extra) := by
  have hApp : ∀ {idx : Nat} {fn : VMFunc}, prog[idx]? = some fn → (prog ++ extra)[idx]? = some fn := by
    intro idx fn hget
    have hlt : idx < prog.size := by
      by_contra hge
      have hnone : prog[idx]? = none := Array.getElem?_eq_none (Nat.le_of_not_lt hge)
      rw [hnone] at hget; cases hget
    rw [Array.getElem?_append_left hlt]
    exact hget
  refine ⟨fun i hi => hApp (h.hFn i hi),
    ⟨hApp h.hRT.allocZeroBuf, hApp h.hRT.writeBit, hApp h.hRT.readBit,
     hApp h.hRT.encNat, hApp h.hRT.decNat, hApp h.hRT.encFixedBits,
     hApp h.hRT.decFixedBits, hApp h.hRT.encBytes, hApp h.hRT.decBytes⟩⟩

theorem compileFProg_size (w lo : Nat) (p : FProg) :
    (compileFProg w lo p).size = Array.size p + 9 := by
  simp [compileFProg, wireRTFuncs]

theorem wireRTIdsAt_fitsW {w base : Nat} (h : Fits w (base + 9)) :
    (wireRTIdsAt base).fitsW w := by
  have hAt : ∀ k ≤ 9, Fits w (base + k) := fun k hk =>
    CompileOps.fits_of_le (Nat.add_le_add_left hk base) h
  exact ⟨hAt 0 (by decide), hAt 1 (by decide), hAt 2 (by decide),
    hAt 3 (by decide), hAt 4 (by decide), hAt 5 (by decide),
    hAt 6 (by decide), hAt 7 (by decide), hAt 8 (by decide)⟩

theorem le_progMaxLocals {p : FProg} {i : Nat} (hi : i < Array.size p) :
    p[i].nLocals ≤ progMaxLocals p := by
  unfold progMaxLocals
  rw [← Array.foldl_toList]
  exact foldl_max_ge_mem FFunc.nLocals p.toList 0 (Array.mem_toList_iff.mpr (Array.getElem_mem hi))

theorem le_progMaxOwnRegs {p : FProg} {i : Nat} (hi : i < Array.size p) :
    funcOwnRegs p[i] ≤ progMaxOwnRegs p := by
  unfold progMaxOwnRegs
  rw [← Array.foldl_toList]
  exact foldl_max_ge_mem funcOwnRegs p.toList 0 (Array.mem_toList_iff.mpr (Array.getElem_mem hi))

theorem progMaxLocals_add_le_ownRegs (p : FProg) :
    ∀ {i : Nat} (hi : i < Array.size p), p[i].nLocals + 8 ≤ progMaxOwnRegs p := by
  intro i hi
  have h1 := le_progMaxOwnRegs hi
  unfold funcOwnRegs at h1
  exact add_le_left h1

theorem stmtCodeLen_compileCall (nLocals dst fnId : Nat) (args : List FVar) :
    stmtCodeLen (compileCall nLocals dst fnId args) = args.length + 2 := by
  unfold compileCall
  simp only [stmtCodeLen, CompileOps.stmtCodeLen_straightStmt _ (compileCallArgs_straight _ _ _),
    compileCallArgs_length]

theorem stmtCodeLen_compileOracle_le (rt : WireRTIds) (w nLocals dst : Nat)
    (qS aS : WireSchema) (qVar qCapVar aCapVar : FVar) :
    stmtCodeLen (compileOracle rt w nLocals dst qS aS qVar qCapVar aCapVar) ≤
      17 + 25 * qS.size + 50 * aS.size := by
  unfold compileOracle
  have h1 : ∀ ins ∈ [VMInstr.load (nLocals + 5) qCapVar 1, VMInstr.const (nLocals + 6) (w - 1),
      VMInstr.bin .add (nLocals + 5) (nLocals + 5) (nLocals + 6), VMInstr.const (nLocals + 6) w,
      VMInstr.bin .div (nLocals + 2) (nLocals + 5) (nLocals + 6),
      VMInstr.mov (nLocals + 8) (nLocals + 2)], isStraightInstr ins := by
    intro ins h; simp only [List.mem_cons, List.not_mem_nil, or_false] at h
    rcases h with rfl | rfl | rfl | rfl | rfl | rfl <;> trivial
  have h2 : ∀ ins ∈ [VMInstr.mov (nLocals + 0) (nLocals + 8), VMInstr.const (nLocals + 1) 0],
      isStraightInstr ins := by
    intro ins h; simp only [List.mem_cons, List.not_mem_nil, or_false] at h
    rcases h with rfl | rfl <;> trivial
  have h3 : ∀ ins ∈ [VMInstr.load (nLocals + 5) aCapVar 1, VMInstr.const (nLocals + 6) (w - 1),
      VMInstr.bin .add (nLocals + 5) (nLocals + 5) (nLocals + 6), VMInstr.const (nLocals + 6) w,
      VMInstr.bin .div (nLocals + 5) (nLocals + 5) (nLocals + 6),
      VMInstr.alloc (nLocals + 3) (nLocals + 5)], isStraightInstr ins := by
    intro ins h; simp only [List.mem_cons, List.not_mem_nil, or_false] at h
    rcases h with rfl | rfl | rfl | rfl | rfl | rfl <;> trivial
  simp only [stmtCodeLen, CompileOps.stmtCodeLen_straightStmt _ h1,
    CompileOps.stmtCodeLen_straightStmt _ h2, CompileOps.stmtCodeLen_straightStmt _ h3,
    List.length_cons, List.length_nil]
  have hEnc := WireCodecRT.stmtCodeLen_compileEncSchema_le rt qS qVar (nLocals + 0) (nLocals + 1) (nLocals + 8)
  have hDec := WireCodecRT.stmtCodeLen_compileDecSchema_le rt aS (nLocals + 3) (nLocals + 1)
    (nLocals + 2) (nLocals + 4) dst (nLocals + 8)
  have hTail : 6 + (1 + (1 + stmtCodeLen (compileDecSchema rt aS (nLocals + 3) (nLocals + 1)
      (nLocals + 2) (nLocals + 4) dst (nLocals + 8)))) ≤ 8 + 50 * aS.size := by
    simpa only [← Nat.add_assoc] using Nat.add_le_add_left hDec 8
  have hMid : stmtCodeLen (compileEncSchema rt qS qVar (nLocals + 0) (nLocals + 1) (nLocals + 8)) +
      (6 + (1 + (1 + stmtCodeLen (compileDecSchema rt aS (nLocals + 3) (nLocals + 1)
        (nLocals + 2) (nLocals + 4) dst (nLocals + 8))))) ≤ 8 + 25 * qS.size + 50 * aS.size := by
    have hSum := Nat.add_le_add hEnc hTail
    rw [← Nat.add_assoc (25 * qS.size), Nat.add_comm (25 * qS.size) 8] at hSum
    exact hSum
  simpa only [← Nat.add_assoc] using Nat.add_le_add_left hMid 9

theorem stmtCodeLen_compileFStmt_le (rt : WireRTIds) (w nLocals : Nat) (s : FStmt) :
    stmtCodeLen (compileFStmt rt w nLocals s) ≤ 50 * s.size := by
  induction s with
  | skip => simp [compileFStmt, stmtCodeLen, FStmt.size]
  | seq s1 s2 ih1 ih2 =>
      simp only [compileFStmt, stmtCodeLen, FStmt.size]
      exact Nat.le_trans (Nat.add_le_add ih1 ih2)
        (by rw [← Nat.mul_add]; exact Nat.mul_le_mul_left 50 (by rw [Nat.add_assoc]; exact Nat.le_add_left _ 1))
  | ifTrue cond sT sE ihT ihE =>
      simp only [compileFStmt, CompileOps.stmtCodeLen_compileIfTrue, FStmt.size]
      have h1 : stmtCodeLen (compileFStmt rt w nLocals sE) +
          stmtCodeLen (compileFStmt rt w nLocals sT) + 4 ≤
          50 * sE.size + 50 * sT.size + 50 :=
        Nat.add_le_add (Nat.add_le_add ihE ihT) (by decide)
      refine Nat.le_trans h1 ?_
      rw [Nat.mul_add, Nat.mul_add, Nat.mul_one, Nat.add_comm _ 50, Nat.add_comm (50 * sE.size),
        ← Nat.add_assoc]
  | whileTrue cond body ih =>
      simp only [compileFStmt, CompileOps.stmtCodeLen_compileWhileTrue, FStmt.size]
      refine Nat.le_trans (Nat.add_le_add ih (by decide : 6 ≤ 50)) ?_
      rw [Nat.mul_add, Nat.mul_one, Nat.add_comm]
  | call dst fnId args =>
      simp only [compileFStmt, stmtCodeLen_compileCall, FStmt.size]
      refine Nat.le_trans (Nat.add_le_add (Nat.le_mul_of_pos_left _ (by decide : 0 < 50)) (by decide : 2 ≤ 50)) ?_
      rw [Nat.mul_add, Nat.mul_one, Nat.add_comm]
  | randBytes dst nBytes =>
      simp only [compileFStmt, CompileBytes.stmtCodeLen_compileRandBytes, FStmt.size]
      decide
  | oracle dst qS aS qVar qCapVar aCapVar =>
      have h := stmtCodeLen_compileOracle_le rt w nLocals dst qS aS qVar qCapVar aCapVar
      simp only [compileFStmt, FStmt.size]
      refine Nat.le_trans h ?_
      rw [Nat.mul_add, Nat.mul_add, Nat.mul_one]
      exact Nat.add_le_add (Nat.add_le_add (by decide) (Nat.mul_le_mul_right _ (by decide))) (Nat.le_refl _)
  | mkTuple _ args =>
      dsimp only [compileFStmt]
      refine Nat.le_trans (CompileBytes.stmtCodeLen_compilePureAtom nLocals _) ?_
      simp only [FStmt.size]
      rw [Nat.mul_add, Nat.mul_one]
      exact Nat.add_le_add (by decide) (Nat.mul_le_mul_right _ (by decide))
  | constBytesLit _ bs =>
      dsimp only [compileFStmt]
      refine Nat.le_trans (CompileBytes.stmtCodeLen_compilePureAtom nLocals _) ?_
      simp only [FStmt.size]
      rw [Nat.mul_add, Nat.mul_one]
      exact Nat.add_le_add (by decide) (Nat.mul_le_mul_right _ (by decide))
  | mov _ _ | constUnit _ | constBool _ _ | constNat _ _ | constZeroBytes _ _
  | natOp _ _ _ _ | boolNot _ _
  | getField _ _ _ | setField _ _ _ _ | mkTag _ _ _ | getTag _ _ | getPay _ _
  | mkNil _ | mkCons _ _ _ | isNil _ _ | head _ _ | tail _ _
  | bytesLen _ _ | bytesEq _ _ _ | bytesLt _ _ _ | bytesConcat _ _ _
  | bytesSlice _ _ _ _ | bytesXor _ _ _ | bytesAt _ _ _ | bytesOfByte _ _ =>
      dsimp only [compileFStmt]
      refine Nat.le_trans (CompileBytes.stmtCodeLen_compilePureAtom nLocals _) ?_
      simp only [FStmt.size]; decide

theorem compileFFunc_size_le (rt : WireRTIds) (w lo : Nat) (f : FFunc) :
    (compileFFunc rt w lo f).size ≤ f.nLocals + 50 * f.body.size + 1 := by
  unfold compileFFunc compileFFuncBody compileFunc
  simp only [List.size_toArray, List.length_append, Stmt.compileStmt_length,
    List.length_cons, List.length_nil, stmtCodeLen,
    CompileOps.stmtCodeLen_straightStmt _ (initUnitLocals_straight _ _ _),
    initUnitLocals_length]
  have hB := stmtCodeLen_compileFStmt_le rt w f.nLocals f.body
  exact Nat.add_le_add_right (Nat.add_le_add (Nat.sub_le f.nLocals f.arity) hB) 1

theorem totalInstrs_wireRTFuncs_le (w : Nat) :
    totalInstrs (wireRTFuncs w) ≤ 317 := by
  rcases WireCodecRT.stmtCodeLen_rtBodies w with ⟨h0, h1, h2, h5, h6, h3, h4, h7, h8⟩
  unfold totalInstrs wireRTFuncs compileFunc
  simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil,
    List.size_toArray, List.length_append, Stmt.compileStmt_length,
    List.length_cons, List.length_nil]
  exact Nat.add_le_add (Nat.add_le_add_right h0 1)
    (Nat.add_le_add (Nat.add_le_add_right h1 1)
    (Nat.add_le_add (Nat.add_le_add_right h2 1)
    (Nat.add_le_add (Nat.add_le_add_right h3 1)
    (Nat.add_le_add (Nat.add_le_add_right h4 1)
    (Nat.add_le_add (Nat.add_le_add_right h5 1)
    (Nat.add_le_add (Nat.add_le_add_right h6 1)
    (Nat.add_le_add (Nat.add_le_add_right h7 1)
    (Nat.add_le_add (Nat.add_le_add_right h8 1) (Nat.le_refl 0)))))))))

theorem totalInstrs_compileFProg_le (w lo : Nat) (p : FProg) :
    totalInstrs (compileFProg w lo p) ≤ 50 * FProg.size p + progSumLocals p + Array.size p + 317 := by
  unfold compileFProg totalInstrs
  rw [Array.toList_append, List.map_append, List.sum_append]
  have hRT : (List.map Array.size (wireRTFuncs w).toList).sum ≤ 317 := totalInstrs_wireRTFuncs_le w
  have hUser : (List.map Array.size (p.map (compileFFunc (wireRTIdsAt (Array.size p)) w lo)).toList).sum ≤
      50 * FProg.size p + progSumLocals p + Array.size p := by
    rw [Array.toList_map, List.map_map]
    have hSz : FProg.size p = (p.toList.map (fun f => f.body.size)).sum := by
      unfold FProg.size
      rw [← Array.foldl_toList, foldl_add_eq_sum, Nat.zero_add]
    have hLoc : progSumLocals p = (p.toList.map FFunc.nLocals).sum := by
      unfold progSumLocals
      rw [← Array.foldl_toList, foldl_add_eq_sum, Nat.zero_add]
    rw [hSz, hLoc, ← Array.length_toList]
    have hGen : ∀ (l : List FFunc),
        (l.map (Array.size ∘ compileFFunc (wireRTIdsAt (Array.size p)) w lo)).sum ≤
          50 * (l.map (fun f => f.body.size)).sum + (l.map FFunc.nLocals).sum + l.length := by
      intro l
      induction l with
      | nil => simp
      | cons f fs ih =>
          simp only [List.map_cons, List.sum_cons, List.length_cons, Function.comp_apply]
          have hf := compileFFunc_size_le (wireRTIdsAt (Array.size p)) w lo f
          refine Nat.le_trans (Nat.add_le_add hf ih) ?_
          rw [Nat.mul_add, Nat.add_comm f.nLocals (50 * f.body.size)]
          have hRe : (50 * f.body.size + f.nLocals + 1) +
              (50 * (fs.map (fun f => f.body.size)).sum + (fs.map FFunc.nLocals).sum + fs.length) =
              50 * f.body.size + 50 * (fs.map (fun f => f.body.size)).sum +
              (f.nLocals + (fs.map FFunc.nLocals).sum) + (fs.length + 1) := by
            simp only [Nat.add_assoc]
            rw [Nat.add_left_comm 1 (50 * (fs.map (fun f => f.body.size)).sum),
              Nat.add_left_comm f.nLocals (50 * (fs.map (fun f => f.body.size)).sum),
              Nat.add_left_comm 1 (fs.map FFunc.nLocals).sum, Nat.add_comm 1 fs.length]
          exact Nat.le_of_eq hRe
    exact hGen p.toList
  exact Nat.add_le_add hUser hRT

/-! ### `StmtFitsW` and `progFitsW` for Compiled Programs -/

theorem stmtFitsW_compileCall {w basePC nLocals dst fnId : Nat} {args : List FVar}
    (hw : 64 ≤ w) (hd : dst < nLocals) (hArgs : ∀ a ∈ args, a < nLocals)
    (hFnFit : Fits w fnId) (hFrame : nLocals + 8 + args.length < 2 ^ 32) :
    CompileOps.StmtFitsW w basePC (compileCall nLocals dst fnId args) := by
  unfold compileCall
  rw [CompileOps.stmtFitsW_seq_iff, CompileOps.stmtFitsW_seq_iff]
  have hN8 : nLocals + 8 < 2 ^ 32 := lt_of_add_lt_left hFrame
  refine ⟨?_, ?_, ?_⟩
  · apply CompileOps.stmtFitsW_straightStmt (compileCallArgs_straight _ _ _)
    have hFitArgs : ∀ (start : Nat) (xs : List FVar),
        (∀ a ∈ xs, a < nLocals) → nLocals + 8 + start + xs.length < 2 ^ 32 →
        ∀ ins ∈ compileCallArgs (nLocals + 8) start xs, instrFitsW w ins := by
      intro start xs
      induction xs generalizing start with
      | nil => intro _ _ _ h; cases h
      | cons a rest ih =>
          intro ha hlen ins hmem
          simp only [List.length_cons] at hlen
          rcases List.mem_cons.mp hmem with rfl | hrest
          · have ha0 : (a : Nat) < nLocals := ha a (List.mem_cons_self ..)
            refine ⟨CompileOps.fits_of_lt_pow32 hw (lt_of_add_lt_left hlen),
              CompileOps.fits_of_lt_pow32 hw (Nat.lt_trans ha0 (lt_of_add_lt_left hN8))⟩
          · exact ih (start + 1) (fun b hb => ha b (List.mem_cons_of_mem _ hb))
              (by
                rw [← Nat.add_assoc (nLocals + 8) start 1, Nat.add_assoc (nLocals + 8 + start) 1,
                  Nat.add_comm 1 rest.length]
                exact hlen) ins hrest
    exact hFitArgs 0 args hArgs hFrame
  · intro ins hmem
    simp only [compileStmt, List.mem_singleton] at hmem
    subst hmem
    exact ⟨hFnFit, CompileOps.fits_of_lt_pow32 hw hN8⟩
  · intro ins hmem
    simp only [compileStmt, List.mem_singleton] at hmem
    subst hmem
    exact ⟨CompileOps.fits_of_lt_pow32 hw (Nat.lt_trans hd (lt_of_add_lt_left hN8)),
      CompileOps.fits_of_lt_pow32 hw hN8⟩

theorem stmtFitsW_compileOracle {w basePC nLocals dst : Nat} {rt : WireRTIds}
    {qS aS : WireSchema} {qVar qCapVar aCapVar : FVar}
    (hw : 64 ≤ w) (hRT : rt.fitsW w) (hWFit : Fits w w)
    (hd : dst < nLocals) (hq : qVar < nLocals) (hqc : qCapVar < nLocals) (hac : aCapVar < nLocals)
    (hqS : qS.fitsW w) (haS : aS.fitsW w)
    (hRegs : nLocals + 8 + max (encScratchRegs qS) (decScratchRegs aS) + rtMaxRegs < 2 ^ 32)
    (hPC : Fits w (basePC + stmtCodeLen (compileOracle rt w nLocals dst qS aS qVar qCapVar aCapVar))) :
    CompileOps.StmtFitsW w basePC (compileOracle rt w nLocals dst qS aS qVar qCapVar aCapVar) := by
  have hF32 : ∀ x, x < 2 ^ 32 → Fits w x := fun _ hx => CompileOps.fits_of_lt_pow32 hw hx
  have hN8 : nLocals + 8 < 2 ^ 32 := lt_of_add_lt_left (lt_of_add_lt_left hRegs)
  have hOff32 : ∀ k ≤ 8, nLocals + k < 2 ^ 32 := fun k hk =>
    Nat.lt_of_le_of_lt (Nat.add_le_add_left hk nLocals) hN8
  have hOff : ∀ k ≤ 8, Fits w (nLocals + k) := fun k hk => hF32 _ (hOff32 k hk)
  have hVar : ∀ v < nLocals, Fits w v := fun _ hv =>
    hF32 _ (Nat.lt_trans hv (lt_of_add_lt_left hN8))
  have hCst : ∀ k ≤ 255, Fits w k := fun _ hk => hF32 _ (lt_pow32_of_le_255 hk)
  have hEncRegs : nLocals + 8 + encScratchRegs qS + rtMaxRegs < 2 ^ 32 :=
    Nat.lt_of_le_of_lt (Nat.add_le_add_right (add_max_left_le (Nat.le_refl _)) rtMaxRegs) hRegs
  have hDecRegs : nLocals + 8 + decScratchRegs aS + rtMaxRegs < 2 ^ 32 :=
    Nat.lt_of_le_of_lt (Nat.add_le_add_right (add_max_right_le (Nat.le_refl _)) rtMaxRegs) hRegs
  unfold compileOracle at hPC ⊢
  simp only [CompileOps.stmtFitsW_seq_iff]
  have hS1 : ∀ ins ∈ [VMInstr.load (nLocals + 5) qCapVar 1, VMInstr.const (nLocals + 6) (w - 1),
      VMInstr.bin .add (nLocals + 5) (nLocals + 5) (nLocals + 6), VMInstr.const (nLocals + 6) w,
      VMInstr.bin .div (nLocals + 2) (nLocals + 5) (nLocals + 6),
      VMInstr.mov (nLocals + 8) (nLocals + 2)], isStraightInstr ins := by
    intro ins h; simp only [List.mem_cons, List.not_mem_nil, or_false] at h
    rcases h with rfl | rfl | rfl | rfl | rfl | rfl <;> trivial
  have hS2 : ∀ ins ∈ [VMInstr.mov (nLocals + 0) (nLocals + 8), VMInstr.const (nLocals + 1) 0],
      isStraightInstr ins := by
    intro ins h; simp only [List.mem_cons, List.not_mem_nil, or_false] at h
    rcases h with rfl | rfl <;> trivial
  have hS3 : ∀ ins ∈ [VMInstr.load (nLocals + 5) aCapVar 1, VMInstr.const (nLocals + 6) (w - 1),
      VMInstr.bin .add (nLocals + 5) (nLocals + 5) (nLocals + 6), VMInstr.const (nLocals + 6) w,
      VMInstr.bin .div (nLocals + 5) (nLocals + 5) (nLocals + 6),
      VMInstr.alloc (nLocals + 3) (nLocals + 5)], isStraightInstr ins := by
    intro ins h; simp only [List.mem_cons, List.not_mem_nil, or_false] at h
    rcases h with rfl | rfl | rfl | rfl | rfl | rfl <;> trivial
  have hEncSF := WireCodecRT.stmtFitsW_compileEncSchema hw hRT qS
    (valReg := qVar) (bufReg := nLocals + 0) (posReg := nLocals + 1) (scratch := nLocals + 8)
    hqS (lt_add_const hq) (add_lt_add_const (by decide)) (add_lt_add_const (by decide)) hEncRegs
  have hDecSF := WireCodecRT.stmtFitsW_compileDecSchema hw hRT aS
    (bufReg := nLocals + 3) (posReg := nLocals + 1) (endReg := nLocals + 2)
    (okReg := nLocals + 4) (dstReg := dst) (scratch := nLocals + 8)
    haS (add_lt_add_const (by decide)) (add_lt_add_const (by decide)) (add_lt_add_const (by decide))
    (add_lt_add_const (by decide)) (lt_add_const hd) hDecRegs
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · apply CompileOps.stmtFitsW_straightStmt hS1
    intro ins h; simp only [List.mem_cons, List.not_mem_nil, or_false] at h
    rcases h with rfl | rfl | rfl | rfl | rfl | rfl
    · exact ⟨hOff 5 (by decide), hVar _ hqc, hCst 1 (by decide)⟩
    · exact ⟨hOff 6 (by decide), CompileOps.fits_of_le (Nat.sub_le w 1) hWFit⟩
    · exact ⟨hOff 5 (by decide), hOff 5 (by decide), hOff32 6 (by decide)⟩
    · exact ⟨hOff 6 (by decide), hWFit⟩
    · exact ⟨hOff 2 (by decide), hOff 5 (by decide), hOff32 6 (by decide)⟩
    · exact ⟨hOff 8 (by decide), hOff 2 (by decide)⟩
  · intro ins h; simp only [compileStmt, List.mem_singleton] at h; subst h
    exact ⟨hRT.1, hOff 8 (by decide)⟩
  · apply CompileOps.stmtFitsW_straightStmt hS2
    intro ins h; simp only [List.mem_cons, List.not_mem_nil, or_false] at h
    rcases h with rfl | rfl
    · exact ⟨hOff 0 (by decide), hOff 8 (by decide)⟩
    · exact ⟨hOff 1 (by decide), hCst 0 (by decide)⟩
  · intro ins hmem
    refine WireCodec.compileStmt_instrFitsW hEncSF (CompileOps.fits_of_le ?_ hPC) ins hmem
    simp only [stmtCodeLen, Nat.add_assoc]
    exact Nat.add_le_add_left (Nat.add_le_add_left (Nat.add_le_add_left
      (Nat.add_le_add_left (Nat.le_add_right _ _) _) _) _) _
  · apply CompileOps.stmtFitsW_straightStmt hS3
    intro ins h; simp only [List.mem_cons, List.not_mem_nil, or_false] at h
    rcases h with rfl | rfl | rfl | rfl | rfl | rfl
    · exact ⟨hOff 5 (by decide), hVar _ hac, hCst 1 (by decide)⟩
    · exact ⟨hOff 6 (by decide), CompileOps.fits_of_le (Nat.sub_le w 1) hWFit⟩
    · exact ⟨hOff 5 (by decide), hOff 5 (by decide), hOff32 6 (by decide)⟩
    · exact ⟨hOff 6 (by decide), hWFit⟩
    · exact ⟨hOff 5 (by decide), hOff 5 (by decide), hOff32 6 (by decide)⟩
    · exact ⟨hOff 3 (by decide), hOff 5 (by decide)⟩
  · intro ins h; simp only [compileStmt, List.mem_singleton] at h; subst h
    exact ⟨hOff 0 (by decide), hOff 1 (by decide), hOff32 3 (by decide), hOff32 2 (by decide)⟩
  · intro ins h; simp only [compileStmt, List.mem_singleton] at h; subst h
    exact ⟨hOff 1 (by decide), hCst 0 (by decide)⟩
  · intro ins hmem
    refine WireCodec.compileStmt_instrFitsW hDecSF ?_ ins hmem
    simp only [stmtCodeLen, Nat.add_assoc] at hPC ⊢
    exact hPC

theorem stmtFitsW_compileFStmt {w : Nat} {rt : WireRTIds} {arities : Array Nat}
    (hw : 64 ≤ w) (hRT : rt.fitsW w) (hWFit : Fits w w) (hArSize : Fits w arities.size) :
    ∀ {nLocals basePC : Nat} (s : FStmt),
      s.wf arities w nLocals →
      nLocals + 8 + stmtOracleRegs s < 2 ^ 32 →
      (∀ (_dst fnId : Nat) (args : List FVar),
        (∃ ar, arities[fnId]? = some ar ∧ args.length = ar) →
        nLocals + 8 + args.length < 2 ^ 32) →
      Fits w (basePC + stmtCodeLen (compileFStmt rt w nLocals s)) →
      CompileOps.StmtFitsW w basePC (compileFStmt rt w nLocals s) := by
  intro nLocals basePC s
  induction s generalizing basePC with
  | skip =>
      intro _ _ _ _
      exact CompileOps.stmtFitsW_skip w basePC
  | seq s1 s2 ih1 ih2 =>
      intro hwf hRegs hCallReg hPC
      rw [FStmt.wf_seq] at hwf
      simp only [compileFStmt, stmtCodeLen] at hPC ⊢
      rw [CompileOps.stmtFitsW_seq_iff]
      simp only [stmtOracleRegs] at hRegs
      refine ⟨ih1 hwf.1 (add_max_left_lt hRegs) hCallReg
          (CompileOps.fits_of_le (by rw [← Nat.add_assoc]; exact Nat.le_add_right _ _) hPC),
        ih2 hwf.2 (add_max_right_lt hRegs) hCallReg (by rw [Nat.add_assoc]; exact hPC)⟩
  | ifTrue cond sT sE ihT ihE =>
      intro hwf hRegs hCallReg hPC
      rw [FStmt.wf_ifTrue] at hwf
      have hcond : (cond : Nat) < nLocals := hwf.1
      simp only [compileFStmt] at hPC ⊢
      simp only [stmtOracleRegs] at hRegs
      have hN8 : nLocals + 8 < 2 ^ 32 := lt_of_add_lt_left hRegs
      have hOff : ∀ k ≤ 8, Fits w (nLocals + k) := fun k hk =>
        CompileOps.fits_of_lt_pow32 hw (Nat.lt_of_le_of_lt (Nat.add_le_add_left hk nLocals) hN8)
      have hCondF : Fits w cond :=
        CompileOps.fits_of_lt_pow32 hw (Nat.lt_trans hcond (lt_of_add_lt_left hN8))
      have hCst : ∀ k ≤ 255, Fits w k := fun _ hk =>
        CompileOps.fits_of_lt_pow32 hw (lt_pow32_of_le_255 hk)
      have hPC' := hPC
      rw [CompileOps.stmtCodeLen_compileIfTrue] at hPC'
      unfold compileIfTrue
      rw [CompileOps.stmtFitsW_seq_iff, CompileOps.stmtFitsW_seq_iff]
      refine ⟨?_, ?_, ?_⟩
      · intro ins h; simp only [compileStmt, List.mem_singleton] at h; subst h
        exact ⟨hOff 0 (by decide), hCondF, hCst 1 (by decide)⟩
      · intro ins h; simp only [compileStmt, List.mem_singleton] at h; subst h
        exact ⟨hOff 1 (by decide), hCst 1 (by decide)⟩
      · apply CompileOps.stmtFitsW_iteEq (hOff 0 (by decide)) (hOff 1 (by decide))
        · simp only [stmtCodeLen]
          refine CompileOps.fits_of_le ?_ hPC'
          rw [Nat.add_assoc basePC 1 1, Nat.add_assoc basePC 2,
            Nat.add_comm 2 (stmtCodeLen (compileFStmt rt w nLocals sE) + stmtCodeLen (compileFStmt rt w nLocals sT) + 2),
            Nat.add_assoc _ 2 2]
        · refine ihE hwf.2.2 (add_max_right_lt hRegs) hCallReg (CompileOps.fits_of_le ?_ hPC')
          simp only [stmtCodeLen]
          rw [Nat.add_assoc basePC 1 1, Nat.add_assoc basePC 2 1, Nat.add_assoc basePC 3,
            Nat.add_comm 3 (stmtCodeLen (compileFStmt rt w nLocals sE))]
          exact Nat.add_le_add_left
            (Nat.add_le_add (Nat.le_add_right _ _) (by decide : 3 ≤ 4)) basePC
        · refine ihT hwf.2.1 (add_max_left_lt hRegs) hCallReg (CompileOps.fits_of_le ?_ hPC')
          simp only [stmtCodeLen]
          rw [Nat.add_assoc basePC 2, Nat.add_assoc basePC _ 2, Nat.add_assoc basePC,
            Nat.add_comm 2 (stmtCodeLen (compileFStmt rt w nLocals sE)),
            Nat.add_assoc (stmtCodeLen (compileFStmt rt w nLocals sE)) 2 2,
            Nat.add_assoc (stmtCodeLen (compileFStmt rt w nLocals sE)) 4,
            Nat.add_comm 4 (stmtCodeLen (compileFStmt rt w nLocals sT)),
            ← Nat.add_assoc (stmtCodeLen (compileFStmt rt w nLocals sE))]
  | whileTrue cond body ihB =>
      intro hwf hRegs hCallReg hPC
      rw [FStmt.wf_whileTrue] at hwf
      have hcond : (cond : Nat) < nLocals := hwf.1
      simp only [compileFStmt] at hPC ⊢
      simp only [stmtOracleRegs] at hRegs
      have hN8 : nLocals + 8 < 2 ^ 32 := lt_of_add_lt_left hRegs
      have hOff : ∀ k ≤ 8, Fits w (nLocals + k) := fun k hk =>
        CompileOps.fits_of_lt_pow32 hw (Nat.lt_of_le_of_lt (Nat.add_le_add_left hk nLocals) hN8)
      have hCondF : Fits w cond :=
        CompileOps.fits_of_lt_pow32 hw (Nat.lt_trans hcond (lt_of_add_lt_left hN8))
      have hCst : ∀ k ≤ 255, Fits w k := fun _ hk =>
        CompileOps.fits_of_lt_pow32 hw (lt_pow32_of_le_255 hk)
      have hPC' := hPC
      rw [CompileOps.stmtCodeLen_compileWhileTrue] at hPC'
      unfold compileWhileTrue
      rw [CompileOps.stmtFitsW_seq_iff, CompileOps.stmtFitsW_seq_iff]
      refine ⟨?_, ?_, ?_⟩
      · intro ins h; simp only [compileStmt, List.mem_singleton] at h; subst h
        exact ⟨hOff 0 (by decide), hCondF, hCst 1 (by decide)⟩
      · intro ins h; simp only [compileStmt, List.mem_singleton] at h; subst h
        exact ⟨hOff 1 (by decide), hCst 0 (by decide)⟩
      · apply CompileOps.stmtFitsW_whileNeq (hOff 0 (by decide)) (hOff 1 (by decide))
        · simp only [stmtCodeLen]
          refine CompileOps.fits_of_le ?_ hPC'
          rw [Nat.add_assoc basePC 1 1, Nat.add_assoc basePC 2,
            Nat.add_assoc (stmtCodeLen (compileFStmt rt w nLocals body)) 1 1,
            Nat.add_assoc (stmtCodeLen (compileFStmt rt w nLocals body)) 2 2,
            Nat.add_comm 2 (stmtCodeLen (compileFStmt rt w nLocals body) + 4),
            Nat.add_assoc (stmtCodeLen (compileFStmt rt w nLocals body)) 4 2]
        · rw [CompileOps.stmtFitsW_seq_iff, CompileOps.stmtFitsW_seq_iff]
          refine ⟨ihB hwf.2 hRegs hCallReg (CompileOps.fits_of_le ?_ hPC'), ?_, ?_⟩
          · simp only [stmtCodeLen]
            rw [Nat.add_assoc basePC 1 1, Nat.add_assoc basePC 2 1, Nat.add_assoc basePC 3,
              Nat.add_comm 3 (stmtCodeLen (compileFStmt rt w nLocals body))]
            exact Nat.add_le_add_left (Nat.add_le_add_left (by decide : 3 ≤ 6) _) basePC
          · intro ins h; simp only [compileStmt, List.mem_singleton] at h; subst h
            exact ⟨hOff 0 (by decide), hCondF, hCst 1 (by decide)⟩
          · intro ins h; simp only [compileStmt, List.mem_singleton] at h; subst h
            exact ⟨hOff 1 (by decide), hCst 0 (by decide)⟩
  | call dst fnId args =>
      intro hwf hRegs hCallReg _
      rcases hwf with ⟨hMax, hMeta⟩
      simp only [FStmt.maxVar] at hMax
      have hd : (dst : Nat) < nLocals := Nat.lt_of_lt_of_le (Nat.lt_succ_self _)
        (Nat.le_trans (Nat.le_max_left _ _) hMax)
      have hArgs : ∀ a ∈ args, a < nLocals :=
        (Syntax.listVarBound_le_iff args nLocals).mp (Nat.le_trans (Nat.le_max_right _ _) hMax)
      rcases hMeta with ⟨ar, har, hlen⟩
      have hFnLt : fnId < arities.size := by
        by_contra hge
        have hnone : arities[fnId]? = none := Array.getElem?_eq_none (Nat.le_of_not_lt hge)
        rw [hnone] at har; cases har
      have hFnFit : Fits w fnId := CompileOps.fits_of_le (Nat.le_of_lt hFnLt) hArSize
      exact stmtFitsW_compileCall hw hd hArgs hFnFit (hCallReg dst fnId args ⟨ar, har, hlen⟩)
  | randBytes dst nBytes =>
      intro hwf hRegs _ hPC
      rcases hwf with ⟨hMax, hMeta⟩
      simp only [FStmt.maxVar] at hMax
      simp only [compileFStmt, CompileBytes.stmtCodeLen_compileRandBytes] at hPC ⊢
      exact (CompileBytes.funTriple_randBytes (W := unifSpec) (prog := #[]) (fnId := 0)
        (basePC := basePC) (lo := 0) (maxAddr := 0) (maxCallDepth := 0) (maxAnsWords := 0)
        (stepMult := 14) hw (le_refl 14) (lt_of_add_lt_left hRegs) hMax hMeta hPC).fitsW
  | oracle dst qS aS qVar qCapVar aCapVar =>
      intro hwf hRegs _ hPC
      rcases hwf with ⟨hMax, hqS, haS⟩
      simp only [FStmt.maxVar] at hMax
      simp only [stmtOracleRegs] at hRegs
      exact stmtFitsW_compileOracle hw hRT hWFit
        (max2_lt_1 hMax) (max3_lt_2 hMax) (max4_lt_3 hMax) (max4_lt_4 hMax) hqS haS hRegs hPC
  | mov _ _ | constUnit _ | constBool _ _ | constNat _ _ | constZeroBytes _ _
  | constBytesLit _ _ | natOp _ _ _ _ | boolNot _ _ | mkTuple _ _
  | getField _ _ _ | setField _ _ _ _ | mkTag _ _ _ | getTag _ _ | getPay _ _
  | mkNil _ | mkCons _ _ _ | isNil _ _ | head _ _ | tail _ _
  | bytesLen _ _ | bytesEq _ _ _ | bytesLt _ _ _ | bytesConcat _ _ _
  | bytesSlice _ _ _ _ | bytesXor _ _ _ | bytesAt _ _ _ | bytesOfByte _ _ =>
      intro hwf hRegs _ hPC
      dsimp only [compileFStmt] at hPC ⊢
      exact (CompileBytes.funTriple_pureAtom (W := unifSpec) (prog := #[]) (fnId := 0)
        (basePC := basePC) (lo := 0) (maxAddr := 0) (maxCallDepth := 0) (maxAnsWords := 0)
        (stepMult := 24) hw (le_refl 24) (lt_of_add_lt_left hRegs)
        (isPureAtom_of_wf hwf trivial) hPC).fitsW

theorem progFitsW_compileFProg {w lo : Nat} {p : FProg}
    (hw : 64 ≤ w) (hWFit : Fits w w) (hLoFit : Fits w lo)
    (hWF : p.wf w) (hSize : Fits w (Array.size p + 9))
    (hRegs : progMaxOwnRegs p + progMaxLocals p < 2 ^ 32)
    (hCodeFit : ∀ i (hi : i < Array.size p), Fits w (p[i].nLocals + 50 * p[i].body.size + 1)) :
    progFitsW w (compileFProg w lo p) := by
  intro fnId pc hFn hPC
  have hSizeEq := compileFProg_size w lo p
  by_cases hlt : fnId < Array.size p
  · have hGet : (compileFProg w lo p)[fnId] =
        compileFFunc (wireRTIdsAt (Array.size p)) w lo p[fnId] := by
      simp [compileFProg, hlt]
    have hFnWF := hWF.2 fnId hlt
    rcases hFnWF with ⟨_, hArLe, _, hBodyWF⟩
    have hOwn : funcOwnRegs p[fnId] ≤ progMaxOwnRegs p := le_progMaxOwnRegs hlt
    have hLoc : p[fnId].nLocals ≤ progMaxLocals p := le_progMaxLocals hlt
    have hOwnLt : funcOwnRegs p[fnId] < 2 ^ 32 :=
      Nat.lt_of_le_of_lt hOwn (lt_of_add_lt_left hRegs)
    have hFitBody : CompileOps.StmtFitsW w 0
        (compileFFuncBody (wireRTIdsAt (Array.size p)) w lo p[fnId]) := by
      unfold compileFFuncBody
      rw [CompileOps.stmtFitsW_seq_iff]
      refine ⟨?_, ?_⟩
      · apply CompileOps.stmtFitsW_straightStmt (initUnitLocals_straight _ _ _)
        intro ins hmem
        simp only [initUnitLocals, List.mem_map, List.mem_range] at hmem
        rcases hmem with ⟨j, hj, rfl⟩
        have hjLt : p[fnId].arity + j < p[fnId].nLocals := by
          have := Nat.add_lt_add_left hj p[fnId].arity
          rwa [Nat.add_sub_of_le hArLe] at this
        exact ⟨CompileOps.fits_of_lt_pow32 hw
          (Nat.lt_trans hjLt (lt_of_add_lt_left (lt_of_add_lt_left hOwnLt))), hLoFit⟩
      · apply stmtFitsW_compileFStmt hw (wireRTIdsAt_fitsW hSize) hWFit
          (by simpa using hWF.1) p[fnId].body hBodyWF hOwnLt
        · intro _ fid args ⟨ar, har, hlen⟩
          have hltF : fid < Array.size p := by
            by_contra hge
            have hnone : (p.map FFunc.arity)[fid]? = none :=
              Array.getElem?_eq_none (by rw [Array.size_map]; exact Nat.le_of_not_lt hge)
            rw [hnone] at har; cases har
          have hArEq : ar = p[fid].arity := by
            simp only [Array.getElem?_map, Array.getElem?_eq_getElem hltF, Option.map_some,
              Option.some.injEq] at har
            exact har.symm
          have hFidLoc := le_progMaxLocals hltF
          have hFidAr := (hWF.2 fid hltF).2.1
          have hN8Le : p[fnId].nLocals + 8 ≤ progMaxOwnRegs p :=
            Nat.le_trans (add_le_left (Nat.le_refl _)) hOwn
          have hArgsLe : args.length ≤ progMaxLocals p :=
            hlen ▸ hArEq ▸ Nat.le_trans hFidAr hFidLoc
          exact Nat.lt_of_le_of_lt (Nat.add_le_add hN8Le hArgsLe) hRegs
        · refine CompileOps.fits_of_le ?_ (hCodeFit fnId hlt)
          simp only [CompileOps.stmtCodeLen_straightStmt _ (initUnitLocals_straight _ _ _),
            initUnitLocals_length, Nat.zero_add]
          have hLen := stmtCodeLen_compileFStmt_le (wireRTIdsAt (Array.size p)) w p[fnId].nLocals p[fnId].body
          exact Nat.le_trans (Nat.add_le_add (Nat.sub_le _ _) hLen) (Nat.le_succ _)
    have hAll : ∀ ins ∈ (compileFFunc (wireRTIdsAt (Array.size p)) w lo p[fnId]).toList,
        instrFitsW w ins := by
      intro ins hmem
      unfold compileFFunc compileFunc at hmem
      simp only [List.mem_append, List.mem_singleton] at hmem
      rcases hmem with hmem | rfl
      · exact hFitBody ins hmem
      · trivial
    have hMem : (compileFProg w lo p)[fnId][pc] ∈
        (compileFFunc (wireRTIdsAt (Array.size p)) w lo p[fnId]).toList := by
      have hpc' : pc < (compileFFunc (wireRTIdsAt (Array.size p)) w lo p[fnId]).size := by
        simpa [hGet] using hPC
      rw [Array.mem_toList_iff]
      simp [hGet]
    exact hAll _ hMem
  · have hRTAll : ∀ (k : Nat) (hk : k < (wireRTFuncs w).size) (ins : VMInstr),
        ins ∈ (wireRTFuncs w)[k].toList → instrFitsW w ins := by
      have hFits := WireCodecRT.stmtFitsW_rtBodies hw
      rcases WireCodecRT.stmtCodeLen_rtBodies w with ⟨hL0, hL1, hL2, hL5, hL6, hL3, hL4, hL7, hL8⟩
      intro k hk ins hmem
      have hk9 : k < 9 := by simpa [wireRTFuncs] using hk
      have hF : ∀ body, WireCodec.StmtFitsW w body → stmtCodeLen body ≤ 80 →
          ins ∈ (compileFunc body).toList → instrFitsW w ins := by
        intro body hS hL hm
        exact WireCodec.compileFunc_instrFitsW hS
          (CompileOps.fits_of_lt_pow32 hw
            (lt_pow32_of_le_255 (Nat.le_trans (Nat.add_le_add_right hL 1) (by decide)))) ins hm
      match k with
      | 0 => exact hF _ hFits.1 (Nat.le_trans hL0 (by decide)) hmem
      | 1 => exact hF _ hFits.2.1 (Nat.le_trans hL1 (by decide)) hmem
      | 2 => exact hF _ hFits.2.2.1 (Nat.le_trans hL2 (by decide)) hmem
      | 3 => exact hF _ hFits.2.2.2.2.2.1 (Nat.le_trans hL3 (by decide)) hmem
      | 4 => exact hF _ hFits.2.2.2.2.2.2.1 (Nat.le_trans hL4 (by decide)) hmem
      | 5 => exact hF _ hFits.2.2.2.1 (Nat.le_trans hL5 (by decide)) hmem
      | 6 => exact hF _ hFits.2.2.2.2.1 (Nat.le_trans hL6 (by decide)) hmem
      | 7 => exact hF _ hFits.2.2.2.2.2.2.2.1 (Nat.le_trans hL7 (by decide)) hmem
      | 8 => exact hF _ hFits.2.2.2.2.2.2.2.2 hL8 hmem
      | k + 9 => exact absurd hk9 (Nat.not_lt.mpr (Nat.le_add_left 9 k))
    have hgeSz : Array.size p ≤ fnId := Nat.le_of_not_lt hlt
    have hSubLt : fnId - Array.size p < (wireRTFuncs w).size := by
      change fnId - Array.size p < 9
      have hFn' : fnId < Array.size p + 9 := hSizeEq ▸ hFn
      exact Nat.lt_of_add_lt_add_left
        (show Array.size p + (fnId - Array.size p) < Array.size p + 9 by
          rw [Nat.add_sub_of_le hgeSz]; exact hFn')
    have hGet : (compileFProg w lo p)[fnId] =
        (wireRTFuncs w)[fnId - Array.size p]'hSubLt := by
      have hMapSz : (p.map (compileFFunc (wireRTIdsAt (Array.size p)) w lo)).size = Array.size p := by
        simp
      have hge : (p.map (compileFFunc (wireRTIdsAt (Array.size p)) w lo)).size ≤ fnId := by
        rw [hMapSz]; exact hgeSz
      simp only [compileFProg, Array.getElem_append_right hge, hMapSz]
    have hMem : (compileFProg w lo p)[fnId][pc] ∈
        ((wireRTFuncs w)[fnId - Array.size p]'hSubLt).toList := by
      have hpc' : pc < ((wireRTFuncs w)[fnId - Array.size p]'hSubLt).size := by
        simpa [hGet] using hPC
      rw [Array.mem_toList_iff]
      simp [hGet]
    exact hRTAll (fnId - Array.size p) hSubLt _ hMem

/-! ## Section 3: Bridge from `WireCodec.ExecAt` to `CompileOps.DetReach` -/

/-- Virtual frame-base offset such that `Fits w (fbaOf w maxAddr + x) ↔ x ≤ maxAddr`. -/
@[expose] def fbaOf (w maxAddr : Nat) : Nat :=
  2 ^ w - 1 - maxAddr

theorem fits_fbaOf_iff {w maxAddr : Nat} (hMax : Fits w maxAddr) (x : Nat) :
    Fits w (fbaOf w maxAddr + x) ↔ x ≤ maxAddr := by
  unfold fbaOf Fits at *
  have hPos : 0 < 2 ^ w := Nat.lt_of_le_of_lt (Nat.zero_le maxAddr) hMax
  have hMax1 : maxAddr ≤ 2 ^ w - 1 := Nat.le_sub_one_of_lt hMax
  constructor
  · intro hx
    by_contra hgt
    have h1 : maxAddr + 1 ≤ x := Nat.lt_of_not_ge hgt
    have hEq : 2 ^ w - 1 - maxAddr + (maxAddr + 1) = 2 ^ w := by
      rw [← Nat.add_assoc, Nat.sub_add_cancel hMax1, Nat.sub_add_cancel hPos]
    have h2 : 2 ^ w ≤ 2 ^ w - 1 - maxAddr + x :=
      Nat.le_trans (Nat.le_of_eq hEq.symm) (Nat.add_le_add_left h1 _)
    exact Nat.not_lt.mpr h2 hx
  · intro hx
    have h1 : 2 ^ w - 1 - maxAddr + x ≤ 2 ^ w - 1 :=
      Nat.le_trans (Nat.add_le_add_left hx _) (Nat.le_of_eq (Nat.sub_add_cancel hMax1))
    exact Nat.lt_of_le_of_lt h1 (Nat.sub_lt hPos Nat.zero_lt_one)

private theorem pureInstrSafe_to_localInstrSafe
    {ι : Type} {W : OracleSpec ι} [BitCodec W.Domain] [BitCodec (Σ q : W.Domain, W.Range q)]
    {w maxAddr maxCallDepth maxAnsWords : Nat} {prog : VMProg} {st st1 : VMState} {ins : VMInstr}
    (hMax : Fits w maxAddr)
    (hFetch : fetchInstr prog st.curFn st.pc = some ins)
    (hIns : PureInstrSafe w (fbaOf w maxAddr) (3 * maxCallDepth) st ins)
    (hStep : WireCodec.pureStep w prog st = some st1)
    (hHp1 : st1.hp ≤ maxAddr) (hFp1 : st1.fp ≤ maxAddr) :
    LocalInstrSafe (W := W) w maxAddr maxCallDepth maxAnsWords st ins := by
  have hIff := fits_fbaOf_iff hMax
  cases ins with
  | const d imm =>
      simp only [PureInstrSafe, Nat.add_assoc] at hIns
      simpa only [LocalInstrSafe] using (hIff (st.fp + d)).mp hIns
  | mov d s =>
      simp only [PureInstrSafe, Nat.add_assoc] at hIns
      exact ⟨(hIff _).mp hIns.1, (hIff _).mp hIns.2⟩
  | bin op d a b =>
      simp only [PureInstrSafe, Nat.add_assoc] at hIns
      exact ⟨(hIff _).mp hIns.1, (hIff _).mp hIns.2.1, (hIff _).mp hIns.2.2.1, hIns.2.2.2⟩
  | load d base off =>
      simp only [PureInstrSafe, Nat.add_assoc] at hIns
      exact ⟨(hIff _).mp hIns.1, (hIff _).mp hIns.2.1, (hIff _).mp hIns.2.2⟩
  | store base off val =>
      simp only [PureInstrSafe, Nat.add_assoc] at hIns
      exact ⟨(hIff _).mp hIns.1, (hIff _).mp hIns.2.1, (hIff _).mp hIns.2.2⟩
  | alloc d nReg =>
      simp only [PureInstrSafe, Nat.add_assoc] at hIns
      have hhp : st1.hp = st.hp + st.reg nReg := by
        simp only [WireCodec.pureStep, hFetch, Option.some.injEq] at hStep
        rw [← hStep]
      exact ⟨(hIff _).mp hIns.1, (hIff _).mp hIns.2.1, hhp ▸ hHp1⟩
  | jmp tgt => trivial
  | brEq a b tgt =>
      simp only [PureInstrSafe, Nat.add_assoc] at hIns
      exact ⟨(hIff _).mp hIns.1, (hIff _).mp hIns.2⟩
  | brLt a b tgt =>
      simp only [PureInstrSafe, Nat.add_assoc] at hIns
      exact ⟨(hIff _).mp hIns.1, (hIff _).mp hIns.2⟩
  | call fnId frameOff =>
      simp only [PureInstrSafe] at hIns
      have hfp : st1.fp = st.fp + frameOff := by
        simp only [WireCodec.pureStep, hFetch, Option.some.injEq] at hStep
        rw [← hStep]; rfl
      exact ⟨Nat.le_of_mul_le_mul_left hIns.1 (by decide : 0 < 3), hfp ▸ hFp1⟩
  | ret =>
      simp only [PureInstrSafe] at hIns
      exact ⟨hIns.1, Nat.le_of_mul_le_mul_left hIns.2 (by decide : 0 < 3)⟩
  | rand _ _ | query _ _ _ _ | yieldAdv | bulk _ _ _ _ | stop _ _ _ =>
      simp [PureInstrSafe] at hIns

private theorem pureStepsSafe_runSafeOn
    {ι : Type} {W : OracleSpec ι} [BitCodec W.Domain] [BitCodec (Σ q : W.Domain, W.Range q)]
    {w maxAddr maxCallDepth maxAnsWords : Nat} {prog : VMProg}
    (hMax : Fits w maxAddr) :
    ∀ {k : Nat} {st0 stEnd : VMState},
      PureStepsSafe w (fbaOf w maxAddr) (3 * maxCallDepth) prog k st0 stEnd →
      stEnd.hp ≤ maxAddr → stEnd.fp ≤ maxAddr →
      ∀ (EndOk : VMResult → Prop) (fuel : Nat),
        (k ≤ fuel → RunSafeOn (W := W) w prog (LocalStepSafe (W := W) w maxAddr maxCallDepth maxAnsWords)
          EndOk (fuel - k) stEnd) →
        RunSafeOn (W := W) w prog (LocalStepSafe (W := W) w maxAddr maxCallDepth maxAnsWords)
          EndOk fuel st0 := by
  intro k st0 stEnd h
  induction h with
  | zero st =>
      intro _ _ EndOk fuel hCont
      simpa using hCont (Nat.zero_le fuel)
  | @step k st st1 st2 ins hFetch hFP hCS hIns hStep hRest ih =>
      intro hHp2 hFp2 EndOk fuel hCont
      cases fuel with
      | zero => trivial
      | succ f =>
          have hInv := hRest.invariants
          have hHp1 : st1.hp ≤ maxAddr := Nat.le_trans hInv.2.2.2.2 hHp2
          have hFp1 : st1.fp ≤ maxAddr := by
            cases hRest with
            | zero => exact hFp2
            | step _ hFP1 _ _ _ _ => exact (fits_fbaOf_iff hMax _).mp hFP1
          have hLocal : LocalStepSafe (W := W) w maxAddr maxCallDepth maxAnsWords st ins :=
            ⟨(fits_fbaOf_iff hMax _).mp hFP, Nat.le_of_mul_le_mul_left hCS (by decide : 0 < 3),
             pureInstrSafe_to_localInstrSafe hMax hFetch hIns hStep hHp1 hFp1⟩
          simp only [RunSafeOn]
          refine ⟨ins, hFetch, hLocal, ?_⟩
          have hVmStep : vmStep (W := W) w prog st = pure (some (.running st1)) :=
            WireCodec.vmStep_of_pureStep hStep
          rw [hVmStep]
          intro r? hr
          simp only [support_pure, Set.mem_singleton_iff] at hr
          subst hr
          apply ih hHp2 hFp2 EndOk f
          intro hkf
          rw [← Nat.succ_sub_succ f k]
          exact hCont (Nat.add_le_add_right hkf 1)

/-- Convert any `WireCodec.ExecAt` witness at `fba = fbaOf w maxAddr, csc = 3 * maxCallDepth`
    into a `CompileOps.DetReach` witness. -/
theorem execAt_to_detReach
    {ι : Type} {W : OracleSpec ι} [BitCodec W.Domain] [BitCodec (Σ q : W.Domain, W.Range q)]
    {w maxAddr maxCallDepth maxAnsWords fnId basePC stepB heapB : Nat}
    {prog : VMProg} {s : Stmt} {st0 : VMState} {Post : VMState → Prop}
    (hMax : Fits w maxAddr) (hFp0 : st0.fp ≤ maxAddr) (hHpB : st0.hp + heapB ≤ maxAddr)
    (hExec : ExecAt w (fbaOf w maxAddr) (3 * maxCallDepth) prog fnId basePC s st0 stepB heapB Post) :
    ∃ st1,
      st1.curFn = fnId ∧
      st1.pc = basePC + stmtCodeLen s ∧
      DetReach (W := W) w prog maxAddr maxCallDepth maxAnsWords st0 st1 stepB 0 heapB ∧
      Post st1 := by
  rcases hExec with ⟨k, st1, hSteps, hk, hHpDiff, hFn1, hPC1, hFp1, hCS1, hPost⟩
  have hInv := hSteps.invariants
  have hStDiff : st1.steps - st0.steps = k := by rw [hInv.1, Nat.add_sub_cancel_left]
  have hHp1 : st1.hp ≤ maxAddr := Nat.le_trans (le_add_of_sub_le_left hHpDiff) hHpB
  refine ⟨st1, hFn1, hPC1, ?_, hPost⟩
  exact {
    hfp := hFp1
    hcs := hCS1
    hb0 := hInv.2.2.2.1
    hStLo := hInv.1 ▸ Nat.le_add_right st0.steps k
    hStHi := hStDiff ▸ hk
    hBkLo := Nat.le_of_eq hInv.2.1.symm
    hBkHi := by rw [hInv.2.1, Nat.sub_self]
    hQ := hInv.2.2.1
    hHpLo := hInv.2.2.2.2
    hHpHi := hHpDiff
    exec := fun fuel hFuel => by
      rw [hStDiff]
      exact hSteps.vmRun_eq (Nat.le_trans hk hFuel)
    safe := fun EndOk fuel hCont => by
      apply pureStepsSafe_runSafeOn hMax hSteps hHp1 (hFp1 ▸ hFp0) EndOk fuel
      intro hkf
      rw [← hStDiff]
      exact hCont (hStDiff.symm ▸ hkf)
  }

/-! ## Section 4: Oracle Soundness, Execution Safety, and Statement Combinators -/

/-- Global `.unit` sentinel invariant: address `lo` is allocated (`lo + 1 ≤ st.hp`) and holds `0`. -/
@[expose] def UnitAt (lo : Nat) (st : VMState) : Prop :=
  lo + 1 ≤ st.hp ∧ st.mem lo = 0

/-- Soundness contract on `oracleSem : OracleHandler W` matching `compileOracle`. -/
@[expose] def OracleHandlerSound
    {ι : Type} {W : OracleSpec ι} [BitCodec W.Domain] [BitCodec (Σ q : W.Domain, W.Range q)]
    (w maxAnsWords stepMult : Nat) (oracleSem : OracleHandler W) : Prop :=
  ∀ (qS aS : WireSchema) (qVal : FVal) (qCap aCap : Nat) (budget : FCost),
    qS.fitsW w → aS.fitsW w → qVal.fitsW w → Fits w qCap → Fits w aCap →
    none ∉ support (oracleSem qS aS qVal qCap aCap) →
    (∀ ansVal c, some (ansVal, c) ∈ support (oracleSem qS aS qVal qCap aCap) → costLe c budget) →
    ∃ (qBits : List Bool) (q : W.Domain) (qRest : List Bool)
      (ansValOf : W.Range q → FVal) (costOf : W.Range q → FCost),
      WireCodec.encode qS qVal = some qBits ∧
      qBits.length ≤ qCap ∧
      Fits w (qCap + (w - 1)) ∧
      Fits w (aCap + (w - 1)) ∧
      BitCodec.decode (α := W.Domain) qBits = some (q, qRest) ∧
      Nonempty (W.Range q) ∧
      (∀ (ans : W.Range q),
        let ansBits := BitCodec.encode (⟨q, ans⟩ : Σ q' : W.Domain, W.Range q')
        ansBits.length ≤ aCap ∧
        wordsFor w ansBits.length ≤ maxAnsWords ∧
        ∃ aRest, WireCodec.decodeW w aS ansBits = some (ansValOf ans, aRest) ∧
        oracleSteps w qS aS qCap aCap ≤ stepMult * (costOf ans).steps ∧
        oracleBulk w qCap ≤ (costOf ans).bulk ∧
        1 ≤ (costOf ans).q ∧
        oracleHeap w aS qCap aCap ≤ (costOf ans).heap) ∧
      oracleSem qS aS qVal qCap aCap =
        (do let ans ← query (spec := unifSpec + W) (Sum.inr q)
            pure (some (ansValOf ans, costOf ans)))

/-- Restrict an `OracleHandler W` to `specAnsAt W ansBW` via `simulateQ (restrictAnsAt ansBW)`. -/
@[expose] def restrictOracleHandler
    {ι : Type} {W : OracleSpec ι} [BitCodec W.Domain] [BitCodec (Σ q : W.Domain, W.Range q)]
    (ansBW : W.Domain → Nat) (oracleSem : OracleHandler W) :
    OracleHandler (specAnsAt W ansBW) :=
  fun qS aS qV qCap aCap =>
    simulateQ (restrictAnsAt ansBW) (oracleSem qS aS qV qCap aCap)

/-- `ShortAnsAt`-guarded oracle handler soundness stated directly over `W` (without exposing
    `specAnsAt` to callers). Lifts automatically to `OracleHandlerSound` on `specAnsAt W ansBW`. -/
@[expose] def OracleHandlerSoundOnAns
    {ι : Type} {W : OracleSpec ι} [BitCodec W.Domain] [BitCodec (Σ q : W.Domain, W.Range q)]
    (ansBW : W.Domain → Nat) (w maxAnsWords stepMult : Nat) (oracleSem : OracleHandler W) : Prop :=
  ∀ (qS aS : WireSchema) (qVal : FVal) (qCap aCap : Nat) (budget : FCost),
    qS.fitsW w → aS.fitsW w → qVal.fitsW w → Fits w qCap → Fits w aCap →
    none ∉ supportAnsAt ansBW (oracleSem qS aS qVal qCap aCap) →
    (∀ ansVal c, some (ansVal, c) ∈ supportAnsAt ansBW (oracleSem qS aS qVal qCap aCap) →
      costLe c budget) →
    ∃ (qBits : List Bool) (q : W.Domain) (qRest : List Bool)
      (ansValOf : W.Range q → FVal) (costOf : W.Range q → FCost),
      WireCodec.encode qS qVal = some qBits ∧
      qBits.length ≤ qCap ∧
      Fits w (qCap + (w - 1)) ∧
      Fits w (aCap + (w - 1)) ∧
      BitCodec.decode (α := W.Domain) qBits = some (q, qRest) ∧
      (∃ a : W.Range q, ShortAnsAt W ansBW q a) ∧
      (∀ (ans : W.Range q), ShortAnsAt W ansBW q ans →
        let ansBits := BitCodec.encode (⟨q, ans⟩ : Σ q' : W.Domain, W.Range q')
        ansBits.length ≤ aCap ∧
        wordsFor w ansBits.length ≤ maxAnsWords ∧
        ∃ aRest, WireCodec.decodeW w aS ansBits = some (ansValOf ans, aRest) ∧
        oracleSteps w qS aS qCap aCap ≤ stepMult * (costOf ans).steps ∧
        oracleBulk w qCap ≤ (costOf ans).bulk ∧
        1 ≤ (costOf ans).q ∧
        oracleHeap w aS qCap aCap ≤ (costOf ans).heap) ∧
      eqOnAnsAt ansBW (oracleSem qS aS qVal qCap aCap)
        (do let ans ← query (spec := unifSpec + W) (Sum.inr q)
            pure (some (ansValOf ans, costOf ans)))

/-- All reachable `natOp` results fit in `w` bits and nested `.call` depth stays within `callDepth`. -/
@[expose] def FExecSafe {ι : Type} {W : OracleSpec ι}
    (w : Nat) (oracleSem : OracleHandler W) (p : FProg) :
    Nat → Nat → FStmt → FEnv → Prop
  | fuel, callDepth, .seq s1 s2, env =>
      FExecSafe w oracleSem p fuel callDepth s1 env ∧
      ∀ env1 c1, some (env1, c1) ∈ support (evalFStmt oracleSem p fuel s1 env) →
        FExecSafe w oracleSem p fuel callDepth s2 env1
  | fuel, callDepth, .ifTrue cond sT sE, env =>
      match env cond with
      | .bool true => FExecSafe w oracleSem p fuel callDepth sT env
      | .bool false => FExecSafe w oracleSem p fuel callDepth sE env
      | _ => False
  | 0, _, .whileTrue cond _, env => env cond = .bool false
  | fuel + 1, callDepth, .whileTrue cond body, env =>
      match env cond with
      | .bool false => True
      | .bool true =>
          FExecSafe w oracleSem p fuel callDepth body env ∧
          ∀ env1 c1, some (env1, c1) ∈ support (evalFStmt oracleSem p fuel body env) →
            FExecSafe w oracleSem p fuel callDepth (.whileTrue cond body) env1
      | _ => False
  | 0, _, .call _ _ _, _ => False
  | fuel + 1, callDepth, .call _ fnId args, env =>
      1 ≤ callDepth ∧
      match p[fnId]? with
      | some fn => args.length = fn.arity ∧
          FExecSafe w oracleSem p fuel (callDepth - 1) fn.body (mkCalleeEnv (args.map env))
      | none => False
  | _, _, .natOp _ op a b, env =>
      match env a, env b with
      | .nat va, .nat vb => (op.eval va vb).fitsW w
      | _, _ => False
  | _, _, _, _ => True

section RestrictLemmas
open scoped Soundness1

theorem oracleHandlerSound_restrict
    {ι : Type} {W : OracleSpec ι} [BitCodec W.Domain] [BitCodec (Σ q : W.Domain, W.Range q)]
    {ansBW : W.Domain → Nat} {w maxAnsWords stepMult : Nat} {oracleSem : OracleHandler W}
    (h : OracleHandlerSoundOnAns ansBW w maxAnsWords stepMult oracleSem) :
    OracleHandlerSound (W := specAnsAt W ansBW) w maxAnsWords stepMult
      (restrictOracleHandler ansBW oracleSem) := by
  intro qS aS qVal qCap aCap budget hqS haS hqV hqC haC hNoNone hB
  rcases h qS aS qVal qCap aCap budget hqS haS hqV hqC haC hNoNone hB with
    ⟨qBits, q, qRest, ansValOf, costOf, hEnc, hQLen, hQFit, hAFit, hDec, ⟨a0, ha0⟩, hAns, hEq⟩
  refine ⟨qBits, q, qRest, fun a => ansValOf a.1, fun a => costOf a.1,
    hEnc, hQLen, hQFit, hAFit, hDec, ⟨⟨a0, ha0⟩⟩, fun a => hAns a.1 a.2, ?_⟩
  unfold restrictOracleHandler
  rw [hEq]
  simp [restrictAnsAt, simulateQ_bind, simulateQ_query, map_eq_bind_pure_comp]

private theorem simulateQ_restrictAnsAt_sampleBytes
    {ι : Type} {W : OracleSpec ι} [BitCodec W.Domain] [BitCodec (Σ q : W.Domain, W.Range q)]
    (ansBW : W.Domain → Nat) :
    ∀ n : Nat,
      simulateQ (restrictAnsAt (spec := W) ansBW) (sampleBytes (W := W) n) =
        sampleBytes (W := specAnsAt W ansBW) n
  | 0 => by simp [sampleBytes]
  | n + 1 => by
      simp only [sampleBytes, simulateQ_bind, simulateQ_pure]
      congr 1; funext v
      rw [simulateQ_restrictAnsAt_sampleBytes ansBW n]

private theorem simulateQ_restrictAnsAt_fOptBind
    {ι : Type} {W : OracleSpec ι} [BitCodec W.Domain] [BitCodec (Σ q : W.Domain, W.Range q)]
    {α β : Type} (ansBW : W.Domain → Nat)
    (m : OracleComp (unifSpec + W) (Option α)) (k : α → OracleComp (unifSpec + W) (Option β)) :
    simulateQ (restrictAnsAt (spec := W) ansBW) (fOptBind m k) =
      fOptBind (simulateQ (restrictAnsAt (spec := W) ansBW) m)
        (fun a => simulateQ (restrictAnsAt (spec := W) ansBW) (k a)) := by
  unfold fOptBind; rw [simulateQ_bind]; congr 1; funext x; cases x <;> simp

private theorem simulateQ_restrictAnsAt_fOptMap
    {ι : Type} {W : OracleSpec ι} [BitCodec W.Domain] [BitCodec (Σ q : W.Domain, W.Range q)]
    {α β : Type} (ansBW : W.Domain → Nat)
    (f : α → β) (m : OracleComp (unifSpec + W) (Option α)) :
    simulateQ (restrictAnsAt (spec := W) ansBW) (fOptMap f m) =
      fOptMap f (simulateQ (restrictAnsAt (spec := W) ansBW) m) := by
  unfold fOptMap; rw [simulateQ_bind]; congr 1; funext x; cases x <;> simp

private theorem simulateQ_restrictAnsAt_evalFStmtStep
    {ι : Type} {W : OracleSpec ι} [BitCodec W.Domain] [BitCodec (Σ q : W.Domain, W.Range q)]
    (ansBW : W.Domain → Nat) (oracleSem : OracleHandler W) (p : FProg)
    {rec1 : FStmt → FEnv → OracleComp (unifSpec + W) (Option (FEnv × FCost))}
    {rec2 : FStmt → FEnv → OracleComp (unifSpec + specAnsAt W ansBW) (Option (FEnv × FCost))}
    (hRec : ∀ s env, simulateQ (restrictAnsAt (spec := W) ansBW) (rec1 s env) = rec2 s env) :
    ∀ (s : FStmt) (env : FEnv),
      simulateQ (restrictAnsAt (spec := W) ansBW) (evalFStmtStep oracleSem p rec1 s env) =
        evalFStmtStep (restrictOracleHandler ansBW oracleSem) p rec2 s env := by
  intro s
  induction s with
  | skip => intro env; simp [evalFStmtStep]
  | seq s1 s2 ih1 ih2 =>
      intro env
      simp only [evalFStmtStep, simulateQ_restrictAnsAt_fOptBind,
        simulateQ_restrictAnsAt_fOptMap, ih1, ih2]
  | ifTrue cond sT sE ihT ihE =>
      intro env
      cases hc : env cond <;> simp only [evalFStmtStep, hc, simulateQ_pure]
      rename_i b; cases b <;> simp only [simulateQ_restrictAnsAt_fOptMap, ihT, ihE]
  | whileTrue cond body _ =>
      intro env
      cases hc : env cond <;> simp only [evalFStmtStep, hc, simulateQ_pure]
      rename_i b; cases b
      · simp
      · simp only [simulateQ_restrictAnsAt_fOptBind, simulateQ_restrictAnsAt_fOptMap, hRec]
  | call dst fnId args =>
      intro env
      cases hfn : p[fnId]? with
      | none => simp [evalFStmtStep, hfn]
      | some fn =>
          by_cases har : args.length = fn.arity <;>
            simp [evalFStmtStep, hfn, har, simulateQ_restrictAnsAt_fOptMap, hRec]
  | randBytes dst nBytes =>
      intro env
      simp only [evalFStmtStep, simulateQ_bind, simulateQ_pure,
        simulateQ_restrictAnsAt_sampleBytes]
  | oracle dst qS aS qVar qCapVar aCapVar =>
      intro env
      cases hq : env qCapVar <;> cases ha : env aCapVar <;>
        simp [evalFStmtStep, hq, ha, simulateQ_restrictAnsAt_fOptMap, restrictOracleHandler]
  | mov _ _ | constUnit _ | constBool _ _ | constNat _ _ | constZeroBytes _ _
  | constBytesLit _ _ | natOp _ _ _ _ | boolNot _ _ | mkTuple _ _
  | getField _ _ _ | setField _ _ _ _ | mkTag _ _ _ | getTag _ _ | getPay _ _
  | mkNil _ | mkCons _ _ _ | isNil _ _ | head _ _ | tail _ _
  | bytesLen _ _ | bytesEq _ _ _ | bytesLt _ _ _ | bytesConcat _ _ _
  | bytesSlice _ _ _ _ | bytesXor _ _ _ | bytesAt _ _ _ | bytesOfByte _ _ =>
      intro env; simp [evalFStmtStep]

theorem simulateQ_restrictAnsAt_evalFStmt
    {ι : Type} {W : OracleSpec ι} [BitCodec W.Domain] [BitCodec (Σ q : W.Domain, W.Range q)]
    (ansBW : W.Domain → Nat) (oracleSem : OracleHandler W) (p : FProg) :
    ∀ (fuel : Nat) (s : FStmt) (env : FEnv),
      simulateQ (restrictAnsAt (spec := W) ansBW) (evalFStmt oracleSem p fuel s env) =
        evalFStmt (restrictOracleHandler ansBW oracleSem) p fuel s env
  | 0, s, env =>
      simulateQ_restrictAnsAt_evalFStmtStep ansBW oracleSem p
        (fun _ _ => by simp) s env
  | fuel + 1, s, env =>
      simulateQ_restrictAnsAt_evalFStmtStep ansBW oracleSem p
        (simulateQ_restrictAnsAt_evalFStmt ansBW oracleSem p fuel) s env

private theorem support_simulateQ_restrictAnsAt_subset
    {ι : Type} {W : OracleSpec ι} [BitCodec W.Domain] [BitCodec (Σ q : W.Domain, W.Range q)]
    (ansBW : W.Domain → Nat) {α : Type} :
    ∀ (m : OracleComp (unifSpec + W) α) {x : α},
      x ∈ support (simulateQ (restrictAnsAt (spec := W) ansBW) m) → x ∈ support m := by
  intro m
  induction m using OracleComp.inductionOn with
  | pure a => intro x hx; simpa using hx
  | query_bind q k ih =>
      intro x hx
      cases q with
      | inl u =>
          rw [simulateQ_bind, simulateQ_query] at hx
          simp only [restrictAnsAt, mem_support_bind_iff] at hx ⊢
          rcases hx with ⟨v, _, hkv⟩
          exact ⟨v, by simp, ih v hkv⟩
      | inr q =>
          rw [simulateQ_bind, simulateQ_query] at hx
          simp only [restrictAnsAt, mem_support_bind_iff] at hx ⊢
          rcases hx with ⟨a, _, hka⟩
          exact ⟨a, by simp, ih a hka⟩

theorem fExecSafe_restrict
    {ι : Type} {W : OracleSpec ι} [BitCodec W.Domain] [BitCodec (Σ q : W.Domain, W.Range q)]
    (ansBW : W.Domain → Nat) {w : Nat} {oracleSem : OracleHandler W} {p : FProg} :
    ∀ (fuel callDepth : Nat) (s : FStmt) (env : FEnv),
      FExecSafe w oracleSem p fuel callDepth s env →
      FExecSafe w (restrictOracleHandler ansBW oracleSem) p fuel callDepth s env := by
  intro fuel
  induction fuel with
  | zero =>
      intro callDepth s
      induction s with
      | seq s1 s2 ih1 ih2 =>
          intro env h
          simp only [FExecSafe] at h ⊢
          refine ⟨ih1 env h.1, fun env1 c1 hmem => ih2 env1 (h.2 env1 c1 ?_)⟩
          rw [← simulateQ_restrictAnsAt_evalFStmt] at hmem
          exact support_simulateQ_restrictAnsAt_subset ansBW _ hmem
      | ifTrue cond sT sE ihT ihE =>
          intro env h
          cases hc : env cond <;> simp only [FExecSafe, hc] at h ⊢
          rename_i b; cases b
          · exact ihE env h
          · exact ihT env h
      | whileTrue _ _ _ | natOp _ _ _ _ =>
          intro env h; simpa only [FExecSafe] using h
      | call _ _ _ => intro env h; simp only [FExecSafe] at h
      | _ => intro env _; simp [FExecSafe]
  | succ fuel ihFuel =>
      intro callDepth s
      induction s with
      | seq s1 s2 ih1 ih2 =>
          intro env h
          simp only [FExecSafe] at h ⊢
          refine ⟨ih1 env h.1, fun env1 c1 hmem => ih2 env1 (h.2 env1 c1 ?_)⟩
          rw [← simulateQ_restrictAnsAt_evalFStmt] at hmem
          exact support_simulateQ_restrictAnsAt_subset ansBW _ hmem
      | ifTrue cond sT sE ihT ihE =>
          intro env h
          cases hc : env cond <;> simp only [FExecSafe, hc] at h ⊢
          rename_i b; cases b
          · exact ihE env h
          · exact ihT env h
      | whileTrue cond body _ =>
          intro env h
          cases hc : env cond <;> simp only [FExecSafe, hc] at h ⊢
          rename_i b; cases b
          · trivial
          · refine ⟨ihFuel callDepth body env h.1, fun env1 c1 hmem =>
              ihFuel callDepth (.whileTrue cond body) env1 (h.2 env1 c1 ?_)⟩
            rw [← simulateQ_restrictAnsAt_evalFStmt] at hmem
            exact support_simulateQ_restrictAnsAt_subset ansBW _ hmem
      | call dst fnId args =>
          intro env h
          simp only [FExecSafe] at h ⊢
          refine ⟨h.1, ?_⟩
          cases hfn : p[fnId]? <;> simp only [hfn] at h ⊢
          · exact h.2
          · exact ⟨h.2.1, ihFuel (callDepth - 1) _ _ h.2.2⟩
      | natOp _ _ _ _ => intro env h; simp only [FExecSafe] at h ⊢; exact h
      | _ => intro env _; simp [FExecSafe]

end RestrictLemmas

/-! ### Private `JointReach` Helpers for Pure Atoms and Control Flow -/

private theorem jointReach_pure_zero
    {ι : Type} {W : OracleSpec ι} [BitCodec W.Domain] [BitCodec (Σ q : W.Domain, W.Range q)]
    {w fnId endPC nLocals lo maxAddr maxCallDepth maxAnsWords stepMult : Nat}
    {prog : VMProg} {st : VMState} {env : FEnv} {budget : FCost}
    (hFn : st.curFn = fnId) (hPC : st.pc = endPC)
    (hHpMax : st.hp ≤ maxAddr)
    (hFr : FrameRel w st.mem st.fp lo st.hp nLocals env) :
    JointReach (W := W) w prog fnId endPC nLocals lo maxAddr maxCallDepth maxAnsWords
      stepMult 0 st (pure (some (env, {}))) budget := by
  refine ⟨⟨pure (some (st, env, {})), by simp, by simp, ?_, ?_, ?_⟩⟩
  · intro st' env' c' hm
    simp only [support_pure, Set.mem_singleton_iff, Option.some.injEq, Prod.mk.injEq] at hm
    rcases hm with ⟨rfl, rfl, rfl⟩
    exact ⟨⟨Nat.zero_le _, Nat.zero_le _, Nat.zero_le _, Nat.zero_le _⟩,
      { hFn := hFn, hPC := hPC, hfp := rfl, hcs := rfl, hb0 := rfl,
        hStLo := le_refl _, hStHi := by simp, hBkLo := le_refl _, hBkHi := by simp,
        hQLo := le_refl _, hQHi := by simp, hHpLo := le_refl _, hHpHi := by simp,
        hHpMax := hHpMax, hReg := RegionPreserved.refl _ _ _ _, hFrame := hFr }⟩
  · intro fuel _
    simp only [pure_bind, Nat.sub_self, Nat.sub_zero]
  · intro EndOk fuel hCont
    simpa [Nat.sub_self, Nat.sub_zero] using hCont st env {} (by simp) (by simp)

private theorem fOptBind_pure_zero
    {ι : Type} {W : OracleSpec ι}
    (m : OracleComp (unifSpec + W) (Option (FEnv × FCost))) :
    fOptBind m (fun p => fOptMap (fun q => (q.1, p.2 + q.2)) (pure (some (p.1, {})))) = m := by
  unfold fOptBind fOptMap
  conv_rhs => rw [← bind_pure m]
  congr 1; funext x; cases x with
  | none => rfl
  | some p =>
      rcases p with ⟨e, c⟩
      simp only [pure_bind]
      rfl

private theorem detReach_loadBoolCond
    {ι : Type} {W : OracleSpec ι} [BitCodec W.Domain] [BitCodec (Σ q : W.Domain, W.Range q)]
    {w fnId pc0 nLocals lo maxAddr maxCallDepth maxAnsWords cond imm : Nat}
    {prog : VMProg} {st : VMState} {env : FEnv} {b : Bool}
    (hFitImm : Fits w imm) (hcond : cond < nLocals)
    (hCode : CodeAt prog fnId pc0 (compileStmt pc0 (.load nLocals cond 1 ;; .const (nLocals + 1) imm)))
    (hOk : FunStateOk w fnId pc0 nLocals lo maxAddr maxCallDepth st env)
    (hb : env cond = .bool b) :
    let st1 := detRun [.load nLocals cond 1, .const (nLocals + 1) imm] st
    st1.curFn = fnId ∧ st1.pc = pc0 + 2 ∧ st1.fp = st.fp ∧ st1.hp = st.hp ∧
    st1.callStack = st.callStack ∧ st1.bank0 = st.bank0 ∧
    st1.reg nLocals = (if b then 1 else 0) ∧ st1.reg (nLocals + 1) = imm ∧
    RegionPreserved st.fp lo st.hp st.mem st1.mem ∧
    FrameRel w st1.mem st1.fp lo st1.hp nLocals env ∧
    DetReach (W := W) w prog maxAddr maxCallDepth maxAnsWords st st1 2 0 0 := by
  have hRepr := hOk.hFrame cond hcond
  rw [hb, ReprFVal.bool_iff] at hRepr
  rcases hRepr with ⟨_, hPtrHi, _, hVal⟩
  have hLoMax : lo ≤ maxAddr := Nat.le_trans hOk.hLoHp hOk.hHpMax
  have hCode' : CodeAt prog fnId pc0 [.load nLocals cond 1, .const (nLocals + 1) imm] := by
    simpa [compileStmt] using hCode
  have hSafe : detRunSafe w maxAddr [.load nLocals cond 1, .const (nLocals + 1) imm] st :=
    ⟨⟨le_trans3 (Nat.le_add_right _ 8) hOk.hDisj hLoMax,
      fp_var_le hOk.hDisj hLoMax hcond,
      le_trans3 (Nat.le_succ _) hPtrHi hOk.hHpMax⟩,
     ⟨hFitImm, by simp only [detStep1, VMState.setReg]; exact fp_off_le hOk.hDisj hLoMax (by decide)⟩,
     trivial⟩
  have hDR := DetReach.of_detRun (W := W) (w := w) (maxCallDepth := maxCallDepth) (maxAnsWords := maxAnsWords)
    [.load nLocals cond 1, .const (nLocals + 1) imm] st hOk.hFn (hOk.hPC ▸ hCode') hSafe hOk.hCS
  have hReg1 : RegionPreserved st.fp lo st.hp st.mem
      (detRun [.load nLocals cond 1, .const (nLocals + 1) imm] st).mem := by
    simp only [detRun, detStep1, VMState.setReg]
    exact RegionPreserved.trans (le_refl _)
      (RegionPreserved.update_frame hOk.hDisj (Nat.lt_add_of_pos_right (by decide)))
      (RegionPreserved.update_frame hOk.hDisj (add_lt_add_const (by decide)))
  have hFr1 : FrameRel w (detRun [.load nLocals cond 1, .const (nLocals + 1) imm] st).mem
      st.fp lo st.hp nLocals env := by
    simp only [detRun, detStep1, VMState.setReg]
    exact FrameRel.write_scratch
      (FrameRel.write_scratch hOk.hFrame hOk.hDisj (Nat.le_refl _) (Nat.lt_add_of_pos_right (by decide)))
      hOk.hDisj (Nat.le_add_right _ 1) (add_lt_add_const (by decide))
  refine ⟨hDR.1, by rw [hDR.2.1, hOk.hPC]; rfl, ?_, ?_, ?_, ?_, ?_, ?_, hReg1, ?_, ?_⟩
  · simp [detRun, detStep1, VMState.setReg]
  · simp [detRun, detStep1, VMState.setReg]
  · simp [detRun, detStep1, VMState.setReg]
  · simp [detRun, detStep1, VMState.setReg]
  · simp only [detRun, detStep1, VMState.reg, VMState.setReg,
      Function.update_of_ne (Nat.ne_of_lt (Nat.add_lt_add_left (Nat.lt_succ_self nLocals) st.fp) :
        st.fp + nLocals ≠ st.fp + (nLocals + 1)),
      Function.update_self]
    exact hVal
  · simp [detRun, detStep1, VMState.reg, VMState.setReg, Function.update_self]
  · simpa [detRun, detStep1, VMState.setReg] using hFr1
  · simpa [detRunBulk, detRunHeap, CompileOps.detBulk1, CompileOps.detHeap1] using hDR.2.2

private theorem jointReach_ifTrue
    {ι : Type} {W : OracleSpec ι} [BitCodec W.Domain] [BitCodec (Σ q : W.Domain, W.Range q)]
    {w fnId basePC nLocals lo maxAddr maxCallDepth maxAnsWords stepMult cond : Nat}
    {prog : VMProg} {sT sE : Stmt} {st : VMState} {env : FEnv} {budget : FCost}
    {fsemT fsemE : FEnv → OracleComp (unifSpec + W) (Option (FEnv × FCost))}
    (hw : 64 ≤ w) (hMult : 4 ≤ stepMult) (hcond : cond < nLocals)
    (hCode : CodeAt prog fnId basePC (compileStmt basePC (compileIfTrue nLocals cond sT sE)))
    (hOk : FunStateOk w fnId basePC nLocals lo maxAddr maxCallDepth st env)
    (hSteps : 1 ≤ budget.steps)
    (hT : env cond = .bool true → ∀ st1,
      FunStateOk w fnId (basePC + stmtCodeLen sE + 4) nLocals lo maxAddr maxCallDepth st1 env →
      st1.fp = st.fp → st1.hp = st.hp → st1.callStack = st.callStack → st1.bank0 = st.bank0 →
      RegionPreserved st.fp lo st.hp st.mem st1.mem →
      JointReach (W := W) w prog fnId (basePC + stmtCodeLen sE + 4 + stmtCodeLen sT)
        nLocals lo maxAddr maxCallDepth maxAnsWords stepMult 0 st1 (fsemT env)
        (costSub budget { steps := 1 }))
    (hE : env cond = .bool false → ∀ st1,
      FunStateOk w fnId (basePC + 3) nLocals lo maxAddr maxCallDepth st1 env →
      st1.fp = st.fp → st1.hp = st.hp → st1.callStack = st.callStack → st1.bank0 = st.bank0 →
      RegionPreserved st.fp lo st.hp st.mem st1.mem →
      JointReach (W := W) w prog fnId (basePC + 3 + stmtCodeLen sE)
        nLocals lo maxAddr maxCallDepth maxAnsWords stepMult 0 st1 (fsemE env)
        (costSub budget { steps := 1 }))
    (hBool : ∃ b : Bool, env cond = .bool b) :
    JointReach (W := W) w prog fnId (basePC + stmtCodeLen (compileIfTrue nLocals cond sT sE))
      nLocals lo maxAddr maxCallDepth maxAnsWords stepMult 0 st
      (fIteSem cond fsemT fsemE env) budget := by
  rcases hBool with ⟨b, hb⟩
  have hLoMax : lo ≤ maxAddr := Nat.le_trans hOk.hLoHp hOk.hHpMax
  have hCodePre : CodeAt prog fnId basePC
      (compileStmt basePC (.load nLocals cond 1 ;; .const (nLocals + 1) 1)) := by
    unfold compileIfTrue at hCode
    have h1 := Stmt.CodeAt_seq_left hCode
    have h2 := Stmt.CodeAt_seq_left (Stmt.CodeAt_seq_right hCode)
    intro i hi
    simp only [compileStmt, List.length_append, List.length_singleton] at hi ⊢
    match i with
    | 0 => simpa [compileStmt] using h1 0 (by simp [compileStmt])
    | 1 => simpa [compileStmt, stmtCodeLen] using h2 0 (by simp [compileStmt])
    | j + 2 => exact absurd hi (Nat.not_lt_of_ge (Nat.le_add_left 2 j))
  have hCodeIte : CodeAt prog fnId (basePC + 2)
      (compileStmt (basePC + 2) (.iteEq nLocals (nLocals + 1) sT sE)) := by
    unfold compileIfTrue at hCode
    simpa [stmtCodeLen, Nat.add_assoc] using Stmt.CodeAt_seq_right (Stmt.CodeAt_seq_right hCode)
  have hPre := detReach_loadBoolCond (W := W) (maxAnsWords := maxAnsWords)
    (CompileOps.fits_of_lt_pow32 hw (lt_pow32_of_le_255 (by decide)))
    hcond hCodePre hOk hb
  rcases hPre with ⟨hFn1, hPC1, hFp1, hHp1, hCS1, hB01, hR0, hR1, hReg1, hFr1, hDet1⟩
  obtain ⟨st1, hst1⟩ : ∃ s, s = detRun [.load nLocals cond 1, .const (nLocals + 1) 1] st := ⟨_, rfl⟩
  rw [← hst1] at hFn1 hPC1 hFp1 hHp1 hCS1 hB01 hR0 hR1 hReg1 hFr1 hDet1
  clear hst1
  have hBrFetch := Stmt.CodeAt_iteEq_branch hCodeIte
  have hDetBr := DetReach.step_brEq (W := W) (w := w) (maxAddr := maxAddr) (maxCallDepth := maxCallDepth)
    (maxAnsWords := maxAnsWords) (st := st1) (by rw [hFn1, hPC1]; exact hBrFetch) (hCS1 ▸ hOk.hCS)
    (hFp1 ▸ le_trans3 (Nat.le_add_right _ 8) hOk.hDisj hLoMax)
    (hFp1 ▸ fp_off_le hOk.hDisj hLoMax (by decide))
  have hDet3 := DetReach.trans hDet1 hDetBr
  have hMultBud : 4 ≤ stepMult * budget.steps :=
    Nat.le_trans hMult (Nat.le_mul_of_pos_right _ hSteps)
  cases b with
  | true =>
      have hTgt : (if st1.reg nLocals = st1.reg (nLocals + 1) then
          basePC + 2 + stmtCodeLen sE + 2 else st1.pc + 1) = basePC + stmtCodeLen sE + 4 := by
        rw [hR0, hR1]; simp only [↓reduceIte]; rw [Nat.add_right_comm basePC 2, Nat.add_assoc]
      have hOk2 : FunStateOk w fnId (basePC + stmtCodeLen sE + 4) nLocals lo maxAddr maxCallDepth
          { st1 with pc := if st1.reg nLocals = st1.reg (nLocals + 1) then
              basePC + 2 + stmtCodeLen sE + 2 else st1.pc + 1, steps := st1.steps + 1 } env :=
        { hFn := hFn1, hPC := hTgt, hDisj := hFp1 ▸ hOk.hDisj, hLoHp := hHp1 ▸ hOk.hLoHp,
          hHpMax := hHp1 ▸ hOk.hHpMax, hFitMax := hOk.hFitMax,
          hCS := hCS1 ▸ hOk.hCS, hFrame := hFr1 }
      have hBody := hT hb _ hOk2 hFp1 hHp1 hCS1 hB01 hReg1
      have hEnd : basePC + stmtCodeLen sE + 4 + stmtCodeLen sT =
          basePC + stmtCodeLen (compileIfTrue nLocals cond sT sE) := by
        rw [CompileOps.stmtCodeLen_compileIfTrue, Nat.add_right_comm _ 4, Nat.add_assoc basePC,
          Nat.add_comm (stmtCodeLen sE) (stmtCodeLen sT), Nat.add_assoc basePC]
      rw [hEnd] at hBody
      simpa only [fIteSem, hb] using JointReach.pre_det (slack0 := 0) (slack1 := 0) (d := 3)
        (extraF := 1) hSteps (Nat.le_trans (by decide : 3 ≤ 4) hMultBud)
        (by rw [Nat.one_mul]; exact Nat.le_trans (by decide) hMult) hDet3 hReg1 hBody
  | false =>
      have hTgt : (if st1.reg nLocals = st1.reg (nLocals + 1) then
          basePC + 2 + stmtCodeLen sE + 2 else st1.pc + 1) = basePC + 3 := by
        rw [hR0, hR1]; simp [hPC1]
      have hOk2 : FunStateOk w fnId (basePC + 3) nLocals lo maxAddr maxCallDepth
          { st1 with pc := if st1.reg nLocals = st1.reg (nLocals + 1) then
              basePC + 2 + stmtCodeLen sE + 2 else st1.pc + 1, steps := st1.steps + 1 } env :=
        { hFn := hFn1, hPC := hTgt, hDisj := hFp1 ▸ hOk.hDisj, hLoHp := hHp1 ▸ hOk.hLoHp,
          hHpMax := hHp1 ▸ hOk.hHpMax, hFitMax := hOk.hFitMax,
          hCS := hCS1 ▸ hOk.hCS, hFrame := hFr1 }
      have hBody := hE hb _ hOk2 hFp1 hHp1 hCS1 hB01 hReg1
      have hMid := JointReach.pre_det (slack0 := 1) (slack1 := 0) (d := 3) (extraF := 1)
        hSteps hMultBud (by rw [Nat.one_mul]; exact hMult) hDet3 hReg1 hBody
      have hJmpFetch := Stmt.CodeAt_iteEq_jmp hCodeIte
      have hEnd : basePC + (2 + (stmtCodeLen sE + (stmtCodeLen sT + 2))) =
          basePC + stmtCodeLen (compileIfTrue nLocals cond sT sE) := by
        rw [CompileOps.stmtCodeLen_compileIfTrue]
        congr 1
        rw [Nat.add_comm 2, Nat.add_assoc (stmtCodeLen sE), Nat.add_assoc (stmtCodeLen sE),
          Nat.add_comm (stmtCodeLen sE), Nat.add_assoc (stmtCodeLen sT)]
      have hBind := JointReach.bind_mid (d := 1) (slack1 := 0) (slack2 := 0)
        (fsem2 := fun e => pure (some (e, {}))) (Nat.zero_le 1) hMid
        (fun st2 env2 c2 _ _ hp2 => by
          have hJmp := DetReach.step_jmp (W := W) (w := w) (maxAddr := maxAddr)
            (maxCallDepth := maxCallDepth) (maxAnsWords := maxAnsWords) (st := st2)
            (by rw [hp2.hFn, hp2.hPC]; simpa [Nat.add_assoc] using hJmpFetch)
            (hp2.hfp ▸ add_le_left (le_trans3 (Nat.le_add_right _ 8) hOk.hDisj hLoMax))
            (hp2.hcs ▸ hOk.hCS)
          set st3 : VMState := { st2 with
            pc := basePC + (2 + (stmtCodeLen sE + (stmtCodeLen sT + 2))),
            steps := st2.steps + 1 }
          exact ⟨Nat.zero_le _, st3, hJmp, RegionPreserved.refl _ _ _ _,
            jointReach_pure_zero (st := st3) hp2.hFn hEnd hp2.hHpMax hp2.hFrame⟩)
      simpa only [fIteSem, hb, fOptBind_pure_zero, Nat.zero_add] using hBind

private theorem jointReach_whileTrue_at_head
    {ι : Type} {W : OracleSpec ι} [BitCodec W.Domain] [BitCodec (Σ q : W.Domain, W.Range q)]
    {w fnId basePC nLocals lo maxAddr maxCallDepth maxAnsWords stepMult cond : Nat}
    {prog : VMProg} {bodyStmt : Stmt}
    {bodySem : FEnv → OracleComp (unifSpec + W) (Option (FEnv × FCost))}
    {restSem : FEnv → OracleComp (unifSpec + W) (Option (FEnv × FCost))}
    {st : VMState} {env : FEnv} {budget : FCost}
    (hw : 64 ≤ w) (hMult : 6 ≤ stepMult) (hcond : cond < nLocals)
    (hCode : CodeAt prog fnId basePC (compileStmt basePC (compileWhileTrue nLocals cond bodyStmt)))
    (hOk : FunStateOk w fnId (basePC + 2) nLocals lo maxAddr maxCallDepth st env)
    (_hb : env cond = .bool true)
    (hR0 : st.reg nLocals = 1) (hR1 : st.reg (nLocals + 1) = 0)
    (hSteps : 1 ≤ budget.steps)
    (hBody : ∀ st1,
      FunStateOk w fnId (basePC + 3) nLocals lo maxAddr maxCallDepth st1 env →
      st1.fp = st.fp → st1.hp = st.hp → st1.callStack = st.callStack → st1.bank0 = st.bank0 →
      st1.mem = st.mem →
      JointReach (W := W) w prog fnId (basePC + 3 + stmtCodeLen bodyStmt)
        nLocals lo maxAddr maxCallDepth maxAnsWords stepMult 0 st1 (bodySem env)
        (costSub budget { steps := 1 }))
    (hRest : ∀ st2 env1 c1,
      some (env1, c1) ∈ support (bodySem env) →
      costLe ({ steps := 1 } + c1) budget →
      FunStateOk w fnId (basePC + 2) nLocals lo maxAddr maxCallDepth st2 env1 →
      st2.fp = st.fp → st2.callStack = st.callStack → st2.bank0 = st.bank0 →
      st.hp ≤ st2.hp → st2.hp - st.hp ≤ c1.heap → RegionPreserved st.fp lo st.hp st.mem st2.mem →
      (∃ b1 : Bool, env1 cond = .bool b1 ∧
        st2.reg nLocals = (if b1 then 1 else 0) ∧ st2.reg (nLocals + 1) = 0) →
      JointReach (W := W) w prog fnId (basePC + stmtCodeLen (compileWhileTrue nLocals cond bodyStmt))
        nLocals lo maxAddr maxCallDepth maxAnsWords stepMult 2 st2 (restSem env1)
        (costSub budget ({ steps := 1 } + c1)))
    (hNextBool : ∀ env1 c1, some (env1, c1) ∈ support (bodySem env) →
      (∃ b1 : Bool, env1 cond = .bool b1) ∧
      2 ≤ stepMult * (costSub budget ({ steps := 1 } + c1)).steps) :
    JointReach (W := W) w prog fnId (basePC + stmtCodeLen (compileWhileTrue nLocals cond bodyStmt))
      nLocals lo maxAddr maxCallDepth maxAnsWords stepMult 2 st
      (fOptBind (bodySem env) fun p =>
        fOptMap (fun q => (q.1, { steps := 1 } + p.2 + q.2)) (restSem p.1)) budget := by
  have hLoMax : lo ≤ maxAddr := Nat.le_trans hOk.hLoHp hOk.hHpMax
  have hCodeW : CodeAt prog fnId (basePC + 2)
      (compileStmt (basePC + 2) (.whileNeq nLocals (nLocals + 1)
        (bodyStmt ;; .load nLocals cond 1 ;; .const (nLocals + 1) 0))) := by
    unfold compileWhileTrue at hCode
    simpa [stmtCodeLen, Nat.add_assoc] using Stmt.CodeAt_seq_right (Stmt.CodeAt_seq_right hCode)
  have hBrFetch := Stmt.CodeAt_whileNeq_branch hCodeW
  have hBodyAll := Stmt.CodeAt_whileNeq_body hCodeW
  have hReloadCode : CodeAt prog fnId (basePC + 3 + stmtCodeLen bodyStmt)
      (compileStmt (basePC + 3 + stmtCodeLen bodyStmt)
        (.load nLocals cond 1 ;; .const (nLocals + 1) 0)) := by
    simpa [Nat.add_assoc] using Stmt.CodeAt_seq_right hBodyAll
  have hBackJmp := Stmt.CodeAt_whileNeq_backJmp hCodeW
  have hDetBr := DetReach.step_brEq (W := W) (w := w) (maxAddr := maxAddr)
    (maxCallDepth := maxCallDepth) (maxAnsWords := maxAnsWords)
    (by rw [hOk.hFn, hOk.hPC]; exact hBrFetch) hOk.hCS
    (le_trans3 (Nat.le_add_right _ 8) hOk.hDisj hLoMax)
    (fp_off_le hOk.hDisj hLoMax (by decide))
  have hTgt : (if st.reg nLocals = st.reg (nLocals + 1) then
      basePC + 2 + stmtCodeLen (bodyStmt ;; .load nLocals cond 1 ;; .const (nLocals + 1) 0) + 2
      else st.pc + 1) = basePC + 3 := by
    rw [hR0, hR1, hOk.hPC]; simp
  have hOk1 : FunStateOk w fnId (basePC + 3) nLocals lo maxAddr maxCallDepth
      { st with pc := if st.reg nLocals = st.reg (nLocals + 1) then
          basePC + 2 + stmtCodeLen (bodyStmt ;; .load nLocals cond 1 ;; .const (nLocals + 1) 0) + 2
          else st.pc + 1, steps := st.steps + 1 } env :=
    { hOk with hPC := hTgt }
  have hMultBud : 6 ≤ stepMult * budget.steps :=
    Nat.le_trans hMult (Nat.le_mul_of_pos_right _ hSteps)
  have h1 : JointReach (W := W) w prog fnId (basePC + 3 + stmtCodeLen bodyStmt)
      nLocals lo maxAddr maxCallDepth maxAnsWords stepMult 3 st
      (fOptMap (fun (e, c) => (e, { steps := 1 } + c)) (bodySem env)) budget :=
    JointReach.pre_det (slack0 := 3) (slack1 := 0) (d := 1) (extraF := 1)
      hSteps (Nat.le_trans (by decide : 1 + 3 ≤ 6) hMultBud)
      (by rw [Nat.one_mul]; exact Nat.le_trans (by decide) hMult)
      hDetBr (RegionPreserved.refl _ _ _ _) (hBody _ hOk1 rfl rfl rfl rfl rfl)
  have hBind := JointReach.bind_mid (d := 3) (slack1 := 0) (slack2 := 2) (by decide) h1
    (fun st2 env1 c1 hMem hCle hp2 => by
      have hMem0 : ∃ c0, c1 = { steps := 1 } + c0 ∧ some (env1, c0) ∈ support (bodySem env) := by
        unfold fOptMap at hMem
        rw [mem_support_bind_iff] at hMem
        rcases hMem with ⟨x, hx, hEq⟩
        cases x with
        | none => simp at hEq
        | some p =>
            simp only [support_pure, Set.mem_singleton_iff, Option.some.injEq, Prod.mk.injEq] at hEq
            rcases hEq with ⟨rfl, rfl⟩
            exact ⟨p.2, rfl, hx⟩
      rcases hMem0 with ⟨c0, rfl, hMem0⟩
      rcases hNextBool env1 c0 hMem0 with ⟨⟨b1, hb1⟩, hRestSl⟩
      have hOk2 : FunStateOk w fnId (basePC + 3 + stmtCodeLen bodyStmt) nLocals lo maxAddr
          maxCallDepth st2 env1 := hp2.toStateOk hOk
      have hRel := detReach_loadBoolCond (W := W) (maxAnsWords := maxAnsWords)
        (CompileOps.fits_of_lt_pow32 hw (lt_pow32_of_le_255 (by decide)))
        hcond hReloadCode hOk2 hb1
      rcases hRel with ⟨hFnR, hPCR, hFpR, hHpR, hCSR, hB0R, hRR0, hRR1, hRegR, hFrR, hDetR⟩
      have hJmpFetch : fetchInstr prog fnId (basePC + 3 + stmtCodeLen bodyStmt + 2) =
          some (.jmp (basePC + 2)) := by
        have hlen : stmtCodeLen (bodyStmt ;; .load nLocals cond 1 ;; .const (nLocals + 1) 0) =
            stmtCodeLen bodyStmt + 2 := by simp [stmtCodeLen]
        rw [hlen] at hBackJmp
        simpa [Nat.add_assoc] using hBackJmp
      have hDetJ := DetReach.step_jmp (W := W) (w := w) (maxAddr := maxAddr)
        (maxCallDepth := maxCallDepth) (maxAnsWords := maxAnsWords)
        (hFnR ▸ hPCR ▸ hJmpFetch)
        (hFpR ▸ add_le_left (le_trans3 (Nat.le_add_right _ 8) hOk2.hDisj (Nat.le_trans hOk2.hLoHp hOk2.hHpMax)))
        (hCSR ▸ hOk2.hCS)
      let st3 := { detRun [.load nLocals cond 1, .const (nLocals + 1) 0] st2 with
        pc := basePC + 2, steps := (detRun [.load nLocals cond 1, .const (nLocals + 1) 0] st2).steps + 1 }
      have hOk3 : FunStateOk w fnId (basePC + 2) nLocals lo maxAddr maxCallDepth st3 env1 :=
        { hFn := hFnR, hPC := rfl, hDisj := hFpR ▸ hOk2.hDisj, hLoHp := hHpR ▸ hOk2.hLoHp,
          hHpMax := hHpR ▸ hOk2.hHpMax, hFitMax := hOk2.hFitMax,
          hCS := hCSR ▸ hOk2.hCS, hFrame := hFrR }
      refine ⟨hRestSl, st3, DetReach.trans hDetR hDetJ, hRegR, ?_⟩
      exact hRest st3 env1 c0 hMem0 hCle hOk3 (hFpR.trans hp2.hfp) (hCSR.trans hp2.hcs)
        (hB0R.trans hp2.hb0) (hHpR ▸ hp2.hHpLo)
        (by have h := hp2.hHpHi; dsimp only [st3]; rw [hHpR]; change st2.hp - st.hp ≤ 0 + c0.heap at h; rwa [Nat.zero_add] at h)
        (RegionPreserved.trans hp2.hHpLo hp2.hReg (hp2.hfp ▸ hRegR))
        ⟨b1, hb1, hRR0, hRR1⟩)
  simpa only [Nat.zero_add] using by
    convert hBind using 1
    unfold fOptBind fOptMap
    simp only [bind_assoc]
    congr 1; funext x; cases x with
    | none => simp
    | some p => simp only [pure_bind]

private theorem jointReach_whileTrue_exit
    {ι : Type} {W : OracleSpec ι} [BitCodec W.Domain] [BitCodec (Σ q : W.Domain, W.Range q)]
    {w fnId basePC nLocals lo maxAddr maxCallDepth maxAnsWords stepMult cond : Nat}
    {prog : VMProg} {bodyStmt : Stmt} {st : VMState} {env : FEnv} {budget : FCost}
    (hMult : 3 ≤ stepMult)
    (hCode : CodeAt prog fnId basePC (compileStmt basePC (compileWhileTrue nLocals cond bodyStmt)))
    (hOk : FunStateOk w fnId (basePC + 2) nLocals lo maxAddr maxCallDepth st env)
    (hR0 : st.reg nLocals = 0) (hR1 : st.reg (nLocals + 1) = 0)
    (hSteps : 1 ≤ budget.steps) :
    JointReach (W := W) w prog fnId (basePC + stmtCodeLen (compileWhileTrue nLocals cond bodyStmt))
      nLocals lo maxAddr maxCallDepth maxAnsWords stepMult 2 st
      (pure (some (env, { steps := 1 }))) budget := by
  have hLoMax : lo ≤ maxAddr := Nat.le_trans hOk.hLoHp hOk.hHpMax
  have hCodeW : CodeAt prog fnId (basePC + 2)
      (compileStmt (basePC + 2) (.whileNeq nLocals (nLocals + 1)
        (bodyStmt ;; .load nLocals cond 1 ;; .const (nLocals + 1) 0))) := by
    unfold compileWhileTrue at hCode
    simpa [stmtCodeLen, Nat.add_assoc] using Stmt.CodeAt_seq_right (Stmt.CodeAt_seq_right hCode)
  have hBrFetch := Stmt.CodeAt_whileNeq_branch hCodeW
  have hDetBr := DetReach.step_brEq (W := W) (w := w) (maxAddr := maxAddr)
    (maxCallDepth := maxCallDepth) (maxAnsWords := maxAnsWords)
    (by rw [hOk.hFn, hOk.hPC]; exact hBrFetch) hOk.hCS
    (le_trans3 (Nat.le_add_right _ 8) hOk.hDisj hLoMax)
    (fp_off_le hOk.hDisj hLoMax (by decide))
  have hExitPC : (if st.reg nLocals = st.reg (nLocals + 1) then
      basePC + 2 + stmtCodeLen (bodyStmt ;; .load nLocals cond 1 ;; .const (nLocals + 1) 0) + 2
      else st.pc + 1) = basePC + stmtCodeLen (compileWhileTrue nLocals cond bodyStmt) := by
    rw [hR0, hR1, CompileOps.stmtCodeLen_compileWhileTrue]
    simp only [↓reduceIte, stmtCodeLen, Nat.add_assoc]
    congr 1; rw [Nat.add_comm 2, Nat.add_assoc (stmtCodeLen bodyStmt)]
  set st1 : VMState := { st with
    pc := if st.reg nLocals = st.reg (nLocals + 1) then
      basePC + 2 + stmtCodeLen (bodyStmt ;; .load nLocals cond 1 ;; .const (nLocals + 1) 0) + 2
      else st.pc + 1,
    steps := st.steps + 1 }
  exact JointReach.of_det (W := W) (st' := st1) (slack := 2) (stepB := 1) (c := { steps := 1 })
    (by exact ⟨hSteps, Nat.zero_le _, Nat.zero_le _, Nat.zero_le _⟩)
    (by dsimp only; rw [Nat.mul_one]; exact hMult) hOk.hFn hExitPC hOk.hHpMax (RegionPreserved.refl _ _ _ _) hOk.hFrame hDetBr

private theorem detRun_compileCallArgs
    {w nLocals lo maxAddr : Nat} {frameOff : Nat}
    (args : List FVar) (idx : Nat) (st : VMState) (env : FEnv)
    (hDisj : st.fp + frameOff + idx + args.length ≤ lo)
    (hFrOff : nLocals ≤ frameOff)
    (hLoHp : lo ≤ st.hp) (hHpMax : st.hp ≤ maxAddr)
    (hArgs : ∀ a ∈ args, a < nLocals)
    (hFrame : FrameRel w st.mem st.fp lo st.hp nLocals env) :
    let code := compileCallArgs frameOff idx args
    let st1 := detRun code st
    detRunSafe w maxAddr code st ∧
    detRunBulk code st = 0 ∧ detRunHeap code st = 0 ∧
    st1.fp = st.fp ∧ st1.hp = st.hp ∧ st1.callStack = st.callStack ∧ st1.bank0 = st.bank0 ∧
    RegionPreserved (st.fp + frameOff + idx) lo st.hp st.mem st1.mem ∧
    (∀ i < nLocals, st1.reg i = st.reg i) ∧
    (∀ k < idx, st1.reg (frameOff + k) = st.reg (frameOff + k)) ∧
    (∀ i (hi : i < args.length), st1.reg (frameOff + idx + i) = st.reg args[i]) ∧
    FrameRel w st1.mem st1.fp lo st1.hp nLocals env := by
  induction args generalizing idx st with
  | nil =>
      refine ⟨trivial, rfl, rfl, rfl, rfl, rfl, rfl, RegionPreserved.refl _ _ _ _,
        fun _ _ => rfl, fun _ _ => rfl, fun _ hi => by simp at hi, hFrame⟩
  | cons a rest ih =>
      simp only [List.length_cons] at hDisj
      have ha : (a : Nat) < nLocals := hArgs a (by simp)
      have hRestArgs : ∀ x ∈ rest, x < nLocals := fun x hx => hArgs x (by simp [hx])
      have hLoMax : lo ≤ maxAddr := Nat.le_trans hLoHp hHpMax
      have hSlotLtLo : st.fp + (frameOff + idx) < lo := by
        rw [← Nat.add_assoc]
        exact Nat.lt_of_lt_of_le (Nat.lt_of_lt_of_le (Nat.lt_succ_self _)
          (Nat.add_le_add_left (Nat.succ_le_succ (Nat.zero_le rest.length)) _)) hDisj
      have hSlotLeMax : st.fp + (frameOff + idx) ≤ maxAddr :=
        Nat.le_trans (Nat.le_of_lt hSlotLtLo) hLoMax
      have hVarLtSlot : ∀ v < nLocals, st.fp + v < st.fp + (frameOff + idx) := fun v hv =>
        Nat.add_lt_add_left (Nat.lt_of_lt_of_le hv (Nat.le_trans hFrOff (Nat.le_add_right _ _))) st.fp
      have hSafe1 : detSafe1 w maxAddr st (.mov (frameOff + idx) a) :=
        ⟨hSlotLeMax, Nat.le_trans (Nat.le_of_lt (hVarLtSlot a ha)) hSlotLeMax⟩
      let stA := detStep1 st (.mov (frameOff + idx) a)
      have hRegA : RegionPreserved (st.fp + frameOff + idx) lo st.hp st.mem stA.mem := by
        simp only [stA, detStep1, VMState.setReg]
        refine ⟨fun x hx => Function.update_of_ne (Nat.ne_of_lt (Nat.add_assoc st.fp frameOff idx ▸ hx)) _ _,
                fun x hx1 _ => Function.update_of_ne (Nat.ne_of_gt (Nat.lt_of_lt_of_le hSlotLtLo hx1)) _ _⟩
      have hFrA : FrameRel w stA.mem stA.fp lo stA.hp nLocals env := by
        simp only [stA, detStep1, VMState.setReg]
        refine FrameRel.mono_heap hFrame (le_refl _)
          (fun x hx1 _ => Function.update_of_ne (Nat.ne_of_gt (Nat.lt_of_lt_of_le hSlotLtLo hx1)) _ _)
          (fun i hi => Function.update_of_ne (Nat.ne_of_lt (hVarLtSlot i hi)) _ _)
      have hDisj' : stA.fp + frameOff + (idx + 1) + rest.length ≤ lo := by
        simp only [stA, detStep1, VMState.setReg]
        rw [Nat.add_comm rest.length 1, ← Nat.add_assoc, Nat.add_assoc (st.fp + frameOff) idx 1] at hDisj
        exact hDisj
      have hIH := ih (idx + 1) stA hDisj'
        (by simp [stA, detStep1, VMState.setReg]; exact hLoHp)
        (by simp [stA, detStep1, VMState.setReg]; exact hHpMax) hRestArgs hFrA
      rcases hIH with ⟨hSafeR, hBkR, hHpR, hFpR, hHpEqR, hCSR, hB0R, hRegR, hLocR, hPreR, hArgR, hFrR⟩
      refine ⟨⟨hSafe1, hSafeR⟩, ?_, ?_, hFpR, hHpEqR, hCSR, hB0R, ?_, ?_, ?_, ?_, hFrR⟩
      · dsimp only [compileCallArgs, detRunBulk, CompileOps.detBulk1]; rw [Nat.zero_add]; exact hBkR
      · dsimp only [compileCallArgs, detRunHeap, CompileOps.detHeap1]; rw [Nat.zero_add]; exact hHpR
      · refine ⟨fun x hx => ?_, fun x hx1 hx2 => ?_⟩
        · dsimp only [compileCallArgs, detRun]
          have hx' : x < stA.fp + frameOff + (idx + 1) := by
            simp only [stA, detStep1, VMState.setReg]
            exact Nat.lt_of_lt_of_le hx (Nat.add_le_add_left (Nat.le_succ idx) _)
          rw [hRegR.1 x hx', hRegA.1 x hx]
        · dsimp only [compileCallArgs, detRun]
          rw [hRegR.2 x hx1 (by simp [stA, detStep1, VMState.setReg]; exact hx2), hRegA.2 x hx1 hx2]
      · intro i hi
        dsimp only [compileCallArgs, detRun]
        rw [hLocR i hi]
        simp only [stA, detStep1, VMState.reg, VMState.setReg,
          Function.update_of_ne (Nat.ne_of_lt (hVarLtSlot i hi))]
      · intro k hk
        dsimp only [compileCallArgs, detRun]
        have h1 := hPreR k (Nat.lt_succ_of_lt hk)
        rw [h1]
        simp only [stA, detStep1, VMState.reg, VMState.setReg,
          Function.update_of_ne (Nat.ne_of_lt (Nat.add_lt_add_left (Nat.add_lt_add_left hk frameOff) st.fp))]
      · intro i hi
        dsimp only [compileCallArgs, detRun]
        cases i with
        | zero =>
            simp only [Nat.add_zero, List.getElem_cons_zero]
            have h1 := hPreR idx (Nat.lt_succ_self idx)
            rw [h1]; simp only [stA, detStep1, VMState.reg, VMState.setReg, Function.update_self]
        | succ j =>
            simp only [List.getElem_cons_succ]
            have hj : j < rest.length := Nat.lt_of_succ_lt_succ hi
            have h1 := hArgR j hj
            have heq : frameOff + idx + (j + 1) = frameOff + (idx + 1) + j := by
              rw [Nat.add_comm j 1, ← Nat.add_assoc, Nat.add_assoc frameOff idx 1]
            rw [heq, h1]
            have hr : (rest[j]'hj : Nat) < nLocals := hRestArgs _ (List.getElem_mem _)
            simp only [stA, detStep1, VMState.reg, VMState.setReg]
            exact Function.update_of_ne (Nat.ne_of_lt (hVarLtSlot _ hr)) _ _

private theorem detRun_initUnitLocals
    {w lo maxAddr : Nat} (arity k : Nat) (st : VMState)
    (hFitLo : Fits w lo)
    (hDisj : st.fp + arity + k ≤ lo) (hLoHp : lo ≤ st.hp) (hHpMax : st.hp ≤ maxAddr) :
    let code := (List.range k).map (fun j => VMInstr.const (arity + j) lo)
    let st1 := detRun code st
    detRunSafe w maxAddr code st ∧
    detRunBulk code st = 0 ∧ detRunHeap code st = 0 ∧
    st1.fp = st.fp ∧ st1.hp = st.hp ∧ st1.callStack = st.callStack ∧ st1.bank0 = st.bank0 ∧
    RegionPreserved st.fp lo st.hp st.mem st1.mem ∧
    (∀ i < arity, st1.reg i = st.reg i) ∧
    (∀ j < k, st1.reg (arity + j) = lo) := by
  induction k generalizing arity st with
  | zero =>
      refine ⟨trivial, rfl, rfl, rfl, rfl, rfl, rfl, RegionPreserved.refl _ _ _ _,
        fun _ _ => rfl, fun _ hj => absurd hj (Nat.not_lt_zero _)⟩
  | succ k ih =>
      have hMap : (List.range (k + 1)).map (fun j => VMInstr.const (arity + j) lo) =
          .const arity lo :: (List.range k).map (fun j => VMInstr.const (arity + 1 + j) lo) := by
        rw [List.range_succ_eq_map, List.map_cons, List.map_map, Nat.add_zero]
        congr 1; apply List.map_congr_left; intro j _
        simp [Function.comp, Nat.add_assoc, Nat.add_comm 1]
      rw [hMap]
      have hArLtLo : st.fp + arity < lo :=
        Nat.lt_of_lt_of_le (Nat.lt_of_lt_of_le (Nat.lt_succ_self _)
          (Nat.add_le_add_left (Nat.succ_le_succ (Nat.zero_le k)) _)) hDisj
      have hSafe1 : detSafe1 w maxAddr st (.const arity lo) :=
        ⟨hFitLo, le_trans3 (Nat.le_of_lt hArLtLo) hLoHp hHpMax⟩
      let stA := detStep1 st (.const arity lo)
      have hRegA : RegionPreserved st.fp lo st.hp st.mem stA.mem := by
        simp only [stA, detStep1, VMState.setReg]
        refine ⟨fun a ha => Function.update_of_ne (Nat.ne_of_lt (Nat.lt_of_lt_of_le ha (Nat.le_add_right _ _))) _ _,
                fun a ha1 _ => Function.update_of_ne (Nat.ne_of_gt (Nat.lt_of_lt_of_le hArLtLo ha1)) _ _⟩
      have hDisj' : stA.fp + (arity + 1) + k ≤ lo := by
        simp only [stA, detStep1, VMState.setReg]
        rw [Nat.add_comm k 1, ← Nat.add_assoc, Nat.add_assoc st.fp arity 1] at hDisj
        exact hDisj
      have hIH := ih (arity + 1) stA hDisj'
        (by simp [stA, detStep1, VMState.setReg]; exact hLoHp)
        (by simp [stA, detStep1, VMState.setReg]; exact hHpMax)
      rcases hIH with ⟨hSafeR, hBkR, hHpR, hFpR, hHpEqR, hCSR, hB0R, hRegR, hPreR, hSetR⟩
      refine ⟨⟨hSafe1, hSafeR⟩, ?_, ?_, hFpR, hHpEqR, hCSR, hB0R,
        RegionPreserved.trans (le_refl _) hRegA hRegR, ?_, ?_⟩
      · dsimp only [detRunBulk, CompileOps.detBulk1]; rw [Nat.zero_add]; exact hBkR
      · dsimp only [detRunHeap, CompileOps.detHeap1]; rw [Nat.zero_add]; exact hHpR
      · intro i hi
        simp only [detRun]
        rw [hPreR i (Nat.lt_succ_of_lt hi)]
        simp only [stA, detStep1, VMState.reg, VMState.setReg,
          Function.update_of_ne (Nat.ne_of_lt (Nat.add_lt_add_left hi st.fp))]
      · intro j hj
        simp only [detRun]
        cases j with
        | zero =>
            simp only [Nat.add_zero]
            rw [hPreR arity (Nat.lt_succ_self arity)]
            simp only [stA, detStep1, VMState.reg, VMState.setReg, Function.update_self]
        | succ j' =>
            have heq : arity + (j' + 1) = arity + 1 + j' := by
              rw [Nat.add_assoc arity 1 j', Nat.add_comm 1 j']
            rw [heq]; exact hSetR j' (Nat.lt_of_succ_lt_succ hj)

private theorem support_nonempty_of_nonempty
    {ι : Type} {W : OracleSpec ι} (hNE : ∀ q : W.Domain, Nonempty (W.Range q))
    {α : Type} (m : OracleComp (unifSpec + W) α) :
    ∃ x, x ∈ support m := by
  induction m using OracleComp.inductionOn with
  | pure a => exact ⟨a, by simp⟩
  | query_bind q k ih =>
      cases q with
      | inl u =>
          rcases ih ⟨0, Nat.succ_pos _⟩ with ⟨x, hx⟩
          exact ⟨x, by simp only [mem_support_bind_iff]; exact ⟨⟨0, Nat.succ_pos _⟩, by simp, hx⟩⟩
      | inr q =>
          obtain ⟨a⟩ := hNE q
          rcases ih a with ⟨x, hx⟩
          exact ⟨x, by simp only [mem_support_bind_iff]; exact ⟨a, by simp, hx⟩⟩

/-- Shared callee-invocation helper: from a `.call fnId frameOff` instruction at `(callerFn, callPC, fp0, cs0)`,
    executes `.call`, `initUnitLocals`, the callee body `JointReach`, and `.ret`, returning to
    `(callerFn, callPC + 1, fp0, cs0)` with the return value at `mem (fp0 + frameOff)`. -/
private structure CallBodyStatePost
    (w lo maxAddr stepMult callerFn callPC frameOff : Nat) (fn : FFunc)
    (st0 : VMState) (budget : FCost) (st' : VMState) (env' : FEnv) (c : FCost) : Prop where
  hc : costLe c budget
  hFn : st'.curFn = callerFn
  hPC : st'.pc = callPC + 1
  hfp : st'.fp = st0.fp
  hcs : st'.callStack = st0.callStack
  hb0 : st'.bank0 = st0.bank0
  hStLo : st0.steps ≤ st'.steps
  hStHi : st'.steps - st0.steps ≤ stepMult * c.steps + (fn.nLocals - fn.arity + 2)
  hBkLo : st0.bulkWords ≤ st'.bulkWords
  hBkHi : st'.bulkWords - st0.bulkWords ≤ c.bulk
  hQLo : st0.queries ≤ st'.queries
  hQHi : st'.queries - st0.queries ≤ c.q
  hHpLo : st0.hp ≤ st'.hp
  hHpHi : st'.hp - st0.hp ≤ c.heap
  hHpMax : st'.hp ≤ maxAddr
  hReg : RegionPreserved (st0.fp + frameOff) lo st0.hp st0.mem st'.mem
  hRet : ReprFVal w st'.mem lo st'.hp (st'.mem (st0.fp + frameOff)) (env' 0)
  hUnit : UnitAt lo st'

private theorem CallBodyStatePost.toAnd
    {w lo maxAddr stepMult callerFn callPC frameOff : Nat} {fn : FFunc}
    {st0 : VMState} {budget : FCost} {st' : VMState} {env' : FEnv} {c : FCost}
    (h : CallBodyStatePost w lo maxAddr stepMult callerFn callPC frameOff fn st0 budget st' env' c) :
    costLe c budget ∧
    st'.curFn = callerFn ∧ st'.pc = callPC + 1 ∧ st'.fp = st0.fp ∧
    st'.callStack = st0.callStack ∧ st'.bank0 = st0.bank0 ∧
    st0.steps ≤ st'.steps ∧
    st'.steps - st0.steps ≤ stepMult * c.steps + (fn.nLocals - fn.arity + 2) ∧
    st0.bulkWords ≤ st'.bulkWords ∧ st'.bulkWords - st0.bulkWords ≤ c.bulk ∧
    st0.queries ≤ st'.queries ∧ st'.queries - st0.queries ≤ c.q ∧
    st0.hp ≤ st'.hp ∧ st'.hp - st0.hp ≤ c.heap ∧ st'.hp ≤ maxAddr ∧
    RegionPreserved (st0.fp + frameOff) lo st0.hp st0.mem st'.mem ∧
    ReprFVal w st'.mem lo st'.hp (st'.mem (st0.fp + frameOff)) (env' 0) ∧
    UnitAt lo st' :=
  ⟨h.hc, h.hFn, h.hPC, h.hfp, h.hcs, h.hb0, h.hStLo, h.hStHi, h.hBkLo, h.hBkHi,
   h.hQLo, h.hQHi, h.hHpLo, h.hHpHi, h.hHpMax, h.hReg, h.hRet, h.hUnit⟩

private theorem callBody_joint
    {ι : Type} {W : OracleSpec ι} [BitCodec W.Domain] [BitCodec (Σ q : W.Domain, W.Range q)]
    {w lo maxAddr maxCallDepth maxAnsWords stepMult callerFn callPC frameOff fnId : Nat}
    {prog : VMProg} {rt : WireRTIds} {fn : FFunc}
    {st0 : VMState} {argVals : List FVal} {budget : FCost}
    {calleeSem : OracleComp (unifSpec + W) (Option (FEnv × FCost))}
    (hFnDef : prog[fnId]? = some (compileFFunc rt w lo fn))
    (hFetchCall : fetchInstr prog callerFn callPC = some (.call fnId frameOff))
    (hFn0 : st0.curFn = callerFn) (hPC0 : st0.pc = callPC)
    (hFitLo : Fits w lo) (hFitMax : Fits w maxAddr)
    (hFnLoc : 1 ≤ fn.nLocals) (hArityLe : fn.arity ≤ fn.nLocals)
    (hArityEq : argVals.length = fn.arity)
    (hDisj : st0.fp + frameOff + fn.nLocals + 8 ≤ lo)
    (hLoHp : lo ≤ st0.hp) (hHpMax : st0.hp ≤ maxAddr)
    (hCS : st0.callStack.length + 1 ≤ maxCallDepth)
    (hUnit : UnitAt lo st0)
    (hArgsRepr : ∀ i (hi : i < fn.arity),
      ReprFVal w st0.mem lo st0.hp (st0.mem (st0.fp + frameOff + i))
        (argVals[i]'(hArityEq.symm ▸ hi)))
    (hBody : ∀ st2,
      FunStateOk w fnId (fn.nLocals - fn.arity) fn.nLocals lo maxAddr maxCallDepth st2
        (mkCalleeEnv argVals) →
      st2.fp = st0.fp + frameOff → st2.hp = st0.hp →
      st2.callStack = (callerFn, callPC + 1, st0.fp) :: st0.callStack →
      st2.bank0 = st0.bank0 →
      UnitAt lo st2 →
      JointReach (W := W) w prog fnId (stmtCodeLen (compileFFuncBody rt w lo fn))
        fn.nLocals lo maxAddr maxCallDepth maxAnsWords stepMult 0 st2 calleeSem budget) :
    ∃ joint : OracleComp (unifSpec + W) (Option (VMState × FEnv × FCost)),
      (Option.map fun x => (x.2.1, x.2.2)) <$> joint = calleeSem ∧
      none ∉ support joint ∧
      (∀ st' env' c, some (st', env', c) ∈ support joint →
        CallBodyStatePost w lo maxAddr stepMult callerFn callPC frameOff fn st0 budget st' env' c) ∧
      (∀ runFuel, stepMult * budget.steps + (fn.nLocals - fn.arity + 2) ≤ runFuel →
        vmRun (W := W) w prog runFuel st0 =
          joint >>= fun
            | none => pure none
            | some (st', _, _) => vmRun (W := W) w prog (runFuel - (st'.steps - st0.steps)) st') ∧
      (∀ EndOk runFuel,
        (∀ st' env' c, some (st', env', c) ∈ support joint →
          st'.steps - st0.steps ≤ runFuel →
          RunSafeOn (W := W) w prog (LocalStepSafe (W := W) w maxAddr maxCallDepth maxAnsWords) EndOk
            (runFuel - (st'.steps - st0.steps)) st') →
        RunSafeOn (W := W) w prog (LocalStepSafe (W := W) w maxAddr maxCallDepth maxAnsWords) EndOk runFuel st0) := by
  classical
  have hLoMax : lo ≤ maxAddr := Nat.le_trans hLoHp hHpMax
  have hFpOffMax : st0.fp + frameOff ≤ maxAddr :=
    le_trans4 (Nat.le_add_right _ fn.nLocals) (Nat.le_add_right _ 8) hDisj hLoMax
  have hFp0Max : st0.fp ≤ maxAddr := add_le_left hFpOffMax
  -- Step 1: `.call fnId frameOff`
  let st1 := vmCallEnter fnId frameOff st0
  have hSafeCall : LocalStepSafe (W := W) w maxAddr maxCallDepth maxAnsWords st0 (.call fnId frameOff) :=
    ⟨hFp0Max, add_le_left hCS, ⟨hCS, hFpOffMax⟩⟩
  have hStepCall : vmStep (W := W) w prog st0 = pure (some (.running st1)) := by
    have _hFitOff : Fits w (st0.fp + frameOff) := CompileOps.fits_of_le hFpOffMax hFitMax
    simp [vmStep, hFn0, hPC0, hFetchCall, st1, vmCallEnter]
  -- Step 2: `initUnitLocals fn.arity fn.nLocals lo`
  have hBodyCode : CodeAt prog fnId 0 (compileStmt 0 (compileFFuncBody rt w lo fn)) :=
    Stmt.CodeAt_compileFunc_body hFnDef
  have hInitCode : CodeAt prog fnId 0
      (compileStmt 0 (straightStmt (initUnitLocals fn.arity fn.nLocals lo))) :=
    Stmt.CodeAt_seq_left hBodyCode
  have hInitCode' : CodeAt prog fnId 0 (initUnitLocals fn.arity fn.nLocals lo) := by
    simpa [CompileOps.compileStmt_straightStmt 0 _ (initUnitLocals_straight _ _ _)] using hInitCode
  have hInitDisj : st1.fp + fn.arity + (fn.nLocals - fn.arity) ≤ lo := by
    simp only [st1, vmCallEnter]
    rw [Nat.add_assoc, Nat.add_sub_of_le hArityLe]
    exact add_le_left hDisj
  have hInitRun := detRun_initUnitLocals (w := w) (lo := lo) (maxAddr := maxAddr)
    fn.arity (fn.nLocals - fn.arity) st1 hFitLo hInitDisj hLoHp hHpMax
  rcases hInitRun with ⟨hInitSafe, hInitBk, hInitHp, hFp2, hHp2, hCS2, hB02, hReg2, hKeepArgs, hSetUnits⟩
  have hInitEq : initUnitLocals fn.arity fn.nLocals lo =
      (List.range (fn.nLocals - fn.arity)).map (fun j => VMInstr.const (fn.arity + j) lo) := rfl
  rw [← hInitEq] at hInitSafe hInitBk hInitHp hFp2 hHp2 hCS2 hB02 hReg2 hKeepArgs hSetUnits
  obtain ⟨st2, hst2⟩ : ∃ s, s = detRun (initUnitLocals fn.arity fn.nLocals lo) st1 := ⟨_, rfl⟩
  rw [← hst2] at hFp2 hHp2 hCS2 hB02 hReg2 hKeepArgs hSetUnits
  have hDR2 := DetReach.of_detRun (W := W) (w := w) (maxAddr := maxAddr)
    (maxCallDepth := maxCallDepth) (maxAnsWords := maxAnsWords)
    (initUnitLocals fn.arity fn.nLocals lo) st1 rfl hInitCode' hInitSafe
    (by simp only [st1, vmCallEnter, List.length_cons]; exact hCS)
  rw [← hst2] at hDR2
  clear hst2 hInitSafe
  have hLenInit : (initUnitLocals fn.arity fn.nLocals lo).length = fn.nLocals - fn.arity :=
    initUnitLocals_length _ _ _
  have hDR2' : DetReach (W := W) w prog maxAddr maxCallDepth maxAnsWords st1 st2
      (fn.nLocals - fn.arity) 0 0 := by
    simpa [hLenInit, hInitBk, hInitHp] using hDR2.2.2
  have hUnit2 : UnitAt lo st2 := ⟨hHp2 ▸ hUnit.1, by rw [hReg2.2 lo (le_refl _) hUnit.1]; exact hUnit.2⟩
  have hFr2 : FrameRel w st2.mem st2.fp lo st2.hp fn.nLocals (mkCalleeEnv argVals) := by
    intro i hi
    by_cases hlt : i < fn.arity
    · have hget : mkCalleeEnv argVals i = argVals[i]'(hArityEq.symm ▸ hlt) := by
        simp [mkCalleeEnv, hArityEq, hlt]
      rw [hget]
      have hreg : st2.mem (st2.fp + i) = st0.mem (st0.fp + frameOff + i) := by
        simpa only [st1, vmCallEnter, VMState.reg] using hKeepArgs i hlt
      rw [hreg, hHp2]
      exact (hArgsRepr i hlt).agree (fun a ha1 ha2 => hReg2.2 a ha1 ha2) (le_refl _)
    · have hge : fn.arity ≤ i := Nat.le_of_not_lt hlt
      have hget : mkCalleeEnv argVals i = .unit := by
        simp [mkCalleeEnv]; rw [List.getElem?_eq_none (hArityEq.symm ▸ hge)]; rfl
      rw [hget, ReprFVal.unit_iff]
      have hreg : st2.mem (st2.fp + i) = lo := by
        have hSet := hSetUnits (i - fn.arity) (Nat.sub_lt_sub_right hge hi)
        rw [Nat.add_sub_of_le hge] at hSet
        simpa only [VMState.reg] using hSet
      rw [hreg]
      exact ⟨le_refl _, hUnit2.1, hUnit2.2⟩
  have hOk2 : FunStateOk w fnId (fn.nLocals - fn.arity) fn.nLocals lo maxAddr maxCallDepth st2
      (mkCalleeEnv argVals) :=
    { hFn := hDR2.1
      hPC := by rw [hDR2.2.1, hLenInit]; simp [st1, vmCallEnter]
      hDisj := by rw [hFp2]; simpa [st1, vmCallEnter] using hDisj
      hLoHp := hHp2 ▸ hLoHp
      hHpMax := hHp2 ▸ hHpMax
      hFitMax := hFitMax
      hCS := by rw [hCS2]; simp [st1, vmCallEnter]; exact hCS
      hFrame := hFr2 }
  -- Step 3: callee body JointReach
  have hMid := hBody st2 hOk2 (by rw [hFp2]; rfl) hHp2
    (by rw [hCS2]; simp [st1, vmCallEnter, hFn0, hPC0]) hB02 hUnit2
  rcases hMid.run with ⟨jointB, hMapB, hNoB, hSuppB, hExecB, hSafeB⟩
  -- Step 4: `.ret` from callee exit back to caller
  have hRetFetch : fetchInstr prog fnId (stmtCodeLen (compileFFuncBody rt w lo fn)) = some .ret :=
    Stmt.CodeAt_compileFunc_ret hFnDef
  let retSt : VMState → VMState := fun st3 =>
    { st3 with curFn := callerFn, pc := callPC + 1, fp := st0.fp,
               callStack := st0.callStack, steps := st3.steps + 1 }
  have hRetStepSafe : ∀ st3 env3 c3, some (st3, env3, c3) ∈ support jointB →
      LocalStepSafe (W := W) w maxAddr maxCallDepth maxAnsWords st3 .ret ∧
      vmStep (W := W) w prog st3 = pure (some (.running (retSt st3))) := by
    intro st3 env3 c3 hm
    have ⟨_, hp3⟩ := hSuppB st3 env3 c3 hm
    have hCS3 : st3.callStack = (callerFn, callPC + 1, st0.fp) :: st0.callStack := by
      rw [hp3.hcs, hCS2]; simp [st1, vmCallEnter, hFn0, hPC0]
    exact ⟨⟨by rw [hp3.hfp, hFp2]; exact hFpOffMax,
            by rw [hCS3]; simpa using hCS,
            ⟨by rw [hCS3]; simp, by rw [hCS3]; simpa using hCS⟩⟩,
           by simp [vmStep, hp3.hFn, hp3.hPC, hRetFetch, hCS3, retSt]⟩
  have hSt1 : st1.steps = st0.steps + 1 := rfl
  have hBk1 : st1.bulkWords = st0.bulkWords := rfl
  have hQ1 : st1.queries = st0.queries := rfl
  have hHp1 : st1.hp = st0.hp := rfl
  have hSubRet : ∀ (rf1 rf2 : Nat) {st3 : VMState}, st2.steps ≤ st3.steps →
      rf1 - (st2.steps - st1.steps) - (st3.steps - st2.steps) = rf2 + 1 →
      rf2 = rf1 + 1 - ((retSt st3).steps - st0.steps) ∧ (retSt st3).steps - st0.steps ≤ rf1 + 1 := by
    intro rf1 rf2 st3 h23 hRF2
    have h13 : st1.steps ≤ st3.steps := Nat.le_trans hDR2'.hStLo h23
    rw [sub_sub_sub_eq hDR2'.hStLo h23] at hRF2
    have hDiffEq : (retSt st3).steps - st0.steps = (st3.steps - st1.steps) + 2 := by
      have h01 : st0.steps ≤ st1.steps := Nat.le_succ _
      have h03 : st0.steps ≤ st3.steps := Nat.le_trans h01 h13
      dsimp only [retSt]
      rw [Nat.sub_add_comm h03, ← sub_add_sub_eq h01 h13, hSt1, Nat.add_sub_cancel_left,
        Nat.add_comm 1, Nat.add_assoc]
    rw [hDiffEq, Nat.succ_sub_succ_eq_sub, ← Nat.sub_sub, hRF2, Nat.add_sub_cancel]
    refine ⟨rfl, ?_⟩
    have hLt : (st3.steps - st1.steps) + 1 ≤ rf1 :=
      Nat.sub_ne_zero_iff_lt.mp (by rw [hRF2]; exact Nat.succ_ne_zero rf2)
    exact Nat.succ_le_succ hLt
  refine ⟨jointB >>= (fun x => match x with
    | none => pure none
    | some (st3, env3, c3) => pure (some (retSt st3, env3, c3))),
    ?_, ?_, ?_, ?_, ?_⟩
  · rw [← hMapB]
    simp only [map_eq_bind_pure_comp, bind_assoc]
    congr 1; funext x; cases x <;> rfl
  · intro hm
    simp only [mem_support_bind_iff] at hm
    rcases hm with ⟨x, hx, hkx⟩
    cases x with
    | none => exact hNoB hx
    | some p => simp at hkx
  · intro st' env' c hm
    simp only [mem_support_bind_iff] at hm
    rcases hm with ⟨x, hx, hkx⟩
    cases x with
    | none => exact absurd hx hNoB
    | some p =>
        rcases p with ⟨st3, env3, c3⟩
        simp only [support_pure, Set.mem_singleton_iff, Option.some.injEq, Prod.mk.injEq] at hkx
        rcases hkx with ⟨rfl, hEnvEq, hCEq⟩
        subst env'; subst c
        have ⟨hc3, hp3⟩ := hSuppB st3 env3 c3 hx
        have hRegAll : RegionPreserved (st0.fp + frameOff) lo st0.hp st0.mem st3.mem :=
          RegionPreserved.trans (hHp2 ▸ le_refl _) hReg2 (hFp2 ▸ hHp2 ▸ hp3.hReg)
        have hRetVal : ReprFVal w st3.mem lo st3.hp (st3.mem (st0.fp + frameOff)) (env3 0) := by
          have h0 := hp3.hFrame 0 hFnLoc
          rw [hp3.hfp, hFp2] at h0
          simpa [st1, vmCallEnter] using h0
        have hHp3Lo : st0.hp ≤ st3.hp := hHp2 ▸ hp3.hHpLo
        have hUnit3 : UnitAt lo (retSt st3) :=
          ⟨Nat.le_trans hUnit.1 hHp3Lo, by rw [hRegAll.2 lo (le_refl _) hUnit.1]; exact hUnit.2⟩
        have hSt01 : st0.steps ≤ st1.steps := Nat.le_succ _
        have hSt13Lo : st1.steps ≤ st3.steps := Nat.le_trans hDR2'.hStLo hp3.hStLo
        have hSt03Lo : st0.steps ≤ st3.steps := Nat.le_trans hSt01 hSt13Lo
        have hSt13Hi : st3.steps - st1.steps ≤ (fn.nLocals - fn.arity) + stepMult * c3.steps :=
          sub_le_add_of_le hDR2'.hStLo hp3.hStLo hDR2'.hStHi (by simpa only [Nat.add_zero] using hp3.hStHi)
        have hSt03Hi : st3.steps - st0.steps ≤ 1 + ((fn.nLocals - fn.arity) + stepMult * c3.steps) :=
          sub_le_add_of_le hSt01 hSt13Lo (by rw [hSt1, Nat.add_sub_cancel_left]) hSt13Hi
        have hStRetHi : (retSt st3).steps - st0.steps ≤ stepMult * c3.steps + (fn.nLocals - fn.arity + 2) := by
          dsimp only [retSt]
          rw [Nat.sub_add_comm hSt03Lo]
          have h1 := Nat.add_le_add_right hSt03Hi 1
          rw [Nat.add_comm 1 ((fn.nLocals - fn.arity) + stepMult * c3.steps),
            Nat.add_assoc ((fn.nLocals - fn.arity) + stepMult * c3.steps) 1 1,
            Nat.add_comm (fn.nLocals - fn.arity) (stepMult * c3.steps),
            Nat.add_assoc (stepMult * c3.steps)] at h1
          exact h1
        exact {
          hc := hc3, hFn := rfl, hPC := rfl, hfp := rfl, hcs := rfl, hb0 := hp3.hb0.trans hB02
          hStLo := Nat.le_trans hSt03Lo (Nat.le_succ _)
          hStHi := hStRetHi
          hBkLo := Nat.le_trans (hBk1 ▸ hDR2'.hBkLo) hp3.hBkLo
          hBkHi := sub_le_of_eq_zero (hBk1 ▸ hDR2'.hBkLo) hp3.hBkLo (hBk1 ▸ hDR2'.hBkHi) hp3.hBkHi
          hQLo := by rw [← hQ1, ← hDR2'.hQ]; exact hp3.hQLo
          hQHi := by rw [← hQ1, ← hDR2'.hQ]; exact hp3.hQHi
          hHpLo := hHp3Lo
          hHpHi := sub_le_of_eq_zero (hHp1 ▸ hDR2'.hHpLo) hp3.hHpLo (hHp1 ▸ hDR2'.hHpHi) hp3.hHpHi
          hHpMax := hp3.hHpMax, hReg := hRegAll, hRet := hRetVal, hUnit := hUnit3 }
  · intro runFuel hFuel
    cases hRF : runFuel with
    | zero =>
        have h2 : 2 ≤ 0 := le_trans3 (Nat.le_add_left 2 _) (Nat.le_add_left _ _) (hRF ▸ hFuel)
        exact absurd h2 (by decide)
    | succ rf1 =>
        simp only [vmRun, hStepCall, pure_bind]
        have hFuel1 : stepMult * budget.steps + (fn.nLocals - fn.arity + 1) ≤ rf1 := by
          rw [hRF] at hFuel
          exact Nat.le_of_succ_le_succ hFuel
        have hInitF : fn.nLocals - fn.arity ≤ rf1 :=
          add_le_left (add_le_right hFuel1)
        rw [hDR2'.exec rf1 hInitF]
        have hRem1 : stepMult * budget.steps + 1 ≤ rf1 - (st2.steps - st1.steps) :=
          le_sub_of_add_le_le (by
            rw [Nat.add_comm (fn.nLocals - fn.arity), Nat.add_assoc (stepMult * budget.steps),
              Nat.add_comm 1]
            exact hFuel1) hDR2'.hStHi
        have hMidF : stepMult * budget.steps ≤ rf1 - (st2.steps - st1.steps) + 0 :=
          add_le_left hRem1
        rw [hExecB (rf1 - (st2.steps - st1.steps)) hMidF]
        rw [bind_assoc]
        apply Soundness1.bind_congr_support
        intro x hx
        cases x with
        | none => simp
        | some p =>
            rcases p with ⟨st3, env3, c3⟩
            simp only [pure_bind]
            have ⟨hc3, hp3⟩ := hSuppB st3 env3 c3 hx
            have hRet := (hRetStepSafe st3 env3 c3 hx).2
            have hRetF : 1 ≤ rf1 - (st2.steps - st1.steps) - (st3.steps - st2.steps) :=
              le_sub_of_add_le_le hRem1 (Nat.le_trans (by simpa only [Nat.add_zero] using hp3.hStHi)
                (Nat.mul_le_mul_left _ hc3.1))
            cases hRF2 : rf1 - (st2.steps - st1.steps) - (st3.steps - st2.steps) with
            | zero => exact absurd (hRF2 ▸ hRetF) (by decide)
            | succ rf2 =>
                simp only [vmRun, hRet, pure_bind]
                rw [(hSubRet rf1 rf2 hp3.hStLo hRF2).1]
  · intro EndOk runFuel hCont
    cases runFuel with
    | zero => trivial
    | succ rf1 =>
        refine ⟨.call fnId frameOff, hFn0 ▸ hPC0 ▸ hFetchCall, hSafeCall, fun r? hr? => ?_⟩
        rw [hStepCall] at hr?
        simp only [support_pure, Set.mem_singleton_iff] at hr?
        subst hr?
        apply hDR2'.safe EndOk rf1
        intro _
        apply hSafeB EndOk (rf1 - (st2.steps - st1.steps))
        intro st3 env3 c3 hm _
        have ⟨_, hp3⟩ := hSuppB st3 env3 c3 hm
        have ⟨hRSafe, hRStep⟩ := hRetStepSafe st3 env3 c3 hm
        cases hRF2 : rf1 - (st2.steps - st1.steps) - (st3.steps - st2.steps) with
        | zero => trivial
        | succ rf2 =>
            refine ⟨.ret, hp3.hFn ▸ hp3.hPC ▸ hRetFetch, hRSafe, fun r? hr? => ?_⟩
            rw [hRStep] at hr?
            simp only [support_pure, Set.mem_singleton_iff] at hr?
            subst hr?
            have ⟨hSub, hLe⟩ := hSubRet rf1 rf2 hp3.hStLo hRF2
            rw [hSub]
            apply hCont (retSt st3) env3 c3
            · simp only [mem_support_bind_iff]
              exact ⟨some (st3, env3, c3), hm, by simp⟩
            · exact hLe

private theorem jointReach_call
    {ι : Type} {W : OracleSpec ι} [BitCodec W.Domain] [BitCodec (Σ q : W.Domain, W.Range q)]
    {w lo maxAddr maxCallDepth maxAnsWords stepMult callerFn basePC nLocals dst fnId : Nat}
    {prog : VMProg} {rt : WireRTIds} {fn : FFunc} {args : List FVar}
    {st : VMState} {env : FEnv} {budget : FCost}
    {calleeSem : OracleComp (unifSpec + W) (Option (FEnv × FCost))}
    (hFnDef : prog[fnId]? = some (compileFFunc rt w lo fn))
    (hCode : CodeAt prog callerFn basePC (compileStmt basePC (compileCall nLocals dst fnId args)))
    (hOk : FunStateOk w callerFn basePC nLocals lo maxAddr maxCallDepth st env)
    (hFitLo : Fits w lo) (hMult : fn.nLocals + 3 ≤ stepMult)
    (hdst : dst < nLocals) (hArgs : ∀ a ∈ args, a < nLocals)
    (hFnLoc : 1 ≤ fn.nLocals) (hArityLe : fn.arity ≤ fn.nLocals)
    (hArityEq : args.length = fn.arity)
    (hDisjC : st.fp + (nLocals + 8) + fn.nLocals + 8 ≤ lo)
    (hCS : st.callStack.length + 1 ≤ maxCallDepth)
    (hUnit : UnitAt lo st)
    (hSteps : args.length + 2 ≤ budget.steps)
    (hBody : ∀ st2,
      FunStateOk w fnId (fn.nLocals - fn.arity) fn.nLocals lo maxAddr maxCallDepth st2
        (mkCalleeEnv (args.map env)) →
      st2.fp = st.fp + (nLocals + 8) → st2.hp = st.hp →
      st2.callStack = (callerFn, basePC + args.length + 1, st.fp) :: st.callStack →
      st2.bank0 = st.bank0 →
      UnitAt lo st2 →
      JointReach (W := W) w prog fnId (stmtCodeLen (compileFFuncBody rt w lo fn))
        fn.nLocals lo maxAddr maxCallDepth maxAnsWords stepMult 0 st2 calleeSem
        (costSub budget { steps := args.length + 2 })) :
    JointReach (W := W) w prog callerFn (basePC + stmtCodeLen (compileCall nLocals dst fnId args))
      nLocals lo maxAddr maxCallDepth maxAnsWords stepMult 0 st
      (fOptMap (fun p => (Function.update env dst (p.1 0), { steps := args.length + 2 } + p.2))
        calleeSem) budget := by
  classical
  have hLoMax : lo ≤ maxAddr := Nat.le_trans hOk.hLoHp hOk.hHpMax
  have hArgsStr := compileCallArgs_straight (nLocals + 8) 0 args
  have hArgsLen := compileCallArgs_length (nLocals + 8) 0 args
  have hCodeArgs : CodeAt prog callerFn basePC (compileCallArgs (nLocals + 8) 0 args) := by
    have h := Stmt.CodeAt_seq_left hCode
    simpa [CompileOps.compileStmt_straightStmt basePC _ hArgsStr] using h
  have hCodeRest := Stmt.CodeAt_seq_right hCode
  have hLenSt : stmtCodeLen (straightStmt (compileCallArgs (nLocals + 8) 0 args)) = args.length := by
    rw [CompileOps.stmtCodeLen_straightStmt _ hArgsStr, hArgsLen]
  rw [hLenSt] at hCodeRest
  have hFetchCall : fetchInstr prog callerFn (basePC + args.length) = some (.call fnId (nLocals + 8)) := by
    have h := Stmt.CodeAt_seq_left hCodeRest 0 (by simp [compileStmt])
    simpa [compileStmt] using h
  have hFetchMov : fetchInstr prog callerFn (basePC + args.length + 1) = some (.mov dst (nLocals + 8)) := by
    have h := Stmt.CodeAt_seq_right hCodeRest 0 (by simp [compileStmt])
    simpa [compileStmt, stmtCodeLen, Nat.add_assoc] using h
  have hDisjArgs : st.fp + (nLocals + 8) + 0 + args.length ≤ lo := by
    rw [Nat.add_zero]
    exact le_trans3 (Nat.add_le_add_left (hArityEq ▸ hArityLe) _) (Nat.le_add_right _ 8) hDisjC
  have hRunArgs := detRun_compileCallArgs (w := w) (nLocals := nLocals) (lo := lo) (maxAddr := maxAddr)
    (frameOff := nLocals + 8) args 0 st env hDisjArgs (Nat.le_add_right nLocals 8)
    hOk.hLoHp hOk.hHpMax hArgs hOk.hFrame
  rcases hRunArgs with ⟨hSafeA, hBkA, hHpA, hFpA, hHpEqA, hCSA, hB0A, hRegA, hLocA, _, hPutA, hFrA⟩
  obtain ⟨st1, hst1⟩ : ∃ s, s = detRun (compileCallArgs (nLocals + 8) 0 args) st := ⟨_, rfl⟩
  rw [← hst1] at hFpA hHpEqA hCSA hB0A hRegA hLocA hPutA hFrA
  have hDRA := DetReach.of_detRun (W := W) (w := w) (maxAddr := maxAddr)
    (maxCallDepth := maxCallDepth) (maxAnsWords := maxAnsWords)
    (compileCallArgs (nLocals + 8) 0 args) st hOk.hFn (hOk.hPC ▸ hCodeArgs) hSafeA hOk.hCS
  rw [← hst1] at hDRA
  clear hst1 hSafeA
  have hUnit1 : UnitAt lo st1 := ⟨hHpEqA ▸ hUnit.1, by rw [hRegA.2 lo (le_refl _) hUnit.1]; exact hUnit.2⟩
  have hArgsRepr1 : ∀ i (hi : i < fn.arity),
      ReprFVal w st1.mem lo st1.hp (st1.mem (st1.fp + (nLocals + 8) + i))
        ((args.map env)[i]'(by simp [hArityEq, hi])) := by
    intro i hi
    have hiA : i < args.length := hArityEq.symm ▸ hi
    have hreg := hPutA i hiA
    simp only [Nat.add_zero] at hreg
    have hmem : st1.mem (st1.fp + (nLocals + 8) + i) = st.mem (st.fp + args[i]'hiA) := by
      simpa [VMState.reg, Nat.add_assoc] using hreg
    rw [hmem, List.getElem_map, hHpEqA]
    exact (hOk.hFrame (args[i]'hiA) (hArgs _ (List.getElem_mem _))).agree
      (fun a ha1 ha2 => hRegA.2 a ha1 ha2) (le_refl _)
  have hCB := callBody_joint (W := W) (w := w) (lo := lo) (maxAddr := maxAddr)
    (maxCallDepth := maxCallDepth) (maxAnsWords := maxAnsWords) (stepMult := stepMult)
    (callerFn := callerFn) (callPC := basePC + args.length) (frameOff := nLocals + 8)
    (fnId := fnId) (st0 := st1) (argVals := args.map env)
    (budget := costSub budget { steps := args.length + 2 })
    hFnDef hFetchCall hDRA.1 (by rw [hDRA.2.1, hOk.hPC, hArgsLen])
    hFitLo hOk.hFitMax hFnLoc hArityLe (by simp [hArityEq])
    (hFpA ▸ hDisjC) (hHpEqA ▸ hOk.hLoHp) (hHpEqA ▸ hOk.hHpMax) (hCSA ▸ hCS) hUnit1 hArgsRepr1
    (fun st2 hOk2 hFp2 hHp2 hCS2 hB02 hUnit2 =>
      hBody st2 hOk2 (hFp2.trans (by rw [hFpA])) (hHp2.trans hHpEqA)
        (hCS2.trans (by rw [hFpA, hCSA])) (hB02.trans hB0A) hUnit2)
  rcases hCB with ⟨jointC, hMapC, hNoC, hSuppC, hExecC, hSafeC⟩
  -- Key step-overhead bound: args.length + (fn.nLocals - fn.arity + 2) + 1 ≤ stepMult * (args.length + 2)
  have hMultPos : 1 ≤ stepMult := le_trans3 (by decide : 1 ≤ 3) (Nat.le_add_left 3 _) hMult
  have hOverheadLe : args.length + (fn.nLocals - fn.arity + 2) + 1 ≤ stepMult * (args.length + 2) := by
    have h1 : args.length ≤ stepMult * args.length := Nat.le_mul_of_pos_left _ hMultPos
    have h2 : fn.nLocals - fn.arity + 3 ≤ stepMult * 2 :=
      le_trans3 (Nat.add_le_add_right (Nat.sub_le _ _) 3) hMult
        (Nat.le_mul_of_pos_right _ (by decide : 1 ≤ 2))
    rw [Nat.mul_add, Nat.add_assoc args.length, Nat.add_assoc (fn.nLocals - fn.arity)]
    exact Nat.add_le_add h1 h2
  -- Post step: `.mov dst (nLocals + 8)`
  let finSt : VMState → VMState := fun st3 => detStep1 st3 (.mov dst (nLocals + 8))
  have hDetMov : ∀ st3 env3 c3, some (st3, env3, c3) ∈ support jointC →
      DetReach (W := W) w prog maxAddr maxCallDepth maxAnsWords st3 (finSt st3) 1 0 0 := by
    intro st3 env3 c3 hm
    have hP3 := hSuppC st3 env3 c3 hm
    have hF3 : st3.fp = st.fp := hP3.hfp.trans hFpA
    have hDet := DetReach.step_one (W := W) (w := w) (maxAddr := maxAddr)
      (maxCallDepth := maxCallDepth) (maxAnsWords := maxAnsWords)
      (hP3.hFn ▸ hP3.hPC ▸ hFetchMov)
      (by exact ⟨hF3 ▸ fp_var_le hOk.hDisj hLoMax hdst,
                 hF3 ▸ fp_off_le hOk.hDisj hLoMax (by decide)⟩)
      (by rw [hP3.hcs, hCSA]; exact hOk.hCS)
    simpa [CompileOps.detBulk1, CompileOps.detHeap1] using hDet
  have hEndPC : basePC + args.length + 1 + 1 =
      basePC + stmtCodeLen (compileCall nLocals dst fnId args) := by
    rw [stmtCodeLen_compileCall, Nat.add_assoc basePC, Nat.add_assoc basePC]
  have hSt1Lo : st.steps ≤ st1.steps := hDRA.2.2.hStLo
  have hSt1Hi : st1.steps - st.steps ≤ args.length := hArgsLen ▸ hDRA.2.2.hStHi
  refine ⟨⟨jointC >>= (fun x => match x with
    | none => pure none
    | some (st3, env3, c3) =>
        pure (some (finSt st3, Function.update env dst (env3 0), { steps := args.length + 2 } + c3))),
    ?_, ?_, ?_, ?_, ?_⟩⟩
  · unfold fOptMap
    rw [← hMapC]
    simp only [map_eq_bind_pure_comp, bind_assoc, pure_bind, Function.comp_apply]
    congr 1; funext x; cases x <;> rfl
  · intro hm
    rw [mem_support_bind_iff] at hm
    rcases hm with ⟨x, hx, hkx⟩
    cases x with
    | none => exact hNoC hx
    | some p => simp at hkx
  · intro st' env' c' hm
    rw [mem_support_bind_iff] at hm
    rcases hm with ⟨x, hx, hkx⟩
    cases x with
    | none => exact absurd hx hNoC
    | some p =>
        rcases p with ⟨st3, env3, c3⟩
        simp only [support_pure, Set.mem_singleton_iff, Option.some.injEq, Prod.mk.injEq] at hkx
        rcases hkx with ⟨rfl, rfl, rfl⟩
        have hP3 := hSuppC st3 env3 c3 hx
        have hF3 : st3.fp = st.fp := hP3.hfp.trans hFpA
        have hReg13 : RegionPreserved (st.fp + (nLocals + 8)) lo st.hp st.mem st3.mem := by
          refine ⟨fun a ha => ?_, fun a ha1 ha2 => ?_⟩
          · rw [hP3.hReg.1 a (hFpA ▸ ha), hRegA.1 a (Nat.add_zero _ ▸ ha)]
          · rw [hP3.hReg.2 a ha1 (hHpEqA ▸ ha2), hRegA.2 a ha1 ha2]
        have hDstLtLo : st.fp + dst < lo :=
          Nat.lt_of_lt_of_le (Nat.add_lt_add_left (lt_add_const hdst) st.fp) (Nat.add_assoc st.fp nLocals 8 ▸ hOk.hDisj)
        have hRegFin : RegionPreserved st.fp lo st.hp st.mem (finSt st3).mem := by
          simp only [finSt, detStep1, VMState.setReg, hF3]
          refine ⟨fun a ha => ?_, fun a ha1 ha2 => ?_⟩
          · rw [Function.update_of_ne (Nat.ne_of_lt (Nat.lt_of_lt_of_le ha (Nat.le_add_right _ _))),
              hReg13.1 a (Nat.lt_of_lt_of_le ha (Nat.le_add_right _ _))]
          · rw [Function.update_of_ne (Nat.ne_of_gt (Nat.lt_of_lt_of_le hDstLtLo ha1)),
              hReg13.2 a ha1 ha2]
        have hFrFin : FrameRel w (finSt st3).mem (finSt st3).fp lo (finSt st3).hp nLocals
            (Function.update env dst (env3 0)) := by
          simp only [finSt, detStep1, VMState.setReg, hF3]
          apply FrameRel.update_with_heap hOk.hFrame (hHpEqA ▸ hP3.hHpLo)
          · intro a ha1 ha2
            rw [Function.update_of_ne (Nat.ne_of_gt (Nat.lt_of_lt_of_le hDstLtLo ha1)), hReg13.2 a ha1 ha2]
          · intro i hi hne
            rw [Function.update_of_ne (add_ne_add_const hne),
              hReg13.1 (st.fp + i) (Nat.add_lt_add_left (lt_add_const hi) st.fp)]
          · rw [Function.update_self]
          · have hRet3' : ReprFVal w st3.mem lo st3.hp (st3.reg (nLocals + 8)) (env3 0) := by
              have hR := hP3.hRet; rw [hFpA] at hR; simpa [VMState.reg, hF3] using hR
            exact hRet3'.update_outside (Or.inl hDstLtLo)
        have hBk1Lo : st.bulkWords ≤ st1.bulkWords := hDRA.2.2.hBkLo
        have hBk1Hi : st1.bulkWords - st.bulkWords ≤ 0 := hBkA ▸ hDRA.2.2.hBkHi
        have hQ1Eq : st1.queries = st.queries := hDRA.2.2.hQ
        have hHp1Lo : st.hp ≤ st1.hp := hDRA.2.2.hHpLo
        have hHp1Hi : st1.hp - st.hp ≤ 0 := hHpA ▸ hDRA.2.2.hHpHi
        have hSt03Lo : st.steps ≤ st3.steps := Nat.le_trans hSt1Lo hP3.hStLo
        have hSt03Hi : st3.steps - st.steps ≤ args.length + (stepMult * c3.steps + (fn.nLocals - fn.arity + 2)) :=
          sub_le_add_of_le hSt1Lo hP3.hStLo hSt1Hi hP3.hStHi
        have hStFinHi : (finSt st3).steps - st.steps ≤ stepMult * ((args.length + 2) + c3.steps) + 0 := by
          simp only [finSt, detStep1, VMState.setReg, Nat.add_zero]
          rw [Nat.sub_add_comm hSt03Lo, Nat.mul_add]
          have h1 := Nat.add_le_add_right hSt03Hi 1
          have hRe : args.length + (stepMult * c3.steps + (fn.nLocals - fn.arity + 2)) + 1 =
              (args.length + (fn.nLocals - fn.arity + 2) + 1) + stepMult * c3.steps := by
            rw [Nat.add_comm (stepMult * c3.steps), ← Nat.add_assoc args.length,
              Nat.add_right_comm _ (stepMult * c3.steps) 1]
          rw [hRe] at h1
          exact Nat.le_trans h1 (Nat.add_le_add_right hOverheadLe _)
        refine ⟨CompileOps.costLe_add_of_le_sub
            ⟨hSteps, Nat.zero_le _, Nat.zero_le _, Nat.zero_le _⟩ hP3.hc,
          { hFn := by simp [finSt, detStep1, VMState.setReg, hP3.hFn]
            hPC := by simp [finSt, detStep1, VMState.setReg, hP3.hPC, hEndPC]
            hfp := by simp [finSt, detStep1, VMState.setReg, hF3]
            hcs := by simp [finSt, detStep1, VMState.setReg, hP3.hcs, hCSA]
            hb0 := by simp [finSt, detStep1, VMState.setReg, hP3.hb0, hB0A]
            hStLo := Nat.le_trans hSt03Lo (Nat.le_succ _)
            hStHi := hStFinHi
            hBkLo := Nat.le_trans hBk1Lo hP3.hBkLo
            hBkHi := by
              simp only [finSt, detStep1, VMState.setReg]
              change st3.bulkWords - st.bulkWords ≤ 0 + c3.bulk
              rw [Nat.zero_add]; exact sub_le_of_eq_zero hBk1Lo hP3.hBkLo hBk1Hi hP3.hBkHi
            hQLo := hQ1Eq ▸ hP3.hQLo
            hQHi := by
              simp only [finSt, detStep1, VMState.setReg]
              change st3.queries - st.queries ≤ 0 + c3.q
              rw [Nat.zero_add, ← hQ1Eq]; exact hP3.hQHi
            hHpLo := Nat.le_trans hHp1Lo hP3.hHpLo
            hHpHi := by
              simp only [finSt, detStep1, VMState.setReg]
              change st3.hp - st.hp ≤ 0 + c3.heap
              rw [Nat.zero_add]; exact sub_le_of_eq_zero hHp1Lo hP3.hHpLo hHp1Hi hP3.hHpHi
            hHpMax := by simp [finSt, detStep1, VMState.setReg, hP3.hHpMax]
            hReg := hRegFin
            hFrame := hFrFin }⟩
  · intro runFuel hFuel
    have hFuel0 : stepMult * budget.steps ≤ runFuel := by simpa only [Nat.add_zero] using hFuel
    have hBudDecomp : stepMult * (args.length + 2) +
        stepMult * (budget.steps - (args.length + 2)) = stepMult * budget.steps := by
      rw [← Nat.mul_add, Nat.add_sub_of_le hSteps]
    have hTotFuel : args.length + (stepMult * (budget.steps - (args.length + 2)) +
        (fn.nLocals - fn.arity + 2) + 1) ≤ runFuel := by
      have h1 : args.length + (stepMult * (budget.steps - (args.length + 2)) +
          (fn.nLocals - fn.arity + 2) + 1) =
          (args.length + (fn.nLocals - fn.arity + 2) + 1) +
          stepMult * (budget.steps - (args.length + 2)) := by
        rw [Nat.add_comm (stepMult * (budget.steps - (args.length + 2))) (fn.nLocals - fn.arity + 2),
          Nat.add_assoc (fn.nLocals - fn.arity + 2),
          Nat.add_comm (stepMult * (budget.steps - (args.length + 2))) 1,
          ← Nat.add_assoc (fn.nLocals - fn.arity + 2) 1,
          ← Nat.add_assoc args.length, ← Nat.add_assoc args.length]
      rw [h1]
      exact le_trans3 (Nat.add_le_add_right hOverheadLe _) (Nat.le_of_eq hBudDecomp) hFuel0
    rw [hDRA.2.2.exec runFuel (hArgsLen.symm ▸ add_le_left hTotFuel)]
    have hRem1 : stepMult * (budget.steps - (args.length + 2)) +
        (fn.nLocals - fn.arity + 2) + 1 ≤ runFuel - (st1.steps - st.steps) :=
      le_sub_of_add_le_le hTotFuel hSt1Hi
    have hMidF : stepMult * (costSub budget { steps := args.length + 2 }).steps +
        (fn.nLocals - fn.arity + 2) ≤ runFuel - (st1.steps - st.steps) :=
      add_le_left hRem1
    rw [hExecC (runFuel - (st1.steps - st.steps)) hMidF]
    rw [bind_assoc]
    apply Soundness1.bind_congr_support
    intro x hx
    cases x with
    | none => simp
    | some p =>
        rcases p with ⟨st3, env3, c3⟩
        simp only [pure_bind]
        have hP3 := hSuppC st3 env3 c3 hx
        have hMov := hDetMov st3 env3 c3 hx
        have hSt3Le : st3.steps - st1.steps ≤
            stepMult * (budget.steps - (args.length + 2)) + (fn.nLocals - fn.arity + 2) :=
          Nat.le_trans hP3.hStHi (Nat.add_le_add_right (Nat.mul_le_mul_left _ hP3.hc.1) _)
        have hMovF : 1 ≤ runFuel - (st1.steps - st.steps) - (st3.steps - st1.steps) :=
          le_sub_of_add_le_le hRem1 hSt3Le
        rw [hMov.exec _ hMovF]
        have hSub : runFuel - (st1.steps - st.steps) - (st3.steps - st1.steps) -
            ((finSt st3).steps - st3.steps) = runFuel - ((finSt st3).steps - st.steps) := by
          have hFinSt : (finSt st3).steps = st3.steps + 1 := rfl
          rw [sub_sub_sub_eq hSt1Lo hP3.hStLo, hFinSt,
            sub_sub_sub_eq (Nat.le_trans hSt1Lo hP3.hStLo) (Nat.le_succ st3.steps)]
        rw [hSub]
  · intro EndOk runFuel hCont
    apply hDRA.2.2.safe EndOk runFuel
    intro h1F
    apply hSafeC EndOk (runFuel - (st1.steps - st.steps))
    intro st3 env3 c3 hm h2F
    have hMov := hDetMov st3 env3 c3 hm
    apply hMov.safe EndOk (runFuel - (st1.steps - st.steps) - (st3.steps - st1.steps))
    intro h3F
    have hP3 := hSuppC st3 env3 c3 hm
    have hSt03Lo : st.steps ≤ st3.steps := Nat.le_trans hSt1Lo hP3.hStLo
    have hFinSt : (finSt st3).steps = st3.steps + 1 := rfl
    have hSub : runFuel - (st1.steps - st.steps) - (st3.steps - st1.steps) -
        ((finSt st3).steps - st3.steps) = runFuel - ((finSt st3).steps - st.steps) := by
      rw [sub_sub_sub_eq hSt1Lo hP3.hStLo, hFinSt, sub_sub_sub_eq hSt03Lo (Nat.le_succ st3.steps)]
    rw [hSub]
    apply hCont (finSt st3) (Function.update env dst (env3 0)) ({ steps := args.length + 2 } + c3)
    · rw [mem_support_bind_iff]
      exact ⟨some (st3, env3, c3), hm, by simp⟩
    · have h03Le : st3.steps - st.steps ≤ runFuel := sub_le_of_le_sub hSt1Lo hP3.hStLo h1F h2F
      have h3F' : (finSt st3).steps - st3.steps ≤ runFuel - (st3.steps - st.steps) := by
        rwa [sub_sub_sub_eq hSt1Lo hP3.hStLo] at h3F
      exact hFinSt ▸ sub_le_of_le_sub hSt03Lo (Nat.le_succ st3.steps) h03Le (hFinSt ▸ h3F')

private theorem wordsFor_eq_add_sub_div {w n : Nat} (hw : 1 ≤ w) :
    (n + (w - 1)) / w = wordsFor w n := by
  unfold wordsFor
  simp only [Nat.ne_of_gt hw, ↓reduceIte]
  congr 1
  exact (Nat.add_sub_assoc hw n).symm

private theorem decRemUsed_le_len (w : Nat) (s : WireSchema) (bs : List Bool) :
    decRemUsed w s bs ≤ bs.length := by
  unfold decRemUsed
  cases WireCodec.decodeW w s bs with
  | none => exact le_refl _
  | some p => exact Nat.sub_le _ _

private theorem detRun_wordsFor
    {w maxAddr capVar rDst rTmp1 rTmp2 cap : Nat} (st : VMState)
    (hw : 64 ≤ w) (hCapFit : Fits w (cap + (w - 1)))
    (hLoad : st.mem (st.reg capVar + 1) = cap) (hPtrHi : st.reg capVar + 1 ≤ maxAddr)
    (hFpC : st.fp + capVar ≤ maxAddr) (hFp1 : st.fp + rTmp1 ≤ maxAddr)
    (hFp2 : st.fp + rTmp2 ≤ maxAddr) (hFpD : st.fp + rDst ≤ maxAddr)
    (hNe12 : rTmp1 ≠ rTmp2) :
    let code : List VMInstr :=
      [.load rTmp1 capVar 1, .const rTmp2 (w - 1), .bin .add rTmp1 rTmp1 rTmp2,
       .const rTmp2 w, .bin .div rDst rTmp1 rTmp2]
    let st1 := detRun code st
    detRunSafe w maxAddr code st ∧ detRunBulk code st = 0 ∧ detRunHeap code st = 0 ∧
    st1.fp = st.fp ∧ st1.hp = st.hp ∧ st1.callStack = st.callStack ∧ st1.bank0 = st.bank0 ∧
    st1.reg rDst = wordsFor w cap ∧
    (∀ a, a ≠ st.fp + rTmp1 → a ≠ st.fp + rTmp2 → a ≠ st.fp + rDst → st1.mem a = st.mem a) := by
  have hFitW : Fits w w := Nat.lt_two_pow_self
  have hFitWm1 : Fits w (w - 1) := CompileOps.fits_of_le (Nat.sub_le _ _) hFitW
  let stA := detStep1 st (.load rTmp1 capVar 1)
  let stB := detStep1 stA (.const rTmp2 (w - 1))
  let stC := detStep1 stB (.bin .add rTmp1 rTmp1 rTmp2)
  let stD := detStep1 stC (.const rTmp2 w)
  let stE := detStep1 stD (.bin .div rDst rTmp1 rTmp2)
  have hA1 : stA.reg rTmp1 = cap := by
    simp only [stA, detStep1, VMState.reg, VMState.setReg, Function.update_self]; exact hLoad
  have hB1 : stB.reg rTmp1 = cap := by
    simp only [stB, detStep1, VMState.reg, VMState.setReg,
      Function.update_of_ne (add_ne_add_const hNe12 : stA.fp + rTmp1 ≠ stA.fp + rTmp2)]
    exact hA1
  have hB2 : stB.reg rTmp2 = w - 1 := by
    simp only [stB, detStep1, VMState.reg, VMState.setReg, Function.update_self]
  have hC1 : stC.reg rTmp1 = cap + (w - 1) := by
    dsimp only [stC, detStep1]
    simp only [VMState.reg, VMState.setReg, Function.update_self]
    rw [← VMState.reg, ← VMState.reg, hB1, hB2]; rfl
  have hD1 : stD.reg rTmp1 = cap + (w - 1) := by
    simp only [stD, detStep1, VMState.reg, VMState.setReg,
      Function.update_of_ne (add_ne_add_const hNe12 : stC.fp + rTmp1 ≠ stC.fp + rTmp2)]
    exact hC1
  have hD2 : stD.reg rTmp2 = w := by
    simp only [stD, detStep1, VMState.reg, VMState.setReg, Function.update_self]
  have hED : stE.reg rDst = wordsFor w cap := by
    dsimp only [stE, detStep1]
    simp only [VMState.reg, VMState.setReg, Function.update_self]
    rw [← VMState.reg, ← VMState.reg, hD1, hD2]
    exact wordsFor_eq_add_sub_div (hw_pos hw)
  refine ⟨⟨⟨hFp1, hFpC, hPtrHi⟩, ⟨hFitWm1, hFp2⟩,
           ⟨hFp1, hFp1, hFp2, by
             change Fits w (RAMBinOp.eval .add (stB.reg rTmp1) (stB.reg rTmp2))
             rw [hB1, hB2]; exact hCapFit⟩,
           ⟨hFitW, hFp2⟩,
           ⟨hFpD, hFp1, hFp2, by
             change Fits w (RAMBinOp.eval .div (stD.reg rTmp1) (stD.reg rTmp2))
             rw [hD1, hD2]; exact CompileOps.fits_of_le (Nat.div_le_self _ _) hCapFit⟩,
           trivial⟩,
          by simp [detRunBulk, CompileOps.detBulk1],
          by simp [detRunHeap, CompileOps.detHeap1],
          rfl, rfl, rfl, rfl, hED, ?_⟩
  intro a h1 h2 hD
  simp only [detRun, detStep1, VMState.setReg,
    Function.update_of_ne hD, Function.update_of_ne h2, Function.update_of_ne h1]

private theorem detRun_append_singleton (c : List VMInstr) (ins : VMInstr) (st : VMState) :
    detRun (c ++ [ins]) st = detStep1 (detRun c st) ins := by
  rw [CompileOps.detRun_append]; rfl

private theorem detRunBulk_append_singleton (c : List VMInstr) (ins : VMInstr) (st : VMState) :
    detRunBulk (c ++ [ins]) st = detRunBulk c st + CompileOps.detBulk1 (detRun c st) ins := by
  rw [CompileOps.detRunBulk_append]; simp [detRunBulk]

private theorem detRunHeap_append_singleton (c : List VMInstr) (ins : VMInstr) (st : VMState) :
    detRunHeap (c ++ [ins]) st = detRunHeap c st + CompileOps.detHeap1 (detRun c st) ins := by
  rw [CompileOps.detRunHeap_append]; simp [detRunHeap]

private theorem writeWords_of_lt (mem : Nat → Nat) (a : Nat) (ws : List Nat) {i : Nat} (hi : i < a) :
    writeWords mem a ws i = mem i := by
  unfold writeWords
  simp [show ¬(a ≤ i ∧ i < a + ws.length) from fun h => Nat.not_le_of_gt hi h.1]

private structure OraclePost
    {ι : Type} {W : OracleSpec ι} [BitCodec W.Domain] [BitCodec (Σ q : W.Domain, W.Range q)]
    (w lo maxAddr maxCallDepth maxAnsWords fnId endPC nLocals dst dPost hPost : Nat)
    (prog : VMProg) (st st6 : VMState) (env : FEnv) (ansVal : FVal) (stEnd : VMState) : Prop where
  hFn : stEnd.curFn = fnId
  hPC : stEnd.pc = endPC
  hfp : stEnd.fp = st.fp
  hcs : stEnd.callStack = st.callStack
  hb0 : stEnd.bank0 = st.bank0
  hHpMax : stEnd.hp ≤ maxAddr
  hReg : RegionPreserved st.fp lo st.hp st.mem stEnd.mem
  hFrame : FrameRel w stEnd.mem stEnd.fp lo stEnd.hp nLocals (Function.update env dst ansVal)
  hDet : DetReach (W := W) w prog maxAddr maxCallDepth maxAnsWords st6 stEnd dPost 0 hPost

private theorem oracle_post_det
    {ι : Type} {W : OracleSpec ι} [BitCodec W.Domain] [BitCodec (Σ q : W.Domain, W.Range q)]
    {w lo maxAddr maxCallDepth maxAnsWords fnId pc7 nLocals dst maxR qWords aCap : Nat}
    {prog : VMProg} {rt : WireRTIds} {aS : WireSchema}
    {st st5 st6 : VMState} {env : FEnv} {bits aRest : List Bool} {ansVal : FVal}
    (hw : 64 ≤ w) (hLo : 1 ≤ lo) (hRT : WireRTLoaded w prog rt)
    (haS : aS.fitsW w) (hdst : dst < nLocals)
    (hMaxR : nLocals + 8 + decScratchRegs aS + rtMaxRegs ≤ maxR)
    (hHead : st.fp + maxR ≤ lo) (hDisj : st.fp + nLocals + 8 ≤ lo)
    (hLoHp : lo ≤ st.hp) (hHpMax : st.hp ≤ maxAddr) (hFitMax : Fits w maxAddr)
    (hMaxHp : st.hp + qWords + wordsFor w aCap + decHeapBound aS aCap ≤ maxAddr)
    (hCS0 : st.callStack.length + 1 ≤ maxCallDepth)
    (hFitACap : Fits w aCap) (hBitsLe : bits.length ≤ aCap)
    (hADec : WireCodec.decodeW w aS bits = some (ansVal, aRest))
    (hFetchC7 : fetchInstr prog fnId pc7 = some (.const (nLocals + 1) 0))
    (hC8 : CodeAt prog fnId (pc7 + 1)
      (compileStmt (pc7 + 1)
        (compileDecSchema rt aS (nLocals + 3) (nLocals + 1) (nLocals + 2) (nLocals + 4) dst (nLocals + 8))))
    (hFn6 : st6.curFn = fnId) (hPC6 : st6.pc = pc7)
    (hFp6 : st6.fp = st.fp) (hHp6 : st6.hp = st.hp + qWords + wordsFor w aCap)
    (hCS6 : st6.callStack = st.callStack) (hB06 : st6.bank0 = st.bank0)
    (hMem6 : st6.mem = Function.update (writeWords st5.mem (st.hp + qWords) (packBits w bits))
      (st.fp + (nLocals + 2)) bits.length)
    (hRAB5 : st5.mem (st.fp + (nLocals + 3)) = st.hp + qWords)
    (hFrame0 : FrameRel w st.mem st.fp lo st.hp nLocals env)
    (hRegPre : RegionPreserved st.fp lo st.hp st.mem st5.mem)
    (hLocPre : ∀ i < nLocals, st5.mem (st.fp + i) = st.mem (st.fp + i)) :
    ∃ stEnd : VMState,
      OraclePost (W := W) w lo maxAddr maxCallDepth maxAnsWords fnId
        (pc7 + 1 + stmtCodeLen (compileDecSchema rt aS (nLocals + 3) (nLocals + 1)
          (nLocals + 2) (nLocals + 4) dst (nLocals + 8)))
        nLocals dst (1 + (decStepBase aS + decStepPerBit aS * aCap)) (decHeapBound aS aCap)
        prog st st6 env ansVal stEnd := by
  have hwPos : 1 ≤ w := hw_pos hw
  have hLoMax : lo ≤ maxAddr := Nat.le_trans hLoHp hHpMax
  have hHeadHp : st.fp + maxR ≤ st.hp := Nat.le_trans hHead hLoHp
  have hHeadMax : st.fp + maxR ≤ maxAddr := Nat.le_trans hHead hLoMax
  let st7 := detStep1 st6 (.const (nLocals + 1) 0)
  have hDet7 : DetReach (W := W) w prog maxAddr maxCallDepth maxAnsWords st6 st7 1 0 0 := by
    have h := DetReach.step_one (W := W) (w := w) (maxAddr := maxAddr)
      (maxCallDepth := maxCallDepth) (maxAnsWords := maxAnsWords)
      (hFn6 ▸ hPC6 ▸ hFetchC7)
      (by exact ⟨CompileOps.fits_of_lt_pow32 hw (lt_pow32_of_le_255 (by decide)),
        hFp6 ▸ fp_off_le hDisj hLoMax (by decide)⟩)
      (hCS6 ▸ add_le_left hCS0)
    simpa [CompileOps.detBulk1, CompileOps.detHeap1] using h
  have hFn7 : st7.curFn = fnId := hFn6
  have hPC7 : st7.pc = pc7 + 1 := by simp [st7, detStep1, VMState.setReg, hPC6]
  have hFp7 : st7.fp = st.fp := hFp6
  have hHp7 : st7.hp = st.hp + qWords + wordsFor w aCap := hHp6
  have hCS7 : st7.callStack = st.callStack := hCS6
  have hB07 : st7.bank0 = st.bank0 := hB06
  have hMem7Buf : ∀ j, st7.mem (st.hp + qWords + j) =
      (writeWords st5.mem (st.hp + qWords) (packBits w bits)) (st.hp + qWords + j) := by
    intro j
    have hGeLo : lo ≤ st.hp + qWords + j :=
      le_trans3 hLoHp (Nat.le_add_right _ _) (Nat.le_add_right _ _)
    dsimp only [st7, detStep1, VMState.setReg]
    rw [hFp6, hMem6,
      Function.update_of_ne (ne_fp_add_of_ge (fp_off_lt_lo hDisj (by decide)) hGeLo),
      Function.update_of_ne (ne_fp_add_of_ge (fp_off_lt_lo hDisj (by decide)) hGeLo)]
  have hMem7Low : ∀ a, a < st.fp + nLocals ∨ (lo ≤ a ∧ a < st.hp) → st7.mem a = st5.mem a := by
    intro a ha
    have haOr : a < st.fp + nLocals ∨ lo ≤ a := ha.imp_right And.left
    have hne1 : a ≠ st.fp + (nLocals + 1) :=
      ne_fp_add_of_disj hDisj (Nat.le_add_right _ _) (add_lt_add_const (by decide)) haOr
    have hne2 : a ≠ st.fp + (nLocals + 2) :=
      ne_fp_add_of_disj hDisj (Nat.le_add_right _ _) (add_lt_add_const (by decide)) haOr
    have hOutW : a < st.hp + qWords := by
      rcases ha with h | ⟨_, h⟩
      · exact Nat.lt_of_lt_of_le h (le_trans4 (Nat.le_add_right _ _) hDisj hLoHp (Nat.le_add_right _ _))
      · exact Nat.lt_of_lt_of_le h (Nat.le_add_right _ _)
    dsimp only [st7, detStep1, VMState.setReg]
    rw [hFp6, hMem6, Function.update_of_ne hne1, Function.update_of_ne hne2]
    exact writeWords_of_lt _ _ _ hOutW
  have hRemLe : decRemUsed w aS (bits.drop 0) ≤ aCap :=
    Nat.le_trans (decRemUsed_le_len w aS _) (by simpa using hBitsLe)
  have hDecHpLe : decHeapBase aS + decHeapPerBit aS * decRemUsed w aS (bits.drop 0) ≤
      decHeapBound aS aCap := by
    unfold decHeapBound; exact Nat.add_le_add_left (Nat.mul_le_mul_left _ hRemLe) _
  have hDecStLe : decStepBase aS + decStepPerBit aS * decRemUsed w aS (bits.drop 0) ≤
      decStepBase aS + decStepPerBit aS * aCap :=
    Nat.add_le_add_left (Nat.mul_le_mul_left _ hRemLe) _
  have hWLe : wordsFor w bits.length ≤ wordsFor w aCap := WireCodec.wordsFor_mono hBitsLe
  have hHp7AddMax : st7.hp + (decHeapBase aS + decHeapPerBit aS * decRemUsed w aS (bits.drop 0)) ≤ maxAddr :=
    hHp7 ▸ Nat.le_trans (Nat.add_le_add_left hDecHpLe _) hMaxHp
  have hHp7AddMax' : st7.hp + decHeapBase aS + decHeapPerBit aS * decRemUsed w aS (bits.drop 0) ≤ maxAddr :=
    Nat.add_assoc st7.hp (decHeapBase aS) _ ▸ hHp7AddMax
  have hExec8 := WireCodecRT.compileDecSchema_spec (w := w) (fba := fbaOf w maxAddr)
    (csc := 3 * maxCallDepth) hRT hw aS
    (maxR := maxR) (buf := st.hp + qWords) (pos0 := 0) (nWords := wordsFor w bits.length)
    (allBits := bits) (st0 := st7)
    hC8 hFn7 hPC7 haS
    (add_lt_add_const (by decide)) (add_lt_add_const (by decide))
    (add_lt_add_const (by decide)) (add_lt_add_const (by decide))
    (lt_add_const hdst)
    (add_ne_add_const (by decide)) (add_ne_add_const (by decide)) (add_ne_const hdst)
    (add_ne_add_const (by decide)) (add_ne_const hdst)
    (add_ne_add_const (by decide)) (add_ne_add_const (by decide)) (add_ne_const hdst)
    (add_ne_const hdst)
    hMaxR
    (by rw [Nat.add_assoc]; exact (fits_fbaOf_iff hFitMax _).mpr (hFp7 ▸ hHeadMax))
    (hCS7 ▸ Nat.mul_le_mul_left 3 hCS0)
    (hHp7 ▸ le_trans4 hLo hLoHp (Nat.le_add_right _ _) (Nat.le_add_right _ _))
    ((fits_fbaOf_iff hFitMax _).mpr hHp7AddMax')
    (Or.inr (hFp7 ▸ hHp7 ▸ le_trans3 hHeadHp (Nat.le_add_right _ _) (Nat.le_add_right _ _)))
    (Or.inr (hHp7 ▸ Nat.add_le_add_left hWLe _))
    ((fits_fbaOf_iff hFitMax _).mpr (le_trans3 (Nat.add_le_add_left hWLe _) (Nat.le_add_right _ _) hMaxHp))
    (Or.inr (hFp7 ▸ Nat.le_trans hHeadHp (Nat.le_add_right _ _)))
    (by
      dsimp only [st7, detStep1, VMState.reg, VMState.setReg]
      rw [hFp6, hMem6,
        Function.update_of_ne (add_ne_add_const (add_ne_add_const (by decide))),
        Function.update_of_ne (add_ne_add_const (add_ne_add_const (by decide))),
        writeWords_of_lt _ _ _ (Nat.lt_of_lt_of_le (fp_off_lt_lo hDisj (by decide))
          (Nat.le_trans hLoHp (Nat.le_add_right _ _))),
        hRAB5])
    (by dsimp only [st7, detStep1, VMState.reg, VMState.setReg]; exact Function.update_self _ _ _)
    (by
      dsimp only [st7, detStep1, VMState.reg, VMState.setReg]
      rw [hFp6, hMem6, Function.update_of_ne (add_ne_add_const (add_ne_add_const (by decide))),
        Function.update_self])
    (Nat.zero_le _) (WireCodec.wordsFor_pos_mul hwPos)
    (CompileOps.fits_of_le hBitsLe hFitACap)
    (fun j hj => by rw [hMem7Buf j]; exact WireCodec.bufFits_writeWords_packBits hwPos st5.mem (st.hp + qWords) bits j hj)
    (WireCodec.bufSliceEq_agree
      (WireCodec.bufSliceEq_writeWords_packBits hwPos st5.mem (st.hp + qWords) bits)
      (fun k _ => hMem7Buf _))
  rcases execAt_to_detReach (W := W) (maxAnsWords := maxAnsWords) hFitMax
    (hFp7 ▸ add_le_left hHeadMax) hHp7AddMax hExec8 with
    ⟨st8, hFn8, hPC8, hDet8, ⟨hHp8Lo, hHp8Hi, _, hPres8, hRg8, hDecRes⟩⟩
  have hFp8 : st8.fp = st7.fp := hDet8.hfp
  have hCS8 : st8.callStack = st7.callStack := hDet8.hcs
  have hB08 : st8.bank0 = st7.bank0 := hDet8.hb0
  simp only [List.drop_zero, hADec] at hDecRes
  rcases hDecRes with ⟨_, _, hReprDst⟩
  have hReg78 : RegionPreserved st.fp lo st.hp st.mem st8.mem := by
    refine ⟨fun a ha => ?_, fun a ha1 ha2 => ?_⟩
    · have haLt7 : a < st7.hp :=
        Nat.lt_of_lt_of_le ha (le_trans4 (Nat.le_add_right _ _) (Nat.le_add_right _ _)
          (Nat.le_trans hDisj hLoHp) (hHp7 ▸ Nat.le_trans (Nat.le_add_right _ _) (Nat.le_add_right _ _)))
      rw [hPres8 a (Or.inl (hFp7 ▸ ha)) (Or.inl haLt7),
          hMem7Low a (Or.inl (Nat.lt_of_lt_of_le ha (Nat.le_add_right _ _))), hRegPre.1 a ha]
    · have haGeHead : st7.fp + maxR ≤ a := hFp7 ▸ Nat.le_trans hHead ha1
      have haLt7 : a < st7.hp :=
        Nat.lt_of_lt_of_le ha2 (hHp7 ▸ Nat.le_trans (Nat.le_add_right _ _) (Nat.le_add_right _ _))
      rw [hPres8 a (Or.inr haGeHead) (Or.inl haLt7),
          hMem7Low a (Or.inr ⟨ha1, ha2⟩), hRegPre.2 a ha1 ha2]
  have hHpStLe7 : st.hp ≤ st7.hp := hHp7 ▸ Nat.le_trans (Nat.le_add_right _ _) (Nat.le_add_right _ _)
  have hFr8 : FrameRel w st8.mem st8.fp lo st8.hp nLocals (Function.update env dst ansVal) := by
    rw [hFp8, hFp7]
    apply FrameRel.update_with_heap hFrame0 (Nat.le_trans hHpStLe7 hHp8Lo)
    · exact fun a ha1 ha2 => hReg78.2 a ha1 ha2
    · intro i hi hne
      have h87 := hRg8 i (lt_add_const hi) (ne_add_const hi) (ne_add_const hi) hne
      have h87' : st8.mem (st.fp + i) = st7.mem (st.fp + i) := by simpa [VMState.reg, hFp8, hFp7] using h87
      rw [h87', hMem7Low (st.fp + i) (Or.inl (Nat.add_lt_add_left hi _)), hLocPre i hi]
    · rfl
    · simpa [VMState.reg, hFp8, hFp7] using hReprDst.mono_lo (lo2 := lo) (Nat.le_trans hLoHp hHpStLe7)
  have hHp8Max : st8.hp ≤ maxAddr :=
    Nat.le_trans (le_add_of_sub_le_left hHp8Hi) hHp7AddMax
  exact ⟨st8,
    { hFn := hFn8, hPC := hPC8, hfp := hFp8.trans hFp7, hcs := hCS8.trans hCS7,
      hb0 := hB08.trans hB07, hHpMax := hHp8Max, hReg := hReg78, hFrame := hFr8,
      hDet := DetReach.mono (DetReach.trans hDet7 hDet8)
        (Nat.add_le_add_left hDecStLe 1) (Nat.le_refl 0) (Nat.zero_add _ ▸ hDecHpLe) }⟩

private theorem oracle_assemble_joint
    {ι : Type} {W : OracleSpec ι} [BitCodec W.Domain] [BitCodec (Σ q : W.Domain, W.Range q)]
    {w lo maxAddr maxCallDepth maxAnsWords stepMult fnId endPC nLocals dst
      rQBuf rPos rABuf rQWords qWords dPre dPost qBitsLen qCap aCap : Nat}
    {prog : VMProg} {qS aS : WireSchema} {q : W.Domain} {ans0 : W.Range q}
    {st st5 : VMState} {st6Of stEndOf : W.Range q → VMState}
    {env : FEnv} {budget : FCost}
    {ansValOf : W.Range q → FVal} {costOf : W.Range q → FCost}
    {fsem : OracleComp (unifSpec + W) (Option (FEnv × FCost))}
    (hSemEq : fsem = (fun ans => some (Function.update env dst (ansValOf ans), costOf ans)) <$>
      (query (spec := unifSpec + W) (.inr q)))
    (hFetchQ : fetchInstr prog st5.curFn st5.pc = some (.query rQBuf rPos rABuf rQWords))
    (hQSafe : LocalStepSafe (W := W) w maxAddr maxCallDepth maxAnsWords st5
      (.query rQBuf rPos rABuf rQWords))
    (hStepQ : vmStep (W := W) w prog st5 =
      (fun ans => some (VMResult.running (st6Of ans))) <$> (query (spec := unifSpec + W) (.inr q)))
    (hSt6 : ∀ ans,
      (st6Of ans).steps = st5.steps + 1 ∧
      (st6Of ans).bulkWords = st5.bulkWords + wordsFor w qBitsLen ∧
      (st6Of ans).queries = st5.queries + 1 ∧
      (st6Of ans).hp = st5.hp)
    (hDetPre : DetReach (W := W) w prog maxAddr maxCallDepth maxAnsWords st st5
      dPre 0 (qWords + wordsFor w aCap))
    (hPostSpec : ∀ ans,
      OraclePost (W := W) w lo maxAddr maxCallDepth maxAnsWords fnId endPC nLocals dst
        dPost (decHeapBound aS aCap) prog st (st6Of ans) env (ansValOf ans) (stEndOf ans))
    (hStepsLe : dPre + 1 + dPost ≤ oracleSteps w qS aS qCap aCap)
    (hQLen : qBitsLen ≤ qCap)
    (hBud : ∀ ans, costLe (costOf ans) budget)
    (hAnsCost : ∀ ans,
      oracleSteps w qS aS qCap aCap ≤ stepMult * (costOf ans).steps ∧
      oracleBulk w qCap ≤ (costOf ans).bulk ∧
      1 ≤ (costOf ans).q ∧
      oracleHeap w aS qCap aCap ≤ (costOf ans).heap)
    (hQWords : qWords = wordsFor w qCap) :
    JointReach (W := W) w prog fnId endPC nLocals lo maxAddr maxCallDepth maxAnsWords
      stepMult 0 st fsem budget := by
  refine ⟨⟨(fun ans => some (stEndOf ans, Function.update env dst (ansValOf ans), costOf ans)) <$>
      (query (spec := unifSpec + W) (.inr q)),
    ?_, ?_, ?_, ?_, ?_⟩⟩
  · rw [hSemEq]
    simp only [map_eq_bind_pure_comp, bind_assoc, pure_bind, Function.comp_apply]
    rfl
  · intro hm; simp only [support_map, Set.mem_image] at hm
    rcases hm with ⟨_, _, h⟩; cases h
  · intro st' env' c' hm
    simp only [support_map, Set.mem_image] at hm
    rcases hm with ⟨ans, _, hEq⟩
    simp only [Option.some.injEq, Prod.mk.injEq] at hEq
    rcases hEq with ⟨rfl, rfl, rfl⟩
    rcases hAnsCost ans with ⟨hStB, hBkB, hQB, hHpB⟩
    rcases hSt6 ans with ⟨h6St, h6Bk, h6Q, h6Hp⟩
    have hP := hPostSpec ans
    have hDetE := hP.hDet
    have hSt56 : st5.steps ≤ (st6Of ans).steps := h6St ▸ Nat.le_succ _
    have hSt56Hi : (st6Of ans).steps - st5.steps ≤ 1 := by rw [h6St, Nat.add_sub_cancel_left]
    have hSt06Lo : st.steps ≤ (st6Of ans).steps := Nat.le_trans hDetPre.hStLo hSt56
    have hSt06Hi : (st6Of ans).steps - st.steps ≤ dPre + 1 :=
      sub_le_add_of_le hDetPre.hStLo hSt56 hDetPre.hStHi hSt56Hi
    have hBk56 : st5.bulkWords ≤ (st6Of ans).bulkWords := h6Bk ▸ Nat.le_add_right _ _
    have hBk56Hi : (st6Of ans).bulkWords - st5.bulkWords ≤ wordsFor w qBitsLen := by
      rw [h6Bk, Nat.add_sub_cancel_left]
    have hBk06Lo : st.bulkWords ≤ (st6Of ans).bulkWords := Nat.le_trans hDetPre.hBkLo hBk56
    have hBk06Hi : (st6Of ans).bulkWords - st.bulkWords ≤ wordsFor w qBitsLen :=
      sub_le_of_eq_zero hDetPre.hBkLo hBk56 hDetPre.hBkHi hBk56Hi
    have hBk0EHi : (stEndOf ans).bulkWords - st.bulkWords ≤ wordsFor w qBitsLen := by
      simpa only [Nat.add_zero] using sub_le_add_of_le hBk06Lo hDetE.hBkLo hBk06Hi hDetE.hBkHi
    have hQEnd : (stEndOf ans).queries = st.queries + 1 := by
      rw [hDetE.hQ, h6Q, hDetPre.hQ]
    have hHp0EHi : (stEndOf ans).hp - st.hp ≤ qWords + wordsFor w aCap + decHeapBound aS aCap :=
      sub_le_add_of_le hDetPre.hHpLo (h6Hp ▸ hDetE.hHpLo) hDetPre.hHpHi (h6Hp ▸ hDetE.hHpHi)
    refine ⟨hBud ans,
      { hFn := hP.hFn, hPC := hP.hPC, hfp := hP.hfp, hcs := hP.hcs, hb0 := hP.hb0
        hStLo := Nat.le_trans hSt06Lo hDetE.hStLo
        hStHi := le_trans3 (sub_le_add_of_le hSt06Lo hDetE.hStLo hSt06Hi hDetE.hStHi)
          hStepsLe (Nat.le_trans hStB (Nat.le_add_right _ 0))
        hBkLo := Nat.le_trans hBk06Lo hDetE.hBkLo
        hBkHi := le_trans3 hBk0EHi (WireCodec.wordsFor_mono (w := w) hQLen) hBkB
        hQLo := hQEnd ▸ Nat.le_succ _
        hQHi := by rw [hQEnd, Nat.add_sub_cancel_left]; exact hQB
        hHpLo := Nat.le_trans hDetPre.hHpLo (h6Hp ▸ hDetE.hHpLo)
        hHpHi := Nat.le_trans hHp0EHi (hQWords ▸ hHpB)
        hHpMax := hP.hHpMax, hReg := hP.hReg, hFrame := hP.hFrame }⟩
  · intro runFuel hFuel
    have hOracSt0 : oracleSteps w qS aS qCap aCap ≤ stepMult * budget.steps :=
      Nat.le_trans (hAnsCost ans0).1 (Nat.mul_le_mul_left _ (hBud ans0).1)
    have hTotalF : dPre + 1 + dPost ≤ runFuel :=
      le_trans3 hStepsLe hOracSt0 (by simpa only [Nat.add_zero] using hFuel)
    rw [hDetPre.exec runFuel (add_le_left (add_le_left hTotalF))]
    have hRemGe : 1 + dPost ≤ runFuel - (st5.steps - st.steps) :=
      le_sub_of_add_le_le (Nat.add_assoc dPre 1 dPost ▸ hTotalF) hDetPre.hStHi
    cases hRF : runFuel - (st5.steps - st.steps) with
    | zero =>
        have hZero : 1 ≤ 0 := Nat.le_trans (Nat.le_add_right 1 dPost) (hRF ▸ hRemGe)
        exact absurd hZero (by decide)
    | succ rem =>
        simp only [vmRun, hStepQ, map_eq_bind_pure_comp, bind_assoc, pure_bind, Function.comp_apply]
        congr 1; funext ans
        have hDetE := (hPostSpec ans).hDet
        have h6St := (hSt6 ans).1
        have hRemE : dPost ≤ rem :=
          Nat.le_of_succ_le_succ (by rw [Nat.add_comm] at hRemGe; rw [hRF] at hRemGe; exact hRemGe)
        rw [hDetE.exec rem hRemE]
        have hSubEq : rem - ((stEndOf ans).steps - (st6Of ans).steps) =
            runFuel - ((stEndOf ans).steps - st.steps) :=
          h6St ▸ sub_succ_sub_eq hDetPre.hStLo (h6St ▸ hDetE.hStLo) hRF
        rw [hSubEq]
  · intro EndOk runFuel hCont
    apply hDetPre.safe EndOk runFuel
    intro _
    cases hRF : runFuel - (st5.steps - st.steps) with
    | zero => simp [RunSafeOn]
    | succ rem =>
        simp only [RunSafeOn]
        refine ⟨.query rQBuf rPos rABuf rQWords, hFetchQ, hQSafe, ?_⟩
        intro r? hr?
        rw [hStepQ] at hr?
        simp only [support_map, Set.mem_image] at hr?
        rcases hr? with ⟨ans, _, rfl⟩
        have hDetE := (hPostSpec ans).hDet
        have h6St := (hSt6 ans).1
        apply hDetE.safe EndOk rem
        intro hLeRem
        have hSubEq : rem - ((stEndOf ans).steps - (st6Of ans).steps) =
            runFuel - ((stEndOf ans).steps - st.steps) :=
          h6St ▸ sub_succ_sub_eq hDetPre.hStLo (h6St ▸ hDetE.hStLo) hRF
        rw [hSubEq]
        apply hCont (stEndOf ans) (Function.update env dst (ansValOf ans)) (costOf ans)
        · simp only [support_map, Set.mem_image]; exact ⟨ans, by simp, rfl⟩
        · exact sub_le_of_succ_sub hDetPre.hStLo (h6St ▸ hDetE.hStLo) hRF (h6St ▸ hLeRem)

private structure OraclePre
    {ι : Type} {W : OracleSpec ι} [BitCodec W.Domain] [BitCodec (Σ q : W.Domain, W.Range q)]
    (w lo maxAddr maxCallDepth maxAnsWords fnId basePC nLocals qWords aWords : Nat)
    (prog : VMProg) (rt : WireRTIds) (qS : WireSchema) (qVar : FVar)
    (st : VMState) (env : FEnv) (qBits : List Bool) (st5 : VMState) : Prop where
  hFn : st5.curFn = fnId
  hPC : st5.pc = basePC + 9 + stmtCodeLen (compileEncSchema rt qS qVar (nLocals + 0) (nLocals + 1) (nLocals + 8)) + 6
  hfp : st5.fp = st.fp
  hHp : st5.hp = st.hp + qWords + aWords
  hcs : st5.callStack = st.callStack
  hb0 : st5.bank0 = st.bank0
  hRQB : st5.reg (nLocals + 0) = st.hp
  hRPos : st5.reg (nLocals + 1) = qBits.length
  hRAB : st5.reg (nLocals + 3) = st.hp + qWords
  hDet : DetReach (W := W) w prog maxAddr maxCallDepth maxAnsWords st st5
    ((5 * qWords + 17) + (encStepBase qS + encStepPerBit qS * qBits.length) + 6) 0
    (qWords + aWords)
  hReg : RegionPreserved st.fp lo st.hp st.mem st5.mem
  hSlice : BufSliceEq w st5.mem st.hp 0 qBits
  hLoc : ∀ i < nLocals, st5.mem (st.fp + i) = st.mem (st.fp + i)

private theorem oracle_pre_det
    {ι : Type} {W : OracleSpec ι} [BitCodec W.Domain] [BitCodec (Σ q : W.Domain, W.Range q)]
    {w lo maxAddr maxCallDepth maxAnsWords fnId basePC nLocals dst maxR qCap aCap : Nat}
    {prog : VMProg} {rt : WireRTIds} {qS aS : WireSchema} {qVar qCapVar aCapVar : FVar}
    {st : VMState} {env : FEnv} {qBits : List Bool}
    (hw : 64 ≤ w) (hLo : 1 ≤ lo) (hRT : WireRTLoaded w prog rt)
    (hCode : CodeAt prog fnId basePC
      (compileStmt basePC (compileOracle rt w nLocals dst qS aS qVar qCapVar aCapVar)))
    (hOk : FunStateOk w fnId basePC nLocals lo maxAddr maxCallDepth st env)
    (hMaxR : nLocals + 8 + encScratchRegs qS + rtMaxRegs ≤ maxR)
    (hHead' : st.fp + maxR ≤ lo)
    (hCS : st.callStack.length + 1 ≤ maxCallDepth)
    (hqS : qS.fitsW w) (hqVar : qVar < nLocals) (hqCapVar : qCapVar < nLocals)
    (haCapVar : aCapVar < nLocals)
    (hqCap : env qCapVar = .nat qCap) (haCap : env aCapVar = .nat aCap)
    (hEnc : WireCodec.encode qS (env qVar) = some qBits)
    (hQLen : qBits.length ≤ qCap) (hQFit : Fits w (qCap + (w - 1))) (hAFit : Fits w (aCap + (w - 1)))
    (hHpQAMax : st.hp + wordsFor w qCap + wordsFor w aCap ≤ maxAddr) :
    ∃ st5 : VMState,
      OraclePre (W := W) w lo maxAddr maxCallDepth maxAnsWords fnId basePC nLocals
        (wordsFor w qCap) (wordsFor w aCap) prog rt qS qVar st env qBits st5 := by
  let rQBuf   := nLocals + 0
  let rPos    := nLocals + 1
  let rQWords := nLocals + 2
  let rABuf   := nLocals + 3
  let rTmp1   := nLocals + 5
  let rTmp2   := nLocals + 6
  let scratch := nLocals + 8
  let qWords  := wordsFor w qCap
  let aWords  := wordsFor w aCap
  let fba     := fbaOf w maxAddr
  let csc     := 3 * maxCallDepth
  have hwPos : 1 ≤ w := hw_pos hw
  have hLoMax : lo ≤ maxAddr := Nat.le_trans hOk.hLoHp hOk.hHpMax
  have hHeadMax : st.fp + maxR ≤ maxAddr := Nat.le_trans hHead' hLoMax
  have hHeadHp : st.fp + maxR ≤ st.hp := Nat.le_trans hHead' hOk.hLoHp
  have hFpMax : st.fp ≤ maxAddr := add_le_left hHeadMax
  have hFpScRt : st.fp + scratch + rtMaxRegs ≤ lo := by
    have h1 : scratch + rtMaxRegs ≤ maxR :=
      Nat.le_trans (Nat.add_le_add_right (Nat.le_add_right _ _) _) hMaxR
    exact Nat.le_trans (Nat.add_assoc st.fp scratch rtMaxRegs ▸ Nat.add_le_add_left h1 st.fp) hHead'
  have hFpScLtLo : st.fp + scratch < lo :=
    Nat.lt_of_lt_of_le rtMaxRegs_le_add hFpScRt
  have hHpQMax : st.hp + qWords ≤ maxAddr := add_le_left hHpQAMax
  have hqCapRepr := hOk.hFrame qCapVar hqCapVar; rw [hqCap, ReprFVal.nat_iff] at hqCapRepr
  -- Decompose CodeAt across Phases 1–5 of compileOracle
  unfold compileOracle at hCode
  have hC1 := Stmt.CodeAt_seq_left hCode
  have hR1 := Stmt.CodeAt_seq_right hCode
  have hC2 := Stmt.CodeAt_seq_left hR1
  have hR2 := Stmt.CodeAt_seq_right hR1
  have hC3 := Stmt.CodeAt_seq_left hR2
  have hR3 := Stmt.CodeAt_seq_right hR2
  have hC4 := Stmt.CodeAt_seq_left hR3
  have hR4 := Stmt.CodeAt_seq_right hR3
  have hC5 := Stmt.CodeAt_seq_left hR4
  -- Phase 1: straight 6 insns computing qWords into rQWords and scratch
  let code1a : List VMInstr :=
    [.load rTmp1 qCapVar 1, .const rTmp2 (w - 1), .bin .add rTmp1 rTmp1 rTmp2,
     .const rTmp2 w, .bin .div rQWords rTmp1 rTmp2]
  let code1 : List VMInstr := code1a ++ [.mov scratch rQWords]
  have hStr1 : ∀ ins ∈ code1, isStraightInstr ins := by
    intro ins hm; simp only [code1, code1a, List.cons_append, List.nil_append, List.mem_cons,
      List.not_mem_nil, or_false] at hm
    rcases hm with rfl | rfl | rfl | rfl | rfl | rfl <;> trivial
  have hC1' : CodeAt prog fnId basePC code1 := by
    have hEq1 : compileStmt basePC (straightStmt code1) = code1 :=
      CompileOps.compileStmt_straightStmt basePC code1 hStr1
    rw [← hEq1]; exact hC1
  have hW1 := detRun_wordsFor (w := w) (maxAddr := maxAddr) (capVar := qCapVar)
    (rDst := rQWords) (rTmp1 := rTmp1) (rTmp2 := rTmp2) (cap := qCap) st hw hQFit
    hqCapRepr.2.2.2.1
    (le_trans3 (Nat.le_succ _) hqCapRepr.2.1 hOk.hHpMax)
    (fp_var_le hOk.hDisj hLoMax hqCapVar)
    (fp_off_le hOk.hDisj hLoMax (by decide))
    (fp_off_le hOk.hDisj hLoMax (by decide))
    (fp_off_le hOk.hDisj hLoMax (by decide))
    (add_ne_add_const (by decide))
  rcases hW1 with ⟨hSafe1a, hBk1a, hHp1a, hFp1a, hHpEq1a, hCS1a, hB01a, hQW1a, hMem1a⟩
  have hSafe1 : detRunSafe w maxAddr code1 st := by
    change detRunSafe w maxAddr (code1a ++ [.mov scratch rQWords]) st
    rw [CompileOps.detRunSafe_append]
    exact ⟨hSafe1a, ⟨⟨by rw [hFp1a]; exact fp_off_le hOk.hDisj hLoMax (by decide),
      by rw [hFp1a]; exact fp_off_le hOk.hDisj hLoMax (by decide)⟩, trivial⟩⟩
  obtain ⟨st1, hst1⟩ : ∃ s, s = detRun code1 st := ⟨_, rfl⟩
  have hSt1Eq : st1 = detStep1 (detRun code1a st) (.mov scratch rQWords) :=
    hst1.trans (detRun_append_singleton code1a (.mov scratch rQWords) st)
  have hDR1 := DetReach.of_detRun (W := W) (w := w) (maxAddr := maxAddr)
    (maxCallDepth := maxCallDepth) (maxAnsWords := maxAnsWords)
    code1 st hOk.hFn (hOk.hPC ▸ hC1') hSafe1 hOk.hCS
  rw [← hst1] at hDR1
  clear hst1
  have hFp1 : st1.fp = st.fp := by rw [hSt1Eq]; exact hFp1a
  have hHp1 : st1.hp = st.hp := by rw [hSt1Eq]; exact hHpEq1a
  have hCS1 : st1.callStack = st.callStack := by rw [hSt1Eq]; exact hCS1a
  have hB01 : st1.bank0 = st.bank0 := by rw [hSt1Eq]; exact hB01a
  have hSc1 : st1.reg scratch = qWords := by
    rw [hSt1Eq]; simp only [detStep1, VMState.reg, VMState.setReg, Function.update_self]; exact hQW1a
  have hMem1 : ∀ a, a < st.fp + nLocals ∨ lo ≤ a → st1.mem a = st.mem a := by
    intro a ha
    have hneSc : a ≠ st.fp + scratch := by
      rcases ha with h1 | h2
      · exact ne_fp_add_of_lt h1 (Nat.le_add_right nLocals 8)
      · exact ne_fp_add_of_ge hFpScLtLo h2
    rw [hSt1Eq]; dsimp only [detStep1, VMState.setReg]
    rw [hFp1a, Function.update_of_ne hneSc]
    exact hMem1a a
      (ne_fp_add_of_disj hOk.hDisj (Nat.le_add_right _ _) (add_lt_add_const (by decide)) ha)
      (ne_fp_add_of_disj hOk.hDisj (Nat.le_add_right _ _) (add_lt_add_const (by decide)) ha)
      (ne_fp_add_of_disj hOk.hDisj (Nat.le_add_right _ _) (add_lt_add_const (by decide)) ha)
  clear hSt1Eq hSafe1a hFp1a hHpEq1a hCS1a hB01a hQW1a hMem1a hSafe1
  have hDet1 : DetReach (W := W) w prog maxAddr maxCallDepth maxAnsWords st st1 6 0 0 := by
    have hBk1 : detRunBulk code1 st = 0 := by
      rw [detRunBulk_append_singleton code1a, hBk1a]; rfl
    have hHp1B : detRunHeap code1 st = 0 := by
      rw [detRunHeap_append_singleton code1a, hHp1a]; rfl
    have hLenC1 : code1.length = 6 := rfl
    rw [hLenC1, hBk1, hHp1B] at hDR1
    exact hDR1.2.2
  -- Phase 2: `.call rt.allocZeroBufId scratch`
  have hLen1 : stmtCodeLen (straightStmt code1) = 6 := by
    rw [CompileOps.stmtCodeLen_straightStmt code1 hStr1]; rfl
  dsimp only [code1, code1a, List.cons_append, List.nil_append] at hLen1
  rw [hLen1] at hC2 hR2
  let hAllocSpec := rtAllocZeroBufSpec (fba := fba) (csc := csc) hRT.allocZeroBuf hw qWords
  have hExec2 : ExecAt w fba csc prog fnId (basePC + 6) (.call rt.allocZeroBufId scratch) st1
      (5 * qWords + 9) qWords (fun st2 =>
        st2.hp = st.hp + qWords ∧ st2.reg scratch = st.hp ∧
        PresOutside2 st1.mem st2.mem (st.fp + scratch) (st.fp + scratch + rtMaxRegs) st.hp (st.hp + qWords) ∧
        BufFits w st2.mem st.hp qWords ∧ BufZeroTail w st2.mem st.hp 0 qWords) := by
    have hCall := WireCodec.exec_call (w := w) (fba := fba) (csc := csc) (prog := prog)
      (fnId := fnId) (basePC := basePC + 6) (st0 := st1)
      (Post := fun st2 =>
        st2.hp = st.hp + qWords ∧ st2.reg scratch = st.hp ∧
        PresOutside2 st1.mem st2.mem (st.fp + scratch) (st.fp + scratch + rtMaxRegs) st.hp (st.hp + qWords) ∧
        BufFits w st2.mem st.hp qWords ∧ BufZeroTail w st2.mem st.hp 0 qWords)
      hAllocSpec hC2 hDR1.1 (by rw [hDR1.2.1, hOk.hPC]; rfl)
      ((fits_fbaOf_iff hOk.hFitMax _).mpr (hFp1 ▸ hFpMax))
      (hCS1 ▸ mul3_succ_le hCS)
      (CompileOps.fits_of_le (hFp1 ▸ fp_off_le (k := 8) hOk.hDisj hLoMax (Nat.le_refl 8)) hOk.hFitMax)
      ((WireCodecRT.rtAllocZeroBufSpec_Pre hRT.allocZeroBuf hw qWords _).mpr
        ⟨by rw [Nat.add_assoc]; exact (fits_fbaOf_iff hOk.hFitMax _).mpr
              (by dsimp only [vmCallEnter]; rw [hFp1]; exact Nat.le_trans hFpScRt hLoMax),
         by dsimp only [vmCallEnter, csc]; rw [List.length_cons, hCS1]; exact Nat.mul_le_mul_left 3 hCS,
         by simpa [vmCallEnter, VMState.reg] using hSc1,
         (fits_fbaOf_iff hOk.hFitMax _).mpr (by dsimp only [vmCallEnter]; rw [hHp1]; exact hHpQMax),
         Or.inr (by dsimp only [vmCallEnter]; rw [hFp1, hHp1]; exact Nat.le_trans hFpScRt hOk.hLoHp)⟩)
      (fun st2 hP _ _ hFp2 _ _ _ _ => by
        rw [WireCodecRT.rtAllocZeroBufSpec_Post] at hP
        rcases hP with ⟨hHp2, hRet, hPres, hBF, hBZ⟩
        exact ⟨by simpa [vmCallEnter, hHp1] using hHp2,
          by simpa [vmCallEnter, VMState.reg, hFp2, hFp1, hHp1] using hRet,
          by simpa [vmCallEnter, hFp1, hHp1] using hPres,
          by simpa [vmCallEnter, hHp1] using hBF,
          by simpa [vmCallEnter, hHp1] using hBZ⟩)
    simpa [hAllocSpec, WireCodecRT.rtAllocZeroBufSpec_stepB, WireCodecRT.rtAllocZeroBufSpec_heapB] using hCall
  rcases execAt_to_detReach (W := W) (maxAnsWords := maxAnsWords) hOk.hFitMax
    (hFp1 ▸ hFpMax) (hHp1 ▸ hHpQMax) hExec2 with
    ⟨st2, hFn2, hPC2, hDet2, ⟨hHp2, hSc2, hPres2, hBF2, hBZ2⟩⟩
  have hFp2 : st2.fp = st1.fp := hDet2.hfp
  have hCS2 : st2.callStack = st1.callStack := hDet2.hcs
  have hB02 : st2.bank0 = st1.bank0 := hDet2.hb0
  -- Phase 3: `mov rQBuf scratch; const rPos 0`
  have hLen2 : stmtCodeLen (.call rt.allocZeroBufId scratch) = 1 := rfl
  rw [hLen2, Nat.add_assoc] at hC3 hR3
  let code3 : List VMInstr := [.mov rQBuf scratch, .const rPos 0]
  have hStr3 : ∀ ins ∈ code3, isStraightInstr ins := by
    intro ins hm; simp only [code3, List.mem_cons, List.not_mem_nil, or_false] at hm
    rcases hm with rfl | rfl <;> trivial
  have hC3' : CodeAt prog fnId (basePC + 7) code3 := by
    have hEq3 := CompileOps.compileStmt_straightStmt (basePC + 7) code3 hStr3
    rw [← hEq3]; exact hC3
  have hSafe3 : detRunSafe w maxAddr code3 st2 :=
    ⟨⟨(hFp2.trans hFp1) ▸ fp_off_le hOk.hDisj hLoMax (by decide),
      (hFp2.trans hFp1) ▸ fp_off_le hOk.hDisj hLoMax (by decide)⟩,
     ⟨CompileOps.fits_of_lt_pow32 hw (lt_pow32_of_le_255 (by decide)),
      by simp only [detStep1, VMState.setReg, hFp2, hFp1]; exact fp_off_le hOk.hDisj hLoMax (by decide)⟩,
     trivial⟩
  have hDR3 := DetReach.of_detRun (W := W) (w := w) (maxAddr := maxAddr)
    (maxCallDepth := maxCallDepth) (maxAnsWords := maxAnsWords)
    code3 st2 hFn2 (hPC2 ▸ hC3') hSafe3 (by rw [hCS2, hCS1]; exact hOk.hCS)
  obtain ⟨st3, hst3⟩ : ∃ s, s = detRun code3 st2 := ⟨_, rfl⟩
  rw [← hst3] at hDR3
  have hDet3 : DetReach (W := W) w prog maxAddr maxCallDepth maxAnsWords st2 st3 2 0 0 := by
    simpa [code3, detRunBulk, detRunHeap, CompileOps.detBulk1, CompileOps.detHeap1] using hDR3.2.2
  have hFp3 : st3.fp = st.fp := by simp [hst3, code3, detRun, detStep1, VMState.setReg, hFp2, hFp1]
  have hHp3 : st3.hp = st.hp + qWords := by simp [hst3, code3, detRun, detStep1, VMState.setReg, hHp2]
  have hCS3 : st3.callStack = st.callStack := by simp [hst3, code3, detRun, detStep1, VMState.setReg, hCS2, hCS1]
  have hB03 : st3.bank0 = st.bank0 := by simp [hst3, code3, detRun, detStep1, VMState.setReg, hB02, hB01]
  have hRQB3 : st3.reg rQBuf = st.hp := by
    simp only [hst3, code3, detRun, detStep1, VMState.reg, VMState.setReg,
      Function.update_of_ne (add_ne_add_const (add_ne_add_const (by decide)) : st2.fp + rQBuf ≠ st2.fp + rPos),
      Function.update_self]
    exact hSc2
  have hRPos3 : st3.reg rPos = 0 := by
    simp [hst3, code3, detRun, detStep1, VMState.reg, VMState.setReg, Function.update_self]
  have hMem3Out : ∀ a, a < st.fp + nLocals ∨ (lo ≤ a ∧ a < st.hp) → st3.mem a = st.mem a := by
    intro a ha
    have haOr : a < st.fp + nLocals ∨ lo ≤ a := ha.imp_right And.left
    have hne1 : a ≠ st2.fp + rPos :=
      (hFp2.trans hFp1) ▸ ne_fp_add_of_disj hOk.hDisj (Nat.le_add_right _ _) (add_lt_add_const (by decide)) haOr
    have hne2 : a ≠ st2.fp + rQBuf :=
      (hFp2.trans hFp1) ▸ ne_fp_add_of_disj hOk.hDisj (Nat.le_add_right _ _) (add_lt_add_const (by decide)) haOr
    have h32 : st3.mem a = st2.mem a := by
      simp [hst3, code3, detRun, detStep1, VMState.setReg, Function.update_of_ne hne1,
        Function.update_of_ne hne2]
    rw [h32]
    have hOutSc : a < st.fp + scratch ∨ st.fp + scratch + rtMaxRegs ≤ a := by
      rcases ha with h | ⟨h, _⟩
      · exact Or.inl (Nat.lt_of_lt_of_le h (Nat.add_le_add_left (Nat.le_add_right _ _) _))
      · exact Or.inr (Nat.le_trans hFpScRt h)
    have hOutHp : a < st.hp ∨ st.hp + qWords ≤ a := by
      rcases ha with h | ⟨_, h⟩
      · exact Or.inl (Nat.lt_of_lt_of_le h (le_trans3 (Nat.le_add_right _ _) hOk.hDisj hOk.hLoHp))
      · exact Or.inl h
    rw [hPres2 a hOutSc hOutHp, hMem1 a haOr]
  have hMem3Buf : ∀ a, st.hp ≤ a → st3.mem a = st2.mem a := by
    intro a ha
    have haLo : lo ≤ a := Nat.le_trans hOk.hLoHp ha
    have hne1 : a ≠ st2.fp + rPos := (hFp2.trans hFp1) ▸ ne_fp_add_of_ge (fp_off_lt_lo hOk.hDisj (by decide)) haLo
    have hne2 : a ≠ st2.fp + rQBuf := (hFp2.trans hFp1) ▸ ne_fp_add_of_ge (fp_off_lt_lo hOk.hDisj (by decide)) haLo
    simp [hst3, code3, detRun, detStep1, VMState.setReg, Function.update_of_ne hne1,
      Function.update_of_ne hne2]
  clear hst3 hSafe3
  have hFr3 : FrameRel w st3.mem st3.fp lo st.hp nLocals env := by
    rw [hFp3]
    exact FrameRel.mono_heap hOk.hFrame (le_refl _)
      (fun a ha1 ha2 => hMem3Out a (Or.inr ⟨ha1, ha2⟩))
      (fun i hi => hMem3Out (st.fp + i) (Or.inl (Nat.add_lt_add_left hi _)))
  -- Phase 4: `compileEncSchema rt qS qVar rQBuf rPos scratch`
  have hLen3 : stmtCodeLen (straightStmt code3) = 2 := by
    rw [CompileOps.stmtCodeLen_straightStmt code3 hStr3]; rfl
  dsimp only [code3] at hLen3
  have hC4' : CodeAt prog fnId (basePC + 9)
      (compileStmt (basePC + 9) (compileEncSchema rt qS qVar rQBuf rPos scratch)) := by
    have h := hC4
    rw [hLen1, hLen2, hLen3, Nat.add_assoc basePC, Nat.add_assoc basePC] at h
    exact h
  have hPC3Eq : st3.pc = basePC + 9 := by
    rw [hDR3.2.1, hPC2, hLen2]; simp only [code3, List.length_cons, List.length_nil, Nat.add_assoc]
  have hExec4 := WireCodecRT.compileEncSchema_spec (w := w) (fba := fba) (csc := csc) hRT hw qS
    (maxR := maxR) (lo := lo) (hp := st.hp) (buf := st.hp) (pos0 := 0) (nWords := qWords) (st0 := st3)
    hC4' hDR3.1 hPC3Eq hqS
    (lt_add_const hqVar)
    (add_lt_add_const (by decide)) (add_lt_add_const (by decide))
    (ne_add_const hqVar)
    (add_ne_add_const (by decide)) hMaxR
    (by rw [Nat.add_assoc]; exact (fits_fbaOf_iff hOk.hFitMax _).mpr (hFp3 ▸ hHeadMax))
    (hCS3 ▸ Nat.mul_le_mul_left 3 hCS)
    hLo hOk.hLoHp ((fits_fbaOf_iff hOk.hFitMax _).mpr hOk.hHpMax)
    (Or.inr (hFp3 ▸ hHead'))
    (Or.inl (le_refl _))
    ((fits_fbaOf_iff hOk.hFitMax _).mpr hHpQMax)
    (Or.inr (hFp3 ▸ hHeadHp))
    hRQB3 hRPos3 (hFr3 qVar hqVar) hEnc
    (by simp; exact CompileOps.fits_of_le hQLen hqCapRepr.2.2.2.2)
    (by simp; exact Nat.le_trans hQLen (WireCodec.wordsFor_pos_mul hwPos))
    (fun j hj => by rw [hMem3Buf _ (Nat.le_add_right _ _)]; exact hBF2 j hj)
    (fun k hk1 hk2 => by
      simp only [WireCodec.memBit]; rw [hMem3Buf _ (Nat.le_add_right _ _)]; exact hBZ2 k hk1 hk2)
  rcases execAt_to_detReach (W := W) (maxAnsWords := maxAnsWords) hOk.hFitMax
    (hFp3 ▸ hFpMax) (hHp3 ▸ Nat.add_zero _ ▸ hHpQMax) hExec4 with
    ⟨st4, hFn4, hPC4, hDet4, ⟨hHp4, _, hPres4, hRg4, hRPos4, _, _, hSlice4, _⟩⟩
  have hFp4 : st4.fp = st3.fp := hDet4.hfp
  have hCS4 : st4.callStack = st3.callStack := hDet4.hcs
  have hB04 : st4.bank0 = st3.bank0 := hDet4.hb0
  have hFr4 : FrameRel w st4.mem st4.fp lo st.hp nLocals env :=
    WireCodecRT.frameRel_pres_compileEnc hFr3 (Nat.le_add_right nLocals 8)
      (Nat.le_add_right nLocals 1) hFp4 hPres4 hRg4
      (Or.inr (hFp3 ▸ hHead')) (Or.inl (le_refl _))
  -- Phase 5: straight 6 insns computing aWords and allocating rABuf
  let pc4 := basePC + 9 + stmtCodeLen (compileEncSchema rt qS qVar rQBuf rPos scratch)
  have hPC4' : st4.pc = pc4 := hPC4
  let code5a : List VMInstr :=
    [.load rTmp1 aCapVar 1, .const rTmp2 (w - 1), .bin .add rTmp1 rTmp1 rTmp2,
     .const rTmp2 w, .bin .div rTmp1 rTmp1 rTmp2]
  let code5 : List VMInstr := code5a ++ [.alloc rABuf rTmp1]
  have hStr5 : ∀ ins ∈ code5, isStraightInstr ins := by
    intro ins hm; simp only [code5, code5a, List.cons_append, List.nil_append, List.mem_cons,
      List.not_mem_nil, or_false] at hm
    rcases hm with rfl | rfl | rfl | rfl | rfl | rfl <;> trivial
  have hC5'' : CodeAt prog fnId pc4 code5 := by
    have hEq5 : compileStmt pc4 (straightStmt code5) = code5 :=
      CompileOps.compileStmt_straightStmt pc4 code5 hStr5
    rw [← hEq5]
    have h := hC5; rw [hLen1, hLen2, hLen3] at h
    have hPCeq : basePC + 6 + 1 + 2 + stmtCodeLen (compileEncSchema rt qS qVar rQBuf rPos scratch) = pc4 := by
      dsimp only [pc4]
    rwa [hPCeq] at h
  have haCap4 := hFr4 aCapVar haCapVar; rw [haCap, ReprFVal.nat_iff] at haCap4
  have hFp4Eq : st4.fp = st.fp := hFp4.trans hFp3
  have hW5 := detRun_wordsFor (w := w) (maxAddr := maxAddr) (capVar := aCapVar)
    (rDst := rTmp1) (rTmp1 := rTmp1) (rTmp2 := rTmp2) (cap := aCap) st4 hw hAFit
    haCap4.2.2.2.1
    (le_trans3 (Nat.le_succ _) haCap4.2.1 hOk.hHpMax)
    (hFp4Eq ▸ fp_var_le hOk.hDisj hLoMax haCapVar)
    (hFp4Eq ▸ fp_off_le hOk.hDisj hLoMax (by decide))
    (hFp4Eq ▸ fp_off_le hOk.hDisj hLoMax (by decide))
    (hFp4Eq ▸ fp_off_le hOk.hDisj hLoMax (by decide))
    (add_ne_add_const (by decide))
  rcases hW5 with ⟨hSafe5a, hBk5a, hHp5a, hFp5a, hHpEq5a, hCS5a, hB05a, hAW5a, hMem5a⟩
  have hSafe5 : detRunSafe w maxAddr code5 st4 := by
    change detRunSafe w maxAddr (code5a ++ [.alloc rABuf rTmp1]) st4
    rw [CompileOps.detRunSafe_append]
    exact ⟨hSafe5a, ⟨⟨by rw [hFp5a, hFp4Eq]; exact fp_off_le hOk.hDisj hLoMax (by decide),
      by rw [hFp5a, hFp4Eq]; exact fp_off_le hOk.hDisj hLoMax (by decide),
      by rw [hHpEq5a, hHp4, hHp3, hAW5a]; exact hHpQAMax⟩, trivial⟩⟩
  have hDR5 := DetReach.of_detRun (W := W) (w := w) (maxAddr := maxAddr)
    (maxCallDepth := maxCallDepth) (maxAnsWords := maxAnsWords)
    code5 st4 hFn4 (hPC4' ▸ hC5'') hSafe5 (by rw [hCS4, hCS3]; exact hOk.hCS)
  obtain ⟨st5, hst5⟩ : ∃ s, s = detRun code5 st4 := ⟨_, rfl⟩
  rw [← hst5] at hDR5
  have hSt5Eq : st5 = detStep1 (detRun code5a st4) (.alloc rABuf rTmp1) :=
    hst5.trans (detRun_append_singleton code5a (.alloc rABuf rTmp1) st4)
  clear hst5
  have hDet5 : DetReach (W := W) w prog maxAddr maxCallDepth maxAnsWords st4 st5 6 0 aWords := by
    have hBk5 : detRunBulk code5 st4 = 0 := by
      rw [detRunBulk_append_singleton code5a, hBk5a]; rfl
    have hHp5B : detRunHeap code5 st4 = aWords := by
      rw [detRunHeap_append_singleton code5a, hHp5a]
      dsimp only [CompileOps.detHeap1]; rw [Nat.zero_add]; exact hAW5a
    have hLenC5 : code5.length = 6 := rfl
    rw [hLenC5, hBk5, hHp5B] at hDR5
    exact hDR5.2.2
  have hFp5 : st5.fp = st.fp := by rw [hSt5Eq]; exact hFp5a.trans hFp4Eq
  have hHp5 : st5.hp = st.hp + qWords + aWords := by
    rw [hSt5Eq]; dsimp only [detStep1, VMState.setReg]; rw [hHpEq5a, hHp4, hHp3, hAW5a]
  have hCS5 : st5.callStack = st.callStack := by rw [hSt5Eq]; exact hCS5a.trans (hCS4.trans hCS3)
  have hB05 : st5.bank0 = st.bank0 := by rw [hSt5Eq]; exact hB05a.trans (hB04.trans hB03)
  have hMem5All : ∀ a, a ≠ st.fp + rABuf → a ≠ st.fp + rTmp1 → a ≠ st.fp + rTmp2 → st5.mem a = st4.mem a := by
    intro a hAB h1 h2
    rw [hSt5Eq]; dsimp only [detStep1, VMState.setReg]
    rw [hFp5a, hFp4, hFp3, Function.update_of_ne hAB]
    exact hMem5a a (by rw [hFp4, hFp3]; exact h1) (by rw [hFp4, hFp3]; exact h2) (by rw [hFp4, hFp3]; exact h1)
  have hRQB5 : st5.reg rQBuf = st.hp := by
    have hEq := hMem5All (st.fp + rQBuf)
      (add_ne_add_const (add_ne_add_const (by decide)))
      (add_ne_add_const (add_ne_add_const (by decide)))
      (add_ne_add_const (add_ne_add_const (by decide)))
    have h4 := hRg4 rQBuf (add_lt_add_const (by decide)) (add_ne_add_const (by decide))
    have h4' : st4.mem (st.fp + rQBuf) = st3.mem (st.fp + rQBuf) := by
      simpa [VMState.reg, hFp4, hFp3] using h4
    rw [VMState.reg, hFp5, hEq, h4']
    simpa [VMState.reg, hFp3] using hRQB3
  have hRPos5 : st5.reg rPos = qBits.length := by
    have hEq := hMem5All (st.fp + rPos)
      (add_ne_add_const (add_ne_add_const (by decide)))
      (add_ne_add_const (add_ne_add_const (by decide)))
      (add_ne_add_const (add_ne_add_const (by decide)))
    have h4' : st4.mem (st.fp + rPos) = qBits.length := by
      simpa [VMState.reg, hFp4, hFp3] using hRPos4
    rw [VMState.reg, hFp5, hEq, h4']
  have hRAB5 : st5.reg rABuf = st.hp + qWords := by
    rw [hSt5Eq]; simp only [detStep1, VMState.reg, VMState.setReg, Function.update_self]
    rw [hHpEq5a, hHp4, hHp3]
  clear hSt5Eq hSafe5a hFp5a hHpEq5a hCS5a hB05a hAW5a hMem5a hSafe5
  have hMem5 : ∀ a, a < st.fp + nLocals ∨ lo ≤ a → st5.mem a = st4.mem a := by
    intro a ha
    exact hMem5All a
      (ne_fp_add_of_disj hOk.hDisj (Nat.le_add_right _ _) (add_lt_add_const (by decide)) ha)
      (ne_fp_add_of_disj hOk.hDisj (Nat.le_add_right _ _) (add_lt_add_const (by decide)) ha)
      (ne_fp_add_of_disj hOk.hDisj (Nat.le_add_right _ _) (add_lt_add_const (by decide)) ha)
  have hDetPre : DetReach (W := W) w prog maxAddr maxCallDepth maxAnsWords st st5
      ((5 * qWords + 17) + (encStepBase qS + encStepPerBit qS * qBits.length) + 6) 0
      (qWords + aWords) := by
    have h12 := DetReach.trans hDet1 hDet2
    have h123 := DetReach.trans h12 hDet3
    have h1234 := DetReach.trans h123 hDet4
    have hAll := DetReach.trans h1234 hDet5
    have hStEq : 6 + (5 * qWords + 9) + 2 + (encStepBase qS + encStepPerBit qS * qBits.length) + 6 =
        (5 * qWords + 17) + (encStepBase qS + encStepPerBit qS * qBits.length) + 6 := by
      congr 2; rw [Nat.add_comm 6, Nat.add_assoc (5 * qWords), Nat.add_assoc (5 * qWords)]
    have hHpEq : 0 + qWords + 0 + 0 + aWords = qWords + aWords := by
      simp only [Nat.zero_add, Nat.add_zero]
    exact DetReach.mono hAll (Nat.le_of_eq hStEq) (Nat.le_refl 0) (Nat.le_of_eq hHpEq)
  have hRegPre : RegionPreserved st.fp lo st.hp st.mem st5.mem := by
    refine ⟨fun a ha => ?_, fun a ha1 ha2 => ?_⟩
    · have haLtN : a < st.fp + nLocals := Nat.lt_of_lt_of_le ha (Nat.le_add_right _ _)
      have haLtHp : a < st.hp :=
        Nat.lt_of_lt_of_le haLtN (le_trans3 (Nat.le_add_right _ _) hOk.hDisj hOk.hLoHp)
      rw [hMem5 a (Or.inl haLtN),
          hPres4 a (Or.inl (hFp3 ▸ ha)) (Or.inl haLtHp),
          hMem3Out a (Or.inl haLtN)]
    · rw [hMem5 a (Or.inr ha1),
          hPres4 a (Or.inr (hFp3 ▸ Nat.le_trans hHead' ha1)) (Or.inl ha2),
          hMem3Out a (Or.inr ⟨ha1, ha2⟩)]
  have hSlice5 : BufSliceEq w st5.mem st.hp 0 qBits :=
    WireCodec.bufSliceEq_agree hSlice4 (fun k _ => hMem5 _ (Or.inr (Nat.le_trans hOk.hLoHp (Nat.le_add_right _ _))))
  have hLocPre : ∀ i < nLocals, st5.mem (st.fp + i) = st.mem (st.fp + i) := by
    intro i hi
    have h43 := hRg4 i (lt_add_const hi) (ne_add_const hi)
    have h43' : st4.mem (st.fp + i) = st3.mem (st.fp + i) := by simpa [VMState.reg, hFp4, hFp3] using h43
    rw [hMem5 (st.fp + i) (Or.inl (Nat.add_lt_add_left hi _)), h43',
        hMem3Out (st.fp + i) (Or.inl (Nat.add_lt_add_left hi _))]
  exact ⟨st5,
    { hFn := hDR5.1, hPC := by rw [hDR5.2.1, hPC4']; rfl, hfp := hFp5, hHp := hHp5,
      hcs := hCS5, hb0 := hB05, hRQB := hRQB5, hRPos := hRPos5, hRAB := hRAB5,
      hDet := hDetPre, hReg := hRegPre, hSlice := hSlice5, hLoc := hLocPre }⟩

private theorem jointReach_oracle
    {ι : Type} {W : OracleSpec ι} [BitCodec W.Domain] [BitCodec (Σ q : W.Domain, W.Range q)]
    {w lo maxAddr maxCallDepth maxAnsWords stepMult fnId basePC nLocals dst : Nat}
    {prog : VMProg} {rt : WireRTIds} {qS aS : WireSchema} {qVar qCapVar aCapVar : FVar}
    {oracleSem : OracleHandler W} {st : VMState} {env : FEnv} {budget : FCost}
    (hw : 64 ≤ w) (hLo : 1 ≤ lo) (hRT : WireRTLoaded w prog rt)
    (hCode : CodeAt prog fnId basePC
      (compileStmt basePC (compileOracle rt w nLocals dst qS aS qVar qCapVar aCapVar)))
    (hOk : FunStateOk w fnId basePC nLocals lo maxAddr maxCallDepth st env)
    (hHead : st.fp + nLocals + 8 + max (encScratchRegs qS) (decScratchRegs aS) + rtMaxRegs ≤ lo)
    (hCS : st.callStack.length + 1 ≤ maxCallDepth)
    (hqS : qS.fitsW w) (haS : aS.fitsW w)
    (hdst : dst < nLocals) (hqVar : qVar < nLocals) (hqCapVar : qCapVar < nLocals)
    (haCapVar : aCapVar < nLocals)
    (hOracle : OracleHandlerSound (W := W) w maxAnsWords stepMult oracleSem)
    (hNoNone : none ∉ support (evalFStmtStep oracleSem #[] (fun _ _ => pure none)
      (.oracle dst qS aS qVar qCapVar aCapVar) env))
    (hBud : ∀ env' c, some (env', c) ∈ support (evalFStmtStep oracleSem #[] (fun _ _ => pure none)
      (.oracle dst qS aS qVar qCapVar aCapVar) env) → costLe c budget)
    (hHpBud : st.hp + budget.heap ≤ maxAddr) :
    JointReach (W := W) w prog fnId
      (basePC + stmtCodeLen (compileOracle rt w nLocals dst qS aS qVar qCapVar aCapVar))
      nLocals lo maxAddr maxCallDepth maxAnsWords stepMult 0 st
      (evalFStmtStep oracleSem #[] (fun _ _ => pure none)
        (.oracle dst qS aS qVar qCapVar aCapVar) env) budget := by
  classical
  have hQCapNat : ∃ qCap, env qCapVar = .nat qCap := by
    cases hq : env qCapVar with
    | nat n => exact ⟨n, rfl⟩
    | _ => exfalso; apply hNoNone; simp [evalFStmtStep, hq]
  have hACapNat : ∃ aCap, env aCapVar = .nat aCap := by
    rcases hQCapNat with ⟨qCap, hq⟩
    cases ha : env aCapVar with
    | nat n => exact ⟨n, rfl⟩
    | _ => exfalso; apply hNoNone; simp [evalFStmtStep, hq, ha]
  rcases hQCapNat with ⟨qCap, hqCap⟩
  rcases hACapNat with ⟨aCap, haCap⟩
  have hNoSem : none ∉ support (oracleSem qS aS (env qVar) qCap aCap) := by
    intro hmem; apply hNoNone
    simp only [evalFStmtStep, hqCap, haCap, fOptMap, mem_support_bind_iff]
    exact ⟨none, hmem, by simp⟩
  have hBudSem : ∀ ansVal c, some (ansVal, c) ∈ support (oracleSem qS aS (env qVar) qCap aCap) →
      costLe c budget := by
    intro ansVal c hmem
    apply hBud (Function.update env dst ansVal) c
    simp only [evalFStmtStep, hqCap, haCap, fOptMap, mem_support_bind_iff]
    exact ⟨some (ansVal, c), hmem, by simp⟩
  have hqCapRepr := hOk.hFrame qCapVar hqCapVar; rw [hqCap, ReprFVal.nat_iff] at hqCapRepr
  have haCapRepr := hOk.hFrame aCapVar haCapVar; rw [haCap, ReprFVal.nat_iff] at haCapRepr
  have hqValFit : (env qVar).fitsW w := (hOk.hFrame qVar hqVar).fitsW
  rcases hOracle qS aS (env qVar) qCap aCap budget hqS haS hqValFit hqCapRepr.2.2.2.2
    haCapRepr.2.2.2.2 hNoSem hBudSem with
    ⟨qBits, q, qRest, ansValOf, costOf, hEnc, hQLen, hQFit, hAFit, hQDec, ⟨ans0⟩, hAns, hSemEq⟩
  have hAns0Mem : some (ansValOf ans0, costOf ans0) ∈ support (oracleSem qS aS (env qVar) qCap aCap) := by
    rw [hSemEq]; simp only [mem_support_bind_iff]
    exact ⟨ans0, by simp, by simp⟩
  have hBud0 : costLe (costOf ans0) budget := hBudSem (ansValOf ans0) (costOf ans0) hAns0Mem
  have hOracHp : oracleHeap w aS qCap aCap ≤ budget.heap := by
    rcases (hAns ans0).2.2 with ⟨_, _, _, _, _, hHp0⟩
    exact Nat.le_trans hHp0 hBud0.2.2.2
  let rQBuf   := nLocals + 0
  let rPos    := nLocals + 1
  let rQWords := nLocals + 2
  let rABuf   := nLocals + 3
  let rOk     := nLocals + 4
  let scratch := nLocals + 8
  let maxR    := nLocals + 8 + max (encScratchRegs qS) (decScratchRegs aS) + rtMaxRegs
  let qWords  := wordsFor w qCap
  let aWords  := wordsFor w aCap
  have hwPos : 1 ≤ w := hw_pos hw
  have hLoMax : lo ≤ maxAddr := Nat.le_trans hOk.hLoHp hOk.hHpMax
  have hHead' : st.fp + maxR ≤ lo := by simpa only [maxR, Nat.add_assoc] using hHead
  have hFpMax : st.fp ≤ maxAddr := add_le_left (Nat.le_trans hHead' hLoMax)
  have hMaxHp : st.hp + qWords + aWords + decHeapBound aS aCap ≤ maxAddr := by
    have hOrac' : st.hp + (qWords + aWords + decHeapBound aS aCap) ≤ maxAddr :=
      Nat.le_trans (Nat.add_le_add_left hOracHp _) hHpBud
    simpa only [Nat.add_assoc] using hOrac'
  have hHpQMax : st.hp + qWords ≤ maxAddr := add_le_left (add_le_left hMaxHp)
  have hHpQAMax : st.hp + qWords + aWords ≤ maxAddr := add_le_left hMaxHp
  have hEncMaxR : nLocals + 8 + encScratchRegs qS + rtMaxRegs ≤ maxR :=
    Nat.add_le_add_right (Nat.add_le_add_left (Nat.le_max_left _ _) _) _
  have hDecMaxR : nLocals + 8 + decScratchRegs aS + rtMaxRegs ≤ maxR :=
    Nat.add_le_add_right (Nat.add_le_add_left (Nat.le_max_right _ _) _) _
  rcases oracle_pre_det (W := W) (maxAnsWords := maxAnsWords) hw hLo hRT hCode hOk
    hEncMaxR hHead' hCS hqS hqVar hqCapVar haCapVar hqCap haCap hEnc hQLen hQFit hAFit hHpQAMax with
    ⟨st5, hPre⟩
  -- Decompose CodeAt for Phases 6, 7, 8
  have hCode' := hCode
  unfold compileOracle at hCode'
  have hR5 := Stmt.CodeAt_seq_right (Stmt.CodeAt_seq_right (Stmt.CodeAt_seq_right
    (Stmt.CodeAt_seq_right (Stmt.CodeAt_seq_right hCode'))))
  have hC6 := Stmt.CodeAt_seq_left hR5
  have hR6 := Stmt.CodeAt_seq_right hR5
  have hC7 := Stmt.CodeAt_seq_left hR6
  have hC8 := Stmt.CodeAt_seq_right hR6
  have hLen1 : stmtCodeLen (straightStmt [VMInstr.load (nLocals + 5) qCapVar 1,
      VMInstr.const (nLocals + 6) (w - 1), VMInstr.bin .add (nLocals + 5) (nLocals + 5) (nLocals + 6),
      VMInstr.const (nLocals + 6) w, VMInstr.bin .div (nLocals + 2) (nLocals + 5) (nLocals + 6),
      VMInstr.mov (nLocals + 8) (nLocals + 2)]) = 6 := by
    rw [CompileOps.stmtCodeLen_straightStmt _ (by
      intro ins hm; simp only [List.mem_cons, List.not_mem_nil, or_false] at hm
      rcases hm with rfl | rfl | rfl | rfl | rfl | rfl <;> trivial)]; rfl
  have hLen3 : stmtCodeLen (straightStmt [VMInstr.mov nLocals (nLocals + 8),
      VMInstr.const (nLocals + 1) 0]) = 2 := by
    rw [CompileOps.stmtCodeLen_straightStmt _ (by
      intro ins hm; simp only [List.mem_cons, List.not_mem_nil, or_false] at hm
      rcases hm with rfl | rfl <;> trivial)]; rfl
  have hLen5 : stmtCodeLen (straightStmt [VMInstr.load (nLocals + 5) aCapVar 1,
      VMInstr.const (nLocals + 6) (w - 1), VMInstr.bin .add (nLocals + 5) (nLocals + 5) (nLocals + 6),
      VMInstr.const (nLocals + 6) w, VMInstr.bin .div (nLocals + 5) (nLocals + 5) (nLocals + 6),
      VMInstr.alloc (nLocals + 3) (nLocals + 5)]) = 6 := by
    rw [CompileOps.stmtCodeLen_straightStmt _ (by
      intro ins hm; simp only [List.mem_cons, List.not_mem_nil, or_false] at hm
      rcases hm with rfl | rfl | rfl | rfl | rfl | rfl <;> trivial)]; rfl
  let pc4 := basePC + 9 + stmtCodeLen (compileEncSchema rt qS qVar rQBuf rPos scratch)
  have hFetchQ : fetchInstr prog fnId (pc4 + 6) = some (.query rQBuf rPos rABuf rQWords) := by
    have h := hC6 0 (by simp [compileStmt])
    simp only [stmtCodeLen, Nat.add_zero, hLen1, hLen3, hLen5] at h
    exact h
  have hUnpack5 : unpackWords w st5.mem (st5.reg rQBuf) (st5.reg rPos) = qBits := by
    rw [hPre.hRQB, hPre.hRPos]; exact WireCodec.unpackWords_eq_of_buf hwPos hPre.hSlice
  have hQSafe : LocalStepSafe (W := W) w maxAddr maxCallDepth maxAnsWords st5
      (.query rQBuf rPos rABuf rQWords) := by
    refine ⟨hPre.hfp ▸ hFpMax,
            hPre.hcs ▸ hOk.hCS,
            hPre.hfp ▸ fp_off_le hOk.hDisj hLoMax (by decide),
            hPre.hfp ▸ fp_off_le hOk.hDisj hLoMax (by decide),
            hPre.hfp ▸ fp_off_le hOk.hDisj hLoMax (by decide),
            hPre.hfp ▸ fp_off_le hOk.hDisj hLoMax (by decide),
            by rw [hPre.hRQB, hPre.hRPos]
               exact Nat.le_trans (Nat.add_le_add_left (WireCodec.wordsFor_mono (w := w) hQLen) _) hHpQMax,
            by rw [hPre.hRAB]; exact hHpQMax,
            ?_⟩
    intro q' rest' ans' hDec'
    rw [hUnpack5, hQDec] at hDec'
    simp only [Option.some.injEq, Prod.mk.injEq] at hDec'
    rcases hDec' with ⟨rfl, rfl⟩
    have hA := hAns ans'
    dsimp only
    rw [WireCodec.packBits_length hwPos, hPre.hRAB]
    exact ⟨hA.2.1, Nat.le_trans (Nat.add_le_add_left (WireCodec.wordsFor_mono (w := w) hA.1) _) hHpQAMax⟩
  let st6Of : W.Range q → VMState := fun ans =>
    let bits := BitCodec.encode (⟨q, ans⟩ : Σ q' : W.Domain, W.Range q')
    let ws := packBits w bits
    { st5 with
      pc := st5.pc + 1
      mem := Function.update (writeWords st5.mem (st.hp + qWords) ws) (st.fp + rQWords) bits.length
      steps := st5.steps + 1
      bulkWords := st5.bulkWords + wordsFor w qBits.length
      queries := st5.queries + 1 }
  have hUnpack5' : unpackWords w st5.mem st.hp qBits.length = qBits :=
    WireCodec.unpackWords_eq_of_buf hwPos hPre.hSlice
  have hPC5 : st5.pc = pc4 + 6 := hPre.hPC
  have hRQB5 : st5.reg rQBuf = st.hp := hPre.hRQB
  have hRPos5 : st5.reg rPos = qBits.length := hPre.hRPos
  have hRAB5 : st5.reg rABuf = st.hp + qWords := hPre.hRAB
  have hStepQ : vmStep (W := W) w prog st5 =
      (fun ans => some (.running (st6Of ans))) <$> (query (spec := unifSpec + W) (.inr q)) := by
    have hFitQ : Fits w (st.hp + wordsFor w qBits.length) :=
      CompileOps.fits_of_le
        (Nat.le_trans (Nat.add_le_add_left (WireCodec.wordsFor_mono (w := w) hQLen) _) hHpQMax)
        hOk.hFitMax
    simp only [vmStep, hPre.hFn, hPC5, hFetchQ, vmQueryStep, hRQB5, hRPos5, hRAB5,
      hPre.hfp, hUnpack5', hQDec, hFitQ, ↓reduceIte, map_eq_bind_pure_comp, bind_assoc]
    congr 1; funext ans
    have hA := hAns ans
    have hFitB : Fits w (BitCodec.encode (⟨q, ans⟩ : Σ q' : W.Domain, W.Range q')).length :=
      CompileOps.fits_of_le hA.1 haCapRepr.2.2.2.2
    have hFitO : Fits w (st.hp + qWords + (packBits w (BitCodec.encode (⟨q, ans⟩ : Σ q' : W.Domain, W.Range q'))).length) := by
      rw [WireCodec.packBits_length hwPos]
      exact CompileOps.fits_of_le
        (Nat.le_trans (Nat.add_le_add_left (WireCodec.wordsFor_mono (w := w) hA.1) _) hHpQAMax)
        hOk.hFitMax
    simp [hFitB, hFitO, st6Of, hPre.hFn, hPC5, hPre.hfp]
  have hFetchC7 : fetchInstr prog fnId (pc4 + 7) = some (.const rPos 0) := by
    have h := hC7 0 (by simp [compileStmt])
    simp only [stmtCodeLen, Nat.add_zero, hLen1, hLen3, hLen5] at h
    exact h
  have hC8' : CodeAt prog fnId (pc4 + 8)
      (compileStmt (pc4 + 8) (compileDecSchema rt aS rABuf rPos rQWords rOk dst scratch)) := by
    have h := hC8
    simp only [stmtCodeLen, Nat.add_zero, hLen1, hLen3, hLen5] at h
    exact h
  have hEndPC : pc4 + 8 + stmtCodeLen (compileDecSchema rt aS rABuf rPos rQWords rOk dst scratch) =
      basePC + stmtCodeLen (compileOracle rt w nLocals dst qS aS qVar qCapVar aCapVar) := by
    unfold compileOracle
    dsimp only [pc4, rQBuf, rPos, rQWords, rABuf, rOk, scratch]
    simp only [stmtCodeLen, Nat.add_zero, hLen1, hLen3, hLen5, ← Nat.add_assoc]
  have hPostOf : ∀ (ans : W.Range q),
      ∃ stEnd : VMState,
        OraclePost (W := W) w lo maxAddr maxCallDepth maxAnsWords fnId
          (basePC + stmtCodeLen (compileOracle rt w nLocals dst qS aS qVar qCapVar aCapVar))
          nLocals dst (1 + (decStepBase aS + decStepPerBit aS * aCap)) (decHeapBound aS aCap)
          prog st (st6Of ans) env (ansValOf ans) stEnd := by
    intro ans
    have hA := hAns ans
    rcases hA.2.2 with ⟨aRest, hADec, _⟩
    rcases oracle_post_det (W := W) (w := w) (lo := lo) (maxAddr := maxAddr)
      (maxCallDepth := maxCallDepth) (maxAnsWords := maxAnsWords)
      (fnId := fnId) (pc7 := pc4 + 7) (nLocals := nLocals) (dst := dst) (maxR := maxR)
      (qWords := qWords) (aCap := aCap) (st := st) (st5 := st5) (st6 := st6Of ans) (env := env)
      hw hLo hRT haS hdst hDecMaxR hHead' hOk.hDisj hOk.hLoHp hOk.hHpMax hOk.hFitMax hMaxHp hCS
      haCapRepr.2.2.2.2 hA.1 hADec hFetchC7 hC8'
      hPre.hFn (by dsimp only [st6Of]; rw [hPre.hPC]) hPre.hfp hPre.hHp hPre.hcs hPre.hb0 rfl
      (by simpa [VMState.reg, hPre.hfp] using hPre.hRAB) hOk.hFrame hPre.hReg hPre.hLoc with
      ⟨stEnd, hP⟩
    exact ⟨stEnd, { hP with hPC := hP.hPC.trans hEndPC }⟩
  let stEndOf : W.Range q → VMState := fun ans => (hPostOf ans).choose
  have hPostSpec : ∀ (ans : W.Range q),
      OraclePost (W := W) w lo maxAddr maxCallDepth maxAnsWords fnId
        (basePC + stmtCodeLen (compileOracle rt w nLocals dst qS aS qVar qCapVar aCapVar))
        nLocals dst (1 + (decStepBase aS + decStepPerBit aS * aCap)) (decHeapBound aS aCap)
        prog st (st6Of ans) env (ansValOf ans) (stEndOf ans) :=
    fun ans => (hPostOf ans).choose_spec
  have hStepsLe :
      ((5 * qWords + 17) + (encStepBase qS + encStepPerBit qS * qBits.length) + 6) + 1 +
      (1 + (decStepBase aS + decStepPerBit aS * aCap)) ≤ oracleSteps w qS aS qCap aCap := by
    unfold oracleSteps
    have hAssoc :
        ((5 * qWords + 17) + (encStepBase qS + encStepPerBit qS * qBits.length) + 6) + 1 +
          (1 + (decStepBase aS + decStepPerBit aS * aCap)) =
        ((5 * qWords + 17) + (encStepBase qS + encStepPerBit qS * qBits.length) + 8) +
          (decStepBase aS + decStepPerBit aS * aCap) := by
      simp only [← Nat.add_assoc]
    rw [hAssoc]
    exact Nat.add_le_add_right (Nat.add_le_add_right
      (Nat.add_le_add_left (Nat.add_le_add_left (Nat.mul_le_mul_left _ hQLen) _) _) 8) _
  exact oracle_assemble_joint (ans0 := ans0) (qS := qS) (aS := aS) (qCap := qCap) (aCap := aCap)
    (by simp only [evalFStmtStep, hqCap, haCap, hSemEq, fOptMap, map_eq_bind_pure_comp,
          bind_assoc, pure_bind]; rfl)
    (hPre.hFn ▸ hPre.hPC ▸ hFetchQ) hQSafe hStepQ
    (fun ans => ⟨rfl, rfl, rfl, rfl⟩)
    hPre.hDet hPostSpec
    hStepsLe
    hQLen
    (fun ans => hBudSem (ansValOf ans) (costOf ans) (by
      rw [hSemEq]; simp only [mem_support_bind_iff]; exact ⟨ans, by simp, by simp⟩))
    (fun ans => by rcases (hAns ans).2.2 with ⟨_, _, h1, h2, h3, h4⟩; exact ⟨h1, h2, h3, h4⟩)
    rfl

/-! ## Section 5: Structural Compiler Soundness (`compileFStmt_sound`, `compileFProg_sound`) -/

private theorem jointReach_whileTrue_head
    {ι : Type} {W : OracleSpec ι} [BitCodec W.Domain] [BitCodec (Σ q : W.Domain, W.Range q)]
    {w fnId basePC nLocals lo maxAddr maxCallDepth maxAnsWords stepMult cond : Nat}
    {prog : VMProg} {oracleSem : OracleHandler W} {p : FProg}
    {body : FStmt} {bodyStmt : Stmt}
    (hw : 64 ≤ w) (hMult : 6 ≤ stepMult) (hcond : cond < nLocals)
    (hNE : ∀ q : W.Domain, Nonempty (W.Range q))
    (hCode : CodeAt prog fnId basePC (compileStmt basePC (compileWhileTrue nLocals cond bodyStmt))) :
    ∀ (fuel : Nat) {callDepth : Nat} {st : VMState} {env : FEnv} {budget : FCost} {b : Bool},
      FunStateOk w fnId (basePC + 2) nLocals lo maxAddr maxCallDepth st env →
      UnitAt lo st →
      env cond = .bool b →
      st.reg nLocals = (if b then 1 else 0) →
      st.reg (nLocals + 1) = 0 →
      FExecSafe w oracleSem p fuel callDepth (.whileTrue cond body) env →
      none ∉ support (evalFStmt oracleSem p fuel (.whileTrue cond body) env) →
      (∀ env' c, some (env', c) ∈ support (evalFStmt oracleSem p fuel (.whileTrue cond body) env) →
        costLe c budget) →
      st.hp + budget.heap ≤ maxAddr →
      (∀ k < fuel, ∀ st1 env1 bud1,
        FunStateOk w fnId (basePC + 3) nLocals lo maxAddr maxCallDepth st1 env1 →
        UnitAt lo st1 →
        st1.fp = st.fp → st1.callStack = st.callStack →
        FExecSafe w oracleSem p k callDepth body env1 →
        none ∉ support (evalFStmt oracleSem p k body env1) →
        (∀ env' c, some (env', c) ∈ support (evalFStmt oracleSem p k body env1) → costLe c bud1) →
        st1.hp + bud1.heap ≤ maxAddr →
        JointReach (W := W) w prog fnId (basePC + 3 + stmtCodeLen bodyStmt)
          nLocals lo maxAddr maxCallDepth maxAnsWords stepMult 0 st1
          (evalFStmt oracleSem p k body env1) bud1) →
      JointReach (W := W) w prog fnId
        (basePC + stmtCodeLen (compileWhileTrue nLocals cond bodyStmt))
        nLocals lo maxAddr maxCallDepth maxAnsWords stepMult 2 st
        (evalFStmt oracleSem p fuel (.whileTrue cond body) env) budget
  | 0, _, st, env, budget, b, hOk, _, hb, hR0, hR1, hSafe, _, hBud, _, _ => by
      simp only [FExecSafe] at hSafe
      have hbf : b = false := by rw [hb] at hSafe; cases hSafe; rfl
      subst hbf
      have hSteps : 1 ≤ budget.steps := by
        have h := hBud env { steps := 1 } (by simp [evalFStmt, evalFStmtStep, hb])
        exact h.1
      simpa only [evalFStmt, evalFStmtStep, hb] using
        jointReach_whileTrue_exit (W := W) (Nat.le_trans (by decide : 3 ≤ 6) hMult) hCode hOk hR0 hR1 hSteps
  | fuel + 1, callDepth, st, env, budget, b, hOk, hUnit, hb, hR0, hR1, hSafe, hNoNone, hBud, hHpB, hBody => by
      cases b with
      | false =>
          have hSteps : 1 ≤ budget.steps := by
            have h := hBud env { steps := 1 } (by simp [evalFStmt, evalFStmtStep, hb])
            exact h.1
          simpa only [evalFStmt, evalFStmtStep, hb] using
            jointReach_whileTrue_exit (W := W) (Nat.le_trans (by decide : 3 ≤ 6) hMult) hCode hOk hR0 hR1 hSteps
      | true =>
          simp only [FExecSafe, hb] at hSafe
          rcases hSafe with ⟨hSafeB, hSafeRest⟩
          have hEvalEq : evalFStmt oracleSem p (fuel + 1) (.whileTrue cond body) env =
              fOptBind (evalFStmt oracleSem p fuel body env) fun p1 =>
                fOptMap (fun q1 => (q1.1, { steps := 1 } + p1.2 + q1.2))
                  (evalFStmt oracleSem p fuel (.whileTrue cond body) p1.1) := by
            simp only [evalFStmt, evalFStmtStep, hb]
          rw [hEvalEq] at hNoNone hBud ⊢
          have hNoB : none ∉ support (evalFStmt oracleSem p fuel body env) := by
            intro hm; apply hNoNone
            simp only [fOptBind, mem_support_bind_iff]
            exact ⟨none, hm, by simp⟩
          have hNoRest : ∀ env1 c1, some (env1, c1) ∈ support (evalFStmt oracleSem p fuel body env) →
              none ∉ support (evalFStmt oracleSem p fuel (.whileTrue cond body) env1) := by
            intro env1 c1 h1 hm; apply hNoNone
            simp only [fOptBind, fOptMap, mem_support_bind_iff]
            exact ⟨some (env1, c1), h1, by simp only [mem_support_bind_iff]; exact ⟨none, hm, by simp⟩⟩
          have hRestNE : ∀ env1 c1, some (env1, c1) ∈ support (evalFStmt oracleSem p fuel body env) →
              ∃ env2 c2, some (env2, c2) ∈ support (evalFStmt oracleSem p fuel (.whileTrue cond body) env1) := by
            intro env1 c1 h1
            rcases support_nonempty_of_nonempty hNE
              (evalFStmt oracleSem p fuel (.whileTrue cond body) env1) with ⟨x, hx⟩
            cases x with
            | none => exact absurd hx (hNoRest env1 c1 h1)
            | some p2 => exact ⟨p2.1, p2.2, hx⟩
          have hBudB : ∀ env1 c1, some (env1, c1) ∈ support (evalFStmt oracleSem p fuel body env) →
              costLe c1 (costSub budget { steps := 1 }) ∧ costLe ({ steps := 1 } + c1) budget := by
            intro env1 c1 h1
            rcases hRestNE env1 c1 h1 with ⟨env2, c2, h2⟩
            have hAll : costLe ({ steps := 1 } + c1 + c2) budget := by
              apply hBud env2 ({ steps := 1 } + c1 + c2)
              simp only [fOptBind, fOptMap, mem_support_bind_iff]
              exact ⟨some (env1, c1), h1, by
                simp only [mem_support_bind_iff]; exact ⟨some (env2, c2), h2, by simp⟩⟩
            have hle1 : costLe ({ steps := 1 } + c1) budget := costLe_of_add_left hAll
            exact ⟨costLe_sub_of_add hle1, hle1⟩
          have hSteps : 1 ≤ budget.steps := by
            rcases support_nonempty_of_nonempty hNE (evalFStmt oracleSem p fuel body env) with ⟨x, hx⟩
            cases x with
            | none => exact absurd hx hNoB
            | some p1 => exact Nat.le_trans (Nat.le_add_right 1 _) (hBudB p1.1 p1.2 hx).2.1
          have hNextBool : ∀ env1 c1, some (env1, c1) ∈ support (evalFStmt oracleSem p fuel body env) →
              (∃ b1 : Bool, env1 cond = .bool b1) ∧
              2 ≤ stepMult * (costSub budget ({ steps := 1 } + c1)).steps := by
            intro env1 c1 h1
            have hS := hSafeRest env1 c1 h1
            have hB1 : ∃ b1 : Bool, env1 cond = .bool b1 := by
              cases fuel with
              | zero => simp only [FExecSafe] at hS; exact ⟨false, hS⟩
              | succ f' =>
                  simp only [FExecSafe] at hS
                  cases hc : env1 cond with
                  | bool b1 => exact ⟨b1, rfl⟩
                  | _ => simp [hc] at hS
            refine ⟨hB1, ?_⟩
            rcases hRestNE env1 c1 h1 with ⟨env2, c2, h2⟩
            have hAll : costLe ({ steps := 1 } + c1 + c2) budget := by
              apply hBud env2 ({ steps := 1 } + c1 + c2)
              simp only [fOptBind, fOptMap, mem_support_bind_iff]
              exact ⟨some (env1, c1), h1, by
                simp only [mem_support_bind_iff]; exact ⟨some (env2, c2), h2, by simp⟩⟩
            have hc2Pos : 1 ≤ c2.steps := by
              rcases hB1 with ⟨b1, hb1⟩
              cases fuel with
              | zero =>
                  simp only [evalFStmt, evalFStmtStep, hb1] at h2
                  cases b1 <;> simp [fOptBind] at h2; rcases h2 with ⟨_, rfl⟩; simp
              | succ f' =>
                  cases b1 with
                  | false => simp [evalFStmt, evalFStmtStep, hb1] at h2; rcases h2 with ⟨_, rfl⟩; simp
                  | true =>
                      simp only [evalFStmt, evalFStmtStep, hb1, fOptBind, fOptMap, mem_support_bind_iff] at h2
                      rcases h2 with ⟨y, _, hy⟩; cases y with
                      | none => simp at hy
                      | some py =>
                          simp only [mem_support_bind_iff] at hy
                          rcases hy with ⟨z, _, hz⟩; cases z with
                          | none => simp at hz
                          | some pz =>
                              simp at hz; rcases hz with ⟨_, rfl⟩
                              exact Nat.le_trans (Nat.le_add_right 1 _) (Nat.le_add_right _ _)
            have hRemPos : 1 ≤ (costSub budget ({ steps := 1 } + c1)).steps :=
              Nat.le_trans hc2Pos (Nat.le_sub_of_add_le' hAll.1)
            exact le_trans3 (by decide : 2 ≤ 6) hMult (Nat.le_mul_of_pos_right _ hRemPos)
          exact jointReach_whileTrue_at_head (W := W) hw hMult hcond hCode hOk hb hR0 hR1 hSteps
            (fun st1 hOk1 hFp1 hHp1 hCS1 _ hMem1 =>
              hBody fuel (Nat.lt_succ_self fuel) st1 env (costSub budget { steps := 1 }) hOk1
                ⟨hHp1 ▸ hUnit.1, hMem1 ▸ hUnit.2⟩ hFp1 hCS1 hSafeB hNoB
                (fun e1 c1 hm => (hBudB e1 c1 hm).1) (hHp1 ▸ hHpB))
            (fun st2 env1 c1 h1 hCle hOk2 hFp2 hCS2 _ hHpLo hHpHi hReg hB1 => by
              rcases hB1 with ⟨b1, hb1, hRR0, hRR1⟩
              have hUnit2 : UnitAt lo st2 :=
                ⟨Nat.le_trans hUnit.1 hHpLo, by rw [hReg.2 lo (le_refl _) hUnit.1]; exact hUnit.2⟩
              have hBudRest : ∀ env2 c2,
                  some (env2, c2) ∈ support (evalFStmt oracleSem p fuel (.whileTrue cond body) env1) →
                  costLe c2 (costSub budget ({ steps := 1 } + c1)) := by
                intro env2 c2 h2
                have hAll : costLe ({ steps := 1 } + c1 + c2) budget := by
                  apply hBud env2 ({ steps := 1 } + c1 + c2)
                  simp only [fOptBind, fOptMap, mem_support_bind_iff]
                  exact ⟨some (env1, c1), h1, by
                    simp only [mem_support_bind_iff]; exact ⟨some (env2, c2), h2, by simp⟩⟩
                exact costLe_sub_of_add hAll
              have hcHp : c1.heap ≤ budget.heap := by
                have h := hCle.2.2.2; change 0 + c1.heap ≤ budget.heap at h; rwa [Nat.zero_add] at h
              have hHp2 : st2.hp + (costSub budget ({ steps := 1 } + c1)).heap ≤ maxAddr := by
                change st2.hp + (budget.heap - (0 + c1.heap)) ≤ maxAddr
                rw [Nat.zero_add]
                exact hp_sub_le_maxAddr hHpB hHpHi hcHp
              exact jointReach_whileTrue_head hw hMult hcond hNE hCode fuel hOk2 hUnit2 hb1 hRR0 hRR1
                (hSafeRest env1 c1 h1) (hNoRest env1 c1 h1) hBudRest hHp2
                (fun k hk st1' env1' bud1' hOk1' hUnit1' hFp1' hCS1' =>
                  hBody k (Nat.lt_trans hk (Nat.lt_succ_self fuel)) st1' env1' bud1' hOk1' hUnit1'
                    (hFp1'.trans hFp2) (hCS1'.trans hCS2)))
            hNextBool

private def natOpFits (w : Nat) (env : FEnv) : FStmt → Prop
  | .natOp _ op a b => match env a, env b with | .nat va, .nat vb => (op.eval va vb).fitsW w | _, _ => False
  | _ => True

private theorem pureAtom_fitsW_out {w nLocals maxAddr : Nat} {arities : Array Nat}
    {s : FStmt} {env env' : FEnv} {c : FCost}
    (hw : 64 ≤ w) (hMax : Fits w maxAddr) (hHp : c.heap ≤ maxAddr)
    (hEnv : ∀ i < nLocals, (env i).fitsW w) (hWF : s.wf arities w nLocals)
    (hEval : evalPureAtom s env = some (env', c))
    (hNat : natOpFits w env s) :
    ∀ i < nLocals, (env' i).fitsW w := by
  have upd : ∀ d (v : FVal), v.fitsW w → ∀ i < nLocals, (Function.update env d v i).fitsW w := by
    intro d v hv i hi; by_cases h : i = d
    · subst h; simpa using hv
    · simpa [Function.update_of_ne h] using hEnv i hi
  rcases hWF with ⟨hMaxV, hMeta⟩
  cases s with
  | mov d src =>
      simp only [evalPureAtom, Option.some.injEq, Prod.mk.injEq] at hEval; rcases hEval with ⟨rfl, _⟩
      simp only [FStmt.maxVar] at hMaxV; exact upd d _ (hEnv src (max2_lt_2 hMaxV))
  | constUnit d | constBool d _ | mkNil d =>
      simp only [evalPureAtom, Option.some.injEq, Prod.mk.injEq] at hEval; rcases hEval with ⟨rfl, _⟩
      exact upd d _ trivial
  | constNat d _ | constBytesLit d _ =>
      simp only [evalPureAtom, Option.some.injEq, Prod.mk.injEq] at hEval; rcases hEval with ⟨rfl, _⟩
      exact upd d _ hMeta
  | constZeroBytes d lv =>
      simp only [FStmt.maxVar] at hMaxV
      cases h : env lv <;> simp only [evalPureAtom, h] at hEval <;> try contradiction
      cases hEval; have hf := hEnv lv (max2_lt_2 hMaxV); rw [h] at hf
      exact upd d _ (by simpa [FVal.fitsW] using hf)
  | natOp d op a b =>
      cases ha : env a <;> cases hb : env b <;> simp only [evalPureAtom, ha, hb] at hEval <;> try contradiction
      cases hEval; simp only [natOpFits, ha, hb] at hNat; exact upd d _ hNat
  | boolNot d src | isNil d src =>
      cases hs : env src <;> simp only [evalPureAtom, hs] at hEval <;> try contradiction
      cases hEval; exact upd d _ trivial
  | bytesEq d a b | bytesLt d a b =>
      cases ha : env a <;> cases hb : env b <;> simp only [evalPureAtom, ha, hb] at hEval <;> try contradiction
      cases hEval; exact upd d _ trivial
  | mkTuple d args =>
      simp only [evalPureAtom, Option.some.injEq, Prod.mk.injEq] at hEval; rcases hEval with ⟨rfl, _⟩
      simp only [FStmt.maxVar] at hMaxV; dsimp only [FStmt.wfMeta] at hMeta
      have hA := (Syntax.listVarBound_le_iff args nLocals).mp (le_of_max_right hMaxV)
      refine upd d _ ⟨by simpa using hMeta, (FVal.fitsWList_iff w _).mpr fun v hv => ?_⟩
      rcases List.mem_map.mp hv with ⟨a, ha, rfl⟩; exact hEnv a (hA a ha)
  | getField d src idx =>
      simp only [FStmt.maxVar] at hMaxV
      cases hs : env src <;> simp only [evalPureAtom, hs] at hEval <;> try contradiction
      rename_i vs; cases hg : vs[idx]? with
      | none => simp [hg] at hEval
      | some v =>
          simp only [hg, Option.map_some, Option.some.injEq, Prod.mk.injEq] at hEval; rcases hEval with ⟨rfl, _⟩
          have hf := hEnv src (max2_lt_2 hMaxV); rw [hs] at hf
          exact upd d _ ((FVal.fitsWList_iff w vs).mp hf.2 v (List.mem_of_getElem? hg))
  | setField d src idx val =>
      simp only [FStmt.maxVar] at hMaxV
      cases hs : env src <;> simp only [evalPureAtom, hs] at hEval <;> try contradiction
      rename_i vs; split at hEval <;> try contradiction
      simp only [Option.some.injEq, Prod.mk.injEq] at hEval; rcases hEval with ⟨rfl, _⟩
      have hf := hEnv src (max3_lt_2 hMaxV); rw [hs] at hf
      have hv := hEnv val (max3_lt_3 hMaxV)
      refine upd d _ ⟨by simpa using hf.1, (FVal.fitsWList_iff w _).mpr fun v hm => ?_⟩
      rcases List.mem_iff_getElem.mp hm with ⟨j, hj, rfl⟩
      by_cases hji : j = idx
      · subst hji; simp [List.getElem_set_self, hv]
      · simp only [List.getElem_set_ne (Ne.symm hji)]
        exact (FVal.fitsWList_iff w vs).mp hf.2 _ (List.getElem_mem _)
  | mkTag d t pay =>
      simp only [FStmt.maxVar] at hMaxV; simp only [evalPureAtom, Option.some.injEq, Prod.mk.injEq] at hEval
      rcases hEval with ⟨rfl, _⟩; exact upd d _ ⟨hMeta, hEnv pay (max2_lt_2 hMaxV)⟩
  | getTag d src =>
      simp only [FStmt.maxVar] at hMaxV
      cases hs : env src <;> simp only [evalPureAtom, hs] at hEval <;> try contradiction
      cases hEval; have hf := hEnv src (max2_lt_2 hMaxV); rw [hs] at hf; exact upd d _ hf.1
  | getPay d src =>
      simp only [FStmt.maxVar] at hMaxV
      cases hs : env src <;> simp only [evalPureAtom, hs] at hEval <;> try contradiction
      cases hEval; have hf := hEnv src (max2_lt_2 hMaxV); rw [hs] at hf; exact upd d _ hf.2
  | mkCons d hd tl =>
      simp only [FStmt.maxVar] at hMaxV
      cases ht : env tl <;> simp only [evalPureAtom, ht] at hEval <;> try contradiction
      cases hEval; have hf := hEnv tl (max3_lt_3 hMaxV); rw [ht] at hf
      exact upd d _ ⟨hEnv hd (max3_lt_2 hMaxV), hf⟩
  | head d src =>
      simp only [FStmt.maxVar] at hMaxV
      cases hs : env src <;> simp only [evalPureAtom, hs] at hEval <;> try contradiction
      rename_i xs; cases xs with | nil => cases hEval | cons x xt =>
        cases hEval; have hf := hEnv src (max2_lt_2 hMaxV); rw [hs] at hf; exact upd d _ hf.1
  | tail d src =>
      simp only [FStmt.maxVar] at hMaxV
      cases hs : env src <;> simp only [evalPureAtom, hs] at hEval <;> try contradiction
      rename_i xs; cases xs with | nil => cases hEval | cons x xt =>
        cases hEval; have hf := hEnv src (max2_lt_2 hMaxV); rw [hs] at hf; exact upd d _ hf.2
  | bytesLen d src =>
      simp only [FStmt.maxVar] at hMaxV
      cases hs : env src <;> simp only [evalPureAtom, hs] at hEval <;> try contradiction
      cases hEval; have hf := hEnv src (max2_lt_2 hMaxV); rw [hs] at hf; exact upd d _ hf
  | bytesConcat d a b =>
      cases ha : env a <;> cases hb : env b <;> simp only [evalPureAtom, ha, hb] at hEval <;> try contradiction
      rename_i bs1 bs2
      cases hEval
      exact upd d _ (by
        simp only [FVal.fitsW, List.length_append]
        have hHp' : 2 + (bs1.length + bs2.length) ≤ maxAddr := by
          change 2 + _ + _ ≤ maxAddr at hHp; rwa [Nat.add_assoc] at hHp
        exact CompileOps.fits_of_le (add_le_right hHp') hMax)
  | bytesSlice d src off len =>
      simp only [FStmt.maxVar] at hMaxV
      cases hs : env src <;> cases ho : env off <;> cases hl : env len <;>
        simp only [evalPureAtom, hs, ho, hl] at hEval <;> try contradiction
      split at hEval <;> try contradiction
      cases hEval; have hf := hEnv src (max3_lt_2 hMaxV); rw [hs] at hf
      exact upd d _ (by
        simp only [FVal.fitsW, List.length_take, List.length_drop]
        exact CompileOps.fits_of_le (Nat.le_trans (Nat.min_le_right _ _) (Nat.sub_le _ _)) hf)
  | bytesXor d a b =>
      simp only [FStmt.maxVar] at hMaxV
      cases ha : env a <;> cases hb : env b <;> simp only [evalPureAtom, ha, hb] at hEval <;> try contradiction
      split at hEval <;> try contradiction
      cases hEval; have hf := hEnv a (max3_lt_2 hMaxV); rw [ha] at hf
      exact upd d _ (by simp only [FVal.fitsW, List.length_zipWith]; exact CompileOps.fits_of_le (Nat.min_le_left _ _) hf)
  | bytesAt d src idx =>
      cases hs : env src <;> cases hi : env idx <;> simp only [evalPureAtom, hs, hi] at hEval <;> try contradiction
      rename_i bs i; cases hg : bs[i]? with
      | none => simp [hg] at hEval
      | some b =>
          simp only [hg, Option.map_some, Option.some.injEq, Prod.mk.injEq] at hEval; rcases hEval with ⟨rfl, _⟩
          exact upd d _ (CompileOps.fits_of_lt_pow32 hw (Nat.lt_of_lt_of_le b.toNat_lt pow32_ge_256))
  | bytesOfByte d bv =>
      cases hb : env bv <;> simp only [evalPureAtom, hb] at hEval <;> try contradiction
      split at hEval <;> try contradiction
      cases hEval; exact upd d _ (by
        simp only [FVal.fitsW, List.length_singleton]
        exact CompileOps.fits_of_lt_pow32 hw (lt_pow32_of_le_255 (by decide)))
  | skip | seq _ _ | ifTrue _ _ _ | whileTrue _ _ | call _ _ _ | randBytes _ _
  | oracle _ _ _ _ _ _ => simp [evalPureAtom] at hEval

private theorem mem_support_sampleBytes_zeros
    {ι : Type} {W : OracleSpec ι} :
    ∀ n : Nat, List.replicate n (0 : UInt8) ∈ support (sampleBytes (W := W) n)
  | 0 => by simp [sampleBytes]
  | n + 1 => by
      simp only [sampleBytes, mem_support_bind_iff]
      refine ⟨⟨0, by decide⟩, by simp, ?_⟩
      exact ⟨List.replicate n 0, mem_support_sampleBytes_zeros n, by simp [List.replicate_succ]⟩

private theorem evalFStmt_pureAtom_eq
    {ι : Type} {W : OracleSpec ι} {oracleSem : OracleHandler W} {p : FProg}
    {fuel : Nat} {s : FStmt} {env : FEnv} (hNotCtrl : isNotCtrlStmt s) :
    evalFStmt oracleSem p fuel s env = pure (evalPureAtom s env) := by
  cases fuel <;> cases s <;> first | exact False.elim hNotCtrl | rfl

private theorem compileFStmt_pureAtom_eq {rt : WireRTIds} {w nLocals : Nat} {s : FStmt}
    (hNotCtrl : isNotCtrlStmt s) :
    compileFStmt rt w nLocals s = compilePureAtom nLocals s := by
  cases s <;> first | exact False.elim hNotCtrl | rfl

private theorem compileFStmt_pureAtom_sound
    {ι : Type} {W : OracleSpec ι} [BitCodec W.Domain] [BitCodec (Σ q : W.Domain, W.Range q)]
    {w lo maxAddr maxCallDepth maxAnsWords fnId basePC nLocals fuel callDepth : Nat}
    {p : FProg} {rt : WireRTIds} {prog : VMProg} {oracleSem : OracleHandler W}
    {s : FStmt} {st : VMState} {env : FEnv} {budget : FCost}
    (hw : 64 ≤ w) (hMaxLoc : progMaxLocals p + 8 < 2 ^ 32) (hLocLe : nLocals ≤ progMaxLocals p)
    (hNotCtrl : isNotCtrlStmt s)
    (hWF : s.wf (p.map FFunc.arity) w nLocals)
    (hPCFit : Fits w (basePC + stmtCodeLen (compileFStmt rt w nLocals s)))
    (hCode : CodeAt prog fnId basePC (compileStmt basePC (compileFStmt rt w nLocals s)))
    (hOk : FunStateOk w fnId basePC nLocals lo maxAddr maxCallDepth st env)
    (hSafe : FExecSafe w oracleSem p fuel callDepth s env)
    (hNoNone : none ∉ support (evalFStmt oracleSem p fuel s env))
    (hBud : ∀ env' c, some (env', c) ∈ support (evalFStmt oracleSem p fuel s env) → costLe c budget)
    (hHpB : st.hp + budget.heap ≤ maxAddr) :
    JointReach (W := W) w prog fnId (basePC + stmtCodeLen (compileFStmt rt w nLocals s))
      nLocals lo maxAddr maxCallDepth maxAnsWords (progStepMult p) 0 st
      (evalFStmt oracleSem p fuel s env) budget := by
  have hEv := evalFStmt_pureAtom_eq (oracleSem := oracleSem) (p := p) (fuel := fuel) (s := s) (env := env) hNotCtrl
  have hCmp := compileFStmt_pureAtom_eq (rt := rt) (w := w) (nLocals := nLocals) (s := s) hNotCtrl
  rw [hEv] at hNoNone hBud ⊢
  rw [hCmp] at hPCFit hCode ⊢
  cases hPA : evalPureAtom s env with
  | none => exfalso; apply hNoNone; simp [hPA]
  | some res =>
      rcases res with ⟨env', c⟩
      have hcB : costLe c budget := hBud env' c (by simp [hPA])
      have hNat : natOpFits w env s := by
        cases s with
        | natOp _ op a b => dsimp only [natOpFits]; simp only [FExecSafe] at hSafe; exact hSafe
        | _ => trivial
      have hOutFit := pureAtom_fitsW_out hw hOk.hFitMax
        (Nat.le_trans hcB.2.2.2 (add_le_right hHpB)) (fun i hi => (hOk.hFrame i hi).fitsW) hWF hPA hNat
      rw [← hPA]
      exact (CompileBytes.funTriple_pureAtom (W := W) (w := w) (prog := prog) (fnId := fnId)
        (basePC := basePC) (nLocals := nLocals) (lo := lo) (maxAddr := maxAddr)
        (maxCallDepth := maxCallDepth) (maxAnsWords := maxAnsWords)
        (stepMult := progStepMult p) hw (Nat.le_max_left 24 _)
        (Nat.lt_of_le_of_lt (Nat.add_le_add_right hLocLe 8) hMaxLoc)
        (isPureAtom_of_wf hWF hNotCtrl) hPCFit).run hCode st env budget hOk ⟨env', c, hPA, hcB, hOutFit⟩ hHpB

/-- **Main Structural Compiler Soundness (`compileFStmt_sound`)**:
    In a single structural induction over `fuel` and `s : FStmt`, proves BOTH exact `OracleComp`
    coupling to `Syntax.evalFStmt` AND fuel-free `LocalStepSafe` / `bank0` / `RegionPreserved` /
    `FCost` bounds for every compiled `FStmt` (all 27 pure atoms, `randBytes`, `skip`, `seq`,
    `ifTrue`, `whileTrue`, `call`, and `oracle`). -/
theorem compileFStmt_sound
    {ι : Type} {W : OracleSpec ι} [BitCodec W.Domain] [BitCodec (Σ q : W.Domain, W.Range q)]
    {w lo maxAddr maxCallDepth maxAnsWords : Nat}
    {p : FProg} {rt : WireRTIds} {prog : VMProg}
    {oracleSem : OracleHandler W}
    (hw : 64 ≤ w) (hLo : 1 ≤ lo) (hFitLo : Fits w lo)
    (hProgWF : p.wf w) (hLoaded : FunProgLoaded w lo p rt prog)
    (hOracle : OracleHandlerSound (W := W) w maxAnsWords (progStepMult p) oracleSem)
    (hNE : ∀ q : W.Domain, Nonempty (W.Range q))
    (hMaxLoc : progMaxLocals p + 8 < 2 ^ 32)
    (hFnCodeFit : ∀ i (hi : i < Array.size p),
      Fits w (stmtCodeLen (compileFFuncBody rt w lo p[i]) + 1)) :
    ∀ (fuel : Nat) (s : FStmt)
      {fnId basePC nLocals callDepth : Nat} {st : VMState} {env : FEnv} {budget : FCost},
      nLocals ≤ progMaxLocals p →
      s.wf (p.map FFunc.arity) w nLocals →
      Fits w (basePC + stmtCodeLen (compileFStmt rt w nLocals s)) →
      CodeAt prog fnId basePC (compileStmt basePC (compileFStmt rt w nLocals s)) →
      FunStateOk w fnId basePC nLocals lo maxAddr maxCallDepth st env →
      UnitAt lo st →
      st.fp + nLocals + 8 + stmtOracleRegs s ≤ lo →
      st.fp + progMaxOwnRegs p + callDepth * (progMaxLocals p + 8) ≤ lo →
      st.callStack.length + callDepth + 1 ≤ maxCallDepth →
      FExecSafe w oracleSem p fuel callDepth s env →
      none ∉ support (evalFStmt oracleSem p fuel s env) →
      (∀ env' c, some (env', c) ∈ support (evalFStmt oracleSem p fuel s env) → costLe c budget) →
      st.hp + budget.heap ≤ maxAddr →
      JointReach (W := W) w prog fnId (basePC + stmtCodeLen (compileFStmt rt w nLocals s))
        nLocals lo maxAddr maxCallDepth maxAnsWords (progStepMult p) 0 st
        (evalFStmt oracleSem p fuel s env) budget := by
  intro fuel
  induction fuel using Nat.strong_induction_on with
  | ind fuel ihFuel =>
      intro s
      induction s with
      | skip =>
          intro fnId basePC nLocals callDepth st env budget _ _ _ hCode hOk _ _ _ _ _ _ _ hHpB
          have hEv : evalFStmt oracleSem p fuel .skip env = pure (some (env, {})) := by
            cases fuel <;> rfl
          rw [hEv]
          exact (CompileOps.funTriple_skip (W := W) (w := w) (prog := prog) (fnId := fnId)
            (basePC := basePC) (nLocals := nLocals) (lo := lo) (maxAddr := maxAddr)
            (maxCallDepth := maxCallDepth) (maxAnsWords := maxAnsWords)
            (stepMult := progStepMult p)).run hCode st env budget hOk trivial hHpB
      | seq s1 s2 ih1 ih2 =>
          intro fnId basePC nLocals callDepth st env budget hLocLe hWF hPCFit hCode hOk hUnit
            hOracReg hStackH hCSH hSafe hNoNone hBud hHpB
          have hEv : evalFStmt oracleSem p fuel (.seq s1 s2) env =
              fSeqSem (evalFStmt oracleSem p fuel s1) (evalFStmt oracleSem p fuel s2) env := by
            cases fuel <;> rfl
          rw [hEv] at hNoNone hBud ⊢
          simp only [FExecSafe] at hSafe
          rcases hSafe with ⟨hSafe1, hSafe2⟩
          rw [FStmt.wf_seq] at hWF
          rcases hWF with ⟨hWF1', hWF2'⟩
          have hCode1 := Stmt.CodeAt_seq_left hCode
          have hCode2 := Stmt.CodeAt_seq_right hCode
          have hNo1 : none ∉ support (evalFStmt oracleSem p fuel s1 env) := by
            intro hm; apply hNoNone; unfold fSeqSem fOptBind
            rw [mem_support_bind_iff]; exact ⟨none, hm, by simp⟩
          have hNo2 : ∀ env1 c1, some (env1, c1) ∈ support (evalFStmt oracleSem p fuel s1 env) →
              none ∉ support (evalFStmt oracleSem p fuel s2 env1) := by
            intro env1 c1 h1 hm; apply hNoNone; unfold fSeqSem fOptBind fOptMap
            rw [mem_support_bind_iff]
            exact ⟨some (env1, c1), h1, by rw [mem_support_bind_iff]; exact ⟨none, hm, by simp⟩⟩
          have hBud1 : ∀ env1 c1, some (env1, c1) ∈ support (evalFStmt oracleSem p fuel s1 env) →
              costLe c1 budget := by
            intro env1 c1 h1
            rcases support_nonempty_of_nonempty hNE (evalFStmt oracleSem p fuel s2 env1) with ⟨x, hx⟩
            cases x with
            | none => exact absurd hx (hNo2 env1 c1 h1)
            | some p2 =>
                have hAll : costLe (c1 + p2.2) budget := by
                  apply hBud p2.1 (c1 + p2.2)
                  unfold fSeqSem fOptBind fOptMap; rw [mem_support_bind_iff]
                  exact ⟨some (env1, c1), h1, by rw [mem_support_bind_iff]; exact ⟨some p2, hx, by simp⟩⟩
                exact costLe_of_add_left hAll
          have hJR1 := ih1 hLocLe hWF1'
            (CompileOps.fits_of_le (by simp [compileFStmt, stmtCodeLen]) hPCFit)
            hCode1 hOk hUnit
            (add_max_left_le (by simpa only [stmtOracleRegs] using hOracReg))
            hStackH hCSH hSafe1 hNo1 hBud1 hHpB
          have hBind := JointReach.bind_mid (d := 0) (slack1 := 0) (slack2 := 0) (le_refl 0) hJR1
            (fun st1 env1 c1 h1 hCle1 hp1 => by
              have hOk1 : FunStateOk w fnId (basePC + stmtCodeLen (compileFStmt rt w nLocals s1))
                  nLocals lo maxAddr maxCallDepth st1 env1 := hp1.toStateOk hOk
              have hUnit1 : UnitAt lo st1 :=
                ⟨Nat.le_trans hUnit.1 hp1.hHpLo, by rw [hp1.hReg.2 lo (le_refl _) hUnit.1]; exact hUnit.2⟩
              have hBud2 : ∀ env2 c2, some (env2, c2) ∈ support (evalFStmt oracleSem p fuel s2 env1) →
                  costLe c2 (costSub budget c1) := by
                intro env2 c2 h2
                have hAll : costLe (c1 + c2) budget := by
                  apply hBud env2 (c1 + c2)
                  unfold fSeqSem fOptBind fOptMap; rw [mem_support_bind_iff]
                  exact ⟨some (env1, c1), h1, by rw [mem_support_bind_iff]; exact ⟨some (env2, c2), h2, by simp⟩⟩
                exact costLe_sub_of_add hAll
              have hHp2 : st1.hp + (costSub budget c1).heap ≤ maxAddr :=
                hp_sub_le_maxAddr hHpB hp1.hHpHi hCle1.2.2.2
              have hJR2 := ih2 hLocLe hWF2'
                (by simpa [compileFStmt, stmtCodeLen, Nat.add_assoc] using hPCFit)
                hCode2 hOk1 hUnit1
                (hp1.hfp ▸ add_max_right_le (by simpa only [stmtOracleRegs] using hOracReg))
                (hp1.hfp ▸ hStackH) (hp1.hcs ▸ hCSH)
                (hSafe2 env1 c1 h1) (hNo2 env1 c1 h1) hBud2 hHp2
              exact ⟨Nat.zero_le _, st1, DetReach.refl st1, RegionPreserved.refl _ _ _ _, hJR2⟩)
          simpa only [compileFStmt, stmtCodeLen, Nat.add_assoc, fSeqSem, Nat.zero_add] using hBind
      | ifTrue cond sT sE ihT ihE =>
          intro fnId basePC nLocals callDepth st env budget hLocLe hWF hPCFit hCode hOk hUnit
            hOracReg hStackH hCSH hSafe hNoNone hBud hHpB
          have hEv : evalFStmt oracleSem p fuel (.ifTrue cond sT sE) env =
              fIteSem cond (evalFStmt oracleSem p fuel sT) (evalFStmt oracleSem p fuel sE) env := by
            cases fuel <;> rfl
          rw [hEv] at hNoNone hBud ⊢
          have hSafe' : match env cond with
              | .bool true => FExecSafe w oracleSem p fuel callDepth sT env
              | .bool false => FExecSafe w oracleSem p fuel callDepth sE env
              | _ => False := by simp only [FExecSafe] at hSafe; exact hSafe
          have hBool : ∃ b : Bool, env cond = .bool b := by
            cases hc : env cond with | bool b => exact ⟨b, rfl⟩ | _ => simp [hc] at hSafe'
          rw [FStmt.wf_ifTrue] at hWF
          rcases hWF with ⟨hcond, hWFT, hWFE⟩
          have hCodeIte : CodeAt prog fnId (basePC + 2)
              (compileStmt (basePC + 2) (.iteEq nLocals (nLocals + 1)
                (compileFStmt rt w nLocals sT) (compileFStmt rt w nLocals sE))) := by
            simp only [compileFStmt, compileIfTrue] at hCode
            simpa [stmtCodeLen, Nat.add_assoc] using Stmt.CodeAt_seq_right (Stmt.CodeAt_seq_right hCode)
          have hSteps : 1 ≤ budget.steps := by
            rcases hBool with ⟨b, hb⟩
            cases b with
            | true =>
                have hNoT : none ∉ support (evalFStmt oracleSem p fuel sT env) := by
                  intro hm; apply hNoNone; simp only [fIteSem, hb, fOptMap, mem_support_bind_iff]
                  exact ⟨none, hm, by simp⟩
                rcases support_nonempty_of_nonempty hNE (evalFStmt oracleSem p fuel sT env) with ⟨x, hx⟩
                cases x with
                | none => exact absurd hx hNoT
                | some p1 =>
                    have h := hBud p1.1 ({ steps := 1 } + p1.2) (by
                      simp only [fIteSem, hb, fOptMap, mem_support_bind_iff]
                      exact ⟨some p1, hx, by simp⟩)
                    exact Nat.le_trans (Nat.le_add_right 1 _) h.1
            | false =>
                have hNoE : none ∉ support (evalFStmt oracleSem p fuel sE env) := by
                  intro hm; apply hNoNone; simp only [fIteSem, hb, fOptMap, mem_support_bind_iff]
                  exact ⟨none, hm, by simp⟩
                rcases support_nonempty_of_nonempty hNE (evalFStmt oracleSem p fuel sE env) with ⟨x, hx⟩
                cases x with
                | none => exact absurd hx hNoE
                | some p1 =>
                    have h := hBud p1.1 ({ steps := 1 } + p1.2) (by
                      simp only [fIteSem, hb, fOptMap, mem_support_bind_iff]
                      exact ⟨some p1, hx, by simp⟩)
                    exact Nat.le_trans (Nat.le_add_right 1 _) h.1
          have hPCFitIte : Fits w (basePC + (stmtCodeLen (compileFStmt rt w nLocals sE) +
              stmtCodeLen (compileFStmt rt w nLocals sT) + 4)) := by
            simpa only [compileFStmt, CompileOps.stmtCodeLen_compileIfTrue] using hPCFit
          exact jointReach_ifTrue (W := W) hw (Nat.le_trans (by decide : 4 ≤ 24) (Nat.le_max_left _ _))
            hcond hCode hOk hSteps
            (fun hT st1 hOk1 hFp1 hHp1 hCS1 _ hReg1 => by
              have hNoT : none ∉ support (evalFStmt oracleSem p fuel sT env) := by
                intro hm; apply hNoNone; simp only [fIteSem, hT, fOptMap, mem_support_bind_iff]
                exact ⟨none, hm, by simp⟩
              have hBudT : ∀ env' c, some (env', c) ∈ support (evalFStmt oracleSem p fuel sT env) →
                  costLe c (costSub budget { steps := 1 }) := by
                intro env' c hm
                have h := hBud env' ({ steps := 1 } + c) (by
                  simp only [fIteSem, hT, fOptMap, mem_support_bind_iff]
                  exact ⟨some (env', c), hm, by simp⟩)
                exact costLe_sub_of_add h
              have hCodeT : CodeAt prog fnId (basePC + stmtCodeLen (compileFStmt rt w nLocals sE) + 4)
                  (compileStmt (basePC + stmtCodeLen (compileFStmt rt w nLocals sE) + 4)
                    (compileFStmt rt w nLocals sT)) := by
                have h := Stmt.CodeAt_iteEq_then hCodeIte
                have hEq : basePC + 2 + stmtCodeLen (compileFStmt rt w nLocals sE) + 2 =
                    basePC + stmtCodeLen (compileFStmt rt w nLocals sE) + 4 := by
                  rw [Nat.add_right_comm basePC 2, Nat.add_assoc]
                rwa [hEq] at h
              have hPCFitT : Fits w (basePC + stmtCodeLen (compileFStmt rt w nLocals sE) + 4 +
                  stmtCodeLen (compileFStmt rt w nLocals sT)) := by
                have hEq : basePC + stmtCodeLen (compileFStmt rt w nLocals sE) + 4 +
                    stmtCodeLen (compileFStmt rt w nLocals sT) =
                    basePC + (stmtCodeLen (compileFStmt rt w nLocals sE) +
                    stmtCodeLen (compileFStmt rt w nLocals sT) + 4) := by
                  rw [Nat.add_right_comm _ 4, Nat.add_assoc basePC, Nat.add_assoc basePC]
                exact hEq ▸ hPCFitIte
              exact ihT hLocLe hWFT hPCFitT
                hCodeT hOk1 ⟨hHp1 ▸ hUnit.1, by rw [hReg1.2 lo (le_refl _) hUnit.1]; exact hUnit.2⟩
                (hFp1 ▸ add_max_left_le (by simpa only [stmtOracleRegs] using hOracReg))
                (hFp1 ▸ hStackH) (hCS1 ▸ hCSH) (by simpa [hT] using hSafe') hNoT hBudT (hHp1 ▸ hHpB))
            (fun hE st1 hOk1 hFp1 hHp1 hCS1 _ hReg1 => by
              have hNoE : none ∉ support (evalFStmt oracleSem p fuel sE env) := by
                intro hm; apply hNoNone; simp only [fIteSem, hE, fOptMap, mem_support_bind_iff]
                exact ⟨none, hm, by simp⟩
              have hBudE : ∀ env' c, some (env', c) ∈ support (evalFStmt oracleSem p fuel sE env) →
                  costLe c (costSub budget { steps := 1 }) := by
                intro env' c hm
                have h := hBud env' ({ steps := 1 } + c) (by
                  simp only [fIteSem, hE, fOptMap, mem_support_bind_iff]
                  exact ⟨some (env', c), hm, by simp⟩)
                exact costLe_sub_of_add h
              have hCodeE : CodeAt prog fnId (basePC + 3)
                  (compileStmt (basePC + 3) (compileFStmt rt w nLocals sE)) := by
                have h := Stmt.CodeAt_iteEq_else hCodeIte
                rwa [Nat.add_assoc basePC 2 1] at h
              have hPCFitE : Fits w (basePC + 3 + stmtCodeLen (compileFStmt rt w nLocals sE)) := by
                refine CompileOps.fits_of_le ?_ hPCFitIte
                rw [Nat.add_assoc basePC, Nat.add_comm 3]
                exact Nat.add_le_add_left (Nat.add_le_add (Nat.le_add_right _ _) (by decide : 3 ≤ 4)) basePC
              exact ihE hLocLe hWFE hPCFitE
                hCodeE hOk1 ⟨hHp1 ▸ hUnit.1, by rw [hReg1.2 lo (le_refl _) hUnit.1]; exact hUnit.2⟩
                (hFp1 ▸ add_max_right_le (by simpa only [stmtOracleRegs] using hOracReg))
                (hFp1 ▸ hStackH) (hCS1 ▸ hCSH) (by simpa [hE] using hSafe') hNoE hBudE (hHp1 ▸ hHpB))
            hBool
      | whileTrue cond body _ =>
          intro fnId basePC nLocals callDepth st env budget hLocLe hWF hPCFit hCode hOk hUnit
            hOracReg hStackH hCSH hSafe hNoNone hBud hHpB
          rw [FStmt.wf_whileTrue] at hWF
          rcases hWF with ⟨hcond, hWFB⟩
          have hBool : ∃ b : Bool, env cond = .bool b := by
            cases fuel with
            | zero => simp only [FExecSafe] at hSafe; exact ⟨false, hSafe⟩
            | succ f' =>
                simp only [FExecSafe] at hSafe
                cases hc : env cond with | bool b => exact ⟨b, rfl⟩ | _ => simp [hc] at hSafe
          rcases hBool with ⟨b, hb⟩
          have hCodePre : CodeAt prog fnId basePC
              (compileStmt basePC (.load nLocals cond 1 ;; .const (nLocals + 1) 0)) := by
            simp only [compileFStmt, compileWhileTrue] at hCode
            have h1 := Stmt.CodeAt_seq_left hCode
            have h2 := Stmt.CodeAt_seq_left (Stmt.CodeAt_seq_right hCode)
            intro i hi; simp only [compileStmt, List.length_append, List.length_singleton] at hi ⊢
            match i with
            | 0 => simpa [compileStmt] using h1 0 (by simp [compileStmt])
            | 1 => simpa [compileStmt, stmtCodeLen] using h2 0 (by simp [compileStmt])
            | j + 2 => exact absurd hi (Nat.not_lt_of_ge (Nat.le_add_left 2 j))
          have hCodeW : CodeAt prog fnId (basePC + 2)
              (compileStmt (basePC + 2) (.whileNeq nLocals (nLocals + 1)
                (compileFStmt rt w nLocals body ;; .load nLocals cond 1 ;; .const (nLocals + 1) 0))) := by
            simp only [compileFStmt, compileWhileTrue] at hCode
            simpa [stmtCodeLen, Nat.add_assoc] using Stmt.CodeAt_seq_right (Stmt.CodeAt_seq_right hCode)
          have hCodeB : CodeAt prog fnId (basePC + 3)
              (compileStmt (basePC + 3) (compileFStmt rt w nLocals body)) := by
            have h := Stmt.CodeAt_seq_left (Stmt.CodeAt_whileNeq_body hCodeW)
            rwa [Nat.add_assoc basePC 2 1] at h
          have hPre := detReach_loadBoolCond (W := W) (maxAnsWords := maxAnsWords)
            (CompileOps.fits_of_lt_pow32 hw (lt_pow32_of_le_255 (by decide)))
            hcond hCodePre hOk hb
          rcases hPre with ⟨hFn1, hPC1, hFp1, hHp1, hCS1, hB01, hR0, hR1, hReg1, hFr1, hDet1⟩
          obtain ⟨st1, hst1⟩ : ∃ s, s = detRun [.load nLocals cond 1, .const (nLocals + 1) 0] st := ⟨_, rfl⟩
          rw [← hst1] at hFn1 hPC1 hFp1 hHp1 hCS1 hB01 hR0 hR1 hReg1 hFr1 hDet1
          clear hst1
          have hOk1 : FunStateOk w fnId (basePC + 2) nLocals lo maxAddr maxCallDepth st1 env :=
            { hFn := hFn1, hPC := hPC1, hDisj := hFp1 ▸ hOk.hDisj, hLoHp := hHp1 ▸ hOk.hLoHp,
              hHpMax := hHp1 ▸ hOk.hHpMax, hFitMax := hOk.hFitMax,
              hCS := hCS1 ▸ hOk.hCS, hFrame := hFr1 }
          have hUnit1 : UnitAt lo st1 :=
            ⟨hHp1 ▸ hUnit.1, by rw [hReg1.2 lo (le_refl _) hUnit.1]; exact hUnit.2⟩
          have hPCFitB : Fits w (basePC + 3 + stmtCodeLen (compileFStmt rt w nLocals body)) := by
            have hPCW : Fits w (basePC + (stmtCodeLen (compileFStmt rt w nLocals body) + 6)) := by
              simpa only [compileFStmt, CompileOps.stmtCodeLen_compileWhileTrue] using hPCFit
            refine CompileOps.fits_of_le ?_ hPCW
            rw [Nat.add_assoc basePC, Nat.add_comm 3]
            exact Nat.add_le_add_left (Nat.add_le_add_left (by decide : 3 ≤ 6) _) basePC
          have hHead := jointReach_whileTrue_head (W := W) hw
            (Nat.le_trans (by decide : 6 ≤ 24) (Nat.le_max_left _ _))
            hcond hNE hCode fuel hOk1 hUnit1 hb hR0 hR1 hSafe hNoNone hBud (hHp1 ▸ hHpB)
            (fun k hk stB envB budB hOkB hUnitB hFpB hCSB =>
              ihFuel k hk body hLocLe hWFB hPCFitB
                hCodeB hOkB hUnitB
                (by rw [hFpB, hFp1]; simpa only [stmtOracleRegs] using hOracReg)
                (by rw [hFpB, hFp1]; exact hStackH) (by rw [hCSB, hCS1]; exact hCSH))
          have hStepsPos : 1 ≤ budget.steps := by
            rcases support_nonempty_of_nonempty hNE (evalFStmt oracleSem p fuel (.whileTrue cond body) env) with ⟨x, hx⟩
            cases x with
            | none => exact absurd hx hNoNone
            | some p1 =>
                have hc := hBud p1.1 p1.2 hx
                have h1 : 1 ≤ p1.2.steps := by
                  cases fuel with
                  | zero =>
                      simp only [evalFStmt, evalFStmtStep, hb] at hx
                      cases b <;> simp [fOptBind] at hx
                      rcases hx with ⟨_, rfl⟩; simp
                  | succ f' =>
                      cases b with
                      | false => simp [evalFStmt, evalFStmtStep, hb] at hx; rcases hx with ⟨_, rfl⟩; simp
                      | true =>
                          simp only [evalFStmt, evalFStmtStep, hb, fOptBind, fOptMap, mem_support_bind_iff] at hx
                          rcases hx with ⟨y, _, hy⟩; cases y with
                          | none => simp at hy
                          | some py =>
                              simp only [mem_support_bind_iff] at hy
                              rcases hy with ⟨z, _, hz⟩; cases z with
                              | none => simp at hz
                              | some pz =>
                                  simp at hz; rcases hz with ⟨_, rfl⟩
                                  exact Nat.le_trans (Nat.le_add_right 1 _) (Nat.le_add_right _ _)
                exact Nat.le_trans h1 hc.1
          have hMult24 : 24 ≤ progStepMult p := Nat.le_max_left 24 _
          have hWrap := JointReach.pre_det (slack0 := 0) (slack1 := 2) (d := 2) (extraF := 0)
            (Nat.zero_le _)
            (le_trans3 (by decide : 2 + 0 ≤ 24) hMult24 (Nat.le_mul_of_pos_right _ hStepsPos))
            (by rw [Nat.zero_mul]) hDet1 hReg1 hHead
          simp only [compileFStmt]
          convert hWrap using 1
          unfold fOptMap
          conv_lhs => rw [← bind_pure (evalFStmt oracleSem p fuel (.whileTrue cond body) env)]
          congr 1; funext x; cases x with
          | none => rfl
          | some p1 =>
              rcases p1 with ⟨e1, c1⟩
              have hZ : ({} : FCost) + c1 = c1 := by
                cases c1; change FCost.mk (0 + _) (0 + _) (0 + _) (0 + _) = _; simp
              dsimp only; rw [hZ]
      | call dst fnId args =>
          intro fnIdC basePC nLocals callDepth st env budget hLocLe hWF hPCFit hCode hOk hUnit
            _ hStackH hCSH hSafe hNoNone hBud hHpB
          cases fuel with
          | zero => simp [FExecSafe] at hSafe
          | succ fuel' =>
              simp only [FExecSafe] at hSafe
              rcases hSafe with ⟨hCDPos, hSafeFn⟩
              rcases hWF with ⟨hMaxV, ar, hArSome, _⟩
              have hFnIdLt : fnId < Array.size p := by
                by_contra hge
                have hnone : (p.map FFunc.arity)[fnId]? = none :=
                  Array.getElem?_eq_none (by simp [Nat.le_of_not_lt hge])
                rw [hnone] at hArSome; cases hArSome
              have hFnSome : p[fnId]? = some p[fnId] := Array.getElem?_eq_getElem hFnIdLt
              rw [hFnSome] at hSafeFn
              rcases hSafeFn with ⟨hArityEq, hSafeBody⟩
              have hFnWF := hProgWF.2 fnId hFnIdLt
              have hEv : evalFStmt oracleSem p (fuel' + 1) (.call dst fnId args) env =
                  fOptMap (fun p1 => (Function.update env dst (p1.1 0), { steps := args.length + 2 } + p1.2))
                    (evalFStmt oracleSem p fuel' p[fnId].body (mkCalleeEnv (args.map env))) := by
                simp only [evalFStmt, evalFStmtStep, hFnSome, hArityEq, ↓reduceIte]
              rw [hEv] at hNoNone hBud ⊢
              have hNoBody : none ∉ support (evalFStmt oracleSem p fuel' p[fnId].body (mkCalleeEnv (args.map env))) := by
                intro hm; apply hNoNone; simp only [fOptMap, mem_support_bind_iff]
                exact ⟨none, hm, by simp⟩
              have hSteps : args.length + 2 ≤ budget.steps := by
                rcases support_nonempty_of_nonempty hNE
                  (evalFStmt oracleSem p fuel' p[fnId].body (mkCalleeEnv (args.map env))) with ⟨x, hx⟩
                cases x with
                | none => exact absurd hx hNoBody
                | some p1 =>
                    have h := hBud (Function.update env dst (p1.1 0)) ({ steps := args.length + 2 } + p1.2)
                      (by simp only [fOptMap, mem_support_bind_iff]; exact ⟨some p1, hx, by simp⟩)
                    exact Nat.le_trans (Nat.le_add_right _ _) h.1
              have hBudBody : ∀ env' c,
                  some (env', c) ∈ support (evalFStmt oracleSem p fuel' p[fnId].body (mkCalleeEnv (args.map env))) →
                  costLe c (costSub budget { steps := args.length + 2 }) := by
                intro env' c hm
                have h := hBud (Function.update env dst (env' 0)) ({ steps := args.length + 2 } + c)
                  (by simp only [fOptMap, mem_support_bind_iff]; exact ⟨some (env', c), hm, by simp⟩)
                exact costLe_sub_of_add h
              have hLocFn : p[fnId].nLocals ≤ progMaxLocals p := le_progMaxLocals hFnIdLt
              have hOwnFn : funcOwnRegs p[fnId] ≤ progMaxOwnRegs p := le_progMaxOwnRegs hFnIdLt
              have hArgsLt : ∀ a ∈ args, a < nLocals := by
                simp only [FStmt.maxVar] at hMaxV
                exact (Syntax.listVarBound_le_iff args nLocals).mp (le_of_max_right hMaxV)
              have hdst : dst < nLocals := by
                simp only [FStmt.maxVar] at hMaxV; exact le_of_max_left hMaxV
              have hCodeFnBody : CodeAt prog fnId (p[fnId].nLocals - p[fnId].arity)
                  (compileStmt (p[fnId].nLocals - p[fnId].arity)
                    (compileFStmt rt w p[fnId].nLocals p[fnId].body)) := by
                have hB := Stmt.CodeAt_seq_right (Stmt.CodeAt_compileFunc_body (hLoaded.hFn fnId hFnIdLt))
                have hLenI : stmtCodeLen (straightStmt (initUnitLocals p[fnId].arity p[fnId].nLocals lo)) =
                    p[fnId].nLocals - p[fnId].arity := by
                  rw [CompileOps.stmtCodeLen_straightStmt _ (initUnitLocals_straight _ _ _),
                    initUnitLocals_length]
                simpa [hLenI] using hB
              have hEndEq : (p[fnId].nLocals - p[fnId].arity) +
                  stmtCodeLen (compileFStmt rt w p[fnId].nLocals p[fnId].body) =
                  stmtCodeLen (compileFFuncBody rt w lo p[fnId]) := by
                simp only [compileFFuncBody, stmtCodeLen,
                  CompileOps.stmtCodeLen_straightStmt _ (initUnitLocals_straight _ _ _),
                  initUnitLocals_length]
              have hStackDecomp : st.fp + (nLocals + 8) + progMaxOwnRegs p +
                  (callDepth - 1) * (progMaxLocals p + 8) ≤ lo := by
                have hEqD : callDepth * (progMaxLocals p + 8) =
                    (progMaxLocals p + 8) + (callDepth - 1) * (progMaxLocals p + 8) := by
                  cases callDepth with
                  | zero => exact absurd hCDPos (by decide)
                  | succ d' => rw [Nat.succ_mul, Nat.add_comm]; rfl
                have hStackH' := hStackH
                rw [hEqD, ← Nat.add_assoc (st.fp + progMaxOwnRegs p),
                  Nat.add_right_comm st.fp (progMaxOwnRegs p) (progMaxLocals p + 8)] at hStackH'
                exact Nat.le_trans
                  (Nat.add_le_add_right (Nat.add_le_add_right
                    (Nat.add_le_add_left (Nat.add_le_add_right hLocLe 8) st.fp) _) _) hStackH'
              have hCalleeOwn : st.fp + (nLocals + 8) + funcOwnRegs p[fnId] ≤ lo :=
                Nat.le_trans (Nat.add_le_add_left hOwnFn _) (add_le_left hStackDecomp)
              have hCSCall : st.callStack.length + 1 ≤ maxCallDepth :=
                Nat.le_trans (Nat.add_le_add_left hCDPos _) (add_le_left hCSH)
              have hCSCallee : st.callStack.length + 1 + (callDepth - 1) + 1 ≤ maxCallDepth := by
                rw [Nat.add_assoc st.callStack.length 1 (callDepth - 1),
                  Nat.add_comm 1 (callDepth - 1), Nat.sub_add_cancel hCDPos]
                exact hCSH
              have hCalleeOwn' : st.fp + (nLocals + 8) + p[fnId].nLocals + 8 +
                  stmtOracleRegs p[fnId].body ≤ lo := by
                unfold funcOwnRegs at hCalleeOwn
                simpa only [Nat.add_assoc] using hCalleeOwn
              exact jointReach_call (W := W) (hLoaded.hFn fnId hFnIdLt) hCode hOk hFitLo
                (Nat.le_trans (Nat.add_le_add_right hLocFn 3) (Nat.le_max_right 24 _))
                hdst hArgsLt hFnWF.1 hFnWF.2.1 hArityEq
                (add_le_left hCalleeOwn')
                hCSCall hUnit hSteps
                (fun st2 hOk2 hFp2 hHp2 hCS2 _ hUnit2 => by
                  rw [← hEndEq]
                  exact ihFuel fuel' (Nat.lt_succ_self _) p[fnId].body hLocFn hFnWF.2.2.2
                    (CompileOps.fits_of_le (Nat.le_trans (Nat.le_of_eq hEndEq) (Nat.le_succ _))
                      (hFnCodeFit fnId hFnIdLt))
                    hCodeFnBody hOk2 hUnit2
                    (hFp2 ▸ hCalleeOwn')
                    (hFp2 ▸ hStackDecomp)
                    (by rw [hCS2, List.length_cons]; exact hCSCallee)
                    hSafeBody hNoBody hBudBody (hHp2 ▸ hHpB))
      | randBytes dst nBytes =>
          intro fnId basePC nLocals callDepth st env budget hLocLe hWF hPCFit hCode hOk _ _ _ _ _ _ hBud hHpB
          rcases hWF with ⟨hMaxV, hFitN⟩
          have hdst : dst < nLocals := by simp only [FStmt.maxVar] at hMaxV; exact hMaxV
          have hEv : evalFStmt oracleSem p fuel (.randBytes dst nBytes) env =
              (sampleBytes (W := W) nBytes) >>= fun bs =>
                pure (some (Function.update env dst (.bytes bs), { steps := nBytes + 1, heap := 2 + nBytes })) := by
            cases fuel <;> rfl
          rw [hEv] at hBud ⊢
          have hPre : RandBytesPre nBytes env budget := by
            apply hBud (Function.update env dst (.bytes (List.replicate nBytes 0)))
              { steps := nBytes + 1, heap := 2 + nBytes }
            rw [mem_support_bind_iff]
            exact ⟨List.replicate nBytes 0, mem_support_sampleBytes_zeros nBytes, by simp⟩
          have hLenR : stmtCodeLen (compileRandBytes nLocals dst nBytes) = 19 :=
            CompileBytes.stmtCodeLen_compileRandBytes nLocals dst nBytes
          exact (CompileBytes.funTriple_randBytes (W := W) (w := w) (prog := prog) (fnId := fnId)
            (basePC := basePC) (nLocals := nLocals) (lo := lo) (maxAddr := maxAddr)
            (maxCallDepth := maxCallDepth) (maxAnsWords := maxAnsWords)
            (stepMult := progStepMult p) (d := dst) (nBytes := nBytes)
            hw (Nat.le_trans (by decide : 14 ≤ 24) (Nat.le_max_left _ _))
            (Nat.lt_of_le_of_lt (Nat.add_le_add_right hLocLe 8) hMaxLoc) hdst hFitN
            (by simpa [compileFStmt, hLenR] using hPCFit)).run hCode st env budget hOk hPre hHpB
      | oracle dst qS aS qVar qCapVar aCapVar =>
          intro fnId basePC nLocals callDepth st env budget _ hWF _ hCode hOk _ hOracReg _ hCSH _ hNoNone hBud hHpB
          rcases hWF with ⟨hMaxV, hqS, haS⟩
          have hEv : evalFStmt oracleSem p fuel (.oracle dst qS aS qVar qCapVar aCapVar) env =
              evalFStmtStep oracleSem #[] (fun _ _ => pure none) (.oracle dst qS aS qVar qCapVar aCapVar) env := by
            cases fuel <;> rfl
          rw [hEv] at hNoNone hBud ⊢
          simp only [FStmt.maxVar] at hMaxV
          exact jointReach_oracle (W := W) hw hLo hLoaded.hRT hCode hOk
            (by simpa only [stmtOracleRegs, Nat.add_assoc] using hOracReg)
            (Nat.le_trans (Nat.add_le_add_right (Nat.le_add_right _ callDepth) 1) hCSH) hqS haS
            (max2_lt_1 hMaxV) (max3_lt_2 hMaxV) (max4_lt_3 hMaxV) (max4_lt_4 hMaxV)
            hOracle hNoNone hBud hHpB
      | mov _ _ | constUnit _ | constBool _ _ | constNat _ _ | constZeroBytes _ _
      | constBytesLit _ _ | natOp _ _ _ _ | boolNot _ _ | mkTuple _ _
      | getField _ _ _ | setField _ _ _ _ | mkTag _ _ _ | getTag _ _ | getPay _ _
      | mkNil _ | mkCons _ _ _ | isNil _ _ | head _ _ | tail _ _
      | bytesLen _ _ | bytesEq _ _ _ | bytesLt _ _ _ | bytesConcat _ _ _
      | bytesSlice _ _ _ _ | bytesXor _ _ _ | bytesAt _ _ _ | bytesOfByte _ _ =>
          intro fnId basePC nLocals callDepth st env budget hLocLe hWF hPCFit hCode hOk _ _ _ _ hSafe hNoNone hBud hHpB
          exact compileFStmt_pureAtom_sound hw hMaxLoc hLocLe trivial hWF hPCFit hCode hOk hSafe hNoNone hBud hHpB

/-- **Program-Level Callable Function Soundness (`compileFProg_sound`)**:
    Invoking any compiled function `fnId < Array.size p` via `.call fnId frameOff` from a driver
    frame `(callerFn, callPC, fp0, cs0)` with `argVals` represented in `[fp0 + frameOff, fp0 + frameOff + fn.arity)`
    couples identically to `Syntax.evalFStmt oracleSem p fuel p[fnId].body (mkCalleeEnv argVals)`,
    preserves all memory below `fp0 + frameOff` and all prior heap `[lo, st0.hp)`, returns `env' 0`
    at `mem (fp0 + frameOff)`, maintains `UnitAt lo`, and satisfies fuel-free `RunSafeOn`. -/
theorem compileFProg_sound
    {ι : Type} {W : OracleSpec ι} [BitCodec W.Domain] [BitCodec (Σ q : W.Domain, W.Range q)]
    {w lo maxAddr maxCallDepth maxAnsWords callerFn callPC frameOff fnId fuel callDepth : Nat}
    {p : FProg} {rt : WireRTIds} {prog : VMProg}
    {oracleSem : OracleHandler W} {st0 : VMState} {argVals : List FVal} {budget : FCost}
    (hw : 64 ≤ w) (hLo : 1 ≤ lo) (hFitLo : Fits w lo) (hFitMax : Fits w maxAddr)
    (hProgWF : p.wf w) (hLoaded : FunProgLoaded w lo p rt prog)
    (hOracle : OracleHandlerSound (W := W) w maxAnsWords (progStepMult p) oracleSem)
    (hNE : ∀ q : W.Domain, Nonempty (W.Range q))
    (hMaxLoc : progMaxLocals p + 8 < 2 ^ 32)
    (hFnCodeFit : ∀ i (hi : i < Array.size p),
      Fits w (stmtCodeLen (compileFFuncBody rt w lo p[i]) + 1))
    (hFnId : fnId < Array.size p)
    (hFetchCall : fetchInstr prog callerFn callPC = some (.call fnId frameOff))
    (hFn0 : st0.curFn = callerFn) (hPC0 : st0.pc = callPC)
    (hArity : argVals.length = p[fnId].arity)
    (hStackH : st0.fp + frameOff + progMaxOwnRegs p + callDepth * (progMaxLocals p + 8) ≤ lo)
    (hLoHp : lo ≤ st0.hp) (hHpMax : st0.hp ≤ maxAddr)
    (hCSH : st0.callStack.length + callDepth + 2 ≤ maxCallDepth)
    (hUnit : UnitAt lo st0)
    (hArgsRepr : ∀ i (hi : i < p[fnId].arity),
      ReprFVal w st0.mem lo st0.hp (st0.mem (st0.fp + frameOff + i))
        (argVals[i]'(hArity.symm ▸ hi)))
    (hSafe : FExecSafe w oracleSem p fuel callDepth p[fnId].body (mkCalleeEnv argVals))
    (hNoNone : none ∉ support (evalFStmt oracleSem p fuel p[fnId].body (mkCalleeEnv argVals)))
    (hBud : ∀ env' c, some (env', c) ∈ support (evalFStmt oracleSem p fuel p[fnId].body (mkCalleeEnv argVals)) →
      costLe c budget)
    (hHpB : st0.hp + budget.heap ≤ maxAddr) :
    ∃ joint : OracleComp (unifSpec + W) (Option (VMState × FEnv × FCost)),
      (Option.map fun x => (x.2.1, x.2.2)) <$> joint =
        evalFStmt oracleSem p fuel p[fnId].body (mkCalleeEnv argVals) ∧
      none ∉ support joint ∧
      (∀ st' env' c, some (st', env', c) ∈ support joint →
        costLe c budget ∧
        st'.curFn = callerFn ∧ st'.pc = callPC + 1 ∧ st'.fp = st0.fp ∧
        st'.callStack = st0.callStack ∧ st'.bank0 = st0.bank0 ∧
        st0.steps ≤ st'.steps ∧
        st'.steps - st0.steps ≤ progStepMult p * c.steps + (p[fnId].nLocals - p[fnId].arity + 2) ∧
        st0.bulkWords ≤ st'.bulkWords ∧ st'.bulkWords - st0.bulkWords ≤ c.bulk ∧
        st0.queries ≤ st'.queries ∧ st'.queries - st0.queries ≤ c.q ∧
        st0.hp ≤ st'.hp ∧ st'.hp - st0.hp ≤ c.heap ∧ st'.hp ≤ maxAddr ∧
        RegionPreserved (st0.fp + frameOff) lo st0.hp st0.mem st'.mem ∧
        ReprFVal w st'.mem lo st'.hp (st'.mem (st0.fp + frameOff)) (env' 0) ∧
        UnitAt lo st') ∧
      (∀ runFuel, progStepMult p * budget.steps + (p[fnId].nLocals - p[fnId].arity + 2) ≤ runFuel →
        vmRun (W := W) w prog runFuel st0 =
          joint >>= fun
            | none => pure none
            | some (st', _, _) => vmRun (W := W) w prog (runFuel - (st'.steps - st0.steps)) st') ∧
      (∀ EndOk runFuel,
        (∀ st' env' c, some (st', env', c) ∈ support joint →
          st'.steps - st0.steps ≤ runFuel →
          RunSafeOn (W := W) w prog (LocalStepSafe (W := W) w maxAddr maxCallDepth maxAnsWords) EndOk
            (runFuel - (st'.steps - st0.steps)) st') →
        RunSafeOn (W := W) w prog (LocalStepSafe (W := W) w maxAddr maxCallDepth maxAnsWords) EndOk
          runFuel st0) := by
  have hFnWF := hProgWF.2 fnId hFnId
  have hLocFn : p[fnId].nLocals ≤ progMaxLocals p := le_progMaxLocals hFnId
  have hOwnFn : funcOwnRegs p[fnId] ≤ progMaxOwnRegs p := le_progMaxOwnRegs hFnId
  have hInitStr : ∀ ins ∈ initUnitLocals p[fnId].arity p[fnId].nLocals lo, isStraightInstr ins := by
    intro ins hm; rcases List.mem_map.mp hm with ⟨_, _, rfl⟩; trivial
  have hLenI : stmtCodeLen (straightStmt (initUnitLocals p[fnId].arity p[fnId].nLocals lo)) =
      p[fnId].nLocals - p[fnId].arity := by
    rw [CompileOps.stmtCodeLen_straightStmt _ hInitStr]; simp [initUnitLocals]
  have hCodeFnBody : CodeAt prog fnId (p[fnId].nLocals - p[fnId].arity)
      (compileStmt (p[fnId].nLocals - p[fnId].arity)
        (compileFStmt rt w p[fnId].nLocals p[fnId].body)) := by
    have hB := Stmt.CodeAt_seq_right (Stmt.CodeAt_compileFunc_body (hLoaded.hFn fnId hFnId))
    simpa [hLenI] using hB
  have hEndEq : (p[fnId].nLocals - p[fnId].arity) +
      stmtCodeLen (compileFStmt rt w p[fnId].nLocals p[fnId].body) =
      stmtCodeLen (compileFFuncBody rt w lo p[fnId]) := by
    simp only [compileFFuncBody, stmtCodeLen, hLenI]
  have hOwnBound : st0.fp + frameOff + p[fnId].nLocals + 8 + stmtOracleRegs p[fnId].body ≤ lo := by
    have h := Nat.le_trans (Nat.add_le_add_left hOwnFn _) (add_le_left hStackH)
    unfold funcOwnRegs at h
    simpa only [Nat.add_assoc] using h
  have hCS1 : st0.callStack.length + 1 ≤ maxCallDepth :=
    Nat.le_trans (Nat.add_le_add (Nat.le_add_right _ callDepth) (by decide : 1 ≤ 2)) hCSH
  have hCS2' : st0.callStack.length + 1 + callDepth + 1 ≤ maxCallDepth := by
    rw [Nat.add_right_comm st0.callStack.length 1 callDepth, Nat.add_assoc (st0.callStack.length + callDepth)]
    exact hCSH
  rcases callBody_joint (W := W) (hLoaded.hFn fnId hFnId) hFetchCall hFn0 hPC0 hFitLo hFitMax
    hFnWF.1 hFnWF.2.1 hArity
    (add_le_left hOwnBound)
    hLoHp hHpMax hCS1 hUnit hArgsRepr
    (fun st2 hOk2 hFp2 hHp2 hCS2 _ hUnit2 => by
      rw [← hEndEq]
      exact compileFStmt_sound hw hLo hFitLo hProgWF hLoaded hOracle hNE hMaxLoc hFnCodeFit
        fuel p[fnId].body hLocFn hFnWF.2.2.2
        (CompileOps.fits_of_le (Nat.le_trans (Nat.le_of_eq hEndEq) (Nat.le_succ _))
          (hFnCodeFit fnId hFnId))
        hCodeFnBody hOk2 hUnit2
        (hFp2 ▸ hOwnBound)
        (hFp2 ▸ hStackH) (by rw [hCS2, List.length_cons]; exact hCS2')
        hSafe hNoNone hBud (hHp2 ▸ hHpB)) with
    ⟨joint, hMap, hNo, hSupp, hExec, hSafeJ⟩
  exact ⟨joint, hMap, hNo, fun st' env' c hm => (hSupp st' env' c hm).toAnd, hExec, hSafeJ⟩

end

end Computational.Proofs.WordRAMVM.FunVM.Compile
