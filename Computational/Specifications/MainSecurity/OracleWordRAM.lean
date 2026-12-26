/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import Computational.Specifications.MainSecurity.BitCodec
public import Mathlib.Order.Interval.Finset.Nat
public import VCVio.OracleComp.Support
public import VCVio.OracleComp.SimSemantics.SimulateQ

/-!
# Word RAM with Oracles (`OracleWordRAM`)

**Trusted in part.** See `Computational/docs/TRUSTED_BASE.md` (§1–§3). The promoted abstract
word-RAM headline statements (`HeadlineClean.lean`, `HeadlineKeygenClean.lean`) unfold 33 of 75
top-level definitions
(103 constants / 243 code lines / 312 lines with docs) from this file through
`RAMAdversaryNative.lean` — the word-RAM machine (`Fits`, `RAMBinOp`, `RAMCond`, `RAMInstr`,
`RAMProgram`, `ramProgramBits`, `RAMData`, word packing/unpacking, `RAMCfg`, `RAMStep`),
`RAMMacros` / `RAMMacros.none`, `ramStep` / `ramStepWithin` / `ramRunWithin`, `RAMSnapshot` /
`ramLoad` / `ramRunPhase`, `evalOracleRAM`, and `evalRAMPhase`. The remaining 42 top-level
definitions — `ramRun`, `supportAnsLe`, `RAMPhaseHalts` / `RAMPhaseHaltsCont`, `RAMBudget` /
`TwoStageRAMBudget`, boundary wire structures (`WireCodec`..`TwoStageWireSpec`), and all
`OracleRAMTransducer` / `TwoStageRAMTransducer` and `*IO` / `*LoopIO` helpers (retained for
legacy proof-internal Form-1 bridges in `Computational/Proofs/IntermediateSpecs/`) — are checked
by Lean.

Defines the concrete cost model for reductions: a unit-cost word RAM with `w`-bit words (`w` a
parameter fixed by the statement), a finite register file, indirect memory, faulting on overflow,
a uniform-sampling instruction `rand`, an oracle-call instruction `query`, and a trusted
macro-call instruction `macro` whose semantics is a statement-supplied table `M : RAMMacros`
(coin-only `OracleComp unifSpec` functions on bit strings with a per-macro cost), run in
`OracleComp (unifSpec + spec)`. Resources: time (`RAMCfg.time`, one unit per instruction plus one
per word of oracle and output I/O), challenger queries (`RAMCfg.queries`), space (distinct memory
cells touched, `RAMCfg.touched`) and binary program description length (`ramProgramBits`, every
constant, register and target written self-delimiting, so a lookup table of `N` entries of `v`
bits costs at least `N * v` bits). Two interfaces:

* `evalOracleRAM` / `evalRAMPhase`: single-program and per-phase evaluation (used by
  `RAMAdversaryNative.lean` for the promoted abstract word-RAM headlines, and by legacy form-2
  `RAMAdversary.lean`).
* `OracleRAMTransducer` / `RAMTransducerBounded` and `TwoStageRAMTransducer` /
  `RAMTwoStageBounded`: a reduction `R` (finite RAM programs for its init / handle / finish phases
  over one persistent register file and memory, `RAMSnapshot`) runs a black-box adversary
  `A : aIn → OracleComp (unifSpec + G) aOut` once. `A`'s coin queries are forwarded; each of `A`'s
  game queries is answered by one run of the handle program. `R`'s cost is
  `tInit + q * tStep + tFin` for `q` game queries; `A`'s own cost is not charged to `R`, so `R^A`
  costs `T_A + T_R` (black-box composition).

Boundary values and oracle queries cross the machine boundary through the trusted `BitCodec`s,
packed `w` bits per word, little-endian (`packBits` / `unpackWords`).

## Attribution

The machine (`RAMBinOp`, `RAMCond`, `RAMInstr`, `RAMData`, `Fits`, faulting `step` and unit costs)
is adapted from `Cslib.WordRAM` in complexitylib (`Complexity/Computability/WordRAM/Defs.lean`,
`Basis.lean`, `Randomized/Defs.lean`; Apache 2.0, Copyright (c) 2026 lean-trominoes contributors,
Samuel Schlesinger; authors Erik Demaine, Samuel Schlesinger, Renfei Zhou), specialised to the
standard basis, ported to Lean v4.34.0 and VCVio's `OracleComp`, and extended with the `query`
instruction, a step budget, a touched-cell space measure and program description bits. The
black-box transducer architecture is carried over unchanged from the retired `NativeOracleTM.lean`.
-/

@[expose] public section

set_option autoImplicit false

namespace MainSecurity
open OracleComp OracleSpec

/-! ## 1. Words, Instructions and Programs -/

/-- `v` fits a `w`-bit word. -/
def Fits (w v : Nat) : Prop := v < 2 ^ w

instance (w v : Nat) : Decidable (Fits w v) := inferInstanceAs (Decidable (v < 2 ^ w))

/-- The standard word-RAM binary operations (truncated subtraction, `x / 0 = 0`, `x % 0 = x`). -/
inductive RAMBinOp where
  | add | sub | mul | div | mod | and | or | xor | shiftLeft | shiftRight
  deriving DecidableEq, Repr

/-- The value of a binary operation on natural numbers, before the fits-a-word check. -/
def RAMBinOp.eval : RAMBinOp → Nat → Nat → Nat
  | .add, x, y => x + y
  | .sub, x, y => x - y
  | .mul, x, y => x * y
  | .div, x, y => x / y
  | .mod, x, y => x % y
  | .and, x, y => x &&& y
  | .or, x, y => x ||| y
  | .xor, x, y => x ^^^ y
  | .shiftLeft, x, y => x <<< y
  | .shiftRight, x, y => x >>> y

/-- Branch conditions: equality and unsigned comparison of two registers. -/
inductive RAMCond (r : Nat) where
  | eq (i j : Fin r)
  | lt (i j : Fin r)
  deriving DecidableEq

/-- Word-RAM instructions over `r` registers. Memory is addressed through registers; jump targets
are instruction indices. -/
inductive RAMInstr (r : Nat) where
  /-- `d := v`. -/
  | const (d : Fin r) (v : Nat)
  /-- `d := s`. -/
  | copy (d s : Fin r)
  /-- `d := f i j`. -/
  | bin (f : RAMBinOp) (d i j : Fin r)
  /-- `d := mem[a]`. -/
  | load (d a : Fin r)
  /-- `mem[a] := s`. -/
  | store (a s : Fin r)
  /-- `pc := t`. -/
  | jump (t : Nat)
  /-- `pc := t` if `c` holds, else `pc + 1`. -/
  | branch (c : RAMCond r) (t : Nat)
  /-- `d :=` a uniform sample from `[0, s]` (`unifSpec` query `s`). -/
  | rand (d s : Fin r)
  /-- Oracle call: decode a `spec.Domain` query `q` from the `len` bits packed at `mem[ptr ..]`,
  query it, and write the `n` bits of `BitCodec.encode ⟨q, answer⟩` packed at `mem[out ..]`, with
  `n` in register `outLen`. -/
  | query (ptr len out outLen : Fin r)
  /-- Trusted macro call: run macro `id` of the statement's macro table (`RAMMacros`) on the `len`
  bits packed at `mem[ptr ..]`, and write its result bits packed at `mem[out ..]`, with their
  count in register `outLen`. -/
  | macro (id : Nat) (ptr len out outLen : Fin r)
  /-- Halt with output the `len` bits packed at `mem[ptr ..]`. -/
  | halt (ptr len : Fin r)
  deriving DecidableEq

/-- A program is a list of instructions indexed by the program counter. -/
abbrev RAMProgram (r : Nat) := List (RAMInstr r)

/-- Self-delimiting binary length of a natural-number field (the canonical `BitCodec Nat` length). -/
def natFieldBits (n : Nat) : Nat := 2 * (natToBits n).length + 2

/-- Binary description length of one instruction: a 4-bit opcode plus every register, constant
and target field self-delimiting. -/
def ramInstrBits {r : Nat} : RAMInstr r → Nat
  | .const d v => 4 + natFieldBits d + natFieldBits v
  | .copy d s => 4 + natFieldBits d + natFieldBits s
  | .bin _ d i j => 4 + 4 + natFieldBits d + natFieldBits i + natFieldBits j
  | .load d a => 4 + natFieldBits d + natFieldBits a
  | .store a s => 4 + natFieldBits a + natFieldBits s
  | .jump t => 4 + natFieldBits t
  | .branch (.eq i j) t => 4 + 1 + natFieldBits i + natFieldBits j + natFieldBits t
  | .branch (.lt i j) t => 4 + 1 + natFieldBits i + natFieldBits j + natFieldBits t
  | .rand d s => 4 + natFieldBits d + natFieldBits s
  | .query p l o n => 4 + natFieldBits p + natFieldBits l + natFieldBits o + natFieldBits n
  | .macro m p l o n =>
      4 + natFieldBits m + natFieldBits p + natFieldBits l + natFieldBits o + natFieldBits n
  | .halt p l => 4 + natFieldBits p + natFieldBits l

/-- Binary description length of a program over `r` registers. -/
def ramProgramBits {r : Nat} (p : RAMProgram r) : Nat :=
  natFieldBits r + natFieldBits p.length + (p.map ramInstrBits).sum

/-! ## 2. Machine State and Word Packing -/

/-- Register contents and memory. -/
structure RAMData (r : Nat) where
  regs : Fin r → Nat
  mem : Nat → Nat

/-- Set register `i` to `v`. -/
def RAMData.set {r : Nat} (x : RAMData r) (i : Fin r) (v : Nat) : RAMData r :=
  ⟨Function.update x.regs i v, x.mem⟩

/-- All registers and memory cells zero. -/
def RAMData.zero (r : Nat) : RAMData r := ⟨fun _ => 0, fun _ => 0⟩

/-- Number of `w`-bit words holding `n` bits. -/
def wordsFor (w n : Nat) : Nat := if w = 0 then 0 else (n + w - 1) / w

/-- Pack bits into `w`-bit words, little-endian, last word zero-padded (`fuel` bounds the chunks). -/
def packBitsAux (w : Nat) : Nat → List Bool → List Nat
  | 0, _ => []
  | _ + 1, [] => []
  | fuel + 1, bs => bitsToNat (bs.take w) :: packBitsAux w fuel (bs.drop w)

/-- Pack bits into `w`-bit words, little-endian, last word zero-padded. -/
def packBits (w : Nat) (bs : List Bool) : List Nat := packBitsAux w (wordsFor w bs.length) bs

/-- The low `w` bits of a word, least significant first. -/
def wordBits (w v : Nat) : List Bool := List.ofFn fun (i : Fin w) => v.testBit i.val

/-- The first `n` bits of the `wordsFor w n` words at `mem[a ..]`. -/
def unpackWords (w : Nat) (mem : Nat → Nat) (a n : Nat) : List Bool :=
  ((List.range (wordsFor w n)).flatMap fun i => wordBits w (mem (a + i))).take n

/-- Overwrite `mem[a ..]` with `ws`. -/
def writeWords (mem : Nat → Nat) (a : Nat) (ws : List Nat) : Nat → Nat :=
  fun i => if a ≤ i ∧ i < a + ws.length then ws.getD (i - a) 0 else mem i

/-- Machine configuration: program counter, data, and cumulative resource counters. -/
structure RAMCfg (r : Nat) where
  pc : Nat
  data : RAMData r
  /-- Instructions plus I/O words charged so far in this phase. -/
  time : Nat
  /-- `spec` (non-coin) oracle queries made so far in this phase. -/
  queries : Nat
  /-- Memory cells touched so far (persists across phases). -/
  touched : Finset Nat

/-- Result of one step. -/
inductive RAMStep (r : Nat) where
  | next (c : RAMCfg r)
  | halt (out : List Bool) (c : RAMCfg r)
  | fault

/-! ## 3. Faulting Step Semantics -/

/-- A trusted macro table, supplied by the statement (never by the reduction): macro `id` maps
input bits to `some` output bits (or `none`, which faults), using only uniform coins, and is
charged `cost id` time units on top of its I/O words. -/
structure RAMMacros where
  run : Nat → List Bool → OracleComp unifSpec (Option (List Bool))
  cost : Nat → Nat

/-- The empty macro table: every macro call faults (cost 0). -/
def RAMMacros.none : RAMMacros := ⟨fun _ _ => pure Option.none, fun _ => 0⟩

/-- Coin queries of a macro, forwarded as `.inl` (`unifSpec`) queries of `unifSpec + spec`. -/
def ramLiftCoins {ι : Type} (spec : OracleSpec ι) :
    QueryImpl unifSpec (OracleComp (unifSpec + spec)) :=
  QueryImpl.mk fun u => (query (spec := unifSpec + spec) (.inl u) :
    OracleComp (unifSpec + spec) (unifSpec.Range u))

/-- One instruction of `p` at word size `w` with macro table `M`, in
`OracleComp (unifSpec + spec)`. Writing a value that does not fit a word, addressing a block that
does not fit, an undecodable query, a failing macro, and running off the program fault. -/
def ramStep {ι : Type} {spec : OracleSpec ι}
    [BitCodec spec.Domain] [BitCodec (Σ q : spec.Domain, spec.Range q)]
    {r : Nat} (w : Nat) (M : RAMMacros) (p : RAMProgram r) (c : RAMCfg r) :
    OracleComp (unifSpec + spec) (RAMStep r) :=
  let adv (x : RAMData r) (touched : Finset Nat) : RAMStep r :=
    .next { c with pc := c.pc + 1, data := x, time := c.time + 1, touched := touched }
  let put (d : Fin r) (v : Nat) : RAMStep r :=
    if Fits w v then adv (c.data.set d v) c.touched else .fault
  match p[c.pc]? with
  | none => pure .fault
  | some (.const d v) => pure (put d v)
  | some (.copy d s) => pure (adv (c.data.set d (c.data.regs s)) c.touched)
  | some (.bin f d i j) => pure (put d (f.eval (c.data.regs i) (c.data.regs j)))
  | some (.load d a) =>
      pure (adv (c.data.set d (c.data.mem (c.data.regs a))) (insert (c.data.regs a) c.touched))
  | some (.store a s) =>
      pure (adv ⟨c.data.regs, Function.update c.data.mem (c.data.regs a) (c.data.regs s)⟩
        (insert (c.data.regs a) c.touched))
  | some (.jump t) => pure (.next { c with pc := t, time := c.time + 1 })
  | some (.branch cnd t) =>
      let holds : Bool := match cnd with
        | .eq i j => decide (c.data.regs i = c.data.regs j)
        | .lt i j => decide (c.data.regs i < c.data.regs j)
      pure (.next { c with pc := if holds then t else c.pc + 1, time := c.time + 1 })
  | some (.rand d s) => do
      let v ← (query (spec := unifSpec + spec) (.inl (c.data.regs s)) :
        OracleComp (unifSpec + spec) (Fin (c.data.regs s + 1)))
      pure (put d v.val)
  | some (.query ptr len out outLen) =>
      let a := c.data.regs ptr
      let n := c.data.regs len
      let nw := wordsFor w n
      if Fits w (a + nw) then
        match BitCodec.decode (α := spec.Domain) (unpackWords w c.data.mem a n) with
        | none => pure .fault
        | some (q, _) => do
            let ans ← (query (spec := unifSpec + spec) (.inr q) :
              OracleComp (unifSpec + spec) (spec.Range q))
            let bits := BitCodec.encode (⟨q, ans⟩ : Σ q' : spec.Domain, spec.Range q')
            let ws := packBits w bits
            let o := c.data.regs out
            if Fits w bits.length ∧ Fits w (o + ws.length) then
              pure (.next
                { pc := c.pc + 1
                  data := ⟨Function.update c.data.regs outLen bits.length,
                    writeWords c.data.mem o ws⟩
                  time := c.time + 1 + nw + ws.length
                  queries := c.queries + 1
                  touched := c.touched ∪ Finset.Ico a (a + nw) ∪ Finset.Ico o (o + ws.length) })
            else pure .fault
      else pure .fault
  | some (.macro id ptr len out outLen) =>
      let a := c.data.regs ptr
      let n := c.data.regs len
      let nw := wordsFor w n
      if Fits w (a + nw) then do
        match ← simulateQ (ramLiftCoins spec) (M.run id (unpackWords w c.data.mem a n)) with
        | Option.none => pure .fault
        | some bits =>
            let ws := packBits w bits
            let o := c.data.regs out
            if Fits w bits.length ∧ Fits w (o + ws.length) then
              pure (.next
                { pc := c.pc + 1
                  data := ⟨Function.update c.data.regs outLen bits.length,
                    writeWords c.data.mem o ws⟩
                  time := c.time + 1 + M.cost id + nw + ws.length
                  queries := c.queries
                  touched := c.touched ∪ Finset.Ico a (a + nw) ∪ Finset.Ico o (o + ws.length) })
            else pure .fault
      else pure .fault
  | some (.halt ptr len) =>
      let a := c.data.regs ptr
      let n := c.data.regs len
      let nw := wordsFor w n
      if Fits w (a + nw) then
        pure (.halt (unpackWords w c.data.mem a n)
          { c with time := c.time + 1 + nw, touched := c.touched ∪ Finset.Ico a (a + nw) })
      else pure .fault

/-- Run at most `fuel` instructions. Returns the output bits and final configuration on `halt`;
`none` on fault or fuel exhaustion. -/
def ramRun {ι : Type} {spec : OracleSpec ι}
    [BitCodec spec.Domain] [BitCodec (Σ q : spec.Domain, spec.Range q)]
    {r : Nat} (w : Nat) (M : RAMMacros) (p : RAMProgram r) :
    Nat → RAMCfg r → OracleComp (unifSpec + spec) (Option (List Bool × RAMCfg r))
  | 0, _ => pure none
  | fuel + 1, c => do
      match ← ramStep w M p c with
      | .next c' => ramRun w M p fuel c'
      | .halt out c' => pure (some (out, c'))
      | .fault => pure none

/-- Minimum time charged before any coin draw, macro call, or `spec` query in `i` executes. -/
def ramInstrPreCost {r : Nat} (w : Nat) (M : RAMMacros) (i : RAMInstr r) (regs : Fin r → Nat) :
    Nat :=
  match i with
  | .query _ len _ _ => 1 + wordsFor w (regs len)
  | .macro id _ len _ _ => 1 + M.cost id + wordsFor w (regs len)
  | .halt _ len => 1 + wordsFor w (regs len)
  | _ => 1

/-- One instruction of `p` guarded by cumulative phase time budget `maxTime`: faults before
`ramStep` if `c.time + ramInstrPreCost w M instr c.data.regs > maxTime`, and faults immediately
after `ramStep` if the resulting `c'.time > maxTime` (catching query/macro answer-word overflow
before any subsequent instruction can execute). -/
def ramStepWithin {ι : Type} {spec : OracleSpec ι}
    [BitCodec spec.Domain] [BitCodec (Σ q : spec.Domain, spec.Range q)]
    {r : Nat} (w : Nat) (M : RAMMacros) (maxTime : Nat) (p : RAMProgram r) (c : RAMCfg r) :
    OracleComp (unifSpec + spec) (RAMStep r) :=
  match p[c.pc]? with
  | none => pure .fault
  | some instr =>
      if c.time + ramInstrPreCost w M instr c.data.regs ≤ maxTime then do
        match ← ramStep w M p c with
        | .next c' => if c'.time ≤ maxTime then pure (.next c') else pure .fault
        | .halt out c' => if c'.time ≤ maxTime then pure (.halt out c') else pure .fault
        | .fault => pure .fault
      else pure .fault

/-- Run at most `fuel` instructions while enforcing cumulative phase time `≤ maxTime` before and
after every step. Returns `some (out, c')` on `halt` within `maxTime`; `none` on fault, time
overflow, or fuel exhaustion. -/
def ramRunWithin {ι : Type} {spec : OracleSpec ι}
    [BitCodec spec.Domain] [BitCodec (Σ q : spec.Domain, spec.Range q)]
    {r : Nat} (w : Nat) (M : RAMMacros) (p : RAMProgram r) (maxTime : Nat) :
    Nat → RAMCfg r → OracleComp (unifSpec + spec) (Option (List Bool × RAMCfg r))
  | 0, _ => pure none
  | fuel + 1, c => do
      match ← ramStepWithin w M maxTime p c with
      | .next c' => ramRunWithin w M p maxTime fuel c'
      | .halt out c' => pure (some (out, c'))
      | .fault => pure none

/-! ## 4. Inputs, Phases, and the Single-Program Predicate -/

/-- Persistent machine state between phases: registers, memory and touched cells. -/
structure RAMSnapshot (r : Nat) where
  data : RAMData r
  touched : Finset Nat

/-- The initial snapshot: everything zero, nothing touched. -/
def RAMSnapshot.empty (r : Nat) : RAMSnapshot r := ⟨RAMData.zero r, ∅⟩

/-- Start a phase from `snap` on input bits `bs`: `mem[0] := |bs|`, `mem[1 ..] := packBits w bs`,
`pc := 0`, phase counters zero; registers and all other memory persist. Installing the input is
uncharged but its cells count as touched. Faults (`none`) if `|bs|` or its last address does not
fit a word. -/
def ramLoad {r : Nat} (w : Nat) (snap : RAMSnapshot r) (bs : List Bool) : Option (RAMCfg r) :=
  let ws := packBits w bs
  if Fits w bs.length ∧ Fits w (ws.length + 1) then
    some { pc := 0
           data := ⟨snap.data.regs, writeWords snap.data.mem 0 (bs.length :: ws)⟩
           time := 0
           queries := 0
           touched := snap.touched ∪ Finset.range (ws.length + 1) }
  else none

/-- Run one phase of `p` from `snap` on input `bs` within `fuel` time units (at most `fuel`
instructions, enforcing cumulative phase time `≤ fuel` before and after every step). -/
def ramRunPhase {ι : Type} {spec : OracleSpec ι}
    [BitCodec spec.Domain] [BitCodec (Σ q : spec.Domain, spec.Range q)]
    {r : Nat} (w : Nat) (M : RAMMacros) (p : RAMProgram r) (fuel : Nat) (snap : RAMSnapshot r)
    (bs : List Bool) :
    OracleComp (unifSpec + spec) (Option (List Bool × RAMCfg r)) :=
  match ramLoad w snap bs with
  | none => pure none
  | some c => ramRunWithin w M p fuel fuel c

/-- **Answer-bounded support.** The outcomes of `oa` along every path on which each `spec` answer
`a` to a query `q` is short: its query/answer pair encoding (the bits a RAM `query` writes back)
exceeds the query's own encoding by at most `nAns` bits. Coin (`unifSpec`) answers are
unrestricted. Restricting a query's answers never removes its short answers, so a program cannot
escape obligations by issuing long queries: the allowance grows with the query it pays to write. -/
def supportAnsLe {ι : Type} {spec : OracleSpec ι}
    [BitCodec spec.Domain] [BitCodec (Σ q : spec.Domain, spec.Range q)]
    (nAns : Nat) {α : Type} (oa : OracleComp (unifSpec + spec) α) : Set α :=
  OracleComp.construct (C := fun _ => Set α)
    (fun a => {a})
    (fun t _ r => match t with
      | .inl _ => ⋃ u, r u
      | .inr q => ⋃ (a : spec.Range q)
          (_ : (BitCodec.encode (⟨q, a⟩ : Σ q' : spec.Domain, spec.Range q')).length ≤
            (BitCodec.encode q).length + nAns), r a)
    oa

/-- Every run of a phase on which every `spec` answer is short (`supportAnsLe nAns`; every coin)
halts within `T` time units, `Q` `spec` queries and `S` touched cells, and its output and final
snapshot satisfy `post`. Longer answers are excluded because they cannot be written back within
any fixed time (`ramStep` faults on answers that do not fit a word). -/
def RAMPhaseHalts {ι : Type} (spec : OracleSpec ι)
    [BitCodec spec.Domain] [BitCodec (Σ q : spec.Domain, spec.Range q)]
    {r : Nat} (w : Nat) (M : RAMMacros) (p : RAMProgram r) (T Q S nAns : Nat)
    (post : List Bool → RAMSnapshot r → Prop) (snap : RAMSnapshot r) (bs : List Bool) : Prop :=
  ∀ o ∈ supportAnsLe (spec := spec) nAns (ramRunPhase (spec := spec) w M p T snap bs),
    ∃ out c, o = some (out, c) ∧ c.time ≤ T ∧ c.queries ≤ Q ∧ c.touched.card ≤ S ∧
      post out ⟨c.data, c.touched⟩

/-- Single-program evaluation: decode the halting output, `defaultOut` on fault or timeout. -/
def evalOracleRAM {ι : Type} {spec : OracleSpec ι} {In Out : Type}
    [BitCodec In] [BitCodec Out] [BitCodec spec.Domain] [BitCodec (Σ q : spec.Domain, spec.Range q)]
    {r : Nat} (w : Nat) (M : RAMMacros) (p : RAMProgram r) (defaultOut : Out) (T : Nat) (x : In) :
    OracleComp (unifSpec + spec) Out := do
  match ← ramRunPhase (spec := spec) w M p T (RAMSnapshot.empty r) (BitCodec.encode x) with
  | some (out, _) => match BitCodec.decode (α := Out) out with
      | some (y, _) => pure y
      | none => pure defaultOut
  | none => pure defaultOut

/-! ## 5. Black-Box RAM Transducers (`OracleRAMTransducer`) -/

/-- Concrete single-stage RAM budget for black-box transducers (`w` is the word size). -/
structure RAMBudget : Type where
  w : Nat
  n_in : Nat
  steps : Nat
  space : Nat
  desc : Nat

/-- Concrete two-stage RAM budget for black-box transducers (`w` is the word size). -/
structure TwoStageRAMBudget : Type where
  w : Nat
  n_in : Nat
  steps₁ : Nat
  steps₂ : Nat
  space : Nat
  desc : Nat

/-- External specification-side boundary wire codec on `α` (`defaultVal` is fixed outside `R`). -/
structure WireCodec (α : Type) : Type where
  encode : α → List Bool
  decode : List Bool → Option (α × List Bool)
  defaultVal : α

/-- Decode a bit-list via `c`, returning `c.defaultVal` if prefix decoding returns `none`. -/
def WireCodec.decodeOut {α : Type} (c : WireCodec α) (bs : List Bool) : α :=
  match c.decode bs with
  | some (x, _) => x
  | none => c.defaultVal

/-- External specification-side game wire codec for adversary queries and answers in `G`. -/
structure GameWireCodec {ιG : Type} (G : OracleSpec ιG) : Type where
  encQ : G.Domain → List Bool
  decR : (t : G.Domain) → List Bool → G.Range t
  /-- Statement-fixed query-kind classifier (`0` = online, `1` = offline RO, ...); selects the
  per-kind handler fuel `tStepK` (see `stepFuel`). Never supplied by the reduction. -/
  kind : G.Domain → Nat := fun _ => 0

/-- External specification-side routing from wire-level `(unifSpec + W_chal)` into `OracleComp T`. -/
structure TargetWireBridge {ιW ιT : Type} (W_chal : OracleSpec ιW) (T : OracleSpec ιT) : Type where
  fwdUnif : QueryImpl unifSpec (OracleComp T)
  fwdChal : QueryImpl W_chal (OracleComp T)

/-- Combined `QueryImpl` on `unifSpec + W_chal` induced by an external `TargetWireBridge`. -/
def TargetWireBridge.toQueryImpl {ιW ιT : Type} {W_chal : OracleSpec ιW} {T : OracleSpec ιT}
    (b : TargetWireBridge W_chal T) : QueryImpl (unifSpec + W_chal) (OracleComp T) where
  toFun
  | .inl u => b.fwdUnif u
  | .inr q => b.fwdChal q

/-- External specification-side wire codecs and oracle bridge for a 1-stage transducer. -/
structure TransducerWireSpec {ιG ιW ιT : Type}
    (G : OracleSpec ιG) (W_chal : OracleSpec ιW) (T : OracleSpec ιT)
    (In aIn aOut Out : Type) : Type where
  cIn : WireCodec In
  cAIn : WireCodec aIn
  cAOut : WireCodec aOut
  cOut : WireCodec Out
  game : GameWireCodec G
  bridge : TargetWireBridge W_chal T

/-- External specification-side wire codecs and oracle bridges for a 2-stage transducer. -/
structure TwoStageWireSpec {ιG ιW₁ ιW₂ ιT : Type}
    (G : OracleSpec ιG) (W_chal₁ : OracleSpec ιW₁) (W_chal₂ : OracleSpec ιW₂) (T : OracleSpec ιT)
    (In₁ Ch In₂ aIn aOut Out : Type) : Type where
  cIn₁ : WireCodec In₁
  cCh : WireCodec Ch
  cIn₂ : WireCodec In₂
  cAIn : WireCodec aIn
  cAOut : WireCodec aOut
  cOut : WireCodec Out
  game : GameWireCodec G
  bridge₁ : TargetWireBridge W_chal₁ T
  bridge₂ : TargetWireBridge W_chal₂ T

/-- Run one phase and return the raw output bits and resulting snapshot (`([], empty)` on fault
or timeout). -/
def evalRAMPhase {ι : Type} {spec : OracleSpec ι}
    [BitCodec spec.Domain] [BitCodec (Σ q : spec.Domain, spec.Range q)]
    {r : Nat} (w : Nat) (M : RAMMacros) (p : RAMProgram r) (fuel : Nat) (snap : RAMSnapshot r)
    (bs : List Bool) :
    OracleComp (unifSpec + spec) (List Bool × RAMSnapshot r) := do
  match ← ramRunPhase (spec := spec) w M p fuel snap bs with
  | some (out, c) => pure (out, ⟨c.data, c.touched⟩)
  | none => pure ([], RAMSnapshot.empty r)

/-- Phase halting within `T` time units and `S` touched cells (queries bounded by `T`, since each
costs at least one unit), with continuation postcondition `post`. -/
abbrev RAMPhaseHaltsCont {ι : Type} (spec : OracleSpec ι)
    [BitCodec spec.Domain] [BitCodec (Σ q : spec.Domain, spec.Range q)]
    {r : Nat} (w : Nat) (M : RAMMacros) (p : RAMProgram r) (T S nAns : Nat)
    (post : List Bool → RAMSnapshot r → Prop) (snap : RAMSnapshot r) (bs : List Bool) : Prop :=
  RAMPhaseHalts spec w M p T T S nAns post snap bs

/-- Pure finite word-RAM record for a 1-stage black-box oracle transducer (`Type 0`; no function,
closure, `QueryImpl`, or `defaultVal` fields inside `R`). -/
structure OracleRAMTransducer : Type where
  r : Nat
  initP : RAMProgram r
  handleP : RAMProgram r
  finishP : RAMProgram r
  tInit : Nat
  tStep : Nat
  tFin : Nat
  /-- Optional per-kind handler fuel (indexed by `GameWireCodec.kind`); `[]` means uniform
  `tStep`. Fuel only ever narrows: see `stepFuel`. -/
  tStepK : List Nat := []

/-- Per-word I/O coefficient charged by `stepFuel` per handled query (runner-local copy of
`ramQueryIOK`; `runnerIOK_eq` in `RAMReductionBound` ties the two). -/
def runnerIOK : Nat := 1024

/-- Handler fuel for game query `t`: uniform `tStep` when `tStepK = []`; otherwise the per-kind
fuel of `t`'s statement-fixed kind plus a per-word I/O allowance on `t`'s encoding, capped by
`tStep` (so fuel only narrows). -/
def stepFuel {ιG : Type} {G : OracleSpec ιG} (w tStep : Nat) (tStepK : List Nat)
    (game : GameWireCodec G) (t : G.Domain) : Nat :=
  match tStepK with
  | [] => tStep
  | l => min tStep (l.getD (game.kind t) tStep + runnerIOK * ((game.encQ t).length / w + 1))

/-- Total binary description length (in bits) of `R : OracleRAMTransducer`. -/
def OracleRAMTransducer.descBits (R : OracleRAMTransducer) : Nat :=
  ramProgramBits R.initP + ramProgramBits R.handleP + ramProgramBits R.finishP

/-- Step a single adversary computation tree `oa : OracleComp (unifSpec + G) aOut` for up to `qFuel`
game queries in `G`, forwarding `.inl` coin draws directly and answering `.inr` game queries by one
run of `handleP` over the persistent snapshot. -/
def runRAMHandleLoop {ιG ιW : Type} {G : OracleSpec ιG} {W_chal : OracleSpec ιW}
    {aOut : Type} [BitCodec W_chal.Domain] [BitCodec (Σ q : W_chal.Domain, W_chal.Range q)]
    {r : Nat} (w : Nat) (M : RAMMacros) (handleP : RAMProgram r) (tStep : G.Domain → Nat)
    (game : GameWireCodec G) (cAOut : WireCodec aOut)
    (oa : OracleComp (unifSpec + G) aOut) :
    Nat → RAMSnapshot r → OracleComp (unifSpec + W_chal) (aOut × RAMSnapshot r) :=
  OracleComp.construct
    (C := fun _ => Nat → RAMSnapshot r → OracleComp (unifSpec + W_chal) (aOut × RAMSnapshot r))
    (fun b _ snap => pure (b, snap))
    (fun q _ rec fuel snap =>
      match q with
      | .inl u => do
          let r ← (query (spec := unifSpec + W_chal) (.inl u) :
            OracleComp (unifSpec + W_chal) (unifSpec.Range u))
          rec r fuel snap
      | .inr t =>
          match fuel with
          | 0 => pure (cAOut.defaultVal, snap)
          | fuel' + 1 => do
              let (outBits, snap') ←
                evalRAMPhase (spec := W_chal) w M handleP (tStep t) snap (game.encQ t)
              rec (game.decR t outBits) fuel' snap')
    oa

/-- Wire-level `unifSpec + W_chal` execution of `R : OracleRAMTransducer` invoking `A` once. -/
def OracleRAMTransducer.evalKernel {ιG ιW ιT : Type}
    {G : OracleSpec ιG} {W_chal : OracleSpec ιW} {T : OracleSpec ιT}
    {In aIn aOut Out : Type}
    [BitCodec W_chal.Domain] [BitCodec (Σ q : W_chal.Domain, W_chal.Range q)]
    (R : OracleRAMTransducer) (wd : Nat) (M : RAMMacros)
    (w : TransducerWireSpec G W_chal T In aIn aOut Out)
    (A : aIn → OracleComp (unifSpec + G) aOut) (x : In) (qFuel : Nat) :
    OracleComp (unifSpec + W_chal) Out := do
  let (aBits, snap₀) ←
    evalRAMPhase (spec := W_chal) wd M R.initP R.tInit (RAMSnapshot.empty R.r) (w.cIn.encode x)
  let oa := A (w.cAIn.decodeOut aBits)
  let (b, snap₁) ←
    runRAMHandleLoop (W_chal := W_chal) wd M R.handleP (stepFuel wd R.tStep R.tStepK w.game) w.game
      w.cAOut oa qFuel snap₀
  let (outBits, _) ←
    evalRAMPhase (spec := W_chal) wd M R.finishP R.tFin snap₁ (w.cAOut.encode b)
  pure (w.cOut.decodeOut outBits)

/-- `runRAMHandleLoop` instrumented with the largest encoded game query (`game.encQ t`) that the
loop feeds to `handleP`. It is otherwise identical: same fuel, same phases, same answers. It only
observes; no headline is evaluated through it (it is used solely to select the run-local ledger). -/
def runRAMHandleLoopIO {ιG ιW : Type} {G : OracleSpec ιG} {W_chal : OracleSpec ιW}
    {aOut : Type} [BitCodec W_chal.Domain] [BitCodec (Σ q : W_chal.Domain, W_chal.Range q)]
    {r : Nat} (w : Nat) (M : RAMMacros) (handleP : RAMProgram r) (tStep : G.Domain → Nat)
    (game : GameWireCodec G) (cAOut : WireCodec aOut)
    (oa : OracleComp (unifSpec + G) aOut) :
    Nat → RAMSnapshot r → OracleComp (unifSpec + W_chal) (aOut × RAMSnapshot r × Nat) :=
  OracleComp.construct
    (C := fun _ => Nat → RAMSnapshot r →
      OracleComp (unifSpec + W_chal) (aOut × RAMSnapshot r × Nat))
    (fun b _ snap => pure (b, snap, 0))
    (fun q _ rec fuel snap =>
      match q with
      | .inl u => do
          let r ← (query (spec := unifSpec + W_chal) (.inl u) :
            OracleComp (unifSpec + W_chal) (unifSpec.Range u))
          rec r fuel snap
      | .inr t =>
          match fuel with
          | 0 => pure (cAOut.defaultVal, snap, 0)
          | fuel' + 1 => do
              let (outBits, snap') ←
                evalRAMPhase (spec := W_chal) w M handleP (tStep t) snap (game.encQ t)
              let (b, s, m) ← rec (game.decR t outBits) fuel' snap'
              pure (b, s, max (game.encQ t).length m))
    oa

/-- `evalKernel` instrumented the same way: additionally returns
`max |cIn.encode x| (max encoded game query read by the loop)`. -/
def OracleRAMTransducer.evalKernelIO {ιG ιW ιT : Type}
    {G : OracleSpec ιG} {W_chal : OracleSpec ιW} {T : OracleSpec ιT}
    {In aIn aOut Out : Type}
    [BitCodec W_chal.Domain] [BitCodec (Σ q : W_chal.Domain, W_chal.Range q)]
    (R : OracleRAMTransducer) (wd : Nat) (M : RAMMacros)
    (w : TransducerWireSpec G W_chal T In aIn aOut Out)
    (A : aIn → OracleComp (unifSpec + G) aOut) (x : In) (qFuel : Nat) :
    OracleComp (unifSpec + W_chal) (Out × Nat) := do
  let (aBits, snap₀) ←
    evalRAMPhase (spec := W_chal) wd M R.initP R.tInit (RAMSnapshot.empty R.r) (w.cIn.encode x)
  let oa := A (w.cAIn.decodeOut aBits)
  let (b, snap₁, m) ←
    runRAMHandleLoopIO (W_chal := W_chal) wd M R.handleP (stepFuel wd R.tStep R.tStepK w.game)
      w.game w.cAOut oa qFuel snap₀
  let (outBits, _) ←
    evalRAMPhase (spec := W_chal) wd M R.finishP R.tFin snap₁ (w.cAOut.encode b)
  pure (w.cOut.decodeOut outBits, max (w.cIn.encode x).length m)

/-- Execute `R : OracleRAMTransducer` in `OracleComp T` against black-box adversary `A` under
external specification-side wire codecs and bridge `w`. -/
def OracleRAMTransducer.eval {ιG ιW ιT : Type}
    {G : OracleSpec ιG} {W_chal : OracleSpec ιW} {T : OracleSpec ιT}
    {In aIn aOut Out : Type}
    [BitCodec W_chal.Domain] [BitCodec (Σ q : W_chal.Domain, W_chal.Range q)]
    (R : OracleRAMTransducer) (wd : Nat) (M : RAMMacros)
    (w : TransducerWireSpec G W_chal T In aIn aOut Out)
    (A : aIn → OracleComp (unifSpec + G) aOut) (x : In) (qFuel : Nat) :
    OracleComp T Out :=
  simulateQ w.bridge.toQueryImpl (R.evalKernel wd M w A x qFuel)

/-- Multi-query handle-and-finish halting and space (`≤ S`) obligation from `snap`. -/
def RAMHandleLoopHalts {ιG ιW ιT : Type}
    {G : OracleSpec ιG} {W_chal : OracleSpec ιW} {T : OracleSpec ιT}
    {In aIn aOut Out : Type}
    [BitCodec W_chal.Domain] [BitCodec (Σ q : W_chal.Domain, W_chal.Range q)]
    (w : TransducerWireSpec G W_chal T In aIn aOut Out)
    (R : OracleRAMTransducer) (wd : Nat) (M : RAMMacros) (n_in S : Nat) :
    Nat → RAMSnapshot R.r → Prop
  | 0, snap =>
      ∀ b : aOut, (w.cAOut.encode b).length ≤ n_in →
        RAMPhaseHaltsCont W_chal wd M R.finishP R.tFin S n_in
          (fun outBits _ => ∃ out rem, w.cOut.decode outBits = some (out, rem))
          snap (w.cAOut.encode b)
  | fuel + 1, snap =>
      (∀ b : aOut, (w.cAOut.encode b).length ≤ n_in →
        RAMPhaseHaltsCont W_chal wd M R.finishP R.tFin S n_in
          (fun outBits _ => ∃ out rem, w.cOut.decode outBits = some (out, rem))
          snap (w.cAOut.encode b)) ∧
      (∀ t : G.Domain, (w.game.encQ t).length ≤ n_in →
        RAMPhaseHaltsCont W_chal wd M R.handleP (stepFuel wd R.tStep R.tStepK w.game t) S n_in
          (fun _ snap' => RAMHandleLoopHalts w R wd M n_in S fuel snap')
          snap (w.game.encQ t))

/-- End-to-end halting, clean-decoding, and space (`≤ S`) certificate for `R`. -/
def RAMHandleChainHaltsWithin {ιG ιW ιT : Type}
    {G : OracleSpec ιG} {W_chal : OracleSpec ιW} {T : OracleSpec ιT}
    {In aIn aOut Out : Type}
    [BitCodec W_chal.Domain] [BitCodec (Σ q : W_chal.Domain, W_chal.Range q)]
    (w : TransducerWireSpec G W_chal T In aIn aOut Out)
    (R : OracleRAMTransducer) (wd : Nat) (M : RAMMacros) (qFuel n_in S : Nat) : Prop :=
  ∀ x : In, (w.cIn.encode x).length ≤ n_in →
    RAMPhaseHaltsCont W_chal wd M R.initP R.tInit S n_in
      (fun outBits snap₀ =>
        (∃ a rem, w.cAIn.decode outBits = some (a, rem)) ∧
        RAMHandleLoopHalts w R wd M n_in S qFuel snap₀)
      (RAMSnapshot.empty R.r) (w.cIn.encode x)

/-- **Trusted resource predicate (`RAMTransducerBounded`)** for a 1-stage
`OracleRAMTransducer` at word size `B.w` under external specification-side wire codecs and
bridge `w`. `R`'s total time is `tInit + qFuel * tStep + tFin ≤ B.steps`, excluding `A`'s own
cost. -/
def RAMTransducerBounded {ιG ιW ιT : Type}
    {G : OracleSpec ιG} {W_chal : OracleSpec ιW} {T : OracleSpec ιT}
    {In aIn aOut Out : Type}
    [BitCodec W_chal.Domain] [BitCodec (Σ q : W_chal.Domain, W_chal.Range q)]
    (w : TransducerWireSpec G W_chal T In aIn aOut Out)
    (R : OracleRAMTransducer) (M : RAMMacros) (qFuel : Nat) (B : RAMBudget) : Prop :=
  LawfulBitCodec W_chal.Domain ∧
  CanonBitCodec (Σ q : W_chal.Domain, W_chal.Range q) ∧
  R.descBits ≤ B.desc ∧
  R.tStep ≤ B.steps ∧
  R.tInit + qFuel * R.tStep + R.tFin ≤ B.steps ∧
  RAMHandleChainHaltsWithin w R B.w M qFuel B.n_in B.space

/-! ## 6. Two-Stage Black-Box RAM Transducers (`TwoStageRAMTransducer`) -/

/-- Inter-stage suspension record of a 2-stage transducer: either `A` finished in Stage 1 or `A`
is paused at query `t` with live `RAMSnapshot` and single remaining continuation. -/
inductive RAMTransducerMid {ιG : Type} (G : OracleSpec ιG) (aOut : Type) (r : Nat) : Type where
  | done (b : aOut) (snap : RAMSnapshot r)
  | paused (t : G.Domain) (snap : RAMSnapshot r)
      (cont : G.Range t → OracleComp (unifSpec + G) aOut)

/-- Pure finite word-RAM record for a 2-stage black-box oracle transducer (`Type 0`; no function,
closure, `QueryImpl`, or `defaultVal` fields inside `R`). -/
structure TwoStageRAMTransducer : Type where
  r : Nat
  initP : RAMProgram r
  handlePreP : RAMProgram r
  chDoneP : RAMProgram r
  resumeP : RAMProgram r
  handlePostP : RAMProgram r
  finishP : RAMProgram r
  tInit : Nat
  tPre : Nat
  tCD : Nat
  tRes : Nat
  tPost : Nat
  tFin : Nat
  /-- Optional per-kind Stage-1 handler fuel (`[]` = uniform `tPre`; see `stepFuel`). -/
  tPreK : List Nat := []
  /-- Optional per-kind Stage-2 handler fuel (`[]` = uniform `tPost`; see `stepFuel`). -/
  tPostK : List Nat := []

/-- Total binary description length (in bits) of `R : TwoStageRAMTransducer`. -/
def TwoStageRAMTransducer.descBits (R : TwoStageRAMTransducer) : Nat :=
  ramProgramBits R.initP + ramProgramBits R.handlePreP + ramProgramBits R.chDoneP +
    ramProgramBits R.resumeP + ramProgramBits R.handlePostP + ramProgramBits R.finishP

/-- Step a single Stage-1 adversary computation tree `oa : OracleComp (unifSpec + G) aOut` for up to
`qFuel₁` game queries until either `handlePreP` emits `true :: chBits` (suspending with `A`'s
single continuation) or `oa` finishes (running `chDoneP`). -/
def runRAMStage1Loop {ιG ιW₁ : Type} {G : OracleSpec ιG} {W_chal₁ : OracleSpec ιW₁}
    {Ch aOut : Type} [BitCodec W_chal₁.Domain] [BitCodec (Σ q : W_chal₁.Domain, W_chal₁.Range q)]
    {r : Nat} (w : Nat) (M : RAMMacros)
    (handlePreP : RAMProgram r) (tPre : G.Domain → Nat) (chDoneP : RAMProgram r) (tCD : Nat)
    (game : GameWireCodec G) (cCh : WireCodec Ch) (cAOut : WireCodec aOut)
    (oa : OracleComp (unifSpec + G) aOut) :
    Nat → RAMSnapshot r → OracleComp (unifSpec + W_chal₁) (Ch × RAMTransducerMid G aOut r) :=
  OracleComp.construct
    (C := fun _ => Nat → RAMSnapshot r →
      OracleComp (unifSpec + W_chal₁) (Ch × RAMTransducerMid G aOut r))
    (fun b _ snap => do
      let (chBits, snap') ← evalRAMPhase (spec := W_chal₁) w M chDoneP tCD snap (cAOut.encode b)
      pure (cCh.decodeOut chBits, .done b snap'))
    (fun q cont rec fuel snap =>
      match q with
      | .inl u => do
          let r ← (query (spec := unifSpec + W_chal₁) (.inl u) :
            OracleComp (unifSpec + W_chal₁) (unifSpec.Range u))
          rec r fuel snap
      | .inr t =>
          match fuel with
          | 0 => do
              let (chBits, snap') ←
                evalRAMPhase (spec := W_chal₁) w M chDoneP tCD snap (cAOut.encode cAOut.defaultVal)
              pure (cCh.decodeOut chBits, .done cAOut.defaultVal snap')
          | fuel' + 1 => do
              let (outBits, snap') ←
                evalRAMPhase (spec := W_chal₁) w M handlePreP (tPre t) snap (game.encQ t)
              match outBits with
              | true :: chBits => pure (cCh.decodeOut chBits, .paused t snap' cont)
              | false :: respBits => rec (game.decR t respBits) fuel' snap'
              | [] => rec (game.decR t []) fuel' snap')
    oa

/-- Wire-level Stage-1 execution of `R : TwoStageRAMTransducer` invoking `A` once. -/
def TwoStageRAMTransducer.eval1Kernel {ιG ιW₁ ιW₂ ιT : Type}
    {G : OracleSpec ιG} {W_chal₁ : OracleSpec ιW₁} {W_chal₂ : OracleSpec ιW₂} {T : OracleSpec ιT}
    {In₁ Ch In₂ aIn aOut Out : Type}
    [BitCodec W_chal₁.Domain] [BitCodec (Σ q : W_chal₁.Domain, W_chal₁.Range q)]
    (R : TwoStageRAMTransducer) (wd : Nat) (M : RAMMacros)
    (w : TwoStageWireSpec G W_chal₁ W_chal₂ T In₁ Ch In₂ aIn aOut Out)
    (A : aIn → OracleComp (unifSpec + G) aOut) (x₁ : In₁) (qFuel₁ : Nat) :
    OracleComp (unifSpec + W_chal₁) (Ch × RAMTransducerMid G aOut R.r) := do
  let (aBits, snap₀) ←
    evalRAMPhase (spec := W_chal₁) wd M R.initP R.tInit (RAMSnapshot.empty R.r) (w.cIn₁.encode x₁)
  let oa := A (w.cAIn.decodeOut aBits)
  runRAMStage1Loop (W_chal₁ := W_chal₁) wd M R.handlePreP (stepFuel wd R.tPre R.tPreK w.game)
    R.chDoneP R.tCD w.game w.cCh w.cAOut oa qFuel₁ snap₀

/-- Stage-1 execution of `R : TwoStageRAMTransducer` in `OracleComp T`. -/
def TwoStageRAMTransducer.eval1 {ιG ιW₁ ιW₂ ιT : Type}
    {G : OracleSpec ιG} {W_chal₁ : OracleSpec ιW₁} {W_chal₂ : OracleSpec ιW₂} {T : OracleSpec ιT}
    {In₁ Ch In₂ aIn aOut Out : Type}
    [BitCodec W_chal₁.Domain] [BitCodec (Σ q : W_chal₁.Domain, W_chal₁.Range q)]
    (R : TwoStageRAMTransducer) (wd : Nat) (M : RAMMacros)
    (w : TwoStageWireSpec G W_chal₁ W_chal₂ T In₁ Ch In₂ aIn aOut Out)
    (A : aIn → OracleComp (unifSpec + G) aOut) (x₁ : In₁) (qFuel₁ : Nat) :
    OracleComp T (Ch × RAMTransducerMid G aOut R.r) :=
  simulateQ w.bridge₁.toQueryImpl (R.eval1Kernel wd M w A x₁ qFuel₁)

/-- Wire-level Stage-2 execution of `R : TwoStageRAMTransducer` (takes no `A` argument; resumes a
paused continuation at most once). -/
def TwoStageRAMTransducer.eval2Kernel {ιG ιW₁ ιW₂ ιT : Type}
    {G : OracleSpec ιG} {W_chal₁ : OracleSpec ιW₁} {W_chal₂ : OracleSpec ιW₂} {T : OracleSpec ιT}
    {In₁ Ch In₂ aIn aOut Out : Type}
    [BitCodec W_chal₂.Domain] [BitCodec (Σ q : W_chal₂.Domain, W_chal₂.Range q)]
    (R : TwoStageRAMTransducer) (wd : Nat) (M : RAMMacros)
    (w : TwoStageWireSpec G W_chal₁ W_chal₂ T In₁ Ch In₂ aIn aOut Out)
    (mid : RAMTransducerMid G aOut R.r) (x₂ : In₂) (qFuel₂ : Nat) :
    OracleComp (unifSpec + W_chal₂) Out := do
  match mid with
  | .done b snap =>
      let (outBits, _) ←
        evalRAMPhase (spec := W_chal₂) wd M R.finishP R.tFin snap
          (w.cAOut.encode b ++ w.cIn₂.encode x₂)
      pure (w.cOut.decodeOut outBits)
  | .paused t snap cont =>
      let (respBits, snap₁) ←
        evalRAMPhase (spec := W_chal₂) wd M R.resumeP R.tRes snap (w.cIn₂.encode x₂)
      let (b, snap₂) ←
        runRAMHandleLoop (W_chal := W_chal₂) wd M R.handlePostP
          (stepFuel wd R.tPost R.tPostK w.game) w.game w.cAOut
          (cont (w.game.decR t respBits)) qFuel₂ snap₁
      let (outBits, _) ←
        evalRAMPhase (spec := W_chal₂) wd M R.finishP R.tFin snap₂
          (w.cAOut.encode b ++ w.cIn₂.encode x₂)
      pure (w.cOut.decodeOut outBits)

/-- `runRAMStage1Loop` instrumented with the largest encoded game query fed to `handlePreP`
(including the query at which Stage 1 pauses). Otherwise identical. -/
def runRAMStage1LoopIO {ιG ιW₁ : Type} {G : OracleSpec ιG} {W_chal₁ : OracleSpec ιW₁}
    {Ch aOut : Type} [BitCodec W_chal₁.Domain] [BitCodec (Σ q : W_chal₁.Domain, W_chal₁.Range q)]
    {r : Nat} (w : Nat) (M : RAMMacros)
    (handlePreP : RAMProgram r) (tPre : G.Domain → Nat) (chDoneP : RAMProgram r) (tCD : Nat)
    (game : GameWireCodec G) (cCh : WireCodec Ch) (cAOut : WireCodec aOut)
    (oa : OracleComp (unifSpec + G) aOut) :
    Nat → RAMSnapshot r →
      OracleComp (unifSpec + W_chal₁) (Ch × RAMTransducerMid G aOut r × Nat) :=
  OracleComp.construct
    (C := fun _ => Nat → RAMSnapshot r →
      OracleComp (unifSpec + W_chal₁) (Ch × RAMTransducerMid G aOut r × Nat))
    (fun b _ snap => do
      let (chBits, snap') ← evalRAMPhase (spec := W_chal₁) w M chDoneP tCD snap (cAOut.encode b)
      pure (cCh.decodeOut chBits, .done b snap', 0))
    (fun q cont rec fuel snap =>
      match q with
      | .inl u => do
          let r ← (query (spec := unifSpec + W_chal₁) (.inl u) :
            OracleComp (unifSpec + W_chal₁) (unifSpec.Range u))
          rec r fuel snap
      | .inr t =>
          match fuel with
          | 0 => do
              let (chBits, snap') ←
                evalRAMPhase (spec := W_chal₁) w M chDoneP tCD snap (cAOut.encode cAOut.defaultVal)
              pure (cCh.decodeOut chBits, .done cAOut.defaultVal snap', 0)
          | fuel' + 1 => do
              let (outBits, snap') ←
                evalRAMPhase (spec := W_chal₁) w M handlePreP (tPre t) snap (game.encQ t)
              match outBits with
              | true :: chBits => pure (cCh.decodeOut chBits, .paused t snap' cont,
                  (game.encQ t).length)
              | false :: respBits => do
                  let (c, m, k) ← rec (game.decR t respBits) fuel' snap'
                  pure (c, m, max (game.encQ t).length k)
              | [] => do
                  let (c, m, k) ← rec (game.decR t []) fuel' snap'
                  pure (c, m, max (game.encQ t).length k))
    oa

/-- `eval1Kernel` instrumented: additionally returns `max |cIn₁.encode x₁| (Stage-1 loop max)`. -/
def TwoStageRAMTransducer.eval1KernelIO {ιG ιW₁ ιW₂ ιT : Type}
    {G : OracleSpec ιG} {W_chal₁ : OracleSpec ιW₁} {W_chal₂ : OracleSpec ιW₂} {T : OracleSpec ιT}
    {In₁ Ch In₂ aIn aOut Out : Type}
    [BitCodec W_chal₁.Domain] [BitCodec (Σ q : W_chal₁.Domain, W_chal₁.Range q)]
    (R : TwoStageRAMTransducer) (wd : Nat) (M : RAMMacros)
    (w : TwoStageWireSpec G W_chal₁ W_chal₂ T In₁ Ch In₂ aIn aOut Out)
    (A : aIn → OracleComp (unifSpec + G) aOut) (x₁ : In₁) (qFuel₁ : Nat) :
    OracleComp (unifSpec + W_chal₁) (Ch × RAMTransducerMid G aOut R.r × Nat) := do
  let (aBits, snap₀) ←
    evalRAMPhase (spec := W_chal₁) wd M R.initP R.tInit (RAMSnapshot.empty R.r) (w.cIn₁.encode x₁)
  let oa := A (w.cAIn.decodeOut aBits)
  let (c, m, k) ←
    runRAMStage1LoopIO (W_chal₁ := W_chal₁) wd M R.handlePreP (stepFuel wd R.tPre R.tPreK w.game)
      R.chDoneP R.tCD w.game w.cCh w.cAOut oa qFuel₁ snap₀
  pure (c, m, max (w.cIn₁.encode x₁).length k)

/-- `eval2Kernel` instrumented: additionally returns `|cIn₂.encode x₂|`, maxed with the
post-resume handle loop's largest query on the `.paused` branch. -/
def TwoStageRAMTransducer.eval2KernelIO {ιG ιW₁ ιW₂ ιT : Type}
    {G : OracleSpec ιG} {W_chal₁ : OracleSpec ιW₁} {W_chal₂ : OracleSpec ιW₂} {T : OracleSpec ιT}
    {In₁ Ch In₂ aIn aOut Out : Type}
    [BitCodec W_chal₂.Domain] [BitCodec (Σ q : W_chal₂.Domain, W_chal₂.Range q)]
    (R : TwoStageRAMTransducer) (wd : Nat) (M : RAMMacros)
    (w : TwoStageWireSpec G W_chal₁ W_chal₂ T In₁ Ch In₂ aIn aOut Out)
    (mid : RAMTransducerMid G aOut R.r) (x₂ : In₂) (qFuel₂ : Nat) :
    OracleComp (unifSpec + W_chal₂) (Out × Nat) := do
  match mid with
  | .done b snap =>
      let (outBits, _) ←
        evalRAMPhase (spec := W_chal₂) wd M R.finishP R.tFin snap
          (w.cAOut.encode b ++ w.cIn₂.encode x₂)
      pure (w.cOut.decodeOut outBits, (w.cIn₂.encode x₂).length)
  | .paused t snap cont =>
      let (respBits, snap₁) ←
        evalRAMPhase (spec := W_chal₂) wd M R.resumeP R.tRes snap (w.cIn₂.encode x₂)
      let (b, snap₂, k) ←
        runRAMHandleLoopIO (W_chal := W_chal₂) wd M R.handlePostP
          (stepFuel wd R.tPost R.tPostK w.game) w.game w.cAOut
          (cont (w.game.decR t respBits)) qFuel₂ snap₁
      let (outBits, _) ←
        evalRAMPhase (spec := W_chal₂) wd M R.finishP R.tFin snap₂
          (w.cAOut.encode b ++ w.cIn₂.encode x₂)
      pure (w.cOut.decodeOut outBits, max (w.cIn₂.encode x₂).length k)

export TwoStageRAMTransducer (eval1KernelIO eval2KernelIO)

/-- Stage-2 execution of `R : TwoStageRAMTransducer` in `OracleComp T`. -/
def TwoStageRAMTransducer.eval2 {ιG ιW₁ ιW₂ ιT : Type}
    {G : OracleSpec ιG} {W_chal₁ : OracleSpec ιW₁} {W_chal₂ : OracleSpec ιW₂} {T : OracleSpec ιT}
    {In₁ Ch In₂ aIn aOut Out : Type}
    [BitCodec W_chal₂.Domain] [BitCodec (Σ q : W_chal₂.Domain, W_chal₂.Range q)]
    (R : TwoStageRAMTransducer) (wd : Nat) (M : RAMMacros)
    (w : TwoStageWireSpec G W_chal₁ W_chal₂ T In₁ Ch In₂ aIn aOut Out)
    (mid : RAMTransducerMid G aOut R.r) (x₂ : In₂) (qFuel₂ : Nat) :
    OracleComp T Out :=
  simulateQ w.bridge₂.toQueryImpl (R.eval2Kernel wd M w mid x₂ qFuel₂)

/-- Stage-2 `finishP` halting obligation when `A` finished during Stage 1. -/
def RAMStage2DoneHalts {ιG ιW₁ ιW₂ ιT : Type}
    {G : OracleSpec ιG} {W_chal₁ : OracleSpec ιW₁} {W_chal₂ : OracleSpec ιW₂} {T : OracleSpec ιT}
    {In₁ Ch In₂ aIn aOut Out : Type}
    [BitCodec W_chal₂.Domain] [BitCodec (Σ q : W_chal₂.Domain, W_chal₂.Range q)]
    (w : TwoStageWireSpec G W_chal₁ W_chal₂ T In₁ Ch In₂ aIn aOut Out)
    (R : TwoStageRAMTransducer) (wd : Nat) (M : RAMMacros) (n_in S : Nat) (b : aOut)
    (snap : RAMSnapshot R.r) : Prop :=
  ∀ x₂ : In₂, (w.cIn₂.encode x₂).length ≤ n_in →
    RAMPhaseHaltsCont W_chal₂ wd M R.finishP R.tFin S n_in
      (fun outBits _ => ∃ out rem, w.cOut.decode outBits = some (out, rem))
      snap (w.cAOut.encode b ++ w.cIn₂.encode x₂)

/-- Stage-2 post-challenge loop (`handlePostP` and `finishP`) halting obligation from `snap`. -/
def RAMStage2PostLoopHalts {ιG ιW₁ ιW₂ ιT : Type}
    {G : OracleSpec ιG} {W_chal₁ : OracleSpec ιW₁} {W_chal₂ : OracleSpec ιW₂} {T : OracleSpec ιT}
    {In₁ Ch In₂ aIn aOut Out : Type}
    [BitCodec W_chal₂.Domain] [BitCodec (Σ q : W_chal₂.Domain, W_chal₂.Range q)]
    (w : TwoStageWireSpec G W_chal₁ W_chal₂ T In₁ Ch In₂ aIn aOut Out)
    (R : TwoStageRAMTransducer) (wd : Nat) (M : RAMMacros) (n_in S : Nat) (x₂ : In₂) :
    Nat → RAMSnapshot R.r → Prop
  | 0, snap =>
      ∀ b : aOut, (w.cAOut.encode b).length ≤ n_in →
        RAMPhaseHaltsCont W_chal₂ wd M R.finishP R.tFin S n_in
          (fun outBits _ => ∃ out rem, w.cOut.decode outBits = some (out, rem))
          snap (w.cAOut.encode b ++ w.cIn₂.encode x₂)
  | fuel + 1, snap =>
      (∀ b : aOut, (w.cAOut.encode b).length ≤ n_in →
        RAMPhaseHaltsCont W_chal₂ wd M R.finishP R.tFin S n_in
          (fun outBits _ => ∃ out rem, w.cOut.decode outBits = some (out, rem))
          snap (w.cAOut.encode b ++ w.cIn₂.encode x₂)) ∧
      (∀ t : G.Domain, (w.game.encQ t).length ≤ n_in →
        RAMPhaseHaltsCont W_chal₂ wd M R.handlePostP (stepFuel wd R.tPost R.tPostK w.game t) S n_in
          (fun _ snap' => RAMStage2PostLoopHalts w R wd M n_in S x₂ fuel snap')
          snap (w.game.encQ t))

/-- Stage-2 `resumeP` + `RAMStage2PostLoopHalts` halting obligation from a paused snapshot. -/
def RAMStage2PausedHalts {ιG ιW₁ ιW₂ ιT : Type}
    {G : OracleSpec ιG} {W_chal₁ : OracleSpec ιW₁} {W_chal₂ : OracleSpec ιW₂} {T : OracleSpec ιT}
    {In₁ Ch In₂ aIn aOut Out : Type}
    [BitCodec W_chal₂.Domain] [BitCodec (Σ q : W_chal₂.Domain, W_chal₂.Range q)]
    (w : TwoStageWireSpec G W_chal₁ W_chal₂ T In₁ Ch In₂ aIn aOut Out)
    (R : TwoStageRAMTransducer) (wd : Nat) (M : RAMMacros) (qFuel₂ n_in S : Nat)
    (snap : RAMSnapshot R.r) : Prop :=
  ∀ x₂ : In₂, (w.cIn₂.encode x₂).length ≤ n_in →
    RAMPhaseHaltsCont W_chal₂ wd M R.resumeP R.tRes S n_in
      (fun _ snap₁ => RAMStage2PostLoopHalts w R wd M n_in S x₂ qFuel₂ snap₁)
      snap (w.cIn₂.encode x₂)

/-- Coupled Stage-1 + Stage-2 halting obligation from Stage-1 snapshot `snap`. -/
def RAMStage1LoopHalts {ιG ιW₁ ιW₂ ιT : Type}
    {G : OracleSpec ιG} {W_chal₁ : OracleSpec ιW₁} {W_chal₂ : OracleSpec ιW₂} {T : OracleSpec ιT}
    {In₁ Ch In₂ aIn aOut Out : Type}
    [BitCodec W_chal₁.Domain] [BitCodec (Σ q : W_chal₁.Domain, W_chal₁.Range q)]
    [BitCodec W_chal₂.Domain] [BitCodec (Σ q : W_chal₂.Domain, W_chal₂.Range q)]
    (w : TwoStageWireSpec G W_chal₁ W_chal₂ T In₁ Ch In₂ aIn aOut Out)
    (R : TwoStageRAMTransducer) (wd : Nat) (M : RAMMacros) (qFuel₂ n_in S : Nat) :
    Nat → RAMSnapshot R.r → Prop
  | 0, snap =>
      ∀ b : aOut, (w.cAOut.encode b).length ≤ n_in →
        RAMPhaseHaltsCont W_chal₁ wd M R.chDoneP R.tCD S n_in
          (fun chBits snap' =>
            (∃ ch rem, w.cCh.decode chBits = some (ch, rem)) ∧
            RAMStage2DoneHalts w R wd M n_in S b snap')
          snap (w.cAOut.encode b)
  | fuel + 1, snap =>
      (∀ b : aOut, (w.cAOut.encode b).length ≤ n_in →
        RAMPhaseHaltsCont W_chal₁ wd M R.chDoneP R.tCD S n_in
          (fun chBits snap' =>
            (∃ ch rem, w.cCh.decode chBits = some (ch, rem)) ∧
            RAMStage2DoneHalts w R wd M n_in S b snap')
          snap (w.cAOut.encode b)) ∧
      (∀ t : G.Domain, (w.game.encQ t).length ≤ n_in →
        RAMPhaseHaltsCont W_chal₁ wd M R.handlePreP (stepFuel wd R.tPre R.tPreK w.game t) S n_in
          (fun outBits snap' =>
            match outBits with
            | true :: chBits =>
                (∃ ch rem, w.cCh.decode chBits = some (ch, rem)) ∧
                RAMStage2PausedHalts w R wd M qFuel₂ n_in S snap'
            | false :: _ => RAMStage1LoopHalts w R wd M qFuel₂ n_in S fuel snap'
            | [] => False)
          snap (w.game.encQ t))

/-- Coupled two-stage halting, clean-decoding, and space (`≤ S`) certificate for `R`. -/
def RAMStage1ChainHaltsWithin {ιG ιW₁ ιW₂ ιT : Type}
    {G : OracleSpec ιG} {W_chal₁ : OracleSpec ιW₁} {W_chal₂ : OracleSpec ιW₂} {T : OracleSpec ιT}
    {In₁ Ch In₂ aIn aOut Out : Type}
    [BitCodec W_chal₁.Domain] [BitCodec (Σ q : W_chal₁.Domain, W_chal₁.Range q)]
    [BitCodec W_chal₂.Domain] [BitCodec (Σ q : W_chal₂.Domain, W_chal₂.Range q)]
    (w : TwoStageWireSpec G W_chal₁ W_chal₂ T In₁ Ch In₂ aIn aOut Out)
    (R : TwoStageRAMTransducer) (wd : Nat) (M : RAMMacros) (qFuel₁ qFuel₂ n_in S : Nat) : Prop :=
  ∀ x₁ : In₁, (w.cIn₁.encode x₁).length ≤ n_in →
    RAMPhaseHaltsCont W_chal₁ wd M R.initP R.tInit S n_in
      (fun outBits snap₀ =>
        (∃ a rem, w.cAIn.decode outBits = some (a, rem)) ∧
        RAMStage1LoopHalts w R wd M qFuel₂ n_in S qFuel₁ snap₀)
      (RAMSnapshot.empty R.r) (w.cIn₁.encode x₁)

/-- **Trusted resource predicate (`RAMTwoStageBounded`)** for a 2-stage
`TwoStageRAMTransducer` at word size `B.w` under external specification-side wire codecs and
bridges `w`. -/
def RAMTwoStageBounded {ιG ιW₁ ιW₂ ιT : Type}
    {G : OracleSpec ιG} {W_chal₁ : OracleSpec ιW₁} {W_chal₂ : OracleSpec ιW₂} {T : OracleSpec ιT}
    {In₁ Ch In₂ aIn aOut Out : Type}
    [BitCodec W_chal₁.Domain] [BitCodec (Σ q : W_chal₁.Domain, W_chal₁.Range q)]
    [BitCodec W_chal₂.Domain] [BitCodec (Σ q : W_chal₂.Domain, W_chal₂.Range q)]
    (w : TwoStageWireSpec G W_chal₁ W_chal₂ T In₁ Ch In₂ aIn aOut Out)
    (R : TwoStageRAMTransducer) (M : RAMMacros)
    (qFuel₁ qFuel₂ : Nat) (B : TwoStageRAMBudget) : Prop :=
  LawfulBitCodec W_chal₁.Domain ∧
  CanonBitCodec (Σ q : W_chal₁.Domain, W_chal₁.Range q) ∧
  LawfulBitCodec W_chal₂.Domain ∧
  CanonBitCodec (Σ q : W_chal₂.Domain, W_chal₂.Range q) ∧
  R.descBits ≤ B.desc ∧
  R.tPre ≤ B.steps₁ ∧
  R.tInit + qFuel₁ * R.tPre + R.tCD ≤ B.steps₁ ∧
  R.tPost ≤ B.steps₂ ∧
  R.tRes + qFuel₂ * R.tPost + R.tFin ≤ B.steps₂ ∧
  RAMStage1ChainHaltsWithin w R B.w M qFuel₁ qFuel₂ B.n_in B.space

end MainSecurity
