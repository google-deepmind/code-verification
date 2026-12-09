/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import Computational.Proofs.WordRAM.Compile.RamSymExec.SymExec  -- proof-setup: allow-public-import

/-!
# Verified `DetBT4` Micro-Template Library (`MicroTemplates`)

Untrusted, proof-only, `std3`-axiom-clean library of 17 core reusable native Word-RAM
micro-combinators built directly with `DetBT4`, `SymExec`, and `ram_symexec` — delivering
functional `DetB`, `BlockExitsTouched`, `SmallP`, and `QFree` in one proof pass per combinator.

## Contents

* **§1. Core Word / Slot / Heap Primitives (4 combinators)**:
  `constReg_detBT4`, `loadSlot_detBT4`, `storeSlot_detBT4`, `bumpAlloc_detBT4`.
* **§2. Tagged-Record Allocation, Field Access & Tag Dispatch (5 combinators)**:
  `tagRecAlloc2_detBT4`, `tagRecAlloc3_detBT4`, `tagRecFieldRead_detBT4`,
  `tagRecFieldWrite_detBT4`, `tagDispatch_detBT4`.
* **§3. Fixed-Width & LEB128 Varint Encode/Decode (5 combinators)**:
  `fixEncWord_detBT4`, `fixDecWord_detBT4`, `varintLenLoop_detBT4`, `varintEncLoop_detBT4`,
  `varintDecLoop_detBT4`.
* **§4. Bounded Slice Copy, Zero-Fill & Equality (3 combinators)**:
  `sliceCopyLoop_detBT4`, `sliceZeroLoop_detBT4`, `sliceEqLoop_detBT4`.
* **§5. Direct End-to-End Smoke Tests** exercising straight-line store-load forwarding
  (`ram_symexec_simp`), branching dispatch (`tagDispatch_detBT4`), bounded reflective loop
  unrolling (`symExecPrologueBoundedLoop_detBT4`), and all four forgetful `DetBT4` projections.

Additional bit-stream / length-checked `rdNat`, key-value table scan/insert combinators, and
multi-stage `Compile/Templates/` pipelines live in `RamSymExec.Patterns`.
-/

public section

set_option autoImplicit false

namespace Computational.Proofs.WordRAM.Compile.RamSymExec.MicroTemplates

open OracleComp OracleSpec
open _root_.MainSecurity (BitCodec RAMMacros RAMProgram RAMCfg RAMData RAMInstr RAMBinOp RAMCond
  Fits)
open Computational.Proofs.WordRAM.RamLib.Spec (BlockAt)
open Computational.Proofs.WordRAM.RamLib.Instr (goto condHolds)
open Computational.Proofs.WordRAM.Compile.Interface (numRegs regHp regFp)
open Computational.Proofs.WordRAM.Compile.Prims (execs AgreeOn constR loadSlot storeSlot alloc)
open Computational.Proofs.WordRAM.Compile.CodeSizeCompile (SmallP)
open Computational.Proofs.WordRAM.Compile.MacroExtDet (DetB QFree loopG)
open Computational.Proofs.WordRAM.Compile.Touched.Basic (BlockExitsTouched TouchedBelow)
open Computational.Proofs.WordRAM.Compile.RamSymExec.DetBT4 (DetBT4 DetBT4Ex iteBlk whileBlk
  forBlk iteG maxFields detBT4_seq detBT4_seq_post detBT4_ite detBT4_for detBT4_for_ex
  detBT4_while_constB fits_mono fits_zero fits_one fits_pow fits_sub fits_div fits_mod
  fits_shiftRight fits_and_left fits_and_right fits_or fits_two_pow_sub_one blockAt_iteBlk_parts
  blockAt_whileBlk_parts blockAt_split)
open Computational.Proofs.WordRAM.Compile.RamSymExec.SymExec (SymExpr SymMem SymRegs SymState
  SafeAllObls TouchAllObls WritesOutside symExecStraight symExecBoundedLoop
  symExecStraight_detBT4 symExecStraight_detBT4_simp symExecPrologueBoundedLoop_detBT4
  symExecIte_detBT4 symExecFor_detBT4 symExecWhile_detBT4 sym_ite_pos sym_ite_neg)

/-! ## §1. Register Aliases & Core Word / Slot / Heap Primitives -/

section CorePrimitives

/-- Concrete scratch register aliases `r2`–`r15` (distinct from `regHp = 0`, `regFp = 1`). -/
abbrev r2  : Fin numRegs := ⟨2,  by decide⟩
abbrev r3  : Fin numRegs := ⟨3,  by decide⟩
abbrev r4  : Fin numRegs := ⟨4,  by decide⟩
abbrev r5  : Fin numRegs := ⟨5,  by decide⟩
abbrev r6  : Fin numRegs := ⟨6,  by decide⟩
abbrev r7  : Fin numRegs := ⟨7,  by decide⟩
abbrev r8  : Fin numRegs := ⟨8,  by decide⟩
abbrev r9  : Fin numRegs := ⟨9,  by decide⟩
abbrev r10 : Fin numRegs := ⟨10, by decide⟩
abbrev r11 : Fin numRegs := ⟨11, by decide⟩
abbrev r12 : Fin numRegs := ⟨12, by decide⟩
abbrev r13 : Fin numRegs := ⟨13, by decide⟩
abbrev r14 : Fin numRegs := ⟨14, by decide⟩
abbrev r15 : Fin numRegs := ⟨15, by decide⟩

variable {ι : Type} {spec : OracleSpec ι}
  [BitCodec spec.Domain] [BitCodec (Σ q : spec.Domain, spec.Range q)]
  {w N : Nat} {M : RAMMacros} {p : RAMProgram numRegs} {o : Nat}

/-- **Combinator 1 (`constReg_detBT4`)**: load immediate `v` into register `d`. -/
theorem constReg_detBT4 (d : Fin numRegs) (v : Nat)
    (hb : BlockAt p o (constR d v)) (hv : v ≤ N) (hfit : Fits w v) (B : RAMCfg numRegs → Nat) :
    DetBT4 (spec := spec) w M p o (constR d v) N (fun _ => True) (execs (constR d v))
      (fun c c' => c'.data.regs d = v ∧
        (∀ x, x ≠ d → c'.data.regs x = c.data.regs x) ∧
        c'.data.mem = c.data.mem) 1 B := by
  ram_symexec using hb [constR]

/-- **Combinator 2 (`loadSlot_detBT4`)**: load frame slot `d := mem[fp + k]` using scratch `t ≠ regFp`. -/
theorem loadSlot_detBT4 (d t : Fin numRegs) (k : Nat) (ht : t ≠ regFp)
    (hb : BlockAt p o (loadSlot d t k)) (hkN : k ≤ N) (B : RAMCfg numRegs → Nat) :
    DetBT4 (spec := spec) w M p o (loadSlot d t k) N
      (fun c => Fits w k ∧ Fits w (c.data.regs regFp + k) ∧ c.data.regs regFp + k < B c)
      (execs (loadSlot d t k))
      (fun c c' => c'.data.regs d = c.data.mem (c.data.regs regFp + k) ∧
        (∀ x, x ≠ d → x ≠ t → c'.data.regs x = c.data.regs x) ∧
        c'.data.mem = c.data.mem) 3 B := by
  by_cases hdt : d = t
  · subst hdt
    ram_symexec using hb [loadSlot]
  · ram_symexec using hb [loadSlot]

/-- **Combinator 3 (`storeSlot_detBT4`)**: write frame slot `mem[fp + k] := s` (scratch `t ≠ regFp, s`),
with exact memory frame outside `fp + k`. -/
theorem storeSlot_detBT4 (s t : Fin numRegs) (k : Nat) (htFp : t ≠ regFp) (htS : t ≠ s)
    (hb : BlockAt p o (storeSlot s t k)) (hkN : k ≤ N) (B : RAMCfg numRegs → Nat) :
    DetBT4 (spec := spec) w M p o (storeSlot s t k) N
      (fun c => Fits w k ∧ Fits w (c.data.regs regFp + k) ∧ c.data.regs regFp + k < B c)
      (execs (storeSlot s t k))
      (fun c c' => c'.data.mem (c.data.regs regFp + k) = c.data.regs s ∧
        (∀ a, a ≠ c.data.regs regFp + k → c'.data.mem a = c.data.mem a) ∧
        (∀ x, x ≠ t → c'.data.regs x = c.data.regs x)) 3 B := by
  ram_symexec using hb [storeSlot]

/-- **Combinator 4 (`bumpAlloc_detBT4`)**: heap bump allocation `d := hp; hp := hp + n`
(distinct `d, t, regHp`). -/
theorem bumpAlloc_detBT4 (d t : Fin numRegs) (n : Nat) (hdHp : d ≠ regHp) (htHp : t ≠ regHp)
    (htD : t ≠ d) (hb : BlockAt p o (alloc d t n)) (hnN : n ≤ N) (B : RAMCfg numRegs → Nat) :
    DetBT4 (spec := spec) w M p o (alloc d t n) N
      (fun c => Fits w n ∧ Fits w (c.data.regs regHp + n))
      (execs (alloc d t n))
      (fun c c' => c'.data.regs d = c.data.regs regHp ∧
        c'.data.regs regHp = c.data.regs regHp + n ∧
        (∀ x, x ≠ d → x ≠ t → x ≠ regHp → c'.data.regs x = c.data.regs x) ∧
        c'.data.mem = c.data.mem) 3 B := by
  ram_symexec using hb [alloc]

end CorePrimitives

/-! ## §2. Tagged-Record Allocation, Field Read/Write, and Tag Dispatch -/

section TaggedRecords

variable {ι : Type} {spec : OracleSpec ι}
  [BitCodec spec.Domain] [BitCodec (Σ q : spec.Domain, spec.Range q)]
  {w N : Nat} {M : RAMMacros} {p : RAMProgram numRegs} {o : Nat}

/-- Allocate a 2-word tagged record `[tag, payload]` at `hp`:
inputs `r3 = tag`, `r4 = payload`; outputs `r2 = old hp`, `regHp = old hp + 2`; scratch `r5`. -/
@[expose] def tagRecAlloc2Code : List (RAMInstr numRegs) :=
  [.copy r2 regHp,
   .store r2 r3,
   .const r5 1,
   .bin .add r5 r2 r5,
   .store r5 r4,
   .const r5 2,
   .bin .add regHp r2 r5]

/-- **Combinator 5 (`tagRecAlloc2_detBT4`)**: 2-word tagged-record allocation `[tag, payload]`
with exact `AgreeOn` preservation below `hp`. -/
theorem tagRecAlloc2_detBT4 (hb : BlockAt p o tagRecAlloc2Code) (hN : 2 ≤ N)
    (B : RAMCfg numRegs → Nat) :
    DetBT4 (spec := spec) w M p o tagRecAlloc2Code N
      (fun c => 2 ≤ w ∧ Fits w (c.data.regs regHp + 2) ∧ c.data.regs regHp + 2 ≤ B c)
      (execs tagRecAlloc2Code)
      (fun c c' =>
        let ptr := c.data.regs regHp
        c'.data.regs r2 = ptr ∧
        c'.data.regs regHp = ptr + 2 ∧
        c'.data.mem ptr = c.data.regs r3 ∧
        c'.data.mem (ptr + 1) = c.data.regs r4 ∧
        (∀ a, a < ptr ∨ ptr + 2 ≤ a → c'.data.mem a = c.data.mem a) ∧
        (∀ x, x ≠ r2 → x ≠ r5 → x ≠ regHp → c'.data.regs x = c.data.regs x))
      7 B := by
  ram_symexec_simp using hb [tagRecAlloc2Code]

/-- Allocate a 3-word tagged record `[tag, f1, f2]` at `hp`:
inputs `r3 = tag`, `r4 = f1`, `r5 = f2`; outputs `r2 = old hp`, `regHp = old hp + 3`; scratch `r6`. -/
@[expose] def tagRecAlloc3Code : List (RAMInstr numRegs) :=
  [.copy r2 regHp,
   .store r2 r3,
   .const r6 1,
   .bin .add r6 r2 r6,
   .store r6 r4,
   .const r6 2,
   .bin .add r6 r2 r6,
   .store r6 r5,
   .const r6 3,
   .bin .add regHp r2 r6]

/-- **Combinator 6 (`tagRecAlloc3_detBT4`)**: 3-word tagged-record allocation `[tag, f1, f2]`
with exact `AgreeOn` preservation below `hp`. -/
theorem tagRecAlloc3_detBT4 (hb : BlockAt p o tagRecAlloc3Code) (hN : 3 ≤ N)
    (B : RAMCfg numRegs → Nat) :
    DetBT4 (spec := spec) w M p o tagRecAlloc3Code N
      (fun c => 2 ≤ w ∧ Fits w (c.data.regs regHp + 3) ∧ c.data.regs regHp + 3 ≤ B c)
      (execs tagRecAlloc3Code)
      (fun c c' =>
        let ptr := c.data.regs regHp
        c'.data.regs r2 = ptr ∧
        c'.data.regs regHp = ptr + 3 ∧
        c'.data.mem ptr = c.data.regs r3 ∧
        c'.data.mem (ptr + 1) = c.data.regs r4 ∧
        c'.data.mem (ptr + 2) = c.data.regs r5 ∧
        (∀ a, a < ptr ∨ ptr + 3 ≤ a → c'.data.mem a = c.data.mem a) ∧
        (∀ x, x ≠ r2 → x ≠ r6 → x ≠ regHp → c'.data.regs x = c.data.regs x))
      10 B := by
  ram_symexec_simp using hb [tagRecAlloc3Code]

/-- Read field `idx` of a record pointer in `r2` into `r4` (scratch `r5`). -/
@[expose] def tagRecFieldReadCode (idx : Nat) : List (RAMInstr numRegs) :=
  [.const r5 idx, .bin .add r5 r2 r5, .load r4 r5]

/-- **Combinator 7 (`tagRecFieldRead_detBT4`)**: tagged-record field read `r4 := mem[r2 + idx]`. -/
theorem tagRecFieldRead_detBT4 (idx : Nat) (hb : BlockAt p o (tagRecFieldReadCode idx))
    (hidxN : idx ≤ N) (B : RAMCfg numRegs → Nat) :
    DetBT4 (spec := spec) w M p o (tagRecFieldReadCode idx) N
      (fun c => Fits w idx ∧ Fits w (c.data.regs r2 + idx) ∧ c.data.regs r2 + idx < B c)
      (execs (tagRecFieldReadCode idx))
      (fun c c' => c'.data.regs r4 = c.data.mem (c.data.regs r2 + idx) ∧
        c'.data.mem = c.data.mem ∧
        (∀ x, x ≠ r4 → x ≠ r5 → c'.data.regs x = c.data.regs x))
      3 B := by
  ram_symexec using hb [tagRecFieldReadCode]

/-- Write field `idx` of a record pointer in `r2` with value `r3` (scratch `r5`). -/
@[expose] def tagRecFieldWriteCode (idx : Nat) : List (RAMInstr numRegs) :=
  [.const r5 idx, .bin .add r5 r2 r5, .store r5 r3]

/-- **Combinator 8 (`tagRecFieldWrite_detBT4`)**: tagged-record field write `mem[r2 + idx] := r3`
with exact single-cell memory frame. -/
theorem tagRecFieldWrite_detBT4 (idx : Nat) (hb : BlockAt p o (tagRecFieldWriteCode idx))
    (hidxN : idx ≤ N) (B : RAMCfg numRegs → Nat) :
    DetBT4 (spec := spec) w M p o (tagRecFieldWriteCode idx) N
      (fun c => Fits w idx ∧ Fits w (c.data.regs r2 + idx) ∧ c.data.regs r2 + idx < B c)
      (execs (tagRecFieldWriteCode idx))
      (fun c c' =>
        c'.data.mem (c.data.regs r2 + idx) = c.data.regs r3 ∧
        (∀ a, a ≠ c.data.regs r2 + idx → c'.data.mem a = c.data.mem a) ∧
        (∀ x, x ≠ r5 → c'.data.regs x = c.data.regs x))
      3 B := by
  ram_symexec using hb [tagRecFieldWriteCode]

/-- Prologue loading record tag `r4 := mem[r2]` and target tag `r5 := tagVal`. -/
@[expose] def tagLoadCode (tagVal : Nat) : List (RAMInstr numRegs) :=
  [.load r4 r2, .const r5 tagVal]

/-- 2-way tag dispatch on record pointer `r2`: runs `blkT` if `mem[r2] = tagVal`, else `blkE`. -/
@[expose] def tagDispatchCode (tagVal : Nat) (blkE blkT : List (RAMInstr numRegs)) (o : Nat) :
    List (RAMInstr numRegs) :=
  tagLoadCode tagVal ++ iteBlk (.eq r4 r5) blkE blkT (o + 2)

/-- **Combinator 9 (`tagDispatch_detBT4`)**: 2-way tag dispatch combining `tagLoadCode` with
arbitrary `DetBT4` arm blocks `blkE` and `blkT`. -/
theorem tagDispatch_detBT4 (tagVal : Nat) {blkE blkT : List (RAMInstr numRegs)}
    {tE tT : Nat} {Pre PreE PreT : RAMCfg numRegs → Prop}
    {gE gT : RAMCfg numRegs → RAMCfg numRegs}
    {QE QT : RAMCfg numRegs → RAMCfg numRegs → Prop}
    {BE BT B : RAMCfg numRegs → Nat}
    (hb : BlockAt p o (tagDispatchCode tagVal blkE blkT o))
    (htagN : tagVal ≤ N) (hfitTag : Fits w tagVal)
    (hoN : o + 2 + (blkE.length + 2 + blkT.length) ≤ N)
    (hptrB : ∀ c, Pre c → c.data.regs r2 < B c)
    (hE : DetBT4 (spec := spec) w M p (o + 3) blkE N PreE gE QE tE BE)
    (hT : DetBT4 (spec := spec) w M p (o + 2 + blkE.length + 2) blkT N PreT gT QT tT BT)
    (hPT : ∀ c, c.pc = o → Pre c → c.data.mem (c.data.regs r2) = tagVal →
      PreT (goto (execs (tagLoadCode tagVal) c) (o + 2 + blkE.length + 2)))
    (hPE : ∀ c, c.pc = o → Pre c → c.data.mem (c.data.regs r2) ≠ tagVal →
      PreE (goto (execs (tagLoadCode tagVal) c) (o + 3)))
    (hBT : ∀ c, c.pc = o → Pre c → c.data.mem (c.data.regs r2) = tagVal →
      BT (goto (execs (tagLoadCode tagVal) c) (o + 2 + blkE.length + 2)) ≤ B c)
    (hBE : ∀ c, c.pc = o → Pre c → c.data.mem (c.data.regs r2) ≠ tagVal →
      BE (goto (execs (tagLoadCode tagVal) c) (o + 3)) ≤ B c) :
    DetBT4 (spec := spec) w M p o (tagDispatchCode tagVal blkE blkT o) N Pre
      (fun c => iteG (o + 2) blkE.length blkT.length (.eq r4 r5) gE gT
        (execs (tagLoadCode tagVal) c))
      (fun c c' =>
        let c1 := execs (tagLoadCode tagVal) c
        if c.data.mem (c.data.regs r2) = tagVal then
          QT (goto c1 (o + 2 + blkE.length + 2)) c'
        else
          QE (goto c1 (o + 3)) (gE (goto c1 (o + 3))))
      (2 + (1 + max tT (tE + 1))) B := by
  obtain ⟨hbPre, hbIte⟩ := blockAt_split hb (oB := o + 2) (by simp [tagLoadCode])
  have hPre4 : DetBT4 (spec := spec) w M p o (tagLoadCode tagVal) N Pre
      (execs (tagLoadCode tagVal))
      (fun c c1 => Pre c ∧ c1 = execs (tagLoadCode tagVal) c ∧
        c1.data.regs r4 = c.data.mem (c.data.regs r2) ∧ c1.data.regs r5 = tagVal)
      2 B := by
    ram_symexec using hbPre [tagLoadCode]
    exact hptrB _ hc
  have hIte4 := detBT4_ite (.eq r4 r5) hbIte hE hT hoN
    (Pre := fun c1 => ∃ c, c.pc = o ∧ Pre c ∧ c1 = execs (tagLoadCode tagVal) c ∧
      c1.data.regs r4 = c.data.mem (c.data.regs r2) ∧ c1.data.regs r5 = tagVal)
    (B := fun c1 =>
      if condHolds c1 (.eq r4 r5) = true then BT (goto c1 (o + 2 + blkE.length + 2))
      else BE (goto c1 (o + 3)))
    (fun c1 _ ⟨c, hpc, hP, hc1, hr4, hr5⟩ hcond => by
      subst hc1
      have heq : c.data.mem (c.data.regs r2) = tagVal := by
        simpa [condHolds, hr4, hr5] using hcond
      exact hPT c hpc hP heq)
    (fun c1 _ ⟨c, hpc, hP, hc1, hr4, hr5⟩ hcond => by
      subst hc1
      have hne : c.data.mem (c.data.regs r2) ≠ tagVal := by
        simpa [condHolds, hr4, hr5] using hcond
      exact hPE c hpc hP hne)
    (fun c1 _ _ hcond => by simp [hcond])
    (fun c1 _ _ hcond => by simp [hcond])
  refine detBT4_seq_post hPre4 hIte4
    (fun c hpc hc ⟨hP, hc1, hr4, hr5⟩ => ⟨c, hpc, hP, hc1, hr4, hr5⟩)
    (fun _ _ _ => le_rfl)
    (fun c hpc hc ⟨_, _, hr4, hr5⟩ => by
      by_cases heq : c.data.mem (c.data.regs r2) = tagVal
      · have hcond : condHolds (execs (tagLoadCode tagVal) c) (.eq r4 r5) = true := by
          simp [condHolds, hr4, hr5, heq]
        simpa [hcond] using hBT c hpc hc heq
      · have hcond : condHolds (execs (tagLoadCode tagVal) c) (.eq r4 r5) = false := by
          simp [condHolds, hr4, hr5, heq]
        simpa [hcond] using hBE c hpc hc heq)
    (fun c _ _ ⟨_, _, hr4, hr5⟩ hq => by
      by_cases heq : c.data.mem (c.data.regs r2) = tagVal
      · have hcond : condHolds (execs (tagLoadCode tagVal) c) (.eq r4 r5) = true := by
          simp [condHolds, hr4, hr5, heq]
        simpa [heq, hcond] using hq
      · have hcond : condHolds (execs (tagLoadCode tagVal) c) (.eq r4 r5) = false := by
          simp [condHolds, hr4, hr5, heq]
        simpa [heq, hcond] using hq)
    le_rfl

end TaggedRecords

/-! ## §3. Fixed-Width & LEB128 Varint Encode / Decode -/

section FixedAndVarint

variable {ι : Type} {spec : OracleSpec ι}
  [BitCodec spec.Domain] [BitCodec (Σ q : spec.Domain, spec.Range q)]
  {w N : Nat} {M : RAMMacros} {p : RAMProgram numRegs} {o : Nat}

/-- Pack the low `k` bits of `r3` at bit offset `off` into word `mem[r2]`:
`mem[r2] := mem[r2] ||| ((r3 &&& (2^k - 1)) <<< off)` (scratch `r4, r5`).
Builds `2^k - 1` from `(1 <<< k) - 1` so all immediates are `≤ max k (max off 1)`. -/
@[expose] def fixEncWordCode (k off : Nat) : List (RAMInstr numRegs) :=
  [.const r4 1,
   .const r5 k,
   .bin .shiftLeft r4 r4 r5,
   .const r5 1,
   .bin .sub r4 r4 r5,
   .bin .and r4 r3 r4,
   .const r5 off,
   .bin .shiftLeft r4 r4 r5,
   .load r5 r2,
   .bin .or r4 r5 r4,
   .store r2 r4]

private theorem fits_masked_shift {w k off v : Nat} (hk : k + off ≤ w) :
    Fits w ((v &&& (1 <<< k - 1)) <<< off) := by
  simp only [Nat.shiftLeft_eq, Nat.one_mul]
  have h1 : (v &&& (2 ^ k - 1)) < 2 ^ k :=
    Nat.lt_of_le_of_lt (Nat.and_le_right (n := v) (m := 2 ^ k - 1))
      (Nat.sub_lt (Nat.two_pow_pos k) Nat.one_pos)
  have h2 : (v &&& (2 ^ k - 1)) * 2 ^ off < 2 ^ k * 2 ^ off :=
    Nat.mul_lt_mul_of_pos_right h1 (Nat.two_pow_pos off)
  have h3 : 2 ^ k * 2 ^ off = 2 ^ (k + off) := (Nat.pow_add 2 k off).symm
  exact fits_pow hk (h3 ▸ h2)

/-- **Combinator 10 (`fixEncWord_detBT4`)**: fixed-width `k`-bit field pack at bit offset `off`
into `mem[r2]`. -/
theorem fixEncWord_detBT4 (k off : Nat) (hb : BlockAt p o (fixEncWordCode k off))
    (hN : max k (max off 1) ≤ N) (B : RAMCfg numRegs → Nat) :
    DetBT4 (spec := spec) w M p o (fixEncWordCode k off) N
      (fun c => 1 ≤ w ∧ k < w ∧ off < w ∧ k + off ≤ w ∧
        Fits w (c.data.mem (c.data.regs r2)) ∧ c.data.regs r2 < B c)
      (execs (fixEncWordCode k off))
      (fun c c' =>
        c'.data.mem (c.data.regs r2) =
          (c.data.mem (c.data.regs r2) ||| ((c.data.regs r3 &&& (2 ^ k - 1)) <<< off)) ∧
        (∀ a, a ≠ c.data.regs r2 → c'.data.mem a = c.data.mem a) ∧
        (∀ x, x ≠ r4 → x ≠ r5 → c'.data.regs x = c.data.regs x))
      11 B := by
  ram_symexec using hb [fixEncWordCode]
  · refine fits_or (by assumption) (fits_masked_shift (by omega))
  · exact fits_masked_shift (by omega)
  · exact fits_and_right (fits_sub (fits_pow (k := k + 1) (by omega)
      (by simp only [Nat.shiftLeft_eq, Nat.one_mul]; exact Nat.pow_lt_pow_right (by omega) (by omega))))
  · exact fits_sub (fits_pow (k := k + 1) (by omega)
      (by simp only [Nat.shiftLeft_eq, Nat.one_mul]; exact Nat.pow_lt_pow_right (by omega) (by omega)))
  · simp only [Nat.shiftLeft_eq, Nat.one_mul]
    exact Nat.pow_lt_pow_right (by omega) (by omega)
  · simp [Nat.shiftLeft_eq]

/-- Extract the `k`-bit field at bit offset `off` from `mem[r2]` into `r3` (scratch `r4, r5`). -/
@[expose] def fixDecWordCode (k off : Nat) : List (RAMInstr numRegs) :=
  [.load r3 r2,
   .const r5 off,
   .bin .shiftRight r3 r3 r5,
   .const r4 1,
   .const r5 k,
   .bin .shiftLeft r4 r4 r5,
   .const r5 1,
   .bin .sub r4 r4 r5,
   .bin .and r3 r3 r4]

/-- **Combinator 11 (`fixDecWord_detBT4`)**: fixed-width `k`-bit field extract from `mem[r2]`,
certifying both exact value `((mem[r2] >>> off) &&& (2^k - 1))` and `< 2^k`. -/
theorem fixDecWord_detBT4 (k off : Nat) (hb : BlockAt p o (fixDecWordCode k off))
    (hN : max k (max off 1) ≤ N) (B : RAMCfg numRegs → Nat) :
    DetBT4 (spec := spec) w M p o (fixDecWordCode k off) N
      (fun c => 1 ≤ w ∧ k < w ∧ off < w ∧
        Fits w (c.data.mem (c.data.regs r2)) ∧ c.data.regs r2 < B c)
      (execs (fixDecWordCode k off))
      (fun c c' =>
        c'.data.regs r3 = ((c.data.mem (c.data.regs r2) >>> off) &&& (2 ^ k - 1)) ∧
        c'.data.regs r3 < 2 ^ k ∧
        c'.data.mem = c.data.mem ∧
        (∀ x, x ≠ r3 → x ≠ r4 → x ≠ r5 → c'.data.regs x = c.data.regs x))
      9 B := by
  ram_symexec using hb [fixDecWordCode]
  · exact fits_and_right (fits_sub (fits_pow (k := k + 1) (by omega)
      (by simp only [Nat.shiftLeft_eq, Nat.one_mul]; exact Nat.pow_lt_pow_right (by omega) (by omega))))
  · exact fits_sub (fits_pow (k := k + 1) (by omega)
      (by simp only [Nat.shiftLeft_eq, Nat.one_mul]; exact Nat.pow_lt_pow_right (by omega) (by omega)))
  · simp only [Nat.shiftLeft_eq, Nat.one_mul]
    exact Nat.pow_lt_pow_right (by omega) (by omega)
  · simp [Nat.shiftLeft_eq]
  · simp only [Nat.shiftLeft_eq, Nat.one_mul]
    exact Nat.lt_of_le_of_lt (Nat.and_le_right (n := _ >>> off) (m := 2 ^ k - 1))
      (Nat.sub_lt (Nat.two_pow_pos k) Nat.one_pos)

/-- Number of LEB128 bytes needed to encode a natural number `n` (`≥ 1`). -/
@[expose] def leb128Len : Nat → Nat
  | n => if n < 128 then 1 else 1 + leb128Len (n / 128)
termination_by n => n
decreasing_by omega

theorem leb128Len_pos (n : Nat) : 1 ≤ leb128Len n := by
  conv_lhs => skip
  unfold leb128Len
  by_cases h : n < 128
  · simp [h]
  · simp [h]

theorem leb128Len_lt (n : Nat) (h : n < 128) : leb128Len n = 1 := by
  unfold leb128Len; simp [h]

theorem leb128Len_ge (n : Nat) (h : 128 ≤ n) : leb128Len n = 1 + leb128Len (n / 128) := by
  conv_lhs => unfold leb128Len
  have hnot : ¬ n < 128 := by omega
  simp [hnot]

/-- Byte `j` of the LEB128 encoding of `n`: 7 value bits + continuation bit (`128` iff `n / 128^(j+1) > 0`). -/
@[expose] def leb128Byte (n j : Nat) : Nat :=
  (n / 128 ^ j) % 128 + if n / 128 ^ (j + 1) = 0 then 0 else 128

theorem leb128Byte_lt (n j : Nat) : leb128Byte n j < 256 := by
  unfold leb128Byte
  have h1 : (n / 128 ^ j) % 128 < 128 := Nat.mod_lt _ (by omega)
  split <;> omega

theorem leb128Byte_zero (n : Nat) :
    leb128Byte n 0 = n % 128 + if n / 128 = 0 then 0 else 128 := by
  simp [leb128Byte]

theorem leb128Byte_succ (n j : Nat) : leb128Byte (n / 128) j = leb128Byte n (j + 1) := by
  unfold leb128Byte
  have h1 : n / 128 / 128 ^ j = n / 128 ^ (j + 1) := by
    rw [Nat.div_div_eq_div_mul, ← Nat.pow_succ']
  have h2 : n / 128 / 128 ^ (j + 1) = n / 128 ^ (j + 1 + 1) := by
    rw [Nat.div_div_eq_div_mul, ← Nat.pow_succ']
  rw [h1, h2]

/-- Body of the LEB128 byte-counting loop: `r2 := r2 / r4` (`r4 = 128`), `r3 := r3 + r5` (`r5 = 1`). -/
@[expose] def varintLenBody : List (RAMInstr numRegs) :=
  [.bin .div r2 r2 r4, .bin .add r3 r3 r5]

/-- LEB128 byte-counting loop (`while r2 ≥ 128 do r2 /= 128; r3 += 1`). -/
@[expose] def varintLenLoopCode (o : Nat) : List (RAMInstr numRegs) :=
  whileBlk (.lt r2 r4) varintLenBody o

/-- **Combinator 12 (`varintLenLoop_detBT4`)**: LEB128 byte-count loop computing
`r3_out = r3_in + (leb128Len n - 1)` in `4 * (leb128Len n - 1) + 1` steps with zero memory touches. -/
theorem varintLenLoop_detBT4 (n acc0 : Nat) (hb : BlockAt p o (varintLenLoopCode o))
    (hoN : o + 4 ≤ N) (hfitTot : Fits w (acc0 + leb128Len n)) (B : RAMCfg numRegs → Nat)
    (hBgoto : ∀ c pc', B (goto c pc') = B c)
    (hBreg : ∀ c c', c'.data.mem = c.data.mem → c'.data.regs regHp = c.data.regs regHp →
      B c' ≤ B c) :
    DetBT4Ex (spec := spec) w M p o (varintLenLoopCode o) N
      (fun c => c.data.regs r2 = n ∧ c.data.regs r3 = acc0 ∧
        c.data.regs r4 = 128 ∧ c.data.regs r5 = 1 ∧ Fits w n)
      (fun c c' => c'.data.regs r2 < 128 ∧
        c'.data.regs r3 = acc0 + (leb128Len n - 1) ∧
        c'.data.regs r4 = 128 ∧ c'.data.regs r5 = 1 ∧
        c'.data.mem = c.data.mem)
      (4 * (leb128Len n - 1) + 1) B := by
  let St : (Nat × Nat) → RAMCfg numRegs → Prop :=
    fun ⟨v, acc⟩ c =>
      c.data.regs r2 = v ∧ c.data.regs r3 = acc ∧ c.data.regs r4 = 128 ∧
      c.data.regs r5 = 1 ∧ Fits w v ∧ acc + leb128Len v = acc0 + leb128Len n
  obtain ⟨-, hbBody, -⟩ := blockAt_whileBlk_parts hb
  refine DetBT4.detBT4_param_wit hb
    (by ram_smallp [varintLenLoopCode, varintLenBody])
    (by ram_qfree [varintLenLoopCode, varintLenBody])
    (fun c => (c.data.mem, c.data.regs regHp)) fun ⟨m0, hp0⟩ _ => ?_
  let StF : (Nat × Nat) → RAMCfg numRegs → Prop := fun p c =>
    St p c ∧ c.data.mem = m0 ∧ c.data.regs regHp = hp0
  have hw := detBT4_while_constB (spec := spec) (w := w) (M := M) (p := p) (N := N)
    (.lt r2 r4) StF (fun s => leb128Len s.1 - 1) (fun s => 4 * (leb128Len s.1 - 1) + 1) B hb
    (by ram_smallp [varintLenBody]) (by ram_qfree [varintLenBody])
    (by simp [varintLenBody]; omega) (fun _ _ _ h => h) hBgoto
    (fun ⟨v, acc⟩ h0 => by
      dsimp only at h0
      have hvlt : v < 128 := by
        by_contra hge
        have hl := leb128Len_ge v (by omega)
        have hp := leb128Len_pos (v / 128)
        omega
      refine ⟨by dsimp only; omega, fun c _ ⟨⟨hr2, _, hr4, _, _, _⟩, _, _⟩ => ?_⟩
      simp [condHolds, hr2, hr4, hvlt])
    (fun ⟨v, acc⟩ hpos => by
      dsimp only at hpos
      have hge : 128 ≤ v := by
        by_contra hlt
        have hl := leb128Len_lt v (by omega)
        omega
      have hl := leb128Len_ge v hge
      have hp := leb128Len_pos (v / 128)
      have hBody4 : DetBT4 (spec := spec) w M p (o + 1) varintLenBody N
          (StF (v, acc)) (execs varintLenBody)
          (fun _ c' => StF (v / 128, acc + 1) c') 2 B := by
        ram_symexec using hbBody [varintLenBody]
        · rw [‹c.data.regs r2 = _›]; exact fits_div (by assumption)
        · rw [‹c.data.regs r2 = _›, ‹c.data.regs r4 = _›]
      refine ⟨fun c _ ⟨⟨hr2, _, hr4, _, _, _⟩, _, _⟩ => by simp [condHolds, hr2, hr4]; omega,
        (v / 128, acc + 1), 2, execs varintLenBody, by dsimp only; omega, by dsimp only; omega,
        hBody4, ?_⟩
      intro c _ hc
      have hst := (hBody4.facts (c := goto c (o + 1)) (by simp) hc).2.1
      exact hBreg c _ (by rw [hst.2.1, hc.2.1]) (by rw [hst.2.2, hc.2.2]))
    (n, acc0)
  obtain ⟨⟨vEnd, accEnd⟩, hmeas0, g, hg⟩ := hw
  dsimp only at hmeas0
  have hvlt : vEnd < 128 := by
    by_contra hge
    have hl := leb128Len_ge vEnd (by omega)
    have hp := leb128Len_pos (vEnd / 128)
    omega
  have hlEnd : leb128Len vEnd = 1 := leb128Len_lt vEnd hvlt
  have hlnPos : 1 ≤ leb128Len n := leb128Len_pos n
  refine ⟨g, hg.mono'
    (fun c ⟨⟨hr2, hr3, hr4, hr5, hfv⟩, heq⟩ => by
      rcases Prod.mk.inj heq with ⟨rfl, rfl⟩
      exact ⟨⟨hr2, hr3, hr4, hr5, hfv, rfl⟩, rfl, rfl⟩)
    (fun c _ ⟨_, heq⟩ ⟨⟨hr2, hr3, hr4, hr5, _, hsum⟩, hm, _⟩ => by
      rcases Prod.mk.inj heq with ⟨rfl, rfl⟩
      exact ⟨by omega, by omega, hr4, hr5, hm⟩)
    le_rfl⟩

/-- One-byte LEB128 emitter body:
state registers: `r2 = remaining v`, `r3 = write ptr`, `r4 = 128`, `r5 = 1`, `r8 = remaining count`;
scratch `r6, r7`: computes `b = v % 128 + (1 - (1 - v / 128)) * 128`, stores `mem[r3] := b`,
advances `r2 := v / 128`, `r3 := r3 + 1`, `r8 := r8 - 1`. -/
@[expose] def varintEncBody : List (RAMInstr numRegs) :=
  [.bin .mod r6 r2 r4,
   .bin .div r2 r2 r4,
   .bin .sub r7 r5 r2,
   .bin .sub r7 r5 r7,
   .bin .mul r7 r7 r4,
   .bin .add r6 r6 r7,
   .store r3 r6,
   .bin .add r3 r3 r5,
   .bin .sub r8 r8 r5]

/-- Counted LEB128 varint encoder loop (`while r8 ≠ r9`, with `r9 = 0`). -/
@[expose] def varintEncLoopCode (o : Nat) : List (RAMInstr numRegs) :=
  forBlk (.eq r8 r9) varintEncBody o

/-- **Combinator 13 (`varintEncLoop_detBT4`)**: LEB128 varint byte-writer loop emitting all
`leb128Len n` encoded bytes into `mem[out .. out + leb128Len n)`, preserving memory outside. -/
theorem varintEncLoop_detBT4 (n out : Nat) (hb : BlockAt p o (varintEncLoopCode o))
    (hoN : o + 11 ≤ N) (hw : 8 ≤ w) (hfitOut : Fits w (out + leb128Len n))
    (hfitN : Fits w n) (B : RAMCfg numRegs → Nat)
    (hBgoto : ∀ c pc', B (goto c pc') = B c)
    (hBout : ∀ c, out + leb128Len n ≤ B c)
    (hBreg : ∀ c c', c'.data.regs regHp = c.data.regs regHp → B c' ≤ B c) :
    DetBT4Ex (spec := spec) w M p o (varintEncLoopCode o) N
      (fun c => c.data.regs r2 = n ∧ c.data.regs r3 = out ∧
        c.data.regs r4 = 128 ∧ c.data.regs r5 = 1 ∧
        c.data.regs r8 = leb128Len n ∧ c.data.regs r9 = 0)
      (fun c c' =>
        c'.data.regs r3 = out + leb128Len n ∧
        c'.data.regs r8 = 0 ∧
        (∀ j, j < leb128Len n → c'.data.mem (out + j) = leb128Byte n j) ∧
        (∀ a, a < out ∨ out + leb128Len n ≤ a → c'.data.mem a = c.data.mem a))
      (leb128Len n * 11 + 1) B := by
  let L := leb128Len n
  obtain ⟨-, hbBody, -⟩ := blockAt_whileBlk_parts hb
  refine DetBT4.detBT4_param_wit hb
    (by ram_smallp [varintEncLoopCode, varintEncBody])
    (by ram_qfree [varintEncLoopCode, varintEncBody])
    (fun c => c.data.mem) fun m0 _ => ?_
  let Inv : Nat → RAMCfg numRegs → Prop := fun k c =>
    let j := L - k
    k ≤ L ∧ c.data.regs r2 = n / 128 ^ j ∧ c.data.regs r3 = out + j ∧
    c.data.regs r4 = 128 ∧ c.data.regs r5 = 1 ∧ c.data.regs r8 = k ∧ c.data.regs r9 = 0 ∧
    (∀ t, t < j → c.data.mem (out + t) = leb128Byte n t) ∧
    (∀ a, a < out ∨ out + j ≤ a → c.data.mem a = m0 a)
  have hF := detBT4_for_ex (spec := spec) (w := w) (M := M) (p := p) (N := N) (tB := 9)
    (.eq r8 r9) Inv B hb (by ram_smallp [varintEncBody]) (by ram_qfree [varintEncBody])
    (by simp [varintEncBody]; omega) (fun _ _ _ h => h) hBgoto
    (fun c _ ⟨_, _, _, _, _, hr8, hr9, _, _⟩ => by simp [condHolds, hr8, hr9])
    (fun k c _ ⟨_, _, _, _, _, hr8, hr9, _, _⟩ => by simp [condHolds, hr8, hr9])
    (fun k => by
      have hBody4 : DetBT4 (spec := spec) w M p (o + 1) varintEncBody N (Inv (k + 1))
          (execs varintEncBody) (fun c c' => Inv k c' ∧ B c' ≤ B c) 9 B := by
        ram_symexec using hbBody [varintEncBody]
        · rw [‹c.data.regs r4 = _›, ‹c.data.regs r5 = _›]
          have hmod : c.data.regs r2 % 128 < 128 := Nat.mod_lt _ (by decide)
          have hind : 1 - (1 - c.data.regs r2 / 128) ≤ 1 := by omega
          exact fits_pow hw (by omega)
        · rw [‹c.data.regs r4 = _›, ‹c.data.regs r5 = _›]
          have hind : 1 - (1 - c.data.regs r2 / 128) ≤ 1 := by omega
          exact fits_pow hw (by omega)
        · rw [‹c.data.regs r5 = _›]
          exact fits_mono (fits_pow hw (by decide : 1 < 2 ^ 8)) (Nat.sub_le 1 _)
        · rw [‹c.data.regs r2 = _›]
          exact fits_div (fits_div hfitN)
        · rw [‹c.data.regs r2 = _›]
          exact fits_mod (fits_div hfitN)
        · have := hBout c; omega
        · have hj : L - k = (L - (k + 1)) + 1 := by omega
          rw [‹c.data.regs r2 = _›, ‹c.data.regs r4 = _›, hj, Nat.pow_succ, ← Nat.div_div_eq_div_mul]
        · intro t ht
          by_cases hteq : t = L - (k + 1)
          · subst hteq
            rw [‹c.data.regs r3 = _›, sym_ite_pos rfl, ‹c.data.regs r2 = _›,
              ‹c.data.regs r4 = _›, ‹c.data.regs r5 = _›]
            unfold leb128Byte
            have hdiv : n / 128 ^ (L - (k + 1)) / 128 = n / 128 ^ (L - (k + 1) + 1) := by
              rw [Nat.div_div_eq_div_mul, Nat.pow_succ]
            rw [hdiv]
            split <;> omega
          · rw [‹c.data.regs r3 = _›, sym_ite_neg (by omega)]
            exact ‹∀ t < L - (k + 1), c.data.mem (out + t) = leb128Byte n t› t (by omega)
        · intro a ha
          rw [‹c.data.regs r3 = _›, sym_ite_neg (by omega)]
          exact ‹∀ a, a < out ∨ out + (L - (k + 1)) ≤ a → c.data.mem a = m0 a› a (by omega)
        · exact hBreg c _ (by rw [hregs]; simp +decide [SymRegs.eval, SymRegs.get, SymExpr.eval])
      exact ⟨_, hBody4⟩) L
  refine hF.mono
    (fun c ⟨⟨hr2, hr3, hr4, hr5, hr8, hr9⟩, hm⟩ => by
      subst hm
      exact ⟨le_rfl, by simp [hr2], by simp [hr3], hr4, hr5, hr8, hr9,
        fun t ht => by omega, fun _ _ => rfl⟩)
    (fun c c' _ ⟨_, hm⟩ ⟨_, _, hr3, _, _, hr8, _, hbytes, hframe⟩ => by
      subst hm
      exact ⟨by simpa [L] using hr3, hr8, by simpa [L] using hbytes, by simpa [L] using hframe⟩)
    le_rfl (fun _ _ _ => le_rfl) le_rfl

/-- One-byte LEB128 decoder body:
registers: `r2 = read ptr`, `r3 = accumulator`, `r4 = bit shift`, `r5 = 128`, `r6 = 7`, `r7 = 1`,
`r8 = remaining byte count`; scratch `r10`. -/
@[expose] def varintDecBody : List (RAMInstr numRegs) :=
  [.load r10 r2,
   .bin .mod r10 r10 r5,
   .bin .shiftLeft r10 r10 r4,
   .bin .add r3 r3 r10,
   .bin .add r4 r4 r6,
   .bin .add r2 r2 r7,
   .bin .sub r8 r8 r7]

/-- Counted LEB128 varint decoder loop (`while r8 ≠ r9`, with `r9 = 0`). -/
@[expose] def varintDecLoopCode (o : Nat) : List (RAMInstr numRegs) :=
  forBlk (.eq r8 r9) varintDecBody o

/-- Helper: partial LEB128 reconstruction of the first `j` bytes equals `n % 128 ^ j`. -/
theorem leb128_prefix_step (n j : Nat) :
    n % 128 ^ j + ((leb128Byte n j) % 128) <<< (7 * j) = n % 128 ^ (j + 1) := by
  have h128 : (128 : Nat) = 2 ^ 7 := by decide
  have hpow : 2 ^ (7 * j) = 128 ^ j := by rw [Nat.pow_mul, ← h128]
  have hmod : leb128Byte n j % 128 = (n / 128 ^ j) % 128 := by
    unfold leb128Byte
    split
    · simp
    · simp
  rw [hmod, Nat.shiftLeft_eq, hpow, Nat.pow_succ]
  have hdiv := Nat.div_add_mod n (128 ^ j)
  have hdiv2 := Nat.div_add_mod (n / 128 ^ j) 128
  have hlt1 : n % 128 ^ j < 128 ^ j := Nat.mod_lt n (Nat.pow_pos (by omega))
  have hlt2 : (n / 128 ^ j) % 128 < 128 := Nat.mod_lt _ (by omega)
  have hdecomp : n = 128 ^ j * 128 * (n / 128 ^ j / 128) +
      (n % 128 ^ j + (n / 128 ^ j) % 128 * 128 ^ j) := by
    have : 128 ^ j * (128 * (n / 128 ^ j / 128) + (n / 128 ^ j) % 128) + n % 128 ^ j = n := by
      rw [hdiv2]; exact hdiv
    linarith
  have hrem : n % 128 ^ j + (n / 128 ^ j) % 128 * 128 ^ j < 128 ^ j * 128 := by
    have : ((n / 128 ^ j) % 128 + 1) * 128 ^ j ≤ 128 * 128 ^ j :=
      Nat.mul_le_mul_right _ (by omega)
    nlinarith
  conv_rhs => rw [hdecomp, Nat.mul_add_mod, Nat.mod_eq_of_lt hrem]

/-- Helper: `n < 128 ^ (leb128Len n)` for every `n : Nat`. -/
theorem lt_pow_leb128Len (n : Nat) : n < 128 ^ leb128Len n := by
  induction n using Nat.strongRecOn with
  | ind m ih =>
    by_cases hlt : m < 128
    · rw [leb128Len_lt m hlt]; simpa using hlt
    · have hge : 128 ≤ m := by omega
      rw [leb128Len_ge m hge, Nat.pow_add, Nat.pow_one]
      have hih := ih (m / 128) (by omega)
      omega

/-- **Combinator 14 (`varintDecLoop_detBT4`)**: LEB128 decoder loop reconstructing `r3 = n`
from `mem[ptr .. ptr + leb128Len n)` holding `leb128Byte n j`, preserving memory completely. -/
theorem varintDecLoop_detBT4 (n ptr : Nat) (hb : BlockAt p o (varintDecLoopCode o))
    (hoN : o + 9 ≤ N) (hfitPtr : Fits w (ptr + leb128Len n))
    (hfitN : Fits w n) (hfitShift : Fits w (7 * leb128Len n))
    (B : RAMCfg numRegs → Nat)
    (hBgoto : ∀ c pc', B (goto c pc') = B c)
    (hBptr : ∀ c, ptr + leb128Len n ≤ B c)
    (hBreg : ∀ c c', c'.data.mem = c.data.mem → c'.data.regs regHp = c.data.regs regHp →
      B c' ≤ B c) :
    DetBT4Ex (spec := spec) w M p o (varintDecLoopCode o) N
      (fun c => c.data.regs r2 = ptr ∧ c.data.regs r3 = 0 ∧ c.data.regs r4 = 0 ∧
        c.data.regs r5 = 128 ∧ c.data.regs r6 = 7 ∧ c.data.regs r7 = 1 ∧
        c.data.regs r8 = leb128Len n ∧ c.data.regs r9 = 0 ∧
        ∀ j, j < leb128Len n → c.data.mem (ptr + j) = leb128Byte n j)
      (fun c c' => c'.data.regs r3 = n ∧ c'.data.regs r2 = ptr + leb128Len n ∧
        c'.data.regs r8 = 0 ∧ c'.data.mem = c.data.mem)
      (leb128Len n * 9 + 1) B := by
  let L := leb128Len n
  obtain ⟨-, hbBody, -⟩ := blockAt_whileBlk_parts hb
  refine DetBT4.detBT4_param_wit hb
    (by ram_smallp [varintDecLoopCode, varintDecBody])
    (by ram_qfree [varintDecLoopCode, varintDecBody])
    (fun c => c.data.mem) fun m0 _ => ?_
  let Inv : Nat → RAMCfg numRegs → Prop := fun k c =>
    let j := L - k
    k ≤ L ∧ c.data.regs r2 = ptr + j ∧ c.data.regs r3 = n % 128 ^ j ∧
    c.data.regs r4 = 7 * j ∧ c.data.regs r5 = 128 ∧ c.data.regs r6 = 7 ∧
    c.data.regs r7 = 1 ∧ c.data.regs r8 = k ∧ c.data.regs r9 = 0 ∧
    c.data.mem = m0 ∧ ∀ t, t < L → m0 (ptr + t) = leb128Byte n t
  have hF := detBT4_for_ex (spec := spec) (w := w) (M := M) (p := p) (N := N) (tB := 7)
    (.eq r8 r9) Inv B hb (by ram_smallp [varintDecBody]) (by ram_qfree [varintDecBody])
    (by simp [varintDecBody]; omega) (fun _ _ _ h => h) hBgoto
    (fun c _ ⟨_, _, _, _, _, _, _, hr8, hr9, _, _⟩ => by simp [condHolds, hr8, hr9])
    (fun k c _ ⟨_, _, _, _, _, _, _, hr8, hr9, _, _⟩ => by simp [condHolds, hr8, hr9])
    (fun k => by
      have hBody4 : DetBT4 (spec := spec) w M p (o + 1) varintDecBody N (Inv (k + 1))
          (execs varintDecBody) (fun c c' => Inv k c' ∧ B c' ≤ B c) 7 B := by
        ram_symexec using hbBody [varintDecBody]
        · rw [‹c.data.regs r3 = _›, ‹c.data.regs r2 = _›, ‹c.data.mem = m0›,
            ‹∀ t < L, m0 (ptr + t) = leb128Byte n t› (L - (k + 1)) (by omega),
            ‹c.data.regs r5 = _›, ‹c.data.regs r4 = _›, leb128_prefix_step]
          exact fits_mono hfitN (Nat.mod_le _ _)
        · rw [‹c.data.regs r2 = _›, ‹c.data.mem = m0›,
            ‹∀ t < L, m0 (ptr + t) = leb128Byte n t› (L - (k + 1)) (by omega),
            ‹c.data.regs r5 = _›, ‹c.data.regs r4 = _›]
          have hstep := leb128_prefix_step n (L - (k + 1))
          have hle : n % 128 ^ (L - (k + 1) + 1) ≤ n := Nat.mod_le _ _
          exact fits_mono hfitN (by omega)
        · rw [‹c.data.regs r2 = _›, ‹c.data.mem = m0›,
            ‹∀ t < L, m0 (ptr + t) = leb128Byte n t› (L - (k + 1)) (by omega), ‹c.data.regs r5 = _›]
          have hstep := leb128_prefix_step n (L - (k + 1))
          have hle : n % 128 ^ (L - (k + 1) + 1) ≤ n := Nat.mod_le _ _
          have hsh : (leb128Byte n (L - (k + 1))) % 128 ≤
              ((leb128Byte n (L - (k + 1))) % 128) <<< (7 * (L - (k + 1))) := by
            rw [Nat.shiftLeft_eq]; exact Nat.le_mul_of_pos_right _ (Nat.two_pow_pos _)
          exact fits_mono hfitN (by omega)
        · have := hBptr c; omega
        · have hj : L - k = (L - (k + 1)) + 1 := by omega
          rw [‹c.data.regs r3 = _›, ‹c.data.regs r2 = _›, ‹c.data.mem = m0›,
            ‹∀ t < L, m0 (ptr + t) = leb128Byte n t› (L - (k + 1)) (by omega),
            ‹c.data.regs r5 = _›, ‹c.data.regs r4 = _›, hj, leb128_prefix_step]
        · exact hBreg c _ (by rw [hmem]; rfl)
            (by rw [hregs]; simp +decide [SymRegs.eval, SymRegs.get, SymExpr.eval])
      exact ⟨_, hBody4⟩) L
  refine hF.mono
    (fun c ⟨⟨hr2, hr3, hr4, hr5, hr6, hr7, hr8, hr9, hmem0⟩, hm⟩ => by
      subst hm
      exact ⟨le_rfl, by simp [hr2], by simp [hr3, Nat.mod_one], by simp [hr4],
        hr5, hr6, hr7, hr8, hr9, rfl, hmem0⟩)
    (fun c c' _ ⟨_, hm⟩ ⟨_, hr2, hr3, _, _, _, _, hr8, _, hm', _⟩ => by
      subst hm
      have hmodN : n % 128 ^ L = n := Nat.mod_eq_of_lt (lt_pow_leb128Len n)
      exact ⟨by simpa [L, hmodN] using hr3, by simpa [L] using hr2, hr8, hm'⟩)
    le_rfl (fun _ _ _ => le_rfl) le_rfl

end FixedAndVarint

/-! ## §4. Bounded Slice Copy, Zero-Fill, and Equality -/

section BoundedSlices

variable {ι : Type} {spec : OracleSpec ι}
  [BitCodec spec.Domain] [BitCodec (Σ q : spec.Domain, spec.Range q)]
  {w N : Nat} {M : RAMMacros} {p : RAMProgram numRegs} {o : Nat}

/-- Slice copy loop body: `mem[r3] := mem[r2]; r2 += r5; r3 += r5; r4 -= r5` (`r5 = 1`, scratch `r6`). -/
@[expose] def sliceCopyBody : List (RAMInstr numRegs) :=
  [.load r6 r2,
   .store r3 r6,
   .bin .add r2 r2 r5,
   .bin .add r3 r3 r5,
   .bin .sub r4 r4 r5]

/-- Counted slice-copy loop (`while r4 ≠ r7`, with `r7 = 0`). -/
@[expose] def sliceCopyLoopCode (o : Nat) : List (RAMInstr numRegs) :=
  forBlk (.eq r4 r7) sliceCopyBody o

/-- **Combinator 15 (`sliceCopyLoop_detBT4`)**: bounded word-slice copy
`mem[dst .. dst + len) := mem[src .. src + len)` for non-overlapping slices, with full frame. -/
theorem sliceCopyLoop_detBT4 (src dst len : Nat)
    (hdisj : dst + len ≤ src ∨ src + len ≤ dst)
    (hb : BlockAt p o (sliceCopyLoopCode o)) (hoN : o + 7 ≤ N)
    (hfitSrc : Fits w (src + len)) (hfitDst : Fits w (dst + len))
    (B : RAMCfg numRegs → Nat)
    (hBgoto : ∀ c pc', B (goto c pc') = B c)
    (hBsrc : ∀ c, src + len ≤ B c) (hBdst : ∀ c, dst + len ≤ B c)
    (hBreg : ∀ c c', c'.data.regs regHp = c.data.regs regHp → B c' ≤ B c) :
    DetBT4Ex (spec := spec) w M p o (sliceCopyLoopCode o) N
      (fun c => c.data.regs r2 = src ∧ c.data.regs r3 = dst ∧ c.data.regs r4 = len ∧
        c.data.regs r5 = 1 ∧ c.data.regs r7 = 0)
      (fun c c' =>
        c'.data.regs r2 = src + len ∧ c'.data.regs r3 = dst + len ∧ c'.data.regs r4 = 0 ∧
        (∀ j, j < len → c'.data.mem (dst + j) = c.data.mem (src + j)) ∧
        (∀ a, a < dst ∨ dst + len ≤ a → c'.data.mem a = c.data.mem a))
      (len * 7 + 1) B := by
  obtain ⟨-, hbBody, -⟩ := blockAt_whileBlk_parts hb
  refine DetBT4.detBT4_param_wit hb
    (by ram_smallp [sliceCopyLoopCode, sliceCopyBody])
    (by ram_qfree [sliceCopyLoopCode, sliceCopyBody])
    (fun c => c.data.mem) fun m0 _ => ?_
  let Inv : Nat → RAMCfg numRegs → Prop := fun k c =>
    let j := len - k
    k ≤ len ∧ c.data.regs r2 = src + j ∧ c.data.regs r3 = dst + j ∧
    c.data.regs r4 = k ∧ c.data.regs r5 = 1 ∧ c.data.regs r7 = 0 ∧
    (∀ t, t < j → c.data.mem (dst + t) = m0 (src + t)) ∧
    (∀ a, a < dst ∨ dst + j ≤ a → c.data.mem a = m0 a)
  have hF := detBT4_for_ex (spec := spec) (w := w) (M := M) (p := p) (N := N) (tB := 5)
    (.eq r4 r7) Inv B hb (by ram_smallp [sliceCopyBody]) (by ram_qfree [sliceCopyBody])
    (by simp [sliceCopyBody]; omega) (fun _ _ _ h => h) hBgoto
    (fun c _ ⟨_, _, _, hr4, _, hr7, _, _⟩ => by simp [condHolds, hr4, hr7])
    (fun k c _ ⟨_, _, _, hr4, _, hr7, _, _⟩ => by simp [condHolds, hr4, hr7])
    (fun k => by
      have hBody4 : DetBT4 (spec := spec) w M p (o + 1) sliceCopyBody N (Inv (k + 1))
          (execs sliceCopyBody) (fun c c' => Inv k c' ∧ B c' ≤ B c) 5 B := by
        ram_symexec using hbBody [sliceCopyBody]
        · have := hBdst c; omega
        · have := hBsrc c; omega
        · intro t ht
          by_cases hteq : t = len - (k + 1)
          · subst hteq
            rw [‹c.data.regs r3 = _›, sym_ite_pos rfl, ‹c.data.regs r2 = _›]
            exact ‹∀ a, a < dst ∨ dst + (len - (k + 1)) ≤ a → c.data.mem a = m0 a›
              (src + (len - (k + 1))) (by omega)
          · rw [‹c.data.regs r3 = _›, sym_ite_neg (by omega)]
            exact ‹∀ t < len - (k + 1), c.data.mem (dst + t) = m0 (src + t)› t (by omega)
        · intro a ha
          rw [‹c.data.regs r3 = _›, sym_ite_neg (by omega)]
          exact ‹∀ a, a < dst ∨ dst + (len - (k + 1)) ≤ a → c.data.mem a = m0 a› a (by omega)
        · exact hBreg c _ (by rw [hregs]; simp +decide [SymRegs.eval, SymRegs.get, SymExpr.eval])
      exact ⟨_, hBody4⟩) len
  refine hF.mono
    (fun c ⟨⟨hr2, hr3, hr4, hr5, hr7⟩, hm⟩ => by
      subst hm
      exact ⟨le_rfl, by simp [hr2], by simp [hr3], hr4, hr5, hr7,
        fun t ht => by omega, fun _ _ => rfl⟩)
    (fun c c' _ ⟨_, hm⟩ ⟨_, hr2, hr3, hr4, _, _, hcp, hfr⟩ => by
      subst hm
      exact ⟨by simpa using hr2, by simpa using hr3, hr4,
        by simpa using hcp, by simpa using hfr⟩)
    le_rfl (fun _ _ _ => le_rfl) le_rfl

/-- Bounded zero-fill body: `mem[r2] := r6` (`r6 = 0`), `r2 += r4` (`r4 = 1`), `r3 -= r4`. -/
@[expose] def sliceZeroBody : List (RAMInstr numRegs) :=
  [.store r2 r6,
   .bin .add r2 r2 r4,
   .bin .sub r3 r3 r4]

/-- Counted slice zero-fill loop (`while r3 ≠ r6`, with `r6 = 0`). -/
@[expose] def sliceZeroLoopCode (o : Nat) : List (RAMInstr numRegs) :=
  forBlk (.eq r3 r6) sliceZeroBody o

/-- **Combinator 16 (`sliceZeroLoop_detBT4`)**: bounded zero-fill of `mem[dst .. dst + len)`,
preserving all memory outside `[dst, dst + len)`. -/
theorem sliceZeroLoop_detBT4 (dst len : Nat) (hb : BlockAt p o (sliceZeroLoopCode o))
    (hoN : o + 5 ≤ N) (hfitDst : Fits w (dst + len)) (B : RAMCfg numRegs → Nat)
    (hBgoto : ∀ c pc', B (goto c pc') = B c)
    (hBdst : ∀ c, dst + len ≤ B c)
    (hBreg : ∀ c c', c'.data.regs regHp = c.data.regs regHp → B c' ≤ B c) :
    DetBT4Ex (spec := spec) w M p o (sliceZeroLoopCode o) N
      (fun c => c.data.regs r2 = dst ∧ c.data.regs r3 = len ∧
        c.data.regs r4 = 1 ∧ c.data.regs r6 = 0)
      (fun c c' =>
        c'.data.regs r2 = dst + len ∧ c'.data.regs r3 = 0 ∧
        (∀ j, j < len → c'.data.mem (dst + j) = 0) ∧
        (∀ a, a < dst ∨ dst + len ≤ a → c'.data.mem a = c.data.mem a))
      (len * 5 + 1) B := by
  obtain ⟨-, hbBody, -⟩ := blockAt_whileBlk_parts hb
  refine DetBT4.detBT4_param_wit hb
    (by ram_smallp [sliceZeroLoopCode, sliceZeroBody])
    (by ram_qfree [sliceZeroLoopCode, sliceZeroBody])
    (fun c => c.data.mem) fun m0 _ => ?_
  let Inv : Nat → RAMCfg numRegs → Prop := fun k c =>
    let j := len - k
    k ≤ len ∧ c.data.regs r2 = dst + j ∧ c.data.regs r3 = k ∧
    c.data.regs r4 = 1 ∧ c.data.regs r6 = 0 ∧
    (∀ t, t < j → c.data.mem (dst + t) = 0) ∧
    (∀ a, a < dst ∨ dst + j ≤ a → c.data.mem a = m0 a)
  have hF := detBT4_for_ex (spec := spec) (w := w) (M := M) (p := p) (N := N) (tB := 3)
    (.eq r3 r6) Inv B hb (by ram_smallp [sliceZeroBody]) (by ram_qfree [sliceZeroBody])
    (by simp [sliceZeroBody]; omega) (fun _ _ _ h => h) hBgoto
    (fun c _ ⟨_, _, hr3, _, hr6, _, _⟩ => by simp [condHolds, hr3, hr6])
    (fun k c _ ⟨_, _, hr3, _, hr6, _, _⟩ => by simp [condHolds, hr3, hr6])
    (fun k => by
      have hBody4 : DetBT4 (spec := spec) w M p (o + 1) sliceZeroBody N (Inv (k + 1))
          (execs sliceZeroBody) (fun c c' => Inv k c' ∧ B c' ≤ B c) 3 B := by
        ram_symexec using hbBody [sliceZeroBody]
        · have := hBdst c; omega
        · intro t ht
          by_cases hteq : t = len - (k + 1)
          · subst hteq; rw [‹c.data.regs r2 = _›, sym_ite_pos rfl, ‹c.data.regs r6 = _›]
          · rw [‹c.data.regs r2 = _›, sym_ite_neg (by omega)]
            exact ‹∀ t < len - (k + 1), c.data.mem (dst + t) = 0› t (by omega)
        · intro a ha
          rw [‹c.data.regs r2 = _›, sym_ite_neg (by omega)]
          exact ‹∀ a, a < dst ∨ dst + (len - (k + 1)) ≤ a → c.data.mem a = m0 a› a (by omega)
        · exact hBreg c _ (by rw [hregs]; simp +decide [SymRegs.eval, SymRegs.get, SymExpr.eval])
      exact ⟨_, hBody4⟩) len
  refine hF.mono
    (fun c ⟨⟨hr2, hr3, hr4, hr6⟩, hm⟩ => by
      subst hm
      exact ⟨le_rfl, by simp [hr2], hr3, hr4, hr6, fun t ht => by omega, fun _ _ => rfl⟩)
    (fun c c' _ ⟨_, hm⟩ ⟨_, hr2, hr3, _, _, hz, hfr⟩ => by
      subst hm
      exact ⟨by simpa using hr2, hr3, by simpa using hz, by simpa using hfr⟩)
    le_rfl (fun _ _ _ => le_rfl) le_rfl

/-- Slice equality loop body (branching via `iteBlk`):
loads `r8 := mem[r2]`, `r9 := mem[r3]`; if `r8 ≠ r9` sets `r6 := 0`; advances `r2, r3` and
decrements `r4`. -/
@[expose] def sliceEqLoadStep : List (RAMInstr numRegs) :=
  [.load r8 r2, .load r9 r3]

@[expose] def sliceEqAdvStep : List (RAMInstr numRegs) :=
  [.bin .add r2 r2 r5, .bin .add r3 r3 r5, .bin .sub r4 r4 r5]

@[expose] def sliceEqBody (o : Nat) : List (RAMInstr numRegs) :=
  sliceEqLoadStep ++ iteBlk (.eq r8 r9) [.const r6 0] [] (o + 2) ++ sliceEqAdvStep

/-- Counted slice equality loop (`while r4 ≠ r7`, with `r7 = 0`, initial `r6 = 1`). -/
@[expose] def sliceEqLoopCode (o : Nat) : List (RAMInstr numRegs) :=
  forBlk (.eq r4 r7) (sliceEqBody (o + 1)) o

/-- **Combinator 17 (`sliceEqLoop_detBT4`)**: bounded word-slice equality check (`r6 = 1` iff
`∀ j < len, mem (a + j) = mem (b + j)` else `0`), built via `detBT4_for_ex` + `detBT4_seq` +
`symExecIte_detBT4` + `ram_symexec`. -/
theorem sliceEqLoop_detBT4 (a b len : Nat) (hb : BlockAt p o (sliceEqLoopCode o))
    (hoN : o + 10 ≤ N) (hfitA : Fits w (a + len)) (hfitB : Fits w (b + len))
    (B : RAMCfg numRegs → Nat)
    (hBgoto : ∀ c pc', B (goto c pc') = B c)
    (hBa : ∀ c, a + len ≤ B c) (hBb : ∀ c, b + len ≤ B c)
    (hBreg : ∀ c c', c'.data.mem = c.data.mem → c'.data.regs regHp = c.data.regs regHp →
      B c' ≤ B c) :
    DetBT4Ex (spec := spec) w M p o (sliceEqLoopCode o) N
      (fun c => c.data.regs r2 = a ∧ c.data.regs r3 = b ∧ c.data.regs r4 = len ∧
        c.data.regs r5 = 1 ∧ c.data.regs r6 = 1 ∧ c.data.regs r7 = 0)
      (fun c c' =>
        c'.data.regs r4 = 0 ∧
        (c'.data.regs r6 = 1 ↔ ∀ j, j < len → c.data.mem (a + j) = c.data.mem (b + j)) ∧
        c'.data.regs r6 ≤ 1 ∧ c'.data.mem = c.data.mem)
      (len * 10 + 1) B := by
  refine DetBT4.detBT4_param_wit hb
    (by ram_smallp [sliceEqLoopCode, sliceEqBody, sliceEqLoadStep, sliceEqAdvStep])
    (by ram_qfree [sliceEqLoopCode, sliceEqBody, sliceEqLoadStep, sliceEqAdvStep])
    (fun c => (c.data.mem, c.data.regs regHp)) fun ⟨m0, hp0⟩ _ => ?_
  let Inv : Nat → RAMCfg numRegs → Prop := fun k c =>
    let j := len - k
    k ≤ len ∧ c.data.regs r2 = a + j ∧ c.data.regs r3 = b + j ∧
    c.data.regs r4 = k ∧ c.data.regs r5 = 1 ∧ c.data.regs r7 = 0 ∧
    c.data.regs r6 ≤ 1 ∧
    (c.data.regs r6 = 1 ↔ ∀ t, t < j → m0 (a + t) = m0 (b + t)) ∧
    c.data.mem = m0 ∧ c.data.regs regHp = hp0
  obtain ⟨-, hbBody, -⟩ := blockAt_whileBlk_parts hb
  obtain ⟨hb12, hbAdv⟩ := blockAt_split hbBody (oB := o + 6) (by simp [sliceEqLoadStep])
  obtain ⟨hbLoad, hbIte⟩ := blockAt_split hb12 (oB := o + 3)
    (by simp [sliceEqLoadStep])
  have hF := detBT4_for_ex (spec := spec) (w := w) (M := M) (p := p) (N := N) (tB := 8)
    (.eq r4 r7) Inv B hb
    (by ram_smallp [sliceEqBody, sliceEqLoadStep, sliceEqAdvStep])
    (by ram_qfree [sliceEqBody, sliceEqLoadStep, sliceEqAdvStep])
    (by simp [sliceEqBody, sliceEqLoadStep, sliceEqAdvStep]; omega)
    (fun _ _ _ h => h) hBgoto
    (fun c _ ⟨_, _, _, hr4, _, hr7, _, _, _, _⟩ => by simp [condHolds, hr4, hr7])
    (fun k c _ ⟨_, _, _, hr4, _, hr7, _, _, _, _⟩ => by simp [condHolds, hr4, hr7])
    (fun k => by
      have hLoad4 : DetBT4 (spec := spec) w M p (o + 1) sliceEqLoadStep N (Inv (k + 1))
          (execs sliceEqLoadStep)
          (fun _ c1 => Inv (k + 1) c1 ∧
            c1.data.regs r8 = m0 (a + (len - (k + 1))) ∧
            c1.data.regs r9 = m0 (b + (len - (k + 1)))) 2 B := by
        ram_symexec using hbLoad [sliceEqLoadStep]
        · have := hBb c; omega
        · have := hBa c; omega
        · rw [‹c.data.regs r2 = _›, ‹c.data.mem = m0›]
        · rw [‹c.data.regs r3 = _›, ‹c.data.mem = m0›]
      have hrunE : symExecStraight [.const r6 0] (SymState.init numRegs) =
          some { regs := [(r6, .const 0)], mem := .init, safeObls := [.const 0],
                 touchObls := [], steps := 1 } := rfl
      have hrunT : symExecStraight ([] : List (RAMInstr numRegs)) (SymState.init numRegs) =
          some (SymState.init numRegs) := rfl
      have hIte4 := symExecIte_detBT4 (spec := spec) (w := w) (M := M) (p := p) (N := N)
        (.eq r8 r9) [.const r6 0] [] hbIte hrunE hrunT (by ram_smallp) (by ram_smallp)
        (by simp; omega) hBgoto
        (Pre := fun c1 => Inv (k + 1) c1 ∧
          c1.data.regs r8 = m0 (a + (len - (k + 1))) ∧
          c1.data.regs r9 = m0 (b + (len - (k + 1))))
        (B := B)
        (Q := fun _ c2 =>
          k + 1 ≤ len ∧ c2.data.regs r2 = a + (len - (k + 1)) ∧
          c2.data.regs r3 = b + (len - (k + 1)) ∧ c2.data.regs r4 = k + 1 ∧
          c2.data.regs r5 = 1 ∧ c2.data.regs r7 = 0 ∧ c2.data.regs r6 ≤ 1 ∧
          (c2.data.regs r6 = 1 ↔ ∀ t, t < len - k → m0 (a + t) = m0 (b + t)) ∧
          c2.data.mem = m0 ∧ c2.data.regs regHp = hp0)
        (fun _ _ _ _ => by simp [SafeAllObls, SymExpr.eval, fits_zero])
        (fun _ _ _ _ => trivial)
        (fun _ _ _ _ => trivial)
        (fun _ _ _ _ => trivial)
        (fun c1 _ ⟨⟨hk, hr2, hr3, hr4, hr5, hr7, hr6le, hr6iff, hm, hhp⟩, hr8, hr9⟩
            hcond hregs hmem => by
          have hne : m0 (a + (len - (k + 1))) ≠ m0 (b + (len - (k + 1))) := by
            simpa [condHolds, hr8, hr9] using hcond
          have hgd : ∀ (x : RAMCfg numRegs) (n : Nat), (goto x n).data = x.data := fun _ _ => rfl
          simp +decide only [hgd, hregs, hmem, SymRegs.eval, SymRegs.get, SymMem.eval,
            SymExpr.eval, ite_true, ite_false, hr2, hr3, hr4, hr5, hr7, hm, hhp, hk,
            true_and, and_true]
          exact ⟨False.elim, fun hall => absurd (hall (len - (k + 1)) (by omega)) hne⟩)
        (fun c1 _ ⟨⟨hk, hr2, hr3, hr4, hr5, hr7, hr6le, hr6iff, hm, hhp⟩, hr8, hr9⟩
            hcond hregs hmem => by
          have heq : m0 (a + (len - (k + 1))) = m0 (b + (len - (k + 1))) := by
            simpa [condHolds, hr8, hr9] using hcond
          simp +decide only [hregs, hmem, SymState.init, SymRegs.eval, SymRegs.get,
            SymMem.eval, SymExpr.eval, hr2, hr3, hr4, hr5, hr7, hm, hhp, hk, hr6le,
            true_and, and_true]
          rw [hr6iff]
          constructor
          · intro hall t ht
            by_cases hteq : t = len - (k + 1)
            · subst hteq; exact heq
            · exact hall t (by omega)
          · intro hall t ht; exact hall t (by omega))
      have hAdv4 : DetBT4 (spec := spec) w M p (o + 6) sliceEqAdvStep N
          (fun c2 =>
            k + 1 ≤ len ∧ c2.data.regs r2 = a + (len - (k + 1)) ∧
            c2.data.regs r3 = b + (len - (k + 1)) ∧ c2.data.regs r4 = k + 1 ∧
            c2.data.regs r5 = 1 ∧ c2.data.regs r7 = 0 ∧ c2.data.regs r6 ≤ 1 ∧
            (c2.data.regs r6 = 1 ↔ ∀ t, t < len - k → m0 (a + t) = m0 (b + t)) ∧
            c2.data.mem = m0 ∧ c2.data.regs regHp = hp0)
          (execs sliceEqAdvStep) (fun _ c3 => Inv k c3) 3 B := by
        ram_symexec using hbAdv [sliceEqAdvStep]
      have h12 := detBT4_seq hLoad4 (by simpa [sliceEqLoadStep] using hIte4)
        (fun _ _ _ h => h) (fun _ _ _ => le_rfl)
        (fun c _ hc ⟨⟨_, _, _, _, _, _, _, _, hm, hhp⟩, _, _⟩ =>
          hBreg c _ (by rw [hm, hc.2.2.2.2.2.2.2.2.1]) (by rw [hhp, hc.2.2.2.2.2.2.2.2.2]))
      have hAll := detBT4_seq h12 (by simpa [sliceEqLoadStep, iteBlk] using hAdv4)
        (fun _ _ _ h => h.2) (fun _ _ _ => le_rfl)
        (fun c _ hc ⟨_, ⟨_, _, _, _, _, _, _, _, hm, hhp⟩⟩ =>
          hBreg c _ (by rw [hm, hc.2.2.2.2.2.2.2.2.1]) (by rw [hhp, hc.2.2.2.2.2.2.2.2.2]))
      refine ⟨_, (hAll.eq_blk (by simp [sliceEqBody])).mono' (fun _ h => h)
        (fun c _ hc ⟨_, hInvk⟩ => ⟨hInvk,
          hBreg c _ (by rw [hInvk.2.2.2.2.2.2.2.2.1, hc.2.2.2.2.2.2.2.2.1])
            (by rw [hInvk.2.2.2.2.2.2.2.2.2, hc.2.2.2.2.2.2.2.2.2])⟩) (by omega)⟩) len
  refine hF.mono
    (fun c ⟨⟨hr2, hr3, hr4, hr5, hr6, hr7⟩, heq⟩ => by
      rcases Prod.mk.inj heq with ⟨rfl, rfl⟩
      exact ⟨le_rfl, by simp [hr2], by simp [hr3], hr4, hr5, hr7, by omega,
        by simp [hr6], rfl, rfl⟩)
    (fun c c' _ ⟨_, heq⟩ ⟨_, _, _, hr4, _, _, hr6le, hr6iff, hm, _⟩ => by
      rcases Prod.mk.inj heq with ⟨rfl, rfl⟩
      exact ⟨hr4, by simpa using hr6iff, hr6le, hm⟩)
    le_rfl (fun _ _ _ => le_rfl) le_rfl

end BoundedSlices

/-! ## §5. Direct End-to-End Smoke Tests (`ram_symexec_simp`, Branching, Bounded Loops, Projections) -/

section SmokeTests

variable {ι : Type} {spec : OracleSpec ι}
  [BitCodec spec.Domain] [BitCodec (Σ q : spec.Domain, spec.Range q)]
  {w N : Nat} {M : RAMMacros} {p : RAMProgram numRegs} {o : Nat}

/-- Straight-line 7-instruction store-load forwarding + disjoint-store bypass smoke block:
writes `mem[r2] := r4`, `mem[r2 + 1] := r5`, then reloads `r6 := mem[r2]` (bypassing the
disjoint write to `r2 + 1` and forwarding `r4` directly via `SymMem.read` + `addrDisjoint`!)
and `r7 := mem[r2 + 1]`, storing their sum in `r8 := r6 + r7`. -/
@[expose] def smokeForwardCode : List (RAMInstr numRegs) :=
  [.store r2 r4,
   .const r3 1,
   .bin .add r3 r2 r3,
   .store r3 r5,
   .load r6 r2,
   .load r7 r3,
   .bin .add r8 r6 r7]

/-- **Smoke 1 (`smoke_storeLoad_forwarding_detBT4`)**: proves `ram_symexec_simp` eliminates BOTH
loads symbolically via store-load forwarding and `addrDisjoint` store bypass, yielding
`r6 = r4`, `r7 = r5`, `r8 = r4 + r5`, exact touched bound `r2 + 1 < B c`, and `AgreeOn 0 r2`
plus preservation above `r2 + 1` in ONE `ram_symexec_simp` call. -/
theorem smoke_storeLoad_forwarding_detBT4 (hb : BlockAt p o smokeForwardCode)
    (h1N : 1 ≤ N) (hw : 1 ≤ w) (B : RAMCfg numRegs → Nat) :
    DetBT4 (spec := spec) w M p o smokeForwardCode N
      (fun c => Fits w (c.data.regs r2 + 1) ∧ Fits w (c.data.regs r4 + c.data.regs r5) ∧
        c.data.regs r2 + 1 < B c)
      (execs smokeForwardCode)
      (fun c c' =>
        c'.data.regs r6 = c.data.regs r4 ∧
        c'.data.regs r7 = c.data.regs r5 ∧
        c'.data.regs r8 = c.data.regs r4 + c.data.regs r5 ∧
        AgreeOn 0 (c.data.regs r2) c.data.mem c'.data.mem ∧
        ∀ a, c.data.regs r2 + 2 ≤ a → c'.data.mem a = c.data.mem a)
      7 B := by
  ram_symexec_simp using hb [smokeForwardCode]

/-- **Smoke 2 (`smoke_branching_tagDispatch_detBT4`)**: end-to-end branching smoke test combining
`tagDispatch_detBT4` with two `ram_symexec` straight-line branch handlers (`r6 := mem[r2 + 1] + 10`
when tag = 1 vs `r6 := mem[r2 + 1] + 20` otherwise). -/
@[expose] def smokeBranchThen : List (RAMInstr numRegs) :=
  [.const r6 1, .bin .add r6 r2 r6, .load r6 r6, .const r7 10, .bin .add r6 r6 r7]

@[expose] def smokeBranchElse : List (RAMInstr numRegs) :=
  [.const r6 1, .bin .add r6 r2 r6, .load r6 r6, .const r7 20, .bin .add r6 r6 r7]

@[expose] def smokeTagDispatchCode (o : Nat) : List (RAMInstr numRegs) :=
  tagDispatchCode 1 smokeBranchElse smokeBranchThen o

theorem smoke_branching_tagDispatch_detBT4 (hb : BlockAt p o (smokeTagDispatchCode o))
    (hw : 8 ≤ w) (h20N : 20 ≤ N) (hoN : o + 14 ≤ N) (B : RAMCfg numRegs → Nat)
    (hBinv : ∀ c c', c'.data.mem = c.data.mem → c'.data.regs regHp = c.data.regs regHp →
      B c' = B c) :
    DetBT4Ex (spec := spec) w M p o (smokeTagDispatchCode o) N
      (fun c => Fits w (c.data.regs r2 + 1) ∧
        Fits w (c.data.mem (c.data.regs r2 + 1) + 20) ∧
        c.data.regs r2 + 1 < B c)
      (fun c c' =>
        c'.data.regs r6 =
          c.data.mem (c.data.regs r2 + 1) + (if c.data.mem (c.data.regs r2) = 1 then 10 else 20) ∧
        c'.data.mem = c.data.mem)
      10 B := by
  have hfit1 : Fits w 1 := fits_pow hw (by decide : 1 < 2 ^ 8)
  have hfit10 : Fits w 10 := fits_pow hw (by decide : 10 < 2 ^ 8)
  have hfit20 : Fits w 20 := fits_pow hw (by decide : 20 < 2 ^ 8)
  obtain ⟨_, hbIte⟩ := blockAt_split hb (oB := o + 2) (by simp [tagLoadCode])
  obtain ⟨_, hbElse, _, hbThen⟩ := blockAt_iteBlk_parts hbIte
  have hE : DetBT4 (spec := spec) w M p (o + 3) smokeBranchElse N
      (fun c => Fits w (c.data.regs r2 + 1) ∧ Fits w (c.data.mem (c.data.regs r2 + 1) + 20) ∧
        c.data.regs r2 + 1 < B c)
      (execs smokeBranchElse)
      (fun c c' => c'.data.regs r6 = c.data.mem (c.data.regs r2 + 1) + 20 ∧
        c'.data.mem = c.data.mem)
      5 B := by
    ram_symexec using hbElse [smokeBranchElse]
  have hT : DetBT4 (spec := spec) w M p (o + 2 + smokeBranchElse.length + 2) smokeBranchThen N
      (fun c => Fits w (c.data.regs r2 + 1) ∧ Fits w (c.data.mem (c.data.regs r2 + 1) + 20) ∧
        c.data.regs r2 + 1 < B c)
      (execs smokeBranchThen)
      (fun c c' => c'.data.regs r6 = c.data.mem (c.data.regs r2 + 1) + 10 ∧
        c'.data.mem = c.data.mem)
      5 B := by
    ram_symexec using hbThen [smokeBranchThen]
  have hPreEq : ∀ (c : RAMCfg numRegs),
      (execs (tagLoadCode 1) c).data.regs r2 = c.data.regs r2 ∧
      (execs (tagLoadCode 1) c).data.regs regHp = c.data.regs regHp ∧
      (execs (tagLoadCode 1) c).data.mem = c.data.mem ∧
      (execs (tagLoadCode 1) c).data.regs r4 = c.data.mem (c.data.regs r2) ∧
      (execs (tagLoadCode 1) c).data.regs r5 = 1 := by
    intro c
    have hrun : symExecStraight (tagLoadCode 1) (SymState.init numRegs) =
        some { regs := [(r4, .load .init (.initReg r2)), (r5, .const 1)],
               mem := .init, safeObls := [.const 1], touchObls := [.initReg r2], steps := 2 } := rfl
    have hsem := (Computational.Proofs.WordRAM.Compile.RamSymExec.SymExec.symExecStraight_init_sound
      hrun).2.2.2 c
    simp +decide only [hsem.1, hsem.2.1, SymRegs.eval, SymRegs.get, SymMem.eval, SymExpr.eval,
      ite_true, ite_false, and_self]
  have hDisp := tagDispatch_detBT4 (spec := spec) (w := w) (M := M) (p := p) (N := N)
    (Pre := fun c => Fits w (c.data.regs r2 + 1) ∧
      Fits w (c.data.mem (c.data.regs r2 + 1) + 20) ∧ c.data.regs r2 + 1 < B c)
    (B := B)
    1 hb (by omega) hfit1
    (by simp [smokeBranchElse, smokeBranchThen]; omega)
    (fun c hc => by omega) hE hT
    (fun c _ hc _ => by
      obtain ⟨hr2, hhp, hmem, _, _⟩ := hPreEq c
      have hBeq := hBinv c (goto (execs (tagLoadCode 1) c) (o + 2 + smokeBranchElse.length + 2))
        hmem hhp
      exact ⟨by simpa [goto, hr2] using hc.1, by simpa [goto, hr2, hmem] using hc.2.1,
        by rw [hBeq]; simpa [goto, hr2] using hc.2.2⟩)
    (fun c _ hc _ => by
      obtain ⟨hr2, hhp, hmem, _, _⟩ := hPreEq c
      have hBeq := hBinv c (goto (execs (tagLoadCode 1) c) (o + 3)) hmem hhp
      exact ⟨by simpa [goto, hr2] using hc.1, by simpa [goto, hr2, hmem] using hc.2.1,
        by rw [hBeq]; simpa [goto, hr2] using hc.2.2⟩)
    (fun c _ _ _ => by
      obtain ⟨_, hhp, hmem, _, _⟩ := hPreEq c
      exact le_of_eq (hBinv c (goto (execs (tagLoadCode 1) c) (o + 2 + smokeBranchElse.length + 2))
        hmem hhp))
    (fun c _ _ _ => by
      obtain ⟨_, hhp, hmem, _, _⟩ := hPreEq c
      exact le_of_eq (hBinv c (goto (execs (tagLoadCode 1) c) (o + 3)) hmem hhp))
  refine ⟨_, hDisp.mono' (fun _ h => h) (fun c _ _ hq => ?_) (by decide)⟩
  obtain ⟨hr2, _, hmem, hr4, hr5⟩ := hPreEq c
  by_cases htag : c.data.mem (c.data.regs r2) = 1
  · simp only [htag, ite_true] at hq ⊢
    exact ⟨by simpa [goto, hr2, hmem] using hq.1, by simpa [goto, hmem] using hq.2⟩
  · simp only [htag, ite_false] at hq ⊢
    have hEeq : (iteG (o + 2) smokeBranchElse.length smokeBranchThen.length (.eq r4 r5)
        (execs smokeBranchElse) (execs smokeBranchThen) (execs (tagLoadCode 1) c)).data =
        (execs smokeBranchElse (goto (execs (tagLoadCode 1) c) (o + 3))).data := by
      have hcond : condHolds (execs (tagLoadCode 1) c) (.eq r4 r5) = false := by
        simp [condHolds, hr4, hr5, htag]
      simp [iteG, hcond, goto]
    exact ⟨by simpa [hEeq, goto, hr2, hmem] using hq.1, by simpa [hEeq, goto, hmem] using hq.2⟩

/-- **Smoke 3 (`smoke_boundedLoop_unrolled_detBT4`)**: end-to-end 3-iteration bounded accumulator
loop proved directly by reflective unrolling (`symExecPrologueBoundedLoop_detBT4`) — zero manual
loop invariant! Computes `r3 := r3 + 3 * r4` and `r2 := 0` from prologue `r2 = 3`. -/
@[expose] def smokeUnrollPrologue : List (RAMInstr numRegs) :=
  [.const r2 3, .const r5 1, .const r6 0]

@[expose] def smokeUnrollBody : List (RAMInstr numRegs) :=
  [.bin .add r3 r3 r4, .bin .sub r2 r2 r5]

@[expose] def smokeUnrollCode (o : Nat) : List (RAMInstr numRegs) :=
  smokeUnrollPrologue ++ whileBlk (.eq r2 r6) smokeUnrollBody (o + 3)

theorem smoke_boundedLoop_unrolled_detBT4 (hb : BlockAt p o (smokeUnrollCode o))
    (hw : 4 ≤ w) (h3N : 3 ≤ N) (hoN : o + 7 ≤ N) (B : RAMCfg numRegs → Nat) :
    DetBT4Ex (spec := spec) w M p o (smokeUnrollCode o) N
      (fun c => Fits w (c.data.regs r3 + 3 * c.data.regs r4))
      (fun c c' =>
        c'.data.regs r2 = 0 ∧
        c'.data.regs r3 = c.data.regs r3 + 3 * c.data.regs r4 ∧
        c'.data.mem = c.data.mem)
      16 B := by
  let stMid : SymState numRegs :=
    { regs := [(r2, .const 3), (r5, .const 1), (r6, .const 0)],
      mem := .init, safeObls := [.const 0, .const 1, .const 3],
      touchObls := [], steps := 3 }
  let stEnd : SymState numRegs :=
    { regs := [(r2, .const 0), (r5, .const 1), (r6, .const 0),
               (r3, .bin .add (.bin .add (.bin .add (.initReg r3) (.initReg r4))
                 (.initReg r4)) (.initReg r4))],
      mem := .init,
      safeObls := [.const 0,
                   .bin .add (.bin .add (.bin .add (.initReg r3) (.initReg r4))
                     (.initReg r4)) (.initReg r4),
                   .const 1,
                   .bin .add (.bin .add (.initReg r3) (.initReg r4)) (.initReg r4),
                   .const 2,
                   .bin .add (.initReg r3) (.initReg r4),
                   .const 0, .const 1, .const 3],
      touchObls := [], steps := 9 }
  have hProRun : symExecStraight smokeUnrollPrologue (SymState.init numRegs) = some stMid := rfl
  have hLoopRun : symExecBoundedLoop 4 (.eq r2 r6) smokeUnrollBody stMid = some (3, stEnd) := rfl
  have hLoop := symExecPrologueBoundedLoop_detBT4 (spec := spec) (w := w) (M := M) (p := p)
    (N := N) 4 smokeUnrollPrologue (.eq r2 r6) smokeUnrollBody hb hProRun hLoopRun
    (by ram_smallp [smokeUnrollPrologue]) (by ram_smallp [smokeUnrollBody]) rfl
    (by simp [smokeUnrollPrologue, smokeUnrollBody]; omega)
    (Pre := fun c => Fits w (c.data.regs r3 + 3 * c.data.regs r4))
    (Q := fun c c' => c'.data.regs r2 = 0 ∧
      c'.data.regs r3 = c.data.regs r3 + 3 * c.data.regs r4 ∧ c'.data.mem = c.data.mem)
    (B := B)
    (fun c hfit => by
      simp only [stEnd, SafeAllObls, SymExpr.eval, RAMBinOp.eval, and_true]
      exact ⟨fits_zero, fits_mono hfit (by omega), fits_pow hw (by decide : 1 < 2 ^ 4),
        fits_mono hfit (by omega), fits_pow hw (by decide : 2 < 2 ^ 4),
        fits_mono hfit (by omega), fits_zero, fits_pow hw (by decide : 1 < 2 ^ 4),
        fits_pow hw (by decide : 3 < 2 ^ 4)⟩)
    (fun _ _ => trivial)
    (fun c c' _ _ ⟨hregs, hmem⟩ => by
      simp +decide only [stEnd, hregs, hmem, SymRegs.eval, SymRegs.get, SymMem.eval, SymExpr.eval,
        RAMBinOp.eval, ite_true, ite_false]
      exact ⟨trivial, by omega, trivial⟩)
  exact ⟨_, hLoop.mono' (fun _ h => h) (fun _ _ _ h => h)
    (by simp [smokeUnrollPrologue, smokeUnrollBody])⟩

/-- **Smoke 4 (`smoke_detBT4_fourProjections`)**: verifies all 4 forgetful projections
(`toDetB`, `toBlockExitsTouched`, `toSmallP`, `toQFree`) simultaneously on
`smoke_storeLoad_forwarding_detBT4`. -/
theorem smoke_detBT4_fourProjections (hb : BlockAt p o smokeForwardCode)
    (h1N : 1 ≤ N) (hw : 1 ≤ w) (B : RAMCfg numRegs → Nat) :
    DetB (spec := spec) w M p o smokeForwardCode.length
      (fun c => Fits w (c.data.regs r2 + 1) ∧ Fits w (c.data.regs r4 + c.data.regs r5) ∧
        c.data.regs r2 + 1 < B c)
      (execs smokeForwardCode)
      (fun c c' =>
        c'.data.regs r6 = c.data.regs r4 ∧
        c'.data.regs r7 = c.data.regs r5 ∧
        c'.data.regs r8 = c.data.regs r4 + c.data.regs r5 ∧
        AgreeOn 0 (c.data.regs r2) c.data.mem c'.data.mem ∧
        ∀ a, c.data.regs r2 + 2 ≤ a → c'.data.mem a = c.data.mem a)
      7 ∧
    BlockExitsTouched (spec := spec) w M p o smokeForwardCode.length
      (fun c => Fits w (c.data.regs r2 + 1) ∧ Fits w (c.data.regs r4 + c.data.regs r5) ∧
        c.data.regs r2 + 1 < B c) B ∧
    SmallP N smokeForwardCode ∧
    QFree smokeForwardCode := by
  have h4 := smoke_storeLoad_forwarding_detBT4 (spec := spec) (w := w) (M := M) (p := p)
    (N := N) hb h1N hw B
  exact ⟨h4.toDetB, h4.toBlockExitsTouched, h4.toSmallP, h4.toQFree⟩

/-- **Smoke 5 (`smoke_ramSymExec_multiGoal_and_residual`)**: regression smoke test exercising
`ram_symexec_simp` and `ram_qfree` directly on un-bulleted multi-goal states (`constructor`)
and verifying that an unclosed residual `gTime` subgoal is emitted **once** with zero
duplication. -/
theorem smoke_ramSymExec_multiGoal_and_residual (hb : BlockAt p o smokeForwardCode)
    (h1N : 1 ≤ N) (hw : 1 ≤ w) (t : Nat) (ht : ∀ k, k = 7 → k ≤ t)
    (B : RAMCfg numRegs → Nat) :
    DetBT4 (spec := spec) w M p o smokeForwardCode N
      (fun c => Fits w (c.data.regs r2 + 1) ∧ Fits w (c.data.regs r4 + c.data.regs r5) ∧
        c.data.regs r2 + 1 < B c)
      (execs smokeForwardCode)
      (fun c c' =>
        c'.data.regs r6 = c.data.regs r4 ∧
        c'.data.regs r7 = c.data.regs r5 ∧
        c'.data.regs r8 = c.data.regs r4 + c.data.regs r5)
      t B ∧
    (QFree smokeForwardCode ∧ SmallP N smokeForwardCode) := by
  constructor
  ram_symexec_simp using hb [smokeForwardCode]
  -- Exactly one residual `gTime` goal (`smokeForwardCode.length ≤ t`), zero duplication:
  exact ht _ rfl
  -- Second outer goal still intact; `ram_qfree` also succeeds on a multi-goal state:
  constructor
  ram_qfree [smokeForwardCode]
  ram_smallp [smokeForwardCode]

end SmokeTests

end Computational.Proofs.WordRAM.Compile.RamSymExec.MicroTemplates
