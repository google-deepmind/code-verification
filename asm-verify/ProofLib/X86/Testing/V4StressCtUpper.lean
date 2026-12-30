/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import ProofLib.X86.Testing.V4FreezeCheck
public import ProofLib.X86.V4.L1Rules
public import ProofLib.Core.V4.Shallow.Origins
import ProofLib.Core.V4.Core.Eval
import ProofLib.Core.V4.Core.WF
import ProofLib.Core.V4.WP.Algebra
import ProofLib.Core.V4.L2.Raise
import ProofLib.Core.V4.Tactics

/-!
# Track E0 Gate 1 Stress Function #1: Constant-Time ASCII Uppercase Loop (`ProofLib.X86.V4.StressCtUpper`)

End-to-end verification of `x86_ct_upper_loop(rdi = buf, rsi = len)` (`39` bytes, `15` instructions,
`4` CFG blocks, branchless `cmovb` loop body):
1. Byte-for-byte `X86.decode` across all 15 instructions (`0x00`..`0x26`, 39 bytes);
2. `.classicCt` checks (zero `.nonDit`/`.varTime`/`.divOp`, branchless body);
3. V4 L1/L2 `V4Fn`s, `x86FnWf`, and dual-`LeakModel` `FnRefines` (`PartialRegInsertFold` + `ExplodedFlagCmpFusion`);
4. Pure `asciiUpperByte` equivalence, end-to-end `wpFn` correctness for L2 & L1, and `Shallow.Origins` /
   `CtCallSummary` constant-time noninterference & framing over `x86IpmLogic`;
5. L0 → L1 step theorems (`inc rdi`, `inc rcx`, `ret`) via `ProofLib.X86.V4.L1Rules`.
-/

set_option autoImplicit false

public section

namespace ProofLib.X86.V4

open ProofLib.V4 ProofLib.V4.Shallow AtomSep AtomSep.IPM
open scoped X86.SepNotation

/-! ## 1. Exact 39-Byte Machine Code & Byte-for-Byte `X86.decode` -/

/-- Exact 39-byte machine code for `x86_ct_upper_loop(rdi = buf, rsi = len)`. -/
@[expose] def x86CtUpperLoopBytes : List (BitVec 8) :=
  [ 0x31#8, 0xC9#8, 0x48#8, 0x39#8, 0xF1#8, 0x73#8, 0x1F#8, 0x8A#8, 0x07#8, 0x0F#8, 0xB6#8, 0xC0#8, 0x89#8,
    0xC2#8, 0x83#8, 0xEA#8, 0x61#8, 0x83#8, 0xFA#8, 0x1A#8, 0x44#8, 0x8D#8, 0x40#8, 0xE0#8, 0x41#8, 0x0F#8,
    0x42#8, 0xC0#8, 0x88#8, 0x07#8, 0x48#8, 0xFF#8, 0xC7#8, 0x48#8, 0xFF#8, 0xC1#8, 0xEB#8, 0xDC#8, 0xC3#8 ]

/-- Decoded `(offset, X86.Instr, byteLength)` table for all 15 instructions (`0x00`..`0x26`). -/
@[expose] def x86CtUpperLoopSpec : List (Nat × X86.Instr × Nat) :=
  [ (0x00, .alu .xor .D32 (.reg .rcx) (.reg .rcx), 2),
    (0x02, .alu .cmp .Q64 (.reg .rcx) (.reg .rsi), 3),
    (0x05, .jccRel .ae 0x1F#64, 2),
    (0x07, .mov .B8 (.reg8 .al) (.mem { base := some .rdi }), 2),
    (0x09, .movzx .D32 .B8 .rax (.reg8 .al), 3),
    (0x0C, .mov .D32 (.reg .rdx) (.reg .rax), 2),
    (0x0E, .alu .sub .D32 (.reg .rdx) (.imm 0x61#64), 3),
    (0x11, .alu .cmp .D32 (.reg .rdx) (.imm 0x1A#64), 3),
    (0x14, .lea .D32 .r8 { base := some .rax, disp := 0xffffffffffffffe0#64 }, 4),
    (0x18, .cmovcc .b .D32 .rax (.reg .r8), 4),
    (0x1C, .mov .B8 (.mem { base := some .rdi }) (.reg8 .al), 2),
    (0x1E, .unary .inc .Q64 (.reg .rdi), 3),
    (0x21, .unary .inc .Q64 (.reg .rcx), 3),
    (0x24, .jmpRel 0xffffffffffffffdc#64, 2),
    (0x26, .ret 0#16, 1) ]

@[expose] def x86CtUpperLoopInstrs : List X86.Instr := x86CtUpperLoopSpec.map (·.2.1)
@[expose] def x86CtUpperBodyInstrs : List X86.Instr := ((x86CtUpperLoopSpec.drop 3).take 11).map (·.2.1)

@[expose] def streamContiguousFrom : Nat → List (Nat × X86.Instr × Nat) → Nat → Bool
  | cur, [], total => cur == total
  | cur, (off, _, len) :: rest, total =>
      off == cur && decide (1 ≤ len) && streamContiguousFrom (cur + len) rest total

theorem x86CtUpperLoopBytes_length : x86CtUpperLoopBytes.length = 39 := rfl
theorem x86CtUpperLoopSpec_length : x86CtUpperLoopSpec.length = 15 := rfl
theorem x86CtUpperLoopSpec_contiguous :
    streamContiguousFrom 0 x86CtUpperLoopSpec x86CtUpperLoopBytes.length = true := by decide

/-- Every one of the 15 instructions decodes identically from `x86CtUpperLoopBytes.drop off`
    (full stream suffix) and from `(x86CtUpperLoopBytes.drop off).take len` (exact slice). -/
theorem decode_x86CtUpperLoop_all :
    ∀ entry ∈ x86CtUpperLoopSpec,
      X86.decode (x86CtUpperLoopBytes.drop entry.1) = some (entry.2.1, entry.2.2) ∧
      X86.decode ((x86CtUpperLoopBytes.drop entry.1).take entry.2.2) = some (entry.2.1, entry.2.2) := by
  decide +kernel

@[expose] def x86CtUpperIncRdiBytes : List (BitVec 8) := [0x48#8, 0xFF#8, 0xC7#8]
@[expose] def x86CtUpperIncRcxBytes : List (BitVec 8) := [0x48#8, 0xFF#8, 0xC1#8]
@[expose] def x86CtUpperRetBytes : List (BitVec 8) := [0xC3#8]
theorem decode_x86CtUpper_incRdi : X86.decode x86CtUpperIncRdiBytes = some (.unary .inc .Q64 (.reg .rdi), 3) := by decide +kernel
theorem decode_x86CtUpper_incRcx : X86.decode x86CtUpperIncRcxBytes = some (.unary .inc .Q64 (.reg .rcx), 3) := by decide +kernel
theorem decode_x86CtUpper_ret : X86.decode x86CtUpperRetBytes = some (.ret 0#16, 1) := by decide +kernel
theorem x86CtUpper_incRdi_slice : (x86CtUpperLoopBytes.drop 0x1E).take 3 = x86CtUpperIncRdiBytes := rfl
theorem x86CtUpper_incRcx_slice : (x86CtUpperLoopBytes.drop 0x21).take 3 = x86CtUpperIncRcxBytes := rfl
theorem x86CtUpper_ret_slice : (x86CtUpperLoopBytes.drop 0x26).take 1 = x86CtUpperRetBytes := rfl

/-! ## 2. `.classicCt` Constant-Time Instruction-Level Properties (`X86.Trusted.Linux.Effects`) -/

@[expose] def isCondOrIndBranch : X86.Instr → Bool
  | .jccRel .. | .jmpInd .. | .callInd .. => true
  | _ => false

/-- All 15 instructions in `x86_ct_upper_loop` emit zero `.classicCt` operand leaks. -/
theorem x86CtUpperLoop_classicCtLeakVals_empty (s : X86.State) (len : Nat) :
    ∀ inst ∈ x86CtUpperLoopInstrs, X86.classicCtLeakVals s inst len = [] := by
  intro inst hMem
  simp only [x86CtUpperLoopInstrs, x86CtUpperLoopSpec, List.map, List.mem_cons,
    List.not_mem_nil, or_false] at hMem
  rcases hMem with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
    rfl | rfl | rfl <;> rfl

/-- The secret-data loop body (`0x07`..`0x24`, including `cmovb eax, r8d`) is strictly branchless. -/
theorem x86CtUpperBody_branchless : ∀ inst ∈ x86CtUpperBodyInstrs, isCondOrIndBranch inst = false := by decide

/-- Across the entire function, the only conditional/indirect branch is `0x05: jae +0x1F`. -/
theorem x86CtUpperLoop_only_header_branch :
    (x86CtUpperLoopSpec.filter (fun e => isCondOrIndBranch e.2.1)).map Prod.fst = [0x05] := by decide

private theorem ctEffect_condSing {b : Bool} {x : X86.Effect}
    (hx : (∀ vs, x ≠ .nonDit vs) ∧ x ≠ .varTime ∧ (∀ w sg a b, x ≠ .divOp w sg a b) ∧
      AsmCore.ctEffect? x = some x) :
    ∀ e ∈ (if b then [x] else []),
      (∀ vs, e ≠ .nonDit vs) ∧ e ≠ .varTime ∧ (∀ w sg a b, e ≠ .divOp w sg a b) ∧
      AsmCore.ctEffect? e = some e := by
  intro e he; split at he
  · simp only [List.mem_cons, List.not_mem_nil, or_false] at he; subst he; exact hx
  · cases he

private theorem ctTrace_mapM_self {DivW : Type} {tr : List (AsmCore.Effect DivW)}
    (h : ∀ e ∈ tr, AsmCore.ctEffect? e = some e) : AsmCore.ctTrace? tr = some tr := by
  induction tr with
  | nil => rfl
  | cons x xs ih =>
      simp only [AsmCore.ctTrace?, List.mapM_cons]; rw [h x (List.mem_cons_self ..)]
      have hxs : AsmCore.ctTrace? xs = some xs := ih fun e he => h e (List.mem_cons_of_mem x he)
      simp [AsmCore.ctTrace?] at hxs; simp [hxs]

/-- Every instruction in `x86_ct_upper_loop` emits zero `.nonDit`, zero `.varTime`, and zero
    `.divOp` effects under `.classicCt`, and `AsmCore.ctTrace?` succeeds identically. -/
theorem x86CtUpperLoop_instEffects_ct_clean (s s' : X86.State)
    (off len : Nat) (inst : X86.Instr) (hMem : (off, inst, len) ∈ x86CtUpperLoopSpec) :
    (∀ e ∈ X86.instEffects s s' inst len,
      (∀ vs, e ≠ .nonDit vs) ∧ e ≠ .varTime ∧ (∀ w sg a b, e ≠ .divOp w sg a b)) ∧
    AsmCore.ctTrace? (X86.instEffects s s' inst len) = some (X86.instEffects s s' inst len) := by
  have hEach : ∀ e ∈ X86.instEffects s s' inst len,
      (∀ vs, e ≠ .nonDit vs) ∧ e ≠ .varTime ∧ (∀ w sg a b, e ≠ .divOp w sg a b) ∧
      AsmCore.ctEffect? e = some e := by
    simp only [x86CtUpperLoopSpec, List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at hMem
    rcases hMem with ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ |
      ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ |
      ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ |
      ⟨rfl, rfl, rfl⟩
    all_goals
      dsimp only [X86.instEffects, X86.classicCtLeakVals, X86.instEffectsBase,
        X86.opReadEff, X86.rmReadEff, X86.rmWriteEff, X86.rmRmwEff,
        X86.memReadEff, X86.memWriteEff, X86.OpSize.bytes]
    all_goals
      first | (intro _ h; cases h; done)
            | exact ctEffect_condSing ⟨fun _ => nofun, nofun, fun _ _ _ _ => nofun, rfl⟩
            | (intro _ h; simp only [List.mem_cons, List.not_mem_nil, or_false] at h;
               subst h; exact ⟨fun _ => nofun, nofun, fun _ _ _ _ => nofun, rfl⟩)
  exact ⟨fun e he => let ⟨h1, h2, h3, _⟩ := hEach e he; ⟨h1, h2, h3⟩,
    ctTrace_mapM_self fun e he => (hEach e he).2.2.2⟩

/-! ## 3. V4 L1 & L2 `V4Fn`s, Static `x86FnWf`, and Dual-`LeakModel` `FnRefines` -/

/-- L1 V4 IR for `x86_ct_upper_loop` (`ccSysv2`: `rdi = buf, rsi = len → rax`), 4-block CFG:
    B0 (`0x00` init), B1 (`0x02` loop header), B2 (`0x07..0x24` branchless CT body with
    `load .w8`, `insertBits .w64 0 8`, `trunc .w64 .w8` + `zext .w8 .w32`, `select (.int .w32)`,
    `store .w8`, `inc rdi`, `inc rcx`), and B3 (`0x26` `ret`). -/
@[expose] def x86CtUpperLoopL1 : V4Fn where
  cc := ccSysv2
  entry := 0
  blocks :=
    [ { params := [.int .w64, .int .w64], ops := [.pure (.const .w64 0#64) [], .undef (.int .w64)],
        term := .br 1 [3, 2, 1, 0] },
      { params := [.int .w64, .int .w64, .int .w64, .int .w64],
        ops := [.pure (.cmp .ult .w64) [1, 2], .pure .boolNot [0]],
        term := .condBr 0 3 [2] 2 [5, 4, 3, 2] },
      { params := [.int .w64, .int .w64, .int .w64, .int .w64],
        ops := [ .load .w8 3, .pure (.zext .w8 .w64) [0], .pure (.insertBits .w64 0 8) [2, 0],
                 .pure (.trunc .w64 .w8) [0], .pure (.zext .w8 .w32) [0],
                 .pure (.const .w32 0x61#32) [], .pure (.bin .sub .w32) [1, 0],
                 .pure (.const .w32 0x1A#32) [], .pure (.cmp .ult .w32) [1, 0],
                 .pure (.const .w32 0x20#32) [], .pure (.bin .sub .w32) [5, 0],
                 .pure (.select (.int .w32)) [2, 0, 6], .pure (.zext .w32 .w64) [0],
                 .pure (.trunc .w64 .w8) [0], .store .w8 17 0,
                 .pure (.const .w64 1#64) [], .pure (.bin .add .w64) [18, 0],
                 .pure (.bin .add .w64) [17, 1] ],
        term := .br 1 [1, 19, 0, 4] },
      { params := [.int .w64], ops := [], term := .ret [0] } ]

/-- L2 canonicalized V4 IR: `ExplodedFlagCmpFusion` on B1 (`boolNot (cmp .ult)` → `cmp .uge`)
    and `PartialRegInsertFold` on B2 (`trunc .w64 .w8 (insertBits .w64 0 8 ...)` → loaded byte). -/
@[expose] def x86CtUpperLoopL2 : V4Fn where
  cc := ccSysv2
  entry := 0
  blocks :=
    [ { params := [.int .w64, .int .w64], ops := [.pure (.const .w64 0#64) [], .undef (.int .w64)],
        term := .br 1 [3, 2, 1, 0] },
      { params := [.int .w64, .int .w64, .int .w64, .int .w64],
        ops := [.pure (.cmp .uge .w64) [1, 2]],
        term := .condBr 0 3 [1] 2 [4, 3, 2, 1] },
      { params := [.int .w64, .int .w64, .int .w64, .int .w64],
        ops := [ .load .w8 3, .pure (.zext .w8 .w32) [0],
                 .pure (.const .w32 0x61#32) [], .pure (.bin .sub .w32) [1, 0],
                 .pure (.const .w32 0x1A#32) [], .pure (.cmp .ult .w32) [1, 0],
                 .pure (.const .w32 0x20#32) [], .pure (.bin .sub .w32) [5, 0],
                 .pure (.select (.int .w32)) [2, 0, 6], .pure (.zext .w32 .w64) [0],
                 .pure (.trunc .w32 .w8) [1], .store .w8 14 0,
                 .pure (.const .w64 1#64) [], .pure (.bin .add .w64) [15, 0],
                 .pure (.bin .add .w64) [14, 1] ],
        term := .br 1 [1, 16, 0, 4] },
      { params := [.int .w64], ops := [], term := .ret [0] } ]

theorem x86CtUpperLoopL1_wf : x86FnWf x86CtUpperLoopL1 = true := by decide
theorem x86CtUpperLoopL2_wf : x86FnWf x86CtUpperLoopL2 = true := by decide

/-- L2 (`PartialRegInsertFold` + `ExplodedFlagCmpFusion`) refines L1 under `x86V4Arch` for BOTH
    `LeakModel.erased` and `LeakModel.traced`, discharged via `ProofLib.V4.L2.raise_sound_pure`. -/
theorem x86CtUpperLoop_l2_refines (lm : LeakModel) :
    FnRefines x86V4Arch lm X86.emp X86.sepPersistent_emp x86CtUpperLoopL2 x86CtUpperLoopL1 := by
  cases lm <;>
    exact ProofLib.V4.L2.raise_sound_pure x86V4Arch _ X86.emp X86.sepPersistent_emp
      x86CtUpperLoopL1 x86CtUpperLoopL2 ProofLib.V4.L2.L2Hints.default rfl rfl rfl

/-! ## 4. Pure Functional Model, End-to-End V4 `wpFn` Correctness, & `Shallow.Origins` CT Noninterference -/

/-- Pure specification of ASCII lowercase-to-uppercase conversion on a single byte. -/
@[expose] def asciiUpperByte (b : BitVec 8) : BitVec 8 :=
  if 0x61#8 ≤ b ∧ b ≤ 0x7A#8 then b - 0x20#8 else b

@[expose] def asciiUpperBytes (bs : List (BitVec 8)) : List (BitVec 8) := bs.map asciiUpperByte

/-- Exact 32-bit branchless computation executed by `x86_ct_upper_loop` (`0x09`..`0x1C`). -/
@[expose] def x86BranchlessUpper32 (b : BitVec 8) : BitVec 32 :=
  let eax : BitVec 32 := b.zeroExtend 32
  if (eax - 0x61#32).ult 0x1A#32 then eax - 0x20#32 else eax

/-- Exact equivalence between the branchless 32-bit `sub/cmp/lea/cmovb` sequence and `asciiUpperByte`. -/
theorem x86BranchlessUpper32_trunc8_eq (b : BitVec 8) :
    (x86BranchlessUpper32 b).truncate 8 = asciiUpperByte b := by revert b; decide

/-- 8-bit branchless form equivalence: `(b - 0x61 <u 26) ? (b - 0x20) : b = asciiUpperByte b`. -/
theorem x86BranchlessUpper8_eq (b : BitVec 8) :
    (if (b - 0x61#8).ult 0x1A#8 then b - 0x20#8 else b) = asciiUpperByte b := by revert b; decide

theorem asciiUpperBytes_length (bs : List (BitVec 8)) :
    (asciiUpperBytes bs).length = bs.length := List.length_map ..

/-- Public-only V4 CPS effect trace emitted by the `x86CtUpperLoopL2` loop (`B1`/`B2`/`B3`) for
    `(curAddr, remLen)` — depends only on public `(curAddr, remLen)`, never secret bytes. -/
@[expose] def x86CtUpperV4LoopTrace (curAddr : BitVec 64) : Nat → List X86.Effect
  | 0 => [.pc 1#64, .pc 1#64, .pc 1#64, .pc 3#64]
  | n + 1 =>
      [.pc 1#64, .pc 1#64, .pc 0#64, .pc 2#64, .memRead curAddr 1, .memWrite curAddr 1] ++
        x86CtUpperV4LoopTrace (curAddr + 1#64) n

/-- Public-only V4 CPS effect trace emitted by `x86CtUpperLoopL2` from entry `B0` through `ret`. -/
@[expose] def x86CtUpperV4Trace (bufAddr : BitVec 64) (len : Nat) : List X86.Effect :=
  .pc 0#64 :: x86CtUpperV4LoopTrace bufAddr len

/-- Leak-mode-indexed entry resource for `x86CtUpperLoopL2`: `emp` in `.erased` mode, exact
    `memCredits (2 * len)` + exclusive `ctTraceOwn ct` in `.traced` CPS mode. -/
@[expose] def x86CtUpperPreRes (lm : LeakModel) (len : Nat) (ct : List X86.Effect) : X86.SepProp :=
  match lm with
  | .erased => X86.emp
  | .traced => X86.memCredits (2 * len) ∗ X86.ctTraceOwn ct

/-- Leak-mode-indexed postcondition trace resource for `x86CtUpperLoopL2`: `emp` in `.erased`
    mode, exact `ctTraceOwn (ct ++ x86CtUpperV4Trace bufAddr len)` in `.traced` CPS mode. -/
@[expose] def x86CtUpperPostRes (lm : LeakModel) (bufAddr : BitVec 64) (len : Nat)
    (ct : List X86.Effect) : X86.SepProp :=
  match lm with
  | .erased => X86.emp
  | .traced => X86.ctTraceOwn (ct ++ x86CtUpperV4Trace bufAddr len)

private theorem x86V4_sepConj (P Q : X86.SepProp) : x86V4Arch.logic.sepConj P Q = (P ∗ Q) := rfl
private theorem x86V4_emp : x86V4Arch.logic.emp = X86.emp := rfl
private theorem x86V4_pure (P : Prop) : x86V4Arch.logic.pure P = ⌜P⌝ := rfl
private theorem x86V4_sepForall {α : Type} (f : α → X86.SepProp) :
    x86V4Arch.logic.sepForallT f = (∀ₛ x, f x) := rfl
private theorem x86V4_sepImp (P Q : X86.SepProp) : x86V4Arch.logic.sepImp P Q = (P -∗ Q) := rfl
private theorem x86V4_emitLeak_erased (ev : LeakEvent) : x86V4Arch.emitLeak .erased ev = X86.emp := rfl

private theorem x86_entails_emp (P : X86.SepProp) : X86.Entails P X86.emp := by
  have h : X86.Entails (X86.sepConj X86.emp P) X86.emp := X86.sepConj_elim_left _ _
  rwa [X86.emp_sepConj] at h

private theorem x86_sep_right_comm (A B C : X86.SepProp) : ((A ∗ B) ∗ C) = ((A ∗ C) ∗ B) := by
  rw [X86.sepConj_assoc, X86.sepConj_comm B C, ← X86.sepConj_assoc]

private theorem x86_step_zero_traced {ev : LeakEvent} {effs : List X86.Effect}
    {ct : List X86.Effect} {n : Nat} {P k : X86.SepProp}
    (hEff : x86LeakToEffects? ev = some effs) (hZero : x86LeakMemBytes ev = 0)
    (hCont : X86.Entails ((X86.memCredits n ∗ X86.ctTraceOwn (ct ++ effs)) ∗ P) k) :
    X86.Entails ((X86.memCredits n ∗ X86.ctTraceOwn ct) ∗ P)
      (x86V4Arch.emitLeakTraced ev k) := by
  change X86.Entails _ (x86EmitLeakTraced ev k)
  refine X86.Entails.trans (by sep_perm :
    ((X86.memCredits n ∗ X86.ctTraceOwn ct) ∗ P) ⊢
      (X86.ctTraceOwn ct ∗ (X86.memCredits n ∗ P))) ?_
  refine x86EmitLeakTraced_intro_zero hEff hZero ?_
  exact X86.Entails.trans (by sep_perm) hCont

private theorem x86_load_w8_erased {addr : BitVec 64} {b : BitVec 8} {P : X86.SepProp}
    {k : List (BitVec 8) → X86.SepProp} {R : X86.SepProp}
    (hk : X86.Entails (P ∗ X86.ptsTo addr .full [b]) (k [b])) :
    X86.Entails (X86.ptsTo addr .full [b] ∗ P)
      (X86.sepConj (x86V4Arch.emitLeak .erased (.memRead addr .w8))
        (uninitBupd x86IpmLogic
          (X86.sepOr
            (X86.sepExists fun dq : AtomSep.Dfrac => X86.sepExists fun bs : List (BitVec 8) =>
              X86.sepConj (X86.pure (bs.length = 1))
                (X86.sepConj (X86.ptsTo addr dq bs) (X86.sepImp (X86.ptsTo addr dq bs) (k bs))))
            R))) := by
  simp only [x86V4Arch, x86V4ArchWith, x86EmitLeak, X86.emp_sepConj]
  refine X86.Entails.trans ?_ (uninitBupd_intro x86IpmLogic _)
  refine X86.Entails.trans ?_ (X86.sepOr_intro_left _ R)
  refine X86.Entails.trans ?_ (X86.sepExists_intro _ .full)
  refine X86.Entails.trans ?_ (X86.sepExists_intro _ [b])
  exact X86.pure_sepConj_intro_left rfl (X86.sepConj_mono (X86.Entails.refl _) (X86.sepImp_intro hk))

private theorem x86_load_w8_traced {addr : BitVec 64} {b : BitVec 8}
    {ct : List X86.Effect} {restCred : Nat} {P : X86.SepProp}
    {k : List (BitVec 8) → X86.SepProp} {R : X86.SepProp}
    (hk : X86.Entails
      ((X86.memCredits restCred ∗ X86.ctTraceOwn (ct ++ [.memRead addr 1])) ∗
        (P ∗ X86.ptsTo addr .full [b])) (k [b])) :
    X86.Entails ((X86.memCredits (1 + restCred) ∗ X86.ctTraceOwn ct) ∗ (X86.ptsTo addr .full [b] ∗ P))
      (x86V4Arch.emitLeakTraced (.memRead addr .w8)
        (X86.sepOr
          (X86.sepExists fun dq : AtomSep.Dfrac => X86.sepExists fun bs : List (BitVec 8) =>
            X86.sepConj (X86.pure (bs.length = 1))
              (X86.sepConj (X86.ptsTo addr dq bs) (X86.sepImp (X86.ptsTo addr dq bs) (k bs))))
          R)) := by
  change X86.Entails _ (x86EmitLeakTraced (.memRead addr .w8) _)
  rw [X86.sepConj_assoc]
  refine x86EmitLeakTraced_intro_credits (ev := .memRead addr .w8) (effs := [.memRead addr 1])
    (rest := restCred) rfl ?_
  refine X86.Entails.trans ?_ (X86.sepOr_intro_left _ R)
  refine X86.Entails.trans ?_ (X86.sepExists_intro _ .full)
  refine X86.Entails.trans ?_ (X86.sepExists_intro _ [b])
  refine X86.pure_sepConj_intro_left rfl ?_
  refine X86.Entails.trans (by sep_perm :
    (X86.memCredits restCred ∗ X86.ctTraceOwn (ct ++ [.memRead addr 1]) ∗
      (X86.ptsTo addr .full [b] ∗ P)) ⊢
    (X86.ptsTo addr .full [b] ∗
      ((X86.memCredits restCred ∗ X86.ctTraceOwn (ct ++ [.memRead addr 1])) ∗ P))) ?_
  refine X86.sepConj_mono (X86.Entails.refl _) (X86.sepImp_intro ?_)
  exact X86.Entails.trans (by sep_perm) hk

private theorem x86_store_w8_erased {addr : BitVec 64} {b b' : BitVec 8} {P Q : X86.SepProp}
    (hk : X86.Entails (P ∗ X86.ptsTo addr .full [b']) Q) :
    X86.Entails (X86.ptsTo addr .full [b] ∗ P)
      (X86.sepConj (x86V4Arch.emitLeak .erased (.memWrite addr .w8))
        (X86.bupd (X86.sepConj (wpWritable x86IpmLogic addr 1) (X86.sepImp (X86.ptsTo addr .full [b']) Q)))) := by
  simp only [x86V4Arch, x86V4ArchWith, x86EmitLeak, X86.emp_sepConj]
  refine X86.Entails.trans (X86.sepConj_mono ?_ (X86.sepImp_intro hk)) (X86.bupd_intro _)
  refine X86.Entails.trans ?_ (X86.sepOr_intro_right _ _)
  refine X86.Entails.trans ?_ (X86.sepExists_intro _ [b])
  exact X86.pure_sepConj_intro_left rfl (X86.Entails.refl _)

private theorem x86_store_w8_traced {addr : BitVec 64} {b b' : BitVec 8}
    {ct : List X86.Effect} {restCred : Nat} {P Q : X86.SepProp}
    (hk : X86.Entails
      ((X86.memCredits restCred ∗ X86.ctTraceOwn (ct ++ [.memWrite addr 1])) ∗
        (P ∗ X86.ptsTo addr .full [b'])) Q) :
    X86.Entails ((X86.memCredits (1 + restCred) ∗ X86.ctTraceOwn ct) ∗ (X86.ptsTo addr .full [b] ∗ P))
      (x86V4Arch.emitLeakTraced (.memWrite addr .w8)
        (X86.bupd (X86.sepConj (wpWritable x86IpmLogic addr 1) (X86.sepImp (X86.ptsTo addr .full [b']) Q)))) := by
  change X86.Entails _ (x86EmitLeakTraced (.memWrite addr .w8) _)
  rw [X86.sepConj_assoc]
  refine x86EmitLeakTraced_intro_credits (ev := .memWrite addr .w8) (effs := [.memWrite addr 1])
    (rest := restCred) rfl ?_
  refine X86.Entails.trans ?_ (X86.bupd_intro _)
  have hWr : X86.Entails (X86.ptsTo addr .full [b]) (wpWritable x86IpmLogic addr 1) := by
    refine X86.Entails.trans ?_ (X86.sepOr_intro_right _ _)
    refine X86.Entails.trans ?_ (X86.sepExists_intro _ [b])
    exact X86.pure_sepConj_intro_left rfl (X86.Entails.refl _)
  refine X86.Entails.trans (by sep_perm :
    (X86.memCredits restCred ∗ X86.ctTraceOwn (ct ++ [.memWrite addr 1]) ∗
      (X86.ptsTo addr .full [b] ∗ P)) ⊢
    (X86.ptsTo addr .full [b] ∗
      ((X86.memCredits restCred ∗ X86.ctTraceOwn (ct ++ [.memWrite addr 1])) ∗ P))) ?_
  refine X86.sepConj_mono hWr (X86.sepImp_intro ?_)
  exact X86.Entails.trans (by sep_perm) hk

private theorem x86_ptsTo_cons {addr : BitVec 64} {b : BitVec 8} {rest : List (BitVec 8)}
    (hlen : 1 + rest.length ≤ 2 ^ 64) :
    X86.ptsTo addr .full (b :: rest) =
      (X86.ptsTo addr .full [b] ∗ X86.ptsTo (addr + 1#64) .full rest) :=
  X86.ptsTo_append (addr := addr) (q := .full) (bs1 := [b]) (bs2 := rest) hlen

private theorem x86CtUpperLoopL2_loop_wp_erased (envCtx : X86EnvCtx) (cfg : X86CallCfg)
    (ab : AllocaId → BitVec 64) (post tailPost : List Val → X86.SepProp)
    (onExit : AsmCore.Process.ProcessOutcome → List (AsmCore.Effect X86.X86DivW) → Prop)
    (len64 : BitVec 64) :
    ∀ (rem : List (BitVec 8)) (fuel : Nat) (curAddr idx64 rax : BitVec 64) (F : X86.SepProp),
      idx64.toNat + rem.length = len64.toNat →
      (∀ r, X86.Entails (F ∗ X86.ptsTo curAddr .full (asciiUpperBytes rem)) (post [.int .w64 r])) →
      X86.Entails (F ∗ X86.ptsTo curAddr .full rem)
        (wpBlockFuel x86V4Arch .erased envCtx cfg x86CtUpperLoopL2 ab post tailPost onExit
          fuel 1 [.int .w64 curAddr, .int .w64 len64, .int .w64 idx64, .int .w64 rax]) := by
  intro rem; induction rem with
  | nil =>
      intro fuel curAddr idx64 rax F hIdx hPost
      have hUge : evalCmpPred .uge .w64 idx64 len64 = true := by
        simp only [evalCmpPred, BitVec.ule, decide_eq_true_eq]; simp at hIdx; omega
      match fuel with
      | 0 => exact x86_entails_emp _
      | 1 | _ + 2 =>
          simp only [wpBlockFuel, x86CtUpperLoopL2, List.getElem?_cons_succ, List.getElem?_cons_zero,
            wpOps, wpOp, wpTerm, evalCorePureOp, envGetList, envGet, argAt, Val.asInt, Val.asBool,
            List.reverse_cons, List.reverse_nil, List.nil_append, List.cons_append, List.map,
            List.getD, Option.getD_some, ↓reduceDIte, hUge, ↓reduceIte,
            x86V4_emitLeak_erased, x86V4_sepConj, x86V4_emp, X86.emp_sepConj]
          first | exact x86_entails_emp _ | exact hPost rax
  | cons b rest ih =>
      intro fuel curAddr idx64 rax F hIdx hPost
      have hUge : evalCmpPred .uge .w64 idx64 len64 = false := by
        simp only [evalCmpPred, BitVec.ule, decide_eq_false_iff_not]; simp at hIdx; omega
      match fuel with
      | 0 => exact x86_entails_emp _
      | 1 =>
          simp only [wpBlockFuel, x86CtUpperLoopL2, List.getElem?_cons_succ, List.getElem?_cons_zero,
            wpOps, wpOp, wpTerm, evalCorePureOp, envGetList, envGet, argAt, Val.asInt, Val.asBool,
            List.reverse_cons, List.reverse_nil, List.nil_append, List.cons_append, List.map,
            List.getD, Option.getD_some, ↓reduceDIte, hUge, Bool.false_eq_true, ↓reduceIte,
            x86V4_emitLeak_erased, x86V4_sepConj, x86V4_emp, X86.emp_sepConj]
          exact x86_entails_emp _
      | fuel + 2 =>
          have hLenLe : 1 + rest.length ≤ 2 ^ 64 := by have := len64.isLt; simp at hIdx; omega
          have hSel :
              (if (evalCmpPred .ult .w32 (evalBinOp .sub .w32 (b.zeroExtend 32) 0x61#32) 0x1A#32) = true
                then Val.int .w32 (evalBinOp .sub .w32 (b.zeroExtend 32) 0x20#32)
                else Val.int .w32 (b.zeroExtend 32)) = Val.int .w32 (x86BranchlessUpper32 b) := by
            simp only [x86BranchlessUpper32, evalCmpPred, evalBinOp]
            by_cases h : (b.zeroExtend 32 - 0x61#32).ult 0x1A#32 = true <;> simp [h]
          simp only [wpBlockFuel, x86CtUpperLoopL2, List.getElem?_cons_succ, List.getElem?_cons_zero,
            wpOps, wpOp, wpTerm, evalCorePureOp, envGetList, envGet, argAt, Val.asInt, Val.asBool,
            Val.as64, List.reverse_cons, List.reverse_nil, List.nil_append, List.cons_append,
            List.map, List.getD, Option.getD_some, ↓reduceDIte, hUge, Bool.false_eq_true, ↓reduceIte,
            x86V4_emitLeak_erased, x86V4_sepConj, X86.emp_sepConj]
          rw [x86_ptsTo_cons hLenLe, ← X86.sepConj_assoc, X86.sepConj_comm F, X86.sepConj_assoc]
          refine X86.Entails.trans (x86_load_w8_erased ?_)
            (by simp only [x86V4_emitLeak_erased, X86.emp_sepConj]; exact X86.Entails.refl _)
          simp only [Val.decodeLE, Val.encodeLE, Val.asInt, Val.ty, W.bits, ↓reduceIte, ↓reduceDIte,
            List.getD, List.getElem?_cons_zero, Option.getD_some, hSel,
            x86BranchlessUpper32_trunc8_eq]
          rw [X86.sepConj_comm]
          refine X86.Entails.trans (x86_store_w8_erased ?_)
            (by simp only [x86V4_emitLeak_erased, X86.emp_sepConj]; exact X86.Entails.refl _)
          have hIdx' : (idx64 + 1#64).toNat + rest.length = len64.toNat := by
            have hlt : idx64.toNat + 1 < 2 ^ 64 := by have := len64.isLt; simp at hIdx; omega
            rw [BitVec.toNat_add, BitVec.toNat_ofNat, show 1 % 2 ^ 64 = 1 from rfl,
              Nat.mod_eq_of_lt hlt]; simp at hIdx; omega
          simp only [evalBinOp]; rw [x86_sep_right_comm]
          refine ih fuel (curAddr + 1#64) (idx64 + 1#64) ((x86BranchlessUpper32 b).zeroExtend 64)
            (F ∗ X86.ptsTo curAddr .full [asciiUpperByte b]) hIdx' fun r => ?_
          rw [X86.sepConj_assoc, ← x86_ptsTo_cons (by simpa [asciiUpperBytes_length] using hLenLe)]
          exact hPost r

private theorem x86CtUpperLoopL2_loop_wp_traced (envCtx : X86EnvCtx) (cfg : X86CallCfg)
    (ab : AllocaId → BitVec 64) (post tailPost : List Val → X86.SepProp)
    (onExit : AsmCore.Process.ProcessOutcome → List (AsmCore.Effect X86.X86DivW) → Prop)
    (len64 : BitVec 64) :
    ∀ (rem : List (BitVec 8)) (fuel : Nat) (curAddr idx64 rax : BitVec 64)
      (ct : List X86.Effect) (F : X86.SepProp),
      idx64.toNat + rem.length = len64.toNat →
      (∀ r, X86.Entails
        (X86.ctTraceOwn (ct ++ x86CtUpperV4LoopTrace curAddr rem.length) ∗
          (F ∗ X86.ptsTo curAddr .full (asciiUpperBytes rem)))
        (post [.int .w64 r])) →
      X86.Entails ((X86.memCredits (2 * rem.length) ∗ X86.ctTraceOwn ct) ∗
          (F ∗ X86.ptsTo curAddr .full rem))
        (wpBlockFuel x86V4Arch .traced envCtx cfg x86CtUpperLoopL2 ab post tailPost onExit
          fuel 1 [.int .w64 curAddr, .int .w64 len64, .int .w64 idx64, .int .w64 rax]) := by
  intro rem; induction rem with
  | nil =>
      intro fuel curAddr idx64 rax ct F hIdx hPost
      have hUge : evalCmpPred .uge .w64 idx64 len64 = true := by
        simp only [evalCmpPred, BitVec.ule, decide_eq_true_eq]; simp at hIdx; omega
      match fuel with
      | 0 => exact x86_entails_emp _
      | 1 =>
          simp only [wpBlockFuel, x86CtUpperLoopL2, List.getElem?_cons_succ, List.getElem?_cons_zero,
            wpOps, wpOp, wpTerm, evalCorePureOp, envGetList, envGet, argAt, Val.asInt, Val.asBool,
            List.reverse_cons, List.reverse_nil, List.nil_append, List.cons_append, List.map,
            List.getD, Option.getD_some, ↓reduceDIte, hUge, ↓reduceIte]
          exact x86_step_zero_traced rfl rfl (x86_step_zero_traced rfl rfl (x86_entails_emp _))
      | _ + 2 =>
          simp only [wpBlockFuel, x86CtUpperLoopL2, List.getElem?_cons_succ, List.getElem?_cons_zero,
            wpOps, wpOp, wpTerm, evalCorePureOp, envGetList, envGet, argAt, Val.asInt, Val.asBool,
            List.reverse_cons, List.reverse_nil, List.nil_append, List.cons_append, List.map,
            List.getD, Option.getD_some, ↓reduceDIte, hUge, ↓reduceIte]
          refine x86_step_zero_traced rfl rfl (x86_step_zero_traced rfl rfl
            (x86_step_zero_traced rfl rfl ?_))
          simp only [List.length_nil, Nat.mul_zero, X86.memCredits_zero, X86.emp_sepConj,
            List.append_assoc, List.cons_append, List.nil_append]
          simpa [x86CtUpperV4LoopTrace, asciiUpperBytes] using hPost rax
  | cons b rest ih =>
      intro fuel curAddr idx64 rax ct F hIdx hPost
      have hUge : evalCmpPred .uge .w64 idx64 len64 = false := by
        simp only [evalCmpPred, BitVec.ule, decide_eq_false_iff_not]; simp at hIdx; omega
      match fuel with
      | 0 => exact x86_entails_emp _
      | 1 =>
          simp only [wpBlockFuel, x86CtUpperLoopL2, List.getElem?_cons_succ, List.getElem?_cons_zero,
            wpOps, wpOp, wpTerm, evalCorePureOp, envGetList, envGet, argAt, Val.asInt, Val.asBool,
            List.reverse_cons, List.reverse_nil, List.nil_append, List.cons_append, List.map,
            List.getD, Option.getD_some, ↓reduceDIte, hUge, Bool.false_eq_true, ↓reduceIte]
          exact x86_step_zero_traced rfl rfl (x86_step_zero_traced rfl rfl (x86_entails_emp _))
      | fuel + 2 =>
          have hLenLe : 1 + rest.length ≤ 2 ^ 64 := by have := len64.isLt; simp at hIdx; omega
          have hSel :
              (if (evalCmpPred .ult .w32 (evalBinOp .sub .w32 (b.zeroExtend 32) 0x61#32) 0x1A#32) = true
                then Val.int .w32 (evalBinOp .sub .w32 (b.zeroExtend 32) 0x20#32)
                else Val.int .w32 (b.zeroExtend 32)) = Val.int .w32 (x86BranchlessUpper32 b) := by
            simp only [x86BranchlessUpper32, evalCmpPred, evalBinOp]
            by_cases h : (b.zeroExtend 32 - 0x61#32).ult 0x1A#32 = true <;> simp [h]
          simp only [wpBlockFuel, x86CtUpperLoopL2, List.getElem?_cons_succ, List.getElem?_cons_zero,
            wpOps, wpOp, wpTerm, evalCorePureOp, envGetList, envGet, argAt, Val.asInt, Val.asBool,
            Val.as64, List.reverse_cons, List.reverse_nil, List.nil_append, List.cons_append,
            List.map, List.getD, Option.getD_some, ↓reduceDIte, hUge, Bool.false_eq_true, ↓reduceIte]
          refine x86_step_zero_traced rfl rfl (x86_step_zero_traced rfl rfl
            (x86_step_zero_traced rfl rfl ?_))
          rw [show 2 * (b :: rest).length = 1 + (1 + 2 * rest.length) by simp; omega]
          rw [x86_ptsTo_cons hLenLe]
          refine X86.Entails.trans (X86.sepConj_mono_right _ (by sep_perm :
            (F ∗ (X86.ptsTo curAddr .full [b] ∗ X86.ptsTo (curAddr + 1#64) .full rest)) ⊢
            (X86.ptsTo curAddr .full [b] ∗ (X86.ptsTo (curAddr + 1#64) .full rest ∗ F)))) ?_
          refine x86_load_w8_traced ?_
          simp only [Val.decodeLE, Val.encodeLE, Val.asInt, Val.ty, W.bits, ↓reduceIte, ↓reduceDIte,
            List.getD, List.getElem?_cons_zero, Option.getD_some, hSel,
            x86BranchlessUpper32_trunc8_eq]
          rw [X86.sepConj_comm (X86.ptsTo (curAddr + 1#64) .full rest ∗ F)]
          refine x86_store_w8_traced ?_
          have hIdx' : (idx64 + 1#64).toNat + rest.length = len64.toNat := by
            have hlt : idx64.toNat + 1 < 2 ^ 64 := by have := len64.isLt; simp at hIdx; omega
            rw [BitVec.toNat_add, BitVec.toNat_ofNat, show 1 % 2 ^ 64 = 1 from rfl,
              Nat.mod_eq_of_lt hlt]; simp at hIdx; omega
          simp only [evalBinOp]
          refine X86.Entails.trans (X86.sepConj_mono_right _ (by sep_perm))
            (ih fuel (curAddr + 1#64) (idx64 + 1#64) ((x86BranchlessUpper32 b).zeroExtend 64)
              _ (F ∗ X86.ptsTo curAddr .full [asciiUpperByte b]) hIdx' fun r => ?_)
          rw [X86.sepConj_assoc F, ← x86_ptsTo_cons (by simpa [asciiUpperBytes_length] using hLenLe)]
          simpa [x86CtUpperV4LoopTrace, asciiUpperBytes, List.append_assoc, List.cons_append, List.nil_append] using hPost r

/-- End-to-end V4 `wpFn` functional correctness for `x86CtUpperLoopL2` over any byte buffer `bs`
    of length `< 2^64`, holding in BOTH `LeakModel.erased` and genuine CPS `LeakModel.traced`
    (with exact `2 * bs.length` memory credits and exact public-only `x86CtUpperV4Trace`). -/
theorem x86CtUpperLoopL2_wpFn (lm : LeakModel) (envCtx : X86EnvCtx) (cfg : X86CallCfg)
    (ab : AllocaId → BitVec 64) (post tailPost : List Val → X86.SepProp)
    (onExit : AsmCore.Process.ProcessOutcome → List (AsmCore.Effect X86.X86DivW) → Prop)
    (bufAddr : BitVec 64) (bs : List (BitVec 8)) (ct : List X86.Effect) (hLen : bs.length < 2 ^ 64)
    (hPost : ∀ r : BitVec 64,
      X86.Entails (x86CtUpperPostRes lm bufAddr bs.length ct ∗ X86.ptsTo bufAddr .full (asciiUpperBytes bs))
        (post [.int .w64 r])) :
    X86.Entails (x86CtUpperPreRes lm bs.length ct ∗ X86.ptsTo bufAddr .full bs)
      (wpFn x86V4Arch lm envCtx cfg x86CtUpperLoopL2 ab post tailPost onExit
        [.int .w64 bufAddr, .int .w64 (BitVec.ofNat 64 bs.length)]) := by
  simp only [wpFn]; refine X86.sepForall_intro fun fuel => ?_
  cases lm with
  | erased =>
      cases fuel with
      | zero => exact x86_entails_emp _
      | succ f =>
          simp only [x86CtUpperPreRes, X86.emp_sepConj, wpBlockFuel, x86CtUpperLoopL2,
            List.getElem?_cons_zero, wpOps, wpOp, wpTerm, evalCorePureOp, envGetList, envGet,
            List.reverse_cons, List.reverse_nil, List.nil_append, List.cons_append, List.map,
            List.getD, List.getElem?_cons_succ, Option.getD_some,
            x86V4_emitLeak_erased, x86V4_sepConj, x86V4_sepForall, x86V4_sepImp, x86V4_pure,
            X86.emp_sepConj]
          refine X86.sepForall_intro fun v => X86.sepImp_intro ?_
          rw [X86.sepConj_comm]; refine X86.pure_sepConj_elim_left fun hty => ?_
          cases v with
          | int w rax => cases w with
            | w64 =>
                have hIdx : (0#64 : BitVec 64).toNat + bs.length = (BitVec.ofNat 64 bs.length).toNat := by
                  simp [Nat.mod_eq_of_lt hLen]
                rw [← X86.emp_sepConj (X86.ptsTo bufAddr .full bs)]
                exact x86CtUpperLoopL2_loop_wp_erased envCtx cfg ab post tailPost onExit
                  (BitVec.ofNat 64 bs.length) bs f bufAddr 0#64 rax X86.emp hIdx fun r => by
                    simpa [x86CtUpperPostRes] using hPost r
            | w8 | w16 | w32 => cases hty
          | v128 _ | bool _ => cases hty
  | traced =>
      cases fuel with
      | zero => exact x86_entails_emp _
      | succ f =>
          simp only [x86CtUpperPreRes, wpBlockFuel, x86CtUpperLoopL2, List.getElem?_cons_zero,
            wpOps, wpOp, wpTerm, evalCorePureOp, envGetList, envGet, List.reverse_cons,
            List.reverse_nil, List.nil_append, List.cons_append, List.map, List.getD,
            List.getElem?_cons_succ, Option.getD_some]
          refine x86_step_zero_traced rfl rfl (X86.sepForall_intro fun v => X86.sepImp_intro ?_)
          rw [X86.sepConj_comm]; refine X86.pure_sepConj_elim_left fun hty => ?_
          cases v with
          | int w rax => cases w with
            | w64 =>
                have hIdx : (0#64 : BitVec 64).toNat + bs.length = (BitVec.ofNat 64 bs.length).toNat := by
                  simp [Nat.mod_eq_of_lt hLen]
                rw [← X86.emp_sepConj (X86.ptsTo bufAddr .full bs)]
                exact x86CtUpperLoopL2_loop_wp_traced envCtx cfg ab post tailPost onExit
                  (BitVec.ofNat 64 bs.length) bs f bufAddr 0#64 rax (ct ++ [.pc 0#64]) X86.emp hIdx fun r => by
                    rw [X86.emp_sepConj]
                    simpa [x86CtUpperPostRes, x86CtUpperV4Trace, List.append_assoc,
                      List.cons_append, List.nil_append] using hPost r
            | w8 | w16 | w32 => cases hty
          | v128 _ | bool _ => cases hty

/-- End-to-end V4 `wpFn` functional correctness transferred automatically to `x86CtUpperLoopL1`
    via `x86CtUpperLoop_l2_refines`, for BOTH `LeakModel.erased` and CPS `LeakModel.traced`. -/
theorem x86CtUpperLoopL1_wpFn (lm : LeakModel) (envCtx : X86EnvCtx) (cfg : X86CallCfg)
    (ab : AllocaId → BitVec 64) (post tailPost : List Val → X86.SepProp)
    (onExit : AsmCore.Process.ProcessOutcome → List (AsmCore.Effect X86.X86DivW) → Prop)
    (bufAddr : BitVec 64) (bs : List (BitVec 8)) (ct : List X86.Effect) (hLen : bs.length < 2 ^ 64)
    (hPost : ∀ r : BitVec 64,
      X86.Entails (x86CtUpperPostRes lm bufAddr bs.length ct ∗ X86.ptsTo bufAddr .full (asciiUpperBytes bs))
        (post [.int .w64 r])) :
    X86.Entails (x86CtUpperPreRes lm bs.length ct ∗ X86.ptsTo bufAddr .full bs)
      (wpFn x86V4Arch lm envCtx cfg x86CtUpperLoopL1 ab post tailPost onExit
        [.int .w64 bufAddr, .int .w64 (BitVec.ofNat 64 bs.length)]) := by
  have hPers : X86.Entails X86.emp (X86.pers X86.emp) := by rw [X86.pers_emp]; exact X86.Entails.refl _
  refine X86.Entails.trans ?_ (x86CtUpperLoop_l2_refines lm envCtx cfg ab post tailPost onExit _)
  rw [← X86.emp_sepConj (x86CtUpperPreRes lm bs.length ct ∗ X86.ptsTo bufAddr .full bs)]
  exact X86.sepConj_mono hPers (x86CtUpperLoopL2_wpFn lm envCtx cfg ab post tailPost onExit bufAddr bs ct hLen hPost)

/-- Public-only constant-time effect trace emitted by `x86_ct_upper_loop` for `(basePc, bufAddr, len)`. -/
@[expose] def x86CtUpperIterTrace (basePc bufAddr : BitVec 64) : List X86.Effect :=
  [ .pc (basePc + 0x02#64), .pc (basePc + 0x05#64), .pc (basePc + 0x07#64), .memRead bufAddr 1,
    .pc (basePc + 0x09#64), .pc (basePc + 0x0C#64), .pc (basePc + 0x0E#64), .pc (basePc + 0x11#64),
    .pc (basePc + 0x14#64), .pc (basePc + 0x18#64), .pc (basePc + 0x1C#64), .memWrite bufAddr 1,
    .pc (basePc + 0x1E#64), .pc (basePc + 0x21#64), .pc (basePc + 0x24#64) ]

@[expose] def x86CtUpperLoopTrace (basePc bufAddr : BitVec 64) : Nat → List X86.Effect
  | 0 => [.pc (basePc + 0x02#64), .pc (basePc + 0x05#64), .pc (basePc + 0x26#64)]
  | n + 1 => x86CtUpperIterTrace basePc bufAddr ++ x86CtUpperLoopTrace basePc (bufAddr + 1#64) n

@[expose] def x86CtUpperTrace (basePc bufAddr : BitVec 64) (len : Nat) : List X86.Effect :=
  .pc basePc :: x86CtUpperLoopTrace basePc bufAddr len

theorem x86CtUpperTrace_ctClean (basePc bufAddr : BitVec 64) (len : Nat) :
    AsmCore.ctTrace? (x86CtUpperTrace basePc bufAddr len) =
      some (x86CtUpperTrace basePc bufAddr len) := by
  have hLoop : ∀ a n, AsmCore.ctTrace? (x86CtUpperLoopTrace basePc a n) =
      some (x86CtUpperLoopTrace basePc a n) := by
    intro a n; induction n generalizing a with
    | zero => rfl
    | succ k ih =>
        simp only [x86CtUpperLoopTrace, x86CtUpperIterTrace, AsmCore.ctTrace?, List.mapM_cons,
          List.cons_append, List.nil_append, AsmCore.ctEffect?, bind, Option.bind]
        have h := ih (a + 1#64); simp only [AsmCore.ctTrace?] at h; simp [h]
  simp only [x86CtUpperTrace, AsmCore.ctTrace?, List.mapM_cons, AsmCore.ctEffect?, bind, Option.bind]
  have h := hLoop bufAddr len; simp only [AsmCore.ctTrace?] at h; simp [h]

/-- Exact linear memory-access byte bound for `x86CtUpperTrace`: `2 * len` bytes. -/
theorem x86CtUpperTrace_memAccessBytes (basePc bufAddr : BitVec 64) (len : Nat) :
    AsmCore.memAccessBytes (x86CtUpperTrace basePc bufAddr len) = 2 * len := by
  dsimp only [AsmCore.memAccessBytes, x86CtUpperTrace, List.foldl_cons]
  rw [show 2 * len = 0 + 2 * len by omega]; generalize (0 : Nat) = acc
  induction len generalizing bufAddr acc with
  | zero => simp [x86CtUpperLoopTrace]
  | succ k ih =>
      simp only [x86CtUpperLoopTrace, x86CtUpperIterTrace, List.foldl_append, List.foldl_cons,
        List.foldl_nil]
      rw [ih (bufAddr + 1#64) (acc + 1 + 1)]; omega

@[expose] def x86CtUpperBasePc : BitVec 64 := 0x401000#64

/-- Origin-generic `CallSummary X86.X86DivW` for in-place `x86_ct_upper_loop` (`params := [true]`). -/
@[expose] def x86CtUpperSummary (bufAddr : BitVec 64) (len : Nat) : CallSummary X86.X86DivW where
  params := [true]
  pre := fun args ext _ => match args, ext with
    | [.int .w64 a, .int .w64 n], [eBuf] =>
        a = bufAddr ∧ n = BitVec.ofNat 64 len ∧ eBuf.base = bufAddr ∧ eBuf.len = len
    | _, _ => False
  post := fun _ _ ins _ outs fresh => match ins, outs with
    | [inBuf], [outBuf] => outBuf = asciiUpperBytes inBuf ∧ fresh = []
    | _, _ => False
  consumed := []
  ctDelta := some (x86CtUpperTrace x86CtUpperBasePc bufAddr len)

/-- Constant-time call summary with `Pub = BitVec 64 × Nat` (`(bufAddr, len)`),
    `Sec = List (BitVec 8)` (`inputBytes`), and `DivW = X86.X86DivW`. -/
@[expose] def x86CtUpperCtSummary : CtCallSummary (BitVec 64 × Nat) (List (BitVec 8)) X86.X86DivW where
  ctDelta := fun (bufAddr, len) => x86CtUpperTrace x86CtUpperBasePc bufAddr len
  summary := fun (bufAddr, len) _ => x86CtUpperSummary bufAddr len
  ctDelta_eq := fun _ _ => rfl
  ctDelta_clean := fun (bufAddr, len) =>
    ⟨x86CtUpperTrace x86CtUpperBasePc bufAddr len, x86CtUpperTrace_ctClean x86CtUpperBasePc bufAddr len⟩

/-- Constant-time noninterference: for any public `(bufAddr, len)` and any two secret byte buffers
    `sec₁ sec₂`, the emitted `ctDelta` is identical and clean (zero `.varTime`, zero `.nonDit`). -/
theorem x86CtUpper_noninterference (bufAddr : BitVec 64) (len : Nat) (sec₁ sec₂ : List (BitVec 8)) :
    AsmCore.ctTraceEquiv (x86CtUpperCtSummary.ctDelta (bufAddr, len)) (x86CtUpperCtSummary.ctDelta (bufAddr, len)) ∧
    (x86CtUpperCtSummary.summary (bufAddr, len) sec₁).ctDelta = (x86CtUpperCtSummary.summary (bufAddr, len) sec₂).ctDelta :=
  ⟨x86CtUpperCtSummary.noninterference (bufAddr, len) sec₁ sec₂ _ _ rfl rfl, rfl⟩

/-- `Shallow.interp` framing for `x86CtUpperSummary` over `x86IpmLogic` (`X86.SepProp`). -/
theorem x86CtUpper_origins_interp_frame {st : MemState} {bufAddr : BitVec 64} {len : Nat}
    {sBuf : Slice} (hinst : InstOk st (x86CtUpperSummary bufAddr len) [sBuf])
    (hres : Resolves st.origins bufAddr len sBuf) (hws : st.WellSized) :
    X86.Entails (interp (L := x86IpmLogic) st)
      (X86.sepConj (X86.ptsTo bufAddr .full (st.readSlice sBuf))
        (X86.sepImp (X86.ptsTo bufAddr .full (asciiUpperBytes (st.readSlice sBuf)))
          (interp (L := x86IpmLogic) (st.applyCall [true] [sBuf] [asciiUpperBytes (st.readSlice sBuf)] [] [])))) := by
  have hw : Writable st.origins sBuf := hinst.2.1 0 sBuf rfl rfl
  have hLen : (asciiUpperBytes (st.readSlice sBuf)).length = len := by
    rw [asciiUpperBytes_length]; rcases hres with ⟨hlen, o, ho, _, hle, _⟩
    have hsz : (st.bytes sBuf.origin).length = o.ext.len := hws sBuf.origin o ho
    simp only [MemState.readSlice, List.length_take, List.length_drop]; omega
  refine X86.Entails.trans (interp_focus_write (L := x86IpmLogic) hw hres hws) (X86.sepConj_mono (X86.Entails.refl _) ?_)
  refine X86.Entails.trans (x86IpmLogic.sepForallT_elim _ (asciiUpperBytes (st.readSlice sBuf))) ?_
  refine X86.Entails.trans (x86IpmLogic.pure_sepConj_intro_left (φ := (asciiUpperBytes (st.readSlice sBuf)).length = len) hLen (X86.Entails.refl _)) ?_
  rw [x86IpmLogic.sepConj_comm]; exact IpmLogic.sepImp_mp (L := x86IpmLogic) _ _

/-- Pure frame preservation for any untouched origin `oid ≠ sBuf.origin` across `x86CtUpperSummary`. -/
theorem x86CtUpper_origins_untouched (st : MemState) (sBuf : Slice) {oid : OriginId} (hne : oid ≠ sBuf.origin) :
    (st.applyCall [true] [sBuf] [asciiUpperBytes (st.readSlice sBuf)] [] []).readOrigin oid = st.readOrigin oid := by
  dsimp only [MemState.applyCall, MemState.applyWrites, MemState.applyConsumed, MemState.applyFresh]
  v4_frame

/-! ## 5. L0 → L1 Connection via `ProofLib.X86.V4.L1Rules` -/

/-- L0 → L1 lifting of body instruction `0x1E: 48 FF C7` (`inc rdi`), preserving `cf`. -/
theorem x86CtUpper_l0_to_l1_incRdi {A : V4Arch X86.SepProp} (ctx : X86L1Ctx A) {basePc : BitVec 64}
    {locMap : X86LocMap} {vRdi : VarId} (hext : ctx.runCfg.prog.externAt? (basePc + 0x1E#64) = none)
    (hRdi : locMap (.gpr .rdi) = some vRdi) :
    incReg64LocMap locMap .rdi (.flag .cf) = (locMap (.flag .cf)).map (· + 8) ∧
    X86L1StepSim ctx (X86.codeAt (basePc + 0x1E#64) x86CtUpperIncRdiBytes) (basePc + 0x1E#64)
      (fun pc' _ _ => pc' = (basePc + 0x1E#64) + 3#64) locMap (incReg64LocMap locMap .rdi) (incReg64Ops vRdi) :=
  l1_rule_inc_reg64 ctx hext (by decide) (by decide) decode_x86CtUpper_incRdi hRdi

/-- L0 → L1 lifting of body instruction `0x21: 48 FF C1` (`inc rcx`), preserving `cf`. -/
theorem x86CtUpper_l0_to_l1_incRcx {A : V4Arch X86.SepProp} (ctx : X86L1Ctx A) {basePc : BitVec 64}
    {locMap : X86LocMap} {vRcx : VarId} (hext : ctx.runCfg.prog.externAt? (basePc + 0x21#64) = none)
    (hRcx : locMap (.gpr .rcx) = some vRcx) :
    incReg64LocMap locMap .rcx (.flag .cf) = (locMap (.flag .cf)).map (· + 8) ∧
    X86L1StepSim ctx (X86.codeAt (basePc + 0x21#64) x86CtUpperIncRcxBytes) (basePc + 0x21#64)
      (fun pc' _ _ => pc' = (basePc + 0x21#64) + 3#64) locMap (incReg64LocMap locMap .rcx) (incReg64Ops vRcx) :=
  l1_rule_inc_reg64 ctx hext (by decide) (by decide) decode_x86CtUpper_incRcx hRcx

/-- L0 → L1 lifting of exit instruction `0x26: C3` (`ret`), loading `[rsp]` and advancing `rsp += 8`. -/
theorem x86CtUpper_l0_to_l1_ret {A : V4Arch X86.SepProp} (ctx : X86L1Ctx A) {basePc : BitVec 64}
    {locMap : X86LocMap} {vRsp : VarId} (hext : ctx.runCfg.prog.externAt? (basePc + 0x26#64) = none)
    (hRsp : locMap (.gpr .rsp) = some vRsp) :
    X86L1StepSim ctx (X86.codeAt (basePc + 0x26#64) x86CtUpperRetBytes) (basePc + 0x26#64)
      (fun pc' _ env' => pc' = (envGet env' 2).as64) locMap (setLocMap (shiftLocMap 3 locMap) (.gpr .rsp) 0)
      [.load .w64 vRsp, .pure (.const .w64 8#64) [], .pure (.bin .add .w64) [vRsp + 2, 0]] :=
  l1_rule_ret ctx hext hRsp

end ProofLib.X86.V4
