/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import Computational.Specifications.MainSecurity.OracleWordRAM
public import Computational.Proofs.WordRAMVM.ISA  -- proof-setup: allow-public-import
public import Computational.Proofs.WordRAM.RamLib.Spec
import Computational.Proofs.WordRAM.RamLib.Run
import Computational.Proofs.WordRAM.RamLib.Instr
import Computational.Proofs.WordRAM.RamLib.Control

/-!
# WordRAMVM Bulk Memory Loops and Boot Loader (`InterpreterBulk`)

Shared VM memory layout (`VMLayout`, `VMStateRel`, `ProgramLoaded`, `CallStackLoaded`),
native `OracleWordRAM` tight loops for all 5 `VMBulkOp`s (`copyFwdProg`, `copyBwdProg`,
`memcpyProg`, `memEqProg`, `memLtProg`) proved via `RamLib.Control.loop_spec` / `ite_spec`
in `≤ 12 * len + 40` native steps, and the algebraic-size `vmBootLoader` loading `fnTable`,
4-word encoded `VMProg` instructions, and control slots `vmBase + 0..13`.
-/

set_option autoImplicit false

namespace Computational.Proofs.WordRAMVM.InterpreterBulk

open OracleComp OracleSpec
open _root_.MainSecurity (BitCodec Fits RAMBinOp RAMCond RAMInstr RAMProgram RAMData RAMCfg
  RAMStep RAMMacros natToBits natFieldBits ramInstrBits ramProgramBits wordsFor packBits
  unpackWords writeWords)
open Computational.Proofs.WordRAMVM.ISA (VMBulkOp VMStopKind VMInstr VMFunc VMProg
  encodeVMInstr instrFitsW encodeVMInstr_fits VMState memCopyRange memEqRange memLtRangeFrom
  memLtRange)
open Computational.Proofs.WordRAM.RamLib.Run (obind obind_pure_some InR)
open Computational.Proofs.WordRAM.RamLib.Spec (CodeSpec BlockSpec BlockAt)
open Computational.Proofs.WordRAM.RamLib.Instr (adv adv_data goto goto_data condHolds spec_const
  spec_copy spec_bin spec_load spec_store)
open Computational.Proofs.WordRAM.RamLib.Control (ite_spec loop_spec loopModel)

public section

/-! ## 1. Registers, Control Slots, Memory Layout, and State Relation -/

/-- Number of fixed VM registers (`0..15`). -/
@[expose] def rVM : Nat := 16

/-- VM register `k < 16` inside `Fin r` (for `16 ≤ r`). -/
@[expose] def vmReg {r : Nat} (hr : 16 ≤ r) (k : Nat) (hk : k < 16) : Fin r :=
  ⟨k, by omega⟩

@[simp] theorem vmReg_eq_iff {r : Nat} (hr : 16 ≤ r) {a b : Nat} (ha : a < 16) (hb : b < 16) :
    vmReg hr a ha = vmReg hr b hb ↔ a = b := by
  simp [vmReg, Fin.ext_iff]

/-- Control slot offsets relative to `vmBase`. -/
@[expose] def slotOffCurFn : Nat := 0
@[expose] def slotOffPC : Nat := 1
@[expose] def slotOffFP : Nat := 2
@[expose] def slotOffHP : Nat := 3
@[expose] def slotOffAdvSite : Nat := 4
@[expose] def slotOffQPtr : Nat := 5
@[expose] def slotOffQLen : Nat := 6
@[expose] def slotOffOutPtr : Nat := 7
@[expose] def slotOffOutLen : Nat := 8
@[expose] def slotOffCSP : Nat := 9
@[expose] def slotOffFnTableBase : Nat := 10
@[expose] def slotOffCodeBase : Nat := 11
@[expose] def slotOffCallStackBase : Nat := 12
@[expose] def slotOffFrameBase : Nat := 13

/-- Fixed VM region offsets relative to `vmBase` (all regions live in Banks `4..15`). -/
structure VMLayout where
  fnTableBase : Nat
  codeBase : Nat
  callStackBase : Nat
  frameBase : Nat
  deriving DecidableEq, Repr

/-- Total number of VM instructions across all functions in `prog`. -/
@[expose] def totalInstrs (prog : VMProg) : Nat :=
  (prog.toList.map Array.size).sum

/-- Word offset of function `fnId` inside the VM code region (`4` words per `VMInstr`). -/
@[expose] def fnStartOff (prog : VMProg) (fnId : Nat) : Nat :=
  ((prog.toList.take fnId).map Array.size).sum * 4

/-- Every instruction in `prog` has word-fitting encoded operands at width `w`. -/
@[expose] def progFitsW (w : Nat) (prog : VMProg) : Prop :=
  ∀ (fnId pc : Nat) (hFn : fnId < prog.size) (hPC : pc < prog[fnId].size),
    instrFitsW w prog[fnId][pc]

/-- Non-overlapping layout of control slots, `fnTable`, `code`, `callStack`, and VM data. -/
structure VMLayout.WellFormed (layout : VMLayout) (prog : VMProg) : Prop where
  fnTable_ge : 16 ≤ layout.fnTableBase
  code_ge : layout.fnTableBase + prog.size ≤ layout.codeBase
  callStack_ge : layout.codeBase + 4 * totalInstrs prog ≤ layout.callStackBase
  frame_ge : layout.callStackBase ≤ layout.frameBase

/-- `prog`'s function table and 4-word encoded instructions are loaded in `mem`. -/
@[expose] def ProgramLoaded (mem : Nat → Nat) (vmBase : Nat) (layout : VMLayout)
    (prog : VMProg) : Prop :=
  (∀ (fnId : Nat) (hFn : fnId < prog.size),
    mem (vmBase + layout.fnTableBase + fnId) = fnStartOff prog fnId) ∧
  (∀ (fnId pc : Nat) (hFn : fnId < prog.size) (hPC : pc < prog[fnId].size),
    let e := encodeVMInstr prog[fnId][pc]
    let addr := vmBase + layout.codeBase + fnStartOff prog fnId + 4 * pc
    mem addr = e.1 ∧ mem (addr + 1) = e.2.1 ∧ mem (addr + 2) = e.2.2.1 ∧ mem (addr + 3) = e.2.2.2)

/-- Call stack `cs` stored upward from `base` as 3-word frames `(retFn, retPC, oldFP)`. -/
@[expose] def CallStackLoaded (mem : Nat → Nat) (base : Nat) : List (Nat × Nat × Nat) → Prop
  | [] => True
  | (fn, pc, fp) :: rest =>
      let idx := 3 * rest.length
      mem (base + idx) = fn ∧
      mem (base + idx + 1) = pc ∧
      mem (base + idx + 2) = fp ∧
      CallStackLoaded mem base rest

/-- Abstraction relation between a mathematical `VMState` and a host `OracleWordRAM` `RAMCfg r`. -/
structure VMStateRel {r : Nat} (vmBase : Nat) (layout : VMLayout) (prog : VMProg)
    (st : VMState) (c : RAMCfg r) : Prop where
  curFn : c.data.mem (vmBase + 0) = st.curFn
  pc : c.data.mem (vmBase + 1) = st.pc
  fp : c.data.mem (vmBase + 2) = st.fp
  hp : c.data.mem (vmBase + 3) = st.hp
  advSite : c.data.mem (vmBase + 4) = st.advSite
  qPtr : c.data.mem (vmBase + 5) = st.qPtr
  qLen : c.data.mem (vmBase + 6) = st.qLen
  outPtr : c.data.mem (vmBase + 7) = st.outPtr
  outLen : c.data.mem (vmBase + 8) = st.outLen
  csp : c.data.mem (vmBase + 9) = 3 * st.callStack.length
  fnTableSlot : c.data.mem (vmBase + 10) = layout.fnTableBase
  codeSlot : c.data.mem (vmBase + 11) = layout.codeBase
  callStackSlot : c.data.mem (vmBase + 12) = layout.callStackBase
  frameSlot : c.data.mem (vmBase + 13) = layout.frameBase
  progLoaded : ProgramLoaded c.data.mem vmBase layout prog
  stackLoaded : CallStackLoaded c.data.mem (vmBase + layout.callStackBase) st.callStack
  dataMem : ∀ a, c.data.mem (vmBase + layout.frameBase + a) = st.mem a
  bank0Mem : ∀ a, a < vmBase → c.data.mem a = st.bank0 a
  queriesEq : c.queries = st.queries

/-- Macro-free predicate on native `RAMProgram r`. -/
@[expose] def MacroFree {r : Nat} (p : RAMProgram r) : Prop :=
  ∀ ins ∈ p, ∀ id ptr len out outLen, ins ≠ .macro id ptr len out outLen

theorem list_take_add_le_sum (xs : List Nat) (i : Nat) (hi : i < xs.length) :
    (xs.take i).sum + xs[i] ≤ xs.sum := by
  induction xs generalizing i with
  | nil => simp at hi
  | cons x xs ih =>
      cases i with
      | zero => simp
      | succ i =>
          simp only [List.take_succ_cons, List.sum_cons, List.getElem_cons_succ]
          have := ih i (by simpa using hi)
          omega

theorem fnStartOff_add_le_total (prog : VMProg) {fnId pc : Nat}
    (hFn : fnId < prog.size) (hPC : pc < prog[fnId].size) :
    fnStartOff prog fnId + 4 * pc + 4 ≤ 4 * totalInstrs prog := by
  have hlen : fnId < (prog.toList.map Array.size).length := by simp [hFn]
  have hsum := list_take_add_le_sum (prog.toList.map Array.size) fnId hlen
  have htake : (prog.toList.map Array.size).take fnId = (prog.toList.take fnId).map Array.size := by
    rw [List.map_take]
  have hget : (prog.toList.map Array.size)[fnId]'hlen = prog[fnId].size := by simp
  rw [htake, hget] at hsum
  unfold fnStartOff totalInstrs
  omega

theorem fnStartOff_le_total (prog : VMProg) (fnId : Nat) :
    fnStartOff prog fnId ≤ 4 * totalInstrs prog := by
  unfold fnStartOff totalInstrs
  have hsub : ((prog.toList.take fnId).map Array.size).sum ≤
      (prog.toList.map Array.size).sum := by
    have hsplit : prog.toList = prog.toList.take fnId ++ prog.toList.drop fnId :=
      (List.take_append_drop fnId prog.toList).symm
    conv_rhs => rw [hsplit, List.map_append, List.sum_append]
    omega
  omega

theorem programLoaded_congr {m₁ m₂ : Nat → Nat} {vmBase : Nat} {layout : VMLayout} {prog : VMProg}
    (hWF : layout.WellFormed prog) (hL : ProgramLoaded m₁ vmBase layout prog)
    (hEq : ∀ a, vmBase + layout.fnTableBase ≤ a → a < vmBase + layout.callStackBase → m₂ a = m₁ a) :
    ProgramLoaded m₂ vmBase layout prog := by
  rcases hL with ⟨hFn, hCode⟩
  refine ⟨fun fnId hf => ?_, fun fnId pc hf hp => ?_⟩
  · rw [hEq _ (by omega) (by have := hWF.code_ge; have := hWF.callStack_ge; omega)]
    exact hFn fnId hf
  · have hbound := fnStartOff_add_le_total prog hf hp
    have hlo := hWF.code_ge
    have hhi := hWF.callStack_ge
    rcases hCode fnId pc hf hp with ⟨h0, h1, h2, h3⟩
    exact ⟨by rw [hEq _ (by omega) (by omega)]; exact h0,
      by rw [hEq _ (by omega) (by omega)]; exact h1,
      by rw [hEq _ (by omega) (by omega)]; exact h2,
      by rw [hEq _ (by omega) (by omega)]; exact h3⟩

theorem callStackLoaded_congr {m₁ m₂ : Nat → Nat} {base : Nat} {cs : List (Nat × Nat × Nat)}
    (hL : CallStackLoaded m₁ base cs)
    (hEq : ∀ a, base ≤ a → a < base + 3 * cs.length → m₂ a = m₁ a) :
    CallStackLoaded m₂ base cs := by
  induction cs with
  | nil => trivial
  | cons hd tl ih =>
      rcases hd with ⟨fn, pc, fp⟩
      rcases hL with ⟨h0, h1, h2, htl⟩
      refine ⟨?_, ?_, ?_, ih htl fun a ha1 ha2 => hEq a ha1 (by simp; omega)⟩
      · rw [hEq _ (by omega) (by simp)]; exact h0
      · rw [hEq _ (by omega) (by simp; omega)]; exact h1
      · rw [hEq _ (by omega) (by simp; omega)]; exact h2

/-! ## 2. Algebraic `natFieldBits` and `ramProgramBits` Lemmas -/

theorem natToBits_length_le_of_lt_pow : ∀ {k n : Nat}, n < 2 ^ k → (natToBits n).length ≤ k
  | 0, n, h => by
      have : n = 0 := by omega
      subst this; simp [natToBits]
  | k + 1, 0, _ => by simp [natToBits]
  | k + 1, n + 1, h => by
      simp only [natToBits, List.length_cons]
      have hdiv : (n + 1) / 2 < 2 ^ k := by rw [Nat.pow_succ'] at h; omega
      have ih := natToBits_length_le_of_lt_pow hdiv
      omega

theorem natFieldBits_le_of_lt_pow {n k : Nat} (h : n < 2 ^ k) :
    natFieldBits n ≤ 2 * k + 2 := by
  unfold natFieldBits; have := natToBits_length_le_of_lt_pow h; omega

theorem natToBits_length_mono :
    ∀ {a b : Nat}, a ≤ b → (natToBits a).length ≤ (natToBits b).length
  | 0, _, _ => by simp [natToBits]
  | _ + 1, 0, h => by omega
  | a + 1, b + 1, h => by
      simp only [natToBits, List.length_cons]
      have ih := natToBits_length_mono (a := (a + 1) / 2) (b := (b + 1) / 2) (by omega)
      omega

theorem natFieldBits_mono {a b : Nat} (h : a ≤ b) : natFieldBits a ≤ natFieldBits b := by
  unfold natFieldBits; have := natToBits_length_mono h; omega

theorem natFieldBits_le_10_of_lt_16 {n : Nat} (h : n < 16) : natFieldBits n ≤ 10 :=
  natFieldBits_le_of_lt_pow (k := 4) (by omega)

theorem sum_ramInstrBits_le {r : Nat} (p : RAMProgram r) (M : Nat)
    (h : ∀ ins ∈ p, ramInstrBits ins ≤ M) :
    (p.map ramInstrBits).sum ≤ p.length * M := by
  induction p with
  | nil => simp
  | cons hd tl ih =>
      simp only [List.map_cons, List.sum_cons, List.length_cons]
      have h1 : ramInstrBits hd ≤ M := h hd (by simp)
      have h2 := ih (fun x hx => h x (by simp [hx]))
      rw [Nat.add_mul, Nat.one_mul]; omega

theorem macroFree_append {r : Nat} {p₁ p₂ : RAMProgram r}
    (h₁ : MacroFree p₁) (h₂ : MacroFree p₂) : MacroFree (p₁ ++ p₂) := by
  intro ins hmem
  rcases List.mem_append.1 hmem with hm | hm
  · exact h₁ ins hm
  · exact h₂ ins hm

/-! ## 3. Deterministic `BlockSpec` Composition Helpers -/

section DetHelpers

variable {ι : Type} {spec : OracleSpec ι}
  [BitCodec spec.Domain] [BitCodec (Σ q : spec.Domain, spec.Range q)]
  {r : Nat}

/-- Consequence rule tailored to `BlockSpec` (keeps entry/exit `pc` obligations automatic). -/
theorem blockSpec_mono {w : Nat} {M : RAMMacros} {p : RAMProgram r} {o l t t' : Nat}
    {Pre Pre' : RAMCfg r → Prop} {Post Post' : RAMCfg r → RAMCfg r → Prop}
    {f : RAMCfg r → OracleComp (unifSpec + spec) (Option (RAMCfg r))}
    (h : BlockSpec (spec := spec) w M p o l Pre Post t f)
    (hPre : ∀ c, c.pc = o → Pre' c → Pre c)
    (hPost : ∀ c c', c.pc = o → Pre' c → c'.pc = o + l → Post c c' → Post' c c')
    (ht : t ≤ t') :
    BlockSpec (spec := spec) w M p o l Pre' Post' t' f :=
  h.mono (fun c ⟨hpc, hp⟩ => ⟨hpc, hPre c hpc hp⟩)
    (fun c c' ⟨hpc, hp⟩ ⟨hpc', hq⟩ => ⟨hpc', hPost c c' hpc hp hpc' hq⟩) ht

theorem blockSpec_det_post {w : Nat} {M : RAMMacros} {p : RAMProgram r} {o l t : Nat}
    {Pre : RAMCfg r → Prop} {Post : RAMCfg r → RAMCfg r → Prop} {g : RAMCfg r → RAMCfg r}
    (h : BlockSpec (spec := spec) w M p o l Pre Post t (fun c => pure (some (g c)))) :
    BlockSpec (spec := spec) w M p o l Pre (fun c c' => c' = g c ∧ Post c c') t
      (fun c => pure (some (g c))) where
  run := h.run
  post c hc c' hc' := by
    have h1 := h.post c hc c' hc'
    simp only [support_pure, Set.mem_singleton_iff, Option.some.injEq] at hc'
    exact ⟨⟨h1.1.1, hc', h1.1.2⟩, h1.2⟩

theorem blockSpec_seqDet {w : Nat} {M : RAMMacros} {p : RAMProgram r} {o la lb tA tB : Nat}
    {PreA PreB : RAMCfg r → Prop} {fA fB : RAMCfg r → RAMCfg r}
    (hA : BlockSpec (spec := spec) w M p o la PreA (fun c c' => c' = fA c) tA
      (fun c => pure (some (fA c))))
    (hB : BlockSpec (spec := spec) w M p (o + la) lb PreB (fun c c' => c' = fB c) tB
      (fun c => pure (some (fB c))))
    (hmid : ∀ c, c.pc = o → PreA c → (fA c).pc = o + la → PreB (fA c)) :
    BlockSpec (spec := spec) w M p o (la + lb) PreA (fun c c' => c' = fB (fA c)) (tA + tB)
      (fun c => pure (some (fB (fA c)))) := by
  have h := hA.seq hB (fun c c' hpc hPA hpc' hEq => hEq ▸ hmid c hpc hPA (hEq ▸ hpc'))
  refine blockSpec_mono (h.congr_f (fun c _ => by simp [obind_pure_some]))
    (fun _ _ h => h) (by rintro c c'' _ _ _ ⟨c', rfl, rfl⟩; rfl) le_rfl

private def loopIter (o e : Nat) (g : RAMCfg r → RAMCfg r) : Nat → RAMCfg r → RAMCfg r
  | 0, c => goto c e
  | k + 1, c => loopIter o e g k (goto (g (goto c (o + 1))) o)

omit [BitCodec spec.Domain] [BitCodec (Σ q : spec.Domain, spec.Range q)] in
private theorem loopModel_eq_loopIter (o e : Nat) (g : RAMCfg r → RAMCfg r) :
    ∀ (k : Nat) (c : RAMCfg r),
      loopModel (spec := spec) o e (fun c => pure (some (g c))) k c =
        pure (some (loopIter o e g k c))
  | 0, _ => rfl
  | k + 1, c => by
      simp only [loopModel, obind_pure_some, loopIter]
      exact loopModel_eq_loopIter o e g k _

private theorem loopIter_queries (o e : Nat) (g : RAMCfg r → RAMCfg r)
    (hg : ∀ c, (g c).queries = c.queries) :
    ∀ (k : Nat) (c : RAMCfg r), (loopIter o e g k c).queries = c.queries
  | 0, _ => rfl
  | k + 1, c => by
      simp only [loopIter]
      rw [loopIter_queries o e g hg k]
      simp [hg]

end DetHelpers

/-! ## 4. Native Bulk Memory Loops (`copyFwd`, `copyBwd`, `memcpy`, `memEq`, `memLt`) -/

section BulkLoops

variable {ι : Type} {spec : OracleSpec ι}
  [BitCodec spec.Domain] [BitCodec (Σ q : spec.Domain, spec.Range q)]

/-! ### 4a. Forward Copy Loop (`copyFwdProg`) -/

/-- Forward range copy loop: copies `mem[r7 .. r7 + r8)` into `mem[r6 .. r6 + r8)`.
Uses scratch `r9..r12`; preserves `r0..r8, r13..r15` and all registers `≥ 16`. Length `9`. -/
@[expose] def copyFwdProg {r : Nat} (hr : 16 ≤ r) (o : Nat) : RAMProgram r :=
  let rDst := vmReg hr 6 (by omega)
  let rSrc := vmReg hr 7 (by omega)
  let rLen := vmReg hr 8 (by omega)
  let rIdx := vmReg hr 9 (by omega)
  let rAddr := vmReg hr 10 (by omega)
  let rVal := vmReg hr 11 (by omega)
  let rOne := vmReg hr 12 (by omega)
  [ .const rIdx 0
  , .const rOne 1
  , .branch (.eq rIdx rLen) (o + 9)
  , .bin .add rAddr rSrc rIdx
  , .load rVal rAddr
  , .bin .add rAddr rDst rIdx
  , .store rAddr rVal
  , .bin .add rIdx rIdx rOne
  , .jump (o + 2) ]

theorem copyFwdProg_length {r : Nat} (hr : 16 ≤ r) (o : Nat) :
    (copyFwdProg hr o).length = 9 := rfl

theorem copyFwdProg_macroFree {r : Nat} (hr : 16 ≤ r) (o : Nat) :
    MacroFree (copyFwdProg hr o) := by
  intro ins hmem
  simp only [copyFwdProg, List.mem_cons, List.not_mem_nil, or_false] at hmem
  rcases hmem with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp

theorem copyFwdProg_instrBits {r : Nat} (hr : 16 ≤ r) {o : Nat} (ho : o + 9 < 2 ^ 64) :
    ∀ ins ∈ copyFwdProg hr o, ramInstrBits ins ≤ 200 := by
  intro ins hmem
  have h10 : ∀ k (hk : k < 16), natFieldBits (vmReg hr k hk).val ≤ 10 :=
    fun k hk => natFieldBits_le_10_of_lt_16 hk
  have ho2 : natFieldBits (o + 2) ≤ 130 := natFieldBits_le_of_lt_pow (k := 64) (by omega)
  have ho9 : natFieldBits (o + 9) ≤ 130 := natFieldBits_le_of_lt_pow (k := 64) (by omega)
  have h0b : natFieldBits 0 ≤ 10 := natFieldBits_le_10_of_lt_16 (by omega)
  have h1b : natFieldBits 1 ≤ 10 := natFieldBits_le_10_of_lt_16 (by omega)
  simp only [copyFwdProg, List.mem_cons, List.not_mem_nil, or_false] at hmem
  rcases hmem with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
    simp only [ramInstrBits] <;>
    have := h10 6 (by omega) <;> have := h10 7 (by omega) <;> have := h10 8 (by omega) <;>
    have := h10 9 (by omega) <;> have := h10 10 (by omega) <;> have := h10 11 (by omega) <;>
    have := h10 12 (by omega) <;> omega

private theorem memCopyRange_zero (m0 : Nat → Nat) (dst src : Nat) :
    memCopyRange m0 m0 dst src 0 = m0 := by
  funext a; unfold memCopyRange; split_ifs with h <;> [omega; rfl]

private theorem memCopyRange_step_fwd (m0 : Nat → Nat) (dst src i : Nat)
    (hnd : dst ≤ src ∨ src + (i + 1) ≤ dst) :
    Function.update (memCopyRange m0 m0 dst src i) (dst + i)
      (memCopyRange m0 m0 dst src i (src + i)) = memCopyRange m0 m0 dst src (i + 1) := by
  funext a
  have hsrc : memCopyRange m0 m0 dst src i (src + i) = m0 (src + i) := by
    unfold memCopyRange; split_ifs with h <;> [omega; rfl]
  rw [hsrc]
  by_cases ha : a = dst + i
  · subst ha
    simp only [Function.update_self, memCopyRange]
    have hc : dst ≤ dst + i ∧ dst + i < dst + (i + 1) := by omega
    simp [hc]
  · simp only [Function.update_of_ne ha, memCopyRange]
    split_ifs with h1 h2 <;> first | rfl | omega

/-- Exact deterministic `BlockSpec` for `copyFwdProg` when `dst ≤ src ∨ src + len ≤ dst`.
Runs in `7 * len + 3` native steps. -/
theorem copyFwdProg_spec {r : Nat} (hr : 16 ≤ r) {w : Nat} (hw : 2 ≤ w) {M : RAMMacros}
    {p : RAMProgram r} {o : Nat} (hBlk : BlockAt p o (copyFwdProg hr o))
    (m0 : Nat → Nat) (regs0 : Fin r → Nat) (dst src len : Nat)
    (hFitDst : Fits w (dst + len)) (hFitSrc : Fits w (src + len))
    (hSafe : dst ≤ src ∨ src + len ≤ dst) :
    ∃ g : RAMCfg r → RAMCfg r, BlockSpec (spec := spec) w M p o 9
      (fun c => c.data.mem = m0 ∧ c.data.regs = regs0 ∧
        regs0 (vmReg hr 6 (by omega)) = dst ∧
        regs0 (vmReg hr 7 (by omega)) = src ∧
        regs0 (vmReg hr 8 (by omega)) = len)
      (fun c c' => c' = g c ∧ c'.data.mem = memCopyRange m0 m0 dst src len ∧
        c'.queries = c.queries ∧
        (∀ i : Fin r, (i.val < 9 ∨ 13 ≤ i.val) → c'.data.regs i = regs0 i))
      (7 * len + 3) (fun c => pure (some (g c))) := by
  have h1fit : Fits w 1 := by
    simp only [Fits]; have := Nat.pow_le_pow_right (by omega : 1 ≤ 2) hw; omega
  have h0fit : Fits w 0 := by simp only [Fits]; exact Nat.two_pow_pos w
  have hg : ∀ i (hi : i < 9), p[o + i]? = some (copyFwdProg hr o)[i] := fun i hi => hBlk.get hi
  let r6 := vmReg hr 6 (by omega)
  let r7 := vmReg hr 7 (by omega)
  let r8 := vmReg hr 8 (by omega)
  let r9 := vmReg hr 9 (by omega)
  let r10 := vmReg hr 10 (by omega)
  let r11 := vmReg hr 11 (by omega)
  let r12 := vmReg hr 12 (by omega)
  let step0 : RAMCfg r → RAMCfg r := fun c => adv c (c.data.set r9 0) c.touched
  let step1 : RAMCfg r → RAMCfg r := fun c => adv c (c.data.set r12 1) c.touched
  let b0 : RAMCfg r → RAMCfg r := fun c =>
    adv c (c.data.set r10 (c.data.regs r7 + c.data.regs r9)) c.touched
  let b1 : RAMCfg r → RAMCfg r := fun c =>
    adv c (c.data.set r11 (c.data.mem (c.data.regs r10))) (insert (c.data.regs r10) c.touched)
  let b2 : RAMCfg r → RAMCfg r := fun c =>
    adv c (c.data.set r10 (c.data.regs r6 + c.data.regs r9)) c.touched
  let b3 : RAMCfg r → RAMCfg r := fun c =>
    adv c ⟨c.data.regs, Function.update c.data.mem (c.data.regs r10) (c.data.regs r11)⟩
      (insert (c.data.regs r10) c.touched)
  let b4 : RAMCfg r → RAMCfg r := fun c =>
    adv c (c.data.set r9 (c.data.regs r9 + c.data.regs r12)) c.touched
  let bodyG : RAMCfg r → RAMCfg r := fun c => b4 (b3 (b2 (b1 (b0 c))))
  let gFull : RAMCfg r → RAMCfg r := fun c => loopIter (o + 2) (o + 9) bodyG len (step1 (step0 c))
  refine ⟨gFull, ?_⟩
  let Inv : Nat → RAMCfg r → Prop := fun k c =>
    k ≤ len ∧ c.data.regs r6 = dst ∧ c.data.regs r7 = src ∧ c.data.regs r8 = len ∧
    c.data.regs r9 = len - k ∧ c.data.regs r12 = 1 ∧
    c.data.mem = memCopyRange m0 m0 dst src (len - k) ∧
    (∀ i : Fin r, (i.val < 9 ∨ 13 ≤ i.val) → c.data.regs i = regs0 i)
  have h01 := blockSpec_seqDet
    (spec_const (spec := spec) (w := w) (M := M) r9 0 (hg 0 (by omega)) h0fit)
    (spec_const (spec := spec) (w := w) (M := M) r12 1 (hg 1 (by omega)) h1fit)
    (fun _ _ _ _ => trivial)
  have hBody : ∀ k, BlockSpec (spec := spec) w M p (o + 3) 5
      (Inv (k + 1)) (fun _ c' => Inv k c') 5 (fun c => pure (some (bodyG c))) := by
    intro k
    have s0 := blockSpec_mono (spec_bin (spec := spec) (w := w) (M := M) .add r10 r7 r9 (hg 3 (by omega)))
      (Pre' := Inv (k + 1))
      (fun c _ hc => by rcases hc with ⟨hk, _, h7, _, h9, _, _, _⟩; simp [RAMBinOp.eval, h7, h9, Fits] at hFitSrc ⊢; omega)
      (fun _ _ _ _ _ h => h) le_rfl
    have s01 := blockSpec_seqDet s0
      (spec_load (spec := spec) (w := w) (M := M) r11 r10 (hg 4 (by omega)))
      (fun _ _ _ _ => trivial)
    have s012 := blockSpec_seqDet s01
      (spec_bin (spec := spec) (w := w) (M := M) .add r10 r6 r9 (hg 5 (by omega)))
      (fun c _ hc _ => by
        rcases hc with ⟨hk, h6, _, _, h9, _, _, _⟩
        simp [RAMData.set, RAMBinOp.eval, r6, r9, r10, r11, h6, h9, Fits] at hFitDst ⊢
        omega)
    have s0123 := blockSpec_seqDet s012
      (spec_store (spec := spec) (w := w) (M := M) r10 r11 (hg 6 (by omega)))
      (fun _ _ _ _ => trivial)
    have sAll := blockSpec_seqDet s0123
      (spec_bin (spec := spec) (w := w) (M := M) .add r9 r9 r12 (hg 7 (by omega)))
      (fun c _ hc _ => by
        rcases hc with ⟨hk, _, _, _, h9, h12, _, _⟩
        simp [RAMData.set, RAMBinOp.eval, Function.update_apply, r9, r10, r11, r12, h9, h12, Fits] at hFitDst ⊢
        omega)
    refine blockSpec_mono sAll (fun _ _ h => h) ?_ le_rfl
    rintro c _ _ hc _ rfl
    rcases hc with ⟨hk, h6, h7, h8, h9, h12, hmem, hregs⟩
    refine ⟨by omega, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · simp [RAMData.set, Function.update_apply, r6, r9, r10, r11, h6]
    · simp [RAMData.set, Function.update_apply, r7, r9, r10, r11, h7]
    · simp [RAMData.set, Function.update_apply, r8, r9, r10, r11, h8]
    · simp [RAMData.set, RAMBinOp.eval, Function.update_apply, r9, r10, r11, r12, h9, h12]; omega
    · simp [RAMData.set, Function.update_apply, r9, r10, r11, r12, h12]
    · simp only [adv_data, RAMData.set, RAMBinOp.eval, Function.update_apply,
        r6, r7, r9, r10, r11, vmReg_eq_iff, Nat.reduceEqDiff, ite_true, ite_false, h6, h7, h9, hmem]
      have hidx : len - k = len - (k + 1) + 1 := by omega
      rw [hidx]
      exact memCopyRange_step_fwd m0 dst src (len - (k + 1)) (by rcases hSafe with h | h <;> omega)
    · intro i hi
      have hne9 : i ≠ r9 := fun h => by rw [h] at hi; simp [r9, vmReg] at hi
      have hne10 : i ≠ r10 := fun h => by rw [h] at hi; simp [r10, vmReg] at hi
      have hne11 : i ≠ r11 := fun h => by rw [h] at hi; simp [r11, vmReg] at hi
      simp only [adv_data, RAMData.set,
        Function.update_of_ne hne9, Function.update_of_ne hne10, Function.update_of_ne hne11]
      exact hregs i hi
  have hLoop := blockSpec_det_post <|
    (loop_spec (spec := spec) (w := w) (M := M) (p := p) (o := o + 2) (lb := 5) (tB := 5)
      (.eq r9 r8) Inv (hg 2 (by omega)) (hg 8 (by omega))
      (fun _ _ _ h => h)
      (fun c _ hc => by rcases hc with ⟨_, _, _, h8, h9, _, _, _⟩; simp [condHolds, h8, h9])
      (fun k c _ hc => by
        rcases hc with ⟨hk, _, _, h8, h9, _, _, _⟩
        simp only [condHolds, h8, h9, decide_eq_false_iff_not]; omega)
      hBody len).congr_f (fun c _ => loopModel_eq_loopIter (o + 2) (o + 9) bodyG len c)
  have hSeq := (blockSpec_mono h01 (Pre' := fun c => c.data.mem = m0 ∧ c.data.regs = regs0 ∧
      regs0 r6 = dst ∧ regs0 r7 = src ∧ regs0 r8 = len)
    (fun _ _ _ => trivial) (fun _ _ _ _ _ h => h) le_rfl).seq hLoop (by
      rintro c _ _ ⟨hm, hr0, h6, h7, h8⟩ _ rfl
      refine ⟨le_rfl, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
      · simp [RAMData.set, r6, r9, r12, hr0, h6]
      · simp [RAMData.set, r7, r9, r12, hr0, h7]
      · simp [RAMData.set, r8, r9, r12, hr0, h8]
      · simp [RAMData.set, r9, r12]
      · simp [RAMData.set, r9, r12]
      · simp [RAMData.set, hm, memCopyRange_zero]
      · intro i hi
        have hne9 : i ≠ r9 := fun h => by rw [h] at hi; simp [r9, vmReg] at hi
        have hne12 : i ≠ r12 := fun h => by rw [h] at hi; simp [r12, vmReg] at hi
        simp [RAMData.set, Function.update_of_ne hne9, Function.update_of_ne hne12, hr0])
  have hqIter : ∀ c, (gFull c).queries = c.queries := fun c => by
    dsimp only [gFull]
    rw [loopIter_queries (o + 2) (o + 9) bodyG (fun _ => rfl)]; rfl
  refine blockSpec_mono (hSeq.congr_f (fun c _ => by dsimp only [gFull, step0, step1]; rw [obind_pure_some]))
    (fun _ _ h => h) ?_ (by omega)
  rintro c c' _ _ _ ⟨_, rfl, rfl, hinv⟩
  rcases hinv with ⟨_, _, _, _, _, _, hmem, hregs⟩
  exact ⟨rfl, by simpa using hmem, hqIter c, hregs⟩

/-! ### 4b. Backward Copy Loop (`copyBwdProg`) -/

/-- Backward range copy loop: copies `mem[r7 .. r7 + r8)` into `mem[r6 .. r6 + r8)` from
`len - 1` down to `0` (safe whenever `src < dst`). Uses scratch `r9..r12`; preserves
`r0..r8, r13..r15` and all registers `≥ 16`. Length `9`. -/
@[expose] def copyBwdProg {r : Nat} (hr : 16 ≤ r) (o : Nat) : RAMProgram r :=
  let rDst := vmReg hr 6 (by omega)
  let rSrc := vmReg hr 7 (by omega)
  let rLen := vmReg hr 8 (by omega)
  let rIdx := vmReg hr 9 (by omega)
  let rAddr := vmReg hr 10 (by omega)
  let rVal := vmReg hr 11 (by omega)
  let rOne := vmReg hr 12 (by omega)
  [ .copy rIdx rLen
  , .const rOne 1
  , .branch (.lt rIdx rOne) (o + 9)
  , .bin .sub rIdx rIdx rOne
  , .bin .add rAddr rSrc rIdx
  , .load rVal rAddr
  , .bin .add rAddr rDst rIdx
  , .store rAddr rVal
  , .jump (o + 2) ]

theorem copyBwdProg_length {r : Nat} (hr : 16 ≤ r) (o : Nat) :
    (copyBwdProg hr o).length = 9 := rfl

theorem copyBwdProg_macroFree {r : Nat} (hr : 16 ≤ r) (o : Nat) :
    MacroFree (copyBwdProg hr o) := by
  intro ins hmem
  simp only [copyBwdProg, List.mem_cons, List.not_mem_nil, or_false] at hmem
  rcases hmem with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp

theorem copyBwdProg_instrBits {r : Nat} (hr : 16 ≤ r) {o : Nat} (ho : o + 9 < 2 ^ 64) :
    ∀ ins ∈ copyBwdProg hr o, ramInstrBits ins ≤ 200 := by
  intro ins hmem
  have h10 : ∀ k (hk : k < 16), natFieldBits (vmReg hr k hk).val ≤ 10 :=
    fun k hk => natFieldBits_le_10_of_lt_16 hk
  have ho2 : natFieldBits (o + 2) ≤ 130 := natFieldBits_le_of_lt_pow (k := 64) (by omega)
  have ho9 : natFieldBits (o + 9) ≤ 130 := natFieldBits_le_of_lt_pow (k := 64) (by omega)
  have h1b : natFieldBits 1 ≤ 10 := natFieldBits_le_10_of_lt_16 (by omega)
  simp only [copyBwdProg, List.mem_cons, List.not_mem_nil, or_false] at hmem
  rcases hmem with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
    simp only [ramInstrBits] <;>
    have := h10 6 (by omega) <;> have := h10 7 (by omega) <;> have := h10 8 (by omega) <;>
    have := h10 9 (by omega) <;> have := h10 10 (by omega) <;> have := h10 11 (by omega) <;>
    have := h10 12 (by omega) <;> omega

private theorem memCopyRange_step_bwd (m0 : Nat → Nat) (dst src len k : Nat)
    (hsrcLt : src < dst) (hk : k < len) :
    Function.update (memCopyRange m0 m0 (dst + (k + 1)) (src + (k + 1)) (len - (k + 1))) (dst + k)
      (memCopyRange m0 m0 (dst + (k + 1)) (src + (k + 1)) (len - (k + 1)) (src + k)) =
    memCopyRange m0 m0 (dst + k) (src + k) (len - k) := by
  funext a
  have hsrc : memCopyRange m0 m0 (dst + (k + 1)) (src + (k + 1)) (len - (k + 1)) (src + k) =
      m0 (src + k) := by
    unfold memCopyRange; split_ifs with h <;> [omega; rfl]
  rw [hsrc]
  by_cases ha : a = dst + k
  · subst ha
    simp only [Function.update_self, memCopyRange]
    have hc : dst + k ≤ dst + k ∧ dst + k < dst + k + (len - k) := by omega
    simp [hc]
  · simp only [Function.update_of_ne ha, memCopyRange]
    split_ifs with h1 h2
    · congr 1; omega
    · omega
    · omega
    · rfl

/-- Exact deterministic `BlockSpec` for `copyBwdProg` when `src < dst`.
Runs in `7 * len + 3` native steps. -/
theorem copyBwdProg_spec {r : Nat} (hr : 16 ≤ r) {w : Nat} (hw : 2 ≤ w) {M : RAMMacros}
    {p : RAMProgram r} {o : Nat} (hBlk : BlockAt p o (copyBwdProg hr o))
    (m0 : Nat → Nat) (regs0 : Fin r → Nat) (dst src len : Nat)
    (hFitDst : Fits w (dst + len)) (hFitSrc : Fits w (src + len))
    (hSrcLt : src < dst) :
    ∃ g : RAMCfg r → RAMCfg r, BlockSpec (spec := spec) w M p o 9
      (fun c => c.data.mem = m0 ∧ c.data.regs = regs0 ∧
        regs0 (vmReg hr 6 (by omega)) = dst ∧
        regs0 (vmReg hr 7 (by omega)) = src ∧
        regs0 (vmReg hr 8 (by omega)) = len)
      (fun c c' => c' = g c ∧ c'.data.mem = memCopyRange m0 m0 dst src len ∧
        c'.queries = c.queries ∧
        (∀ i : Fin r, (i.val < 9 ∨ 13 ≤ i.val) → c'.data.regs i = regs0 i))
      (7 * len + 3) (fun c => pure (some (g c))) := by
  have h1fit : Fits w 1 := by
    simp only [Fits]; have := Nat.pow_le_pow_right (by omega : 1 ≤ 2) hw; omega
  have hg : ∀ i (hi : i < 9), p[o + i]? = some (copyBwdProg hr o)[i] := fun i hi => hBlk.get hi
  let r6 := vmReg hr 6 (by omega)
  let r7 := vmReg hr 7 (by omega)
  let r8 := vmReg hr 8 (by omega)
  let r9 := vmReg hr 9 (by omega)
  let r10 := vmReg hr 10 (by omega)
  let r11 := vmReg hr 11 (by omega)
  let r12 := vmReg hr 12 (by omega)
  let step0 : RAMCfg r → RAMCfg r := fun c => adv c (c.data.set r9 (c.data.regs r8)) c.touched
  let step1 : RAMCfg r → RAMCfg r := fun c => adv c (c.data.set r12 1) c.touched
  let b0 : RAMCfg r → RAMCfg r := fun c =>
    adv c (c.data.set r9 (c.data.regs r9 - c.data.regs r12)) c.touched
  let b1 : RAMCfg r → RAMCfg r := fun c =>
    adv c (c.data.set r10 (c.data.regs r7 + c.data.regs r9)) c.touched
  let b2 : RAMCfg r → RAMCfg r := fun c =>
    adv c (c.data.set r11 (c.data.mem (c.data.regs r10))) (insert (c.data.regs r10) c.touched)
  let b3 : RAMCfg r → RAMCfg r := fun c =>
    adv c (c.data.set r10 (c.data.regs r6 + c.data.regs r9)) c.touched
  let b4 : RAMCfg r → RAMCfg r := fun c =>
    adv c ⟨c.data.regs, Function.update c.data.mem (c.data.regs r10) (c.data.regs r11)⟩
      (insert (c.data.regs r10) c.touched)
  let bodyG : RAMCfg r → RAMCfg r := fun c => b4 (b3 (b2 (b1 (b0 c))))
  let gFull : RAMCfg r → RAMCfg r := fun c => loopIter (o + 2) (o + 9) bodyG len (step1 (step0 c))
  refine ⟨gFull, ?_⟩
  let Inv : Nat → RAMCfg r → Prop := fun k c =>
    k ≤ len ∧ c.data.regs r6 = dst ∧ c.data.regs r7 = src ∧ c.data.regs r8 = len ∧
    c.data.regs r9 = k ∧ c.data.regs r12 = 1 ∧
    c.data.mem = memCopyRange m0 m0 (dst + k) (src + k) (len - k) ∧
    (∀ i : Fin r, (i.val < 9 ∨ 13 ≤ i.val) → c.data.regs i = regs0 i)
  have h01 := blockSpec_seqDet
    (spec_copy (spec := spec) (w := w) (M := M) r9 r8 (hg 0 (by omega)))
    (spec_const (spec := spec) (w := w) (M := M) r12 1 (hg 1 (by omega)) h1fit)
    (fun _ _ _ _ => trivial)
  have hBody : ∀ k, BlockSpec (spec := spec) w M p (o + 3) 5
      (Inv (k + 1)) (fun _ c' => Inv k c') 5 (fun c => pure (some (bodyG c))) := by
    intro k
    have s0 := blockSpec_mono (spec_bin (spec := spec) (w := w) (M := M) .sub r9 r9 r12 (hg 3 (by omega)))
      (Pre' := Inv (k + 1))
      (fun c _ hc => by
        rcases hc with ⟨hk, _, _, _, h9, h12, _, _⟩
        simp only [RAMBinOp.eval, h9, h12, Fits] at hFitDst ⊢; omega)
      (fun _ _ _ _ _ h => h) le_rfl
    have s01 := blockSpec_seqDet s0
      (spec_bin (spec := spec) (w := w) (M := M) .add r10 r7 r9 (hg 4 (by omega)))
      (fun c _ hc _ => by
        rcases hc with ⟨hk, _, h7, _, h9, h12, _, _⟩
        simp [RAMData.set, RAMBinOp.eval, r7, r9, h7, h9, h12, Fits] at hFitSrc ⊢
        omega)
    have s012 := blockSpec_seqDet s01
      (spec_load (spec := spec) (w := w) (M := M) r11 r10 (hg 5 (by omega)))
      (fun _ _ _ _ => trivial)
    have s0123 := blockSpec_seqDet s012
      (spec_bin (spec := spec) (w := w) (M := M) .add r10 r6 r9 (hg 6 (by omega)))
      (fun c _ hc _ => by
        rcases hc with ⟨hk, h6, _, _, h9, h12, _, _⟩
        simp [RAMData.set, RAMBinOp.eval, Function.update_apply, r6, r9, r10, r11, h6, h9, h12, Fits] at hFitDst ⊢
        omega)
    have sAll := blockSpec_seqDet s0123
      (spec_store (spec := spec) (w := w) (M := M) r10 r11 (hg 7 (by omega)))
      (fun _ _ _ _ => trivial)
    refine blockSpec_mono sAll (fun _ _ h => h) ?_ le_rfl
    rintro c _ _ hc _ rfl
    rcases hc with ⟨hk, h6, h7, h8, h9, h12, hmem, hregs⟩
    refine ⟨by omega, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · simp [RAMData.set, Function.update_apply, r6, r9, r10, r11, h6]
    · simp [RAMData.set, Function.update_apply, r7, r9, r10, r11, h7]
    · simp [RAMData.set, Function.update_apply, r8, r9, r10, r11, h8]
    · simp [RAMData.set, RAMBinOp.eval, Function.update_apply, r9, r10, r11, h9, h12]
    · simp [RAMData.set, Function.update_apply, r9, r10, r11, r12, h12]
    · simp only [adv_data, RAMData.set, RAMBinOp.eval, Function.update_apply,
        r6, r7, r9, r10, r11, vmReg_eq_iff, Nat.reduceEqDiff, ite_true, ite_false, h6, h7, h9, h12,
        hmem, Nat.add_sub_cancel]
      exact memCopyRange_step_bwd m0 dst src len k hSrcLt (by omega)
    · intro i hi
      have hne9 : i ≠ r9 := fun h => by rw [h] at hi; simp [r9, vmReg] at hi
      have hne10 : i ≠ r10 := fun h => by rw [h] at hi; simp [r10, vmReg] at hi
      have hne11 : i ≠ r11 := fun h => by rw [h] at hi; simp [r11, vmReg] at hi
      simp only [adv_data, RAMData.set,
        Function.update_of_ne hne9, Function.update_of_ne hne10, Function.update_of_ne hne11]
      exact hregs i hi
  have hLoop := blockSpec_det_post <|
    (loop_spec (spec := spec) (w := w) (M := M) (p := p) (o := o + 2) (lb := 5) (tB := 5)
      (.lt r9 r12) Inv (hg 2 (by omega)) (hg 8 (by omega))
      (fun _ _ _ h => h)
      (fun c _ hc => by rcases hc with ⟨_, _, _, _, h9, h12, _, _⟩; simp [condHolds, h9, h12])
      (fun k c _ hc => by
        rcases hc with ⟨_, _, _, _, h9, h12, _, _⟩
        simp only [condHolds, h9, h12, decide_eq_false_iff_not]; omega)
      hBody len).congr_f (fun c _ => loopModel_eq_loopIter (o + 2) (o + 9) bodyG len c)
  have hSeq := (blockSpec_mono h01 (Pre' := fun c => c.data.mem = m0 ∧ c.data.regs = regs0 ∧
      regs0 r6 = dst ∧ regs0 r7 = src ∧ regs0 r8 = len)
    (fun _ _ _ => trivial) (fun _ _ _ _ _ h => h) le_rfl).seq hLoop (by
      rintro c _ _ ⟨hm, hr0, h6, h7, h8⟩ _ rfl
      refine ⟨le_rfl, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
      · simp [RAMData.set, r6, r9, r12, hr0, h6]
      · simp [RAMData.set, r7, r9, r12, hr0, h7]
      · simp [RAMData.set, r8, r9, r12, hr0, h8]
      · simp [RAMData.set, r9, r12, hr0, h8]
      · simp [RAMData.set, r9, r12]
      · simp [RAMData.set, hm, memCopyRange_zero]
      · intro i hi
        have hne9 : i ≠ r9 := fun h => by rw [h] at hi; simp [r9, vmReg] at hi
        have hne12 : i ≠ r12 := fun h => by rw [h] at hi; simp [r12, vmReg] at hi
        simp [RAMData.set, Function.update_of_ne hne9, Function.update_of_ne hne12, hr0])
  have hqIter : ∀ c, (gFull c).queries = c.queries := fun c => by
    dsimp only [gFull]
    rw [loopIter_queries (o + 2) (o + 9) bodyG (fun _ => rfl)]; rfl
  refine blockSpec_mono (hSeq.congr_f (fun c _ => by dsimp only [gFull, step0, step1]; rw [obind_pure_some]))
    (fun _ _ h => h) ?_ (by omega)
  rintro c c' _ _ _ ⟨_, rfl, rfl, hinv⟩
  rcases hinv with ⟨_, _, _, _, _, _, hmem, hregs⟩
  exact ⟨rfl, by simpa using hmem, hqIter c, hregs⟩

/-! ### 4c. Overlap-Safe `memcpyProg` (dispatches forward vs backward) -/

/-- Overlap-safe range copy (`memCopyRange`) for arbitrary `dst, src, len`. Length `20`. -/
@[expose] def memcpyProg {r : Nat} (hr : 16 ≤ r) (o : Nat) : RAMProgram r :=
  [ .branch (.lt (vmReg hr 7 (by omega)) (vmReg hr 6 (by omega))) (o + 11) ] ++
  copyFwdProg hr (o + 1) ++
  [ .jump (o + 20) ] ++
  copyBwdProg hr (o + 11)

theorem memcpyProg_length {r : Nat} (hr : 16 ≤ r) (o : Nat) :
    (memcpyProg hr o).length = 20 := rfl

theorem memcpyProg_macroFree {r : Nat} (hr : 16 ≤ r) (o : Nat) :
    MacroFree (memcpyProg hr o) := by
  unfold memcpyProg
  refine macroFree_append (macroFree_append (macroFree_append ?_ (copyFwdProg_macroFree hr _)) ?_)
    (copyBwdProg_macroFree hr _)
  · intro ins hm; simp at hm; subst hm; simp
  · intro ins hm; simp at hm; subst hm; simp

theorem memcpyProg_instrBits {r : Nat} (hr : 16 ≤ r) {o : Nat} (ho : o + 20 < 2 ^ 64) :
    ∀ ins ∈ memcpyProg hr o, ramInstrBits ins ≤ 200 := by
  intro ins hmem
  have h10 : ∀ k (hk : k < 16), natFieldBits (vmReg hr k hk).val ≤ 10 :=
    fun k hk => natFieldBits_le_10_of_lt_16 hk
  unfold memcpyProg at hmem
  simp only [List.mem_append, List.mem_singleton] at hmem
  rcases hmem with ((rfl | hm) | rfl) | hm
  · simp only [ramInstrBits]
    have := h10 7 (by omega); have := h10 6 (by omega)
    have := natFieldBits_le_of_lt_pow (k := 64) (n := o + 11) (by omega); omega
  · exact copyFwdProg_instrBits hr (by omega) ins hm
  · simp only [ramInstrBits]
    have := natFieldBits_le_of_lt_pow (k := 64) (n := o + 20) (by omega); omega
  · exact copyBwdProg_instrBits hr (by omega) ins hm

/-- Exact deterministic `BlockSpec` for `memcpyProg` (handles arbitrary overlap).
Runs in `7 * len + 5` native steps. -/
theorem memcpyProg_spec {r : Nat} (hr : 16 ≤ r) {w : Nat} (hw : 2 ≤ w) {M : RAMMacros}
    {p : RAMProgram r} {o : Nat} (hBlk : BlockAt p o (memcpyProg hr o))
    (m0 : Nat → Nat) (regs0 : Fin r → Nat) (dst src len : Nat)
    (hFitDst : Fits w (dst + len)) (hFitSrc : Fits w (src + len)) :
    ∃ g : RAMCfg r → RAMCfg r, BlockSpec (spec := spec) w M p o 20
      (fun c => c.data.mem = m0 ∧ c.data.regs = regs0 ∧
        regs0 (vmReg hr 6 (by omega)) = dst ∧
        regs0 (vmReg hr 7 (by omega)) = src ∧
        regs0 (vmReg hr 8 (by omega)) = len)
      (fun c c' => c' = g c ∧ c'.data.mem = memCopyRange m0 m0 dst src len ∧
        c'.queries = c.queries ∧
        (∀ i : Fin r, (i.val < 9 ∨ 13 ≤ i.val) → c'.data.regs i = regs0 i))
      (7 * len + 5) (fun c => pure (some (g c))) := by
  have hbr : p[o]? = some (.branch (.lt (vmReg hr 7 (by omega)) (vmReg hr 6 (by omega))) (o + 11)) := by
    have := hBlk.get (i := 0) (by simp [memcpyProg_length]); simpa [memcpyProg] using this
  have hj : p[o + 1 + 9]? = some (.jump (o + (9 + 2 + 9))) := by
    have := hBlk.get (i := 10) (by simp [memcpyProg_length])
    simpa [memcpyProg, copyFwdProg] using this
  have hBlkFwd : BlockAt p (o + 1) (copyFwdProg hr (o + 1)) := by
    simpa using hBlk.left.left.right
  have hBlkBwd : BlockAt p (o + 11) (copyBwdProg hr (o + 11)) := by
    simpa [copyFwdProg_length, Nat.add_assoc] using hBlk.right
  by_cases hlt : src < dst
  · obtain ⟨gT, hT⟩ := copyBwdProg_spec (spec := spec) hr hw hBlkBwd m0 regs0 dst src len
      hFitDst hFitSrc hlt
    have hDummyE : BlockSpec (spec := spec) w M p (o + 1) 9 (fun _ => False) (fun _ _ => False)
        (7 * len + 3) (fun _ => pure none) :=
      { run := fun _ hc _ _ => False.elim hc.2, post := fun _ hc _ _ => False.elim hc.2 }
    have hIte := ite_spec (spec := spec) (w := w) (M := M) (o := o) (le := 9) (lt := 9)
      (Pre := fun c => c.data.mem = m0 ∧ c.data.regs = regs0 ∧
        regs0 (vmReg hr 6 (by omega)) = dst ∧ regs0 (vmReg hr 7 (by omega)) = src ∧
        regs0 (vmReg hr 8 (by omega)) = len)
      (.lt (vmReg hr 7 (by omega)) (vmReg hr 6 (by omega))) hbr hj hT hDummyE
      (fun _ _ hc _ => hc)
      (fun _ _ hc hf => by
        rcases hc with ⟨_, hr0, h6, h7, _⟩
        simp only [condHolds, hr0, h6, h7, decide_eq_false_iff_not] at hf
        exact absurd hlt hf)
    refine ⟨fun c => gT (goto c (o + 9 + 2)), ?_⟩
    refine blockSpec_mono (hIte.congr_f (fun c ⟨_, hc⟩ => by
      rcases hc with ⟨_, hr0, h6, h7, _⟩
      simp [condHolds, hr0, h6, h7, hlt])) (fun _ _ h => h) ?_ (by omega)
    rintro c c' _ ⟨_, hr0, h6, h7, _⟩ _ hp
    simp only [condHolds, hr0, h6, h7, hlt, decide_true, ite_true] at hp
    simpa using hp
  · have hSafe : dst ≤ src ∨ src + len ≤ dst := Or.inl (by omega)
    obtain ⟨gE, hE⟩ := copyFwdProg_spec (spec := spec) hr hw hBlkFwd m0 regs0 dst src len
      hFitDst hFitSrc hSafe
    have hDummyT : BlockSpec (spec := spec) w M p (o + 11) 9 (fun _ => False) (fun _ _ => False)
        (7 * len + 3) (fun _ => pure none) :=
      { run := fun _ hc _ _ => False.elim hc.2, post := fun _ hc _ _ => False.elim hc.2 }
    have hIte := ite_spec (spec := spec) (w := w) (M := M) (o := o) (le := 9) (lt := 9)
      (Pre := fun c => c.data.mem = m0 ∧ c.data.regs = regs0 ∧
        regs0 (vmReg hr 6 (by omega)) = dst ∧ regs0 (vmReg hr 7 (by omega)) = src ∧
        regs0 (vmReg hr 8 (by omega)) = len)
      (.lt (vmReg hr 7 (by omega)) (vmReg hr 6 (by omega))) hbr hj hDummyT hE
      (fun _ _ hc ht => by
        rcases hc with ⟨_, hr0, h6, h7, _⟩
        simp only [condHolds, hr0, h6, h7, decide_eq_true_eq] at ht
        exact absurd ht hlt)
      (fun _ _ hc _ => hc)
    refine ⟨fun c => goto (gE (goto c (o + 1))) (o + (9 + 2 + 9)), ?_⟩
    refine blockSpec_mono (hIte.congr_f (fun c ⟨_, hc⟩ => by
      rcases hc with ⟨_, hr0, h6, h7, _⟩
      simp [condHolds, hr0, h6, h7, hlt, obind_pure_some])) (fun _ _ h => h) ?_ (by omega)
    rintro c c' _ ⟨_, hr0, h6, h7, _⟩ _ hp
    simp only [condHolds, hr0, h6, h7, hlt, decide_false, Bool.false_eq_true, ite_false] at hp
    rcases hp with ⟨_, ⟨rfl, hmem, hq, hregs⟩, rfl⟩
    exact ⟨rfl, hmem, hq, hregs⟩

/-! ### 4d. Wordwise Equality Loop (`memEqProg`) -/

/-- Wordwise equality loop: sets `r9 := if memEqRange mem r6 r7 r8 then 1 else 0`.
Zero memory writes; preserves `r0..r8, r14..r15` and all registers `≥ 16`. Length `13`. -/
@[expose] def memEqProg {r : Nat} (hr : 16 ≤ r) (o : Nat) : RAMProgram r :=
  let rA := vmReg hr 6 (by omega)
  let rB := vmReg hr 7 (by omega)
  let rLen := vmReg hr 8 (by omega)
  let rAcc := vmReg hr 9 (by omega)
  let rIdx := vmReg hr 10 (by omega)
  let rVa := vmReg hr 11 (by omega)
  let rVb := vmReg hr 12 (by omega)
  let rOne := vmReg hr 13 (by omega)
  [ .const rAcc 1
  , .const rIdx 0
  , .const rOne 1
  , .branch (.eq rIdx rLen) (o + 13)
  , .bin .add rVa rA rIdx
  , .load rVa rVa
  , .bin .add rVb rB rIdx
  , .load rVb rVb
  , .branch (.eq rVa rVb) (o + 11)
  , .const rAcc 0
  , .jump (o + 11)
  , .bin .add rIdx rIdx rOne
  , .jump (o + 3) ]

theorem memEqProg_length {r : Nat} (hr : 16 ≤ r) (o : Nat) :
    (memEqProg hr o).length = 13 := rfl

theorem memEqProg_macroFree {r : Nat} (hr : 16 ≤ r) (o : Nat) :
    MacroFree (memEqProg hr o) := by
  intro ins hmem
  simp only [memEqProg, List.mem_cons, List.not_mem_nil, or_false] at hmem
  rcases hmem with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
    simp

theorem memEqProg_instrBits {r : Nat} (hr : 16 ≤ r) {o : Nat} (ho : o + 13 < 2 ^ 64) :
    ∀ ins ∈ memEqProg hr o, ramInstrBits ins ≤ 200 := by
  intro ins hmem
  have h10 : ∀ k (hk : k < 16), natFieldBits (vmReg hr k hk).val ≤ 10 :=
    fun k hk => natFieldBits_le_10_of_lt_16 hk
  have ho3 : natFieldBits (o + 3) ≤ 130 := natFieldBits_le_of_lt_pow (k := 64) (by omega)
  have ho11 : natFieldBits (o + 11) ≤ 130 := natFieldBits_le_of_lt_pow (k := 64) (by omega)
  have ho13 : natFieldBits (o + 13) ≤ 130 := natFieldBits_le_of_lt_pow (k := 64) (by omega)
  have h0b : natFieldBits 0 ≤ 10 := natFieldBits_le_10_of_lt_16 (by omega)
  have h1b : natFieldBits 1 ≤ 10 := natFieldBits_le_10_of_lt_16 (by omega)
  simp only [memEqProg, List.mem_cons, List.not_mem_nil, or_false] at hmem
  rcases hmem with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
    simp only [ramInstrBits] <;>
    have := h10 6 (by omega) <;> have := h10 7 (by omega) <;> have := h10 8 (by omega) <;>
    have := h10 9 (by omega) <;> have := h10 10 (by omega) <;> have := h10 11 (by omega) <;>
    have := h10 12 (by omega) <;> have := h10 13 (by omega) <;> omega

/-- Exact deterministic `BlockSpec` for `memEqProg`. Runs in `10 * len + 4` native steps. -/
theorem memEqProg_spec {r : Nat} (hr : 16 ≤ r) {w : Nat} (hw : 2 ≤ w) {M : RAMMacros}
    {p : RAMProgram r} {o : Nat} (hBlk : BlockAt p o (memEqProg hr o))
    (m0 : Nat → Nat) (regs0 : Fin r → Nat) (a b len : Nat)
    (hFitA : Fits w (a + len)) (hFitB : Fits w (b + len)) :
    ∃ g : RAMCfg r → RAMCfg r, BlockSpec (spec := spec) w M p o 13
      (fun c => c.data.mem = m0 ∧ c.data.regs = regs0 ∧
        regs0 (vmReg hr 6 (by omega)) = a ∧
        regs0 (vmReg hr 7 (by omega)) = b ∧
        regs0 (vmReg hr 8 (by omega)) = len)
      (fun c c' => c' = g c ∧ c'.data.mem = m0 ∧ c'.queries = c.queries ∧
        c'.data.regs (vmReg hr 9 (by omega)) = (if memEqRange m0 a b len then 1 else 0) ∧
        (∀ i : Fin r, (i.val < 9 ∨ 14 ≤ i.val) → c'.data.regs i = regs0 i))
      (10 * len + 4) (fun c => pure (some (g c))) := by
  have h1fit : Fits w 1 := by
    simp only [Fits]; have := Nat.pow_le_pow_right (by omega : 1 ≤ 2) hw; omega
  have h0fit : Fits w 0 := by simp only [Fits]; exact Nat.two_pow_pos w
  have hg : ∀ i (hi : i < 13), p[o + i]? = some (memEqProg hr o)[i] := fun i hi => hBlk.get hi
  let r6 := vmReg hr 6 (by omega)
  let r7 := vmReg hr 7 (by omega)
  let r8 := vmReg hr 8 (by omega)
  let r9 := vmReg hr 9 (by omega)
  let r10 := vmReg hr 10 (by omega)
  let r11 := vmReg hr 11 (by omega)
  let r12 := vmReg hr 12 (by omega)
  let r13 := vmReg hr 13 (by omega)
  let s0 : RAMCfg r → RAMCfg r := fun c => adv c (c.data.set r9 1) c.touched
  let s1 : RAMCfg r → RAMCfg r := fun c => adv c (c.data.set r10 0) c.touched
  let s2 : RAMCfg r → RAMCfg r := fun c => adv c (c.data.set r13 1) c.touched
  let b0 : RAMCfg r → RAMCfg r := fun c =>
    adv c (c.data.set r11 (c.data.regs r6 + c.data.regs r10)) c.touched
  let b1 : RAMCfg r → RAMCfg r := fun c =>
    adv c (c.data.set r11 (c.data.mem (c.data.regs r11))) (insert (c.data.regs r11) c.touched)
  let b2 : RAMCfg r → RAMCfg r := fun c =>
    adv c (c.data.set r12 (c.data.regs r7 + c.data.regs r10)) c.touched
  let b3 : RAMCfg r → RAMCfg r := fun c =>
    adv c (c.data.set r12 (c.data.mem (c.data.regs r12))) (insert (c.data.regs r12) c.touched)
  let bIte : RAMCfg r → RAMCfg r := fun c =>
    if condHolds c (.eq r11 r12) then goto c (o + 11)
    else goto (adv (goto c (o + 9)) ((goto c (o + 9)).data.set r9 0) (goto c (o + 9)).touched) (o + 11)
  let bInc : RAMCfg r → RAMCfg r := fun c =>
    adv c (c.data.set r10 (c.data.regs r10 + c.data.regs r13)) c.touched
  let bodyG : RAMCfg r → RAMCfg r := fun c => bInc (bIte (b3 (b2 (b1 (b0 c)))))
  let gFull : RAMCfg r → RAMCfg r := fun c => loopIter (o + 3) (o + 13) bodyG len (s2 (s1 (s0 c)))
  refine ⟨gFull, ?_⟩
  let Inv : Nat → RAMCfg r → Prop := fun k c =>
    k ≤ len ∧ c.data.mem = m0 ∧
    c.data.regs r6 = a ∧ c.data.regs r7 = b ∧ c.data.regs r8 = len ∧
    c.data.regs r10 = len - k ∧ c.data.regs r13 = 1 ∧
    c.data.regs r9 = (if memEqRange m0 a b (len - k) then 1 else 0) ∧
    (∀ i : Fin r, (i.val < 9 ∨ 14 ≤ i.val) → c.data.regs i = regs0 i)
  have hPre := blockSpec_seqDet
    (blockSpec_seqDet
      (spec_const (spec := spec) (w := w) (M := M) r9 1 (hg 0 (by omega)) h1fit)
      (spec_const (spec := spec) (w := w) (M := M) r10 0 (hg 1 (by omega)) h0fit)
      (fun _ _ _ _ => trivial))
    (spec_const (spec := spec) (w := w) (M := M) r13 1 (hg 2 (by omega)) h1fit)
    (fun _ _ _ _ => trivial)
  have hSkip0 : BlockSpec (spec := spec) w M p (o + 11) 0 (fun _ => True)
      (fun c c' => c' = c) 0 (fun c => pure (some c)) :=
    (CodeSpec.skip (Pre := fun c => c.pc = o + 11 ∧ True)
      (fun c hc => by simp only [InR]; omega)).mono (fun _ h => h)
      (fun c c' hc h => ⟨by rw [h, hc.1], h⟩) le_rfl
  have hIteSpec : BlockSpec (spec := spec) w M p (o + 8) 3 (fun _ => True)
      (fun c c' => c' = bIte c) 3 (fun c => pure (some (bIte c))) := by
    have h := ite_spec (spec := spec) (w := w) (M := M) (o := o + 8) (le := 1) (lt := 0)
      (Pre := fun _ => True)
      (.eq r11 r12) (hg 8 (by omega)) (hg 10 (by omega)) hSkip0
      (spec_const (spec := spec) (w := w) (M := M) r9 0 (hg 9 (by omega)) h0fit)
      (fun _ _ _ _ => trivial) (fun _ _ _ _ => trivial)
    refine blockSpec_mono (h.congr_f (fun c _ => by
      dsimp only [bIte]; split_ifs <;> simp [obind_pure_some])) (fun _ _ h => h) ?_ (by omega)
    rintro c c' _ _ _ hp
    dsimp only [bIte]
    split_ifs at hp ⊢
    · exact hp
    · rcases hp with ⟨_, rfl, rfl⟩; rfl
  have hBody : ∀ k, BlockSpec (spec := spec) w M p (o + 4) 8
      (Inv (k + 1)) (fun _ c' => Inv k c') 8 (fun c => pure (some (bodyG c))) := by
    intro k
    have p0 := blockSpec_mono (spec_bin (spec := spec) (w := w) (M := M) .add r11 r6 r10 (hg 4 (by omega)))
      (Pre' := Inv (k + 1))
      (fun c _ hc => by rcases hc with ⟨hk, _, h6, _, _, h10, _, _, _⟩; simp [RAMBinOp.eval, h6, h10, Fits] at hFitA ⊢; omega)
      (fun _ _ _ _ _ h => h) le_rfl
    have p01 := blockSpec_seqDet p0
      (spec_load (spec := spec) (w := w) (M := M) r11 r11 (hg 5 (by omega)))
      (fun _ _ _ _ => trivial)
    have p012 := blockSpec_seqDet p01
      (spec_bin (spec := spec) (w := w) (M := M) .add r12 r7 r10 (hg 6 (by omega)))
      (fun c _ hc _ => by
        rcases hc with ⟨hk, _, _, h7, _, h10, _, _, _⟩
        simp [RAMData.set, RAMBinOp.eval, r7, r10, r11, h7, h10, Fits] at hFitB ⊢
        omega)
    have p0123 := blockSpec_seqDet p012
      (spec_load (spec := spec) (w := w) (M := M) r12 r12 (hg 7 (by omega)))
      (fun _ _ _ _ => trivial)
    have p01234 := blockSpec_seqDet p0123 hIteSpec (fun _ _ _ _ => trivial)
    have pAll := blockSpec_seqDet p01234
      (spec_bin (spec := spec) (w := w) (M := M) .add r10 r10 r13 (hg 11 (by omega)))
      (fun c _ hc _ => by
        rcases hc with ⟨hk, _, _, _, _, h10, h13, _, _⟩
        dsimp only [bIte]
        split_ifs <;>
          (simp [RAMData.set, RAMBinOp.eval, Function.update_apply,
            r9, r10, r11, r12, r13, h10, h13, Fits] at hFitA ⊢; omega))
    refine blockSpec_mono pAll (fun _ _ h => h) ?_ le_rfl
    rintro c _ _ hc _ rfl
    rcases hc with ⟨hk, hmem, h6, h7, h8, h10, h13, h9, hregs⟩
    have hidx : len - k = len - (k + 1) + 1 := by omega
    have hCond : condHolds (b3 (b2 (b1 (b0 c)))) (.eq r11 r12) =
        decide (m0 (a + (len - (k + 1))) = m0 (b + (len - (k + 1)))) := by
      simp [condHolds, b0, b1, b2, b3, RAMData.set, 
        r6, r7, r10, r11, r12, h6, h7, h10, hmem]
    refine ⟨by omega, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · dsimp only [bIte]; split_ifs <;> simp [RAMData.set, hmem]
    · dsimp only [bIte]; split_ifs <;>
        simp [RAMData.set, Function.update_apply, r6, r9, r10, r11, r12, h6]
    · dsimp only [bIte]; split_ifs <;>
        simp [RAMData.set, Function.update_apply, r7, r9, r10, r11, r12, h7]
    · dsimp only [bIte]; split_ifs <;>
        simp [RAMData.set, Function.update_apply, r8, r9, r10, r11, r12, h8]
    · dsimp only [bIte]; split_ifs <;>
        (simp [RAMData.set, RAMBinOp.eval, Function.update_apply, r9, r10, r11, r12, r13, h10, h13]; omega)
    · dsimp only [bIte]; split_ifs <;>
        simp [RAMData.set, Function.update_apply, r9, r10, r11, r12, r13, h13]
    · rw [hidx, memEqRange]
      dsimp only [bIte]
      simp only [condHolds, goto_data, adv_data, RAMData.set, RAMBinOp.eval, Function.update_apply,
        r6, r7, r9, r10, r11, r12, vmReg_eq_iff, Nat.reduceEqDiff, ite_true, ite_false,
        h6, h7, h10, hmem]
      by_cases heq : m0 (a + (len - (k + 1))) = m0 (b + (len - (k + 1)))
      · simp [heq]
        simpa [RAMData.set, Function.update_apply, r9, r10, r11, r12] using h9
      · simp [heq]
    · intro i hi
      have hne9 : i ≠ r9 := fun h => by rw [h] at hi; simp [r9, vmReg] at hi
      have hne10 : i ≠ r10 := fun h => by rw [h] at hi; simp [r10, vmReg] at hi
      have hne11 : i ≠ r11 := fun h => by rw [h] at hi; simp [r11, vmReg] at hi
      have hne12 : i ≠ r12 := fun h => by rw [h] at hi; simp [r12, vmReg] at hi
      dsimp only [bIte]; split_ifs <;>
        simp only [adv_data, goto_data, RAMData.set,
          Function.update_of_ne hne9, Function.update_of_ne hne10,
          Function.update_of_ne hne11, Function.update_of_ne hne12] <;>
        exact hregs i hi
  have hLoop := blockSpec_det_post <|
    (loop_spec (spec := spec) (w := w) (M := M) (p := p) (o := o + 3) (lb := 8) (tB := 8)
      (.eq r10 r8) Inv (hg 3 (by omega)) (hg 12 (by omega))
      (fun _ _ _ h => h)
      (fun c _ hc => by rcases hc with ⟨_, _, _, _, h8, h10, _, _, _⟩; simp [condHolds, h8, h10])
      (fun k c _ hc => by
        rcases hc with ⟨hk, _, _, _, h8, h10, _, _, _⟩
        simp only [condHolds, h8, h10, decide_eq_false_iff_not]; omega)
      hBody len).congr_f (fun c _ => loopModel_eq_loopIter (o + 3) (o + 13) bodyG len c)
  have hSeq := (blockSpec_mono hPre (Pre' := fun c => c.data.mem = m0 ∧ c.data.regs = regs0 ∧
      regs0 r6 = a ∧ regs0 r7 = b ∧ regs0 r8 = len)
    (fun _ _ _ => trivial) (fun _ _ _ _ _ h => h) le_rfl).seq hLoop (by
      rintro c _ _ ⟨hm, hr0, h6, h7, h8⟩ _ rfl
      refine ⟨le_rfl, by simp [RAMData.set, hm], ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
      · simp [RAMData.set, r6, r9, r10, r13, hr0, h6]
      · simp [RAMData.set, r7, r9, r10, r13, hr0, h7]
      · simp [RAMData.set, r8, r9, r10, r13, hr0, h8]
      · simp [RAMData.set, r9, r10, r13]
      · simp [RAMData.set, r9, r10, r13]
      · simp [RAMData.set, r9, r10, r13, memEqRange]
      · intro i hi
        have hne9 : i ≠ r9 := fun h => by rw [h] at hi; simp [r9, vmReg] at hi
        have hne10 : i ≠ r10 := fun h => by rw [h] at hi; simp [r10, vmReg] at hi
        have hne13 : i ≠ r13 := fun h => by rw [h] at hi; simp [r13, vmReg] at hi
        simp [RAMData.set, Function.update_of_ne hne9,
          Function.update_of_ne hne10, Function.update_of_ne hne13, hr0])
  have hqIter : ∀ c, (gFull c).queries = c.queries := fun c => by
    dsimp only [gFull]
    rw [loopIter_queries (o + 3) (o + 13) bodyG (fun _ => by dsimp only [bodyG, bIte]; split_ifs <;> rfl)]
    rfl
  refine blockSpec_mono (hSeq.congr_f (fun c _ => by dsimp only [gFull, s0, s1, s2]; rw [obind_pure_some]))
    (fun _ _ h => h) ?_ (by omega)
  rintro c c' _ _ _ ⟨_, rfl, rfl, hinv⟩
  rcases hinv with ⟨_, hmem, _, _, _, _, _, h9, hregs⟩
  exact ⟨rfl, hmem, hqIter c, by simpa using h9, hregs⟩

/-! ### 4e. Lexicographic `<` Loop (`memLtProg`) -/

/-- Lexicographic `<` loop (backward scan matching `memLtRangeFrom` by definition):
sets `r9 := if memLtRange mem r6 r7 r8 then 1 else 0`. Zero memory writes; preserves
`r0..r8, r14..r15` and all registers `≥ 16`. Length `16`. -/
@[expose] def memLtProg {r : Nat} (hr : 16 ≤ r) (o : Nat) : RAMProgram r :=
  let rA := vmReg hr 6 (by omega)
  let rB := vmReg hr 7 (by omega)
  let rLen := vmReg hr 8 (by omega)
  let rRes := vmReg hr 9 (by omega)
  let rIdx := vmReg hr 10 (by omega)
  let rVa := vmReg hr 11 (by omega)
  let rVb := vmReg hr 12 (by omega)
  let rOne := vmReg hr 13 (by omega)
  [ .const rRes 0
  , .copy rIdx rLen
  , .const rOne 1
  , .branch (.lt rIdx rOne) (o + 16)
  , .bin .sub rIdx rIdx rOne
  , .bin .add rVa rA rIdx
  , .load rVa rVa
  , .bin .add rVb rB rIdx
  , .load rVb rVb
  , .branch (.lt rVa rVb) (o + 14)
  , .branch (.eq rVa rVb) (o + 13)
  , .const rRes 0
  , .jump (o + 13)
  , .jump (o + 15)
  , .const rRes 1
  , .jump (o + 3) ]

theorem memLtProg_length {r : Nat} (hr : 16 ≤ r) (o : Nat) :
    (memLtProg hr o).length = 16 := rfl

theorem memLtProg_macroFree {r : Nat} (hr : 16 ≤ r) (o : Nat) :
    MacroFree (memLtProg hr o) := by
  intro ins hmem
  simp only [memLtProg, List.mem_cons, List.not_mem_nil, or_false] at hmem
  rcases hmem with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
    rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp

theorem memLtProg_instrBits {r : Nat} (hr : 16 ≤ r) {o : Nat} (ho : o + 16 < 2 ^ 64) :
    ∀ ins ∈ memLtProg hr o, ramInstrBits ins ≤ 200 := by
  intro ins hmem
  have h10 : ∀ k (hk : k < 16), natFieldBits (vmReg hr k hk).val ≤ 10 :=
    fun k hk => natFieldBits_le_10_of_lt_16 hk
  have ho3 : natFieldBits (o + 3) ≤ 130 := natFieldBits_le_of_lt_pow (k := 64) (by omega)
  have ho13 : natFieldBits (o + 13) ≤ 130 := natFieldBits_le_of_lt_pow (k := 64) (by omega)
  have ho14 : natFieldBits (o + 14) ≤ 130 := natFieldBits_le_of_lt_pow (k := 64) (by omega)
  have ho15 : natFieldBits (o + 15) ≤ 130 := natFieldBits_le_of_lt_pow (k := 64) (by omega)
  have ho16 : natFieldBits (o + 16) ≤ 130 := natFieldBits_le_of_lt_pow (k := 64) (by omega)
  have h0b : natFieldBits 0 ≤ 10 := natFieldBits_le_10_of_lt_16 (by omega)
  have h1b : natFieldBits 1 ≤ 10 := natFieldBits_le_10_of_lt_16 (by omega)
  simp only [memLtProg, List.mem_cons, List.not_mem_nil, or_false] at hmem
  rcases hmem with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
    rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
    simp only [ramInstrBits] <;>
    have := h10 6 (by omega) <;> have := h10 7 (by omega) <;> have := h10 8 (by omega) <;>
    have := h10 9 (by omega) <;> have := h10 10 (by omega) <;> have := h10 11 (by omega) <;>
    have := h10 12 (by omega) <;> have := h10 13 (by omega) <;> omega

/-- Exact deterministic `BlockSpec` for `memLtProg`. Runs in `12 * len + 4` native steps. -/
theorem memLtProg_spec {r : Nat} (hr : 16 ≤ r) {w : Nat} (hw : 2 ≤ w) {M : RAMMacros}
    {p : RAMProgram r} {o : Nat} (hBlk : BlockAt p o (memLtProg hr o))
    (m0 : Nat → Nat) (regs0 : Fin r → Nat) (a b len : Nat)
    (hFitA : Fits w (a + len)) (hFitB : Fits w (b + len)) :
    ∃ g : RAMCfg r → RAMCfg r, BlockSpec (spec := spec) w M p o 16
      (fun c => c.data.mem = m0 ∧ c.data.regs = regs0 ∧
        regs0 (vmReg hr 6 (by omega)) = a ∧
        regs0 (vmReg hr 7 (by omega)) = b ∧
        regs0 (vmReg hr 8 (by omega)) = len)
      (fun c c' => c' = g c ∧ c'.data.mem = m0 ∧ c'.queries = c.queries ∧
        c'.data.regs (vmReg hr 9 (by omega)) = (if memLtRange m0 a b len then 1 else 0) ∧
        (∀ i : Fin r, (i.val < 9 ∨ 14 ≤ i.val) → c'.data.regs i = regs0 i))
      (12 * len + 4) (fun c => pure (some (g c))) := by
  have h1fit : Fits w 1 := by
    simp only [Fits]; have := Nat.pow_le_pow_right (by omega : 1 ≤ 2) hw; omega
  have h0fit : Fits w 0 := by simp only [Fits]; exact Nat.two_pow_pos w
  have hg : ∀ i (hi : i < 16), p[o + i]? = some (memLtProg hr o)[i] := fun i hi => hBlk.get hi
  let r6 := vmReg hr 6 (by omega)
  let r7 := vmReg hr 7 (by omega)
  let r8 := vmReg hr 8 (by omega)
  let r9 := vmReg hr 9 (by omega)
  let r10 := vmReg hr 10 (by omega)
  let r11 := vmReg hr 11 (by omega)
  let r12 := vmReg hr 12 (by omega)
  let r13 := vmReg hr 13 (by omega)
  let s0 : RAMCfg r → RAMCfg r := fun c => adv c (c.data.set r9 0) c.touched
  let s1 : RAMCfg r → RAMCfg r := fun c => adv c (c.data.set r10 (c.data.regs r8)) c.touched
  let s2 : RAMCfg r → RAMCfg r := fun c => adv c (c.data.set r13 1) c.touched
  let b0 : RAMCfg r → RAMCfg r := fun c =>
    adv c (c.data.set r10 (c.data.regs r10 - c.data.regs r13)) c.touched
  let b1 : RAMCfg r → RAMCfg r := fun c =>
    adv c (c.data.set r11 (c.data.regs r6 + c.data.regs r10)) c.touched
  let b2 : RAMCfg r → RAMCfg r := fun c =>
    adv c (c.data.set r11 (c.data.mem (c.data.regs r11))) (insert (c.data.regs r11) c.touched)
  let b3 : RAMCfg r → RAMCfg r := fun c =>
    adv c (c.data.set r12 (c.data.regs r7 + c.data.regs r10)) c.touched
  let b4 : RAMCfg r → RAMCfg r := fun c =>
    adv c (c.data.set r12 (c.data.mem (c.data.regs r12))) (insert (c.data.regs r12) c.touched)
  let bIn : RAMCfg r → RAMCfg r := fun c =>
    if condHolds c (.eq r11 r12) then goto c (o + 13)
    else goto (adv (goto c (o + 11)) ((goto c (o + 11)).data.set r9 0) (goto c (o + 11)).touched) (o + 13)
  let bOut : RAMCfg r → RAMCfg r := fun c =>
    if condHolds c (.lt r11 r12) then
      adv (goto c (o + 14)) ((goto c (o + 14)).data.set r9 1) (goto c (o + 14)).touched
    else goto (bIn (goto c (o + 10))) (o + 15)
  let bodyG : RAMCfg r → RAMCfg r := fun c => bOut (b4 (b3 (b2 (b1 (b0 c)))))
  let gFull : RAMCfg r → RAMCfg r := fun c => loopIter (o + 3) (o + 16) bodyG len (s2 (s1 (s0 c)))
  refine ⟨gFull, ?_⟩
  let Inv : Nat → RAMCfg r → Prop := fun k c =>
    k ≤ len ∧ c.data.mem = m0 ∧
    c.data.regs r6 = a ∧ c.data.regs r7 = b ∧ c.data.regs r8 = len ∧
    c.data.regs r10 = k ∧ c.data.regs r13 = 1 ∧
    c.data.regs r9 = (if memLtRangeFrom m0 a b k (len - k) then 1 else 0) ∧
    (∀ i : Fin r, (i.val < 9 ∨ 14 ≤ i.val) → c.data.regs i = regs0 i)
  have hPre := blockSpec_seqDet
    (blockSpec_seqDet
      (spec_const (spec := spec) (w := w) (M := M) r9 0 (hg 0 (by omega)) h0fit)
      (spec_copy (spec := spec) (w := w) (M := M) r10 r8 (hg 1 (by omega)))
      (fun _ _ _ _ => trivial))
    (spec_const (spec := spec) (w := w) (M := M) r13 1 (hg 2 (by omega)) h1fit)
    (fun _ _ _ _ => trivial)
  have hSkip0 : BlockSpec (spec := spec) w M p (o + 13) 0 (fun _ => True)
      (fun c c' => c' = c) 0 (fun c => pure (some c)) :=
    (CodeSpec.skip (Pre := fun c => c.pc = o + 13 ∧ True)
      (fun c hc => by simp only [InR]; omega)).mono (fun _ h => h)
      (fun c c' hc h => ⟨by rw [h, hc.1], h⟩) le_rfl
  have hInner : BlockSpec (spec := spec) w M p (o + 10) 3 (fun _ => True)
      (fun c c' => c' = bIn c) 3 (fun c => pure (some (bIn c))) := by
    have h := ite_spec (spec := spec) (w := w) (M := M) (o := o + 10) (le := 1) (lt := 0)
      (Pre := fun _ => True)
      (.eq r11 r12) (hg 10 (by omega)) (hg 12 (by omega)) hSkip0
      (spec_const (spec := spec) (w := w) (M := M) r9 0 (hg 11 (by omega)) h0fit)
      (fun _ _ _ _ => trivial) (fun _ _ _ _ => trivial)
    refine blockSpec_mono (h.congr_f (fun c _ => by
      dsimp only [bIn]; split_ifs <;> simp [obind_pure_some])) (fun _ _ h => h) ?_ (by omega)
    rintro c c' _ _ _ hp
    dsimp only [bIn]; split_ifs at hp ⊢
    · exact hp
    · rcases hp with ⟨_, rfl, rfl⟩; rfl
  have hOuter : BlockSpec (spec := spec) w M p (o + 9) 6 (fun _ => True)
      (fun c c' => c' = bOut c) 5 (fun c => pure (some (bOut c))) := by
    have h := ite_spec (spec := spec) (w := w) (M := M) (o := o + 9) (le := 3) (lt := 1)
      (Pre := fun _ => True)
      (.lt r11 r12) (hg 9 (by omega)) (hg 13 (by omega))
      (spec_const (spec := spec) (w := w) (M := M) r9 1 (hg 14 (by omega)) h1fit)
      hInner (fun _ _ _ _ => trivial) (fun _ _ _ _ => trivial)
    refine blockSpec_mono (h.congr_f (fun c _ => by
      dsimp only [bOut]; split_ifs <;> simp [obind_pure_some])) (fun _ _ h => h) ?_ (by omega)
    rintro c c' _ _ _ hp
    dsimp only [bOut]; split_ifs at hp ⊢
    · exact hp
    · rcases hp with ⟨_, rfl, rfl⟩; rfl
  have hBody : ∀ k, BlockSpec (spec := spec) w M p (o + 4) 11
      (Inv (k + 1)) (fun _ c' => Inv k c') 10 (fun c => pure (some (bodyG c))) := by
    intro k
    have p0 := blockSpec_mono (spec_bin (spec := spec) (w := w) (M := M) .sub r10 r10 r13 (hg 4 (by omega)))
      (Pre' := Inv (k + 1))
      (fun c _ hc => by rcases hc with ⟨hk, _, _, _, _, h10, h13, _, _⟩; simp [RAMBinOp.eval, h10, h13, Fits] at hFitA ⊢; omega)
      (fun _ _ _ _ _ h => h) le_rfl
    have p01 := blockSpec_seqDet p0
      (spec_bin (spec := spec) (w := w) (M := M) .add r11 r6 r10 (hg 5 (by omega)))
      (fun c _ hc _ => by
        rcases hc with ⟨hk, _, h6, _, _, h10, h13, _, _⟩
        simp [RAMData.set, RAMBinOp.eval, r6, r10, h6, h10, h13, Fits] at hFitA ⊢
        omega)
    have p012 := blockSpec_seqDet p01
      (spec_load (spec := spec) (w := w) (M := M) r11 r11 (hg 6 (by omega)))
      (fun _ _ _ _ => trivial)
    have p0123 := blockSpec_seqDet p012
      (spec_bin (spec := spec) (w := w) (M := M) .add r12 r7 r10 (hg 7 (by omega)))
      (fun c _ hc _ => by
        rcases hc with ⟨hk, _, _, h7, _, h10, h13, _, _⟩
        simp [RAMData.set, RAMBinOp.eval, Function.update_apply, r7, r10, r11, h7, h10, h13, Fits] at hFitB ⊢
        omega)
    have p01234 := blockSpec_seqDet p0123
      (spec_load (spec := spec) (w := w) (M := M) r12 r12 (hg 8 (by omega)))
      (fun _ _ _ _ => trivial)
    have pAll := blockSpec_seqDet p01234 hOuter (fun _ _ _ _ => trivial)
    refine blockSpec_mono pAll (fun _ _ h => h) ?_ le_rfl
    rintro c _ _ hc _ rfl
    rcases hc with ⟨hk, hmem, h6, h7, h8, h10, h13, h9, hregs⟩
    have hrem : len - k = (len - (k + 1)) + 1 := by omega
    refine ⟨by omega, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · dsimp only [bOut, bIn]; split_ifs <;> simp [RAMData.set, hmem]
    · dsimp only [bOut, bIn]; split_ifs <;>
        simp [RAMData.set, Function.update_apply, r6, r9, r10, r11, r12, h6]
    · dsimp only [bOut, bIn]; split_ifs <;>
        simp [RAMData.set, Function.update_apply, r7, r9, r10, r11, r12, h7]
    · dsimp only [bOut, bIn]; split_ifs <;>
        simp [RAMData.set, Function.update_apply, r8, r9, r10, r11, r12, h8]
    · dsimp only [bOut, bIn]; split_ifs <;>
        simp [RAMData.set, RAMBinOp.eval, Function.update_apply, r9, r10, r11, r12, h10, h13]
    · dsimp only [bOut, bIn]; split_ifs <;>
        simp [RAMData.set, Function.update_apply, r9, r10, r11, r12, r13, h13]
    · rw [hrem, memLtRangeFrom]
      dsimp only [bOut, bIn]
      simp only [condHolds, goto_data, adv_data, RAMData.set, RAMBinOp.eval, Function.update_apply,
        r6, r7, r9, r10, r11, r12, r13, vmReg_eq_iff, Nat.reduceEqDiff, ite_true, ite_false,
        h6, h7, h10, h13, hmem, Nat.add_sub_cancel]
      by_cases hlt : m0 (a + k) < m0 (b + k)
      · simp [hlt]
      · by_cases heq : m0 (a + k) = m0 (b + k)
        · simp [heq]
          simpa [RAMData.set, Function.update_apply, r9, r10, r11, r12] using h9
        · simp [hlt, heq]
    · intro i hi
      have hne9 : i ≠ r9 := fun h => by rw [h] at hi; simp [r9, vmReg] at hi
      have hne10 : i ≠ r10 := fun h => by rw [h] at hi; simp [r10, vmReg] at hi
      have hne11 : i ≠ r11 := fun h => by rw [h] at hi; simp [r11, vmReg] at hi
      have hne12 : i ≠ r12 := fun h => by rw [h] at hi; simp [r12, vmReg] at hi
      dsimp only [bOut, bIn]; split_ifs <;>
        simp only [adv_data, goto_data, RAMData.set,
          Function.update_of_ne hne9, Function.update_of_ne hne10,
          Function.update_of_ne hne11, Function.update_of_ne hne12] <;>
        exact hregs i hi
  have hLoop := blockSpec_det_post <|
    (loop_spec (spec := spec) (w := w) (M := M) (p := p) (o := o + 3) (lb := 11) (tB := 10)
      (.lt r10 r13) Inv (hg 3 (by omega)) (hg 15 (by omega))
      (fun _ _ _ h => h)
      (fun c _ hc => by rcases hc with ⟨_, _, _, _, _, h10, h13, _, _⟩; simp [condHolds, h10, h13])
      (fun k c _ hc => by
        rcases hc with ⟨_, _, _, _, _, h10, h13, _, _⟩
        simp only [condHolds, h10, h13, decide_eq_false_iff_not]; omega)
      hBody len).congr_f (fun c _ => loopModel_eq_loopIter (o + 3) (o + 16) bodyG len c)
  have hSeq := (blockSpec_mono hPre (Pre' := fun c => c.data.mem = m0 ∧ c.data.regs = regs0 ∧
      regs0 r6 = a ∧ regs0 r7 = b ∧ regs0 r8 = len)
    (fun _ _ _ => trivial) (fun _ _ _ _ _ h => h) le_rfl).seq hLoop (by
      rintro c _ _ ⟨hm, hr0, h6, h7, h8⟩ _ rfl
      refine ⟨le_rfl, by simp [RAMData.set, hm], ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
      · simp [RAMData.set, Function.update_apply, r6, r9, r10, r13, hr0, h6]
      · simp [RAMData.set, Function.update_apply, r7, r9, r10, r13, hr0, h7]
      · simp [RAMData.set, r8, r9, r10, r13, hr0, h8]
      · simp [RAMData.set, r8, r9, r10, r13, hr0, h8]
      · simp [RAMData.set, Function.update_apply, r9, r10, r13]
      · simp [RAMData.set, Function.update_apply, r9, r10, r13, memLtRangeFrom]
      · intro i hi
        have hne9 : i ≠ r9 := fun h => by rw [h] at hi; simp [r9, vmReg] at hi
        have hne10 : i ≠ r10 := fun h => by rw [h] at hi; simp [r10, vmReg] at hi
        have hne13 : i ≠ r13 := fun h => by rw [h] at hi; simp [r13, vmReg] at hi
        simp [RAMData.set, Function.update_of_ne hne9,
          Function.update_of_ne hne10, Function.update_of_ne hne13, hr0])
  have hqIter : ∀ c, (gFull c).queries = c.queries := fun c => by
    dsimp only [gFull]
    rw [loopIter_queries (o + 3) (o + 16) bodyG (fun _ => by dsimp only [bodyG, bOut, bIn]; split_ifs <;> rfl)]
    rfl
  refine blockSpec_mono (hSeq.congr_f (fun c _ => by dsimp only [gFull, s0, s1, s2]; rw [obind_pure_some]))
    (fun _ _ h => h) ?_ (by omega)
  rintro c c' _ _ _ ⟨_, rfl, rfl, hinv⟩
  rcases hinv with ⟨_, hmem, _, _, _, _, _, h9, hregs⟩
  simp only [Nat.sub_zero] at h9
  exact ⟨rfl, hmem, hqIter c, h9, hregs⟩

end BulkLoops

/-! ## 5. Algebraic-Size VM Boot Loader (`vmBootLoader`) -/

/-- Emit 3 instructions writing `v` at `mem[r0]` and advancing `r0 := r0 + r2` (`r2 = 1`). -/
@[expose] def emitWord {r : Nat} (hr : 16 ≤ r) (v : Nat) : RAMProgram r :=
  [ .const (vmReg hr 1 (by omega)) v
  , .store (vmReg hr 0 (by omega)) (vmReg hr 1 (by omega))
  , .bin .add (vmReg hr 0 (by omega)) (vmReg hr 0 (by omega)) (vmReg hr 2 (by omega)) ]

/-- Emit `ws` sequentially starting at `mem[r0]`. -/
@[expose] def emitWordList {r : Nat} (hr : 16 ≤ r) : List Nat → RAMProgram r
  | [] => []
  | v :: vs => emitWord hr v ++ emitWordList hr vs

/-- Load `r0 := base` and write `ws` into `mem[base .. base + ws.length)`. -/
@[expose] def emitRegion {r : Nat} (hr : 16 ≤ r) (base : Nat) (ws : List Nat) : RAMProgram r :=
  [.const (vmReg hr 0 (by omega)) base] ++ emitWordList hr ws

/-- Function-table word list `[fnStartOff prog 0, ..., fnStartOff prog (prog.size - 1)]`. -/
@[expose] def fnTableWordsAux (acc : Nat) : List VMFunc → List Nat
  | [] => []
  | fn :: rest => acc :: fnTableWordsAux (acc + 4 * fn.size) rest

@[expose] def fnTableWords (prog : VMProg) : List Nat :=
  fnTableWordsAux 0 prog.toList

/-- The 4 encoded words of a single `VMInstr`. -/
@[expose] def instrWords (ins : VMInstr) : List Nat :=
  let e := encodeVMInstr ins
  [e.1, e.2.1, e.2.2.1, e.2.2.2]

/-- Encoded code words of one function. -/
@[expose] def funcCodeWords (fn : VMFunc) : List Nat :=
  fn.toList.flatMap instrWords

/-- Encoded code words of all functions in `prog`. -/
@[expose] def codeWords (prog : VMProg) : List Nat :=
  prog.toList.flatMap funcCodeWords

/-- Sum of `natFieldBits` over the 4 encoded words of `ins`. -/
@[expose] def instrFieldBits (ins : VMInstr) : Nat :=
  (instrWords ins |>.map natFieldBits).sum

/-- Total operand field bits across all instructions in `prog`. -/
@[expose] def progFieldBits (prog : VMProg) : Nat :=
  (codeWords prog |>.map natFieldBits).sum

/-- Control slot initial values written to `mem[vmBase + 0 .. vmBase + 13]`. -/
@[expose] def bootControlWords (fnTableBase codeBase callStackBase frameBase initHP : Nat) :
    List Nat :=
  [0, 0, 0, initHP, 0, 0, 0, 0, 0, 0, fnTableBase, codeBase, callStackBase, frameBase]

/-- Straight-line macro-free boot loader writing control slots `vmBase + 0..13`,
`fnTable` at `vmBase + fnTableBase`, and encoded code at `vmBase + codeBase`. -/
@[expose] def vmBootLoader {r : Nat} (hr : 16 ≤ r) (prog : VMProg)
    (vmBase fnTableBase codeBase callStackBase frameBase initHP : Nat) : RAMProgram r :=
  [.const (vmReg hr 2 (by omega)) 1] ++
  emitRegion hr vmBase (bootControlWords fnTableBase codeBase callStackBase frameBase initHP) ++
  emitRegion hr (vmBase + fnTableBase) (fnTableWords prog) ++
  emitRegion hr (vmBase + codeBase) (codeWords prog)

theorem emitWordList_length {r : Nat} (hr : 16 ≤ r) (ws : List Nat) :
    (emitWordList hr ws).length = 3 * ws.length := by
  induction ws with
  | nil => rfl
  | cons v vs ih => simp [emitWordList, emitWord, ih]; omega

theorem fnTableWordsAux_length (acc : Nat) (fns : List VMFunc) :
    (fnTableWordsAux acc fns).length = fns.length := by
  induction fns generalizing acc with
  | nil => rfl
  | cons fn rest ih => simp [fnTableWordsAux, ih]

theorem fnTableWords_length (prog : VMProg) : (fnTableWords prog).length = prog.size := by
  simp [fnTableWords, fnTableWordsAux_length]

theorem fnTableWordsAux_getElem (acc : Nat) (fns : List VMFunc) (i : Nat)
    (hi : i < fns.length) :
    (fnTableWordsAux acc fns)[i]'(by rw [fnTableWordsAux_length]; exact hi) =
      acc + ((fns.take i).map Array.size).sum * 4 := by
  induction fns generalizing acc i with
  | nil => simp at hi
  | cons fn rest ih =>
      cases i with
      | zero => simp [fnTableWordsAux]
      | succ i =>
          simp only [fnTableWordsAux, List.getElem_cons_succ, List.take_succ_cons,
            List.map_cons, List.sum_cons]
          rw [ih (acc + 4 * fn.size) i (by simpa using hi)]
          omega

theorem fnTableWords_getElem (prog : VMProg) (fnId : Nat) (hFn : fnId < prog.size) :
    (fnTableWords prog)[fnId]'(by rw [fnTableWords_length]; exact hFn) = fnStartOff prog fnId := by
  have := fnTableWordsAux_getElem 0 prog.toList fnId (by simpa using hFn)
  simpa [fnTableWords, fnStartOff] using this

theorem funcCodeWords_length (fn : VMFunc) : (funcCodeWords fn).length = 4 * fn.size := by
  unfold funcCodeWords
  have h : ∀ xs : List VMInstr, (xs.flatMap instrWords).length = 4 * xs.length := by
    intro xs; induction xs with
    | nil => rfl
    | cons x xs ih => simp [instrWords, ih]; omega
  simpa using h fn.toList

theorem codeWords_length (prog : VMProg) : (codeWords prog).length = 4 * totalInstrs prog := by
  unfold codeWords totalInstrs
  have h : ∀ fns : List VMFunc,
      (fns.flatMap funcCodeWords).length = 4 * (fns.map Array.size).sum := by
    intro fns; induction fns with
    | nil => rfl
    | cons fn rest ih => simp [funcCodeWords_length, ih]; omega
  exact h prog.toList

theorem vmBootLoader_length {r : Nat} (hr : 16 ≤ r) (prog : VMProg)
    (vmBase fnTableBase codeBase callStackBase frameBase initHP : Nat) :
    (vmBootLoader hr prog vmBase fnTableBase codeBase callStackBase frameBase initHP).length =
      46 + 3 * prog.size + 12 * totalInstrs prog := by
  simp only [vmBootLoader, emitRegion, bootControlWords, List.length_append, List.length_cons,
    List.length_nil, emitWordList_length, fnTableWords_length, codeWords_length]
  omega

theorem emitWordList_macroFree {r : Nat} (hr : 16 ≤ r) (ws : List Nat) :
    MacroFree (emitWordList hr ws) := by
  induction ws with
  | nil => intro _ h; simp [emitWordList] at h
  | cons v vs ih =>
      refine macroFree_append ?_ ih
      intro ins hm; simp [emitWord] at hm
      rcases hm with rfl | rfl | rfl <;> simp

theorem vmBootLoader_macroFree {r : Nat} (hr : 16 ≤ r) (prog : VMProg)
    (vmBase fnTableBase codeBase callStackBase frameBase initHP : Nat) :
    MacroFree (vmBootLoader hr prog vmBase fnTableBase codeBase callStackBase frameBase initHP) := by
  unfold vmBootLoader emitRegion
  refine macroFree_append (macroFree_append (macroFree_append ?_ (macroFree_append ?_ (emitWordList_macroFree hr _)))
    (macroFree_append ?_ (emitWordList_macroFree hr _)))
    (macroFree_append ?_ (emitWordList_macroFree hr _)) <;>
    (intro ins hm; simp at hm; subst hm; simp)

/-! ### 5a. Algebraic `ramProgramBits` Bounds for `vmBootLoader` -/

theorem emitWord_bits {r : Nat} (hr : 16 ≤ r) (v : Nat) :
    ((emitWord hr v).map ramInstrBits).sum = 36 + natFieldBits v := by
  have h0 : natFieldBits 0 = 2 := by simp [natFieldBits, natToBits]
  have h1 : natFieldBits 1 = 4 := by simp [natFieldBits, natToBits]
  have h2 : natFieldBits 2 = 6 := by simp [natFieldBits, natToBits]
  simp only [emitWord, vmReg, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil,
    ramInstrBits, h0, h1, h2]
  omega

theorem emitWordList_bits {r : Nat} (hr : 16 ≤ r) (ws : List Nat) :
    ((emitWordList hr ws).map ramInstrBits).sum = 36 * ws.length + (ws.map natFieldBits).sum := by
  induction ws with
  | nil => simp [emitWordList]
  | cons v vs ih =>
      simp only [emitWordList, List.map_append, List.sum_append, emitWord_bits, ih,
        List.length_cons, List.map_cons, List.sum_cons]
      omega

theorem emitRegion_bits {r : Nat} (hr : 16 ≤ r) (base : Nat) (ws : List Nat) :
    ((emitRegion hr base ws).map ramInstrBits).sum =
      6 + natFieldBits base + 36 * ws.length + (ws.map natFieldBits).sum := by
  have h0 : natFieldBits 0 = 2 := by simp [natFieldBits, natToBits]
  simp only [emitRegion, List.map_append, List.sum_append, List.map_cons, List.map_nil,
    List.sum_cons, List.sum_nil, ramInstrBits, vmReg, h0, emitWordList_bits]
  omega

theorem fnTableWords_bits_le (prog : VMProg) :
    ((fnTableWords prog).map natFieldBits).sum ≤
      prog.size * natFieldBits (4 * totalInstrs prog) := by
  have hmem : ∀ v ∈ fnTableWords prog, natFieldBits v ≤ natFieldBits (4 * totalInstrs prog) := by
    intro v hv
    obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.1 hv
    have hi' : i < prog.size := by rwa [fnTableWords_length] at hi
    rw [fnTableWords_getElem prog i hi']
    exact natFieldBits_mono (fnStartOff_le_total prog i)
  have hlen : (fnTableWords prog).length = prog.size := fnTableWords_length prog
  have hsum : ∀ xs : List Nat, (∀ v ∈ xs, natFieldBits v ≤ natFieldBits (4 * totalInstrs prog)) →
      (xs.map natFieldBits).sum ≤ xs.length * natFieldBits (4 * totalInstrs prog) := by
    intro xs hxs
    induction xs with
    | nil => simp
    | cons x xs ih =>
        simp only [List.map_cons, List.sum_cons, List.length_cons]
        have h1 := hxs x (by simp)
        have h2 := ih (fun y hy => hxs y (by simp [hy]))
        rw [Nat.add_mul, Nat.one_mul]; omega
  simpa [hlen] using hsum (fnTableWords prog) hmem

/-- Exact algebraic `ramProgramBits` formula for `vmBootLoader` (zero list reduction). -/
theorem vmBootLoader_bits_exact {r : Nat} (hr : 16 ≤ r) (prog : VMProg)
    (vmBase fnTableBase codeBase callStackBase frameBase initHP : Nat) :
    ramProgramBits (vmBootLoader hr prog vmBase fnTableBase codeBase callStackBase frameBase initHP) ≤
      natFieldBits r + natFieldBits (46 + 3 * prog.size + 12 * totalInstrs prog) +
      144 * totalInstrs prog + progFieldBits prog +
      (36 + natFieldBits (4 * totalInstrs prog)) * prog.size +
      554 + natFieldBits vmBase + natFieldBits (vmBase + fnTableBase) +
      natFieldBits (vmBase + codeBase) + natFieldBits initHP + natFieldBits fnTableBase +
      natFieldBits codeBase + natFieldBits callStackBase + natFieldBits frameBase := by
  have h0 : natFieldBits 0 = 2 := by simp [natFieldBits, natToBits]
  have h1 : natFieldBits 1 = 4 := by simp [natFieldBits, natToBits]
  have h2 : natFieldBits 2 = 6 := by simp [natFieldBits, natToBits]
  unfold ramProgramBits
  rw [vmBootLoader_length]
  simp only [vmBootLoader, List.map_append, List.sum_append, List.map_cons, List.map_nil,
    List.sum_cons, List.sum_nil, ramInstrBits, vmReg, h1, h2, emitRegion_bits,
    fnTableWords_length, codeWords_length]
  have hfn := fnTableWords_bits_le prog
  have hctrl : ((bootControlWords fnTableBase codeBase callStackBase frameBase initHP).map
      natFieldBits).sum =
      18 + natFieldBits initHP + natFieldBits fnTableBase + natFieldBits codeBase +
      natFieldBits callStackBase + natFieldBits frameBase := by
    simp only [bootControlWords, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, h0]
    omega
  have hctrlLen : (bootControlWords fnTableBase codeBase callStackBase frameBase initHP).length = 14 := rfl
  rw [hctrl, hctrlLen]
  unfold progFieldBits
  have : (36 + natFieldBits (4 * totalInstrs prog)) * prog.size =
      36 * prog.size + prog.size * natFieldBits (4 * totalInstrs prog) := by
    rw [Nat.add_mul, Nat.mul_comm (natFieldBits _) prog.size]
  omega

/-- Algebraic `ramProgramBits` bound matching `≤ 220 * totalInstrs prog + 1000 * prog.size + 4096`
when per-instruction operand field bits average `≤ 76` (for `w ≤ 192`). -/
theorem vmBootLoader_bits_le {r : Nat} (hr : 16 ≤ r) (prog : VMProg)
    (vmBase fnTableBase codeBase callStackBase frameBase initHP : Nat)
    (hrB : r < 2 ^ 32)
    (hLenB : 46 + 3 * prog.size + 12 * totalInstrs prog < 2 ^ 32)
    (hLayoutB : vmBase + frameBase < 2 ^ 192)
    (hFnB : fnTableBase ≤ frameBase) (hCodeB : codeBase ≤ frameBase)
    (hCSB : callStackBase ≤ frameBase) (hHPB : initHP < 2 ^ 192)
    (hFieldB : progFieldBits prog ≤ 76 * totalInstrs prog) :
    ramProgramBits (vmBootLoader hr prog vmBase fnTableBase codeBase callStackBase frameBase initHP) ≤
      220 * totalInstrs prog + 1000 * prog.size + 4096 := by
  have hEx := vmBootLoader_bits_exact hr prog vmBase fnTableBase codeBase callStackBase frameBase initHP
  have hrBits : natFieldBits r ≤ 66 := natFieldBits_le_of_lt_pow (k := 32) hrB
  have hLenBits : natFieldBits (46 + 3 * prog.size + 12 * totalInstrs prog) ≤ 66 :=
    natFieldBits_le_of_lt_pow (k := 32) hLenB
  have hTotBits : natFieldBits (4 * totalInstrs prog) ≤ 66 :=
    natFieldBits_le_of_lt_pow (k := 32) (by omega)
  have h386 : ∀ x, x < 2 ^ 192 → natFieldBits x ≤ 386 :=
    fun x hx => natFieldBits_le_of_lt_pow (k := 192) hx
  have h1 := h386 vmBase (by omega)
  have h2 := h386 (vmBase + fnTableBase) (by omega)
  have h3 := h386 (vmBase + codeBase) (by omega)
  have h4 := h386 initHP hHPB
  have h5 := h386 fnTableBase (by omega)
  have h6 := h386 codeBase (by omega)
  have h7 := h386 callStackBase (by omega)
  have h8 := h386 frameBase (by omega)
  have hmul : (36 + natFieldBits (4 * totalInstrs prog)) * prog.size ≤ 102 * prog.size :=
    Nat.mul_le_mul_right _ (by omega)
  omega

/-- Unconditional `w ≤ 192` `ramProgramBits` bound for any `progFitsW w prog` program
(even with arbitrary 192-bit immediates). -/
theorem vmBootLoader_bits_le_w192 {r w : Nat} (hr : 16 ≤ r) (hw64 : 64 ≤ w) (hw192 : w ≤ 192)
    (prog : VMProg) (hProgFit : progFitsW w prog)
    (vmBase fnTableBase codeBase callStackBase frameBase initHP : Nat)
    (hrB : r < 2 ^ 32)
    (hLenB : 46 + 3 * prog.size + 12 * totalInstrs prog < 2 ^ 32)
    (hLayoutB : vmBase + frameBase < 2 ^ 192)
    (hFnB : fnTableBase ≤ frameBase) (hCodeB : codeBase ≤ frameBase)
    (hCSB : callStackBase ≤ frameBase) (hHPB : initHP < 2 ^ 192) :
    ramProgramBits (vmBootLoader hr prog vmBase fnTableBase codeBase callStackBase frameBase initHP) ≤
      1312 * totalInstrs prog + 1000 * prog.size + 4096 := by
  have hEx := vmBootLoader_bits_exact hr prog vmBase fnTableBase codeBase callStackBase frameBase initHP
  have hrBits : natFieldBits r ≤ 66 := natFieldBits_le_of_lt_pow (k := 32) hrB
  have hLenBits : natFieldBits (46 + 3 * prog.size + 12 * totalInstrs prog) ≤ 66 :=
    natFieldBits_le_of_lt_pow (k := 32) hLenB
  have hTotBits : natFieldBits (4 * totalInstrs prog) ≤ 66 :=
    natFieldBits_le_of_lt_pow (k := 32) (by omega)
  have h386 : ∀ x, x < 2 ^ 192 → natFieldBits x ≤ 386 :=
    fun x hx => natFieldBits_le_of_lt_pow (k := 192) hx
  have hFieldW : progFieldBits prog ≤ 1168 * totalInstrs prog := by
    have hpow : 2 ^ w ≤ 2 ^ 192 := Nat.pow_le_pow_right (by omega) hw192
    have hInstr : ∀ ins, instrFitsW w ins → (instrWords ins |>.map natFieldBits).sum ≤ 1168 := by
      intro ins hf
      have he := encodeVMInstr_fits hw64 hf
      have hop : (encodeVMInstr ins).1 < 16 := ISA.encodeVMInstr_opcode_lt ins
      simp only [instrWords, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]
      have b0 := natFieldBits_le_10_of_lt_16 hop
      have b1 := h386 _ (Nat.lt_of_lt_of_le he.2.1 hpow)
      have b2 := h386 _ (Nat.lt_of_lt_of_le he.2.2.1 hpow)
      have b3 := h386 _ (Nat.lt_of_lt_of_le he.2.2.2 hpow)
      omega
    have hList : ∀ fns : List VMFunc,
        (∀ fn ∈ fns, ∀ ins ∈ fn.toList, instrFitsW w ins) →
        ((fns.flatMap funcCodeWords).map natFieldBits).sum ≤ 1168 * (fns.map Array.size).sum := by
      intro fns hfns
      induction fns with
      | nil => simp
      | cons fn rest ih =>
          simp only [List.flatMap_cons, List.map_append, List.sum_append, List.map_cons, List.sum_cons]
          have hfn : ((funcCodeWords fn).map natFieldBits).sum ≤ 1168 * fn.size := by
            have h1 : ∀ xs : List VMInstr, (∀ ins ∈ xs, instrFitsW w ins) →
                ((xs.flatMap instrWords).map natFieldBits).sum ≤ 1168 * xs.length := by
              intro xs hxs; induction xs with
              | nil => simp
              | cons x xs ihx =>
                  simp only [List.flatMap_cons, List.map_append, List.sum_append, List.length_cons]
                  have := hInstr x (hxs x (by simp))
                  have := ihx (fun y hy => hxs y (by simp [hy]))
                  omega
            simpa [funcCodeWords] using h1 fn.toList (hfns fn (by simp))
          have hrest := ih (fun f hf => hfns f (by simp [hf]))
          omega
    apply hList prog.toList
    intro fn hfn ins hins
    obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.1 hfn
    obtain ⟨j, hj, rfl⟩ := List.mem_iff_getElem.1 hins
    exact hProgFit i j (by simpa using hi) (by simpa using hj)
  have h1 := h386 vmBase (by omega)
  have h2 := h386 (vmBase + fnTableBase) (by omega)
  have h3 := h386 (vmBase + codeBase) (by omega)
  have h4 := h386 initHP hHPB
  have h5 := h386 fnTableBase (by omega)
  have h6 := h386 codeBase (by omega)
  have h7 := h386 callStackBase (by omega)
  have h8 := h386 frameBase (by omega)
  have hmul : (36 + natFieldBits (4 * totalInstrs prog)) * prog.size ≤ 102 * prog.size :=
    Nat.mul_le_mul_right _ (by omega)
  omega

/-! ### 5b. Functional Correctness of `vmBootLoader` -/

section BootSpec

variable {ι : Type} {spec : OracleSpec ι}
  [BitCodec spec.Domain] [BitCodec (Σ q : spec.Domain, spec.Range q)]

private theorem writeWords_cons (m : Nat → Nat) (a v : Nat) (vs : List Nat) :
    writeWords (Function.update m a v) (a + 1) vs = writeWords m a (v :: vs) := by
  funext i
  unfold writeWords
  by_cases hi : i = a
  · subst i
    simp
  · simp only [Function.update_of_ne hi]
    by_cases h1 : a + 1 ≤ i ∧ i < a + 1 + vs.length
    · have h2 : a ≤ i ∧ i < a + (v :: vs).length := by simp; omega
      simp only [h1, h2]
      have : i - a = (i - (a + 1)) + 1 := by omega
      rw [this]; rfl
    · have h2 : ¬ (a ≤ i ∧ i < a + (v :: vs).length) := by simp only [List.length_cons]; omega
      simp only [h1, h2, ite_false]

private theorem writeWords_nil (m : Nat → Nat) (a : Nat) :
    writeWords m a [] = m := by
  funext i; simp only [writeWords, List.length_nil]
  split_ifs with h
  · omega
  · rfl

private theorem writeWords_get_in (m : Nat → Nat) (a : Nat) (ws : List Nat) {i : Nat}
    (hi : i < ws.length) :
    writeWords m a ws (a + i) = ws[i] := by
  unfold writeWords
  have hc : a ≤ a + i ∧ a + i < a + ws.length := by omega
  simp [hc, List.getD_eq_getElem?_getD, hi]

private theorem writeWords_get_out (m : Nat → Nat) (a : Nat) (ws : List Nat) {x : Nat}
    (hout : x < a ∨ a + ws.length ≤ x) :
    writeWords m a ws x = m x := by
  unfold writeWords
  have hc : ¬ (a ≤ x ∧ x < a + ws.length) := by omega
  simp [hc]

private theorem emitWordList_spec {r : Nat} (hr : 16 ≤ r) {w : Nat} {M : RAMMacros}
    {p : RAMProgram r} {o : Nat} (ws : List Nat) (hBlk : BlockAt p o (emitWordList hr ws))
    (hVals : ∀ v ∈ ws, Fits w v) :
    ∃ g : RAMCfg r → RAMCfg r, BlockSpec (spec := spec) w M p o (3 * ws.length)
      (fun c => c.data.regs (vmReg hr 2 (by omega)) = 1 ∧
        Fits w (c.data.regs (vmReg hr 0 (by omega)) + ws.length))
      (fun c c' => c' = g c ∧
        c'.data.mem = writeWords c.data.mem (c.data.regs (vmReg hr 0 (by omega))) ws ∧
        c'.queries = c.queries ∧
        (∀ i : Fin r, 2 ≤ i.val → c'.data.regs i = c.data.regs i))
      (3 * ws.length) (fun c => pure (some (g c))) := by
  induction ws generalizing o with
  | nil =>
      refine ⟨id, ?_⟩
      exact (CodeSpec.skip (Pre := fun c => c.pc = o ∧
          c.data.regs (vmReg hr 2 (by omega)) = 1 ∧ Fits w (c.data.regs (vmReg hr 0 (by omega)) + 0))
        (fun c hc => by simp only [List.length_nil, Nat.mul_zero, InR]; omega)).mono
        (fun c ⟨hpc, h1, h2⟩ => ⟨hpc, h1, by simpa using h2⟩)
        (fun c c' hc h => by
          subst h; exact ⟨by simp [hc.1], rfl, (writeWords_nil _ _).symm, rfl, fun _ _ => rfl⟩)
        le_rfl
  | cons v vs ih =>
      have hBlkHd : BlockAt p o (emitWord hr v) := hBlk.left
      have hBlkTl : BlockAt p (o + 3) (emitWordList hr vs) := by
        simpa [emitWord] using hBlk.right
      obtain ⟨gTl, hTl⟩ := ih hBlkTl (fun x hx => hVals x (by simp [hx]))
      let r0 := vmReg hr 0 (by omega)
      let r1 := vmReg hr 1 (by omega)
      let r2 := vmReg hr 2 (by omega)
      have hv : Fits w v := hVals v (by simp)
      have hg0 : p[o]? = some (.const r1 v) := by simpa [emitWord] using hBlkHd.get (i := 0) (by simp [emitWord])
      have hg1 : p[o + 1]? = some (.store r0 r1) := by simpa [emitWord] using hBlkHd.get (i := 1) (by simp [emitWord])
      have hg2 : p[o + 2]? = some (.bin .add r0 r0 r2) := by simpa [emitWord] using hBlkHd.get (i := 2) (by simp [emitWord])
      let f0 : RAMCfg r → RAMCfg r := fun c => adv c (c.data.set r1 v) c.touched
      let f1 : RAMCfg r → RAMCfg r := fun c =>
        adv c ⟨c.data.regs, Function.update c.data.mem (c.data.regs r0) (c.data.regs r1)⟩
          (insert (c.data.regs r0) c.touched)
      let f2 : RAMCfg r → RAMCfg r := fun c =>
        adv c (c.data.set r0 (c.data.regs r0 + c.data.regs r2)) c.touched
      let fStep : RAMCfg r → RAMCfg r := fun c => f2 (f1 (f0 c))
      have hStep := blockSpec_seqDet
        (blockSpec_seqDet
          (blockSpec_mono (spec_const (spec := spec) (w := w) (M := M) r1 v hg0 hv)
            (Pre' := fun c => c.data.regs r2 = 1 ∧ Fits w (c.data.regs r0 + (v :: vs).length))
            (fun _ _ _ => trivial) (fun _ _ _ _ _ h => h) le_rfl)
          (spec_store (spec := spec) (w := w) (M := M) r0 r1 hg1)
          (fun _ _ _ _ => trivial))
        (spec_bin (spec := spec) (w := w) (M := M) .add r0 r0 r2 hg2)
        (fun c _ ⟨hr2, hfit⟩ _ => by
          simp [RAMData.set, RAMBinOp.eval, r0, r1, r2, hr2, Fits] at hfit ⊢
          omega)
      have hAll := hStep.seq hTl (by
        rintro c _ _ ⟨hr2, hfit⟩ _ rfl
        simp [RAMData.set, RAMBinOp.eval, r0, r1, r2, hr2, Fits] at hfit ⊢
        omega)
      refine ⟨fun c => gTl (fStep c), ?_⟩
      have hlen : 3 + 3 * vs.length = 3 * (v :: vs).length := by simp; omega
      rw [← hlen]
      refine blockSpec_mono (hAll.congr_f (fun c _ => by dsimp only [fStep, f0, f1, f2]; simp only [RAMBinOp.eval, obind_pure_some]))
        (fun _ _ h => h) ?_ (by omega)
      rintro c c' _ ⟨hr2, _⟩ _ ⟨_, rfl, rfl, hmem, hq, hregs⟩
      refine ⟨rfl, ?_, hq, ?_⟩
      · rw [hmem]
        simp only [adv_data, RAMData.set, RAMBinOp.eval, Function.update_apply,
          r0, r1, r2, vmReg_eq_iff, Nat.reduceEqDiff, ite_true, ite_false, hr2]
        exact writeWords_cons c.data.mem (c.data.regs r0) v vs
      · intro i hi
        rw [hregs i hi]
        have hne0 : i ≠ r0 := fun h => by rw [h] at hi; simp [r0, vmReg] at hi
        have hne1 : i ≠ r1 := fun h => by rw [h] at hi; simp [r1, vmReg] at hi
        simp [RAMData.set, Function.update_of_ne hne0, Function.update_of_ne hne1]

private theorem emitRegion_spec {r : Nat} (hr : 16 ≤ r) {w : Nat} {M : RAMMacros}
    {p : RAMProgram r} {o : Nat} (base : Nat) (ws : List Nat)
    (hBlk : BlockAt p o (emitRegion hr base ws))
    (hFit : Fits w (base + ws.length)) (hVals : ∀ v ∈ ws, Fits w v) :
    ∃ g : RAMCfg r → RAMCfg r, BlockSpec (spec := spec) w M p o (1 + 3 * ws.length)
      (fun c => c.data.regs (vmReg hr 2 (by omega)) = 1)
      (fun c c' => c' = g c ∧ c'.data.mem = writeWords c.data.mem base ws ∧
        c'.queries = c.queries ∧
        (∀ i : Fin r, 2 ≤ i.val → c'.data.regs i = c.data.regs i))
      (1 + 3 * ws.length) (fun c => pure (some (g c))) := by
  have hBaseFit : Fits w base := Nat.lt_of_le_of_lt (Nat.le_add_right _ _) hFit
  have hg0 : p[o]? = some (.const (vmReg hr 0 (by omega)) base) :=
    hBlk.left.singleton
  have hBlkTl : BlockAt p (o + 1) (emitWordList hr ws) := by simpa using hBlk.right
  obtain ⟨gTl, hTl⟩ := emitWordList_spec (spec := spec) hr ws hBlkTl hVals
  let f0 : RAMCfg r → RAMCfg r := fun c => adv c (c.data.set (vmReg hr 0 (by omega)) base) c.touched
  have h0 := blockSpec_mono (spec_const (spec := spec) (w := w) (M := M) (vmReg hr 0 (by omega)) base hg0 hBaseFit)
    (Pre' := fun c => c.data.regs (vmReg hr 2 (by omega)) = 1)
    (fun _ _ _ => trivial) (fun _ _ _ _ _ h => h) le_rfl
  have hAll := h0.seq hTl (by
    rintro c _ _ hr2 _ rfl
    simp [RAMData.set, hr2, hFit])
  refine ⟨fun c => gTl (f0 c), blockSpec_mono (hAll.congr_f (fun c _ => by dsimp only [f0]; rw [obind_pure_some]))
    (fun _ _ h => h) ?_ le_rfl⟩
  rintro c c' _ _ _ ⟨_, rfl, rfl, hmem, hq, hregs⟩
  refine ⟨rfl, ?_, hq, ?_⟩
  · simpa [RAMData.set] using hmem
  · intro i hi
    rw [hregs i hi]
    have hne0 : i ≠ vmReg hr 0 (by omega) := fun h => by rw [h] at hi; simp [vmReg] at hi
    simp [RAMData.set, Function.update_of_ne hne0]

private theorem codeWords_getElem (prog : VMProg) {fnId pc k : Nat}
    (hFn : fnId < prog.size) (hPC : pc < prog[fnId].size) (hk : k < 4) :
    (codeWords prog)[fnStartOff prog fnId + 4 * pc + k]'(by
      rw [codeWords_length]
      have := fnStartOff_add_le_total prog hFn hPC; omega) =
    (instrWords prog[fnId][pc])[k]'(by simp [instrWords]; exact hk) := by
  have hInstrLen : ∀ xs : List VMInstr, (xs.flatMap instrWords).length = 4 * xs.length := by
    intro xs; induction xs with
    | nil => rfl
    | cons _ _ ih => simp [instrWords, ih]; omega
  have hFlatLen : ∀ fns : List VMFunc,
      (fns.flatMap funcCodeWords).length = 4 * (fns.map Array.size).sum := by
    intro fns; induction fns with
    | nil => rfl
    | cons _ _ ih => simp [funcCodeWords_length, ih]; omega
  have hFunc : ∀ (xs : List VMInstr) (j : Nat) (hj : j < xs.length),
      (xs.flatMap instrWords)[4 * j + k]'(by rw [hInstrLen]; omega) =
      (instrWords xs[j])[k]'(by simp [instrWords]; exact hk) := by
    intro xs; induction xs with
    | nil => intro j hj; simp at hj
    | cons x xs ih =>
        intro j hj
        cases j with
        | zero =>
            simp only [List.flatMap_cons, Nat.mul_zero, Nat.zero_add, List.getElem_cons_zero]
            rw [List.getElem_append_left (by simp [instrWords]; exact hk)]
        | succ j =>
            simp only [List.flatMap_cons, List.getElem_cons_succ]
            rw [List.getElem_append_right (by simp [instrWords]; omega)]
            have hidx : 4 * (j + 1) + k - (instrWords x).length = 4 * j + k := by
              simp [instrWords]; omega
            simp only [hidx]
            exact ih j (by simpa using hj)
  have hProg : ∀ (fns : List VMFunc) (fi : Nat) (hfi : fi < fns.length)
      (pj : Nat) (hpj : pj < fns[fi].size),
      (fns.flatMap funcCodeWords)[((fns.take fi).map Array.size).sum * 4 + 4 * pj + k]'(by
        rw [hFlatLen]
        have htake := list_take_add_le_sum (fns.map Array.size) fi (by simp [hfi])
        rw [← List.map_take] at htake
        have hg : (fns.map Array.size)[fi]'(by simp [hfi]) = fns[fi].size := by simp
        rw [hg] at htake; omega) =
      (instrWords fns[fi][pj])[k]'(by simp [instrWords]; exact hk) := by
    intro fns; induction fns with
    | nil => intro fi hfi; simp at hfi
    | cons fn rest ih =>
        intro fi hfi pj hpj
        cases fi with
        | zero =>
            simp only [List.getElem_cons_zero] at hpj
            simp only [List.flatMap_cons, List.take_zero, List.map_nil, List.sum_nil,
              Nat.zero_mul, Nat.zero_add, List.getElem_cons_zero]
            rw [List.getElem_append_left (by rw [funcCodeWords_length]; omega)]
            exact hFunc fn.toList pj (by simpa using hpj)
        | succ fi =>
            simp only [List.flatMap_cons, List.take_succ_cons, List.map_cons, List.sum_cons,
              List.getElem_cons_succ]
            rw [List.getElem_append_right (by rw [funcCodeWords_length]; omega)]
            have hidx : (fn.size + ((rest.take fi).map Array.size).sum) * 4 + 4 * pj + k -
                (funcCodeWords fn).length =
                ((rest.take fi).map Array.size).sum * 4 + 4 * pj + k := by
              rw [funcCodeWords_length]; omega
            simp only [hidx]
            exact ih fi (by simpa using hfi) pj (by simpa using hpj)
  exact hProg prog.toList fnId (by simpa using hFn) pc (by simpa using hPC)

/-- Initial mathematical `VMState` established by `vmBootLoader`. -/
@[expose] def initVMState (initHP : Nat) (initMem : Nat → Nat) (initQueries : Nat)
    (vmBase frameBase : Nat) : VMState where
  curFn := 0
  pc := 0
  fp := 0
  hp := initHP
  mem := fun a => initMem (vmBase + frameBase + a)
  callStack := []
  bank0 := initMem
  advSite := 0
  qPtr := 0
  qLen := 0
  outPtr := 0
  outLen := 0
  steps := 0
  bulkWords := 0
  queries := initQueries

/-- Full correctness and boot-time specification for `vmBootLoader`: establishes `VMStateRel`
at `initVMState` while preserving Bank 0 (`< vmBase`), VM data (`≥ vmBase + frameBase`),
and all adversary registers (`≥ 16`), in `46 + 3 * prog.size + 12 * totalInstrs prog` steps
(`≤ 16 * totalInstrs prog + 64 * prog.size + 256`). -/
theorem vmBootLoader_spec {r : Nat} (hr : 16 ≤ r) {w : Nat} (hw : 64 ≤ w) {M : RAMMacros}
    {p : RAMProgram r} {o : Nat} (prog : VMProg) (vmBase : Nat) (layout : VMLayout) (initHP : Nat)
    (hWF : layout.WellFormed prog)
    (hProgFit : progFitsW w prog)
    (hFitFrame : Fits w (vmBase + layout.frameBase))
    (hFitHP : Fits w initHP)
    (hBlk : BlockAt p o
      (vmBootLoader hr prog vmBase layout.fnTableBase layout.codeBase layout.callStackBase layout.frameBase initHP)) :
    ∃ g : RAMCfg r → RAMCfg r, BlockSpec (spec := spec) w M p o
      (46 + 3 * prog.size + 12 * totalInstrs prog)
      (fun _ => True)
      (fun c c' => c' = g c ∧
        VMStateRel vmBase layout prog (initVMState initHP c.data.mem c.queries vmBase layout.frameBase) c' ∧
        c'.queries = c.queries ∧
        (∀ i : Fin r, 16 ≤ i.val → c'.data.regs i = c.data.regs i))
      (46 + 3 * prog.size + 12 * totalInstrs prog)
      (fun c => pure (some (g c))) := by
  have h1fit : Fits w 1 := by
    simp only [Fits]; have := Nat.pow_le_pow_right (by omega : 1 ≤ 2) hw; omega
  have h0fit : Fits w 0 := by simp only [Fits]; exact Nat.two_pow_pos w
  have hFnFit : Fits w layout.fnTableBase :=
    Nat.lt_of_le_of_lt (by have := hWF.code_ge; have := hWF.callStack_ge; have := hWF.frame_ge; omega) hFitFrame
  have hCodeFit : Fits w layout.codeBase :=
    Nat.lt_of_le_of_lt (by have := hWF.callStack_ge; have := hWF.frame_ge; omega) hFitFrame
  have hCSFit : Fits w layout.callStackBase :=
    Nat.lt_of_le_of_lt (by have := hWF.frame_ge; omega) hFitFrame
  have hFrFit : Fits w layout.frameBase :=
    Nat.lt_of_le_of_lt (by omega) hFitFrame
  have hBlk0 : p[o]? = some (.const (vmReg hr 2 (by omega)) 1) :=
    hBlk.left.left.left.singleton
  have hBlk1 : BlockAt p (o + 1)
      (emitRegion hr vmBase (bootControlWords layout.fnTableBase layout.codeBase layout.callStackBase layout.frameBase initHP)) := by
    simpa using hBlk.left.left.right
  have hBlk2 : BlockAt p (o + 44) (emitRegion hr (vmBase + layout.fnTableBase) (fnTableWords prog)) := by
    simpa [emitRegion, bootControlWords, emitWordList_length, Nat.add_assoc] using hBlk.left.right
  have hBlk3 : BlockAt p (o + (45 + 3 * prog.size))
      (emitRegion hr (vmBase + layout.codeBase) (codeWords prog)) := by
    have h := hBlk.right
    have hlen : (([.const (vmReg hr 2 (by omega)) 1] ++
        emitRegion hr vmBase (bootControlWords layout.fnTableBase layout.codeBase layout.callStackBase layout.frameBase initHP) ++
        emitRegion hr (vmBase + layout.fnTableBase) (fnTableWords prog)) : RAMProgram r).length =
        45 + 3 * prog.size := by
      simp only [emitRegion, bootControlWords, List.length_append, List.length_cons,
        List.length_nil, emitWordList_length, fnTableWords_length]; omega
    rw [hlen] at h; exact h
  have hCtrlVals : ∀ v ∈ bootControlWords layout.fnTableBase layout.codeBase layout.callStackBase layout.frameBase initHP,
      Fits w v := by
    intro v hv
    simp only [bootControlWords, List.mem_cons, List.not_mem_nil, or_false] at hv
    rcases hv with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
      assumption
  obtain ⟨g1, h1⟩ := emitRegion_spec (spec := spec) hr vmBase _ hBlk1
    (Nat.lt_of_le_of_lt (by
      have := hWF.fnTable_ge; have := hWF.code_ge; have := hWF.callStack_ge; have := hWF.frame_ge
      simp [bootControlWords]; omega) hFitFrame) hCtrlVals
  have hFnVals : ∀ v ∈ fnTableWords prog, Fits w v := by
    intro v hv
    obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.1 hv
    have hi' : i < prog.size := by rwa [fnTableWords_length] at hi
    rw [fnTableWords_getElem prog i hi']
    have := fnStartOff_le_total prog i
    have := hWF.callStack_ge; have := hWF.frame_ge
    exact Nat.lt_of_le_of_lt (by omega) hFitFrame
  obtain ⟨g2, h2⟩ := emitRegion_spec (spec := spec) hr (vmBase + layout.fnTableBase) (fnTableWords prog)
    hBlk2 (Nat.lt_of_le_of_lt (by
      rw [fnTableWords_length]
      have := hWF.code_ge; have := hWF.callStack_ge; have := hWF.frame_ge; omega) hFitFrame) hFnVals
  have hCodeVals : ∀ v ∈ codeWords prog, Fits w v := by
    intro v hv
    simp only [codeWords, funcCodeWords, List.mem_flatMap] at hv
    rcases hv with ⟨fn, hfn, ins, hins, hv⟩
    obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.1 hfn
    obtain ⟨j, hj, rfl⟩ := List.mem_iff_getElem.1 hins
    have he := encodeVMInstr_fits hw (hProgFit i j (by simpa using hi) (by simpa using hj))
    simp only [instrWords, List.mem_cons, List.not_mem_nil, or_false] at hv
    rcases hv with rfl | rfl | rfl | rfl <;> [exact he.1; exact he.2.1; exact he.2.2.1; exact he.2.2.2]
  obtain ⟨g3, h3⟩ := emitRegion_spec (spec := spec) hr (vmBase + layout.codeBase) (codeWords prog)
    hBlk3 (Nat.lt_of_le_of_lt (by
      rw [codeWords_length]
      have := hWF.callStack_ge; have := hWF.frame_ge; omega) hFitFrame) hCodeVals
  let f0 : RAMCfg r → RAMCfg r := fun c => adv c (c.data.set (vmReg hr 2 (by omega)) 1) c.touched
  have h01 := (spec_const (spec := spec) (w := w) (M := M) (vmReg hr 2 (by omega)) 1 hBlk0 h1fit).seq h1
    (by rintro c _ _ _ _ rfl; simp [RAMData.set])
  have h012 := h01.seq (by simpa [bootControlWords, Nat.add_assoc] using h2)
    (by rintro c _ _ _ _ ⟨_, rfl, rfl, _, _, hregs⟩; rw [hregs _ (by simp [vmReg])]; simp [RAMData.set])
  have h0123 := h012.seq (by
      have hlen : 1 + 43 + (1 + 3 * (fnTableWords prog).length) = 45 + 3 * prog.size := by
        rw [fnTableWords_length]; omega
      simpa [bootControlWords, hlen, Nat.add_assoc] using h3)
    (by
      rintro c _ _ _ _ ⟨_, ⟨_, rfl, rfl, _, _, hregs1⟩, rfl, _, _, hregs2⟩
      rw [hregs2 _ (by simp [vmReg]), hregs1 _ (by simp [vmReg])]; simp [RAMData.set])
  refine ⟨fun c => g3 (g2 (g1 (f0 c))), ?_⟩
  have hTotLen : 1 + (1 + 3 * (bootControlWords layout.fnTableBase layout.codeBase layout.callStackBase layout.frameBase initHP).length) +
      (1 + 3 * (fnTableWords prog).length) + (1 + 3 * (codeWords prog).length) =
      46 + 3 * prog.size + 12 * totalInstrs prog := by
    rw [fnTableWords_length, codeWords_length]; simp [bootControlWords]; omega
  rw [← hTotLen]
  refine blockSpec_mono (h0123.congr_f (fun c _ => by dsimp only [f0]; simp [obind_pure_some]))
    (fun _ _ h => h) ?_ (by omega)
  rintro c c' _ _ _ ⟨c3, ⟨c2, ⟨c1, rfl, rfl, hm1, hq1, hr1⟩, rfl, hm2, hq2, hr2⟩, hc', hm3, hq3, hr3⟩
  have hFnGE := hWF.fnTable_ge
  have hCodeGE := hWF.code_ge
  have hCSGE := hWF.callStack_ge
  have hFrGE := hWF.frame_ge
  have hm3' : c'.data.mem = writeWords (writeWords (writeWords c.data.mem vmBase
      (bootControlWords layout.fnTableBase layout.codeBase layout.callStackBase layout.frameBase initHP))
      (vmBase + layout.fnTableBase) (fnTableWords prog))
      (vmBase + layout.codeBase) (codeWords prog) := by
    rw [hm3, hm2, hm1]; rfl
  have hCtrlAt : ∀ k (hk : k < 14),
      c'.data.mem (vmBase + k) =
        (bootControlWords layout.fnTableBase layout.codeBase layout.callStackBase layout.frameBase initHP)[k] := by
    intro k hk
    rw [hm3', writeWords_get_out _ _ _ (Or.inl (by omega)),
      writeWords_get_out _ _ _ (Or.inl (by omega)),
      writeWords_get_in _ _ _ hk]
  refine ⟨hc', ?_, by rw [hq3, hq2, hq1]; rfl, ?_⟩
  · refine
      { curFn := hCtrlAt 0 (by omega)
        pc := hCtrlAt 1 (by omega)
        fp := hCtrlAt 2 (by omega)
        hp := hCtrlAt 3 (by omega)
        advSite := hCtrlAt 4 (by omega)
        qPtr := hCtrlAt 5 (by omega)
        qLen := hCtrlAt 6 (by omega)
        outPtr := hCtrlAt 7 (by omega)
        outLen := hCtrlAt 8 (by omega)
        csp := by simpa [bootControlWords, initVMState] using hCtrlAt 9 (by omega)
        fnTableSlot := hCtrlAt 10 (by omega)
        codeSlot := hCtrlAt 11 (by omega)
        callStackSlot := hCtrlAt 12 (by omega)
        frameSlot := hCtrlAt 13 (by omega)
        progLoaded := ?_
        stackLoaded := trivial
        dataMem := fun a => by
          rw [hm3', writeWords_get_out _ _ _ (Or.inr (by rw [codeWords_length]; omega)),
            writeWords_get_out _ _ _ (Or.inr (by rw [fnTableWords_length]; omega)),
            writeWords_get_out _ _ _ (Or.inr (by simp [bootControlWords]; omega))]
          rfl
        bank0Mem := fun a ha => by
          rw [hm3', writeWords_get_out _ _ _ (Or.inl (by omega)),
            writeWords_get_out _ _ _ (Or.inl (by omega)),
            writeWords_get_out _ _ _ (Or.inl (by omega))]
          rfl
        queriesEq := by rw [hq3, hq2, hq1]; rfl }
    refine ⟨fun fnId hFn => ?_, fun fnId pc hFn hPC => ?_⟩
    · rw [hm3', writeWords_get_out _ _ _ (Or.inl (by omega)),
        writeWords_get_in _ _ _ (by rw [fnTableWords_length]; exact hFn)]
      exact fnTableWords_getElem prog fnId hFn
    · have hbd := fnStartOff_add_le_total prog hFn hPC
      have hcodeAt : ∀ k (hk : k < 4),
          c'.data.mem (vmBase + layout.codeBase + fnStartOff prog fnId + 4 * pc + k) =
          (instrWords prog[fnId][pc])[k]'(by simp [instrWords]; exact hk) := by
        intro k hk
        rw [hm3']
        have haddr : vmBase + layout.codeBase + fnStartOff prog fnId + 4 * pc + k =
            (vmBase + layout.codeBase) + (fnStartOff prog fnId + 4 * pc + k) := by omega
        rw [haddr, writeWords_get_in _ _ _ (by rw [codeWords_length]; omega)]
        exact codeWords_getElem prog hFn hPC hk
      exact ⟨by simpa [instrWords] using hcodeAt 0 (by omega),
        by simpa [instrWords] using hcodeAt 1 (by omega),
        by simpa [instrWords] using hcodeAt 2 (by omega),
        by simpa [instrWords] using hcodeAt 3 (by omega)⟩
  · intro i hi
    rw [hr3 i (by omega), hr2 i (by omega), hr1 i (by omega)]
    have hne2 : i ≠ vmReg hr 2 (by omega) := fun h => by rw [h] at hi; simp [vmReg] at hi
    simp [RAMData.set, Function.update_of_ne hne2]

theorem vmBootLoader_time_le (prog : VMProg) :
    46 + 3 * prog.size + 12 * totalInstrs prog ≤
      16 * totalInstrs prog + 64 * prog.size + 256 := by
  omega

end BootSpec

end
end Computational.Proofs.WordRAMVM.InterpreterBulk
