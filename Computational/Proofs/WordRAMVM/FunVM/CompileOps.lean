/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import Computational.Specifications.MainSecurity.OracleWordRAM
public import Computational.Proofs.WordRAMVM.ISA  -- proof-setup: allow-public-import
public import Computational.Proofs.WordRAMVM.Stmt  -- proof-setup: allow-public-import
public import Computational.Proofs.WordRAMVM.FunVM.Syntax  -- proof-setup: allow-public-import
public import Computational.Proofs.WordRAMVM.FunVM.Repr  -- proof-setup: allow-public-import
public import VCVio.OracleComp.Support

/-!
# Unified Single-Pass `FunTriple` Compiler and Core Atomic Ops (`WordRAMVM.FunVM.CompileOps`)

Defines the single-pass compiler judgment `FunTriple` combining coupled `vmRun` execution,
fuel-free step safety (`RunSafeOn` + `LocalStepSafe`), per-step `bank0` preservation,
`RegionPreserved` + `FrameRel`, exact `FCost` bounds, `StmtFitsW`, and `stmtCodeLen`.
Exports `funTriple_{skip,seq,ite,while}`, the straight-line executor (`straightStmt`, `detRun`,
`DetReach.of_detRun`), shared box/header emitters, and all 19 core/value/control/random ops.
-/

public section

set_option autoImplicit false

namespace Computational.Proofs.WordRAMVM.FunVM.CompileOps

open OracleComp OracleSpec
open MainSecurity (BitCodec Fits RAMBinOp wordsFor packBits unpackWords)
open Computational.Proofs.WordRAMVM.ISA (VMBulkOp VMStopKind VMInstr VMProg VMState VMResult
  instrFitsW fetchInstr memCopyRange memEqRange memLtRange vmBulkState vmStep vmRun
  vmRun_zero vmRun_succ vmRun_add memCopyRange_in memCopyRange_out)
open Computational.Proofs.WordRAMVM.Stmt (Stmt stmtCodeLen compileStmt compileStmt_length
  CodeAt CodeAt.singleton CodeAt_seq_left CodeAt_seq_right
  CodeAt_iteEq_branch CodeAt_iteEq_else CodeAt_iteEq_jmp CodeAt_iteEq_then
  CodeAt_iteLt_branch CodeAt_iteLt_else CodeAt_iteLt_jmp CodeAt_iteLt_then
  CodeAt_whileLt_branch CodeAt_whileLt_exitJmp CodeAt_whileLt_body CodeAt_whileLt_backJmp
  CodeAt_whileNeq_branch CodeAt_whileNeq_body CodeAt_whileNeq_backJmp)
open Computational.Proofs.WordRAMVM.FunVM.Syntax (FVal FBinOp FVar FStmt FCost FEnv
  sampleBytes sampleBytes_length fOptBind fOptMap evalPureAtom FBinOp.eval_of_toRAMBinOp?)
open Computational.Proofs.WordRAMVM.FunVM.Repr (ReprFVal FrameRel)

/-! ## 1. Cost Ordering, Word-Fit, Framing, and Straight-Line Helpers -/

@[expose] def costLe (a b : FCost) : Prop :=
  a.steps ≤ b.steps ∧ a.bulk ≤ b.bulk ∧ a.q ≤ b.q ∧ a.heap ≤ b.heap
@[expose] def costSub (a b : FCost) : FCost :=
  { steps := a.steps - b.steps, bulk := a.bulk - b.bulk, q := a.q - b.q, heap := a.heap - b.heap }

theorem costLe_refl (a : FCost) : costLe a a := ⟨Nat.le_refl _, Nat.le_refl _, Nat.le_refl _, Nat.le_refl _⟩
theorem costLe_zero (a : FCost) : costLe {} a := ⟨Nat.zero_le _, Nat.zero_le _, Nat.zero_le _, Nat.zero_le _⟩
theorem costLe_add_of_le_sub {a b c : FCost} (ha : costLe a c) (hb : costLe b (costSub c a)) : costLe (a + b) c := by
  rcases ha with ⟨h1, h2, h3, h4⟩; rcases hb with ⟨g1, g2, g3, g4⟩; dsimp [costSub] at g1 g2 g3 g4
  exact ⟨by change a.steps + b.steps ≤ c.steps; omega, by change a.bulk + b.bulk ≤ c.bulk; omega,
         by change a.q + b.q ≤ c.q; omega, by change a.heap + b.heap ≤ c.heap; omega⟩
@[expose] def seqList : List Stmt → Stmt | [] => .skip | s :: rest => .seq s (seqList rest)
@[expose] def instrToStmt : VMInstr → Stmt
  | .const d imm => .const d imm | .mov d s => .mov d s | .bin op d a b => .bin op d a b
  | .load d b o => .load d b o | .store b o v => .store b o v | .alloc d n => .alloc d n
  | .bulk op d s l => .bulk op d s l | .rand d b => .rand d b | _ => .skip
@[expose] def straightStmt (code : List VMInstr) : Stmt := seqList (code.map instrToStmt)
@[expose] def isStraightInstr : VMInstr → Prop
  | .const _ _ | .mov _ _ | .bin _ _ _ _ | .load _ _ _ | .store _ _ _ | .alloc _ _ | .bulk _ _ _ _ => True | _ => False
theorem compileStmt_straightStmt (basePC : Nat) (code : List VMInstr) (h : ∀ ins ∈ code, isStraightInstr ins) :
    compileStmt basePC (straightStmt code) = code := by
  induction code generalizing basePC with
  | nil => rfl
  | cons ins rest ih =>
      have h1 := h ins (List.mem_cons_self ..); have h2 := fun x hx => h x (List.mem_cons_of_mem _ hx)
      change compileStmt basePC (.seq (instrToStmt ins) (straightStmt rest)) = ins :: rest
      cases ins <;> first | exact False.elim h1 | simp only [instrToStmt, compileStmt, stmtCodeLen, ih (basePC + 1) h2, List.singleton_append]
theorem stmtCodeLen_straightStmt (code : List VMInstr) (h : ∀ ins ∈ code, isStraightInstr ins) :
    stmtCodeLen (straightStmt code) = code.length := by rw [← compileStmt_length 0, compileStmt_straightStmt 0 code h]
@[expose] def StmtFitsW (w basePC : Nat) (s : Stmt) : Prop := ∀ ins ∈ compileStmt basePC s, instrFitsW w ins
theorem fits_of_le {w a b : Nat} (hle : a ≤ b) (hb : Fits w b) : Fits w a := Nat.lt_of_le_of_lt hle hb
theorem fits_of_lt_pow32 {w x : Nat} (hw : 64 ≤ w) (hx : x < 2 ^ 32) : Fits w x :=
  Nat.lt_of_lt_of_le hx (Nat.le_trans (Nat.pow_le_pow_right (by omega) (by omega : 32 ≤ 64)) (Nat.pow_le_pow_right (by omega) hw))
theorem stmtFitsW_skip (w basePC : Nat) : StmtFitsW w basePC .skip := by intro ins h; simp [compileStmt] at h
theorem stmtFitsW_seq_iff {w basePC : Nat} {s1 s2 : Stmt} :
    StmtFitsW w basePC (.seq s1 s2) ↔ StmtFitsW w basePC s1 ∧ StmtFitsW w (basePC + stmtCodeLen s1) s2 := by
  simp only [StmtFitsW, compileStmt, List.mem_append, or_imp, forall_and]
theorem stmtFitsW_straightStmt {w basePC : Nat} {code : List VMInstr}
    (hs : ∀ ins ∈ code, isStraightInstr ins) (hf : ∀ ins ∈ code, instrFitsW w ins) : StmtFitsW w basePC (straightStmt code) := by
  intro ins hm; rw [compileStmt_straightStmt basePC code hs] at hm; exact hf ins hm
theorem stmtFitsW_iteEq {w basePC a b : Nat} {sT sE : Stmt} (ha : Fits w a) (hb : Fits w b)
    (hPC : Fits w (basePC + stmtCodeLen (.iteEq a b sT sE))) (hE : StmtFitsW w (basePC + 1) sE)
    (hT : StmtFitsW w (basePC + stmtCodeLen sE + 2) sT) : StmtFitsW w basePC (.iteEq a b sT sE) := by
  intro ins hm; simp only [compileStmt, List.mem_append, List.mem_singleton] at hm; simp only [stmtCodeLen] at hPC
  rcases hm with ((rfl | h) | rfl) | h <;> first | exact ⟨ha, hb, fits_of_le (by omega) hPC⟩ | exact fits_of_le (by omega) hPC | exact hE ins h | exact hT ins h
theorem stmtFitsW_iteLt {w basePC a b : Nat} {sT sE : Stmt} (ha : Fits w a) (hb : Fits w b)
    (hPC : Fits w (basePC + stmtCodeLen (.iteLt a b sT sE))) (hE : StmtFitsW w (basePC + 1) sE)
    (hT : StmtFitsW w (basePC + stmtCodeLen sE + 2) sT) : StmtFitsW w basePC (.iteLt a b sT sE) := by
  intro ins hm; simp only [compileStmt, List.mem_append, List.mem_singleton] at hm; simp only [stmtCodeLen] at hPC
  rcases hm with ((rfl | h) | rfl) | h <;> first | exact ⟨ha, hb, fits_of_le (by omega) hPC⟩ | exact fits_of_le (by omega) hPC | exact hE ins h | exact hT ins h
theorem stmtFitsW_whileLt {w basePC a b : Nat} {body : Stmt} (ha : Fits w a) (hb : Fits w b)
    (hPC : Fits w (basePC + stmtCodeLen (.whileLt a b body))) (hB : StmtFitsW w (basePC + 2) body) : StmtFitsW w basePC (.whileLt a b body) := by
  intro ins hm; simp only [compileStmt, List.mem_append, List.mem_cons, List.mem_nil_iff, or_false] at hm; simp only [stmtCodeLen] at hPC
  rcases hm with ((rfl | rfl) | h) | rfl <;> first | exact ⟨ha, hb, fits_of_le (by omega) hPC⟩ | exact fits_of_le (by omega) hPC | exact hB ins h
theorem stmtFitsW_whileNeq {w basePC a b : Nat} {body : Stmt} (ha : Fits w a) (hb : Fits w b)
    (hPC : Fits w (basePC + stmtCodeLen (.whileNeq a b body))) (hB : StmtFitsW w (basePC + 1) body) : StmtFitsW w basePC (.whileNeq a b body) := by
  intro ins hm; simp only [compileStmt, List.mem_append, List.mem_singleton] at hm; simp only [stmtCodeLen] at hPC
  rcases hm with (rfl | h) | rfl <;> first | exact ⟨ha, hb, fits_of_le (by omega) hPC⟩ | exact fits_of_le (by omega) hPC | exact hB ins h

@[expose] def RegionPreserved (fp lo hp : Nat) (mem1 mem2 : Nat → Nat) : Prop :=
  (∀ a, a < fp → mem2 a = mem1 a) ∧ (∀ a, lo ≤ a → a < hp → mem2 a = mem1 a)
theorem RegionPreserved.refl (fp lo hp : Nat) (mem : Nat → Nat) : RegionPreserved fp lo hp mem mem :=
  ⟨fun _ _ => rfl, fun _ _ _ => rfl⟩
theorem RegionPreserved.trans {fp lo hp1 hp2 : Nat} {mem1 mem2 mem3 : Nat → Nat} (hHp : hp1 ≤ hp2)
    (h12 : RegionPreserved fp lo hp1 mem1 mem2) (h23 : RegionPreserved fp lo hp2 mem2 mem3) : RegionPreserved fp lo hp1 mem1 mem3 :=
  ⟨fun a ha => (h23.1 a ha).trans (h12.1 a ha), fun a hlo hlt => (h23.2 a hlo (Nat.lt_of_lt_of_le hlt hHp)).trans (h12.2 a hlo hlt)⟩
theorem RegionPreserved.update_frame {fp lo hp nLocals r v : Nat} {mem : Nat → Nat} (hDisj : fp + nLocals + 8 ≤ lo) (hr : r < nLocals + 8) :
    RegionPreserved fp lo hp mem (Function.update mem (fp + r) v) :=
  ⟨fun _ ha => Function.update_of_ne (by omega) v mem, fun _ hlo _ => Function.update_of_ne (by omega) v mem⟩
theorem RegionPreserved.update_above_hp {fp lo hp a v : Nat} {mem : Nat → Nat} (hfp : fp ≤ lo) (hlo : lo ≤ hp) (ha : hp ≤ a) :
    RegionPreserved fp lo hp mem (Function.update mem a v) :=
  ⟨fun _ hb => Function.update_of_ne (by omega) v mem, fun _ _ hlt => Function.update_of_ne (by omega) v mem⟩
theorem RegionPreserved.memCopy_above_hp {fp lo hp dst src len : Nat} {mem : Nat → Nat} (hfp : fp ≤ lo) (hlo : lo ≤ hp) (hdst : hp ≤ dst) :
    RegionPreserved fp lo hp mem (memCopyRange mem mem dst src len) :=
  ⟨fun _ hb => memCopyRange_out mem mem dst src len _ (Or.inl (by omega)), fun _ _ hlt => memCopyRange_out mem mem dst src len _ (Or.inl (by omega))⟩
theorem reg_setReg_self (st : VMState) (r v : Nat) : (st.setReg r v).reg r = v := by simp [VMState.reg, VMState.setReg]
theorem reg_setReg_ne (st : VMState) {r1 r2 : Nat} (v : Nat) (h : r2 ≠ r1) : (st.setReg r1 v).reg r2 = st.reg r2 := by
  simp only [VMState.reg, VMState.setReg]; exact Function.update_of_ne (show st.fp + r2 ≠ st.fp + r1 by omega) v st.mem
theorem reg_writeMem_ne (st : VMState) {addr r : Nat} (v : Nat) (h : st.fp + r ≠ addr) : (st.writeMem addr v).reg r = st.reg r := by
  simp only [VMState.reg, VMState.writeMem]; exact Function.update_of_ne h v st.mem
theorem mem_setReg_ne (st : VMState) {r addr : Nat} (v : Nat) (h : addr ≠ st.fp + r) : (st.setReg r v).mem addr = st.mem addr := by
  simp only [VMState.setReg]; exact Function.update_of_ne h v st.mem
theorem reg_le_max {fp nLocals lo hp maxAddr r : Nat} (hD : fp + nLocals + 8 ≤ lo) (hL : lo ≤ hp) (hM : hp ≤ maxAddr) (hr : r < nLocals + 8) : fp + r ≤ maxAddr := by omega
theorem reg_ne_reg {fp a b : Nat} (h : a ≠ b) : fp + a ≠ fp + b := fun h' => h (Nat.add_left_cancel h')
theorem reg_ne_hp {fp nLocals lo hp r a : Nat} (hD : fp + nLocals + 8 ≤ lo) (hL : lo ≤ hp) (hr : r < nLocals + 8) (ha : hp ≤ a) : fp + r ≠ a := by omega
theorem hp_ne_reg {fp nLocals lo hp r a : Nat} (hD : fp + nLocals + 8 ≤ lo) (hL : lo ≤ hp) (hr : r < nLocals + 8) (ha : hp ≤ a) : a ≠ fp + r := (reg_ne_hp hD hL hr ha).symm
theorem RegionPreserved.of_forall {fp lo hp : Nat} {m1 m2 : Nat → Nat}
    (h : ∀ a, a < fp ∨ (lo ≤ a ∧ a < hp) → m2 a = m1 a) : RegionPreserved fp lo hp m1 m2 :=
  ⟨fun a ha => h a (Or.inl ha), fun a hlo hlt => h a (Or.inr ⟨hlo, hlt⟩)⟩
theorem update_frame_pres {fp nLocals lo hp r v a : Nat} {m : Nat → Nat}
    (hD : fp + nLocals + 8 ≤ lo) (hr : r < nLocals + 8) (ha : a < fp ∨ (lo ≤ a ∧ a < hp)) :
    Function.update m (fp + r) v a = m a := Function.update_of_ne (by omega) v m
theorem update_above_pres {fp lo hp b v a : Nat} {m : Nat → Nat}
    (hfp : fp ≤ lo) (hlo : lo ≤ hp) (hb : hp ≤ b) (ha : a < fp ∨ (lo ≤ a ∧ a < hp)) :
    Function.update m b v a = m a := Function.update_of_ne (by omega) v m
theorem memCopy_above_pres {fp lo hp dst src len a : Nat} {m : Nat → Nat}
    (hfp : fp ≤ lo) (hlo : lo ≤ hp) (hdst : hp ≤ dst) (ha : a < fp ∨ (lo ≤ a ∧ a < hp)) :
    memCopyRange m m dst src len a = m a := memCopyRange_out m m dst src len a (Or.inl (by omega))
theorem memCopy_frame_eq {fp nLocals lo hp dst src len r : Nat} {m : Nat → Nat}
    (hD : fp + nLocals + 8 ≤ lo) (hL : lo ≤ hp) (hdst : hp ≤ dst) (hr : r < nLocals + 8) :
    memCopyRange m m dst src len (fp + r) = m (fp + r) := memCopyRange_out m m dst src len _ (Or.inl (by omega))

/-! ## 2. Layout-Independent Safety, `JointReach`, and `FunTriple` -/

@[expose] def LocalInstrSafe {ι : Type} {W : OracleSpec ι} [BitCodec W.Domain] [BitCodec (Σ q : W.Domain, W.Range q)]
    (w maxAddr maxCallDepth maxAnsWords : Nat) (st : VMState) : VMInstr → Prop
  | .const d _ => st.fp + d ≤ maxAddr
  | .mov d s => st.fp + d ≤ maxAddr ∧ st.fp + s ≤ maxAddr
  | .bin op d a b => st.fp + d ≤ maxAddr ∧ st.fp + a ≤ maxAddr ∧ st.fp + b ≤ maxAddr ∧ Fits w (op.eval (st.reg a) (st.reg b))
  | .load d base off => st.fp + d ≤ maxAddr ∧ st.fp + base ≤ maxAddr ∧ st.reg base + off ≤ maxAddr
  | .store base off val => st.fp + base ≤ maxAddr ∧ st.fp + val ≤ maxAddr ∧ st.reg base + off ≤ maxAddr
  | .alloc d nReg => st.fp + d ≤ maxAddr ∧ st.fp + nReg ≤ maxAddr ∧ st.hp + st.reg nReg ≤ maxAddr
  | .jmp _ => True
  | .brEq a b _ | .brLt a b _ => st.fp + a ≤ maxAddr ∧ st.fp + b ≤ maxAddr
  | .call _ frameOff => st.callStack.length + 1 ≤ maxCallDepth ∧ st.fp + frameOff ≤ maxAddr
  | .ret => st.callStack ≠ [] ∧ st.callStack.length ≤ maxCallDepth
  | .rand d boundReg => st.fp + d ≤ maxAddr ∧ st.fp + boundReg ≤ maxAddr ∧ Fits w (st.reg boundReg)
  | .query p l o ol => st.fp + p ≤ maxAddr ∧ st.fp + l ≤ maxAddr ∧ st.fp + o ≤ maxAddr ∧ st.fp + ol ≤ maxAddr ∧
      st.reg p + wordsFor w (st.reg l) ≤ maxAddr ∧ st.reg o ≤ maxAddr ∧
      (∀ q rest (ans : W.Range q), BitCodec.decode (α := W.Domain) (unpackWords w st.mem (st.reg p) (st.reg l)) = some (q, rest) →
        let bits := BitCodec.encode (⟨q, ans⟩ : Σ q' : W.Domain, W.Range q')
        (packBits w bits).length ≤ maxAnsWords ∧ st.reg o + (packBits w bits).length ≤ maxAddr)
  | .yieldAdv => st.fp + 4 ≤ maxAddr
  | .bulk op d s l => st.fp + d ≤ maxAddr ∧ st.fp + s ≤ maxAddr ∧ st.fp + l ≤ maxAddr ∧
      match op with | .memcpy | .memEq | .memLt => st.reg d + st.reg l ≤ maxAddr ∧ st.reg s + st.reg l ≤ maxAddr | .copyFromBank0 | .copyToBank0 => False
  | .stop _ p l => st.fp + p ≤ maxAddr ∧ st.fp + l ≤ maxAddr ∧ st.reg p ≤ maxAddr

@[expose] def LocalStepSafe {ι : Type} {W : OracleSpec ι} [BitCodec W.Domain] [BitCodec (Σ q : W.Domain, W.Range q)]
    (w maxAddr maxCallDepth maxAnsWords : Nat) (st : VMState) (ins : VMInstr) : Prop :=
  st.fp ≤ maxAddr ∧ st.callStack.length ≤ maxCallDepth ∧ LocalInstrSafe (W := W) w maxAddr maxCallDepth maxAnsWords st ins

@[expose] def RunSafeOn {ι : Type} {W : OracleSpec ι} [BitCodec W.Domain] [BitCodec (Σ q : W.Domain, W.Range q)]
    (w : Nat) (prog : VMProg) (StepOk : VMState → VMInstr → Prop) (EndOk : VMResult → Prop) : Nat → VMState → Prop
  | 0, _ => True
  | fuel + 1, st => ∃ ins, fetchInstr prog st.curFn st.pc = some ins ∧ StepOk st ins ∧
      ∀ r? ∈ support (vmStep (W := W) w prog st),
        match r? with | none => True | some (.running st') => RunSafeOn (W := W) w prog StepOk EndOk fuel st' | some res => EndOk res

section WithOracle
variable {ι : Type} {W : OracleSpec ι} [BitCodec W.Domain] [BitCodec (Σ q : W.Domain, W.Range q)]

theorem RunSafeOn.mono {w : Nat} {prog : VMProg} {StepOk1 StepOk2 : VMState → VMInstr → Prop} {EndOk1 EndOk2 : VMResult → Prop}
    (hStep : ∀ st ins, StepOk1 st ins → StepOk2 st ins) (hEnd : ∀ res, EndOk1 res → EndOk2 res) :
    ∀ {fuel : Nat} {st : VMState}, RunSafeOn (W := W) w prog StepOk1 EndOk1 fuel st → RunSafeOn (W := W) w prog StepOk2 EndOk2 fuel st
  | 0, _, _ => trivial
  | _ + 1, st, ⟨ins, hF, hS, hN⟩ => ⟨ins, hF, hStep st ins hS, fun r? hr => by
      have h := hN r? hr; cases r? with | none => trivial | some res => cases res with
        | running _ => exact RunSafeOn.mono hStep hEnd h | halted _ _ _ | paused _ _ _ | yielded _ => exact hEnd _ h⟩

theorem vmStep_bank0_of_localInstrSafe {w maxAddr maxCallDepth maxAnsWords : Nat} {prog : VMProg} {st : VMState} {ins : VMInstr}
    (hFetch : fetchInstr prog st.curFn st.pc = some ins) (hSafe : LocalInstrSafe (W := W) w maxAddr maxCallDepth maxAnsWords st ins)
    {r? : Option VMResult} (hr : r? ∈ support (vmStep (W := W) w prog st)) :
    match r? with | some (.running st') | some (.yielded st') | some (.halted st' _ _) | some (.paused st' _ _) => st'.bank0 = st.bank0 | none => True := by
  cases ins with
  | const _ _ | bin _ _ _ _ => simp only [vmStep, hFetch] at hr; split_ifs at hr <;> (have h := eq_of_mem_support_pure _ hr; subst h; first | rfl | trivial)
  | mov _ _ | load _ _ _ | store _ _ _ | alloc _ _ | jmp _ | brEq _ _ _ | brLt _ _ _ | call _ _ | yieldAdv => simp only [vmStep, hFetch] at hr; have h := eq_of_mem_support_pure _ hr; subst h; rfl
  | ret => simp only [vmStep, hFetch] at hr; cases hcs : st.callStack <;> (rw [hcs] at hr; have h := eq_of_mem_support_pure _ hr; subst h; first | rfl | trivial)
  | rand _ _ => simp only [vmStep, hFetch] at hr; obtain ⟨_, _, hv⟩ := mem_support_bind_peel _ _ hr; have h := eq_of_mem_support_pure _ hv; subst h; rfl
  | query p l o ol =>
      simp only [vmStep, hFetch] at hr; obtain ⟨res, hres, hm⟩ := mem_support_bind_peel _ _ hr; have h := eq_of_mem_support_pure _ hm; subst h
      cases res with | none => trivial | some st' =>
        dsimp only [Option.map_some]; unfold ISA.vmQueryStep at hres; dsimp only at hres; split_ifs at hres
        · cases hd : BitCodec.decode (α := W.Domain) (unpackWords w st.mem (st.reg p) (st.reg l)) with
          | none => rw [hd] at hres; cases eq_of_mem_support_pure none hres
          | some qr =>
              rw [hd] at hres; obtain ⟨_, _, hans⟩ := mem_support_bind_peel _ _ hres; split_ifs at hans
              · rw [Option.some.inj (eq_of_mem_support_pure _ hans)]
              · cases eq_of_mem_support_pure none hans
        · cases eq_of_mem_support_pure none hres
  | bulk op _ _ _ => simp only [vmStep, hFetch] at hr; have h := eq_of_mem_support_pure _ hr; subst h; cases op with | memcpy | memEq | memLt => rfl | copyFromBank0 | copyToBank0 => exact absurd hSafe.2.2.2 False.elim
  | stop kind _ _ => simp only [vmStep, hFetch] at hr; cases kind <;> (have h := eq_of_mem_support_pure _ hr; subst h; rfl)

structure FunStateOk (w fnId basePC nLocals lo maxAddr maxCallDepth : Nat) (st : VMState) (env : FEnv) : Prop where
  hFn : st.curFn = fnId
  hPC : st.pc = basePC
  hDisj : st.fp + nLocals + 8 ≤ lo
  hLoHp : lo ≤ st.hp
  hHpMax : st.hp ≤ maxAddr
  hFitMax : Fits w maxAddr
  hCS : st.callStack.length ≤ maxCallDepth
  hFrame : FrameRel w st.mem st.fp lo st.hp nLocals env

structure FunPost (w fnId endPC nLocals lo maxAddr stepMult stepSlack : Nat)
    (st st' : VMState) (env' : FEnv) (c : FCost) : Prop where
  hFn : st'.curFn = fnId
  hPC : st'.pc = endPC
  hfp : st'.fp = st.fp
  hcs : st'.callStack = st.callStack
  hb0 : st'.bank0 = st.bank0
  hStLo : st.steps ≤ st'.steps
  hStHi : st'.steps - st.steps + stepSlack ≤ stepMult * c.steps
  hBkLo : st.bulkWords ≤ st'.bulkWords
  hBkHi : st'.bulkWords - st.bulkWords ≤ c.bulk
  hQLo : st.queries ≤ st'.queries
  hQHi : st'.queries - st.queries ≤ c.q
  hHpLo : st.hp ≤ st'.hp
  hHpHi : st'.hp - st.hp ≤ c.heap
  hHpMax : st'.hp ≤ maxAddr
  hReg : RegionPreserved st.fp lo st.hp st.mem st'.mem
  hFrame : FrameRel w st'.mem st'.fp lo st'.hp nLocals env'

theorem FunPost.toStateOk {w fnId basePC endPC nLocals lo maxAddr maxCallDepth stepMult slack : Nat}
    {st st' : VMState} {env env' : FEnv} {c : FCost}
    (hOk : FunStateOk w fnId basePC nLocals lo maxAddr maxCallDepth st env)
    (hPost : FunPost w fnId endPC nLocals lo maxAddr stepMult slack st st' env' c) :
    FunStateOk w fnId endPC nLocals lo maxAddr maxCallDepth st' env' :=
  ⟨hPost.hFn, hPost.hPC, by rw [hPost.hfp]; exact hOk.hDisj, Nat.le_trans hOk.hLoHp hPost.hHpLo,
    hPost.hHpMax, hOk.hFitMax, by rw [hPost.hcs]; exact hOk.hCS, hPost.hFrame⟩

/-- Coupled monadic reachability from `st` to `(fnId, endPC)` matching `fsem` within `budget`,
with exact `vmRun` equation and fuel-free `RunSafeOn`. -/
structure JointReach (w : Nat) (prog : VMProg)
    (fnId endPC nLocals lo maxAddr maxCallDepth maxAnsWords stepMult stepSlack : Nat)
    (st : VMState) (fsem : OracleComp (unifSpec + W) (Option (FEnv × FCost))) (budget : FCost) : Prop where
  run :
    ∃ joint : OracleComp (unifSpec + W) (Option (VMState × FEnv × FCost)),
      Option.map Prod.snd <$> joint = fsem ∧ none ∉ support joint ∧
      (∀ st' env' c, some (st', env', c) ∈ support joint →
        costLe c budget ∧ FunPost w fnId endPC nLocals lo maxAddr stepMult stepSlack st st' env' c) ∧
      (∀ fuel : Nat, stepMult * budget.steps ≤ fuel + stepSlack →
        vmRun (W := W) w prog fuel st =
          joint >>= fun | none => pure none | some (st', _, _) => vmRun (W := W) w prog (fuel - (st'.steps - st.steps)) st') ∧
      (∀ (EndOk : VMResult → Prop) (fuel : Nat),
        (∀ st' env' c, some (st', env', c) ∈ support joint → st'.steps - st.steps ≤ fuel →
          RunSafeOn (W := W) w prog (LocalStepSafe (W := W) w maxAddr maxCallDepth maxAnsWords)
            EndOk (fuel - (st'.steps - st.steps)) st') →
        RunSafeOn (W := W) w prog (LocalStepSafe (W := W) w maxAddr maxCallDepth maxAnsWords) EndOk fuel st)

/-- Unified single-pass compiler correctness + fuel-free step safety + `bank0` preservation +
bytecode word-fit judgment for compiling `fsem` into `stmt` at `(fnId, basePC)`. -/
structure FunTriple (w : Nat) (prog : VMProg)
    (fnId basePC nLocals lo maxAddr maxCallDepth maxAnsWords stepMult : Nat)
    (stmt : Stmt) (fsem : FEnv → OracleComp (unifSpec + W) (Option (FEnv × FCost)))
    (Pre : FEnv → FCost → Prop) : Prop where
  fitsW : StmtFitsW w basePC stmt
  run :
    CodeAt prog fnId basePC (compileStmt basePC stmt) →
    ∀ (st : VMState) (env : FEnv) (budget : FCost),
      FunStateOk w fnId basePC nLocals lo maxAddr maxCallDepth st env →
      Pre env budget → st.hp + budget.heap ≤ maxAddr →
      JointReach (W := W) w prog fnId (basePC + stmtCodeLen stmt) nLocals lo maxAddr
        maxCallDepth maxAnsWords stepMult 0 st (fsem env) budget

section FunTripleProps
variable {w fnId basePC nLocals lo maxAddr maxCallDepth maxAnsWords stepMult : Nat} {prog : VMProg}

theorem FunTriple.conseq {stepMult' : Nat} {stmt : Stmt}
    {fsem fsem' : FEnv → OracleComp (unifSpec + W) (Option (FEnv × FCost))} {Pre Pre' : FEnv → FCost → Prop}
    (h : FunTriple (W := W) w prog fnId basePC nLocals lo maxAddr maxCallDepth maxAnsWords stepMult stmt fsem Pre)
    (hMult : stepMult ≤ stepMult') (hPre : ∀ env b, Pre' env b → Pre env b) (hSem : ∀ env b, Pre' env b → fsem' env = fsem env) :
    FunTriple (W := W) w prog fnId basePC nLocals lo maxAddr maxCallDepth maxAnsWords stepMult' stmt fsem' Pre' where
  fitsW := h.fitsW
  run hCode st env budget hOk hP' hHp := by
    obtain ⟨j, hProj, hNo, hPost, hExec, hSafe⟩ := (h.run hCode st env budget hOk (hPre env budget hP') hHp).run
    refine ⟨⟨j, by rw [hSem env budget hP']; exact hProj, hNo, fun st' env' c hm => ?_,
      fun fuel hF => hExec fuel (Nat.le_trans (Nat.mul_le_mul_right budget.steps hMult) hF), hSafe⟩⟩
    obtain ⟨hCle, hP⟩ := hPost st' env' c hm
    exact ⟨hCle, { hP with hStHi := Nat.le_trans hP.hStHi (Nat.mul_le_mul_right c.steps hMult) }⟩
end FunTripleProps

/-! ## 3. Deterministic Reachability (`DetReach`), Straight-Line Executor & `JointReach` Combinators -/

private theorem vmRun_step_pure {w : Nat} {prog : VMProg} {fuel : Nat} {st st' : VMState}
    (hfuel : 1 ≤ fuel) (hstep : vmStep (W := W) w prog st = pure (some (.running st'))) :
    vmRun (W := W) w prog fuel st = vmRun (W := W) w prog (fuel - 1) st' := by
  cases fuel with | zero => omega | succ f => rw [vmRun_succ, hstep]; simp

structure DetReach (w : Nat) (prog : VMProg) (maxAddr maxCallDepth maxAnsWords : Nat)
    (st st' : VMState) (stepB bulkB heapB : Nat) : Prop where
  hfp : st'.fp = st.fp
  hcs : st'.callStack = st.callStack
  hb0 : st'.bank0 = st.bank0
  hStLo : st.steps ≤ st'.steps
  hStHi : st'.steps - st.steps ≤ stepB
  hBkLo : st.bulkWords ≤ st'.bulkWords
  hBkHi : st'.bulkWords - st.bulkWords ≤ bulkB
  hQ : st'.queries = st.queries
  hHpLo : st.hp ≤ st'.hp
  hHpHi : st'.hp - st.hp ≤ heapB
  exec : ∀ fuel, stepB ≤ fuel →
    vmRun (W := W) w prog fuel st = vmRun (W := W) w prog (fuel - (st'.steps - st.steps)) st'
  safe : ∀ (EndOk : VMResult → Prop) (fuel : Nat),
    (st'.steps - st.steps ≤ fuel →
      RunSafeOn (W := W) w prog (LocalStepSafe (W := W) w maxAddr maxCallDepth maxAnsWords)
        EndOk (fuel - (st'.steps - st.steps)) st') →
    RunSafeOn (W := W) w prog (LocalStepSafe (W := W) w maxAddr maxCallDepth maxAnsWords) EndOk fuel st

/-- Pure single-step state transition for straight-line VM instructions. -/
@[expose] def detStep1 (st : VMState) : VMInstr → VMState
  | .const d imm => { st.setReg d imm with pc := st.pc + 1, steps := st.steps + 1 }
  | .mov d s => { st.setReg d (st.reg s) with pc := st.pc + 1, steps := st.steps + 1 }
  | .bin op d a b => { st.setReg d (op.eval (st.reg a) (st.reg b)) with pc := st.pc + 1, steps := st.steps + 1 }
  | .load d base off => { st.setReg d (st.mem (st.reg base + off)) with pc := st.pc + 1, steps := st.steps + 1 }
  | .store base off val => { st.writeMem (st.reg base + off) (st.reg val) with pc := st.pc + 1, steps := st.steps + 1 }
  | .alloc d nReg => { st.setReg d st.hp with pc := st.pc + 1, hp := st.hp + st.reg nReg, steps := st.steps + 1 }
  | .bulk op d s l => vmBulkState op d s l st
  | _ => st

@[expose] def detSafe1 (w maxAddr : Nat) (st : VMState) : VMInstr → Prop
  | .const d imm => Fits w imm ∧ st.fp + d ≤ maxAddr
  | .mov d s => st.fp + d ≤ maxAddr ∧ st.fp + s ≤ maxAddr
  | .bin op d a b => st.fp + d ≤ maxAddr ∧ st.fp + a ≤ maxAddr ∧ st.fp + b ≤ maxAddr ∧ Fits w (op.eval (st.reg a) (st.reg b))
  | .load d base off => st.fp + d ≤ maxAddr ∧ st.fp + base ≤ maxAddr ∧ st.reg base + off ≤ maxAddr
  | .store base off val => st.fp + base ≤ maxAddr ∧ st.fp + val ≤ maxAddr ∧ st.reg base + off ≤ maxAddr
  | .alloc d nReg => st.fp + d ≤ maxAddr ∧ st.fp + nReg ≤ maxAddr ∧ st.hp + st.reg nReg ≤ maxAddr
  | .bulk op d s l => (op = .memcpy ∨ op = .memEq ∨ op = .memLt) ∧
      st.fp + d ≤ maxAddr ∧ st.fp + s ≤ maxAddr ∧ st.fp + l ≤ maxAddr ∧
      st.reg d + st.reg l ≤ maxAddr ∧ st.reg s + st.reg l ≤ maxAddr
  | _ => False

@[expose] def detBulk1 (st : VMState) : VMInstr → Nat | .bulk _ _ _ l => st.reg l | _ => 0
@[expose] def detHeap1 (st : VMState) : VMInstr → Nat | .alloc _ nReg => st.reg nReg | _ => 0
@[expose] def detRun : List VMInstr → VMState → VMState | [], st => st | ins :: rest, st => detRun rest (detStep1 st ins)
@[expose] def detRunSafe (w maxAddr : Nat) : List VMInstr → VMState → Prop
  | [], _ => True | ins :: rest, st => detSafe1 w maxAddr st ins ∧ detRunSafe w maxAddr rest (detStep1 st ins)
@[expose] def detRunBulk : List VMInstr → VMState → Nat
  | [], _ => 0 | ins :: rest, st => detBulk1 st ins + detRunBulk rest (detStep1 st ins)
@[expose] def detRunHeap : List VMInstr → VMState → Nat
  | [], _ => 0 | ins :: rest, st => detHeap1 st ins + detRunHeap rest (detStep1 st ins)

theorem detStep1_fp (st : VMState) (ins : VMInstr) : (detStep1 st ins).fp = st.fp := by
  cases ins with | bulk op _ _ _ => cases op <;> rfl | _ => rfl
theorem detRun_fp (code : List VMInstr) (st : VMState) : (detRun code st).fp = st.fp := by
  induction code generalizing st with | nil => rfl | cons _ _ ih => rw [detRun, ih, detStep1_fp]
theorem detRun_append (c1 c2 : List VMInstr) (st : VMState) : detRun (c1 ++ c2) st = detRun c2 (detRun c1 st) := by
  induction c1 generalizing st with | nil => rfl | cons _ _ ih => exact ih _
theorem detRunSafe_append {w maxAddr : Nat} (c1 c2 : List VMInstr) (st : VMState) :
    detRunSafe w maxAddr (c1 ++ c2) st ↔ detRunSafe w maxAddr c1 st ∧ detRunSafe w maxAddr c2 (detRun c1 st) := by
  induction c1 generalizing st with | nil => simp [detRunSafe, detRun] | cons _ _ ih => simp [detRunSafe, detRun, ih, and_assoc]
theorem detRunBulk_append (c1 c2 : List VMInstr) (st : VMState) : detRunBulk (c1 ++ c2) st = detRunBulk c1 st + detRunBulk c2 (detRun c1 st) := by
  induction c1 generalizing st with | nil => simp [detRunBulk, detRun] | cons _ _ ih => simp [detRunBulk, detRun, ih, Nat.add_assoc]
theorem detRunHeap_append (c1 c2 : List VMInstr) (st : VMState) : detRunHeap (c1 ++ c2) st = detRunHeap c1 st + detRunHeap c2 (detRun c1 st) := by
  induction c1 generalizing st with | nil => simp [detRunHeap, detRun] | cons _ _ ih => simp [detRunHeap, detRun, ih, Nat.add_assoc]

section DetSteps
variable {w maxAddr maxCallDepth maxAnsWords : Nat} {prog : VMProg}

theorem DetReach.refl (st : VMState) : DetReach (W := W) w prog maxAddr maxCallDepth maxAnsWords st st 0 0 0 where
  hfp := rfl; hcs := rfl; hb0 := rfl; hStLo := Nat.le_refl _; hStHi := (by omega)
  hBkLo := Nat.le_refl _; hBkHi := (by omega); hQ := rfl; hHpLo := Nat.le_refl _; hHpHi := (by omega)
  exec _ _ := by simp
  safe _ _ hCont := by simpa using hCont (by omega)

theorem DetReach.trans {s1 b1 h1 s2 b2 h2 : Nat} {st0 st1 st2 : VMState}
    (r1 : DetReach (W := W) w prog maxAddr maxCallDepth maxAnsWords st0 st1 s1 b1 h1)
    (r2 : DetReach (W := W) w prog maxAddr maxCallDepth maxAnsWords st1 st2 s2 b2 h2) :
    DetReach (W := W) w prog maxAddr maxCallDepth maxAnsWords st0 st2 (s1 + s2) (b1 + b2) (h1 + h2) where
  hfp := r2.hfp.trans r1.hfp; hcs := r2.hcs.trans r1.hcs; hb0 := r2.hb0.trans r1.hb0
  hStLo := Nat.le_trans r1.hStLo r2.hStLo
  hStHi := (by have := r1.hStLo; have := r1.hStHi; have := r2.hStLo; have := r2.hStHi; omega)
  hBkLo := Nat.le_trans r1.hBkLo r2.hBkLo
  hBkHi := (by have := r1.hBkLo; have := r1.hBkHi; have := r2.hBkLo; have := r2.hBkHi; omega)
  hQ := r2.hQ.trans r1.hQ; hHpLo := Nat.le_trans r1.hHpLo r2.hHpLo
  hHpHi := (by have := r1.hHpLo; have := r1.hHpHi; have := r2.hHpLo; have := r2.hHpHi; omega)
  exec fuel hFuel := by
    have := r1.hStLo; have := r1.hStHi; have := r2.hStLo
    rw [r1.exec fuel (by omega), r2.exec (fuel - (st1.steps - st0.steps)) (by omega),
      show fuel - (st1.steps - st0.steps) - (st2.steps - st1.steps) = fuel - (st2.steps - st0.steps) by omega]
  safe EndOk fuel hCont := r1.safe EndOk fuel fun _ => r2.safe EndOk (fuel - (st1.steps - st0.steps)) fun _ => by
    have := r1.hStLo; have := r2.hStLo
    rw [show fuel - (st1.steps - st0.steps) - (st2.steps - st1.steps) = fuel - (st2.steps - st0.steps) by omega]; exact hCont (by omega)

theorem DetReach.mono {s1 b1 h1 s2 b2 h2 : Nat} {st st' : VMState}
    (r : DetReach (W := W) w prog maxAddr maxCallDepth maxAnsWords st st' s1 b1 h1) (hs : s1 ≤ s2) (hb : b1 ≤ b2) (hh : h1 ≤ h2) :
    DetReach (W := W) w prog maxAddr maxCallDepth maxAnsWords st st' s2 b2 h2 where
  hfp := r.hfp; hcs := r.hcs; hb0 := r.hb0; hStLo := r.hStLo; hStHi := Nat.le_trans r.hStHi hs
  hBkLo := r.hBkLo; hBkHi := Nat.le_trans r.hBkHi hb; hQ := r.hQ; hHpLo := r.hHpLo; hHpHi := Nat.le_trans r.hHpHi hh
  exec fuel hFuel := r.exec fuel (Nat.le_trans hs hFuel); safe := r.safe

theorem DetReach.step_det {bulkB heapB : Nat} {st st' : VMState} {ins : VMInstr}
    (hFetch : fetchInstr prog st.curFn st.pc = some ins) (hSafe : LocalStepSafe (W := W) w maxAddr maxCallDepth maxAnsWords st ins)
    (hStep : vmStep (W := W) w prog st = pure (some (.running st'))) (hfp : st'.fp = st.fp) (hcs : st'.callStack = st.callStack)
    (hb0 : st'.bank0 = st.bank0) (hSt : st'.steps = st.steps + 1) (hBkLo : st.bulkWords ≤ st'.bulkWords)
    (hBkHi : st'.bulkWords - st.bulkWords ≤ bulkB) (hQ : st'.queries = st.queries) (hHpLo : st.hp ≤ st'.hp) (hHpHi : st'.hp - st.hp ≤ heapB) :
    DetReach (W := W) w prog maxAddr maxCallDepth maxAnsWords st st' 1 bulkB heapB where
  hfp := hfp; hcs := hcs; hb0 := hb0; hStLo := (by omega); hStHi := (by omega)
  hBkLo := hBkLo; hBkHi := hBkHi; hQ := hQ; hHpLo := hHpLo; hHpHi := hHpHi
  exec fuel hFuel := by rw [vmRun_step_pure (W := W) hFuel hStep, show st'.steps - st.steps = 1 by omega]
  safe EndOk fuel hCont := by
    cases fuel with
    | zero => trivial
    | succ f => refine ⟨ins, hFetch, hSafe, fun r? hr => ?_⟩; rw [hStep] at hr; cases eq_of_mem_support_pure _ hr; simpa [show st'.steps - st.steps = 1 by omega] using hCont (by omega)

theorem DetReach.step_one {ins : VMInstr} {st : VMState}
    (hF : fetchInstr prog st.curFn st.pc = some ins) (hS : detSafe1 w maxAddr st ins) (hCS : st.callStack.length ≤ maxCallDepth) :
    DetReach (W := W) w prog maxAddr maxCallDepth maxAnsWords st (detStep1 st ins) 1 (detBulk1 st ins) (detHeap1 st ins) := by
  cases ins with
  | const d imm => rcases hS with ⟨hFit, hAd⟩; exact DetReach.step_det hF ⟨by omega, hCS, hAd⟩ (by simp [vmStep, hF, hFit, detStep1]) rfl rfl rfl rfl (Nat.le_refl _) (by dsimp [detStep1, detBulk1, VMState.setReg]; omega) rfl (Nat.le_refl _) (by dsimp [detStep1, detHeap1, VMState.setReg]; omega)
  | mov d s => rcases hS with ⟨hAd, hAs⟩; exact DetReach.step_det hF ⟨by omega, hCS, hAd, hAs⟩ (by simp [vmStep, hF, detStep1]) rfl rfl rfl rfl (Nat.le_refl _) (by dsimp [detStep1, detBulk1, VMState.setReg]; omega) rfl (Nat.le_refl _) (by dsimp [detStep1, detHeap1, VMState.setReg]; omega)
  | bin op d a b => rcases hS with ⟨hAd, hAa, hAb, hFit⟩; exact DetReach.step_det hF ⟨by omega, hCS, hAd, hAa, hAb, hFit⟩ (by simp [vmStep, hF, hFit, detStep1]) rfl rfl rfl rfl (Nat.le_refl _) (by dsimp [detStep1, detBulk1, VMState.setReg]; omega) rfl (Nat.le_refl _) (by dsimp [detStep1, detHeap1, VMState.setReg]; omega)
  | load d base off => rcases hS with ⟨hAd, hAb, hM⟩; exact DetReach.step_det hF ⟨by omega, hCS, hAd, hAb, hM⟩ (by simp [vmStep, hF, detStep1]) rfl rfl rfl rfl (Nat.le_refl _) (by dsimp [detStep1, detBulk1, VMState.setReg]; omega) rfl (Nat.le_refl _) (by dsimp [detStep1, detHeap1, VMState.setReg]; omega)
  | store base off val => rcases hS with ⟨hAb, hAv, hM⟩; exact DetReach.step_det hF ⟨by omega, hCS, hAb, hAv, hM⟩ (by simp [vmStep, hF, detStep1]) rfl rfl rfl rfl (Nat.le_refl _) (by dsimp [detStep1, detBulk1, VMState.writeMem]; omega) rfl (Nat.le_refl _) (by dsimp [detStep1, detHeap1, VMState.writeMem]; omega)
  | alloc d nReg => rcases hS with ⟨hAd, hAn, hHp⟩; exact DetReach.step_det hF ⟨by omega, hCS, hAd, hAn, hHp⟩ (by simp [vmStep, hF, detStep1]) rfl rfl rfl rfl (Nat.le_refl _) (by dsimp [detStep1, detBulk1, VMState.setReg]; omega) rfl (by dsimp [detStep1, VMState.setReg]; omega) (by dsimp [detStep1, detHeap1, VMState.setReg]; omega)
  | bulk op d s l =>
      rcases hS with ⟨hop, hAd, hAs, hAl, hD, hSrc⟩
      cases op with
      | copyFromBank0 | copyToBank0 => simp at hop
      | memcpy | memEq | memLt => exact DetReach.step_det hF ⟨by omega, hCS, hAd, hAs, hAl, hD, hSrc⟩ (by simp [vmStep, hF, detStep1]) rfl rfl rfl rfl (by dsimp [detStep1, vmBulkState, VMState.setReg]; omega) (by dsimp [detStep1, detBulk1, vmBulkState, VMState.setReg]; omega) rfl (Nat.le_refl _) (by dsimp [detStep1, detHeap1, vmBulkState, VMState.setReg]; omega)
  | _ => exact False.elim hS

theorem DetReach.of_detRun {fnId : Nat} (code : List VMInstr) :
    ∀ (st : VMState), st.curFn = fnId → CodeAt prog fnId st.pc code → detRunSafe w maxAddr code st → st.callStack.length ≤ maxCallDepth →
      (detRun code st).curFn = fnId ∧ (detRun code st).pc = st.pc + code.length ∧
      DetReach (W := W) w prog maxAddr maxCallDepth maxAnsWords st (detRun code st) code.length (detRunBulk code st) (detRunHeap code st) := by
  induction code with
  | nil => intro st hFn _ _ _; exact ⟨hFn, by simp [detRun], DetReach.refl st⟩
  | cons ins rest ih =>
      intro st hFn hCode ⟨hS1, hSR⟩ hCS
      have hF : fetchInstr prog st.curFn st.pc = some ins := by rw [hFn]; exact (CodeAt.append_left (c1 := [ins]) (c2 := rest) hCode).singleton
      have r1 := DetReach.step_one (W := W) (w := w) (maxAddr := maxAddr) (maxCallDepth := maxCallDepth) (maxAnsWords := maxAnsWords) hF hS1 hCS
      have hFn1 : (detStep1 st ins).curFn = fnId := by cases ins with | bulk op _ _ _ => cases op <;> simp [detStep1, vmBulkState, VMState.setReg, hFn] | const _ _ | mov _ _ | bin _ _ _ _ | load _ _ _ | store _ _ _ | alloc _ _ => simp [detStep1, VMState.setReg, VMState.writeMem, hFn] | _ => exact False.elim hS1
      have hPC1 : (detStep1 st ins).pc = st.pc + 1 := by cases ins with | bulk op _ _ _ => cases op <;> simp [detStep1, vmBulkState, VMState.setReg] | const _ _ | mov _ _ | bin _ _ _ _ | load _ _ _ | store _ _ _ | alloc _ _ => simp [detStep1, VMState.setReg, VMState.writeMem] | _ => exact False.elim hS1
      obtain ⟨hFnR, hPCR, rR⟩ := ih (detStep1 st ins) hFn1 (by rw [hPC1]; exact CodeAt.append_right (c1 := [ins]) (c2 := rest) hCode) hSR (by rw [r1.hcs]; exact hCS)
      exact ⟨hFnR, by rw [detRun, hPCR, hPC1, List.length_cons]; omega, (r1.trans rR).mono (by simp [List.length_cons]; omega) (Nat.le_refl _) (Nat.le_refl _)⟩

theorem DetReach.step_jmp {tgt : Nat} {st : VMState}
    (hF : fetchInstr prog st.curFn st.pc = some (.jmp tgt)) (hFP : st.fp ≤ maxAddr) (hCS : st.callStack.length ≤ maxCallDepth) :
    DetReach (W := W) w prog maxAddr maxCallDepth maxAnsWords st { st with pc := tgt, steps := st.steps + 1 } 1 0 0 :=
  DetReach.step_det hF ⟨hFP, hCS, trivial⟩ (by simp [vmStep, hF]) rfl rfl rfl rfl (Nat.le_refl _) (by dsimp only; omega) rfl (Nat.le_refl _) (by dsimp only; omega)

theorem DetReach.step_brEq {a b tgt : Nat} {st : VMState}
    (hF : fetchInstr prog st.curFn st.pc = some (.brEq a b tgt)) (hCS : st.callStack.length ≤ maxCallDepth) (hAa : st.fp + a ≤ maxAddr) (hAb : st.fp + b ≤ maxAddr) :
    DetReach (W := W) w prog maxAddr maxCallDepth maxAnsWords st { st with pc := if st.reg a = st.reg b then tgt else st.pc + 1, steps := st.steps + 1 } 1 0 0 :=
  DetReach.step_det hF ⟨by omega, hCS, hAa, hAb⟩ (by simp [vmStep, hF]) rfl rfl rfl rfl (Nat.le_refl _) (by dsimp only; omega) rfl (Nat.le_refl _) (by dsimp only; omega)

theorem DetReach.step_brLt {a b tgt : Nat} {st : VMState}
    (hF : fetchInstr prog st.curFn st.pc = some (.brLt a b tgt)) (hCS : st.callStack.length ≤ maxCallDepth) (hAa : st.fp + a ≤ maxAddr) (hAb : st.fp + b ≤ maxAddr) :
    DetReach (W := W) w prog maxAddr maxCallDepth maxAnsWords st { st with pc := if st.reg a < st.reg b then tgt else st.pc + 1, steps := st.steps + 1 } 1 0 0 :=
  DetReach.step_det hF ⟨by omega, hCS, hAa, hAb⟩ (by simp [vmStep, hF]) rfl rfl rfl rfl (Nat.le_refl _) (by dsimp only; omega) rfl (Nat.le_refl _) (by dsimp only; omega)

theorem DetReach.whileLt {fnId pc0 a b bodySteps : Nat} {body : Stmt} {Inv : Nat → VMState → Prop}
    (hCode : CodeAt prog fnId pc0 (compileStmt pc0 (.whileLt a b body)))
    (hBase : ∀ st, Inv 0 st →
      st.curFn = fnId ∧ st.pc = pc0 ∧ st.fp ≤ maxAddr ∧ st.fp + a ≤ maxAddr ∧ st.fp + b ≤ maxAddr ∧
      st.callStack.length ≤ maxCallDepth ∧ ¬ (st.reg a < st.reg b))
    (hStep : ∀ rem st, Inv (rem + 1) st →
      st.curFn = fnId ∧ st.pc = pc0 ∧ st.fp ≤ maxAddr ∧ st.fp + a ≤ maxAddr ∧ st.fp + b ≤ maxAddr ∧
      st.callStack.length ≤ maxCallDepth ∧ st.reg a < st.reg b ∧
      ∃ st1 : VMState, st1.curFn = fnId ∧ st1.pc = pc0 + 2 + stmtCodeLen body ∧ st1.fp = st.fp ∧
        st1.callStack.length ≤ maxCallDepth ∧
        DetReach (W := W) w prog maxAddr maxCallDepth maxAnsWords { st with pc := pc0 + 2, steps := st.steps + 1 } st1 bodySteps 0 0 ∧
        Inv rem { st1 with pc := pc0, steps := st1.steps + 1 }) :
    ∀ rem st, Inv rem st →
      ∃ stEnd : VMState, Inv 0 stEnd ∧
        DetReach (W := W) w prog maxAddr maxCallDepth maxAnsWords st
          { stEnd with pc := pc0 + stmtCodeLen (.whileLt a b body), steps := stEnd.steps + 2 }
          ((bodySteps + 2) * rem + 2) 0 0 := by
  have hFBr := CodeAt_whileLt_branch hCode
  have hFEx := CodeAt_whileLt_exitJmp hCode
  have hFBk := CodeAt_whileLt_backJmp hCode
  intro rem; induction rem with
  | zero =>
      intro st hI
      obtain ⟨hFn, hPC, hFP, hAa, hAb, hCS, hGe⟩ := hBase st hI
      have r0 := DetReach.step_brLt (W := W) (w := w) (maxAddr := maxAddr) (maxCallDepth := maxCallDepth) (maxAnsWords := maxAnsWords) (by rw [hFn, hPC]; exact hFBr) hCS hAa hAb
      simp only [hGe, ↓reduceIte, hPC] at r0
      have r1 := DetReach.step_jmp (W := W) (w := w) (maxAddr := maxAddr) (maxCallDepth := maxCallDepth) (maxAnsWords := maxAnsWords) (st := { st with pc := pc0 + 1, steps := st.steps + 1 }) (by dsimp; rw [hFn]; exact hFEx) hFP hCS
      exact ⟨st, hI, (r0.trans r1).mono (by simp) (Nat.le_refl _) (Nat.le_refl _)⟩
  | succ rem ih =>
      intro st hI
      obtain ⟨hFn, hPC, hFP, hAa, hAb, hCS, hLt, st1, hFn1, hPC1, hFP1, hCS1, rBody, hI'⟩ := hStep rem st hI
      have r0 := DetReach.step_brLt (W := W) (w := w) (maxAddr := maxAddr) (maxCallDepth := maxCallDepth) (maxAnsWords := maxAnsWords) (by rw [hFn, hPC]; exact hFBr) hCS hAa hAb
      simp only [hLt, ↓reduceIte] at r0
      have rBk := DetReach.step_jmp (W := W) (w := w) (maxAddr := maxAddr) (maxCallDepth := maxCallDepth) (maxAnsWords := maxAnsWords) (st := st1) (by rw [hFn1, hPC1]; exact hFBk) (by rw [hFP1]; exact hFP) hCS1
      obtain ⟨stEnd, hI0, rTail⟩ := ih { st1 with pc := pc0, steps := st1.steps + 1 } hI'
      refine ⟨stEnd, hI0, (((r0.trans rBody).trans rBk).trans rTail).mono ?_ (by simp) (by simp)⟩
      rw [Nat.mul_succ]; omega

end DetSteps

section JointCombs
variable {w fnId nLocals lo maxAddr maxCallDepth maxAnsWords stepMult : Nat} {prog : VMProg}

theorem JointReach.of_det {endPC slack stepB : Nat} {st st' : VMState} {env' : FEnv} {c budget : FCost}
    (hCle : costLe c budget) (hSt : stepB + slack ≤ stepMult * c.steps)
    (hFn' : st'.curFn = fnId) (hPC' : st'.pc = endPC) (hHpMax : st'.hp ≤ maxAddr)
    (hReg : RegionPreserved st.fp lo st.hp st.mem st'.mem) (hFrame' : FrameRel w st'.mem st'.fp lo st'.hp nLocals env')
    (r : DetReach (W := W) w prog maxAddr maxCallDepth maxAnsWords st st' stepB c.bulk c.heap) :
    JointReach (W := W) w prog fnId endPC nLocals lo maxAddr maxCallDepth maxAnsWords stepMult slack st (pure (some (env', c))) budget := by
  refine ⟨⟨pure (some (st', env', c)), by simp, ?_, ?_, ?_, ?_⟩⟩
  · intro hm; cases eq_of_mem_support_pure _ hm
  · intro st1 env1 c1 hm; have heq := Option.some.inj (eq_of_mem_support_pure _ hm)
    rcases Prod.mk.inj heq with ⟨rfl, h2⟩; rcases Prod.mk.inj h2 with ⟨rfl, rfl⟩
    have := r.hQ; have := r.hStHi
    exact ⟨hCle, hFn', hPC', r.hfp, r.hcs, r.hb0, r.hStLo, by omega, r.hBkLo, r.hBkHi,
      by omega, by omega, r.hHpLo, r.hHpHi, hHpMax, hReg, hFrame'⟩
  · intro fuel hFuel; have := Nat.mul_le_mul_left stepMult hCle.1; simp only [pure_bind]; exact r.exec fuel (by omega)
  · intro EndOk fuel hCont; exact r.safe EndOk fuel fun hSt' => hCont st' env' c ((mem_support_pure_iff _ _).mpr rfl) hSt'

theorem JointReach.pre_det {endPC slack0 slack1 d extraF : Nat} {st0 st1 : VMState}
    {fsem : OracleComp (unifSpec + W) (Option (FEnv × FCost))} {budget : FCost}
    (hExt : extraF ≤ budget.steps) (hMin : d + slack0 ≤ stepMult * budget.steps) (hSlack : d + slack0 ≤ extraF * stepMult + slack1)
    (r : DetReach (W := W) w prog maxAddr maxCallDepth maxAnsWords st0 st1 d 0 0)
    (hReg01 : RegionPreserved st0.fp lo st0.hp st0.mem st1.mem)
    (hRest : JointReach (W := W) w prog fnId endPC nLocals lo maxAddr maxCallDepth maxAnsWords stepMult slack1 st1 fsem (costSub budget { steps := extraF })) :
    JointReach (W := W) w prog fnId endPC nLocals lo maxAddr maxCallDepth maxAnsWords stepMult slack0 st0
      (fOptMap (fun (e, c) => (e, { steps := extraF } + c)) fsem) budget := by
  obtain ⟨j, hProj, hNo, hPost, hExec, hSafe⟩ := hRest.run
  let jOut : OracleComp (unifSpec + W) (Option (VMState × FEnv × FCost)) :=
    j >>= fun | none => pure none | some (st', e, c) => pure (some (st', e, { steps := extraF } + c))
  refine ⟨⟨jOut, ?_, ?_, ?_, ?_, ?_⟩⟩
  · simp only [jOut, fOptMap, ← hProj, map_eq_bind_pure_comp, bind_assoc]; congr 1; funext x; cases x <;> simp
  · intro hm; obtain ⟨x, hx, h2⟩ := mem_support_bind_peel _ _ hm; cases x with | none => exact hNo hx | some _ => cases eq_of_mem_support_pure _ h2
  · intro st' env' c' hm; obtain ⟨x, hx, h2⟩ := mem_support_bind_peel _ _ hm
    cases x with | none => cases eq_of_mem_support_pure none h2 | some p =>
      rcases p with ⟨st1', env1', c1⟩; rcases Prod.mk.inj (Option.some.inj (eq_of_mem_support_pure _ h2)) with ⟨rfl, h3⟩; rcases Prod.mk.inj h3 with ⟨rfl, rfl⟩
      obtain ⟨hCle, hPo⟩ := hPost st' env' c1 hx
      have := r.hStLo; have := r.hStHi; have := r.hBkLo; have := r.hBkHi; have := r.hQ; have := r.hHpLo; have := r.hHpHi
      have := hPo.hStLo; have := hPo.hStHi; have := hPo.hBkLo; have := hPo.hBkHi; have := hPo.hQLo; have := hPo.hQHi; have := hPo.hHpLo; have := hPo.hHpHi
      exact ⟨costLe_add_of_le_sub ⟨hExt, Nat.zero_le _, Nat.zero_le _, Nat.zero_le _⟩ hCle,
        ⟨hPo.hFn, hPo.hPC, hPo.hfp.trans r.hfp, hPo.hcs.trans r.hcs, hPo.hb0.trans r.hb0, by omega,
         by change st'.steps - st0.steps + slack0 ≤ stepMult * (extraF + c1.steps); rw [Nat.mul_add, Nat.mul_comm stepMult extraF]; omega,
         by omega, by change st'.bulkWords - st0.bulkWords ≤ 0 + c1.bulk; omega, by omega, by change st'.queries - st0.queries ≤ 0 + c1.q; omega,
         by omega, by change st'.hp - st0.hp ≤ 0 + c1.heap; omega, hPo.hHpMax, hReg01.trans r.hHpLo (by rw [← r.hfp]; exact hPo.hReg), hPo.hFrame⟩⟩
  · intro fuel hFuel
    have hmul : stepMult * extraF + stepMult * (costSub budget { steps := extraF }).steps = stepMult * budget.steps := by dsimp [costSub]; rw [← Nat.mul_add]; congr 1; omega
    have := r.hStLo; have := r.hStHi
    rw [r.exec fuel (by omega), hExec (fuel - (st1.steps - st0.steps)) (by rw [Nat.mul_comm extraF stepMult] at hSlack; omega)]
    simp only [jOut, bind_assoc]; refine OracleComp.bind_congr_of_forall_mem_support _ fun x hx => ?_
    cases x with | none => simp | some p => rcases p with ⟨st', env', c1⟩; have := (hPost st' env' c1 hx).2.hStLo; simp [show fuel - (st1.steps - st0.steps) - (st'.steps - st1.steps) = fuel - (st'.steps - st0.steps) by omega]
  · intro EndOk fuel hCont; refine r.safe EndOk fuel fun _ => hSafe EndOk (fuel - (st1.steps - st0.steps)) fun st' env' c1 hx _ => ?_
    have := r.hStLo; have := (hPost st' env' c1 hx).2.hStLo
    rw [show fuel - (st1.steps - st0.steps) - (st'.steps - st1.steps) = fuel - (st'.steps - st0.steps) by omega]
    exact hCont st' env' ({ steps := extraF } + c1) ((mem_support_bind_iff _ _ _).mpr ⟨some (st', env', c1), hx, (mem_support_pure_iff _ _).mpr rfl⟩) (by omega)

theorem JointReach.bind_mid {midPC endPC slack1 slack2 d : Nat} {st0 : VMState}
    {fsem1 : OracleComp (unifSpec + W) (Option (FEnv × FCost))} {fsem2 : FEnv → OracleComp (unifSpec + W) (Option (FEnv × FCost))} {budget : FCost}
    (hd : slack2 ≤ d)
    (h1 : JointReach (W := W) w prog fnId midPC nLocals lo maxAddr maxCallDepth maxAnsWords stepMult (slack1 + d) st0 fsem1 budget)
    (h2 : ∀ st1 env1 c1, some (env1, c1) ∈ support fsem1 → costLe c1 budget →
      FunPost w fnId midPC nLocals lo maxAddr stepMult (slack1 + d) st0 st1 env1 c1 →
      slack2 ≤ stepMult * (costSub budget c1).steps ∧
      ∃ st2 : VMState, DetReach (W := W) w prog maxAddr maxCallDepth maxAnsWords st1 st2 d 0 0 ∧
        RegionPreserved st1.fp lo st1.hp st1.mem st2.mem ∧
        JointReach (W := W) w prog fnId endPC nLocals lo maxAddr maxCallDepth maxAnsWords stepMult slack2 st2 (fsem2 env1) (costSub budget c1)) :
    JointReach (W := W) w prog fnId endPC nLocals lo maxAddr maxCallDepth maxAnsWords stepMult (slack1 + slack2) st0
      (fOptBind fsem1 fun (e1, c1) => fOptMap (fun (e2, c2) => (e2, c1 + c2)) (fsem2 e1)) budget := by
  classical
  obtain ⟨j1, hProj1, hNo1, hPost1, hExec1, hSafe1⟩ := h1.run
  have hMid : ∀ st1 e1 c1, some (st1, e1, c1) ∈ support j1 → slack2 ≤ stepMult * (costSub budget c1).steps ∧
      ∃ st2 : VMState, DetReach (W := W) w prog maxAddr maxCallDepth maxAnsWords st1 st2 d 0 0 ∧
        RegionPreserved st1.fp lo st1.hp st1.mem st2.mem ∧
        JointReach (W := W) w prog fnId endPC nLocals lo maxAddr maxCallDepth maxAnsWords stepMult slack2 st2 (fsem2 e1) (costSub budget c1) :=
    fun st1 e1 c1 hm => h2 st1 e1 c1 (by rw [← hProj1, map_eq_bind_pure_comp]; exact (mem_support_bind_iff _ _ _).mpr ⟨some (st1, e1, c1), hm, (mem_support_pure_iff _ _).mpr rfl⟩)
      (hPost1 st1 e1 c1 hm).1 (hPost1 st1 e1 c1 hm).2
  let j2Of : VMState → FEnv → FCost → OracleComp (unifSpec + W) (Option (VMState × FEnv × FCost)) :=
    fun st1 e1 c1 => if hm : some (st1, e1, c1) ∈ support j1 then Classical.choose (Classical.choose_spec (hMid st1 e1 c1 hm).2).2.2.run else pure none
  let jOut : OracleComp (unifSpec + W) (Option (VMState × FEnv × FCost)) :=
    j1 >>= fun
      | none => pure none
      | some (st1, e1, c1) =>
          (j2Of st1 e1 c1) >>= fun
            | none => pure none
            | some (st2, e2, c2) => pure (some (st2, e2, c1 + c2))
  have hj2Eq : ∀ st1 e1 c1 (hr1 : some (st1, e1, c1) ∈ support j1),
      j2Of st1 e1 c1 = Classical.choose (Classical.choose_spec (hMid st1 e1 c1 hr1).2).2.2.run := fun _ _ _ hr1 => by simp only [j2Of, hr1, ↓reduceDIte]
  refine ⟨⟨jOut, ?_, ?_, ?_, ?_, ?_⟩⟩
  · rw [← hProj1]; simp only [jOut, fOptBind, fOptMap, map_eq_bind_pure_comp, bind_assoc]
    refine OracleComp.bind_congr_of_forall_mem_support _ fun r1 hr1 => ?_
    cases r1 with | none => simp | some p1 =>
      rcases p1 with ⟨st1, e1, c1⟩; have hS2 := Classical.choose_spec (Classical.choose_spec (hMid st1 e1 c1 hr1).2).2.2.run
      simp only [Function.comp_apply, Option.map_some, pure_bind]; rw [hj2Eq st1 e1 c1 hr1]; conv_rhs => rw [← hS2.1]
      simp only [map_eq_bind_pure_comp, bind_assoc]; congr 1; funext r2; cases r2 <;> simp
  · intro hm; obtain ⟨r1, hr1, hr2⟩ := mem_support_bind_peel _ _ hm
    cases r1 with | none => exact hNo1 hr1 | some p1 =>
      rcases p1 with ⟨st1, e1, c1⟩; have hS2 := Classical.choose_spec (Classical.choose_spec (hMid st1 e1 c1 hr1).2).2.2.run
      dsimp only at hr2; rw [hj2Eq st1 e1 c1 hr1] at hr2; obtain ⟨r2, hr2', hr3⟩ := mem_support_bind_peel _ _ hr2
      cases r2 with | none => exact hS2.2.1 hr2' | some _ => cases eq_of_mem_support_pure _ hr3
  · intro st' env' c' hm; obtain ⟨r1, hr1, hr2⟩ := mem_support_bind_peel _ _ hm
    cases r1 with | none => cases eq_of_mem_support_pure none hr2 | some p1 =>
      rcases p1 with ⟨st1, e1, c1⟩; have hM := Classical.choose_spec (hMid st1 e1 c1 hr1).2; have hS2 := Classical.choose_spec hM.2.2.run
      dsimp only at hr2; rw [hj2Eq st1 e1 c1 hr1] at hr2; obtain ⟨r2, hr2', hr3⟩ := mem_support_bind_peel _ _ hr2
      cases r2 with | none => cases eq_of_mem_support_pure none hr3 | some p2 =>
        rcases p2 with ⟨st2', env2', c2⟩; rcases Prod.mk.inj (Option.some.inj (eq_of_mem_support_pure _ hr3)) with ⟨rfl, h2'⟩; rcases Prod.mk.inj h2' with ⟨rfl, rfl⟩
        obtain ⟨hC1le, hP1⟩ := hPost1 st1 e1 c1 hr1; obtain ⟨hC2le, hP2⟩ := hS2.2.2.1 st' env' c2 hr2'
        have := hM.1.hStLo; have := hM.1.hStHi; have := hM.1.hBkLo; have := hM.1.hBkHi; have := hM.1.hQ; have := hM.1.hHpLo; have := hM.1.hHpHi
        have := hP1.hStLo; have := hP1.hStHi; have := hP1.hBkLo; have := hP1.hBkHi; have := hP1.hQLo; have := hP1.hQHi; have := hP1.hHpLo; have := hP1.hHpHi
        have := hP2.hStLo; have := hP2.hStHi; have := hP2.hBkLo; have := hP2.hBkHi; have := hP2.hQLo; have := hP2.hQHi; have := hP2.hHpLo; have := hP2.hHpHi
        exact ⟨costLe_add_of_le_sub hC1le hC2le, ⟨hP2.hFn, hP2.hPC, hP2.hfp.trans (hM.1.hfp.trans hP1.hfp), hP2.hcs.trans (hM.1.hcs.trans hP1.hcs),
          hP2.hb0.trans (hM.1.hb0.trans hP1.hb0), by omega, by change st'.steps - st0.steps + (slack1 + slack2) ≤ stepMult * (c1.steps + c2.steps); rw [Nat.mul_add]; omega,
          by omega, by change st'.bulkWords - st0.bulkWords ≤ c1.bulk + c2.bulk; omega, by omega, by change st'.queries - st0.queries ≤ c1.q + c2.q; omega,
          by omega, by change st'.hp - st0.hp ≤ c1.heap + c2.heap; omega, hP2.hHpMax,
          ⟨fun a ha => (hP2.hReg.1 a (by rw [hM.1.hfp, hP1.hfp]; exact ha)).trans ((hM.2.1.1 a (by rw [hP1.hfp]; exact ha)).trans (hP1.hReg.1 a ha)),
           fun a hlo hlt => (hP2.hReg.2 a hlo (by omega)).trans ((hM.2.1.2 a hlo (by omega)).trans (hP1.hReg.2 a hlo hlt))⟩, hP2.hFrame⟩⟩
  · intro fuel hFuel; rw [hExec1 fuel (by omega)]; simp only [jOut, bind_assoc]
    refine OracleComp.bind_congr_of_forall_mem_support _ fun r1 hr1 => ?_
    cases r1 with | none => simp | some p1 =>
      rcases p1 with ⟨st1, e1, c1⟩; have hRem := (hMid st1 e1 c1 hr1).1; have hM := Classical.choose_spec (hMid st1 e1 c1 hr1).2
      have hS2 := Classical.choose_spec hM.2.2.run; obtain ⟨hC1le, hPo1⟩ := hPost1 st1 e1 c1 hr1
      have := hPo1.hStLo; have := hPo1.hStHi; have := hM.1.hStLo; have := hM.1.hStHi
      have hSplit : stepMult * c1.steps + stepMult * (costSub budget c1).steps = stepMult * budget.steps := by dsimp [costSub]; rw [← Nat.mul_add]; congr 1; have := hC1le.1; omega
      dsimp only; rw [hM.1.exec (fuel - (st1.steps - st0.steps)) (by omega), hj2Eq st1 e1 c1 hr1,
        hS2.2.2.2.1 (fuel - (st1.steps - st0.steps) - ((Classical.choose (hMid st1 e1 c1 hr1).2).steps - st1.steps)) (by omega), bind_assoc]
      refine OracleComp.bind_congr_of_forall_mem_support _ fun r2 hr2 => ?_
      cases r2 with | none => simp | some p2 =>
        rcases p2 with ⟨st', e2, c2⟩; have := (hS2.2.2.1 st' e2 c2 hr2).2.hStLo
        simp [show fuel - (st1.steps - st0.steps) - ((Classical.choose (hMid st1 e1 c1 hr1).2).steps - st1.steps) - (st'.steps - (Classical.choose (hMid st1 e1 c1 hr1).2).steps) = fuel - (st'.steps - st0.steps) by omega]
  · intro EndOk fuel hCont; refine hSafe1 EndOk fuel fun st1 e1 c1 hr1 _ => ?_
    have hM := Classical.choose_spec (hMid st1 e1 c1 hr1).2; have hS2 := Classical.choose_spec hM.2.2.run
    have := (hPost1 st1 e1 c1 hr1).2.hStLo; have := hM.1.hStLo
    refine hM.1.safe EndOk (fuel - (st1.steps - st0.steps)) fun _ =>
      hS2.2.2.2.2 EndOk (fuel - (st1.steps - st0.steps) - ((Classical.choose (hMid st1 e1 c1 hr1).2).steps - st1.steps)) fun st' e2 c2 hr2 _ => ?_
    have := (hS2.2.2.1 st' e2 c2 hr2).2.hStLo
    have hMemOut : some (st', e2, c1 + c2) ∈ support jOut := (mem_support_bind_iff _ _ _).mpr ⟨some (st1, e1, c1), hr1, by dsimp only; rw [hj2Eq st1 e1 c1 hr1]; exact (mem_support_bind_iff _ _ _).mpr ⟨some (st', e2, c2), hr2, (mem_support_pure_iff _ _).mpr rfl⟩⟩
    rw [show fuel - (st1.steps - st0.steps) - ((Classical.choose (hMid st1 e1 c1 hr1).2).steps - st1.steps) - (st'.steps - (Classical.choose (hMid st1 e1 c1 hr1).2).steps) = fuel - (st'.steps - st0.steps) by omega]
    exact hCont st' e2 (c1 + c2) hMemOut (by omega)

theorem funTriple_of_det {basePC : Nat} {stmt : Stmt} {fsem : FEnv → OracleComp (unifSpec + W) (Option (FEnv × FCost))} {Pre : FEnv → FCost → Prop}
    (hFits : StmtFitsW w basePC stmt)
    (hRun : CodeAt prog fnId basePC (compileStmt basePC stmt) → ∀ (st : VMState) (env : FEnv) (budget : FCost),
      FunStateOk w fnId basePC nLocals lo maxAddr maxCallDepth st env → Pre env budget → st.hp + budget.heap ≤ maxAddr →
      ∃ (st' : VMState) (env' : FEnv) (c : FCost), fsem env = pure (some (env', c)) ∧ costLe c budget ∧ st'.curFn = fnId ∧
        st'.pc = basePC + stmtCodeLen stmt ∧ st'.hp ≤ maxAddr ∧ RegionPreserved st.fp lo st.hp st.mem st'.mem ∧
        FrameRel w st'.mem st'.fp lo st'.hp nLocals env' ∧ DetReach (W := W) w prog maxAddr maxCallDepth maxAnsWords st st' (stepMult * c.steps) c.bulk c.heap) :
    FunTriple (W := W) w prog fnId basePC nLocals lo maxAddr maxCallDepth maxAnsWords stepMult stmt fsem Pre :=
  ⟨hFits, fun hCode st env budget hOk hP hHp => by obtain ⟨st', env', c, hEq, hCle, hFn', hPC', hHpM, hReg, hFr', r⟩ := hRun hCode st env budget hOk hP hHp; rw [hEq]; exact JointReach.of_det hCle (by omega) hFn' hPC' hHpM hReg hFr' r⟩

theorem funTriple_straight {basePC : Nat} {code : List VMInstr} {fsem : FEnv → OracleComp (unifSpec + W) (Option (FEnv × FCost))} {Pre : FEnv → FCost → Prop}
    (hStr : ∀ ins ∈ code, isStraightInstr ins) (hFits : ∀ ins ∈ code, instrFitsW w ins)
    (hRun : ∀ (st : VMState) (env : FEnv) (budget : FCost), FunStateOk w fnId basePC nLocals lo maxAddr maxCallDepth st env → Pre env budget → st.hp + budget.heap ≤ maxAddr →
      ∃ (env' : FEnv) (c : FCost), fsem env = pure (some (env', c)) ∧ costLe c budget ∧ code.length ≤ stepMult * c.steps ∧
        detRunSafe w maxAddr code st ∧ detRunBulk code st ≤ c.bulk ∧ detRunHeap code st ≤ c.heap ∧ (detRun code st).hp ≤ maxAddr ∧
        RegionPreserved st.fp lo st.hp st.mem (detRun code st).mem ∧ FrameRel w (detRun code st).mem st.fp lo (detRun code st).hp nLocals env') :
    FunTriple (W := W) w prog fnId basePC nLocals lo maxAddr maxCallDepth maxAnsWords stepMult (straightStmt code) fsem Pre :=
  funTriple_of_det (stmtFitsW_straightStmt hStr hFits) fun hCode st env budget hOk hP hHp => by
    obtain ⟨env', c, hEq, hCle, hLen, hSafe, hBk, hHpB, hHpM, hReg, hFr'⟩ := hRun st env budget hOk hP hHp
    rw [compileStmt_straightStmt basePC code hStr] at hCode
    obtain ⟨hFn', hPC', r⟩ := DetReach.of_detRun (W := W) code st hOk.hFn (by rw [hOk.hPC]; exact hCode) hSafe hOk.hCS
    exact ⟨detRun code st, env', c, hEq, hCle, hFn', by rw [hPC', hOk.hPC, stmtCodeLen_straightStmt code hStr], hHpM, hReg, by rw [r.hfp]; exact hFr', r.mono hLen hBk hHpB⟩
end JointCombs

/-! ## 4. Compositional `FunTriple` Rules (`skip`, `seq`, `ite`, `while`) -/
section ControlRules
variable {w fnId basePC nLocals lo maxAddr maxCallDepth maxAnsWords stepMult : Nat} {prog : VMProg}

theorem funTriple_skip : FunTriple (W := W) w prog fnId basePC nLocals lo maxAddr maxCallDepth maxAnsWords stepMult .skip (fun env => pure (some (env, {}))) (fun _ _ => True) :=
  funTriple_of_det (stmtFitsW_skip w basePC) fun _ st env budget hOk _ _ =>
    ⟨st, env, {}, rfl, costLe_zero budget, hOk.hFn, by simp [stmtCodeLen, hOk.hPC], hOk.hHpMax, RegionPreserved.refl _ _ _ _, hOk.hFrame, (DetReach.refl st).mono (by simp) (by simp) (by simp)⟩

@[expose] def fSeqSem (fsem1 fsem2 : FEnv → OracleComp (unifSpec + W) (Option (FEnv × FCost))) (env : FEnv) : OracleComp (unifSpec + W) (Option (FEnv × FCost)) :=
  fOptBind (fsem1 env) fun (env1, c1) => fOptMap (fun (env2, c2) => (env2, c1 + c2)) (fsem2 env1)
@[expose] def PSeq (fsem1 : FEnv → OracleComp (unifSpec + W) (Option (FEnv × FCost))) (P1 P2 : FEnv → FCost → Prop) (env : FEnv) (budget : FCost) : Prop :=
  P1 env budget ∧ ∀ env1 c1, some (env1, c1) ∈ support (fsem1 env) → costLe c1 budget ∧ P2 env1 (costSub budget c1)

theorem funTriple_seq {s1 s2 : Stmt} {fsem1 fsem2 : FEnv → OracleComp (unifSpec + W) (Option (FEnv × FCost))} {P1 P2 : FEnv → FCost → Prop}
    (h1 : FunTriple (W := W) w prog fnId basePC nLocals lo maxAddr maxCallDepth maxAnsWords stepMult s1 fsem1 P1)
    (h2 : FunTriple (W := W) w prog fnId (basePC + stmtCodeLen s1) nLocals lo maxAddr maxCallDepth maxAnsWords stepMult s2 fsem2 P2) :
    FunTriple (W := W) w prog fnId basePC nLocals lo maxAddr maxCallDepth maxAnsWords stepMult (.seq s1 s2) (fSeqSem fsem1 fsem2) (PSeq fsem1 P1 P2) :=
  ⟨stmtFitsW_seq_iff.mpr ⟨h1.fitsW, h2.fitsW⟩, fun hCode st env budget hOk hP hHp => by
    have hr := (h1.run (CodeAt_seq_left hCode) st env budget hOk hP.1 hHp).bind_mid (slack1 := 0) (slack2 := 0) (d := 0) (Nat.le_refl 0) fun st1 env1 c1 hm hCle hPo1 =>
      ⟨Nat.zero_le _, st1, DetReach.refl st1, RegionPreserved.refl _ _ _ _,
        h2.run (CodeAt_seq_right hCode) st1 env1 (costSub budget c1) (hPo1.toStateOk hOk) (hP.2 env1 c1 hm).2 (by have := hPo1.hHpLo; have := hPo1.hHpHi; have := hCle.2.2.2; dsimp [costSub]; omega)⟩
    simpa [stmtCodeLen, Nat.add_assoc, fSeqSem] using hr⟩

@[expose] def compileIfTrue (nLocals cond : Nat) (sT sE : Stmt) : Stmt :=
  .seq (.load nLocals cond 1) (.seq (.const (nLocals + 1) 1) (.iteEq nLocals (nLocals + 1) sT sE))
theorem stmtCodeLen_compileIfTrue (nLocals cond : Nat) (sT sE : Stmt) : stmtCodeLen (compileIfTrue nLocals cond sT sE) = stmtCodeLen sE + stmtCodeLen sT + 4 := by
  simp [compileIfTrue, stmtCodeLen]; omega
@[expose] def fIteSem (cond : FVar) (fsemT fsemE : FEnv → OracleComp (unifSpec + W) (Option (FEnv × FCost))) (env : FEnv) : OracleComp (unifSpec + W) (Option (FEnv × FCost)) :=
  match env cond with | .bool true => fOptMap (fun (e, c) => (e, { steps := 1 } + c)) (fsemT env) | .bool false => fOptMap (fun (e, c) => (e, { steps := 1 } + c)) (fsemE env) | _ => pure none
@[expose] def PIte (cond : FVar) (PT PE : FEnv → FCost → Prop) (env : FEnv) (budget : FCost) : Prop :=
  1 ≤ budget.steps ∧ match env cond with | .bool true => PT env (costSub budget { steps := 1 }) | .bool false => PE env (costSub budget { steps := 1 }) | _ => False

omit [BitCodec W.Domain] [BitCodec (Σ q : W.Domain, W.Range q)] in
private theorem fOptBind_pure_zero {m : OracleComp (unifSpec + W) (Option (FEnv × FCost))} :
    (fOptBind m fun (e1, c1) => fOptMap (fun (e2, c2) => (e2, c1 + c2)) (pure (some (e1, {})))) = m := by
  unfold fOptBind fOptMap; trans (m >>= pure); · congr 1; funext x; cases x with | none => rfl | some ec => simp [FCost.add_zero_right]
  · exact bind_pure _

private theorem detReach_loadBool {cond pc0 imm : Nat} {st0 : VMState} {env : FEnv} {b : Bool} (hcond : cond < nLocals) (hImmFit : Fits w imm)
    (hOk : FunStateOk w fnId pc0 nLocals lo maxAddr maxCallDepth st0 env) (hCond : env cond = .bool b)
    (hFL : fetchInstr prog fnId pc0 = some (.load nLocals cond 1)) (hFC : fetchInstr prog fnId (pc0 + 1) = some (.const (nLocals + 1) imm)) :
    ∃ st2 : VMState, FunStateOk w fnId (pc0 + 2) nLocals lo maxAddr maxCallDepth st2 env ∧ st2.reg nLocals = (if b then 1 else 0) ∧
      st2.reg (nLocals + 1) = imm ∧ RegionPreserved st0.fp lo st0.hp st0.mem st2.mem ∧ DetReach (W := W) w prog maxAddr maxCallDepth maxAnsWords st0 st2 2 0 0 := by
  have hRepr : ReprFVal w st0.mem lo st0.hp (st0.reg cond) (.bool b) := by change ReprFVal w st0.mem lo st0.hp (st0.mem (st0.fp + cond)) (.bool b); have := hOk.hFrame cond hcond; rwa [hCond] at this
  obtain ⟨hBlo, hBhi, _, hBval⟩ := ReprFVal.bool_iff.mp hRepr
  have hCode : CodeAt prog fnId st0.pc [.load nLocals cond 1, .const (nLocals + 1) imm] := by rw [hOk.hPC]; intro i hi; cases i with | zero => exact hFL | succ j => cases j with | zero => exact hFC | succ _ => simp at hi
  have hDisj := hOk.hDisj; have hLoHp := hOk.hLoHp; have hHpMax := hOk.hHpMax
  have hSafe : detRunSafe w maxAddr [.load nLocals cond 1, .const (nLocals + 1) imm] st0 := ⟨⟨by omega, by omega, by omega⟩, ⟨hImmFit, by dsimp [detStep1, VMState.setReg]; omega⟩, trivial⟩
  obtain ⟨hFn2, hPC2, r02⟩ := DetReach.of_detRun (W := W) [.load nLocals cond 1, .const (nLocals + 1) imm] st0 hOk.hFn hCode hSafe hOk.hCS
  let st2 := detRun [.load nLocals cond 1, .const (nLocals + 1) imm] st0
  refine ⟨st2, ⟨hFn2, by rw [hPC2, hOk.hPC]; rfl, by rw [r02.hfp]; exact hDisj, hLoHp, hHpMax, hOk.hFitMax, hOk.hCS,
      (hOk.hFrame.write_scratch hDisj (Nat.le_refl _) (by omega)).write_scratch hDisj (by omega) (by omega)⟩,
    ?_, by simp [st2, detRun, detStep1, VMState.reg, VMState.setReg], (RegionPreserved.update_frame hDisj (by omega)).trans (Nat.le_refl _) (RegionPreserved.update_frame hDisj (by omega)), r02⟩
  simp only [st2, detRun, detStep1, VMState.reg, VMState.setReg, Function.update_of_ne (show st0.fp + nLocals ≠ st0.fp + (nLocals + 1) by omega), Function.update_self]; exact hBval

theorem funTriple_ite {cond : Nat} {sT sE : Stmt} {fsemT fsemE : FEnv → OracleComp (unifSpec + W) (Option (FEnv × FCost))} {PT PE : FEnv → FCost → Prop}
    (hw : 64 ≤ w) (hMult : 4 ≤ stepMult) (hcond : cond < nLocals) (hLoc : nLocals + 8 < 2 ^ 32)
    (hPCFit : Fits w (basePC + stmtCodeLen (compileIfTrue nLocals cond sT sE)))
    (hT : FunTriple (W := W) w prog fnId (basePC + stmtCodeLen sE + 4) nLocals lo maxAddr maxCallDepth maxAnsWords stepMult sT fsemT PT)
    (hE : FunTriple (W := W) w prog fnId (basePC + 3) nLocals lo maxAddr maxCallDepth maxAnsWords stepMult sE fsemE PE) :
    FunTriple (W := W) w prog fnId basePC nLocals lo maxAddr maxCallDepth maxAnsWords stepMult (compileIfTrue nLocals cond sT sE) (fIteSem cond fsemT fsemE) (PIte cond PT PE) := by
  have hs0F := fits_of_lt_pow32 hw (show nLocals < 2 ^ 32 by omega); have hs1F := fits_of_lt_pow32 hw (show nLocals + 1 < 2 ^ 32 by omega)
  have hcF := fits_of_lt_pow32 hw (show cond < 2 ^ 32 by omega); have h1F := fits_of_lt_pow32 hw (show 1 < 2 ^ 32 by omega)
  have hFits : StmtFitsW w basePC (compileIfTrue nLocals cond sT sE) := by
    rw [compileIfTrue, stmtFitsW_seq_iff, stmtFitsW_seq_iff]
    refine ⟨by intro i hi; simp [compileStmt] at hi; subst hi; exact ⟨hs0F, hcF, h1F⟩, by intro i hi; simp [compileStmt] at hi; subst hi; exact ⟨hs1F, h1F⟩, ?_⟩
    simp only [stmtCodeLen]
    exact stmtFitsW_iteEq hs0F hs1F (by simp only [stmtCodeLen, compileIfTrue] at hPCFit ⊢; exact fits_of_le (by omega) hPCFit)
      (by rw [show basePC + 1 + 1 + 1 = basePC + 3 by omega]; exact hE.fitsW) (by rw [show basePC + 1 + 1 + stmtCodeLen sE + 2 = basePC + stmtCodeLen sE + 4 by omega]; exact hT.fitsW)
  refine ⟨hFits, fun hCode st env budget hOk hP hHp => ?_⟩
  have hC0 := CodeAt_seq_left hCode; have hR1 := CodeAt_seq_right hCode; have hC1 := CodeAt_seq_left hR1; have hCIte := CodeAt_seq_right hR1; simp only [stmtCodeLen] at hR1 hC1 hCIte
  have hCBr : fetchInstr prog fnId (basePC + 2) = some (.brEq nLocals (nLocals + 1) (basePC + stmtCodeLen sE + 4)) := by
    simpa [show basePC + 1 + 1 = basePC + 2 by omega, show basePC + 1 + 1 + stmtCodeLen sE + 2 = basePC + stmtCodeLen sE + 4 by omega] using CodeAt_iteEq_branch hCIte
  have hCE : CodeAt prog fnId (basePC + 3) (compileStmt (basePC + 3) sE) := by simpa [show basePC + 1 + 1 + 1 = basePC + 3 by omega] using CodeAt_iteEq_else hCIte
  have hCJmp : fetchInstr prog fnId (basePC + 3 + stmtCodeLen sE) = some (.jmp (basePC + stmtCodeLen sE + stmtCodeLen sT + 4)) := by
    simpa [show basePC + 1 + 1 + 1 + stmtCodeLen sE = basePC + 3 + stmtCodeLen sE by omega, show basePC + 1 + 1 + stmtCodeLen sE + stmtCodeLen sT + 2 = basePC + stmtCodeLen sE + stmtCodeLen sT + 4 by omega] using CodeAt_iteEq_jmp hCIte
  have hCT : CodeAt prog fnId (basePC + stmtCodeLen sE + 4) (compileStmt (basePC + stmtCodeLen sE + 4) sT) := by simpa [show basePC + 1 + 1 + stmtCodeLen sE + 2 = basePC + stmtCodeLen sE + 4 by omega] using CodeAt_iteEq_then hCIte
  rcases hP with ⟨hB1, hPB⟩; have hMin4 : 4 ≤ stepMult * budget.steps := by have := Nat.mul_le_mul_left stepMult hB1; omega
  have hEndEq : basePC + stmtCodeLen (compileIfTrue nLocals cond sT sE) = basePC + stmtCodeLen sE + stmtCodeLen sT + 4 := by rw [stmtCodeLen_compileIfTrue]; omega
  cases hCond : env cond with
  | bool b =>
      rw [hCond] at hPB
      obtain ⟨st2, hOk2, hs20, hs21, hRP02, r02⟩ := detReach_loadBool (W := W) (maxAnsWords := maxAnsWords) hcond h1F hOk hCond hC0.singleton hC1.singleton
      have := hOk2.hDisj; have := hOk2.hLoHp; have := hOk2.hHpMax
      have rPre := r02.trans (DetReach.step_brEq (W := W) (w := w) (maxAddr := maxAddr) (maxCallDepth := maxCallDepth) (maxAnsWords := maxAnsWords) (st := st2) (by rw [hOk2.hFn, hOk2.hPC]; exact hCBr) hOk2.hCS (by omega) (by omega))
      have hHp2 : st2.hp + (costSub budget { steps := 1 }).heap ≤ maxAddr := by have := r02.hHpLo; have := r02.hHpHi; dsimp [costSub]; omega
      cases b with
      | true =>
          simp only [hs20, hs21, ↓reduceIte] at rPre
          simpa [fIteSem, hCond, hEndEq, Nat.add_assoc, Nat.add_comm, Nat.add_left_comm] using
            JointReach.pre_det (extraF := 1) (slack0 := 0) (slack1 := 0) hB1 (by omega) (by omega) rPre hRP02
              (hT.run hCT { st2 with pc := basePC + stmtCodeLen sE + 4, steps := st2.steps + 1 } env (costSub budget { steps := 1 }) { hOk2 with hPC := rfl } hPB hHp2)
      | false =>
          simp only [hs20, hs21, Bool.false_eq_true, ↓reduceIte, Nat.zero_ne_one, hOk2.hPC] at rPre
          have hDone := (JointReach.pre_det (extraF := 1) (slack0 := 1) (slack1 := 0) hB1 (by omega) (by omega) rPre hRP02
            (hE.run hCE { st2 with pc := basePC + 3, steps := st2.steps + 1 } env (costSub budget { steps := 1 }) { hOk2 with hPC := rfl } hPB hHp2)).bind_mid
            (slack1 := 0) (slack2 := 0) (d := 1) (Nat.zero_le 1) fun st1' env1 c1 _ _ hPo1 => by
            have hOk1 := hPo1.toStateOk hOk; have := hOk1.hDisj; have := hOk1.hLoHp; have := hOk1.hHpMax
            let stEnd := { st1' with pc := basePC + stmtCodeLen sE + stmtCodeLen sT + 4, steps := st1'.steps + 1 }
            exact ⟨Nat.zero_le _, stEnd, DetReach.step_jmp (W := W) (w := w) (maxAddr := maxAddr) (maxCallDepth := maxCallDepth) (maxAnsWords := maxAnsWords) (by rw [hOk1.hFn, hOk1.hPC]; exact hCJmp) (by omega) hOk1.hCS,
              RegionPreserved.refl _ _ _ _, JointReach.of_det (stepMult := stepMult) (slack := 0) (stepB := 0) (st' := stEnd) (c := {}) (costLe_zero _) (by simp) hOk1.hFn rfl hOk1.hHpMax (RegionPreserved.refl _ _ _ _) hOk1.hFrame (DetReach.refl stEnd)⟩
          simpa [fIteSem, hCond, hEndEq, fOptBind_pure_zero] using hDone
  | _ => rw [hCond] at hPB; exact False.elim hPB

@[expose] def compileWhileTrue (nLocals cond : Nat) (bodyStmt : Stmt) : Stmt :=
  .seq (.load nLocals cond 1) (.seq (.const (nLocals + 1) 0)
    (.whileNeq nLocals (nLocals + 1) (.seq bodyStmt (.seq (.load nLocals cond 1) (.const (nLocals + 1) 0)))))
theorem stmtCodeLen_compileWhileTrue (nLocals cond : Nat) (bodyStmt : Stmt) :
    stmtCodeLen (compileWhileTrue nLocals cond bodyStmt) = stmtCodeLen bodyStmt + 6 := by
  simp [compileWhileTrue, stmtCodeLen]; omega
@[expose] def fWhileSem (cond : FVar) (bodySem : Nat → FEnv → OracleComp (unifSpec + W) (Option (FEnv × FCost))) :
    Nat → FEnv → OracleComp (unifSpec + W) (Option (FEnv × FCost))
  | 0, env => match env cond with | .bool false => pure (some (env, { steps := 1 })) | _ => pure none
  | k + 1, env => match env cond with
      | .bool false => pure (some (env, { steps := 1 }))
      | .bool true => fOptBind (bodySem k env) fun (e1, c1) => fOptMap (fun (e2, c2) => (e2, { steps := 1 } + c1 + c2)) (fWhileSem cond bodySem k e1)
      | _ => pure none
@[expose] def PWhile (cond : FVar) (bodySem : Nat → FEnv → OracleComp (unifSpec + W) (Option (FEnv × FCost)))
    (PBody : Nat → FEnv → FCost → Prop) : Nat → FEnv → FCost → Prop
  | 0, env, budget => 1 ≤ budget.steps ∧ env cond = .bool false
  | k + 1, env, budget => 1 ≤ budget.steps ∧ match env cond with
      | .bool false => True
      | .bool true => let bRem := costSub budget { steps := 1 }
          PBody k env bRem ∧ ∀ env1 c1, some (env1, c1) ∈ support (bodySem k env) →
            costLe c1 bRem ∧ PWhile cond bodySem PBody k env1 (costSub bRem c1)
      | _ => False

theorem funTriple_while {cond : Nat} {bodyStmt : Stmt}
    {bodySem : Nat → FEnv → OracleComp (unifSpec + W) (Option (FEnv × FCost))} {PBody : Nat → FEnv → FCost → Prop}
    (hw : 64 ≤ w) (hMult : 4 ≤ stepMult) (hcond : cond < nLocals) (hLoc : nLocals + 8 < 2 ^ 32)
    (hPCFit : Fits w (basePC + stmtCodeLen (compileWhileTrue nLocals cond bodyStmt)))
    (hBody : ∀ k, FunTriple (W := W) w prog fnId (basePC + 3) nLocals lo maxAddr maxCallDepth maxAnsWords stepMult bodyStmt (bodySem k) (PBody k)) (k : Nat) :
    FunTriple (W := W) w prog fnId basePC nLocals lo maxAddr maxCallDepth maxAnsWords stepMult
      (compileWhileTrue nLocals cond bodyStmt) (fWhileSem cond bodySem k) (PWhile cond bodySem PBody k) := by
  have hs0F := fits_of_lt_pow32 hw (show nLocals < 2 ^ 32 by omega); have hs1F := fits_of_lt_pow32 hw (show nLocals + 1 < 2 ^ 32 by omega)
  have hcF := fits_of_lt_pow32 hw (show cond < 2 ^ 32 by omega); have h0F := fits_of_lt_pow32 hw (show 0 < 2 ^ 32 by omega); have h1F := fits_of_lt_pow32 hw (show 1 < 2 ^ 32 by omega)
  have hFits : StmtFitsW w basePC (compileWhileTrue nLocals cond bodyStmt) := by
    rw [compileWhileTrue, stmtFitsW_seq_iff, stmtFitsW_seq_iff]
    refine ⟨by intro i hi; simp [compileStmt] at hi; subst hi; exact ⟨hs0F, hcF, h1F⟩, by intro i hi; simp [compileStmt] at hi; subst hi; exact ⟨hs1F, h0F⟩, ?_⟩
    simp only [stmtCodeLen]
    refine stmtFitsW_whileNeq hs0F hs1F (by simp only [stmtCodeLen, compileWhileTrue] at hPCFit ⊢; exact fits_of_le (by omega) hPCFit) ?_
    rw [stmtFitsW_seq_iff, stmtFitsW_seq_iff]
    exact ⟨by rw [show basePC + 1 + 1 + 1 = basePC + 3 by omega]; exact (hBody 0).fitsW, by intro i hi; simp [compileStmt] at hi; subst hi; exact ⟨hs0F, hcF, h1F⟩, by intro i hi; simp [compileStmt] at hi; subst hi; exact ⟨hs1F, h0F⟩⟩
  refine ⟨hFits, fun hCode => ?_⟩
  have hC0 := CodeAt_seq_left hCode; have hR1 := CodeAt_seq_right hCode; have hC1 := CodeAt_seq_left hR1; have hCW := CodeAt_seq_right hR1; simp only [stmtCodeLen] at hR1 hC1 hCW
  have hCBr : fetchInstr prog fnId (basePC + 2) = some (.brEq nLocals (nLocals + 1) (basePC + stmtCodeLen bodyStmt + 6)) := by
    simpa [show basePC + 1 + 1 = basePC + 2 by omega, show basePC + 1 + 1 + stmtCodeLen (.seq bodyStmt (.seq (.load nLocals cond 1) (.const (nLocals + 1) 0))) + 2 = basePC + stmtCodeLen bodyStmt + 6 by simp [stmtCodeLen]; omega] using CodeAt_whileNeq_branch hCW
  have hCInner := CodeAt_whileNeq_body hCW; have hCReload := CodeAt_seq_right hCInner
  have hCBody : CodeAt prog fnId (basePC + 3) (compileStmt (basePC + 3) bodyStmt) := by simpa [show basePC + 1 + 1 + 1 = basePC + 3 by omega] using CodeAt_seq_left hCInner
  have hCLoad : fetchInstr prog fnId (basePC + 3 + stmtCodeLen bodyStmt) = some (.load nLocals cond 1) := by simpa [show basePC + 1 + 1 + 1 + stmtCodeLen bodyStmt = basePC + 3 + stmtCodeLen bodyStmt by omega] using (CodeAt_seq_left hCReload).singleton
  have hCConst : fetchInstr prog fnId (basePC + 4 + stmtCodeLen bodyStmt) = some (.const (nLocals + 1) 0) := by simpa [show basePC + 1 + 1 + 1 + stmtCodeLen bodyStmt + stmtCodeLen (.load nLocals cond 1) = basePC + 4 + stmtCodeLen bodyStmt by simp [stmtCodeLen]; omega] using (CodeAt_seq_right hCReload).singleton
  have hCBack : fetchInstr prog fnId (basePC + 5 + stmtCodeLen bodyStmt) = some (.jmp (basePC + 2)) := by
    simpa [show basePC + 1 + 1 + 1 + stmtCodeLen (.seq bodyStmt (.seq (.load nLocals cond 1) (.const (nLocals + 1) 0))) = basePC + 5 + stmtCodeLen bodyStmt by simp [stmtCodeLen]; omega, show basePC + 1 + 1 = basePC + 2 by omega] using CodeAt_whileNeq_backJmp hCW
  have hExit : ∀ (stL : VMState) (env : FEnv) (budget : FCost), FunStateOk w fnId (basePC + 2) nLocals lo maxAddr maxCallDepth stL env →
      stL.reg nLocals = 0 → stL.reg (nLocals + 1) = 0 → 1 ≤ budget.steps →
      JointReach (W := W) w prog fnId (basePC + stmtCodeLen bodyStmt + 6) nLocals lo maxAddr maxCallDepth maxAnsWords stepMult 2 stL (pure (some (env, { steps := 1 }))) budget := fun stL env budget hOkL hs0 hs1 hB1 => by
    have := hOkL.hDisj; have := hOkL.hLoHp; have := hOkL.hHpMax
    have rBr := DetReach.step_brEq (W := W) (w := w) (maxAddr := maxAddr) (maxCallDepth := maxCallDepth) (maxAnsWords := maxAnsWords) (by rw [hOkL.hFn, hOkL.hPC]; exact hCBr) hOkL.hCS (by omega) (by omega)
    simp only [hs0, hs1, ↓reduceIte] at rBr
    exact JointReach.of_det (stepMult := stepMult) (slack := 2) (stepB := 1) (st := stL) (st' := { stL with pc := basePC + stmtCodeLen bodyStmt + 6, steps := stL.steps + 1 }) (c := { steps := 1 })
      ⟨hB1, Nat.zero_le _, Nat.zero_le _, Nat.zero_le _⟩ (by dsimp; omega) hOkL.hFn rfl hOkL.hHpMax (RegionPreserved.refl _ _ _ _) hOkL.hFrame rBr
  have hLoop : ∀ m (stL : VMState) (env : FEnv) (budget : FCost) (b : Bool), FunStateOk w fnId (basePC + 2) nLocals lo maxAddr maxCallDepth stL env →
      env cond = .bool b → stL.reg nLocals = (if b then 1 else 0) → stL.reg (nLocals + 1) = 0 → PWhile cond bodySem PBody m env budget → stL.hp + budget.heap ≤ maxAddr →
      JointReach (W := W) w prog fnId (basePC + stmtCodeLen bodyStmt + 6) nLocals lo maxAddr maxCallDepth maxAnsWords stepMult 2 stL (fWhileSem cond bodySem m env) budget := by
    intro m; induction m with
    | zero => intro stL env budget b hOkL hCond hs0 hs1 ⟨hB1, hF⟩ _; rw [hCond] at hF; cases hF; simpa [fWhileSem, hCond] using hExit stL env budget hOkL (by simpa using hs0) hs1 hB1
    | succ m ih =>
        intro stL env budget b hOkL hCond hs0 hs1 hPW hHpL
        cases b with
        | false => simpa [fWhileSem, hCond] using hExit stL env budget hOkL (by simpa using hs0) hs1 hPW.1
        | true =>
            rcases hPW with ⟨hB1, hPWt⟩; rw [hCond] at hPWt; rcases hPWt with ⟨hPB, hNextW⟩
            have := hOkL.hDisj; have := hOkL.hLoHp; have := hOkL.hHpMax
            have rBr := DetReach.step_brEq (W := W) (w := w) (maxAddr := maxAddr) (maxCallDepth := maxCallDepth) (maxAnsWords := maxAnsWords) (by rw [hOkL.hFn, hOkL.hPC]; exact hCBr) hOkL.hCS (by omega) (by omega)
            simp only [hs0, hs1, ↓reduceIte, Nat.one_ne_zero, hOkL.hPC] at rBr
            let bRem := costSub budget { steps := 1 }
            have hJB := (hBody m).run hCBody { stL with pc := basePC + 3, steps := stL.steps + 1 } env bRem { hOkL with hPC := rfl } hPB (by dsimp [bRem, costSub]; exact hHpL)
            have hMin4 : 4 ≤ stepMult * budget.steps := by have := Nat.mul_le_mul_left stepMult hB1; omega
            have hBind := (JointReach.pre_det (extraF := 1) (slack0 := 3) (slack1 := 0) hB1 (by omega) (by omega) rBr (RegionPreserved.refl _ _ _ _) hJB).bind_mid
              (slack1 := 0) (slack2 := 2) (d := 3) (by omega) fun st1 env1 c1' hmMap hC1'le hPo1 => by
              obtain ⟨r, hr, h2⟩ := mem_support_bind_peel _ _ hmMap
              cases r with | none => cases eq_of_mem_support_pure none h2 | some ec1 =>
                rcases ec1 with ⟨e1', c1⟩; rcases Prod.mk.inj (Option.some.inj (eq_of_mem_support_pure _ h2)) with ⟨rfl, rfl⟩
                have hPW1 := (hNextW env1 c1 hr).2
                have hSubEq : costSub budget ({ steps := 1 } + c1) = costSub bRem c1 := by
                  dsimp [bRem, costSub]; congr 1 <;> first | (change budget.steps - (1 + c1.steps) = _; omega) | (change budget.bulk - (0 + c1.bulk) = _; omega) | (change budget.q - (0 + c1.q) = _; omega) | (change budget.heap - (0 + c1.heap) = _; omega)
                have hRemPos : 1 ≤ (costSub budget ({ steps := 1 } + c1)).steps := by rw [hSubEq]; cases m <;> exact hPW1.1
                obtain ⟨b1, hCond1⟩ : ∃ b1 : Bool, env1 cond = .bool b1 := by cases m with | zero => exact ⟨false, hPW1.2⟩ | succ _ => cases hc1 : env1 cond with | bool b1 => exact ⟨b1, rfl⟩ | _ => have := hPW1.2; rw [hc1] at this; exact False.elim this
                obtain ⟨st1b, hOk1b, h1bs0, h1bs1, hReg1b, r1b⟩ := detReach_loadBool (W := W) (maxAnsWords := maxAnsWords) hcond h0F (hPo1.toStateOk hOkL) hCond1 hCLoad (by rw [show basePC + 3 + stmtCodeLen bodyStmt + 1 = basePC + 4 + stmtCodeLen bodyStmt by omega]; exact hCConst)
                have := hOk1b.hDisj; have := hOk1b.hLoHp; have := hOk1b.hHpMax
                have rBk := DetReach.step_jmp (W := W) (w := w) (maxAddr := maxAddr) (maxCallDepth := maxCallDepth) (maxAnsWords := maxAnsWords) (st := st1b) (by rw [hOk1b.hFn, hOk1b.hPC, show basePC + 3 + stmtCodeLen bodyStmt + 2 = basePC + 5 + stmtCodeLen bodyStmt by omega]; exact hCBack) (by omega) hOk1b.hCS
                let st2 := { st1b with pc := basePC + 2, steps := st1b.steps + 1 }
                have hHp2 : st2.hp + (costSub bRem c1).heap ≤ maxAddr := by rw [← hSubEq]; have := hPo1.hHpLo; have := hPo1.hHpHi; have := r1b.hHpLo; have := r1b.hHpHi; have := hC1'le.2.2.2; dsimp [st2, costSub] at this ⊢; omega
                refine ⟨by have := Nat.mul_le_mul_left stepMult hRemPos; omega, st2, r1b.trans rBk, hReg1b, ?_⟩
                rw [hSubEq]; exact ih st2 env1 (costSub bRem c1) b1 { hOk1b with hPC := rfl } hCond1 h1bs0 h1bs1 hPW1 hHp2
            have hSemEq : (fOptBind (fOptMap (fun (e, c) => (e, { steps := 1 } + c)) (bodySem m env)) fun (e1, c1') => fOptMap (fun (e2, c2) => (e2, c1' + c2)) (fWhileSem cond bodySem m e1)) = fWhileSem cond bodySem (m + 1) env := by
              simp only [fWhileSem, hCond, fOptBind, fOptMap, bind_assoc]; congr 1; funext r; cases r <;> simp
            simpa [hSemEq] using hBind
  intro st env budget hOk hPW hHp; have hB1 : 1 ≤ budget.steps := by cases k <;> exact hPW.1
  obtain ⟨b, hCond⟩ : ∃ b : Bool, env cond = .bool b := by cases k with | zero => exact ⟨false, hPW.2⟩ | succ _ => cases hc : env cond with | bool b => exact ⟨b, rfl⟩ | _ => have := hPW.2; rw [hc] at this; exact False.elim this
  obtain ⟨st2, hOk2, hs20, hs21, hReg02, r02⟩ := detReach_loadBool (W := W) (maxAnsWords := maxAnsWords) hcond h0F hOk hCond hC0.singleton (by simpa [stmtCodeLen] using hC1.singleton)
  have hMin2 : 2 ≤ stepMult * budget.steps := by have := Nat.mul_le_mul_left stepMult hB1; omega
  have hPre := JointReach.pre_det (W := W) (stepMult := stepMult) (budget := budget) (d := 2) (extraF := 0) (slack0 := 0) (slack1 := 2)
    (Nat.zero_le _) (by omega) (by omega) r02 hReg02 (by simpa [costSub] using hLoop k st2 env budget b hOk2 hCond hs20 hs21 hPW (by have := r02.hHpLo; have := r02.hHpHi; omega))
  have hMapId : fOptMap (fun (e, c) => (e, ({ steps := 0 } : FCost) + c)) (fWhileSem cond bodySem k env) = fWhileSem cond bodySem k env := by
    unfold fOptMap; trans (fWhileSem cond bodySem k env >>= pure); · congr 1; funext x; cases x with | none => rfl | some ec => simp [FCost.add_zero_left]
    · exact bind_pure _
  simpa [hMapId, stmtCodeLen_compileWhileTrue, Nat.add_assoc] using hPre

end ControlRules

/-! ## 5. Shared Box/Header Emitters and Core Atomic Operations -/

@[expose] def PureAtomBudget (s : FStmt) (env : FEnv) (budget : FCost) : Prop :=
  ∃ env' c, evalPureAtom s env = some (env', c) ∧ costLe c budget
@[expose] def PureAtomPre (w nLocals : Nat) (s : FStmt) (env : FEnv) (budget : FCost) : Prop :=
  ∃ env' c, evalPureAtom s env = some (env', c) ∧ costLe c budget ∧ ∀ i < nLocals, (env' i).fitsW w
theorem PureAtomPre.toBudget {w nLocals : Nat} {s : FStmt} {env : FEnv} {budget : FCost}
    (h : PureAtomPre w nLocals s env budget) : PureAtomBudget s env budget := let ⟨e', c, he, hc, _⟩ := h; ⟨e', c, he, hc⟩

@[expose] def emitBox2Code (nLocals dst tag valReg : Nat) : List VMInstr :=
  [.const (nLocals + 6) 2, .alloc (nLocals + 7) (nLocals + 6), .const (nLocals + 6) tag,
   .store (nLocals + 7) 0 (nLocals + 6), .store (nLocals + 7) 1 valReg, .mov dst (nLocals + 7)]

@[expose] def emitBox3Code (nLocals dst tag v1Reg v2Reg : Nat) : List VMInstr :=
  [.const (nLocals + 6) 3, .alloc (nLocals + 7) (nLocals + 6), .const (nLocals + 6) tag,
   .store (nLocals + 7) 0 (nLocals + 6), .store (nLocals + 7) 1 v1Reg,
   .store (nLocals + 7) 2 v2Reg, .mov dst (nLocals + 7)]

@[expose] def emitAllocHdrCode (nLocals tag lenReg ptrReg : Nat) : List VMInstr :=
  [.const (nLocals + 6) 2, .bin .add (nLocals + 6) lenReg (nLocals + 6), .alloc ptrReg (nLocals + 6),
   .const (nLocals + 6) tag, .store ptrReg 0 (nLocals + 6), .store ptrReg 1 lenReg]

theorem emitBox2Code_str_fits {w nLocals dst tag valReg : Nat} (hw : 64 ≤ w) (hdst : dst < nLocals)
    (hVal : valReg < nLocals + 6) (hLoc : nLocals + 8 < 2 ^ 32) (hTag : Fits w tag) :
    ∀ ins ∈ emitBox2Code nLocals dst tag valReg, isStraightInstr ins ∧ instrFitsW w ins := by
  intro ins hm; simp only [emitBox2Code, List.mem_cons, List.not_mem_nil, or_false] at hm
  rcases hm with rfl | rfl | rfl | rfl | rfl | rfl <;>
    exact ⟨trivial, by simp only [instrFitsW]; refine ⟨?_, ?_⟩ <;> first | exact fits_of_lt_pow32 hw (by omega) | exact hTag | exact ⟨fits_of_lt_pow32 hw (by omega), fits_of_lt_pow32 hw (by omega)⟩⟩

theorem emitBox3Code_str_fits {w nLocals dst tag v1Reg v2Reg : Nat} (hw : 64 ≤ w) (hdst : dst < nLocals)
    (hv1 : v1Reg < nLocals + 6) (hv2 : v2Reg < nLocals + 6) (hLoc : nLocals + 8 < 2 ^ 32) (hTag : Fits w tag) :
    ∀ ins ∈ emitBox3Code nLocals dst tag v1Reg v2Reg, isStraightInstr ins ∧ instrFitsW w ins := by
  intro ins hm; simp only [emitBox3Code, List.mem_cons, List.not_mem_nil, or_false] at hm
  rcases hm with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
    exact ⟨trivial, by simp only [instrFitsW]; refine ⟨?_, ?_⟩ <;> first | exact fits_of_lt_pow32 hw (by omega) | exact hTag | exact ⟨fits_of_lt_pow32 hw (by omega), fits_of_lt_pow32 hw (by omega)⟩⟩

theorem emitAllocHdrCode_str_fits {w nLocals tag lenReg ptrReg : Nat} (hw : 64 ≤ w)
    (hLen : lenReg < nLocals + 6) (hPtr : ptrReg < nLocals + 6) (hLoc : nLocals + 8 < 2 ^ 32) (hTag : Fits w tag) :
    ∀ ins ∈ emitAllocHdrCode nLocals tag lenReg ptrReg, isStraightInstr ins ∧ instrFitsW w ins := by
  intro ins hm; simp only [emitAllocHdrCode, List.mem_cons, List.not_mem_nil, or_false] at hm
  rcases hm with rfl | rfl | rfl | rfl | rfl | rfl <;>
    exact ⟨trivial, by simp only [instrFitsW]; refine ⟨?_, ?_⟩ <;> first | exact fits_of_lt_pow32 hw (by omega) | exact hTag | exact ⟨fits_of_lt_pow32 hw (by omega), by omega⟩ | exact ⟨fits_of_lt_pow32 hw (by omega), fits_of_lt_pow32 hw (by omega)⟩⟩

theorem detRun_emitBox2 {w nLocals dst tag valReg lo maxAddr : Nat} {st : VMState}
    (hdst : dst < nLocals) (hVal : valReg < nLocals + 6) (hTag : Fits w tag)
    (hDisj : st.fp + nLocals + 8 ≤ lo) (hLoHp : lo ≤ st.hp) (hHp : st.hp + 2 ≤ maxAddr) (hFitMax : Fits w maxAddr) :
    let code := emitBox2Code nLocals dst tag valReg; let st' := detRun code st
    detRunSafe w maxAddr code st ∧ detRunBulk code st = 0 ∧ detRunHeap code st = 2 ∧ st'.hp = st.hp + 2 ∧
    st'.mem st.hp = tag ∧ st'.mem (st.hp + 1) = st.reg valReg ∧ st'.reg dst = st.hp ∧
    (∀ i < nLocals, i ≠ dst → st'.reg i = st.reg i) ∧ RegionPreserved st.fp lo st.hp st.mem st'.mem := by
  have h2F : Fits w 2 := fits_of_le (Nat.le_trans (Nat.le_add_left 2 st.hp) hHp) hFitMax
  have hHpM : st.hp ≤ maxAddr := Nat.le_trans (Nat.le_add_right st.hp 2) hHp
  have hR : ∀ r < nLocals + 8, st.fp + r ≤ maxAddr := fun r hr => reg_le_max hDisj hLoHp hHpM hr
  have hFpLo : st.fp ≤ lo := by omega
  have h6lt : nLocals + 6 < nLocals + 8 := Nat.add_lt_add_left (by decide) nLocals
  have h7lt : nLocals + 7 < nLocals + 8 := Nat.add_lt_add_left (by decide) nLocals
  have hVlt : valReg < nLocals + 8 := Nat.lt_trans hVal (Nat.add_lt_add_left (by decide) nLocals)
  have hDlt : dst < nLocals + 8 := Nat.lt_trans hdst (Nat.lt_add_of_pos_right (by decide))
  have hM : (detRun (emitBox2Code nLocals dst tag valReg) st).mem =
      Function.update (Function.update (Function.update (Function.update (Function.update (Function.update st.mem (st.fp + (nLocals + 6)) 2) (st.fp + (nLocals + 7)) st.hp) (st.fp + (nLocals + 6)) tag) st.hp tag) (st.hp + 1) (st.reg valReg)) (st.fp + dst) st.hp := by
    simp only [emitBox2Code, detRun, detStep1, VMState.setReg, VMState.writeMem, VMState.reg, Nat.add_zero, Function.update_self,
      Function.update_of_ne (reg_ne_reg (fp := st.fp) (show nLocals + 7 ≠ nLocals + 6 by omega)),
      Function.update_of_ne (reg_ne_hp hDisj hLoHp h7lt (Nat.le_refl _)),
      Function.update_of_ne (reg_ne_hp hDisj hLoHp h7lt (Nat.le_succ _)),
      Function.update_of_ne (reg_ne_hp hDisj hLoHp hVlt (Nat.le_refl _)),
      Function.update_of_ne (reg_ne_reg (fp := st.fp) (Nat.ne_of_lt hVal)),
      Function.update_of_ne (reg_ne_reg (fp := st.fp) (Nat.ne_of_lt (Nat.lt_succ_of_lt hVal)))]
  refine ⟨?_, by simp [emitBox2Code, detRunBulk, detBulk1], by simp [emitBox2Code, detRunHeap, detHeap1, detStep1, VMState.reg, VMState.setReg],
    by simp [emitBox2Code, detRun, detStep1, VMState.reg, VMState.setReg, VMState.writeMem],
    by rw [hM, Function.update_of_ne (hp_ne_reg hDisj hLoHp hDlt (Nat.le_refl _)), Function.update_of_ne (Nat.ne_of_lt (Nat.lt_succ_self _)), Function.update_self],
    by rw [hM, Function.update_of_ne (hp_ne_reg hDisj hLoHp hDlt (Nat.le_succ _)), Function.update_self],
    by rw [VMState.reg, detRun_fp, hM, Function.update_self],
    fun i hi hne => by
      have hilt : i < nLocals + 8 := Nat.lt_trans hi (Nat.lt_add_of_pos_right (by decide))
      rw [VMState.reg, detRun_fp, hM,
        Function.update_of_ne (reg_ne_reg hne), Function.update_of_ne (reg_ne_hp hDisj hLoHp hilt (Nat.le_succ _)),
        Function.update_of_ne (reg_ne_hp hDisj hLoHp hilt (Nat.le_refl _)), Function.update_of_ne (reg_ne_reg (Nat.ne_of_lt (Nat.lt_add_right 6 hi))),
        Function.update_of_ne (reg_ne_reg (Nat.ne_of_lt (Nat.lt_add_right 7 hi))), Function.update_of_ne (reg_ne_reg (Nat.ne_of_lt (Nat.lt_add_right 6 hi)))]; rfl,
    RegionPreserved.of_forall fun a ha => by
      rw [hM, update_frame_pres hDisj hDlt ha, update_above_pres hFpLo hLoHp (Nat.le_succ _) ha,
        update_above_pres hFpLo hLoHp (Nat.le_refl _) ha, update_frame_pres hDisj h6lt ha,
        update_frame_pres hDisj h7lt ha, update_frame_pres hDisj h6lt ha]⟩
  dsimp only [emitBox2Code, detRunSafe, detSafe1, detStep1, VMState.setReg, VMState.writeMem, VMState.reg]
  simp only [Nat.add_zero, Function.update_self, Function.update_of_ne (reg_ne_reg (fp := st.fp) (show nLocals + 7 ≠ nLocals + 6 by omega)), Function.update_of_ne (reg_ne_hp hDisj hLoHp h7lt (Nat.le_refl _))]
  exact ⟨⟨h2F, hR _ h6lt⟩, ⟨hR _ h7lt, hR _ h6lt, hHp⟩, ⟨hTag, hR _ h6lt⟩, ⟨hR _ h7lt, hR _ h6lt, hHpM⟩, ⟨hR _ h7lt, hR _ hVlt, Nat.le_trans (Nat.le_succ _) hHp⟩, ⟨hR _ hDlt, hR _ h7lt⟩, trivial⟩

theorem detRun_emitBox3 {w nLocals dst tag v1Reg v2Reg lo maxAddr : Nat} {st : VMState}
    (hdst : dst < nLocals) (hv1 : v1Reg < nLocals + 6) (hv2 : v2Reg < nLocals + 6) (hTag : Fits w tag)
    (hDisj : st.fp + nLocals + 8 ≤ lo) (hLoHp : lo ≤ st.hp) (hHp : st.hp + 3 ≤ maxAddr) (hFitMax : Fits w maxAddr) :
    let code := emitBox3Code nLocals dst tag v1Reg v2Reg; let st' := detRun code st
    detRunSafe w maxAddr code st ∧ detRunBulk code st = 0 ∧ detRunHeap code st = 3 ∧ st'.hp = st.hp + 3 ∧
    st'.mem st.hp = tag ∧ st'.mem (st.hp + 1) = st.reg v1Reg ∧ st'.mem (st.hp + 2) = st.reg v2Reg ∧
    st'.reg dst = st.hp ∧ (∀ i < nLocals, i ≠ dst → st'.reg i = st.reg i) ∧ RegionPreserved st.fp lo st.hp st.mem st'.mem := by
  have h3F : Fits w 3 := fits_of_le (Nat.le_trans (Nat.le_add_left 3 st.hp) hHp) hFitMax
  have hHpM : st.hp ≤ maxAddr := Nat.le_trans (Nat.le_add_right st.hp 3) hHp
  have hR : ∀ r < nLocals + 8, st.fp + r ≤ maxAddr := fun r hr => reg_le_max hDisj hLoHp hHpM hr
  have hFpLo : st.fp ≤ lo := by omega
  have h6lt : nLocals + 6 < nLocals + 8 := Nat.add_lt_add_left (by decide) nLocals
  have h7lt : nLocals + 7 < nLocals + 8 := Nat.add_lt_add_left (by decide) nLocals
  have h1lt : v1Reg < nLocals + 8 := Nat.lt_trans hv1 (Nat.add_lt_add_left (by decide) nLocals)
  have h2lt : v2Reg < nLocals + 8 := Nat.lt_trans hv2 (Nat.add_lt_add_left (by decide) nLocals)
  have hDlt : dst < nLocals + 8 := Nat.lt_trans hdst (Nat.lt_add_of_pos_right (by decide))
  have hM : (detRun (emitBox3Code nLocals dst tag v1Reg v2Reg) st).mem =
      Function.update (Function.update (Function.update (Function.update (Function.update (Function.update (Function.update st.mem (st.fp + (nLocals + 6)) 3) (st.fp + (nLocals + 7)) st.hp) (st.fp + (nLocals + 6)) tag) st.hp tag) (st.hp + 1) (st.reg v1Reg)) (st.hp + 2) (st.reg v2Reg)) (st.fp + dst) st.hp := by
    simp only [emitBox3Code, detRun, detStep1, VMState.setReg, VMState.writeMem, VMState.reg, Nat.add_zero, Function.update_self,
      Function.update_of_ne (reg_ne_reg (fp := st.fp) (show nLocals + 7 ≠ nLocals + 6 by omega)),
      Function.update_of_ne (reg_ne_hp hDisj hLoHp h7lt (Nat.le_refl _)),
      Function.update_of_ne (reg_ne_hp hDisj hLoHp h7lt (Nat.le_succ _)),
      Function.update_of_ne (reg_ne_hp hDisj hLoHp h7lt (Nat.le_add_right _ 2)),
      Function.update_of_ne (reg_ne_hp hDisj hLoHp h1lt (Nat.le_refl _)),
      Function.update_of_ne (reg_ne_reg (fp := st.fp) (Nat.ne_of_lt hv1)),
      Function.update_of_ne (reg_ne_reg (fp := st.fp) (Nat.ne_of_lt (Nat.lt_succ_of_lt hv1))),
      Function.update_of_ne (reg_ne_hp hDisj hLoHp h2lt (Nat.le_succ _)),
      Function.update_of_ne (reg_ne_hp hDisj hLoHp h2lt (Nat.le_refl _)),
      Function.update_of_ne (reg_ne_reg (fp := st.fp) (Nat.ne_of_lt hv2)),
      Function.update_of_ne (reg_ne_reg (fp := st.fp) (Nat.ne_of_lt (Nat.lt_succ_of_lt hv2)))]
  refine ⟨?_, by simp [emitBox3Code, detRunBulk, detBulk1], by simp [emitBox3Code, detRunHeap, detHeap1, detStep1, VMState.reg, VMState.setReg],
    by simp [emitBox3Code, detRun, detStep1, VMState.reg, VMState.setReg, VMState.writeMem],
    by rw [hM, Function.update_of_ne (hp_ne_reg hDisj hLoHp hDlt (Nat.le_refl _)), Function.update_of_ne (show st.hp ≠ st.hp + 2 by omega), Function.update_of_ne (Nat.ne_of_lt (Nat.lt_succ_self _)), Function.update_self],
    by rw [hM, Function.update_of_ne (hp_ne_reg hDisj hLoHp hDlt (Nat.le_succ _)), Function.update_of_ne (Nat.ne_of_lt (Nat.lt_succ_self _)), Function.update_self],
    by rw [hM, Function.update_of_ne (hp_ne_reg hDisj hLoHp hDlt (Nat.le_add_right _ 2)), Function.update_self],
    by rw [VMState.reg, detRun_fp, hM, Function.update_self],
    fun i hi hne => by
      have hilt : i < nLocals + 8 := Nat.lt_trans hi (Nat.lt_add_of_pos_right (by decide))
      rw [VMState.reg, detRun_fp, hM,
        Function.update_of_ne (reg_ne_reg hne), Function.update_of_ne (reg_ne_hp hDisj hLoHp hilt (Nat.le_add_right _ 2)),
        Function.update_of_ne (reg_ne_hp hDisj hLoHp hilt (Nat.le_succ _)), Function.update_of_ne (reg_ne_hp hDisj hLoHp hilt (Nat.le_refl _)),
        Function.update_of_ne (reg_ne_reg (Nat.ne_of_lt (Nat.lt_add_right 6 hi))), Function.update_of_ne (reg_ne_reg (Nat.ne_of_lt (Nat.lt_add_right 7 hi))),
        Function.update_of_ne (reg_ne_reg (Nat.ne_of_lt (Nat.lt_add_right 6 hi)))]; rfl,
    RegionPreserved.of_forall fun a ha => by
      rw [hM, update_frame_pres hDisj hDlt ha, update_above_pres hFpLo hLoHp (Nat.le_add_right _ 2) ha,
        update_above_pres hFpLo hLoHp (Nat.le_succ _) ha, update_above_pres hFpLo hLoHp (Nat.le_refl _) ha,
        update_frame_pres hDisj h6lt ha, update_frame_pres hDisj h7lt ha, update_frame_pres hDisj h6lt ha]⟩
  dsimp only [emitBox3Code, detRunSafe, detSafe1, detStep1, VMState.setReg, VMState.writeMem, VMState.reg]
  simp only [Nat.add_zero, Function.update_self, Function.update_of_ne (reg_ne_reg (fp := st.fp) (show nLocals + 7 ≠ nLocals + 6 by omega)), Function.update_of_ne (reg_ne_hp hDisj hLoHp h7lt (Nat.le_refl _)), Function.update_of_ne (reg_ne_hp hDisj hLoHp h7lt (Nat.le_succ _))]
  exact ⟨⟨h3F, hR _ h6lt⟩, ⟨hR _ h7lt, hR _ h6lt, hHp⟩, ⟨hTag, hR _ h6lt⟩, ⟨hR _ h7lt, hR _ h6lt, hHpM⟩, ⟨hR _ h7lt, hR _ h1lt, Nat.le_trans (Nat.le_add_right _ 2) hHp⟩, ⟨hR _ h7lt, hR _ h2lt, Nat.le_trans (Nat.le_succ _) hHp⟩, ⟨hR _ hDlt, hR _ h7lt⟩, trivial⟩

theorem detRun_emitAllocHdr {w nLocals tag lenReg ptrReg lo maxAddr : Nat} {st : VMState}
    (hLen : lenReg < nLocals + 6) (hPtrHi : ptrReg < nLocals + 6) (hNe : ptrReg ≠ lenReg)
    (hTag : Fits w tag) (hDisj : st.fp + nLocals + 8 ≤ lo) (hLoHp : lo ≤ st.hp) (hHp : st.hp + (2 + st.reg lenReg) ≤ maxAddr) (hFitMax : Fits w maxAddr) :
    let code := emitAllocHdrCode nLocals tag lenReg ptrReg; let st' := detRun code st
    detRunSafe w maxAddr code st ∧ detRunBulk code st = 0 ∧ detRunHeap code st = 2 + st.reg lenReg ∧ st'.hp = st.hp + (2 + st.reg lenReg) ∧
    st'.reg ptrReg = st.hp ∧ (∀ r < nLocals + 6, r ≠ ptrReg → st'.reg r = st.reg r) ∧
    st'.mem st.hp = tag ∧ st'.mem (st.hp + 1) = st.reg lenReg ∧ RegionPreserved st.fp lo st.hp st.mem st'.mem := by
  have h2F : Fits w 2 := fits_of_le (by omega) hFitMax; have hAddF : Fits w (st.reg lenReg + 2) := fits_of_le (by omega) hFitMax
  have hHpM : st.hp ≤ maxAddr := by omega
  have hR : ∀ r < nLocals + 8, st.fp + r ≤ maxAddr := fun r hr => reg_le_max hDisj hLoHp hHpM hr
  have hFpLo : st.fp ≤ lo := by omega
  have h6lt : nLocals + 6 < nLocals + 8 := Nat.add_lt_add_left (by decide) nLocals
  have hLlt : lenReg < nLocals + 8 := Nat.lt_trans hLen (Nat.add_lt_add_left (by decide) nLocals)
  have hPlt : ptrReg < nLocals + 8 := Nat.lt_trans hPtrHi (Nat.add_lt_add_left (by decide) nLocals)
  have hM : (detRun (emitAllocHdrCode nLocals tag lenReg ptrReg) st).mem =
      Function.update (Function.update (Function.update (Function.update (Function.update (Function.update st.mem (st.fp + (nLocals + 6)) 2) (st.fp + (nLocals + 6)) (st.reg lenReg + 2)) (st.fp + ptrReg) st.hp) (st.fp + (nLocals + 6)) tag) st.hp tag) (st.hp + 1) (st.reg lenReg) := by
    simp only [emitAllocHdrCode, detRun, detStep1, VMState.setReg, VMState.writeMem, VMState.reg, RAMBinOp.eval, Nat.add_zero, Function.update_self,
      Function.update_of_ne (reg_ne_reg (fp := st.fp) (Nat.ne_of_lt hLen)),
      Function.update_of_ne (reg_ne_reg (fp := st.fp) (Nat.ne_of_lt hPtrHi)),
      Function.update_of_ne (reg_ne_hp hDisj hLoHp hPlt (Nat.le_refl _)),
      Function.update_of_ne (reg_ne_hp hDisj hLoHp hLlt (Nat.le_refl _)),
      Function.update_of_ne (reg_ne_reg (fp := st.fp) hNe.symm)]
  refine ⟨?_, by simp [emitAllocHdrCode, detRunBulk, detBulk1],
    by simp only [emitAllocHdrCode, detRunHeap, detHeap1, detStep1, VMState.reg, VMState.setReg, RAMBinOp.eval, Function.update_self, Function.update_of_ne (reg_ne_reg (fp := st.fp) (Nat.ne_of_lt hLen))]; omega,
    by simp only [emitAllocHdrCode, detRun, detStep1, VMState.reg, VMState.setReg, VMState.writeMem, RAMBinOp.eval, Function.update_self, Function.update_of_ne (reg_ne_reg (fp := st.fp) (Nat.ne_of_lt hLen))]; omega,
    by rw [VMState.reg, detRun_fp, hM, Function.update_of_ne (reg_ne_hp hDisj hLoHp hPlt (Nat.le_succ _)), Function.update_of_ne (reg_ne_hp hDisj hLoHp hPlt (Nat.le_refl _)), Function.update_of_ne (reg_ne_reg (Nat.ne_of_lt hPtrHi)), Function.update_self],
    fun r hr hne => by
      have hrlt : r < nLocals + 8 := Nat.lt_trans hr (Nat.add_lt_add_left (by decide) nLocals)
      rw [VMState.reg, detRun_fp, hM, Function.update_of_ne (reg_ne_hp hDisj hLoHp hrlt (Nat.le_succ _)), Function.update_of_ne (reg_ne_hp hDisj hLoHp hrlt (Nat.le_refl _)),
        Function.update_of_ne (reg_ne_reg (Nat.ne_of_lt hr)), Function.update_of_ne (reg_ne_reg hne), Function.update_of_ne (reg_ne_reg (Nat.ne_of_lt hr)), Function.update_of_ne (reg_ne_reg (Nat.ne_of_lt hr))]; rfl,
    by rw [hM, Function.update_of_ne (Nat.ne_of_lt (Nat.lt_succ_self _)), Function.update_self], by rw [hM, Function.update_self],
    RegionPreserved.of_forall fun a ha => by
      rw [hM, update_above_pres hFpLo hLoHp (Nat.le_succ _) ha, update_above_pres hFpLo hLoHp (Nat.le_refl _) ha,
        update_frame_pres hDisj h6lt ha, update_frame_pres hDisj hPlt ha, update_frame_pres hDisj h6lt ha, update_frame_pres hDisj h6lt ha]⟩
  dsimp only [emitAllocHdrCode, detRunSafe, detSafe1, detStep1, VMState.setReg, VMState.writeMem, VMState.reg, RAMBinOp.eval]
  simp only [Nat.add_zero, Function.update_self, Function.update_of_ne (reg_ne_reg (fp := st.fp) (Nat.ne_of_lt hLen)), Function.update_of_ne (reg_ne_reg (fp := st.fp) (Nat.ne_of_lt hPtrHi)), Function.update_of_ne (reg_ne_hp hDisj hLoHp hPlt (Nat.le_refl _))]
  exact ⟨⟨h2F, hR _ h6lt⟩, ⟨hR _ h6lt, hR _ hLlt, hR _ h6lt, hAddF⟩, ⟨hR _ hPlt, hR _ h6lt, by dsimp only [VMState.reg] at hHp; omega⟩, ⟨hTag, hR _ h6lt⟩, ⟨hR _ hPlt, hR _ h6lt, hHpM⟩, ⟨hR _ hPlt, hR _ hLlt, by dsimp only [VMState.reg] at hHp; omega⟩, trivial⟩

@[expose] def emitCmpBoxBool (nLocals dst : Nat) (isLt : Bool) (a b : Nat) (bT bE : Bool) : Stmt :=
  let s2 := nLocals + 2
  let br := if isLt then Stmt.iteLt a b (.const s2 (if bT then 1 else 0)) (.const s2 (if bE then 1 else 0))
            else Stmt.iteEq a b (.const s2 (if bT then 1 else 0)) (.const s2 (if bE then 1 else 0))
  .seq br (straightStmt (emitBox2Code nLocals dst 1 s2))

theorem stmtCodeLen_emitCmpBoxBool (nLocals dst : Nat) (isLt : Bool) (a b : Nat) (bT bE : Bool) :
    stmtCodeLen (emitCmpBoxBool nLocals dst isLt a b bT bE) = 10 := by
  cases isLt <;> simp [emitCmpBoxBool, emitBox2Code, straightStmt, seqList, instrToStmt, stmtCodeLen]

theorem stmtFitsW_emitCmpBoxBool {w basePC nLocals dst : Nat} {isLt : Bool} {a b : Nat} {bT bE : Bool}
    (hw : 64 ≤ w) (hdst : dst < nLocals) (ha : a < nLocals + 6) (hb : b < nLocals + 6)
    (hLoc : nLocals + 8 < 2 ^ 32) (hPC : Fits w (basePC + 10)) :
    StmtFitsW w basePC (emitCmpBoxBool nLocals dst isLt a b bT bE) := by
  have hStr := emitBox2Code_str_fits (w := w) (nLocals := nLocals) (dst := dst) (tag := 1) (valReg := nLocals + 2) hw hdst (by omega) hLoc (fits_of_lt_pow32 hw (by omega))
  have hcT : StmtFitsW w (basePC + 3) (.const (nLocals + 2) (if bT then 1 else 0)) := fun i hi => by
    simp [compileStmt] at hi; subst hi; exact ⟨fits_of_lt_pow32 hw (by omega), fits_of_lt_pow32 hw (by cases bT <;> simp)⟩
  have hcE : StmtFitsW w (basePC + 1) (.const (nLocals + 2) (if bE then 1 else 0)) := fun i hi => by
    simp [compileStmt] at hi; subst hi; exact ⟨fits_of_lt_pow32 hw (by omega), fits_of_lt_pow32 hw (by cases bE <;> simp)⟩
  rw [emitCmpBoxBool, stmtFitsW_seq_iff]
  refine ⟨?_, stmtFitsW_straightStmt (fun i hi => (hStr i hi).1) (fun i hi => (hStr i hi).2)⟩
  cases isLt with
  | false => exact stmtFitsW_iteEq (fits_of_lt_pow32 hw (by omega)) (fits_of_lt_pow32 hw (by omega)) (by simp [stmtCodeLen]; exact fits_of_le (by omega) hPC) hcE (by simpa [stmtCodeLen] using hcT)
  | true => exact stmtFitsW_iteLt (fits_of_lt_pow32 hw (by omega)) (fits_of_lt_pow32 hw (by omega)) (by simp [stmtCodeLen]; exact fits_of_le (by omega) hPC) hcE (by simpa [stmtCodeLen] using hcT)

theorem detReach_cmpBoxBool {w fnId pc0 nLocals dst lo maxAddr maxCallDepth maxAnsWords : Nat} {prog : VMProg}
    {isLt : Bool} {a b : Nat} {bT bE : Bool} {st : VMState}
    (hdst : dst < nLocals) (ha : a < nLocals + 6) (hb : b < nLocals + 6)
    (hFn : st.curFn = fnId) (hPC : st.pc = pc0) (hDisj : st.fp + nLocals + 8 ≤ lo) (hLoHp : lo ≤ st.hp)
    (hHp : st.hp + 2 ≤ maxAddr) (hFitMax : Fits w maxAddr) (hCS : st.callStack.length ≤ maxCallDepth)
    (hCode : CodeAt prog fnId pc0 (compileStmt pc0 (emitCmpBoxBool nLocals dst isLt a b bT bE))) :
    let res : Bool := if (if isLt then decide (st.reg a < st.reg b) else decide (st.reg a = st.reg b)) then bT else bE
    ∃ st' : VMState, st'.curFn = fnId ∧ st'.pc = pc0 + 10 ∧ st'.fp = st.fp ∧ st'.hp = st.hp + 2 ∧
      ReprFVal w st'.mem lo st'.hp (st'.reg dst) (.bool res) ∧ (∀ i < nLocals, i ≠ dst → st'.reg i = st.reg i) ∧
      RegionPreserved st.fp lo st.hp st.mem st'.mem ∧ DetReach (W := W) w prog maxAddr maxCallDepth maxAnsWords st st' 9 0 2 := by
  intro res; have hCBr := CodeAt_seq_left hCode; have hCBox := CodeAt_seq_right hCode
  have hStr : ∀ ins ∈ emitBox2Code nLocals dst 1 (nLocals + 2), isStraightInstr ins := fun i hi => by
    simp only [emitBox2Code, List.mem_cons, List.not_mem_nil, or_false] at hi; rcases hi with rfl | rfl | rfl | rfl | rfl | rfl <;> trivial
  have hCBox' : CodeAt prog fnId (pc0 + 4) (emitBox2Code nLocals dst 1 (nLocals + 2)) := by
    rw [compileStmt_straightStmt _ _ hStr] at hCBox; cases isLt <;> simpa [stmtCodeLen] using hCBox
  have h1F : Fits w 1 := fits_of_le (by omega) hFitMax; have h0F : Fits w 0 := fits_of_le (by omega) hFitMax
  have hBrCommon : ∀ (cond : Bool),
      (cond = if isLt then decide (st.reg a < st.reg b) else decide (st.reg a = st.reg b)) →
      DetReach (W := W) w prog maxAddr maxCallDepth maxAnsWords st { st with pc := if cond then pc0 + 3 else pc0 + 1, steps := st.steps + 1 } 1 0 0 →
      fetchInstr prog fnId (pc0 + 1) = some (.const (nLocals + 2) (if bE then 1 else 0)) →
      fetchInstr prog fnId (pc0 + 2) = some (.jmp (pc0 + 4)) →
      fetchInstr prog fnId (pc0 + 3) = some (.const (nLocals + 2) (if bT then 1 else 0)) →
      ∃ st1 : VMState, st1.curFn = fnId ∧ st1.pc = pc0 + 4 ∧ st1.fp = st.fp ∧ st1.hp = st.hp ∧ st1.callStack.length ≤ maxCallDepth ∧
        st1.reg (nLocals + 2) = (if res then 1 else 0) ∧ (∀ i < nLocals, st1.reg i = st.reg i) ∧
        RegionPreserved st.fp lo st.hp st.mem st1.mem ∧ DetReach (W := W) w prog maxAddr maxCallDepth maxAnsWords st st1 3 0 0 := by
    intro cond hC r0 hFE hFJ hFT
    have hS2A : st.fp + (nLocals + 2) ≤ maxAddr := by omega
    have hFpA : st.fp ≤ maxAddr := by omega
    cases cond with
    | true =>
        simp only [↓reduceIte] at r0; let stA := { st with pc := pc0 + 3, steps := st.steps + 1 }
        have r1 := DetReach.step_one (W := W) (w := w) (maxAddr := maxAddr) (maxCallDepth := maxCallDepth) (maxAnsWords := maxAnsWords) (st := stA) (ins := .const (nLocals + 2) (if bT then 1 else 0)) (by rw [hFn]; exact hFT) ⟨by cases bT <;> assumption, hS2A⟩ hCS
        exact ⟨detStep1 stA (.const (nLocals + 2) (if bT then 1 else 0)), hFn, rfl, rfl, rfl, hCS,
          by have hres : res = bT := by simp [res, ← hC]
             rw [hres]; simp [stA, detStep1, VMState.reg, VMState.setReg],
          fun i hi => by simp [stA, detStep1, VMState.reg, VMState.setReg, Function.update_of_ne (show st.fp + i ≠ st.fp + (nLocals + 2) by omega)],
          RegionPreserved.update_frame hDisj (by omega), (r0.trans r1).mono (s2 := 3) (b2 := 0) (h2 := 0) (by omega) (by dsimp [detBulk1]; omega) (by dsimp [detHeap1]; omega)⟩
    | false =>
        simp only [Bool.false_eq_true, ↓reduceIte] at r0; let stA := { st with pc := pc0 + 1, steps := st.steps + 1 }
        have r1 := DetReach.step_one (W := W) (w := w) (maxAddr := maxAddr) (maxCallDepth := maxCallDepth) (maxAnsWords := maxAnsWords) (st := stA) (ins := .const (nLocals + 2) (if bE then 1 else 0)) (by rw [hFn]; exact hFE) ⟨by cases bE <;> assumption, hS2A⟩ hCS
        let stB := detStep1 stA (.const (nLocals + 2) (if bE then 1 else 0))
        have r2 := DetReach.step_jmp (W := W) (w := w) (maxAddr := maxAddr) (maxCallDepth := maxCallDepth) (maxAnsWords := maxAnsWords) (st := stB) (by dsimp [stB, stA, detStep1]; rw [hFn]; exact hFJ) hFpA hCS
        exact ⟨{ stB with pc := pc0 + 4, steps := stB.steps + 1 }, hFn, rfl, rfl, rfl, hCS,
          by have hres : res = bE := by simp [res, ← hC]
             rw [hres]; simp [stB, stA, detStep1, VMState.reg, VMState.setReg],
          fun i hi => by simp [stB, stA, detStep1, VMState.reg, VMState.setReg, Function.update_of_ne (show st.fp + i ≠ st.fp + (nLocals + 2) by omega)],
          RegionPreserved.update_frame hDisj (by omega), ((r0.trans r1).trans r2).mono (s2 := 3) (b2 := 0) (h2 := 0) (by omega) (by dsimp [detBulk1]; omega) (by dsimp [detHeap1]; omega)⟩
  have hMid : ∃ st1 : VMState, st1.curFn = fnId ∧ st1.pc = pc0 + 4 ∧ st1.fp = st.fp ∧ st1.hp = st.hp ∧ st1.callStack.length ≤ maxCallDepth ∧
      st1.reg (nLocals + 2) = (if res then 1 else 0) ∧ (∀ i < nLocals, st1.reg i = st.reg i) ∧
      RegionPreserved st.fp lo st.hp st.mem st1.mem ∧ DetReach (W := W) w prog maxAddr maxCallDepth maxAnsWords st st1 3 0 0 := by
    cases isLt with
    | false =>
        have r0 := DetReach.step_brEq (W := W) (w := w) (maxAddr := maxAddr) (maxCallDepth := maxCallDepth) (maxAnsWords := maxAnsWords) (by rw [hFn, hPC]; exact CodeAt_iteEq_branch hCBr) hCS (by omega) (by omega)
        refine hBrCommon (decide (st.reg a = st.reg b)) rfl (by simpa [stmtCodeLen, hPC] using r0) (CodeAt_iteEq_else hCBr).singleton (by simpa [stmtCodeLen] using CodeAt_iteEq_jmp hCBr) (by simpa [stmtCodeLen] using (CodeAt_iteEq_then hCBr).singleton)
    | true =>
        have r0 := DetReach.step_brLt (W := W) (w := w) (maxAddr := maxAddr) (maxCallDepth := maxCallDepth) (maxAnsWords := maxAnsWords) (by rw [hFn, hPC]; exact CodeAt_iteLt_branch hCBr) hCS (by omega) (by omega)
        refine hBrCommon (decide (st.reg a < st.reg b)) rfl (by simpa [stmtCodeLen, hPC] using r0) (CodeAt_iteLt_else hCBr).singleton (by simpa [stmtCodeLen] using CodeAt_iteLt_jmp hCBr) (by simpa [stmtCodeLen] using (CodeAt_iteLt_then hCBr).singleton)
  obtain ⟨st1, hFn1, hPC1, hFP1, hHp1, hCS1, h1s2, h1Loc, hReg01, r01⟩ := hMid
  obtain ⟨hBsf, hBbk, hBhp, hHp2, hTag, hVal, hDst, hOther, hReg12⟩ := detRun_emitBox2 (tag := 1) (valReg := nLocals + 2) (lo := lo) (st := st1) hdst (by omega) h1F (by rw [hFP1]; exact hDisj) (by rw [hHp1]; exact hLoHp) (by rw [hHp1]; exact hHp) hFitMax
  obtain ⟨hFn2, hPC2, r12⟩ := DetReach.of_detRun (W := W) (emitBox2Code nLocals dst 1 (nLocals + 2)) st1 hFn1 (by rw [hPC1]; exact hCBox') hBsf hCS1
  exact ⟨detRun (emitBox2Code nLocals dst 1 (nLocals + 2)) st1, hFn2, by rw [hPC2, hPC1]; simp [emitBox2Code], (detRun_fp _ _).trans hFP1, by rw [hHp2, hHp1],
    .bool (by rw [hDst, hHp1]; exact hLoHp) (by rw [hDst, hHp2]) (by rw [hDst]; exact hTag) (by rw [hDst, hVal, h1s2]),
    fun i hi hne => (hOther i hi hne).trans (h1Loc i hi), hReg01.trans (Nat.le_refl _) (by rw [← hFP1, ← hHp1]; exact hReg12),
    (r01.trans r12).mono (by simp [emitBox2Code]) (by simp [hBbk]) (by simp [hBhp])⟩

/-- Shared `FunTriple` builder for any single-instruction local update `straightStmt [ins]`. -/
theorem funTriple_local1 {w fnId basePC nLocals lo maxAddr maxCallDepth maxAnsWords stepMult dst : Nat} {prog : VMProg}
    {ins : VMInstr} {fsem : FEnv → OracleComp (unifSpec + W) (Option (FEnv × FCost))} {Pre : FEnv → FCost → Prop}
    (hMult : 1 ≤ stepMult) (hdst : dst < nLocals) (hStr : isStraightInstr ins) (hFit : instrFitsW w ins)
    (hRun : ∀ (st : VMState) (env : FEnv) (budget : FCost), FunStateOk w fnId basePC nLocals lo maxAddr maxCallDepth st env → Pre env budget →
      ∃ (v : FVal) (ptr : Nat) (c : FCost), fsem env = pure (some (Function.update env dst v, c)) ∧ costLe c budget ∧ 1 ≤ c.steps ∧
        detSafe1 w maxAddr st ins ∧ detBulk1 st ins = 0 ∧ detHeap1 st ins = 0 ∧ (detStep1 st ins).hp = st.hp ∧
        (detStep1 st ins).mem = Function.update st.mem (st.fp + dst) ptr ∧ ReprFVal w st.mem lo st.hp ptr v) :
    FunTriple (W := W) w prog fnId basePC nLocals lo maxAddr maxCallDepth maxAnsWords stepMult (straightStmt [ins]) fsem Pre :=
  funTriple_straight (by intro i hi; simp at hi; subst hi; exact hStr) (by intro i hi; simp at hi; subst hi; exact hFit) fun st env budget hOk hP _ => by
    obtain ⟨v, ptr, c, hEq, hCle, hSt, hSf, hBk, hHp0, hHpE, hMem, hRepr⟩ := hRun st env budget hOk hP
    have := Nat.mul_le_mul_left stepMult hSt; have := hOk.hDisj
    exact ⟨Function.update env dst v, c, hEq, hCle, by simp; omega, ⟨hSf, trivial⟩, by simp [detRunBulk, hBk], by simp [detRunHeap, hHp0],
      by simp [detRun, hHpE, hOk.hHpMax], by simp only [detRun, hMem]; exact RegionPreserved.update_frame hOk.hDisj (by omega),
      by simp only [detRun, hHpE, hMem]; exact hOk.hFrame.update hdst (by omega) hRepr⟩

/-- Shared `FunTriple` builder for `straightStmt (pre ++ emitBox2Code nLocals dst tag valReg)`. -/
theorem funTriple_box2_of_pre {w fnId basePC nLocals lo maxAddr maxCallDepth maxAnsWords stepMult dst tag valReg : Nat}
    {prog : VMProg} {pre : List VMInstr} {fsem : FEnv → OracleComp (unifSpec + W) (Option (FEnv × FCost))} {Pre : FEnv → FCost → Prop}
    (hw : 64 ≤ w) (hMult : pre.length + 6 ≤ stepMult) (hdst : dst < nLocals) (hVal : valReg < nLocals + 6)
    (hLoc : nLocals + 8 < 2 ^ 32) (hTag : Fits w tag) (hPreSF : ∀ ins ∈ pre, isStraightInstr ins ∧ instrFitsW w ins)
    (hRun : ∀ (st : VMState) (env : FEnv) (budget : FCost), FunStateOk w fnId basePC nLocals lo maxAddr maxCallDepth st env → Pre env budget → st.hp + budget.heap ≤ maxAddr →
      ∃ (v : FVal) (c : FCost), fsem env = pure (some (Function.update env dst v, c)) ∧ costLe c budget ∧ 1 ≤ c.steps ∧ 2 ≤ c.heap ∧
        detRunSafe w maxAddr pre st ∧ detRunBulk pre st = 0 ∧ detRunHeap pre st = 0 ∧ (detRun pre st).hp = st.hp ∧
        RegionPreserved st.fp lo st.hp st.mem (detRun pre st).mem ∧ (∀ i < nLocals, (detRun pre st).reg i = st.reg i) ∧
        (∀ mem' hp', lo ≤ st.hp → st.hp + 2 ≤ hp' → mem' st.hp = tag → mem' (st.hp + 1) = (detRun pre st).reg valReg → ReprFVal w mem' lo hp' st.hp v)) :
    FunTriple (W := W) w prog fnId basePC nLocals lo maxAddr maxCallDepth maxAnsWords stepMult
      (straightStmt (pre ++ emitBox2Code nLocals dst tag valReg)) fsem Pre := by
  have hbSF := emitBox2Code_str_fits (w := w) (nLocals := nLocals) (dst := dst) (tag := tag) (valReg := valReg) hw hdst hVal hLoc hTag
  refine funTriple_straight (fun i hi => (List.mem_append.mp hi).elim (fun h => (hPreSF i h).1) (fun h => (hbSF i h).1))
    (fun i hi => (List.mem_append.mp hi).elim (fun h => (hPreSF i h).2) (fun h => (hbSF i h).2)) fun st env budget hOk hP hHp => ?_
  obtain ⟨v, c, hEq, hCle, hSt, hChp, hPSf, hPBk, hPHp, h1Hp, hReg1, h1Loc, hReprMk⟩ := hRun st env budget hOk hP hHp
  have hHp2 : st.hp + 2 ≤ maxAddr := by have := hCle.2.2.2; omega
  let st1 := detRun pre st
  have h1Fp : st1.fp = st.fp := detRun_fp pre st
  have hb := detRun_emitBox2 (tag := tag) (valReg := valReg) (lo := lo) (st := st1) hdst hVal hTag (by rw [h1Fp]; exact hOk.hDisj) (by rw [h1Hp]; exact hOk.hLoHp) (by rw [h1Hp]; exact hHp2) hOk.hFitMax
  have hReg := hReg1.trans (Nat.le_refl _) (by rw [← h1Fp, ← h1Hp]; exact hb.2.2.2.2.2.2.2.2)
  have hMlt := Nat.mul_le_mul_left stepMult hSt
  refine ⟨Function.update env dst v, c, hEq, hCle, by simp [emitBox2Code]; omega, (detRunSafe_append ..).mpr ⟨hPSf, hb.1⟩,
    by rw [detRunBulk_append, hPBk, hb.2.1]; omega, by rw [detRunHeap_append, hPHp, hb.2.2.1]; omega,
    by rw [detRun_append, hb.2.2.2.1, h1Hp]; exact hHp2, by rw [detRun_append]; exact hReg, ?_⟩
  rw [detRun_append, hb.2.2.2.1, h1Hp]
  exact hOk.hFrame.update_with_heap (by omega) hReg.2
    (fun i hi hne => by have := hb.2.2.2.2.2.2.2.1 i hi hne; rw [VMState.reg, detRun_fp, h1Fp] at this; exact this.trans (h1Loc i hi))
    (by have := hb.2.2.2.2.2.2.1; rw [VMState.reg, detRun_fp, h1Fp, h1Hp] at this; exact this)
    (hReprMk _ _ hOk.hLoHp (by omega) (by rw [← h1Hp]; exact hb.2.2.2.2.1) (by rw [← h1Hp]; exact hb.2.2.2.2.2.1))

/-- Shared `FunTriple` builder for `straightStmt (pre ++ emitBox3Code nLocals dst tag v1Reg v2Reg)`. -/
theorem funTriple_box3_of_pre {w fnId basePC nLocals lo maxAddr maxCallDepth maxAnsWords stepMult dst tag v1Reg v2Reg : Nat}
    {prog : VMProg} {pre : List VMInstr} {fsem : FEnv → OracleComp (unifSpec + W) (Option (FEnv × FCost))} {Pre : FEnv → FCost → Prop}
    (hw : 64 ≤ w) (hMult : pre.length + 7 ≤ stepMult) (hdst : dst < nLocals) (hv1 : v1Reg < nLocals + 6) (hv2 : v2Reg < nLocals + 6)
    (hLoc : nLocals + 8 < 2 ^ 32) (hTag : Fits w tag) (hPreSF : ∀ ins ∈ pre, isStraightInstr ins ∧ instrFitsW w ins)
    (hRun : ∀ (st : VMState) (env : FEnv) (budget : FCost), FunStateOk w fnId basePC nLocals lo maxAddr maxCallDepth st env → Pre env budget → st.hp + budget.heap ≤ maxAddr →
      ∃ (v : FVal) (c : FCost), fsem env = pure (some (Function.update env dst v, c)) ∧ costLe c budget ∧ 1 ≤ c.steps ∧ 3 ≤ c.heap ∧
        detRunSafe w maxAddr pre st ∧ detRunBulk pre st = 0 ∧ detRunHeap pre st = 0 ∧ (detRun pre st).hp = st.hp ∧
        RegionPreserved st.fp lo st.hp st.mem (detRun pre st).mem ∧ (∀ i < nLocals, (detRun pre st).reg i = st.reg i) ∧
        (∀ mem' hp', RegionPreserved st.fp lo st.hp st.mem mem' → lo ≤ st.hp → st.hp + 3 ≤ hp' →
          mem' st.hp = tag → mem' (st.hp + 1) = (detRun pre st).reg v1Reg → mem' (st.hp + 2) = (detRun pre st).reg v2Reg → ReprFVal w mem' lo hp' st.hp v)) :
    FunTriple (W := W) w prog fnId basePC nLocals lo maxAddr maxCallDepth maxAnsWords stepMult
      (straightStmt (pre ++ emitBox3Code nLocals dst tag v1Reg v2Reg)) fsem Pre := by
  have hbSF := emitBox3Code_str_fits (w := w) (nLocals := nLocals) (dst := dst) (tag := tag) (v1Reg := v1Reg) (v2Reg := v2Reg) hw hdst hv1 hv2 hLoc hTag
  refine funTriple_straight (fun i hi => (List.mem_append.mp hi).elim (fun h => (hPreSF i h).1) (fun h => (hbSF i h).1))
    (fun i hi => (List.mem_append.mp hi).elim (fun h => (hPreSF i h).2) (fun h => (hbSF i h).2)) fun st env budget hOk hP hHp => ?_
  obtain ⟨v, c, hEq, hCle, hSt, hChp, hPSf, hPBk, hPHp, h1Hp, hReg1, h1Loc, hReprMk⟩ := hRun st env budget hOk hP hHp
  have hHp3 : st.hp + 3 ≤ maxAddr := by have := hCle.2.2.2; omega
  let st1 := detRun pre st
  have h1Fp : st1.fp = st.fp := detRun_fp pre st
  have hb := detRun_emitBox3 (tag := tag) (v1Reg := v1Reg) (v2Reg := v2Reg) (lo := lo) (st := st1) hdst hv1 hv2 hTag (by rw [h1Fp]; exact hOk.hDisj) (by rw [h1Hp]; exact hOk.hLoHp) (by rw [h1Hp]; exact hHp3) hOk.hFitMax
  have hReg := hReg1.trans (Nat.le_refl _) (by rw [← h1Fp, ← h1Hp]; exact hb.2.2.2.2.2.2.2.2.2)
  have hMlt := Nat.mul_le_mul_left stepMult hSt
  refine ⟨Function.update env dst v, c, hEq, hCle, by simp [emitBox3Code]; omega, (detRunSafe_append ..).mpr ⟨hPSf, hb.1⟩,
    by rw [detRunBulk_append, hPBk, hb.2.1]; omega, by rw [detRunHeap_append, hPHp, hb.2.2.1]; omega,
    by rw [detRun_append, hb.2.2.2.1, h1Hp]; exact hHp3, by rw [detRun_append]; exact hReg, ?_⟩
  rw [detRun_append, hb.2.2.2.1, h1Hp]
  exact hOk.hFrame.update_with_heap (by omega) hReg.2
    (fun i hi hne => by have := hb.2.2.2.2.2.2.2.2.1 i hi hne; rw [VMState.reg, detRun_fp, h1Fp] at this; exact this.trans (h1Loc i hi))
    (by have := hb.2.2.2.2.2.2.2.1; rw [VMState.reg, detRun_fp, h1Fp, h1Hp] at this; exact this)
    (hReprMk _ _ hReg hOk.hLoHp (by omega) (by rw [← h1Hp]; exact hb.2.2.2.2.1) (by rw [← h1Hp]; exact hb.2.2.2.2.2.1) (by rw [← h1Hp]; exact hb.2.2.2.2.2.2.1))

@[expose] def isCoreScalarAtom (w nLocals : Nat) : FStmt → Prop
  | .mov (d : Nat) (s : Nat) | .boolNot (d : Nat) (s : Nat) | .getTag (d : Nat) (s : Nat) | .getPay (d : Nat) (s : Nat)
  | .isNil (d : Nat) (s : Nat) | .head (d : Nat) (s : Nat) | .tail (d : Nat) (s : Nat) => d < nLocals ∧ s < nLocals
  | .constUnit (d : Nat) | .constBool (d : Nat) _ | .mkNil (d : Nat) => d < nLocals
  | .constNat (d : Nat) n => d < nLocals ∧ Fits w n
  | .natOp (d : Nat) _ (a : Nat) (b : Nat) | .mkCons (d : Nat) (a : Nat) (b : Nat) => d < nLocals ∧ a < nLocals ∧ b < nLocals
  | .getField (d : Nat) (s : Nat) idx => d < nLocals ∧ s < nLocals ∧ Fits w idx
  | .mkTag (d : Nat) t (p : Nat) => d < nLocals ∧ p < nLocals ∧ Fits w t
  | _ => False

@[expose] def compileCoreScalarOp (nLocals : Nat) : FStmt → Stmt
  | .mov d s => straightStmt [.mov d s]
  | .constUnit d => straightStmt [.const (nLocals + 6) 1, .alloc (nLocals + 7) (nLocals + 6), .const (nLocals + 6) 0, .store (nLocals + 7) 0 (nLocals + 6), .mov d (nLocals + 7)]
  | .constBool d b => straightStmt ([.const nLocals (if b then 1 else 0)] ++ emitBox2Code nLocals d 1 nLocals)
  | .constNat d n => straightStmt ([.const nLocals n] ++ emitBox2Code nLocals d 2 nLocals)
  | .natOp d op a b =>
      match op.toRAMBinOp? with
      | some rop => straightStmt ([.load nLocals a 1, .load (nLocals + 1) b 1, .bin rop (nLocals + 2) nLocals (nLocals + 1)] ++ emitBox2Code nLocals d 2 (nLocals + 2))
      | none =>
          let pre := straightStmt [.load nLocals a 1, .load (nLocals + 1) b 1]
          match op with
          | .eq => .seq pre (emitCmpBoxBool nLocals d false nLocals (nLocals + 1) true false)
          | .lt => .seq pre (emitCmpBoxBool nLocals d true nLocals (nLocals + 1) true false)
          | _ => .seq pre (emitCmpBoxBool nLocals d true (nLocals + 1) nLocals false true)
  | .boolNot d s => straightStmt ([.load nLocals s 1, .const (nLocals + 1) 1, .bin .sub (nLocals + 2) (nLocals + 1) nLocals] ++ emitBox2Code nLocals d 1 (nLocals + 2))
  | .getField d s idx => straightStmt [.const nLocals idx, .bin .add (nLocals + 1) s nLocals, .load d (nLocals + 1) 2]
  | .mkTag d t p => straightStmt ([.const nLocals t] ++ emitBox3Code nLocals d 5 nLocals p)
  | .getTag d s => straightStmt ([.load nLocals s 1] ++ emitBox2Code nLocals d 2 nLocals)
  | .getPay d s => straightStmt [.load d s 2]
  | .mkNil d => straightStmt [.const d 0]
  | .mkCons d hd tl => straightStmt (emitBox3Code nLocals d 6 hd tl)
  | .isNil d s => .seq (straightStmt [.const nLocals 0]) (emitCmpBoxBool nLocals d false s nLocals true false)
  | .head d s => straightStmt [.load d s 1]
  | .tail d s => straightStmt [.load d s 2]
  | _ => .skip

theorem stmtCodeLen_compileCoreScalarOp (nLocals : Nat) (s : FStmt) : stmtCodeLen (compileCoreScalarOp nLocals s) ≤ 12 := by
  cases s with
  | natOp _ op _ _ => cases op <;> simp [compileCoreScalarOp, emitBox2Code, emitCmpBoxBool, straightStmt, seqList, instrToStmt, stmtCodeLen, FBinOp.toRAMBinOp?]
  | _ => simp [compileCoreScalarOp, emitBox2Code, emitBox3Code, emitCmpBoxBool, straightStmt, seqList, instrToStmt, stmtCodeLen]

private theorem funTriple_core_natOp {w fnId basePC nLocals lo maxAddr maxCallDepth maxAnsWords stepMult d a b : Nat} {prog : VMProg} {op : FBinOp}
    (hw : 64 ≤ w) (hMult : 12 ≤ stepMult) (hLoc : nLocals + 8 < 2 ^ 32) (hd : d < nLocals) (ha : a < nLocals) (hb : b < nLocals)
    (hPCFit : Fits w (basePC + stmtCodeLen (compileCoreScalarOp nLocals (.natOp d op a b)))) :
    FunTriple (W := W) w prog fnId basePC nLocals lo maxAddr maxCallDepth maxAnsWords stepMult
      (compileCoreScalarOp nLocals (.natOp d op a b)) (fun env => pure (evalPureAtom (.natOp d op a b) env)) (PureAtomPre w nLocals (.natOp d op a b)) := by
  have hF32 : ∀ r, r < nLocals + 8 → Fits w r := fun r hr => fits_of_lt_pow32 hw (by omega)
  cases hop : op.toRAMBinOp? with
  | some rop =>
      dsimp only [compileCoreScalarOp]; rw [hop]
      refine funTriple_box2_of_pre hw (by simp; omega) hd (by omega) hLoc (fits_of_lt_pow32 hw (by omega))
        (by intro i hi; simp at hi; rcases hi with rfl | rfl | rfl <;> first | exact ⟨trivial, hF32 _ (by omega), hF32 _ (by omega), fits_of_lt_pow32 hw (by omega)⟩ | exact ⟨trivial, hF32 _ (by omega), hF32 _ (by omega), by omega⟩)
        fun st env budget hOk ⟨_, _, hEv, hCle, hFitEnv⟩ _ => ?_
      dsimp only [evalPureAtom] at hEv; cases hA : env a with
      | nat va => cases hB : env b with
        | nat vb =>
            rw [hA, hB] at hEv; simp only [Option.some.injEq] at hEv; rcases Prod.mk.inj hEv with ⟨rfl, rfl⟩
            have hEval := FBinOp.eval_of_toRAMBinOp? va vb hop
            have hFitR : Fits w (rop.eval va vb) := by have := hFitEnv d hd; simp only [Function.update_self, hEval] at this; exact this
            obtain ⟨_, hAhi, _, hAval, _⟩ := ReprFVal.nat_iff.mp (hA ▸ hOk.hFrame a ha)
            obtain ⟨_, hBhi, _, hBval, _⟩ := ReprFVal.nat_iff.mp (hB ▸ hOk.hFrame b hb)
            have hDisj := hOk.hDisj; have hLoHp := hOk.hLoHp; have hHpM := hOk.hHpMax
            have hM : (detRun [.load nLocals a 1, .load (nLocals + 1) b 1, .bin rop (nLocals + 2) nLocals (nLocals + 1)] st).mem =
                Function.update (Function.update (Function.update st.mem (st.fp + nLocals) va) (st.fp + (nLocals + 1)) vb) (st.fp + (nLocals + 2)) (rop.eval va vb) := by
              simp only [detRun, detStep1, VMState.setReg, VMState.reg, Function.update_self, Function.update_of_ne (show st.fp + b ≠ st.fp + nLocals by omega),
                Function.update_of_ne (show st.mem (st.fp + b) + 1 ≠ st.fp + nLocals by omega), Function.update_of_ne (show st.fp + nLocals ≠ st.fp + (nLocals + 1) by omega), hAval, hBval]
            refine ⟨.nat (rop.eval va vb), _, by simp [evalPureAtom, hA, hB, hEval], hCle, by dsimp; omega, by dsimp; omega, ?_,
              by simp [detRunBulk, detBulk1], by simp [detRunHeap, detHeap1], rfl,
              by rw [hM]; exact ((RegionPreserved.update_frame hDisj (by omega)).trans (Nat.le_refl _) (RegionPreserved.update_frame hDisj (by omega))).trans (Nat.le_refl _) (RegionPreserved.update_frame hDisj (by omega)),
              fun i hi => by rw [VMState.reg, detRun_fp, hM, Function.update_of_ne (by omega), Function.update_of_ne (by omega), Function.update_of_ne (by omega)]; rfl,
              fun _ _ hlo hhi htag hval => .nat hlo hhi htag (by rw [hval, VMState.reg, detRun_fp, hM, Function.update_self]) hFitR⟩
            dsimp only [detRunSafe, detSafe1, detStep1, VMState.setReg, VMState.reg]
            simp only [Function.update_self, Function.update_of_ne (show st.fp + b ≠ st.fp + nLocals by omega), Function.update_of_ne (show st.mem (st.fp + b) + 1 ≠ st.fp + nLocals by omega), Function.update_of_ne (show st.fp + nLocals ≠ st.fp + (nLocals + 1) by omega), hAval, hBval]
            exact ⟨⟨by omega, by omega, by omega⟩, ⟨by omega, by omega, by omega⟩, ⟨by omega, by omega, by omega, hFitR⟩, trivial⟩
        | _ => rw [hA, hB] at hEv; cases hEv
      | _ => rw [hA] at hEv; cases hEv
  | none =>
      have hPreSF : ∀ ins ∈ ([.load nLocals a 1, .load (nLocals + 1) b 1] : List VMInstr), isStraightInstr ins ∧ instrFitsW w ins := fun i hi => by
        simp at hi; rcases hi with rfl | rfl <;> exact ⟨trivial, hF32 _ (by omega), hF32 _ (by omega), fits_of_lt_pow32 hw (by omega)⟩
      have hCmp : ∀ (isLt : Bool) (rA rB : Nat) (bT bE : Bool), rA < nLocals + 6 → rB < nLocals + 6 → (rA = nLocals ∨ rA = nLocals + 1) → (rB = nLocals ∨ rB = nLocals + 1) →
          (∀ va vb, op.eval va vb = .bool (if (if isLt then decide ((if rA = nLocals then va else vb) < (if rB = nLocals then va else vb)) else decide ((if rA = nLocals then va else vb) = (if rB = nLocals then va else vb))) then bT else bE)) → Fits w (basePC + 12) →
          FunTriple (W := W) w prog fnId basePC nLocals lo maxAddr maxCallDepth maxAnsWords stepMult
            (.seq (straightStmt [.load nLocals a 1, .load (nLocals + 1) b 1]) (emitCmpBoxBool nLocals d isLt rA rB bT bE))
            (fun env => pure (evalPureAtom (.natOp d op a b) env)) (PureAtomPre w nLocals (.natOp d op a b)) := by
        intro isLt rA rB bT bE hrA hrB hrAC hrBC hOpEq hPC12
        refine funTriple_of_det (stmtFitsW_seq_iff.mpr ⟨stmtFitsW_straightStmt (fun i hi => (hPreSF i hi).1) (fun i hi => (hPreSF i hi).2), stmtFitsW_emitCmpBoxBool hw hd hrA hrB hLoc (by simp [straightStmt, seqList, instrToStmt, stmtCodeLen]; exact fits_of_le (by omega) hPC12)⟩) fun hCode st env budget hOk ⟨_, _, hEv, hCle, _⟩ hHp => ?_
        dsimp only [evalPureAtom] at hEv; cases hA : env a with
        | nat va => cases hB : env b with
          | nat vb =>
              rw [hA, hB] at hEv; simp only [Option.some.injEq] at hEv; rcases Prod.mk.inj hEv with ⟨rfl, rfl⟩
              obtain ⟨_, hAhi, _, hAval, _⟩ := ReprFVal.nat_iff.mp (hA ▸ hOk.hFrame a ha); obtain ⟨_, hBhi, _, hBval, _⟩ := ReprFVal.nat_iff.mp (hB ▸ hOk.hFrame b hb)
              have hDisj := hOk.hDisj; have hLoHp := hOk.hLoHp; have hHp2 : st.hp + 2 ≤ maxAddr := by have := hCle.2.2.2; dsimp at this; omega
              let pre : List VMInstr := [.load nLocals a 1, .load (nLocals + 1) b 1]
              have hPSf : detRunSafe w maxAddr pre st := by dsimp only [pre, detRunSafe, detSafe1, detStep1, VMState.setReg, VMState.reg]; simp only [Function.update_of_ne (show st.fp + b ≠ st.fp + nLocals by omega)]; exact ⟨⟨by omega, by omega, by omega⟩, ⟨by omega, by omega, by omega⟩, trivial⟩
              have hCPre : CodeAt prog fnId basePC pre := by have := CodeAt_seq_left hCode; rwa [compileStmt_straightStmt basePC pre (fun i hi => (hPreSF i hi).1)] at this
              obtain ⟨hFn1, hPC1, r01⟩ := DetReach.of_detRun (W := W) pre st hOk.hFn (by rw [hOk.hPC]; exact hCPre) hPSf hOk.hCS
              let st1 := detRun pre st
              have h1M : st1.mem = Function.update (Function.update st.mem (st.fp + nLocals) va) (st.fp + (nLocals + 1)) vb := by
                simp only [st1, pre, detRun, detStep1, VMState.setReg, VMState.reg, Function.update_of_ne (show st.fp + b ≠ st.fp + nLocals by omega), Function.update_of_ne (show st.mem (st.fp + b) + 1 ≠ st.fp + nLocals by omega), hAval, hBval]
              have h1A : st1.reg rA = if rA = nLocals then va else vb := by
                rcases hrAC with hEq | hEq <;> rw [hEq]
                · simp [st1, VMState.reg, detRun_fp, h1M]
                · simp [st1, VMState.reg, detRun_fp, h1M]
              have h1B : st1.reg rB = if rB = nLocals then va else vb := by
                rcases hrBC with hEq | hEq <;> rw [hEq]
                · simp [st1, VMState.reg, detRun_fp, h1M]
                · simp [st1, VMState.reg, detRun_fp, h1M]
              obtain ⟨st2, hFn2, hPC2, hFP2, hHp2', hRepr2, hOther2, hReg12, r12⟩ := detReach_cmpBoxBool (W := W) (w := w) (maxAddr := maxAddr) (maxCallDepth := maxCallDepth) (maxAnsWords := maxAnsWords) (pc0 := basePC + 2) (st := st1) hd hrA hrB hFn1 (by dsimp [st1, pre]; rw [hPC1, hOk.hPC]; rfl) hDisj hLoHp hHp2 hOk.hFitMax hOk.hCS (by simpa [straightStmt, seqList, instrToStmt, stmtCodeLen] using CodeAt_seq_right hCode)
              have h1Hp : st1.hp = st.hp := rfl
              have hReg1 : RegionPreserved st.fp lo st.hp st.mem st1.mem := by rw [h1M]; exact (RegionPreserved.update_frame hDisj (by omega)).trans (Nat.le_refl _) (RegionPreserved.update_frame hDisj (by omega))
              have hReg := hReg1.trans (Nat.le_refl _) hReg12
              refine ⟨st2, Function.update env d (op.eval va vb), _, by simp [evalPureAtom, hA, hB], hCle, hFn2, by simp [straightStmt, seqList, instrToStmt, stmtCodeLen, stmtCodeLen_emitCmpBoxBool]; omega, by rw [hHp2', h1Hp]; exact hHp2, hReg, ?_, (r01.trans r12).mono (by dsimp [pre]; omega) (by simp [pre, detRunBulk, detBulk1]) (by simp [pre, detRunHeap, detHeap1])⟩
              rw [hFP2, detRun_fp, hHp2', h1Hp]; rw [VMState.reg, hFP2, detRun_fp, hHp2', h1Hp, h1A, h1B, ← hOpEq va vb] at hRepr2
              exact hOk.hFrame.update_with_heap (by omega) hReg.2 (fun i hi hne => by have := hOther2 i hi hne; rw [VMState.reg, hFP2, detRun_fp] at this; rw [this, VMState.reg, detRun_fp, h1M, Function.update_of_ne (by omega), Function.update_of_ne (by omega)]) rfl hRepr2
          | _ => rw [hA, hB] at hEv; cases hEv
        | _ => rw [hA] at hEv; cases hEv
      cases op with
      | eq => exact hCmp false nLocals (nLocals + 1) true false (by omega) (by omega) (Or.inl rfl) (Or.inr rfl) (fun _ _ => by simp [FBinOp.eval]) (by simpa [compileCoreScalarOp, FBinOp.toRAMBinOp?, straightStmt, seqList, instrToStmt, stmtCodeLen, stmtCodeLen_emitCmpBoxBool] using hPCFit)
      | lt => exact hCmp true nLocals (nLocals + 1) true false (by omega) (by omega) (Or.inl rfl) (Or.inr rfl) (fun _ _ => by simp [FBinOp.eval]) (by simpa [compileCoreScalarOp, FBinOp.toRAMBinOp?, straightStmt, seqList, instrToStmt, stmtCodeLen, stmtCodeLen_emitCmpBoxBool] using hPCFit)
      | le => exact hCmp true (nLocals + 1) nLocals false true (by omega) (by omega) (Or.inr rfl) (Or.inl rfl) (fun va vb => by simp only [FBinOp.eval, show ¬ (nLocals + 1 = nLocals) by omega, ↓reduceIte, show (va ≤ vb) ↔ ¬ (vb < va) by omega, decide_not]; congr 1; cases decide (vb < va) <;> rfl) (by simpa [compileCoreScalarOp, FBinOp.toRAMBinOp?, straightStmt, seqList, instrToStmt, stmtCodeLen, stmtCodeLen_emitCmpBoxBool] using hPCFit)
      | _ => simp [FBinOp.toRAMBinOp?] at hop

theorem funTriple_coreScalarOp {w fnId basePC nLocals lo maxAddr maxCallDepth maxAnsWords stepMult : Nat} {prog : VMProg} {s : FStmt}
    (hw : 64 ≤ w) (hMult : 12 ≤ stepMult) (hLoc : nLocals + 8 < 2 ^ 32) (hAtom : isCoreScalarAtom w nLocals s)
    (hPCFit : Fits w (basePC + stmtCodeLen (compileCoreScalarOp nLocals s))) :
    FunTriple (W := W) w prog fnId basePC nLocals lo maxAddr maxCallDepth maxAnsWords stepMult
      (compileCoreScalarOp nLocals s) (fun env => pure (evalPureAtom s env)) (PureAtomPre w nLocals s) := by
  have hF32 : ∀ r, r < nLocals + 8 → Fits w r := fun r hr => fits_of_lt_pow32 hw (by omega)
  cases s with
  | mov d src =>
      obtain ⟨hd, hs⟩ := hAtom
      refine funTriple_local1 (by omega) hd trivial ⟨hF32 d (by omega), hF32 src (by omega)⟩ fun st env budget hOk ⟨_, _, hEv, hCle, _⟩ => ?_
      simp only [evalPureAtom, Option.some.injEq] at hEv; rcases Prod.mk.inj hEv with ⟨rfl, rfl⟩; have := hOk.hDisj; have := hOk.hLoHp; have := hOk.hHpMax
      exact ⟨env src, st.reg src, _, by simp [evalPureAtom], hCle, by dsimp; omega, ⟨by omega, by omega⟩, rfl, rfl, rfl, rfl, hOk.hFrame src hs⟩
  | constUnit d =>
      dsimp only [isCoreScalarAtom] at hAtom
      refine funTriple_straight (by intro i hi; simp at hi; rcases hi with rfl | rfl | rfl | rfl | rfl <;> trivial)
        (by intro i hi; simp at hi; rcases hi with rfl | rfl | rfl | rfl | rfl
            · exact ⟨hF32 (nLocals + 6) (by omega), fits_of_lt_pow32 hw (by omega)⟩
            · exact ⟨hF32 (nLocals + 7) (by omega), hF32 (nLocals + 6) (by omega)⟩
            · exact ⟨hF32 (nLocals + 6) (by omega), fits_of_lt_pow32 hw (by omega)⟩
            · exact ⟨hF32 (nLocals + 7) (by omega), fits_of_lt_pow32 hw (by omega), hF32 (nLocals + 6) (by omega)⟩
            · exact ⟨hF32 d (by omega), hF32 (nLocals + 7) (by omega)⟩) fun st env budget hOk ⟨_, _, hEv, hCle, _⟩ hHp => ?_
      simp only [evalPureAtom, Option.some.injEq] at hEv; rcases Prod.mk.inj hEv with ⟨rfl, rfl⟩
      have hDisj := hOk.hDisj; have hLoHp := hOk.hLoHp; have hHp1 : st.hp + 1 ≤ maxAddr := by have := hCle.2.2.2; dsimp at this; omega
      let code : List VMInstr := [.const (nLocals + 6) 1, .alloc (nLocals + 7) (nLocals + 6), .const (nLocals + 6) 0, .store (nLocals + 7) 0 (nLocals + 6), .mov d (nLocals + 7)]
      have hM : (detRun code st).mem =
          Function.update (Function.update (Function.update (Function.update (Function.update st.mem (st.fp + (nLocals + 6)) 1) (st.fp + (nLocals + 7)) st.hp) (st.fp + (nLocals + 6)) 0) st.hp 0) (st.fp + d) st.hp := by
        simp only [code, detRun, detStep1, VMState.setReg, VMState.writeMem, VMState.reg, Nat.add_zero, Function.update_self, Function.update_of_ne (show st.fp + (nLocals + 7) ≠ st.fp + (nLocals + 6) by omega), Function.update_of_ne (show st.fp + (nLocals + 7) ≠ st.hp by omega)]
      have hReg : RegionPreserved st.fp lo st.hp st.mem (detRun code st).mem := by rw [hM]; exact ((((RegionPreserved.update_frame hDisj (by omega)).trans (Nat.le_refl _) (RegionPreserved.update_frame hDisj (by omega))).trans (Nat.le_refl _) (RegionPreserved.update_frame hDisj (by omega))).trans (Nat.le_refl _) (RegionPreserved.update_above_hp (by omega) hLoHp (Nat.le_refl _))).trans (Nat.le_refl _) (RegionPreserved.update_frame hDisj (by omega))
      have hHpEq : (detRun code st).hp = st.hp + 1 := by simp [code, detRun, detStep1, VMState.reg, VMState.setReg, VMState.writeMem]
      refine ⟨Function.update env d .unit, { steps := 1, heap := 1 }, by simp [evalPureAtom], hCle, by dsimp; omega, ?_, by simp [detRunBulk, detBulk1], by simp [detRunHeap, detHeap1, detStep1, VMState.reg, VMState.setReg], by rw [hHpEq]; exact hHp1, hReg, ?_⟩
      · dsimp only [detRunSafe, detSafe1, detStep1, VMState.setReg, VMState.writeMem, VMState.reg]; simp only [Nat.add_zero, Function.update_self, Function.update_of_ne (show st.fp + (nLocals + 7) ≠ st.fp + (nLocals + 6) by omega)]
        exact ⟨⟨fits_of_le (by omega) hOk.hFitMax, by omega⟩, ⟨by omega, by omega, by omega⟩, ⟨fits_of_le (by omega) hOk.hFitMax, by omega⟩, ⟨by omega, by omega, by omega⟩, ⟨by omega, by omega⟩, trivial⟩
      · exact hOk.hFrame.update_with_heap (by rw [hHpEq]; omega) hReg.2 (fun i hi hne => by rw [hM, Function.update_of_ne (by omega), Function.update_of_ne (by omega), Function.update_of_ne (by omega), Function.update_of_ne (by omega), Function.update_of_ne (by omega)])
          (by rw [hM, Function.update_self]) (.unit hLoHp (by rw [hHpEq]) (by rw [hM, Function.update_of_ne (by omega), Function.update_self]))
  | constBool d b =>
      refine funTriple_box2_of_pre hw (by simp; omega) hAtom (by omega) hLoc (fits_of_lt_pow32 hw (by omega))
        (by intro i hi; simp at hi; subst hi; exact ⟨trivial, hF32 nLocals (by omega), fits_of_lt_pow32 hw (by cases b <;> simp)⟩) fun st env budget hOk ⟨_, _, hEv, hCle, _⟩ _ => ?_
      simp only [evalPureAtom, Option.some.injEq] at hEv; rcases Prod.mk.inj hEv with ⟨rfl, rfl⟩; have := hOk.hDisj; have := hOk.hLoHp; have := hOk.hHpMax
      exact ⟨.bool b, _, by simp [evalPureAtom], hCle, by dsimp; omega, by dsimp; omega, ⟨⟨fits_of_le (by cases b <;> (dsimp; omega)) hOk.hFitMax, by omega⟩, trivial⟩, rfl, rfl, rfl,
        RegionPreserved.update_frame hOk.hDisj (by omega), fun i hi => by simp [detRun, detStep1, VMState.reg, VMState.setReg, Function.update_of_ne (show st.fp + i ≠ st.fp + nLocals by omega)],
        fun _ _ hlo hhi htag hval => .bool hlo hhi htag (by rw [hval]; simp [detRun, detStep1, VMState.reg, VMState.setReg])⟩
  | constNat d n =>
      obtain ⟨hd, hFitN⟩ := hAtom
      refine funTriple_box2_of_pre hw (by simp; omega) hd (by omega) hLoc (fits_of_lt_pow32 hw (by omega))
        (by intro i hi; simp at hi; subst hi; exact ⟨trivial, hF32 nLocals (by omega), hFitN⟩) fun st env budget hOk ⟨_, _, hEv, hCle, _⟩ _ => ?_
      simp only [evalPureAtom, Option.some.injEq] at hEv; rcases Prod.mk.inj hEv with ⟨rfl, rfl⟩; have := hOk.hDisj; have := hOk.hLoHp; have := hOk.hHpMax
      exact ⟨.nat n, _, by simp [evalPureAtom], hCle, by dsimp; omega, by dsimp; omega, ⟨⟨hFitN, by omega⟩, trivial⟩, rfl, rfl, rfl,
        RegionPreserved.update_frame hOk.hDisj (by omega), fun i hi => by simp [detRun, detStep1, VMState.reg, VMState.setReg, Function.update_of_ne (show st.fp + i ≠ st.fp + nLocals by omega)],
        fun _ _ hlo hhi htag hval => .nat hlo hhi htag (by rw [hval]; simp [detRun, detStep1, VMState.reg, VMState.setReg]) hFitN⟩
  | natOp d op a b => obtain ⟨hd, ha, hb⟩ := hAtom; exact funTriple_core_natOp hw hMult hLoc hd ha hb hPCFit
  | boolNot d src =>
      obtain ⟨hd, hs⟩ := hAtom
      refine funTriple_box2_of_pre hw (by simp; omega) hd (by omega) hLoc (fits_of_lt_pow32 hw (by omega))
        (by intro i hi; simp at hi; rcases hi with rfl | rfl | rfl
            · exact ⟨trivial, hF32 nLocals (by omega), hF32 src (by omega), fits_of_lt_pow32 hw (by omega)⟩
            · exact ⟨trivial, hF32 (nLocals + 1) (by omega), fits_of_lt_pow32 hw (by omega)⟩
            · exact ⟨trivial, hF32 (nLocals + 2) (by omega), hF32 (nLocals + 1) (by omega), by omega⟩)
        fun st env budget hOk ⟨_, _, hEv, hCle, _⟩ _ => ?_
      dsimp only [evalPureAtom] at hEv; cases hS : env src with
      | bool b =>
          rw [hS] at hEv; simp only [Option.some.injEq] at hEv; rcases Prod.mk.inj hEv with ⟨rfl, rfl⟩
          obtain ⟨_, hBhi, _, hBval⟩ := ReprFVal.bool_iff.mp (hS ▸ hOk.hFrame src hs); have hDisj := hOk.hDisj; have hLoHp := hOk.hLoHp; have hHpM := hOk.hHpMax
          have hM : (detRun [.load nLocals src 1, .const (nLocals + 1) 1, .bin .sub (nLocals + 2) (nLocals + 1) nLocals] st).mem =
              Function.update (Function.update (Function.update st.mem (st.fp + nLocals) (if b then 1 else 0)) (st.fp + (nLocals + 1)) 1) (st.fp + (nLocals + 2)) (if !b then 1 else 0) := by
            simp only [detRun, detStep1, VMState.setReg, VMState.reg, RAMBinOp.eval, Function.update_self, Function.update_of_ne (show st.fp + nLocals ≠ st.fp + (nLocals + 1) by omega), hBval]; congr 1; cases b <;> rfl
          refine ⟨.bool !b, _, by simp [evalPureAtom, hS], hCle, by dsimp; omega, by dsimp; omega, ?_, by simp [detRunBulk, detBulk1], by simp [detRunHeap, detHeap1], rfl,
            by rw [hM]; exact ((RegionPreserved.update_frame hDisj (by omega)).trans (Nat.le_refl _) (RegionPreserved.update_frame hDisj (by omega))).trans (Nat.le_refl _) (RegionPreserved.update_frame hDisj (by omega)),
            fun i hi => by rw [VMState.reg, detRun_fp, hM, Function.update_of_ne (by omega), Function.update_of_ne (by omega), Function.update_of_ne (by omega)]; rfl,
            fun _ _ hlo hhi htag hval => .bool hlo hhi htag (by rw [hval, VMState.reg, detRun_fp, hM, Function.update_self])⟩
          dsimp only [detRunSafe, detSafe1, detStep1, VMState.setReg, VMState.reg, RAMBinOp.eval]
          simp only [Function.update_self, Function.update_of_ne (show st.fp + nLocals ≠ st.fp + (nLocals + 1) by omega), hBval]
          exact ⟨⟨by omega, by omega, by omega⟩, ⟨fits_of_le (by omega) hOk.hFitMax, by omega⟩, ⟨by omega, by omega, by omega, fits_of_le (by cases b <;> (dsimp; omega)) hOk.hFitMax⟩, trivial⟩
      | _ => rw [hS] at hEv; cases hEv
  | getField d src idx =>
      obtain ⟨hd, hs, hFitI⟩ := hAtom
      refine funTriple_straight (by intro i hi; simp at hi; rcases hi with rfl | rfl | rfl <;> trivial)
        (by intro i hi; simp at hi; rcases hi with rfl | rfl | rfl
            · exact ⟨hF32 nLocals (by omega), hFitI⟩
            · exact ⟨hF32 (nLocals + 1) (by omega), hF32 src (by omega), by omega⟩
            · exact ⟨hF32 d (by omega), hF32 (nLocals + 1) (by omega), fits_of_lt_pow32 hw (by omega)⟩) fun st env budget hOk ⟨_, _, hEv, hCle, _⟩ _ => ?_
      dsimp only [evalPureAtom] at hEv; cases hS : env src with
      | tuple vs =>
          rw [hS] at hEv; dsimp only at hEv; cases hIdx : vs[idx]? with
          | none => rw [hIdx] at hEv; cases hEv
          | some v =>
              rw [hIdx] at hEv; simp only [Option.map_some, Option.some.injEq] at hEv; rcases Prod.mk.inj hEv with ⟨rfl, rfl⟩
              have hlt : idx < vs.length := by by_contra hge; rw [List.getElem?_eq_none (Nat.le_of_not_lt hge)] at hIdx; cases hIdx
              have hvEq : vs[idx] = v := Option.some.inj (by rw [← List.getElem?_eq_getElem hlt]; exact hIdx)
              obtain ⟨hTlo, hThi, _, _, _, hElems⟩ := ReprFVal.tuple_iff.mp (hS ▸ hOk.hFrame src hs); have hDisj := hOk.hDisj; have hLoHp := hOk.hLoHp; have hHpM := hOk.hHpMax
              let code : List VMInstr := [.const nLocals idx, .bin .add (nLocals + 1) src nLocals, .load d (nLocals + 1) 2]
              have hM : (detRun code st).mem =
                  Function.update (Function.update (Function.update st.mem (st.fp + nLocals) idx) (st.fp + (nLocals + 1)) (st.reg src + idx)) (st.fp + d) (st.mem (st.reg src + 2 + idx)) := by
                simp only [code, detRun, detStep1, VMState.setReg, VMState.reg, RAMBinOp.eval, Function.update_self, Function.update_of_ne (show st.fp + src ≠ st.fp + nLocals by omega),
                  show st.mem (st.fp + src) + idx + 2 = st.mem (st.fp + src) + 2 + idx by omega,
                  Function.update_of_ne (show st.mem (st.fp + src) + 2 + idx ≠ st.fp + (nLocals + 1) by omega),
                  Function.update_of_ne (show st.mem (st.fp + src) + 2 + idx ≠ st.fp + nLocals by omega)]
              have hReg : RegionPreserved st.fp lo st.hp st.mem (detRun code st).mem := by rw [hM]; exact ((RegionPreserved.update_frame hDisj (by omega)).trans (Nat.le_refl _) (RegionPreserved.update_frame hDisj (by omega))).trans (Nat.le_refl _) (RegionPreserved.update_frame hDisj (by omega))
              refine ⟨Function.update env d v, { steps := 1 }, by simp [evalPureAtom, hS, hIdx], hCle, by dsimp; omega, ?_, by simp [detRunBulk, detBulk1], by simp [detRunHeap, detHeap1], hHpM, hReg,
                hOk.hFrame.update_with_heap (Nat.le_refl _) hReg.2 (fun i hi hne => by rw [hM, Function.update_of_ne (by omega), Function.update_of_ne (by omega), Function.update_of_ne (by omega)]) (by rw [hM, Function.update_self]; rfl) ((hvEq ▸ hElems idx hlt).agree hReg.2 (Nat.le_refl _))⟩
              dsimp only [detRunSafe, detSafe1, detStep1, VMState.setReg, VMState.reg, RAMBinOp.eval]; simp only [Function.update_self, Function.update_of_ne (show st.fp + src ≠ st.fp + nLocals by omega)]
              exact ⟨⟨hFitI, by omega⟩, ⟨by omega, by omega, by omega, fits_of_le (by omega) hOk.hFitMax⟩, ⟨by omega, by omega, by omega⟩, trivial⟩
      | _ => rw [hS] at hEv; cases hEv
  | mkTag d t p =>
      obtain ⟨hd, hp, hFitT⟩ := hAtom
      refine funTriple_box3_of_pre hw (by simp; omega) hd (by omega) (by omega) hLoc (fits_of_lt_pow32 hw (by omega))
        (by intro i hi; simp at hi; subst hi; exact ⟨trivial, hF32 nLocals (by omega), hFitT⟩) fun st env budget hOk ⟨_, _, hEv, hCle, _⟩ _ => ?_
      simp only [evalPureAtom, Option.some.injEq] at hEv; rcases Prod.mk.inj hEv with ⟨rfl, rfl⟩; have := hOk.hDisj; have := hOk.hLoHp; have := hOk.hHpMax
      exact ⟨.tagged t (env p), _, by simp [evalPureAtom], hCle, by dsimp; omega, by dsimp; omega, ⟨⟨hFitT, by omega⟩, trivial⟩, rfl, rfl, rfl,
        RegionPreserved.update_frame hOk.hDisj (by omega), fun i hi => by simp [detRun, detStep1, VMState.reg, VMState.setReg, Function.update_of_ne (show st.fp + i ≠ st.fp + nLocals by omega)],
        fun _ _ hReg hlo hhi htag hv1 hv2 => .tagged hlo hhi htag (by rw [hv1]; simp [detRun, detStep1, VMState.reg, VMState.setReg]) hFitT
          (by rw [hv2]; simp only [detRun, detStep1, VMState.reg, VMState.setReg, Function.update_of_ne (show st.fp + p ≠ st.fp + nLocals by omega)]; exact (hOk.hFrame p hp).agree hReg.2 (by omega))⟩
  | getTag d src =>
      obtain ⟨hd, hs⟩ := hAtom
      refine funTriple_box2_of_pre hw (by simp; omega) hd (by omega) hLoc (fits_of_lt_pow32 hw (by omega))
        (by intro i hi; simp at hi; subst hi; exact ⟨trivial, hF32 nLocals (by omega), hF32 src (by omega), fits_of_lt_pow32 hw (by omega)⟩) fun st env budget hOk ⟨_, _, hEv, hCle, _⟩ _ => ?_
      dsimp only [evalPureAtom] at hEv; cases hS : env src with
      | tagged t v =>
          rw [hS] at hEv; simp only [Option.some.injEq] at hEv; rcases Prod.mk.inj hEv with ⟨rfl, rfl⟩
          obtain ⟨_, hThi, _, hTval, hFitT, _⟩ := ReprFVal.tagged_iff.mp (hS ▸ hOk.hFrame src hs); have := hOk.hDisj; have := hOk.hLoHp; have := hOk.hHpMax
          exact ⟨.nat t, _, by simp [evalPureAtom, hS], hCle, by dsimp; omega, by dsimp; omega, ⟨⟨by omega, by omega, by dsimp only [VMState.reg]; omega⟩, trivial⟩, rfl, rfl, rfl,
            RegionPreserved.update_frame hOk.hDisj (by omega), fun i hi => by simp [detRun, detStep1, VMState.reg, VMState.setReg, Function.update_of_ne (show st.fp + i ≠ st.fp + nLocals by omega)],
            fun _ _ hlo hhi htag hval => .nat hlo hhi htag (by rw [hval]; simp [detRun, detStep1, VMState.reg, VMState.setReg, hTval]) hFitT⟩
      | _ => rw [hS] at hEv; cases hEv
  | getPay d src =>
      obtain ⟨hd, hs⟩ := hAtom
      refine funTriple_local1 (by omega) hd trivial ⟨hF32 d (by omega), hF32 src (by omega), fits_of_lt_pow32 hw (by omega)⟩ fun st env budget hOk ⟨_, _, hEv, hCle, _⟩ => ?_
      dsimp only [evalPureAtom] at hEv; cases hS : env src with
      | tagged t v =>
          rw [hS] at hEv; simp only [Option.some.injEq] at hEv; rcases Prod.mk.inj hEv with ⟨rfl, rfl⟩
          obtain ⟨_, hThi, _, _, _, hPay⟩ := ReprFVal.tagged_iff.mp (hS ▸ hOk.hFrame src hs); have := hOk.hDisj; have := hOk.hLoHp; have := hOk.hHpMax
          exact ⟨v, st.mem (st.reg src + 2), _, by simp [evalPureAtom, hS], hCle, by dsimp; omega, ⟨by omega, by omega, by dsimp only [VMState.reg]; omega⟩, rfl, rfl, rfl, rfl, hPay⟩
      | _ => rw [hS] at hEv; cases hEv
  | mkNil d =>
      dsimp only [isCoreScalarAtom] at hAtom
      refine funTriple_local1 (by omega) hAtom trivial ⟨hF32 d (by omega), fits_of_lt_pow32 hw (by omega)⟩ fun st env budget hOk ⟨_, _, hEv, hCle, _⟩ => ?_
      simp only [evalPureAtom, Option.some.injEq] at hEv; rcases Prod.mk.inj hEv with ⟨rfl, rfl⟩; have := hOk.hDisj; have := hOk.hLoHp; have := hOk.hHpMax
      exact ⟨.list [], 0, _, by simp [evalPureAtom], hCle, by dsimp; omega, ⟨fits_of_le (by omega) hOk.hFitMax, by omega⟩, rfl, rfl, rfl, rfl, .nil⟩
  | mkCons d hdR tlR =>
      obtain ⟨hd, hhd, htl⟩ := hAtom
      refine funTriple_box3_of_pre (pre := []) hw (by simp; omega) hd (by omega) (by omega) hLoc (fits_of_lt_pow32 hw (by omega))
        (by intro _ hm; cases hm) fun st env budget hOk ⟨_, _, hEv, hCle, _⟩ _ => ?_
      dsimp only [evalPureAtom] at hEv; cases hT : env tlR with
      | list xs =>
          rw [hT] at hEv; simp only [Option.some.injEq] at hEv; rcases Prod.mk.inj hEv with ⟨rfl, rfl⟩
          exact ⟨.list (env hdR :: xs), _, by simp [evalPureAtom, hT], hCle, by dsimp; omega, by dsimp; omega, trivial, rfl, rfl, rfl,
            RegionPreserved.refl _ _ _ _, fun _ _ => rfl,
            fun _ _ hReg hlo hhi htag hv1 hv2 => .cons hlo hhi htag (by rw [hv1]; exact (hOk.hFrame hdR hhd).agree hReg.2 (by omega)) (by rw [hv2]; exact (hT ▸ hOk.hFrame tlR htl).agree hReg.2 (by omega))⟩
      | _ => rw [hT] at hEv; cases hEv
  | isNil d src =>
      obtain ⟨hd, hs⟩ := hAtom
      have hFits : StmtFitsW w basePC (compileCoreScalarOp nLocals (.isNil d src)) := stmtFitsW_seq_iff.mpr
        ⟨stmtFitsW_straightStmt (by intro i hi; simp at hi; subst hi; trivial) (by intro i hi; simp at hi; subst hi; exact ⟨hF32 nLocals (by omega), fits_of_lt_pow32 hw (by omega)⟩),
         stmtFitsW_emitCmpBoxBool hw hd (by omega) (by omega) hLoc (by simp [compileCoreScalarOp, straightStmt, seqList, instrToStmt, stmtCodeLen, stmtCodeLen_emitCmpBoxBool] at hPCFit ⊢; exact fits_of_le (by omega) hPCFit)⟩
      refine funTriple_of_det hFits fun hCode st env budget hOk ⟨_, _, hEv, hCle, _⟩ hHp => ?_
      dsimp only [evalPureAtom] at hEv; cases hS : env src with
      | list xs =>
          rw [hS] at hEv; simp only [Option.some.injEq] at hEv; rcases Prod.mk.inj hEv with ⟨rfl, rfl⟩
          have hDisj := hOk.hDisj; have hLoHp := hOk.hLoHp; have hHp2 : st.hp + 2 ≤ maxAddr := by have := hCle.2.2.2; dsimp at this; omega
          have hC0 : fetchInstr prog fnId basePC = some (.const nLocals 0) := by have := CodeAt_seq_left hCode; simp [straightStmt, seqList, instrToStmt, compileStmt] at this; exact this.singleton
          have r0 := DetReach.step_one (W := W) (w := w) (maxAddr := maxAddr) (maxCallDepth := maxCallDepth) (maxAnsWords := maxAnsWords) (ins := .const nLocals 0) (by rw [hOk.hFn, hOk.hPC]; exact hC0) ⟨fits_of_le (by omega) hOk.hFitMax, by omega⟩ hOk.hCS
          let st1 := detStep1 st (.const nLocals 0)
          obtain ⟨st2, hFn2, hPC2, hFP2, hHp2', hRepr2, hOther2, hReg12, r12⟩ := detReach_cmpBoxBool (W := W) (w := w) (maxAddr := maxAddr) (maxCallDepth := maxCallDepth) (maxAnsWords := maxAnsWords) (pc0 := basePC + 1) (a := src) (b := nLocals) (st := st1) hd (by omega) (by omega) hOk.hFn (by dsimp [st1, detStep1]; rw [hOk.hPC]) hDisj hLoHp hHp2 hOk.hFitMax hOk.hCS (by simpa [straightStmt, seqList, instrToStmt, stmtCodeLen] using CodeAt_seq_right hCode)
          have hReg := (RegionPreserved.update_frame hDisj (by omega)).trans (Nat.le_refl _) hReg12
          have hEqBool : (if decide (st1.reg src = st1.reg nLocals) then true else false) = xs.isEmpty := by
            have h1s : st1.reg src = st.reg src := by simp [st1, detStep1, VMState.reg, VMState.setReg, Function.update_of_ne (show st.fp + src ≠ st.fp + nLocals by omega)]
            have h1z : st1.reg nLocals = 0 := by simp [st1, detStep1, VMState.reg, VMState.setReg]
            rw [h1s, h1z]; have hZero := (hOk.hFrame src hs).ptr_eq_zero_iff (by omega); rw [hS] at hZero
            dsimp only [VMState.reg]; cases xs <;> simp [hZero]
          have h1Fp : st1.fp = st.fp := rfl; have h1Hp : st1.hp = st.hp := rfl
          refine ⟨st2, Function.update env d (.bool xs.isEmpty), _, by simp [evalPureAtom, hS], hCle, hFn2, by simp [compileCoreScalarOp, straightStmt, seqList, instrToStmt, stmtCodeLen, stmtCodeLen_emitCmpBoxBool]; omega, by rw [hHp2', h1Hp]; exact hHp2, hReg, ?_, (r0.trans r12).mono (by dsimp; omega) (by dsimp [detBulk1]; omega) (by dsimp [detHeap1]; omega)⟩
          simp only [Bool.false_eq_true, ↓reduceIte, hEqBool] at hRepr2
          rw [VMState.reg, hFP2, h1Fp, hHp2', h1Hp] at hRepr2; rw [hFP2, h1Fp, hHp2', h1Hp]
          exact hOk.hFrame.update_with_heap (by omega) hReg.2 (fun i hi hne => by have := hOther2 i hi hne; rw [VMState.reg, hFP2, h1Fp] at this; rw [this]; simp [st1, detStep1, VMState.reg, VMState.setReg, Function.update_of_ne (show st.fp + i ≠ st.fp + nLocals by omega)]) rfl hRepr2
      | _ => rw [hS] at hEv; cases hEv
  | head d src =>
      obtain ⟨hd, hs⟩ := hAtom
      refine funTriple_local1 (by omega) hd trivial ⟨hF32 d (by omega), hF32 src (by omega), fits_of_lt_pow32 hw (by omega)⟩ fun st env budget hOk ⟨_, _, hEv, hCle, _⟩ => ?_
      dsimp only [evalPureAtom] at hEv; cases hS : env src with
      | list xs => cases xs with | nil => rw [hS] at hEv; cases hEv | cons x tl =>
        rw [hS] at hEv; simp only [Option.some.injEq] at hEv; rcases Prod.mk.inj hEv with ⟨rfl, rfl⟩
        obtain ⟨_, hThi, _, hHd, _⟩ := ReprFVal.cons_iff.mp (hS ▸ hOk.hFrame src hs); have := hOk.hDisj; have := hOk.hLoHp; have := hOk.hHpMax
        exact ⟨x, st.mem (st.reg src + 1), _, by simp [evalPureAtom, hS], hCle, by dsimp; omega, ⟨by omega, by omega, by dsimp only [VMState.reg]; omega⟩, rfl, rfl, rfl, rfl, hHd⟩
      | _ => rw [hS] at hEv; cases hEv
  | tail d src =>
      obtain ⟨hd, hs⟩ := hAtom
      refine funTriple_local1 (by omega) hd trivial ⟨hF32 d (by omega), hF32 src (by omega), fits_of_lt_pow32 hw (by omega)⟩ fun st env budget hOk ⟨_, _, hEv, hCle, _⟩ => ?_
      dsimp only [evalPureAtom] at hEv; cases hS : env src with
      | list xs => cases xs with | nil => rw [hS] at hEv; cases hEv | cons x tl =>
        rw [hS] at hEv; simp only [Option.some.injEq] at hEv; rcases Prod.mk.inj hEv with ⟨rfl, rfl⟩
        obtain ⟨_, hThi, _, _, hTl⟩ := ReprFVal.cons_iff.mp (hS ▸ hOk.hFrame src hs); have := hOk.hDisj; have := hOk.hLoHp; have := hOk.hHpMax
        exact ⟨.list tl, st.mem (st.reg src + 2), _, by simp [evalPureAtom, hS], hCle, by dsimp; omega, ⟨by omega, by omega, by dsimp only [VMState.reg]; omega⟩, rfl, rfl, rfl, rfl, hTl⟩
      | _ => rw [hS] at hEv; cases hEv
  | _ => exact False.elim hAtom

end WithOracle

end Computational.Proofs.WordRAMVM.FunVM.CompileOps
