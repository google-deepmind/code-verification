/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import ProofLib.X86.V4.L1StateRel
public import ProofLib.X86.V4.RulesFlagsCtrl
public import ProofLib.X86.V4.RulesMem
public import ProofLib.X86.Logic.SepProp
public import ProofLib.X86.SymExec.StepShapes

import ProofLib.Core.V4.Core.Eval
import ProofLib.Core.V4.WP.Algebra
import ProofLib.Core.WorldCore
import ProofLib.X86.Logic.Hoare
import ProofLib.X86.Sep.Tactics

/-!
# x86-64 V4 L0 → L1 Extended Integer, Bit, & Atomic Lowering Rules

Unified L0 → L1 simulation rules (`Role::Proof`, `0 TCB`) for common integer, bit-manipulation,
and atomic instructions complementing `ProofLib.X86.V4.{RulesAlu,RulesFlagsCtrl,RulesMem}`:

1. Memory forms of `cmovcc` (`r64`/`r32`, honoring unconditional read and 32-bit zero-extension
   even when the condition is false) and `setcc` (`[base + disp]`).
2. Bit scan (`bsr`, `bsf` 64/32-bit) lowered directly to pure Core V4 `.clz`/`.ctz` + `select`
   + 5 `Op.undef .bool` (zero raw ops).
3. Byte swap (`bswap` 64/32-bit) and sign-extension (`cdqe`, `cdq`, `cqo`).
4. Additional zero/sign-extending moves (`movzx`, `movsx`, `movsxd` reg & mem).
5. Bit test & modify (`bt`, `bts`, `btr`, `btc` 64-bit reg with imm/reg bit index).
6. Double-precision shifts (`shld`, `shrd` 64-bit reg-reg imm, both `1 ≤ count` and `count = 0`).
7. Atomic & swap instructions (`xchg` reg-reg/mem-reg, `xadd`/`lockXadd`, `cmpxchg`/`lockCmpxchg`)
   lowered directly to Core V4 `Op.rmwAtm` and `Op.casAtm`.
-/

set_option autoImplicit false

namespace ProofLib.X86.Lowering

open ProofLib.V4 ProofLib.X86.V4
open _root_.X86 (X86Regs Reg64 Reg8 XmmReg CondCode RFlags RFlagsMask CpuState OpSize BitTestOp
  baseDispAddr)
open AtomSep AtomSep.IPM
open scoped X86.SepNotation

/-! ## 1. Private Helpers: BitVec, Environment, Memory, & Atomic Lifting -/

private theorem envGet_zero (x : Val) (env : List Val) : envGet (x :: env) 0 = x := rfl
private theorem argAt_0 (a : Val) (args : List Val) : argAt (a :: args) 0 = a := rfl
private theorem argAt_1 (a b : Val) (args : List Val) : argAt (a :: b :: args) 1 = b := rfl
private theorem asInt_int (w : W) (v : BitVec w.bits) : Val.asInt w (.int w v) = v := Val.asInt_int w v
private theorem and_allOnes64 (x : BitVec 64) : x &&& 0xffffffffffffffff#64 = x := BitVec.and_allOnes
private theorem extractLsb'_zero_eq_truncate (x : BitVec 64) (w : Nat) :
    x.extractLsb' 0 w = x.truncate w := by
  apply BitVec.eq_of_getLsbD_eq; intro i hi; simp [BitVec.truncate, hi]

private theorem regFile_get_set_eq (rf : X86.RegFile) (r : Reg64) (v : BitVec 64) :
    (rf.set r v).get r = v := by cases r <;> rfl

private theorem regFile_get_set_ne (rf : X86.RegFile) {r r' : Reg64} (hne : r' ≠ r) (v : BitVec 64) :
    (rf.set r v).get r' = rf.get r' := by
  cases r <;> cases r' <;> first | exact absurd rfl hne | rfl

private theorem reg64_read_write_eq (rb : X86Regs) (r : Reg64) (v : BitVec 64) :
    (rb.writeReg64 r v).readReg64 r = v := by cases r <;> rfl

private theorem reg64_read_write_ne (rb : X86Regs) {r r' : Reg64} (hne : r' ≠ r) (v : BitVec 64) :
    (rb.writeReg64 r v).readReg64 r' = rb.readReg64 r' := by
  cases r <;> cases r' <;> first | rfl | exact absurd rfl hne

private theorem evalAddr_baseDisp {OsExt VmExt : Type} (s : CpuState OsExt VmExt)
    (base : Reg64) (disp : BitVec 64) (n : Nat) :
    X86.evalAddr s (baseDispAddr base disp) n = s.readReg64 base + disp := by
  simp [X86.evalAddr, X86.evalEffectiveOffset, baseDispAddr]

private theorem wpOps_nil_eq {A : V4Arch X86.SepProp} (ctx : X86L1Ctx A) (env : List Val)
    (k : List Val → X86.SepProp) :
    wpOps A ctx.lm ctx.envCtx ctx.v4Cfg ctx.ab ctx.onExit [] env k = k env := rfl

private theorem wpOps_pure_cons {A : V4Arch X86.SepProp} (ctx : X86L1Ctx A) {pop : CorePureOp}
    (hnd : pop.isDiv = false) (args : List VarId) (rest : List Op) (env : List Val)
    (k : List Val → X86.SepProp) :
    wpOps A ctx.lm ctx.envCtx ctx.v4Cfg ctx.ab ctx.onExit (.pure pop args :: rest) env k =
    wpOps A ctx.lm ctx.envCtx ctx.v4Cfg ctx.ab ctx.onExit rest
      (evalCorePureOp (A.symAddr ctx.envCtx) ctx.ab (A.tlsBase ctx.v4Cfg) pop (envGetList env args) :: env) k := by
  cases pop <;> simp [wpOps, wpOp, CorePureOp.isDiv] at hnd ⊢ <;> simp [hnd]

private theorem wpOps_undef_cons {A : V4Arch X86.SepProp} (ctx : X86L1Ctx A) (ty : Ty)
    (rest : List Op) (env : List Val) (k : List Val → X86.SepProp) :
    wpOps A ctx.lm ctx.envCtx ctx.v4Cfg ctx.ab ctx.onExit (.undef ty :: rest) env k =
    wpOp A ctx.lm ctx.envCtx ctx.v4Cfg ctx.ab ctx.onExit (.undef ty) env
      (fun env1 => wpOps A ctx.lm ctx.envCtx ctx.v4Cfg ctx.ab ctx.onExit rest env1 k) := rfl

private theorem wpOps_undef_singleton {A : V4Arch X86.SepProp} (ctx : X86L1Ctx A) (ty : Ty)
    (env : List Val) (k : List Val → X86.SepProp) :
    wpOps A ctx.lm ctx.envCtx ctx.v4Cfg ctx.ab ctx.onExit [.undef ty] env k =
    wpOp A ctx.lm ctx.envCtx ctx.v4Cfg ctx.ab ctx.onExit (.undef ty) env k := rfl

private theorem wpOps_append_eq {A : V4Arch X86.SepProp} (ctx : X86L1Ctx A) (ops1 ops2 : List Op)
    (env : List Val) (k : List Val → X86.SepProp) :
    wpOps A ctx.lm ctx.envCtx ctx.v4Cfg ctx.ab ctx.onExit (ops1 ++ ops2) env k =
    wpOps A ctx.lm ctx.envCtx ctx.v4Cfg ctx.ab ctx.onExit ops1 env
      (fun env1 => wpOps A ctx.lm ctx.envCtx ctx.v4Cfg ctx.ab ctx.onExit ops2 env1 k) := by
  induction ops1 generalizing env with
  | nil => rfl
  | cons _ _ ih => simp only [List.cons_append, wpOps]; congr 1; funext env1; exact ih env1

private theorem wpOps_baseDisp {A : V4Arch X86.SepProp} (ctx : X86L1Ctx A)
    {locMap : X86LocMap} {rb : X86Regs} {env : List Val} {base : Reg64} {vBase : VarId}
    (hag : x86EnvAgrees locMap env rb) (hBase : locMap (.gpr base) = some vBase)
    (disp : BitVec 64) (rest : List Op) (k : List Val → X86.SepProp) :
    wpOps A ctx.lm ctx.envCtx ctx.v4Cfg ctx.ab ctx.onExit (baseDispOps disp vBase ++ rest) env k =
      wpOps A ctx.lm ctx.envCtx ctx.v4Cfg ctx.ab ctx.onExit rest
        (.int .w64 (rb.readReg64 base + disp) :: .int .w64 disp :: env) k := by
  have hV := x86EnvAgrees_lookup_gpr hag hBase
  simp only [baseDispOps, List.cons_append, List.nil_append, wpOps, wpOp, Bool.false_eq_true,
    ↓reduceIte, envGetList, List.map, envGet_cons_succ, hV, evalCorePureOp, argAt, evalBinOp,
    Val.asInt]
  rfl

private theorem wpOp_load_x86 {A : V4Arch X86.SepProp} (ctx : X86L1Ctx A) (w : MemW) (addr : VarId)
    (env : List Val) (k : List Val → X86.SepProp) :
    wpOp A ctx.lm ctx.envCtx ctx.v4Cfg ctx.ab ctx.onExit (.load w addr) env k ⊢
      let a := (envGet env addr).as64
      A.emitLeak ctx.lm (.memRead a w) ∗
        uninitBupd x86IpmLogic
          ((∃ₛ dq : Dfrac, ∃ₛ bs : List (BitVec 8), ⌜bs.length = w.bytes⌝ ∗ X86.ptsTo a dq bs ∗
              (X86.ptsTo a dq bs -∗ k (Val.decodeLE w bs :: env))) ∨ₛ
           (X86.ptsToUninit a w.bytes ∗ ∀ₛ bs : List (BitVec 8), ⌜bs.length = w.bytes⌝ -∗
              X86.ptsTo a .full bs -∗ k (Val.decodeLE w bs :: env))) := by
  cases hlm : ctx.lm with
  | erased => simp only [wpOp]; rw [ctx.hLogic]; exact X86.Entails.refl _
  | traced => simp only [wpOp, ctx.emitLeakTraced_eq hlm]; rw [ctx.hLogic]; exact X86.sepConj_mono_right _ (uninitBupd_intro x86IpmLogic _)

private theorem wpOp_store_x86 {A : V4Arch X86.SepProp} (ctx : X86L1Ctx A) (w : MemW)
    (addr val : VarId) (env : List Val) (k : List Val → X86.SepProp) :
    wpOp A ctx.lm ctx.envCtx ctx.v4Cfg ctx.ab ctx.onExit (.store w addr val) env k =
      let a := (envGet env addr).as64
      let v := envGet env val
      A.emitLeak ctx.lm (.memWrite a w) ∗
        |==> (wpWritable x86IpmLogic a w.bytes ∗ (X86.ptsTo a .full (Val.encodeLE w v) -∗ k env)) := by
  cases hlm : ctx.lm with
  | erased => simp only [wpOp]; rw [ctx.hLogic]; rfl
  | traced => simp only [wpOp, ctx.emitLeakTraced_eq hlm]; rw [ctx.hLogic]; rfl

private theorem wpOp_rmwAtm_x86 {A : V4Arch X86.SepProp} (ctx : X86L1Ctx A) (rop : RmwOp)
    (w : MemW) (ord : AtomOrd) (addr val : VarId) (env : List Val) (k : List Val → X86.SepProp) :
    wpOp A ctx.lm ctx.envCtx ctx.v4Cfg ctx.ab ctx.onExit (.rmwAtm rop w ord addr val) env k =
      let a := (envGet env addr).as64
      let v := envGet env val
      A.emitLeak ctx.lm (.memRead a w) ∗ A.emitLeak ctx.lm (.memWrite a w) ∗
        (∃ₛ bs : List (BitVec 8),
          ⌜bs.length = w.bytes⌝ ∗ X86.ptsTo a .full bs ∗
            (X86.ptsTo a .full (Val.encodeLE w (evalRmwVal rop w (Val.decodeLE w bs) v)) -∗
              k (Val.decodeLE w bs :: env))) := by
  cases hlm : ctx.lm with
  | erased => simp only [wpOp]; rw [ctx.hLogic]; rfl
  | traced => simp only [wpOp, ctx.emitLeakTraced_eq hlm]; rw [ctx.hLogic]; rfl

private theorem wpOp_casAtm_x86 {A : V4Arch X86.SepProp} (ctx : X86L1Ctx A) (w : MemW)
    (ordS ordF : AtomOrd) (addr expV desV : VarId) (env : List Val) (k : List Val → X86.SepProp) :
    wpOp A ctx.lm ctx.envCtx ctx.v4Cfg ctx.ab ctx.onExit (.casAtm w ordS ordF addr expV desV) env k =
      let a := (envGet env addr).as64
      let exp := envGet env expV
      let des := envGet env desV
      A.emitLeak ctx.lm (.memRead a w) ∗
        (∃ₛ bs : List (BitVec 8),
          let old := Val.decodeLE w bs
          let matched := decide (old = exp)
          let newBs := if matched then Val.encodeLE w des else bs
          let writeLeak := if matched then A.emitLeak ctx.lm (.memWrite a w) else X86.emp
          ⌜bs.length = w.bytes⌝ ∗ writeLeak ∗ X86.ptsTo a .full bs ∗
            (X86.ptsTo a .full newBs -∗ k (old :: env))) := by
  cases hlm : ctx.lm with
  | erased =>
      simp only [wpOp]; rw [ctx.hLogic]
      congr 1; congr 1; funext bs
      cases decide (Val.decodeLE w bs = envGet env expV) <;> rfl
  | traced =>
      simp only [wpOp, ctx.emitLeakTraced_eq hlm]; rw [ctx.hLogic]
      congr 1; congr 1; funext bs
      cases decide (Val.decodeLE w bs = envGet env expV) <;> simp only [↓reduceIte, Bool.false_eq_true] <;> rfl

private theorem envGet_shift_gpr {locMap : X86LocMap} {env xs : List Val} {rb : X86Regs}
    {r : Reg64} {v n : VarId} (hag : x86EnvAgrees locMap env rb)
    (hR : locMap (.gpr r) = some v) (hLen : xs.length = n) :
    envGet (xs ++ env) (v + n) = .int .w64 (rb.readReg64 r) := by
  rw [← hLen, envGet_append_shift, x86EnvAgrees_lookup_gpr hag hR]

private theorem x86EnvAgrees_update_gpr {locMap : X86LocMap} {env xs : List Val} {rb : X86Regs}
    {n : Nat} (hag : x86EnvAgrees locMap env rb) (hLen : xs.length = n) (dst : Reg64)
    (v : BitVec 64) (hHead : envGet (xs ++ env) 0 = .int .w64 v) :
    x86EnvAgrees (setLocMap (shiftLocMap n locMap) (.gpr dst) 0) (xs ++ env)
      (rb.writeReg64 dst v) := by
  rw [← hLen]
  exact x86EnvAgrees_update hag (xs := xs) (us := [(.gpr dst, 0)]) (rb' := rb.writeReg64 dst v)
    (fun l w hm => by
      simp only [List.mem_singleton, Prod.mk.injEq] at hm
      rcases hm with ⟨rfl, rfl⟩; rw [hHead]; simp [x86LocEnv, reg64_read_write_eq])
    (fun l hNot _ => by
      cases l with
      | gpr r =>
          have hne : r ≠ dst := fun h => by subst h; exact hNot 0 (by simp)
          simp [x86LocEnv, reg64_read_write_ne rb hne]
      | xmm _ | ymmHi _ => rfl
      | flag f => cases f <;> rfl)

private theorem x86EnvAgrees_writeReg64 {locMap : X86LocMap} {env xs : List Val} {rb : X86Regs}
    (hag : x86EnvAgrees locMap env rb) (dst : Reg64) (v : BitVec 64) {k : Nat}
    (hk : xs.length + 1 = k := by rfl) :
    x86EnvAgrees (setLocMap (shiftLocMap k locMap) (.gpr dst) 0)
      (.int .w64 v :: (xs ++ env)) (rb.writeReg64 dst v) := by
  simpa [List.cons_append] using
    x86EnvAgrees_update_gpr (xs := .int .w64 v :: xs) hag (by simpa using hk) dst v rfl

private theorem read8_of_memBs {m : X86.Memory} {addr : BitVec 64} {memBs : List (BitVec 8)}
    (hlen : memBs.length = 1)
    (hread : ∀ (i : Nat) (hi : i < memBs.length), m.read8 (addr + BitVec.ofNat 64 i) = memBs[i]'hi) :
    m.read8 addr = memBs.getD 0 0#8 := by
  have h0 := hread 0 (by omega); simp only [BitVec.add_zero] at h0; rw [h0]
  cases memBs with | nil => simp at hlen | cons _ _ => rfl

private theorem read16_of_memBs {m : X86.Memory} {addr : BitVec 64} {memBs : List (BitVec 8)}
    (hlen : memBs.length = 2)
    (hread : ∀ (i : Nat) (hi : i < memBs.length), m.read8 (addr + BitVec.ofNat 64 i) = memBs[i]'hi) :
    m.read16 addr = AsmCore.word16OfBytesLE memBs 0 := by
  rcases memBs with _ | ⟨b0, _ | ⟨b1, _ | _⟩⟩ <;> try simp at hlen
  simp only [AsmCore.Mem.read16, AsmCore.word16OfBytesLE]
  rw [hread 0 (by simp), hread 1 (by simp)]; rfl

private theorem read32_of_memBs {m : X86.Memory} {addr : BitVec 64} {memBs : List (BitVec 8)}
    (hlen : memBs.length = 4)
    (hread : ∀ (i : Nat) (hi : i < memBs.length), m.read8 (addr + BitVec.ofNat 64 i) = memBs[i]'hi) :
    m.read32 addr = AsmCore.word32OfBytesLE memBs 0 := by
  rcases memBs with _ | ⟨b0, _ | ⟨b1, _ | ⟨b2, _ | ⟨b3, _ | _⟩⟩⟩⟩ <;> try simp at hlen
  simp only [AsmCore.Mem.read32, AsmCore.word32OfBytesLE]
  rw [hread 0 (by simp), hread 1 (by simp), hread 2 (by simp), hread 3 (by simp)]; rfl

private theorem read64_of_memBs {m : X86.Memory} {addr : BitVec 64} {memBs : List (BitVec 8)}
    (hlen : memBs.length = 8)
    (hread : ∀ (i : Nat) (hi : i < memBs.length), m.read8 (addr + BitVec.ofNat 64 i) = memBs[i]'hi) :
    m.read64 addr = AsmCore.word64OfBytesLE memBs 0 := by
  rcases memBs with _ | ⟨b0, _ | ⟨b1, _ | ⟨b2, _ | ⟨b3, _ | ⟨b4, _ | ⟨b5, _ | ⟨b6, _ | ⟨b7, _ | _⟩⟩⟩⟩⟩⟩⟩⟩ <;>
    try simp at hlen
  simp only [AsmCore.Mem.read64, AsmCore.word64OfBytesLE, AsmCore.word32OfBytesLE, List.getD,
    List.getElem?_cons_zero, List.getElem?_cons_succ, Option.getD_some]
  rw [hread 0 (by simp), hread 1 (by simp), hread 2 (by simp), hread 3 (by simp),
    hread 4 (by simp), hread 5 (by simp), hread 6 (by simp), hread 7 (by simp)]
  apply BitVec.eq_of_getLsbD_eq; intro i hi
  have hc : i < 8 ∨ (8 ≤ i ∧ i < 16) ∨ (16 ≤ i ∧ i < 24) ∨ (24 ≤ i ∧ i < 32) ∨
    (32 ≤ i ∧ i < 40) ∨ (40 ≤ i ∧ i < 48) ∨ (48 ≤ i ∧ i < 56) ∨ (56 ≤ i ∧ i < 64) := by omega
  rcases hc with h | h | h | h | h | h | h | h <;>
    (simp only [BitVec.getLsbD_append, List.getElem_cons_zero, List.getElem_cons_succ]
     repeat first | rw [ite_eq_left_of_eq_true _ _ (eq_true (by omega))]
                  | rw [ite_eq_right_of_eq_false _ _ (eq_false (by omega))]
     try first | rfl | (congr 1; omega))

private theorem reaches_strip_agreeExcept {cfg : X86.RunCfg} {pc nextPc : BitVec 64} {P Q : X86.SepProp}
    {rb' : X86Regs}
    (h : X86.Reaches cfg pc P (fun pc' => ⌜pc' = nextPc⌝ ∗
      (∃ₛ rbF : X86Regs, ⌜X86Regs.agreeExcept 0#16 RFlagsMask.none rb' rbF⌝ ∗ X86.regsOwn rbF) ∗ Q)) :
    X86.Reaches cfg pc P (fun pc' => ⌜pc' = nextPc⌝ ∗ X86.regsOwn rb' ∗ Q) := by
  refine X86.Reaches.mono_post (fun pc' => ?_) h
  refine X86.sepConj_mono_right _ (X86.sepConj_mono_left _
    (X86.sepExists_elim fun rbF => X86.pure_sepConj_elim_left fun hag => ?_))
  rw [X86Regs.agreeExcept_zero_iff.mp hag]; exact X86.Entails.rfl

private theorem step_mem_write_uninit_det {cfg : X86.RunCfg} {pc nextPc addr : BitVec 64}
    {bs bsNew : List (BitVec 8)} {inst : X86.Instr} {rb rb' : X86Regs} {n : Nat}
    (hext : cfg.prog.externAt? pc = none) (hpos : 1 ≤ bs.length) (hle15 : bs.length ≤ 15)
    (hdec : X86.decode bs = some (inst, bs.length)) (hlen : bsNew.length = n) (hsmall : bsNew.length ≤ 2 ^ 64)
    (heval : ∀ s : X86.State, s.status = .Running → s.rip = pc → X86Regs.ofState s = rb →
      s.mem.canWrite addr bsNew.length = true →
      let res := X86.execInstPure inst bs.length s
      res.state.status = .Running ∧ res.state.rip = nextPc ∧ X86Regs.ofState res.state = rb' ∧
      res.state.mem = s.mem.writeBytes addr bsNew ∧ res.state.fsBase = s.fsBase ∧
      res.state.gsBase = s.gsBase ∧ res.state.os = s.os ∧ res.undefGpr = 0#16 ∧
      res.undefFlags = RFlagsMask.none)
    (hdet : inst.isNondetHw = false := by rfl)
    (hnoHi32 : inst.mayUndefGprHi32 = false := by rfl)
    (hnoLdmxcsr : X86.isLdmxcsr inst = false := by rfl) :
    X86.Reaches cfg pc (X86.codeAt pc bs ∗ X86.regsOwn rb ∗ X86.ptsToUninit addr n)
      (fun pc' => ⌜pc' = nextPc⌝ ∗ X86.regsOwn rb' ∗ X86.ptsTo addr .full bsNew) := by
  subst hlen
  refine reaches_strip_agreeExcept (X86.Reaches.step_mem_write_uninit (rb' := rb')
    hext hpos hle15 hdec (fun s h1 h2 h3 h4 => ?_) hdet hnoHi32 hnoLdmxcsr)
  obtain ⟨hs1, hs2, hs3, hmem, hs5, hs6, hs7, hs8, hs9⟩ := heval s h1 h2 h3 h4
  refine ⟨hs1, hs2, hs3, fun a => by rw [hmem, X86.mem_writeBytes_perm],
    fun a => by rw [hmem, X86.mem_writeBytes_anon],
    fun i hi => by rw [hmem]; exact X86.mem_writeBytes_in s.mem addr bsNew hsmall i hi,
    fun a ha => by rw [hmem]; exact X86.mem_writeBytes_cells_out s.mem addr bsNew hsmall ha,
    hs5, hs6, hs7, hs8, hs9⟩

private theorem step_mem_write_ptsTo_writeBytes {cfg : X86.RunCfg} {pc nextPc addr : BitVec 64}
    {bs bsOld bsNew : List (BitVec 8)} {inst : X86.Instr} {rb rb' : X86Regs}
    (hext : cfg.prog.externAt? pc = none) (hpos : 1 ≤ bs.length) (hle15 : bs.length ≤ 15)
    (hdec : X86.decode bs = some (inst, bs.length)) (hlen : bsNew.length = bsOld.length)
    (hsmall : bsNew.length ≤ 2 ^ 64)
    (heval : ∀ s : X86.State, s.status = .Running → s.rip = pc → X86Regs.ofState s = rb →
      s.mem.canWrite addr bsNew.length = true → s.mem.canRead addr bsOld.length = true →
      (∀ (i : Nat) (hi : i < bsOld.length), s.mem.read8 (addr + BitVec.ofNat 64 i) = bsOld[i]'hi) →
      let res := X86.execInstPure inst bs.length s
      res.state.status = .Running ∧ res.state.rip = nextPc ∧ X86Regs.ofState res.state = rb' ∧
      res.state.mem = s.mem.writeBytes addr bsNew ∧ res.state.fsBase = s.fsBase ∧
      res.state.gsBase = s.gsBase ∧ res.state.os = s.os ∧ res.undefGpr = 0#16 ∧
      res.undefFlags = RFlagsMask.none)
    (hdet : inst.isNondetHw = false := by rfl)
    (hnoHi32 : inst.mayUndefGprHi32 = false := by rfl)
    (hnoLdmxcsr : X86.isLdmxcsr inst = false := by rfl) :
    X86.Reaches cfg pc (X86.codeAt pc bs ∗ X86.regsOwn rb ∗ X86.ptsTo addr .full bsOld)
      (fun pc' => ⌜pc' = nextPc⌝ ∗ X86.regsOwn rb' ∗ X86.ptsTo addr .full bsNew) := by
  refine reaches_strip_agreeExcept (X86.Reaches.step_mem_write_ptsTo (rb' := rb')
    hext hpos hle15 hdec hlen (fun s h1 h2 h3 h4 h5 h6 => ?_) hdet hnoHi32 hnoLdmxcsr)
  obtain ⟨hs1, hs2, hs3, hmem, hs5, hs6, hs7, hs8, hs9⟩ := heval s h1 h2 h3 h4 h5 h6
  refine ⟨hs1, hs2, hs3, fun a => by rw [hmem, X86.mem_writeBytes_perm],
    fun a => by rw [hmem, X86.mem_writeBytes_anon],
    fun i hi => by rw [hmem]; exact X86.mem_writeBytes_in s.mem addr bsNew hsmall i hi,
    fun a ha => by rw [hmem]; exact X86.mem_writeBytes_cells_out s.mem addr bsNew hsmall ha,
    hs5, hs6, hs7, hs8, hs9⟩

private theorem allMetaReadable_elem {m : X86.Memory} {addr : BitVec 64} :
    ∀ {n i : Nat}, m.allMetaReadable addr n = true → i < n →
      m.isLazyFree (addr + BitVec.ofNat 64 i) = false
  | 0, _, _, hi => absurd hi (Nat.not_lt_zero _)
  | n + 1, 0, hall, _ => by
      simp only [AsmCore.Mem.allMetaReadable, Bool.and_eq_true] at hall
      have hlf : m.isLazyFree addr = false :=
        (AtomSep.mem_metaReadable_iff_not_isLazyFree m addr).mp hall.1
      simpa [BitVec.add_zero] using hlf
  | n + 1, i + 1, hall, hi => by
      simp only [AsmCore.Mem.allMetaReadable, Bool.and_eq_true] at hall
      have ih := allMetaReadable_elem hall.2 (Nat.lt_of_succ_lt_succ hi)
      have ha : addr + 1#64 + BitVec.ofNat 64 i = addr + BitVec.ofNat 64 (i + 1) := by
        rw [BitVec.add_assoc]; congr 1; apply BitVec.eq_of_toNat_eq; simp; omega
      rwa [ha] at ih

private theorem canRead_isLazyFree {m : X86.Memory} {addr : BitVec 64} {n i : Nat}
    (hcan : m.canRead addr n = true) (hi : i < n) :
    m.isLazyFree (addr + BitVec.ofNat 64 i) = false := by
  simp only [AsmCore.Mem.canRead, Bool.and_eq_true] at hcan
  exact allMetaReadable_elem hcan.2 hi

/-- Lift a single-address full-ownership read+write step (`ptsTo a .full bsOld → ptsTo a .full bsNew`)
    into an `X86L1StepSim` continuation over `Op.rmwAtm` (two leak terms, no inner leak). -/
private theorem reaches_lift_rmwAtm {A : V4Arch X86.SepProp} {ctx : X86L1Ctx A}
    {pc addr : BitVec 64} {n : Nat} {bs : List (BitVec 8)} {rb : X86Regs} {locMap' : X86LocMap}
    {leak1 leak2 : X86.SepProp} {newBsOf : List (BitVec 8) → List (BitVec 8)}
    {rest : List (BitVec 8) → X86.SepProp} {k : List Val → X86.SepProp}
    {pcPost : BitVec 64 → X86Regs → List Val → Prop}
    (hBody : ∀ (memBs : List (BitVec 8)), memBs.length = n →
      ∃ nextPc rb' env',
        X86.Reaches ctx.runCfg pc (X86.codeAt pc bs ∗ X86.regsOwn rb ∗ X86.ptsTo addr .full memBs)
          (fun pc' => ⌜pc' = nextPc⌝ ∗ X86.regsOwn rb' ∗ X86.ptsTo addr .full (newBsOf memBs)) ∧
        (rest memBs ⊢ k env') ∧ x86EnvAgrees locMap' env' rb' ∧ pcPost nextPc rb' env') :
    X86.Reaches ctx.runCfg pc
      (X86.codeAt pc bs ∗ X86.regsOwn rb ∗ A.ditInv ctx.lm ∗
        (leak1 ∗ leak2 ∗ ∃ₛ memBs : List (BitVec 8),
          ⌜memBs.length = n⌝ ∗ X86.ptsTo addr .full memBs ∗
            (X86.ptsTo addr .full (newBsOf memBs) -∗ rest memBs)))
      (fun pc' => X86.codeAt pc bs ∗ ∃ₛ rb1 : X86Regs, ∃ₛ env1 : List Val,
        ⌜pcPost pc' rb1 env1⌝ ∗ x86EnvMatch A ctx.lm locMap' env1 rb1 ∗ k env1) := by
  refine X86.Reaches.mono_pre (X86.sepConj_mono_right _ (X86.sepConj_mono_right _
    (X86.sepConj_mono_right _ (X86.Entails.trans (X86.sepConj_elim_right _ _) (X86.sepConj_elim_right _ _))))) ?_
  refine X86.Reaches.mono_pre (P' :=
    (∃ₛ memBs : List (BitVec 8), ⌜memBs.length = n⌝ ∗
      X86.ptsTo addr .full memBs ∗ (X86.ptsTo addr .full (newBsOf memBs) -∗ rest memBs)) ∗
    (X86.codeAt pc bs ∗ X86.regsOwn rb ∗ A.ditInv ctx.lm)) (by sep_perm) ?_
  refine X86.Reaches.mono_pre (X86.Entails.of_eq (X86.sepExists_sepConj_left _ _))
    (X86.Reaches.exists_left fun memBs => ?_)
  refine X86.Reaches.mono_pre (P' := ⌜memBs.length = n⌝ ∗
    (X86.codeAt pc bs ∗ X86.regsOwn rb ∗ A.ditInv ctx.lm ∗ X86.ptsTo addr .full memBs ∗
      (X86.ptsTo addr .full (newBsOf memBs) -∗ rest memBs))) (by sep_perm) ?_
  refine X86.Reaches.pure_left fun hlen => ?_
  rcases hBody memBs hlen with ⟨nextPc, rb', env', hstep, hRest, hAg, hPc⟩
  have hdup : X86.codeAt pc bs ⊢ (X86.codeAt pc bs ∗ X86.codeAt pc bs) :=
    X86.extract_pers (X86.Entails.refl _)
  refine X86.Reaches.conseq
    (X86.Entails.trans (X86.sepConj_mono_left _ hdup) (by sep_perm))
    (fun pc' => X86.Entails.trans (X86.Entails.of_eq (X86.sepConj_assoc _ _ _))
      (X86.pure_sepConj_elim_left fun hpc' => hpc' ▸ X86.Entails.trans
        (Q := (X86.codeAt pc bs ∗ X86.regsOwn rb' ∗ A.ditInv ctx.lm) ∗
          (X86.ptsTo addr .full (newBsOf memBs) ∗ (X86.ptsTo addr .full (newBsOf memBs) -∗ rest memBs)))
        (by sep_perm)
        (X86.Entails.trans (X86.sepConj_mono_right _ (X86.Entails.trans (X86.sepImp_mp_symm _ _) hRest))
          (X86.Entails.trans (Q := X86.codeAt pc bs ∗ X86.regsOwn rb' ∗ A.ditInv ctx.lm ∗ k env')
            (by sep_perm) (l1_pack_post hAg hPc)))))
    (X86.Reaches.frame (X86.codeAt pc bs ∗ A.ditInv ctx.lm ∗
      (X86.ptsTo addr .full (newBsOf memBs) -∗ rest memBs)) hstep)

/-- Lift a single-address full-ownership CAS step into an `X86L1StepSim` continuation over `Op.casAtm`. -/
private theorem reaches_lift_casAtm {A : V4Arch X86.SepProp} {ctx : X86L1Ctx A}
    {pc addr : BitVec 64} {n : Nat} {bs : List (BitVec 8)} {rb : X86Regs} {locMap' : X86LocMap}
    {leak : X86.SepProp} {newBsOf : List (BitVec 8) → List (BitVec 8)}
    {innerLeak : List (BitVec 8) → X86.SepProp}
    {rest : List (BitVec 8) → X86.SepProp} {k : List Val → X86.SepProp}
    {pcPost : BitVec 64 → X86Regs → List Val → Prop}
    (hBody : ∀ (memBs : List (BitVec 8)), memBs.length = n →
      ∃ nextPc rb' env',
        X86.Reaches ctx.runCfg pc (X86.codeAt pc bs ∗ X86.regsOwn rb ∗ X86.ptsTo addr .full memBs)
          (fun pc' => ⌜pc' = nextPc⌝ ∗ X86.regsOwn rb' ∗ X86.ptsTo addr .full (newBsOf memBs)) ∧
        (rest memBs ⊢ k env') ∧ x86EnvAgrees locMap' env' rb' ∧ pcPost nextPc rb' env') :
    X86.Reaches ctx.runCfg pc
      (X86.codeAt pc bs ∗ X86.regsOwn rb ∗ A.ditInv ctx.lm ∗
        (leak ∗ ∃ₛ memBs : List (BitVec 8),
          ⌜memBs.length = n⌝ ∗ innerLeak memBs ∗ X86.ptsTo addr .full memBs ∗
            (X86.ptsTo addr .full (newBsOf memBs) -∗ rest memBs)))
      (fun pc' => X86.codeAt pc bs ∗ ∃ₛ rb1 : X86Regs, ∃ₛ env1 : List Val,
        ⌜pcPost pc' rb1 env1⌝ ∗ x86EnvMatch A ctx.lm locMap' env1 rb1 ∗ k env1) := by
  refine X86.Reaches.mono_pre (X86.sepConj_mono_right _ (X86.sepConj_mono_right _
    (X86.sepConj_mono_right _ (X86.sepConj_elim_right _ _)))) ?_
  refine X86.Reaches.mono_pre (P' :=
    (∃ₛ memBs : List (BitVec 8), ⌜memBs.length = n⌝ ∗ innerLeak memBs ∗
      X86.ptsTo addr .full memBs ∗ (X86.ptsTo addr .full (newBsOf memBs) -∗ rest memBs)) ∗
    (X86.codeAt pc bs ∗ X86.regsOwn rb ∗ A.ditInv ctx.lm)) (by sep_perm) ?_
  refine X86.Reaches.mono_pre (X86.Entails.of_eq (X86.sepExists_sepConj_left _ _))
    (X86.Reaches.exists_left fun memBs => ?_)
  refine X86.Reaches.mono_pre (P' := ⌜memBs.length = n⌝ ∗
    (X86.codeAt pc bs ∗ X86.regsOwn rb ∗ A.ditInv ctx.lm ∗ X86.ptsTo addr .full memBs ∗
      (X86.ptsTo addr .full (newBsOf memBs) -∗ rest memBs)))
    (X86.Entails.trans (Q := ⌜memBs.length = n⌝ ∗ (innerLeak memBs ∗
      (X86.codeAt pc bs ∗ X86.regsOwn rb ∗ A.ditInv ctx.lm ∗ X86.ptsTo addr .full memBs ∗
        (X86.ptsTo addr .full (newBsOf memBs) -∗ rest memBs)))) (by sep_perm)
      (X86.sepConj_mono_right _ (X86.sepConj_elim_right _ _))) ?_
  refine X86.Reaches.pure_left fun hlen => ?_
  rcases hBody memBs hlen with ⟨nextPc, rb', env', hstep, hRest, hAg, hPc⟩
  have hdup : X86.codeAt pc bs ⊢ (X86.codeAt pc bs ∗ X86.codeAt pc bs) :=
    X86.extract_pers (X86.Entails.refl _)
  refine X86.Reaches.conseq
    (X86.Entails.trans (X86.sepConj_mono_left _ hdup) (by sep_perm))
    (fun pc' => X86.Entails.trans (X86.Entails.of_eq (X86.sepConj_assoc _ _ _))
      (X86.pure_sepConj_elim_left fun hpc' => hpc' ▸ X86.Entails.trans
        (Q := (X86.codeAt pc bs ∗ X86.regsOwn rb' ∗ A.ditInv ctx.lm) ∗
          (X86.ptsTo addr .full (newBsOf memBs) ∗ (X86.ptsTo addr .full (newBsOf memBs) -∗ rest memBs)))
        (by sep_perm)
        (X86.Entails.trans (X86.sepConj_mono_right _ (X86.Entails.trans (X86.sepImp_mp_symm _ _) hRest))
          (X86.Entails.trans (Q := X86.codeAt pc bs ∗ X86.regsOwn rb' ∗ A.ditInv ctx.lm ∗ k env')
            (by sep_perm) (l1_pack_post hAg hPc)))))
    (X86.Reaches.frame (X86.codeAt pc bs ∗ A.ditInv ctx.lm ∗
      (X86.ptsTo addr .full (newBsOf memBs) -∗ rest memBs)) hstep)

/-- Generic base+disp load helper matching `RulesMem.lift_baseDisp_load_step`. -/
private theorem lift_baseDisp_load_step {A : V4Arch X86.SepProp} (ctx : X86L1Ctx A)
    {pc disp : BitVec 64} {bs : List (BitVec 8)} {base : Reg64} {locMap locMap' : X86LocMap}
    {vBase : VarId} {mw : MemW} {tail : List Op} {inst : X86.Instr}
    (hext : ctx.runCfg.prog.externAt? pc = none) (hpos : 1 ≤ bs.length) (hle15 : bs.length ≤ 15)
    (hdec : X86.decode bs = some (inst, bs.length)) (hBase : locMap (.gpr base) = some vBase)
    (hBody : ∀ (rb : X86Regs) (env : List Val) (k : List Val → X86.SepProp) (memBs : List (BitVec 8)),
      x86EnvAgrees locMap env rb → memBs.length = mw.bytes →
      ∃ rb' env',
        (∀ s : X86.State, s.status = .Running → s.rip = pc → X86Regs.ofState s = rb →
          s.mem.canRead (s.readReg64 base + disp) mw.bytes = true →
          (∀ (i : Nat) (hi : i < memBs.length),
            s.mem.read8 (s.readReg64 base + disp + BitVec.ofNat 64 i) = memBs[i]'hi) →
          let res := X86.execInstPure inst bs.length s
          res.state.status = .Running ∧ res.state.rip = pc + BitVec.ofNat 64 bs.length ∧
          X86Regs.ofState res.state = rb' ∧ res.state.mem = s.mem ∧ res.state.fsBase = s.fsBase ∧
          res.state.gsBase = s.gsBase ∧ res.state.os = s.os ∧ res.undefGpr = 0#16 ∧
          res.undefFlags = RFlagsMask.none) ∧
        (wpOps A ctx.lm ctx.envCtx ctx.v4Cfg ctx.ab ctx.onExit tail
          (Val.decodeLE mw memBs :: .int .w64 (rb.readReg64 base + disp) :: .int .w64 disp :: env) k ⊢ k env') ∧
        x86EnvAgrees locMap' env' rb')
    (hdet : inst.isNondetHw = false := by rfl)
    (hnoHi32 : inst.mayUndefGprHi32 = false := by rfl)
    (hnoLdmxcsr : X86.isLdmxcsr inst = false := by rfl) :
    X86L1StepSim ctx (X86.codeAt pc bs) pc (fun pc' _ _ => pc' = pc + BitVec.ofNat 64 bs.length)
      locMap locMap' (baseDispOps disp vBase ++ (.load mw 0 :: tail)) := by
  intro rb env k _; apply l1_start; intro hag
  rw [wpOps_baseDisp ctx hag hBase, wpOps]
  refine X86.Reaches.mono_pre (X86.sepConj_mono_right _ (X86.sepConj_mono_right _ (X86.sepConj_mono_right _ (wpOp_load_x86 ctx _ _ _ _)))) ?_
  simp only [envGet_zero, Val.as64]
  apply reaches_lift_load; intro dq memBs hlen
  obtain ⟨rb', env', hev, hk, hag'⟩ := hBody rb env k memBs hag hlen
  refine ⟨pc + BitVec.ofNat 64 bs.length, rb', env', ?_, hk, hag', rfl⟩
  exact reaches_strip_agreeExcept (X86.Reaches.step_mem_read (rb' := rb')
    hext hpos hle15 hdec (fun s h1 h2 h3 h4 h5 =>
      hev s h1 h2 h3 (by rw [← hlen]; subst h3; exact h4) (by subst h3; exact h5)) hdet hnoHi32 hnoLdmxcsr)

/-! ## 2. Arithmetic / Bit-Scan / Parity Pure Equivalences -/

private theorem parity8_eq_bvPopcnt (b : BitVec 8) : X86.parity8 b = (bvPopcnt b % 2 == 0) := by
  have hall : ∀ i : Fin 256,
      X86.parity8 (BitVec.ofNat 8 i.val) = (bvPopcnt (BitVec.ofNat 8 i.val) % 2 == 0) := by
    decide +kernel
  simpa [BitVec.ofNat_toNat] using hall ⟨b.toNat, b.isLt⟩

private theorem getLsbD_63_eq_slt_zero (v : BitVec 64) :
    v.getLsbD 63 = evalCmpPred .slt .w64 v 0#64 := by
  rw [show v.getLsbD 63 = v.msb from by simp [BitVec.msb_eq_getLsbD_last],
    BitVec.msb_eq_toInt, evalCmpPred, BitVec.slt]
  simp

private theorem addU_cf_eq (a b : BitVec 64) :
    decide (2 ^ 64 ≤ a.toNat + b.toNat) = evalOvfPred .addU .w64 a b := rfl

private theorem addS_of_eq (a b : BitVec 64) :
    ((a.getLsbD 63 == b.getLsbD 63) && ((a + b).getLsbD 63 != a.getLsbD 63)) =
      evalOvfPred .addS .w64 a b := by
  have hmsb : ∀ x : BitVec 64, x.getLsbD 63 = decide (2 ^ 63 ≤ x.toNat) := fun x => by
    rw [show x.getLsbD 63 = x.msb from by simp [BitVec.msb_eq_getLsbD_last], BitVec.msb_eq_decide]
  rw [hmsb a, hmsb b, hmsb (a + b)]; have ha := a.isLt; have hb := b.isLt
  simp only [evalOvfPred, W.bits, BitVec.toInt_eq_msb_cond, BitVec.msb_eq_decide, BitVec.toNat_add]
  by_cases h1 : 2 ^ 63 ≤ a.toNat <;> by_cases h2 : 2 ^ 63 ≤ b.toNat <;>
    by_cases h3 : 2 ^ 63 ≤ (a.toNat + b.toNat) % 2 ^ 64 <;>
    simp [h1, h2, h3] <;> omega

private theorem subU_cf_eq (a b : BitVec 64) :
    decide (a.toNat < b.toNat) = evalOvfPred .subU .w64 a b := rfl

private theorem subS_of_eq (a b : BitVec 64) :
    ((a.getLsbD 63 != b.getLsbD 63) && ((a - b).getLsbD 63 != a.getLsbD 63)) =
      evalOvfPred .subS .w64 a b := by
  have hmsb : ∀ x : BitVec 64, x.getLsbD 63 = decide (2 ^ 63 ≤ x.toNat) := fun x => by
    rw [show x.getLsbD 63 = x.msb from by simp [BitVec.msb_eq_getLsbD_last], BitVec.msb_eq_decide]
  rw [hmsb a, hmsb b, hmsb (a - b)]; have ha := a.isLt; have hb := b.isLt
  simp only [evalOvfPred, W.bits, BitVec.toInt_eq_msb_cond, BitVec.msb_eq_decide, BitVec.toNat_sub]
  by_cases h1 : 2 ^ 63 ≤ a.toNat <;> by_cases h2 : 2 ^ 63 ≤ b.toNat <;>
    by_cases h3 : 2 ^ 63 ≤ (2 ^ 64 - b.toNat + a.toNat) % 2 ^ 64 <;>
    simp [h1, h2, h3] <;> omega

private theorem bswap32_eq_bvBswap (v : BitVec 32) : X86.bswap32 v = bvBswap .w32 v := by
  apply BitVec.eq_of_getLsbD_eq; intro i hi
  simp only [X86.bswap32, bvBswap, BitVec.getLsbD_append, BitVec.getLsbD_extractLsb']

private theorem bswap64_eq_bvBswap (v : BitVec 64) : X86.bswap64 v = bvBswap .w64 v := by
  apply BitVec.eq_of_getLsbD_eq; intro i hi
  simp only [X86.bswap64, X86.bswap32, bvBswap, BitVec.getLsbD_append, BitVec.getLsbD_extractLsb']
  have hc : i < 8 ∨ (8 ≤ i ∧ i < 16) ∨ (16 ≤ i ∧ i < 24) ∨ (24 ≤ i ∧ i < 32) ∨
    (32 ≤ i ∧ i < 40) ∨ (40 ≤ i ∧ i < 48) ∨ (48 ≤ i ∧ i < 56) ∨ (56 ≤ i ∧ i < 64) := by omega
  rcases hc with h | h | h | h | h | h | h | h <;>
    (repeat first | rw [ite_eq_left_of_eq_true _ _ (eq_true (by omega))]
                  | rw [ite_eq_right_of_eq_false _ _ (eq_false (by omega))]
     repeat rw [decide_eq_true (by omega)]
     simp only [Bool.true_and]
     try (congr 1; omega))

private theorem sshiftRight_msb_mask {n : Nat} (hn : 0 < n) (v : BitVec n) :
    BitVec.sshiftRight v (n - 1) = if v.msb then BitVec.allOnes n else BitVec.ofNat n 0 := by
  have hn0 : ¬ (n ≤ 0) := by omega
  apply BitVec.eq_of_getLsbD_eq; intro i hi
  rw [BitVec.getLsbD_sshiftRight]
  cases hm : v.msb
  · have hlt : n - 1 + i ≥ n ∨ i = 0 := by omega
    rcases hlt with hge | rfl
    · have hnot : ¬ (n - 1 + i < n) := by omega
      simp [hnot, hi]
    · simp only [Nat.add_zero, show n - 1 < n by omega, ↓reduceIte, BitVec.getLsbD_ofNat,
        Nat.zero_testBit, hi, decide_true, Bool.true_and, Bool.false_eq_true]
      rw [← BitVec.msb_eq_getLsbD_last]; simp [hn0, hm]
  · have hlt : n - 1 + i ≥ n ∨ i = 0 := by omega
    rcases hlt with hge | rfl
    · have hnot : ¬ (n - 1 + i < n) := by omega
      simp [hnot, hi]
    · simp only [Nat.add_zero, show n - 1 < n by omega, ↓reduceIte, BitVec.getLsbD_allOnes,
        hi, decide_true]
      rw [← BitVec.msb_eq_getLsbD_last]; simp [hn0, hm]

private theorem bvClz_go_eq_highestSetBitAux {n : Nat} (v : BitVec n) (v64 : BitVec 64)
    (hbits : ∀ j, j < n → v64.getLsbD j = v.getLsbD j) :
    ∀ k, k ≤ n →
      match X86.highestSetBitAux v64 k with
      | none => bvClz.go v k = n
      | some idx => idx < k ∧ bvClz.go v k = n - 1 - idx
  | 0, _ => rfl
  | k + 1, hk => by
      simp only [X86.highestSetBitAux, bvClz.go, hbits k (by omega)]
      cases hv : v.getLsbD k
      · simp only [Bool.false_eq_true, ↓reduceIte]
        have ih := bvClz_go_eq_highestSetBitAux v v64 hbits k (by omega)
        cases h : X86.highestSetBitAux v64 k with
        | none => rw [h] at ih; exact ih
        | some idx => rw [h] at ih; exact ⟨Nat.lt_succ_of_lt ih.1, ih.2⟩
      · exact ⟨Nat.lt_succ_self k, rfl⟩

private theorem highestSetBitAux_eq_none_iff {n : Nat} (v : BitVec n) (v64 : BitVec 64)
    (hbits : ∀ j, j < n → v64.getLsbD j = v.getLsbD j) :
    ∀ k, k ≤ n → (X86.highestSetBitAux v64 k = none ↔ ∀ j, j < k → v.getLsbD j = false)
  | 0, _ => by simp [X86.highestSetBitAux]
  | k + 1, hk => by
      simp only [X86.highestSetBitAux, hbits k (by omega)]
      cases hv : v.getLsbD k
      · simp only [Bool.false_eq_true, ↓reduceIte]
        rw [highestSetBitAux_eq_none_iff v v64 hbits k (by omega)]
        constructor
        · intro h j hj
          rcases Nat.lt_or_eq_of_le (Nat.le_of_lt_succ hj) with hlt | rfl
          · exact h j hlt
          · exact hv
        · intro h j hj; exact h j (Nat.lt_succ_of_lt hj)
      · constructor
        · intro h; cases h
        · intro h; have := h k (Nat.lt_succ_self k); rw [hv] at this; cases this

private theorem highestSetBitAux_zero_iff {n : Nat} (v : BitVec n) (v64 : BitVec 64)
    (hbits : ∀ j, j < n → v64.getLsbD j = v.getLsbD j) :
    X86.highestSetBitAux v64 n = none ↔ v = BitVec.ofNat n 0 := by
  rw [highestSetBitAux_eq_none_iff v v64 hbits n (Nat.le_refl _)]
  constructor
  · intro h; apply BitVec.eq_of_getLsbD_eq; intro j hj; simpa using h j hj
  · intro h j hj; subst h; simp

private theorem bvCtz_go_eq_lowestSetBitAux {n : Nat} (v : BitVec n) (v64 : BitVec 64)
    (hbits : ∀ j, j < n → v64.getLsbD j = v.getLsbD j) :
    ∀ rem, rem ≤ n →
      match X86.lowestSetBitAux v64 n rem with
      | none => bvCtz.go v (n - rem) rem = n
      | some idx => idx < n ∧ bvCtz.go v (n - rem) rem = idx
  | 0, _ => rfl
  | rem + 1, hrem => by
      simp only [X86.lowestSetBitAux, bvCtz.go, hbits (n - (rem + 1)) (by omega)]
      cases hv : v.getLsbD (n - (rem + 1))
      · simp only [Bool.false_eq_true, ↓reduceIte]
        have heq : n - (rem + 1) + 1 = n - rem := by omega
        rw [heq]; exact bvCtz_go_eq_lowestSetBitAux v v64 hbits rem (by omega)
      · exact ⟨by omega, rfl⟩

private theorem lowestSetBitAux_eq_none_iff {n : Nat} (v : BitVec n) (v64 : BitVec 64)
    (hbits : ∀ j, j < n → v64.getLsbD j = v.getLsbD j) :
    ∀ rem, rem ≤ n →
      (X86.lowestSetBitAux v64 n rem = none ↔ ∀ j, n - rem ≤ j → j < n → v.getLsbD j = false)
  | 0, _ => by
      simp only [X86.lowestSetBitAux, Nat.sub_zero, true_iff]
      intro j hge hlt; omega
  | rem + 1, hrem => by
      simp only [X86.lowestSetBitAux, hbits (n - (rem + 1)) (by omega)]
      cases hv : v.getLsbD (n - (rem + 1))
      · simp only [Bool.false_eq_true, ↓reduceIte]
        rw [lowestSetBitAux_eq_none_iff v v64 hbits rem (by omega)]
        constructor
        · intro h j hlo hhi
          by_cases heq : j = n - (rem + 1)
          · subst heq; exact hv
          · exact h j (by omega) hhi
        · intro h j hlo hhi; exact h j (by omega) hhi
      · constructor
        · intro h; cases h
        · intro h; have := h (n - (rem + 1)) (Nat.le_refl _) (by omega); rw [hv] at this; cases this

private theorem lowestSetBitAux_zero_iff {n : Nat} (v : BitVec n) (v64 : BitVec 64)
    (hbits : ∀ j, j < n → v64.getLsbD j = v.getLsbD j) :
    X86.lowestSetBitAux v64 n n = none ↔ v = BitVec.ofNat n 0 := by
  rw [lowestSetBitAux_eq_none_iff v v64 hbits n (Nat.le_refl _), Nat.sub_self]
  constructor
  · intro h; apply BitVec.eq_of_getLsbD_eq; intro j hj; simpa using h j (Nat.zero_le _) hj
  · intro h j _ hj; subst h; simp

private theorem zext32_getLsbD_lt (v : BitVec 32) (j : Nat) (hj : j < 32) :
    (v.zeroExtend 64).getLsbD j = v.getLsbD j := by
  simp [BitVec.zeroExtend, show j < 64 by omega]

private theorem lshr_and_one_ne_zero (a : BitVec 64) {k : Nat} :
    (((a >>> k) &&& 1#64) != 0#64) = a.getLsbD k := by
  have h1 : ∀ i : Fin 64, (1#64)[i.val] = decide (i.val = 0) := by decide
  cases h : a.getLsbD k
  · have hEq : ((a >>> k) &&& 1#64) = 0#64 := by
      ext i hi
      simp [BitVec.getElem_and, BitVec.getElem_ushiftRight, h1 ⟨i, hi⟩]
      intro ha hi0; subst hi0; simp [Nat.add_zero, h] at ha
    simp [hEq]
  · have hNe : ((a >>> k) &&& 1#64) ≠ 0#64 := fun hEq => by
      have h0 := congrArg (fun x => x.getLsbD 0) hEq; simp [h] at h0
    simp [hNe]

/-! ## 3. Memory Forms of `cmovcc` (64/32-bit) & `setcc` (8-bit) -/

public section

/-- L1 op sequence for `cmovcc r64, [base + disp]` (unconditional memory load + branchless select). -/
@[expose] def cmovccReg64MemOps (cc : CondCode) (locMap : X86LocMap) (disp : BitVec 64)
    (vBase vDst : VarId) : List Op :=
  let c := condCodeEval cc locMap
  let n := c.1.length
  c.1 ++ (baseDispOps disp (vBase + n) ++
    [.load .w64 0, .pure (.select (.int .w64)) [c.2 + 3, 0, vDst + n + 3]])

/-- Updated `X86LocMap` for `cmovcc r64, [base + disp]`. -/
@[expose] def cmovccReg64MemLocMap (cc : CondCode) (locMap : X86LocMap) (dst : Reg64) : X86LocMap :=
  setLocMap (shiftLocMap ((condCodeEval cc locMap).1.length + 4) locMap) (.gpr dst) 0

/-- L0 → L1 rule for `cmovcc r64, [base + disp]`: always loads 64 bits from memory, then selects
    the loaded value or old `dst` according to `evalCond cc`. -/
theorem l1_rule_cmovcc_reg64_mem {A : V4Arch X86.SepProp} (ctx : X86L1Ctx A)
    {pc disp : BitVec 64} {bs : List (BitVec 8)} {cc : CondCode} {dst base : Reg64}
    {locMap : X86LocMap} {vBase vDst : VarId}
    (hext : ctx.runCfg.prog.externAt? pc = none) (hpos : 1 ≤ bs.length) (hle15 : bs.length ≤ 15)
    (hdec : X86.decode bs = some (.cmovcc cc .Q64 dst (.mem (baseDispAddr base disp)), bs.length))
    (hFlags : condFlagsOk cc locMap) (hBase : locMap (.gpr base) = some vBase)
    (hDst : locMap (.gpr dst) = some vDst) :
    X86L1StepSim ctx (X86.codeAt pc bs) pc (fun pc' _ _ => pc' = pc + BitVec.ofNat 64 bs.length)
      locMap (cmovccReg64MemLocMap cc locMap dst) (cmovccReg64MemOps cc locMap disp vBase vDst) := by
  intro rb env k _; refine l1_start fun hag => ?_
  rcases wpOps_condCodeEval ctx hag hFlags _ with ⟨xs, hLen, hWp1, hCond⟩
  let c := condCodeEval cc locMap
  let addr := rb.readReg64 base + disp
  rw [cmovccReg64MemOps, wpOps_append_eq, hWp1]
  have hag1 : x86EnvAgrees (shiftLocMap c.1.length locMap) (xs ++ env) rb := by
    rw [← hLen]; exact x86EnvAgrees_push_list hag xs
  have hBase1 : (shiftLocMap c.1.length locMap) (.gpr base) = some (vBase + c.1.length) := by
    simp [shiftLocMap, hBase]
  rw [wpOps_baseDisp ctx hag1 hBase1 disp, wpOps]
  refine X86.Reaches.mono_pre (X86.sepConj_mono_right _ (X86.sepConj_mono_right _ (X86.sepConj_mono_right _ (wpOp_load_x86 ctx _ _ _ _)))) ?_
  simp only [envGet_zero, Val.as64]
  apply reaches_lift_load; intro dq memBs hlen
  let vMem := AsmCore.word64OfBytesLE memBs 0
  let cond := X86.evalCond cc rb.rflags
  let selVal := if cond then vMem else rb.readReg64 dst
  let env1 := .int .w64 vMem :: .int .w64 addr :: .int .w64 disp :: (xs ++ env)
  have hWpSel : wpOps A ctx.lm ctx.envCtx ctx.v4Cfg ctx.ab ctx.onExit
      [.pure (.select (.int .w64)) [c.2 + 3, 0, vDst + c.1.length + 3]] env1 k =
      k ((.int .w64 selVal :: .int .w64 vMem :: .int .w64 addr :: .int .w64 disp :: xs) ++ env) := by
    have hC3 : envGet env1 (c.2 + 3) = .bool cond := by
      simpa [env1, envGet_cons_succ] using hCond
    have hD3 : envGet env1 (vDst + c.1.length + 3) = .int .w64 (rb.readReg64 dst) := by
      have hd := envGet_shift_gpr hag hDst hLen
      simpa [env1, envGet_cons_succ] using hd
    simp only [wpOps_pure_cons, wpOps_nil_eq, CorePureOp.isDiv, envGetList, List.map,
      hC3, envGet_zero, hD3, evalCorePureOp, argAt, List.getD, List.getElem?_cons_zero,
      List.getElem?_cons_succ, Option.getD_some, Val.asBool, List.cons_append, env1]
    cases hC : cond <;> simp [selVal, hC, Val.ty]
  refine ⟨pc + BitVec.ofNat 64 bs.length, rb.writeReg64 dst selVal,
    (.int .w64 selVal :: .int .w64 vMem :: .int .w64 addr :: .int .w64 disp :: xs) ++ env,
    ?_, by simpa [Val.decodeLE, vMem, env1, addr] using X86.Entails.of_eq hWpSel,
    x86EnvAgrees_update_gpr hag (by simp [hLen]) dst selVal rfl, rfl⟩
  refine reaches_strip_agreeExcept (X86.Reaches.step_mem_read (rb' := rb.writeReg64 dst selVal)
    hext hpos hle15 hdec fun s hrun hrip hrb hcan hread => ?_)
  subst hrb
  have hCS : X86.evalCond cc s.rflags = cond := rfl
  have hcan8 : s.mem.canRead (s.readReg64 base + disp) 8 = true := by rwa [hlen] at hcan
  have hread' : ∀ (i : Nat) (hi : i < memBs.length),
      s.mem.read8 (s.readReg64 base + disp + BitVec.ofNat 64 i) = memBs[i]'hi := hread
  cases hC : cond
  · have hEq : (X86Regs.ofState s).writeReg64 dst selVal = X86Regs.ofState s := by
      simpa [selVal, hC] using
        (show (X86Regs.ofState s).writeReg64 dst ((X86Regs.ofState s).readReg64 dst) =
          X86Regs.ofState s by cases dst <;> ext <;> rfl)
    have hQD : (OpSize.Q64 == OpSize.D32) = false := rfl
    rw [hEq]
    (dsimp only [X86.execInstPure, X86.execInstWithSvc]; simp [X86.readRmOperand, X86.readOpSize,
      evalAddr_baseDisp, hcan8, read64_of_memBs hlen hread', hCS, hC, hQD,
      X86.EvalResult.pure, CpuState.setRip, X86Regs.ofState, hrun, hrip])
  · (dsimp only [X86.execInstPure, X86.execInstWithSvc]; simp [X86.readRmOperand, X86.readOpSize,
      evalAddr_baseDisp, hcan8, read64_of_memBs hlen hread', hCS, hC, selVal, vMem,
      CpuState.writeRegSize, CpuState.writeReg64, X86.EvalResult.pure, CpuState.setRip,
      X86Regs.ofState, X86Regs.writeReg64, hrun, hrip])

/-- L1 op sequence for `cmovcc r32, [base + disp]` (unconditional 32-bit load + branchless select
    over zero-extended 32-bit values; zeroes upper 32 bits of `dst` even when `cc` is false). -/
@[expose] def cmovccReg32MemOps (cc : CondCode) (locMap : X86LocMap) (disp : BitVec 64)
    (vBase vDst : VarId) : List Op :=
  let c := condCodeEval cc locMap
  let n := c.1.length
  c.1 ++ (baseDispOps disp (vBase + n) ++
    [ .load .w32 0
    , .pure (.trunc .w64 .w32) [vDst + n + 3]
    , .pure (.select (.int .w32)) [c.2 + 4, 1, 0]
    , .pure (.zext .w32 .w64) [0] ])

/-- Updated `X86LocMap` for `cmovcc r32, [base + disp]`. -/
@[expose] def cmovccReg32MemLocMap (cc : CondCode) (locMap : X86LocMap) (dst : Reg64) : X86LocMap :=
  setLocMap (shiftLocMap ((condCodeEval cc locMap).1.length + 6) locMap) (.gpr dst) 0

/-- L0 → L1 rule for `cmovcc r32, [base + disp]`: always loads 32 bits and always zeroes
    `dst[63:32]` even when `evalCond cc` is false. -/
theorem l1_rule_cmovcc_reg32_mem {A : V4Arch X86.SepProp} (ctx : X86L1Ctx A)
    {pc disp : BitVec 64} {bs : List (BitVec 8)} {cc : CondCode} {dst base : Reg64}
    {locMap : X86LocMap} {vBase vDst : VarId}
    (hext : ctx.runCfg.prog.externAt? pc = none) (hpos : 1 ≤ bs.length) (hle15 : bs.length ≤ 15)
    (hdec : X86.decode bs = some (.cmovcc cc .D32 dst (.mem (baseDispAddr base disp)), bs.length))
    (hFlags : condFlagsOk cc locMap) (hBase : locMap (.gpr base) = some vBase)
    (hDst : locMap (.gpr dst) = some vDst) :
    X86L1StepSim ctx (X86.codeAt pc bs) pc (fun pc' _ _ => pc' = pc + BitVec.ofNat 64 bs.length)
      locMap (cmovccReg32MemLocMap cc locMap dst) (cmovccReg32MemOps cc locMap disp vBase vDst) := by
  intro rb env k _; refine l1_start fun hag => ?_
  rcases wpOps_condCodeEval ctx hag hFlags _ with ⟨xs, hLen, hWp1, hCond⟩
  let c := condCodeEval cc locMap
  let addr := rb.readReg64 base + disp
  rw [cmovccReg32MemOps, wpOps_append_eq, hWp1]
  have hag1 : x86EnvAgrees (shiftLocMap c.1.length locMap) (xs ++ env) rb := by
    rw [← hLen]; exact x86EnvAgrees_push_list hag xs
  have hBase1 : (shiftLocMap c.1.length locMap) (.gpr base) = some (vBase + c.1.length) := by
    simp [shiftLocMap, hBase]
  rw [wpOps_baseDisp ctx hag1 hBase1 disp, wpOps]
  refine X86.Reaches.mono_pre (X86.sepConj_mono_right _ (X86.sepConj_mono_right _ (X86.sepConj_mono_right _ (wpOp_load_x86 ctx _ _ _ _)))) ?_
  simp only [envGet_zero, Val.as64]
  apply reaches_lift_load; intro dq memBs hlen
  let vMem32 := AsmCore.word32OfBytesLE memBs 0
  let vDst32 := (rb.readReg64 dst).truncate 32
  let cond := X86.evalCond cc rb.rflags
  let sel32 := if cond then vMem32 else vDst32
  let sel64 := sel32.zeroExtend 64
  let env1 := .int .w32 vMem32 :: .int .w64 addr :: .int .w64 disp :: (xs ++ env)
  let xsAll : List Val :=
    .int .w64 sel64 :: .int .w32 sel32 :: .int .w32 vDst32 ::
      .int .w32 vMem32 :: .int .w64 addr :: .int .w64 disp :: xs
  have hWpSel : wpOps A ctx.lm ctx.envCtx ctx.v4Cfg ctx.ab ctx.onExit
      [ .pure (.trunc .w64 .w32) [vDst + c.1.length + 3]
      , .pure (.select (.int .w32)) [c.2 + 4, 1, 0]
      , .pure (.zext .w32 .w64) [0] ] env1 k = k (xsAll ++ env) := by
    have hC4 : envGet (.int .w32 vDst32 :: env1) (c.2 + 4) = .bool cond := by
      simpa [env1, envGet_cons_succ] using hCond
    have hD3 : envGet env1 (vDst + c.1.length + 3) = .int .w64 (rb.readReg64 dst) := by
      have hd := envGet_shift_gpr hag hDst hLen
      simpa [env1, envGet_cons_succ] using hd
    simp only [wpOps_pure_cons, wpOps_nil_eq, CorePureOp.isDiv, envGetList, List.map,
      hD3, evalCorePureOp, argAt, List.getD, List.getElem?_cons_zero, List.getElem?_cons_succ,
      Option.getD_some, Val.asInt, ↓reduceDIte, vDst32, hC4, envGet_zero, envGet_cons_succ,
      Val.asBool]
    cases hC : cond <;> simp [sel32, sel64, vDst32, vMem32, hC, Val.ty, xsAll, env1]
  refine ⟨pc + BitVec.ofNat 64 bs.length, rb.writeReg64 dst sel64, xsAll ++ env, ?_,
    by simpa [Val.decodeLE, vMem32, env1, addr] using X86.Entails.of_eq hWpSel,
    x86EnvAgrees_update_gpr hag (by simp [xsAll, hLen]) dst sel64 rfl, rfl⟩
  refine reaches_strip_agreeExcept (X86.Reaches.step_mem_read (rb' := rb.writeReg64 dst sel64)
    hext hpos hle15 hdec fun s hrun hrip hrb hcan hread => ?_)
  subst hrb
  have hCS : X86.evalCond cc s.rflags = cond := rfl
  have hcan4 : s.mem.canRead (s.readReg64 base + disp) 4 = true := by rwa [hlen] at hcan
  have hread' : ∀ (i : Nat) (hi : i < memBs.length),
      s.mem.read8 (s.readReg64 base + disp + BitVec.ofNat 64 i) = memBs[i]'hi := hread
  have htrunc : (vMem32.zeroExtend 64).truncate 32 = vMem32 := by
    apply BitVec.eq_of_getLsbD_eq; intro i hi; simp [BitVec.truncate, BitVec.zeroExtend, hi]
  have hDD : (OpSize.D32 == OpSize.D32) = true := rfl
  cases hC : cond
  · (dsimp only [X86.execInstPure, X86.execInstWithSvc]; simp [X86.readRmOperand, X86.readOpSize,
      evalAddr_baseDisp, hcan4, read32_of_memBs hlen hread', hCS, hC, hDD, sel64, sel32, vDst32,
      CpuState.readReg32, CpuState.writeReg32, X86.EvalResult.pure, CpuState.setRip,
      X86Regs.ofState, X86Regs.readReg64, X86Regs.writeReg64, hrun, hrip,
      BitVec.truncate, BitVec.zeroExtend])
  · (dsimp only [X86.execInstPure, X86.execInstWithSvc]; simp [X86.readRmOperand, X86.readOpSize,
      evalAddr_baseDisp, hcan4, read32_of_memBs hlen hread', hCS, hC, sel64, sel32, vMem32,
      htrunc, CpuState.writeRegSize, CpuState.writeReg32, X86.EvalResult.pure, CpuState.setRip,
      X86Regs.ofState, X86Regs.writeReg64, hrun, hrip])

/-- L1 op sequence for `setcc [base + disp]` (stores `1#8` if `cc` else `0#8`). -/
@[expose] def setccMem8Ops (cc : CondCode) (locMap : X86LocMap) (disp : BitVec 64)
    (vBase : VarId) : List Op :=
  let c := condCodeEval cc locMap
  let n := c.1.length
  c.1 ++ (baseDispOps disp (vBase + n) ++
    [ .pure (.const .w8 1#8) []
    , .pure (.const .w8 0#8) []
    , .pure (.select (.int .w8)) [c.2 + 4, 1, 0]
    , .store .w8 3 0 ])

/-- Updated `X86LocMap` for `setcc [base + disp]`. -/
@[expose] def setccMem8LocMap (cc : CondCode) (locMap : X86LocMap) : X86LocMap :=
  shiftLocMap ((condCodeEval cc locMap).1.length + 5) locMap

/-- L0 → L1 rule for `setcc [base + disp]`. -/
theorem l1_rule_setcc_mem8 {A : V4Arch X86.SepProp} (ctx : X86L1Ctx A)
    {pc disp : BitVec 64} {bs : List (BitVec 8)} {cc : CondCode} {base : Reg64}
    {locMap : X86LocMap} {vBase : VarId}
    (hext : ctx.runCfg.prog.externAt? pc = none) (hpos : 1 ≤ bs.length) (hle15 : bs.length ≤ 15)
    (hdec : X86.decode bs = some (.setcc cc (.mem (baseDispAddr base disp)), bs.length))
    (hFlags : condFlagsOk cc locMap) (hBase : locMap (.gpr base) = some vBase) :
    X86L1StepSim ctx (X86.codeAt pc bs) pc (fun pc' _ _ => pc' = pc + BitVec.ofNat 64 bs.length)
      locMap (setccMem8LocMap cc locMap) (setccMem8Ops cc locMap disp vBase) := by
  intro rb env k _; refine l1_start fun hag => ?_
  rcases wpOps_condCodeEval ctx hag hFlags _ with ⟨xs, hLen, hWp1, hCond⟩
  let c := condCodeEval cc locMap
  let addr := rb.readReg64 base + disp
  let cond := X86.evalCond cc rb.rflags
  let bVal : BitVec 8 := if cond then 1#8 else 0#8
  let xsAll : List Val :=
    .int .w8 bVal :: .int .w8 0#8 :: .int .w8 1#8 :: .int .w64 addr :: .int .w64 disp :: xs
  rw [setccMem8Ops, wpOps_append_eq, hWp1]
  have hag1 : x86EnvAgrees (shiftLocMap c.1.length locMap) (xs ++ env) rb := by
    rw [← hLen]; exact x86EnvAgrees_push_list hag xs
  have hBase1 : (shiftLocMap c.1.length locMap) (.gpr base) = some (vBase + c.1.length) := by
    simp [shiftLocMap, hBase]
  rw [wpOps_baseDisp ctx hag1 hBase1 disp]
  have hwp : wpOps A ctx.lm ctx.envCtx ctx.v4Cfg ctx.ab ctx.onExit
      [ .pure (.const .w8 1#8) [], .pure (.const .w8 0#8) []
      , .pure (.select (.int .w8)) [c.2 + 4, 1, 0], .store .w8 3 0 ]
      (.int .w64 addr :: .int .w64 disp :: (xs ++ env)) k =
      (A.emitLeak ctx.lm (.memWrite addr .w8) ∗ |==> (wpWritable x86IpmLogic addr 1 ∗
        (X86.ptsTo addr .full [bVal] -∗ k (xsAll ++ env)))) := by
    have hC4 : envGet (.int .w8 0#8 :: .int .w8 1#8 :: .int .w64 addr :: .int .w64 disp :: (xs ++ env))
        (c.2 + 4) = .bool cond := by simpa [envGet_cons_succ] using hCond
    simp only [wpOps_pure_cons, CorePureOp.isDiv, envGetList, List.map, hC4, envGet_zero,
      envGet_cons_succ, evalCorePureOp, argAt, List.getD, List.getElem?_cons_zero,
      List.getElem?_cons_succ, Option.getD_some, Val.asBool, Val.ty, 
      ]
    have hSel : (if cond = true then Val.int .w8 1#8 else Val.int .w8 0#8) = .int .w8 bVal := by
      cases hC : cond <;> simp [bVal, hC]
    rw [hSel, wpOps, wpOp_store_x86]
    simp only [envGet_zero, envGet_cons_succ, Val.as64, Val.encodeLE, Val.asInt_int,
      ↓reduceIte, MemW.bytes, wpOps_nil_eq, xsAll, List.cons_append]
  rw [hwp]
  refine reaches_lift_store (bsNew := [bVal]) (rb' := rb)
    (step_mem_write_uninit_det (rb' := rb) hext hpos hle15 hdec rfl (by simp)
      fun s hrun hrip hrb hcan => ?_)
    (by have hL : xsAll.length = c.1.length + 5 := by simp [xsAll, hLen, c]
        rw [setccMem8LocMap, ← hL]; exact x86EnvAgrees_push_list hag xsAll) rfl
  subst hrb
  have hCS : X86.evalCond cc s.rflags = cond := rfl
  have hcan1 : s.mem.canWrite (s.regs.get base + disp) 1 = true := hcan
  have hTrunc : (if cond then 1#64 else 0#64).truncate 8 = bVal := by
    cases hC : cond <;> simp [bVal, hC]
  have hW8 : s.mem.write8 (s.regs.get base + disp) bVal = s.mem.writeBytes (s.regs.get base + disp) [bVal] := rfl
  (dsimp only [X86.execInstPure, X86.execInstWithSvc]; simp [X86.writeRmOperand, X86.writeOpSize,
    evalAddr_baseDisp, hCS, hcan1, hTrunc, hW8, X86.EvalResult.pure, CpuState.readReg64,
    CpuState.setMem, CpuState.setRip, X86Regs.ofState, X86Regs.readReg64, hrun, hrip, addr])

/-! ## 4. Bit Scan (`bsr`, `bsf` 64/32-bit) via Pure Core V4 `.clz`/`.ctz` -/

/-- Updated `X86LocMap` for `bsr`/`bsf` (dst at 5, zf at 6, 5 undef flags at 4..0). -/
@[expose] def bitScanLocMap (n : Nat) (locMap : X86LocMap) (dst : Reg64) : X86LocMap :=
  setLocsMap (shiftLocMap n locMap)
    [ (.gpr dst, 5), (.flag .zf, 6), (.flag .cf, 4), (.flag .of, 3)
    , (.flag .sf, 2), (.flag .af, 1), (.flag .pf, 0) ]

/-- L1 op sequence for `bsr r64, r64` (`dst := if src == 0 then dst else 63 - clz(src)`). -/
@[expose] def bsrReg64Ops (vDst vSrc : VarId) : List Op :=
  [ .pure (.const .w64 0#64) []
  , .pure (.const .w64 63#64) []
  , .pure (.un .clz .w64) [vSrc + 2]
  , .pure (.bin .sub .w64) [1, 0]
  , .pure (.cmp .eq .w64) [vSrc + 4, 3]
  , .pure (.select (.int .w64)) [0, vDst + 5, 1]
  , .undef .bool, .undef .bool, .undef .bool, .undef .bool, .undef .bool ]

/-- L1 op sequence for `bsf r64, r64` (`dst := if src == 0 then dst else ctz(src)`). -/
@[expose] def bsfReg64Ops (vDst vSrc : VarId) : List Op :=
  [ .pure (.const .w64 0#64) []
  , .pure (.un .ctz .w64) [vSrc + 1]
  , .pure (.cmp .eq .w64) [vSrc + 2, 1]
  , .pure (.select (.int .w64)) [0, vDst + 3, 1]
  , .undef .bool, .undef .bool, .undef .bool, .undef .bool, .undef .bool ]

/-- L1 op sequence for `bsr r32, r32` (asserts `src32 ≠ 0` since Intel SDM Footnote 1 leaves
    `dst[63:32]` undefined when `src32 = 0`; pushes 13 values with `dst` at slot 5 and `zf` at 6). -/
@[expose] def bsrReg32Ops (_vDst vSrc : VarId) : List Op :=
  [ .pure (.trunc .w64 .w32) [vSrc]
  , .pure (.const .w32 0#32) []
  , .pure (.cmp .ne .w32) [1, 0]
  , .assert 0
  , .pure (.const .w32 31#32) []
  , .pure (.un .clz .w32) [3]
  , .pure (.bin .sub .w32) [1, 0]
  , .pure (.cmp .eq .w32) [5, 4]
  , .pure (.zext .w32 .w64) [1]
  , .undef .bool, .undef .bool, .undef .bool, .undef .bool, .undef .bool ]

/-- L1 op sequence for `bsf r32, r32` (asserts `src32 ≠ 0` since Intel SDM Footnote 1 leaves
    `dst[63:32]` undefined when `src32 = 0`; pushes 11 values with `dst` at slot 5 and `zf` at 6). -/
@[expose] def bsfReg32Ops (_vDst vSrc : VarId) : List Op :=
  [ .pure (.trunc .w64 .w32) [vSrc]
  , .pure (.const .w32 0#32) []
  , .pure (.cmp .ne .w32) [1, 0]
  , .assert 0
  , .pure (.un .ctz .w32) [2]
  , .pure (.cmp .eq .w32) [3, 2]
  , .pure (.zext .w32 .w64) [1]
  , .undef .bool, .undef .bool, .undef .bool, .undef .bool, .undef .bool ]

end

private theorem wpOps_five_undef_bool {A : V4Arch X86.SepProp} (ctx : X86L1Ctx A)
    (env : List Val) (k : List Val → X86.SepProp) (b1 b2 b3 b4 b5 : Bool) :
    wpOps A ctx.lm ctx.envCtx ctx.v4Cfg ctx.ab ctx.onExit
      [.undef .bool, .undef .bool, .undef .bool, .undef .bool, .undef .bool] env k ⊢
    k (.bool b5 :: .bool b4 :: .bool b3 :: .bool b2 :: .bool b1 :: env) := by
  have h1 := wpOp_undef_inst ctx.hLogic ctx.lm ctx.envCtx ctx.v4Cfg ctx.ab ctx.onExit .bool env
    (fun e1 => wpOps A ctx.lm ctx.envCtx ctx.v4Cfg ctx.ab ctx.onExit
      [.undef .bool, .undef .bool, .undef .bool, .undef .bool] e1 k) (v := .bool b1) rfl
  have h2 := wpOp_undef_inst ctx.hLogic ctx.lm ctx.envCtx ctx.v4Cfg ctx.ab ctx.onExit .bool (.bool b1 :: env)
    (fun e2 => wpOps A ctx.lm ctx.envCtx ctx.v4Cfg ctx.ab ctx.onExit
      [.undef .bool, .undef .bool, .undef .bool] e2 k) (v := .bool b2) rfl
  have h3 := wpOp_undef_inst ctx.hLogic ctx.lm ctx.envCtx ctx.v4Cfg ctx.ab ctx.onExit .bool
    (.bool b2 :: .bool b1 :: env)
    (fun e3 => wpOps A ctx.lm ctx.envCtx ctx.v4Cfg ctx.ab ctx.onExit
      [.undef .bool, .undef .bool] e3 k) (v := .bool b3) rfl
  have h4 := wpOp_undef_inst ctx.hLogic ctx.lm ctx.envCtx ctx.v4Cfg ctx.ab ctx.onExit .bool
    (.bool b3 :: .bool b2 :: .bool b1 :: env)
    (fun e4 => wpOps A ctx.lm ctx.envCtx ctx.v4Cfg ctx.ab ctx.onExit [.undef .bool] e4 k)
    (v := .bool b4) rfl
  have h5 := wpOp_undef_inst ctx.hLogic ctx.lm ctx.envCtx ctx.v4Cfg ctx.ab ctx.onExit .bool
    (.bool b4 :: .bool b3 :: .bool b2 :: .bool b1 :: env) k (v := .bool b5) rfl
  exact X86.Entails.trans h1 (X86.Entails.trans h2 (X86.Entails.trans h3 (X86.Entails.trans h4 h5)))

private theorem x86EnvAgrees_bitScan {locMap : X86LocMap} {env xsBase : List Val}
    {rb rbMid rbF : X86Regs} {dst : Reg64} {n : Nat} {dstVal : BitVec 64} {zfVal : Bool}
    (hag : x86EnvAgrees locMap env rb) (hLen : xsBase.length + 5 = n)
    (hMidDst : rbMid.readReg64 dst = dstVal)
    (hMidGpr : ∀ g, g ≠ dst → rbMid.readReg64 g = rb.readReg64 g)
    (hMidXmm : ∀ x, rbMid.readXmm x = rb.readXmm x)
    (hMidZf : rbMid.rflags.zf = zfVal) (hMidDf : rbMid.rflags.df = rb.rflags.df)
    (hAg : X86Regs.agreeExcept 0#16 X86.bsfBsrUndefFlags rbMid rbF)
    (hHead0 : envGet (xsBase ++ env) 0 = .int .w64 dstVal)
    (hHead1 : envGet (xsBase ++ env) 1 = .bool zfVal)
    (hMidVecHi : ∀ x, rbMid.readYmmHi x = rb.readYmmHi x := by intro _; rfl) :
    x86EnvAgrees (bitScanLocMap n locMap dst)
      ((.bool rbF.rflags.pf :: .bool rbF.rflags.af :: .bool rbF.rflags.sf ::
        .bool rbF.rflags.of :: .bool rbF.rflags.cf :: xsBase) ++ env) rbF := by
  let xs := .bool rbF.rflags.pf :: .bool rbF.rflags.af :: .bool rbF.rflags.sf ::
    .bool rbF.rflags.of :: .bool rbF.rflags.cf :: xsBase
  have hLen' : xs.length = n := by simp [xs, hLen]
  have hSh : x86EnvAgrees (shiftLocMap n locMap) (xs ++ env) rb := by
    rw [← hLen']; exact x86EnvAgrees_push_list hag xs
  refine x86EnvAgrees_setLocs _ (fun l v hm => by
    simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at hm
    rcases hm with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · have hD := x86LocEnv_eq_of_agreeExcept hAg (l := .gpr dst) (by simp [agreeExceptPreservesLoc])
      have h5 : envGet (xs ++ env) 5 = envGet (xsBase ++ env) 0 := rfl
      rw [h5, hHead0]; simpa [x86LocEnv, hMidDst] using hD.symm
    · have hZ := x86LocEnv_eq_of_agreeExcept hAg (l := .flag .zf) (by simp [agreeExceptPreservesLoc, rflagsMaskKills, X86.bsfBsrUndefFlags])
      have h6 : envGet (xs ++ env) 6 = envGet (xsBase ++ env) 1 := rfl
      rw [h6, hHead1]; simpa [x86LocEnv, hMidZf] using hZ.symm
    · rfl
    · rfl
    · rfl
    · rfl
    · rfl) (fun l v hl hNot => by
    rw [x86EnvAgrees_lookup hSh hl]
    cases l with
    | gpr g =>
        have hne : g ≠ dst := fun h => by subst h; exact hNot 5 (by simp)
        simpa [x86LocEnv, hMidGpr g hne] using
          (x86LocEnv_eq_of_agreeExcept hAg (l := .gpr g) (by simp [agreeExceptPreservesLoc])).symm
    | xmm x =>
        simpa [x86LocEnv, hMidXmm x] using
          (x86LocEnv_eq_of_agreeExcept hAg (l := .xmm x) rfl).symm
    | ymmHi x =>
        simpa [x86LocEnv, hMidVecHi x] using
          (x86LocEnv_eq_of_agreeExcept hAg (l := .ymmHi x) rfl).symm
    | flag fl =>
        cases fl with
        | df =>
            simpa [x86LocEnv, hMidDf] using
              (x86LocEnv_eq_of_agreeExcept hAg (l := .flag .df) rfl).symm
        | zf => exact absurd (by simp) (hNot 6)
        | cf => exact absurd (by simp) (hNot 4)
        | of => exact absurd (by simp) (hNot 3)
        | sf => exact absurd (by simp) (hNot 2)
        | af => exact absurd (by simp) (hNot 1)
        | pf => exact absurd (by simp) (hNot 0))

public section

set_option hygiene false in
local macro "bitscan_finish" findExpr:term "," stepSimp:tactic "," dstExpr:term "," idxProof:tactic : tactic =>
  `(tactic| (
    cases hfind : $findExpr with
    | none =>
        have hv0 := hzero.mp hfind
        have hisZ : isZ = true := by simp [isZ, hv0]
        have hdstV : dstV = rb.readReg64 dst := by simp [dstV, hisZ]
        let rb' := rb.setRFlags { rb.rflags with zf := true }
        refine reaches_lift_undef (X86.reaches_step_pure (ug := 0#16) (uf := X86.bsfBsrUndefFlags)
          (rb' := rb') hext hpos hle15 hdec fun s hrun hrip hrb => by
            subst hrb; $stepSimp)
          fun rbF hAg => ⟨_, wpOps_five_undef_bool ctx (xsBase ++ env) k _ _ _ _ _,
            x86EnvAgrees_bitScan (rbMid := rb') hag rfl (by simp [rb', hdstV, X86Regs.readReg64, X86Regs.setRFlags])
              (fun _ _ => rfl) (fun _ => rfl) rfl rfl hAg rfl
              (by simpa [xsBase, envGet_cons_succ, envGet_zero, rb', X86Regs.setRFlags] using hisZ), rfl⟩
    | some idx =>
        have hne0 : _ ≠ _ := fun h => by rw [hzero.mpr h] at hfind; cases hfind
        have hisZ : isZ = false := beq_eq_false_iff_ne.mpr hne0
        $idxProof
        have hdstV : dstV = $dstExpr := by simp [dstV, hisZ, hidxEq]
        let rb' := (rb.writeReg64 dst $dstExpr).setRFlags { rb.rflags with zf := false }
        refine reaches_lift_undef (X86.reaches_step_pure (ug := 0#16) (uf := X86.bsfBsrUndefFlags)
          (rb' := rb') hext hpos hle15 hdec fun s hrun hrip hrb => by
            subst hrb; $stepSimp)
          fun rbF hAg => ⟨_, wpOps_five_undef_bool ctx (xsBase ++ env) k _ _ _ _ _,
            x86EnvAgrees_bitScan (rbMid := rb') hag rfl
              (by simp [rb', hdstV, X86Regs.readReg64, X86Regs.setRFlags, X86Regs.writeReg64, regFile_get_set_eq])
              (fun g hg => by simp [rb', X86Regs.readReg64, X86Regs.setRFlags, X86Regs.writeReg64, regFile_get_set_ne _ hg])
              (fun _ => rfl) rfl rfl hAg rfl
              (by simpa [xsBase, envGet_cons_succ, envGet_zero, rb', X86Regs.setRFlags] using hisZ), rfl⟩))

/-- L0 → L1 rule for `bsr r64, r64` (pure `.clz` + `select` + 5 `.undef .bool`).
    Gated on `ctx.lm = .erased` because `bsr` emits `.nonDit [src]` in `X86.stepEffects` (use `.isaRaw` under `.traced`). -/
theorem l1_rule_bsr_reg64 {A : V4Arch X86.SepProp} (ctx : X86L1Ctx A) (hlm : ctx.lm = .erased)
    {pc : BitVec 64} {bs : List (BitVec 8)} {dst src : Reg64} {locMap : X86LocMap}
    {vDst vSrc : VarId}
    (hext : ctx.runCfg.prog.externAt? pc = none) (hpos : 1 ≤ bs.length) (hle15 : bs.length ≤ 15)
    (hdec : X86.decode bs = some (.bsr .Q64 dst (.reg src), bs.length))
    (hDst : locMap (.gpr dst) = some vDst) (hSrc : locMap (.gpr src) = some vSrc) :
    X86L1StepSim ctx (X86.codeAt pc bs) pc (fun pc' _ _ => pc' = pc + BitVec.ofNat 64 bs.length)
      locMap (bitScanLocMap 11 locMap dst) (bsrReg64Ops vDst vSrc) := by
  have _ := hlm
  intro rb env k _; refine l1_start fun hag => ?_
  let v := rb.readReg64 src; let clzV := BitVec.ofNat 64 (bvClz v); let idxV := 63#64 - clzV
  let isZ := v == 0#64; let dstV := if isZ then rb.readReg64 dst else idxV
  let xsBase : List Val := [.int .w64 dstV, .bool isZ, .int .w64 idxV, .int .w64 clzV, .int .w64 63#64, .int .w64 0#64]
  rw [show wpOps A ctx.lm ctx.envCtx ctx.v4Cfg ctx.ab ctx.onExit (bsrReg64Ops vDst vSrc) env k =
      wpOps A ctx.lm ctx.envCtx ctx.v4Cfg ctx.ab ctx.onExit [.undef .bool, .undef .bool, .undef .bool, .undef .bool, .undef .bool] (xsBase ++ env) k by
    simp only [bsrReg64Ops, wpOps_pure_cons, CorePureOp.isDiv, envGetList, List.map, envGet_cons_succ, envGet_zero,
      x86EnvAgrees_lookup_gpr hag hSrc, x86EnvAgrees_lookup_gpr hag hDst, evalCorePureOp, evalUnOp, evalBinOp, evalCmpPred,
      argAt, List.getD, List.getElem?_cons_zero, List.getElem?_cons_succ, Option.getD_some, Val.asInt, Val.asBool, List.cons_append, xsBase, v, clzV, idxV, isZ]
    cases hZ : (rb.readReg64 src == 0#64) <;> simp [dstV, isZ, v, clzV, idxV, hZ, Val.ty]]
  have hclz := bvClz_go_eq_highestSetBitAux v v (fun _ _ => rfl) 64 (Nat.le_refl _)
  have hzero := highestSetBitAux_zero_iff v v (fun _ _ => rfl)
  bitscan_finish (X86.highestSetBitAux v 64),
    (have hfind' : X86.highestSetBitAux (s.regs.get src) 64 = _ := hfind
     (dsimp only [X86.execInstPure, X86.execInstWithSvc]; simp [X86.evalBitScan, X86.readRmOperand, CpuState.readRegSize, CpuState.readReg64,
       CpuState.writeRegSize, OpSize.bits, hfind', rb', hrun, hrip, X86Regs.ofState, X86Regs.writeReg64, X86Regs.setRFlags, CpuState.writeReg64, CpuState.setRFlags, CpuState.setRip])),
    (BitVec.ofNat 64 idx),
    (rw [hfind] at hclz
     have hidxEq : idxV = BitVec.ofNat 64 idx := by
       simp only [idxV, clzV, bvClz, hclz.2]; apply BitVec.eq_of_toNat_eq; simp only [BitVec.toNat_sub, BitVec.toNat_ofNat]; have hlt := hclz.1; omega)

/-- L0 → L1 rule for `bsf r64, r64` (pure `.ctz` + `select` + 5 `.undef .bool`).
    Gated on `ctx.lm = .erased` because `bsf` emits `.nonDit [src]` in `X86.stepEffects` (use `l1_rule_bsf_reg64` / `.isaRaw rawBsf64` under `.traced`). -/
theorem l1_rule_bsf_reg64_pure {A : V4Arch X86.SepProp} (ctx : X86L1Ctx A) (hlm : ctx.lm = .erased)
    {pc : BitVec 64} {bs : List (BitVec 8)} {dst src : Reg64} {locMap : X86LocMap}
    {vDst vSrc : VarId}
    (hext : ctx.runCfg.prog.externAt? pc = none) (hpos : 1 ≤ bs.length) (hle15 : bs.length ≤ 15)
    (hdec : X86.decode bs = some (.bsf .Q64 dst (.reg src), bs.length))
    (hDst : locMap (.gpr dst) = some vDst) (hSrc : locMap (.gpr src) = some vSrc) :
    X86L1StepSim ctx (X86.codeAt pc bs) pc (fun pc' _ _ => pc' = pc + BitVec.ofNat 64 bs.length)
      locMap (bitScanLocMap 9 locMap dst) (bsfReg64Ops vDst vSrc) := by
  have _ := hlm
  intro rb env k _; refine l1_start fun hag => ?_
  let v := rb.readReg64 src; let ctzV := BitVec.ofNat 64 (bvCtz v)
  let isZ := v == 0#64; let dstV := if isZ then rb.readReg64 dst else ctzV
  let xsBase : List Val := [.int .w64 dstV, .bool isZ, .int .w64 ctzV, .int .w64 0#64]
  rw [show wpOps A ctx.lm ctx.envCtx ctx.v4Cfg ctx.ab ctx.onExit (bsfReg64Ops vDst vSrc) env k =
      wpOps A ctx.lm ctx.envCtx ctx.v4Cfg ctx.ab ctx.onExit [.undef .bool, .undef .bool, .undef .bool, .undef .bool, .undef .bool] (xsBase ++ env) k by
    simp only [bsfReg64Ops, wpOps_pure_cons, CorePureOp.isDiv, envGetList, List.map, envGet_cons_succ, envGet_zero,
      x86EnvAgrees_lookup_gpr hag hSrc, x86EnvAgrees_lookup_gpr hag hDst, evalCorePureOp, evalUnOp, evalCmpPred,
      argAt, List.getD, List.getElem?_cons_zero, List.getElem?_cons_succ, Option.getD_some, Val.asInt, Val.asBool, List.cons_append, xsBase, v, ctzV, isZ]
    cases hZ : (rb.readReg64 src == 0#64) <;> simp [dstV, isZ, v, ctzV, hZ, Val.ty]]
  have hctz := bvCtz_go_eq_lowestSetBitAux v v (fun _ _ => rfl) 64 (Nat.le_refl _)
  have hzero := lowestSetBitAux_zero_iff v v (fun _ _ => rfl)
  bitscan_finish (X86.lowestSetBitAux v 64 64),
    (have hfind' : X86.lowestSetBitAux (s.regs.get src) 64 64 = _ := hfind
     (dsimp only [X86.execInstPure, X86.execInstWithSvc]; simp [X86.evalBitScan, X86.readRmOperand, CpuState.readRegSize, CpuState.readReg64,
       CpuState.writeRegSize, OpSize.bits, hfind', rb', hrun, hrip, X86Regs.ofState, X86Regs.writeReg64, X86Regs.setRFlags, CpuState.writeReg64, CpuState.setRFlags, CpuState.setRip])),
    (BitVec.ofNat 64 idx),
    (rw [hfind] at hctz; have hidxEq : ctzV = BitVec.ofNat 64 idx := by simp [ctzV, bvCtz, hctz.2])

/-- L0 → L1 rule for `bsr r32, r32`. Gated on `ctx.lm = .erased` (`.nonDit [src]` in `X86.stepEffects`). -/
theorem l1_rule_bsr_reg32 {A : V4Arch X86.SepProp} (ctx : X86L1Ctx A) (hlm : ctx.lm = .erased)
    {pc : BitVec 64} {bs : List (BitVec 8)} {dst src : Reg64} {locMap : X86LocMap}
    {vDst vSrc : VarId}
    (hext : ctx.runCfg.prog.externAt? pc = none) (hpos : 1 ≤ bs.length) (hle15 : bs.length ≤ 15)
    (hdec : X86.decode bs = some (.bsr .D32 dst (.reg src), bs.length))
    (_hDst : locMap (.gpr dst) = some vDst) (hSrc : locMap (.gpr src) = some vSrc) :
    X86L1StepSim ctx (X86.codeAt pc bs) pc (fun pc' _ _ => pc' = pc + BitVec.ofNat 64 bs.length)
      locMap (bitScanLocMap 13 locMap dst) (bsrReg32Ops vDst vSrc) := by
  have _ := hlm
  intro rb env k _; refine l1_start fun hag => ?_
  let v32 := (rb.readReg64 src).truncate 32
  have hclz := bvClz_go_eq_highestSetBitAux v32 (v32.zeroExtend 64) (zext32_getLsbD_lt v32) 32 (Nat.le_refl _)
  have hzero := highestSetBitAux_zero_iff v32 (v32.zeroExtend 64) (zext32_getLsbD_lt v32)
  cases hfind : X86.highestSetBitAux (v32.zeroExtend 64) 32 with
  | none =>
      have hv0 : v32 = 0#32 := hzero.mp hfind
      have hFalse : wpOps A ctx.lm ctx.envCtx ctx.v4Cfg ctx.ab ctx.onExit (bsrReg32Ops vDst vSrc) env k ⊢ ⌜False⌝ := by
        simp only [bsrReg32Ops, wpOps_pure_cons, CorePureOp.isDiv, envGetList, List.map,
          envGet_cons_succ, envGet_zero, x86EnvAgrees_lookup_gpr hag hSrc, evalCorePureOp,
          evalCmpPred, argAt, List.getD, List.getElem?_cons_zero, List.getElem?_cons_succ,
          Option.getD_some, Val.asInt, ↓reduceDIte, show (rb.readReg64 src).truncate 32 = 0#32 from hv0,
          bne_self_eq_false]
        simp only [wpOps, wpOp, envGet_zero, Val.asBool]
        rw [ctx.hLogic]
        exact X86.Entails.trans (X86.sepConj_elim_left _ _)
          (X86.pure_elim fun h : false = true => False.elim (Bool.noConfusion h))
      exact X86.Reaches.mono_pre
        (X86.Entails.trans
          (by sep_perm : _ ⊢ (wpOps A ctx.lm ctx.envCtx ctx.v4Cfg ctx.ab ctx.onExit (bsrReg32Ops vDst vSrc) env k ∗
            (X86.codeAt pc bs ∗ X86.regsOwn rb ∗ A.ditInv ctx.lm)))
          (X86.sepConj_mono_left _ hFalse))
        (X86.Reaches.pure_left False.elim)
  | some idx =>
      have hne0 : v32 ≠ 0#32 := fun h => by rw [hzero.mpr h] at hfind; cases hfind
      have hneB : (v32 != 0#32) = true := bne_iff_ne.mpr hne0
      have hisZ : (v32 == 0#32) = false := beq_eq_false_iff_ne.mpr hne0
      rw [hfind] at hclz
      let clz32 := BitVec.ofNat 32 (bvClz v32)
      let idx32 := 31#32 - clz32
      let idx64 := idx32.zeroExtend 64
      have hidxEq : idx64 = ((BitVec.ofNat 64 idx).truncate 32).zeroExtend 64 := by
        simp only [idx64, idx32, clz32, bvClz, hclz.2]; apply BitVec.eq_of_toNat_eq
        simp only [BitVec.zeroExtend, BitVec.truncate, BitVec.toNat_setWidth, BitVec.toNat_sub, BitVec.toNat_ofNat]
        have hlt := hclz.1; omega
      let xsBase : List Val := [.int .w64 idx64, .bool false, .int .w32 idx32, .int .w32 clz32,
        .int .w32 31#32, .bool true, .int .w32 0#32, .int .w32 v32]
      have hWpBase : wpOps A ctx.lm ctx.envCtx ctx.v4Cfg ctx.ab ctx.onExit (bsrReg32Ops vDst vSrc) env k ⊢
          wpOps A ctx.lm ctx.envCtx ctx.v4Cfg ctx.ab ctx.onExit
            [.undef .bool, .undef .bool, .undef .bool, .undef .bool, .undef .bool] (xsBase ++ env) k := by
        simp only [bsrReg32Ops, wpOps_pure_cons, CorePureOp.isDiv, envGetList, List.map,
          envGet_cons_succ, envGet_zero, x86EnvAgrees_lookup_gpr hag hSrc, evalCorePureOp,
          evalCmpPred, argAt, List.getD, List.getElem?_cons_zero, List.getElem?_cons_succ,
          Option.getD_some, Val.asInt, ↓reduceDIte, show (rb.readReg64 src).truncate 32 = v32 from rfl,
          hneB]
        simp only [wpOps, wpOp, envGet_zero, Val.asBool]
        rw [ctx.hLogic]
        refine X86.Entails.trans (X86.sepConj_elim_right _ _) ?_
        simp only [envGetList, List.map, envGet_cons_succ,
          envGet_zero, evalCorePureOp, evalUnOp, evalBinOp, evalCmpPred, argAt, List.getD,
          List.getElem?_cons_zero, List.getElem?_cons_succ, Option.getD_some, Val.asInt, ↓reduceDIte,
          hisZ, List.cons_append, xsBase, v32, clz32, idx32, idx64]
        exact X86.Entails.refl _
      let rb' := (rb.writeReg64 dst (((BitVec.ofNat 64 idx).truncate 32).zeroExtend 64)).setRFlags { rb.rflags with zf := false }
      have hStep : X86.Reaches ctx.runCfg pc (X86.codeAt pc bs ∗ X86.regsOwn rb)
          (fun pc' => ⌜pc' = pc + BitVec.ofNat 64 bs.length⌝ ∗
            ∃ₛ rbFinal : X86Regs, ⌜X86Regs.agreeExcept 0#16 X86.bsfBsrUndefFlags rb' rbFinal⌝ ∗ X86.regsOwn rbFinal) := by
        refine X86.Reaches.step_pure_agree hext hpos hle15 hdec fun s hrun hrip hrb => ?_
        subst hrb
        have hfind' : X86.highestSetBitAux (BitVec.setWidth 64 (BitVec.setWidth 32 (s.regs.get src))) 32 = some idx := hfind
        dsimp only [X86.execInstPure, X86.execInstWithSvc]
        simp only [X86.evalBitScan, X86.readRmOperand, CpuState.readRegSize, CpuState.readReg32,
          CpuState.writeRegSize, CpuState.writeReg32, OpSize.bits, ↓reduceIte,
          BitVec.truncate, BitVec.zeroExtend, hfind', CpuState.setRFlags, CpuState.setRip,
          hrun, hrip]
        refine ⟨trivial, trivial, trivial, trivial, trivial, trivial, fun s' hag' => ?_⟩
        rcases hag' with ⟨hagGpr, hagXmm, hagVecHi, _, _, hagFlg, hagMx, _, _, _, _, _, _⟩
        exact ⟨X86.RegFile.agreeExcept_of_agreeExceptMask_zero hagGpr, hagXmm, hagFlg, hagMx, hagVecHi⟩
      refine reaches_lift_undef hStep fun rbF hAg =>
        ⟨_, X86.Entails.trans hWpBase (wpOps_five_undef_bool ctx (xsBase ++ env) k _ _ _ _ _),
          x86EnvAgrees_bitScan (rbMid := rb') hag rfl
            (by simp [rb', hidxEq, X86Regs.readReg64, X86Regs.setRFlags, X86Regs.writeReg64, regFile_get_set_eq])
            (fun g hg => by simp [rb', X86Regs.readReg64, X86Regs.setRFlags, X86Regs.writeReg64, regFile_get_set_ne _ hg])
            (fun _ => rfl) rfl rfl hAg rfl
            (by simp [xsBase, rb', X86Regs.setRFlags]), rfl⟩

/-- L0 → L1 rule for `bsf r32, r32`. Gated on `ctx.lm = .erased` (`.nonDit [src]` in `X86.stepEffects`). -/
theorem l1_rule_bsf_reg32 {A : V4Arch X86.SepProp} (ctx : X86L1Ctx A) (hlm : ctx.lm = .erased)
    {pc : BitVec 64} {bs : List (BitVec 8)} {dst src : Reg64} {locMap : X86LocMap}
    {vDst vSrc : VarId}
    (hext : ctx.runCfg.prog.externAt? pc = none) (hpos : 1 ≤ bs.length) (hle15 : bs.length ≤ 15)
    (hdec : X86.decode bs = some (.bsf .D32 dst (.reg src), bs.length))
    (_hDst : locMap (.gpr dst) = some vDst) (hSrc : locMap (.gpr src) = some vSrc) :
    X86L1StepSim ctx (X86.codeAt pc bs) pc (fun pc' _ _ => pc' = pc + BitVec.ofNat 64 bs.length)
      locMap (bitScanLocMap 11 locMap dst) (bsfReg32Ops vDst vSrc) := by
  have _ := hlm
  intro rb env k _; refine l1_start fun hag => ?_
  let v32 := (rb.readReg64 src).truncate 32
  have hctz := bvCtz_go_eq_lowestSetBitAux v32 (v32.zeroExtend 64) (zext32_getLsbD_lt v32) 32 (Nat.le_refl _)
  have hzero := lowestSetBitAux_zero_iff v32 (v32.zeroExtend 64) (zext32_getLsbD_lt v32)
  cases hfind : X86.lowestSetBitAux (v32.zeroExtend 64) 32 32 with
  | none =>
      have hv0 : v32 = 0#32 := hzero.mp hfind
      have hFalse : wpOps A ctx.lm ctx.envCtx ctx.v4Cfg ctx.ab ctx.onExit (bsfReg32Ops vDst vSrc) env k ⊢ ⌜False⌝ := by
        simp only [bsfReg32Ops, wpOps_pure_cons, CorePureOp.isDiv, envGetList, List.map,
          envGet_cons_succ, envGet_zero, x86EnvAgrees_lookup_gpr hag hSrc, evalCorePureOp,
          evalCmpPred, argAt, List.getD, List.getElem?_cons_zero, List.getElem?_cons_succ,
          Option.getD_some, Val.asInt, ↓reduceDIte, show (rb.readReg64 src).truncate 32 = 0#32 from hv0,
          bne_self_eq_false]
        simp only [wpOps, wpOp, envGet_zero, Val.asBool]
        rw [ctx.hLogic]
        exact X86.Entails.trans (X86.sepConj_elim_left _ _)
          (X86.pure_elim fun h : false = true => False.elim (Bool.noConfusion h))
      exact X86.Reaches.mono_pre
        (X86.Entails.trans
          (by sep_perm : _ ⊢ (wpOps A ctx.lm ctx.envCtx ctx.v4Cfg ctx.ab ctx.onExit (bsfReg32Ops vDst vSrc) env k ∗
            (X86.codeAt pc bs ∗ X86.regsOwn rb ∗ A.ditInv ctx.lm)))
          (X86.sepConj_mono_left _ hFalse))
        (X86.Reaches.pure_left False.elim)
  | some idx =>
      have hne0 : v32 ≠ 0#32 := fun h => by rw [hzero.mpr h] at hfind; cases hfind
      have hneB : (v32 != 0#32) = true := bne_iff_ne.mpr hne0
      have hisZ : (v32 == 0#32) = false := beq_eq_false_iff_ne.mpr hne0
      rw [hfind] at hctz
      let ctz32 := BitVec.ofNat 32 (bvCtz v32)
      let ctz64 := ctz32.zeroExtend 64
      have hidxEq : ctz64 = ((BitVec.ofNat 64 idx).truncate 32).zeroExtend 64 := by
        simp only [ctz64, ctz32, bvCtz, hctz.2]; apply BitVec.eq_of_toNat_eq
        simp only [BitVec.zeroExtend, BitVec.truncate, BitVec.toNat_setWidth, BitVec.toNat_ofNat]
        have hlt := hctz.1; omega
      let xsBase : List Val := [.int .w64 ctz64, .bool false, .int .w32 ctz32,
        .bool true, .int .w32 0#32, .int .w32 v32]
      have hWpBase : wpOps A ctx.lm ctx.envCtx ctx.v4Cfg ctx.ab ctx.onExit (bsfReg32Ops vDst vSrc) env k ⊢
          wpOps A ctx.lm ctx.envCtx ctx.v4Cfg ctx.ab ctx.onExit
            [.undef .bool, .undef .bool, .undef .bool, .undef .bool, .undef .bool] (xsBase ++ env) k := by
        simp only [bsfReg32Ops, wpOps_pure_cons, CorePureOp.isDiv, envGetList, List.map,
          envGet_cons_succ, envGet_zero, x86EnvAgrees_lookup_gpr hag hSrc, evalCorePureOp,
          evalCmpPred, argAt, List.getD, List.getElem?_cons_zero, List.getElem?_cons_succ,
          Option.getD_some, Val.asInt, ↓reduceDIte, show (rb.readReg64 src).truncate 32 = v32 from rfl,
          hneB]
        simp only [wpOps, wpOp, envGet_zero, Val.asBool]
        rw [ctx.hLogic]
        refine X86.Entails.trans (X86.sepConj_elim_right _ _) ?_
        simp only [envGetList, List.map, envGet_cons_succ,
          envGet_zero, evalCorePureOp, evalUnOp, evalCmpPred, argAt, List.getD,
          List.getElem?_cons_zero, List.getElem?_cons_succ, Option.getD_some, Val.asInt, ↓reduceDIte,
          hisZ, List.cons_append, xsBase, v32, ctz32, ctz64]
        exact X86.Entails.refl _
      let rb' := (rb.writeReg64 dst (((BitVec.ofNat 64 idx).truncate 32).zeroExtend 64)).setRFlags { rb.rflags with zf := false }
      have hStep : X86.Reaches ctx.runCfg pc (X86.codeAt pc bs ∗ X86.regsOwn rb)
          (fun pc' => ⌜pc' = pc + BitVec.ofNat 64 bs.length⌝ ∗
            ∃ₛ rbFinal : X86Regs, ⌜X86Regs.agreeExcept 0#16 X86.bsfBsrUndefFlags rb' rbFinal⌝ ∗ X86.regsOwn rbFinal) := by
        refine X86.Reaches.step_pure_agree hext hpos hle15 hdec fun s hrun hrip hrb => ?_
        subst hrb
        have hfind' : X86.lowestSetBitAux (BitVec.setWidth 64 (BitVec.setWidth 32 (s.regs.get src))) 32 32 = some idx := hfind
        dsimp only [X86.execInstPure, X86.execInstWithSvc]
        simp only [X86.evalBitScan, X86.readRmOperand, CpuState.readRegSize, CpuState.readReg32,
          CpuState.writeRegSize, CpuState.writeReg32, OpSize.bits, Bool.false_eq_true, ↓reduceIte,
          BitVec.truncate, BitVec.zeroExtend, hfind', CpuState.setRFlags, CpuState.setRip,
          hrun, hrip]
        refine ⟨trivial, trivial, trivial, trivial, trivial, trivial, fun s' hag' => ?_⟩
        rcases hag' with ⟨hagGpr, hagXmm, hagVecHi, _, _, hagFlg, hagMx, _, _, _, _, _, _⟩
        exact ⟨X86.RegFile.agreeExcept_of_agreeExceptMask_zero hagGpr, hagXmm, hagFlg, hagMx, hagVecHi⟩
      refine reaches_lift_undef hStep fun rbF hAg =>
        ⟨_, X86.Entails.trans hWpBase (wpOps_five_undef_bool ctx (xsBase ++ env) k _ _ _ _ _),
          x86EnvAgrees_bitScan (rbMid := rb') hag rfl
            (by simp [rb', hidxEq, X86Regs.readReg64, X86Regs.setRFlags, X86Regs.writeReg64, regFile_get_set_eq])
            (fun g hg => by simp [rb', X86Regs.readReg64, X86Regs.setRFlags, X86Regs.writeReg64, regFile_get_set_ne _ hg])
            (fun _ => rfl) rfl rfl hAg rfl
            (by simp [xsBase, rb', X86Regs.setRFlags]), rfl⟩

/-! ## 5. Byte Swap (`bswap`) & Sign Extension (`cdqe`, `cdq`, `cqo`) -/

/-- L0 → L1 rule for `bswap r64`. -/
theorem l1_rule_bswap_reg64 {A : V4Arch X86.SepProp} (ctx : X86L1Ctx A)
    {pc : BitVec 64} {bs : List (BitVec 8)} {dst : Reg64} {locMap : X86LocMap} {vDst : VarId}
    (hext : ctx.runCfg.prog.externAt? pc = none) (hpos : 1 ≤ bs.length) (hle15 : bs.length ≤ 15)
    (hdec : X86.decode bs = some (.bswap .Q64 dst, bs.length)) (hDst : locMap (.gpr dst) = some vDst) :
    X86L1StepSim ctx (X86.codeAt pc bs) pc (fun pc' _ _ => pc' = pc + BitVec.ofNat 64 bs.length)
      locMap (setLocMap (shiftLocMap 1 locMap) (.gpr dst) 0) [.pure (.un .bswap .w64) [vDst]] := by
  intro rb env k _; refine l1_start fun hag => ?_
  let v := X86.bswap64 (rb.readReg64 dst)
  rw [show wpOps A ctx.lm ctx.envCtx ctx.v4Cfg ctx.ab ctx.onExit [.pure (.un .bswap .w64) [vDst]] env k =
      k (.int .w64 v :: ([] ++ env)) by
    simp only [wpOps_pure_cons, wpOps_nil_eq, CorePureOp.isDiv, envGetList, List.map,
      x86EnvAgrees_lookup_gpr hag hDst, evalCorePureOp, evalUnOp, argAt, List.getD,
      List.getElem?_cons_zero, Option.getD_some, asInt_int, bswap64_eq_bvBswap, List.nil_append, v]]
  refine reaches_lift_det (X86.reaches_step_pure_det (rb' := rb.writeReg64 dst v) hext hpos hle15 hdec
    fun s hrun hrip hrb => by
      subst hrb
      (dsimp only [X86.execInstPure, X86.execInstWithSvc]; simp [X86.EvalResult.pure, CpuState.writeReg64,
        CpuState.readReg64, CpuState.setRip, X86Regs.ofState, X86Regs.readReg64, X86Regs.writeReg64,
        hrun, hrip, v]))
    (x86EnvAgrees_writeReg64 hag dst v) rfl

/-- L0 → L1 rule for `bswap r32` (zero-extends 32-bit swapped result to 64 bits). -/
theorem l1_rule_bswap_reg32 {A : V4Arch X86.SepProp} (ctx : X86L1Ctx A)
    {pc : BitVec 64} {bs : List (BitVec 8)} {dst : Reg64} {locMap : X86LocMap} {vDst : VarId}
    (hext : ctx.runCfg.prog.externAt? pc = none) (hpos : 1 ≤ bs.length) (hle15 : bs.length ≤ 15)
    (hdec : X86.decode bs = some (.bswap .D32 dst, bs.length)) (hDst : locMap (.gpr dst) = some vDst) :
    X86L1StepSim ctx (X86.codeAt pc bs) pc (fun pc' _ _ => pc' = pc + BitVec.ofNat 64 bs.length)
      locMap (setLocMap (shiftLocMap 3 locMap) (.gpr dst) 0)
      [.pure (.trunc .w64 .w32) [vDst], .pure (.un .bswap .w32) [0], .pure (.zext .w32 .w64) [0]] := by
  intro rb env k _; refine l1_start fun hag => ?_
  let a32 := (rb.readReg64 dst).truncate 32
  let s32 := X86.bswap32 a32
  let v := s32.zeroExtend 64
  rw [show wpOps A ctx.lm ctx.envCtx ctx.v4Cfg ctx.ab ctx.onExit
      [.pure (.trunc .w64 .w32) [vDst], .pure (.un .bswap .w32) [0], .pure (.zext .w32 .w64) [0]] env k =
      k (.int .w64 v :: ([.int .w32 s32, .int .w32 a32] ++ env)) by
    simp only [wpOps_pure_cons, wpOps_nil_eq, CorePureOp.isDiv, envGetList, List.map, envGet_zero,
      x86EnvAgrees_lookup_gpr hag hDst, evalCorePureOp, evalUnOp, argAt, List.getD,
      List.getElem?_cons_zero, Option.getD_some, Val.asInt, ↓reduceDIte, bswap32_eq_bvBswap,
      List.cons_append, List.nil_append, a32, s32, v]]
  refine reaches_lift_det (X86.reaches_step_pure_det (rb' := rb.writeReg64 dst v) hext hpos hle15 hdec
    fun s hrun hrip hrb => by
      subst hrb
      (dsimp only [X86.execInstPure, X86.execInstWithSvc]; simp [X86.EvalResult.pure, CpuState.writeReg32,
        CpuState.readReg32, CpuState.setRip, X86Regs.ofState, X86Regs.readReg64, X86Regs.writeReg64,
        hrun, hrip, a32, s32, v]))
    (x86EnvAgrees_writeReg64 hag dst v) rfl

/-- L0 → L1 rule for `cdqe` (`rax := sext32->64 (eax)`). -/
theorem l1_rule_cdqe {A : V4Arch X86.SepProp} (ctx : X86L1Ctx A)
    {pc : BitVec 64} {bs : List (BitVec 8)} {locMap : X86LocMap} {vRax : VarId}
    (hext : ctx.runCfg.prog.externAt? pc = none) (hpos : 1 ≤ bs.length) (hle15 : bs.length ≤ 15)
    (hdec : X86.decode bs = some (.signExt .cdqe, bs.length)) (hRax : locMap (.gpr .rax) = some vRax) :
    X86L1StepSim ctx (X86.codeAt pc bs) pc (fun pc' _ _ => pc' = pc + BitVec.ofNat 64 bs.length)
      locMap (setLocMap (shiftLocMap 2 locMap) (.gpr .rax) 0)
      [.pure (.trunc .w64 .w32) [vRax], .pure (.sext .w32 .w64) [0]] := by
  intro rb env k _; refine l1_start fun hag => ?_
  let a32 := (rb.readReg64 .rax).truncate 32
  let v := a32.signExtend 64
  rw [show wpOps A ctx.lm ctx.envCtx ctx.v4Cfg ctx.ab ctx.onExit
      [.pure (.trunc .w64 .w32) [vRax], .pure (.sext .w32 .w64) [0]] env k =
      k (.int .w64 v :: ([.int .w32 a32] ++ env)) by
    simp only [wpOps_pure_cons, wpOps_nil_eq, CorePureOp.isDiv, envGetList, List.map, envGet_zero,
      x86EnvAgrees_lookup_gpr hag hRax, evalCorePureOp, argAt, List.getD, List.getElem?_cons_zero,
      Option.getD_some, Val.asInt, ↓reduceDIte, List.cons_append, List.nil_append, a32, v]]
  refine reaches_lift_det (X86.reaches_step_pure_det (rb' := rb.writeReg64 .rax v) hext hpos hle15 hdec
    fun s hrun hrip hrb => by
      subst hrb
      (dsimp only [X86.execInstPure, X86.execInstWithSvc]; simp [X86.EvalResult.pure, CpuState.readReg32,
        CpuState.writeReg64, CpuState.setRip, X86Regs.ofState, X86Regs.readReg64, X86Regs.writeReg64,
        hrun, hrip, a32, v]))
    (x86EnvAgrees_writeReg64 hag .rax v) rfl

/-- L0 → L1 rule for `cdq` (`rdx := zext32->64 (eax >>s 31)`). -/
theorem l1_rule_cdq {A : V4Arch X86.SepProp} (ctx : X86L1Ctx A)
    {pc : BitVec 64} {bs : List (BitVec 8)} {locMap : X86LocMap} {vRax : VarId}
    (hext : ctx.runCfg.prog.externAt? pc = none) (hpos : 1 ≤ bs.length) (hle15 : bs.length ≤ 15)
    (hdec : X86.decode bs = some (.signExt .cdq, bs.length)) (hRax : locMap (.gpr .rax) = some vRax) :
    X86L1StepSim ctx (X86.codeAt pc bs) pc (fun pc' _ _ => pc' = pc + BitVec.ofNat 64 bs.length)
      locMap (setLocMap (shiftLocMap 4 locMap) (.gpr .rdx) 0)
      [ .pure (.trunc .w64 .w32) [vRax], .pure (.const .w32 31#32) []
      , .pure (.bin .ashr .w32) [1, 0], .pure (.zext .w32 .w64) [0] ] := by
  intro rb env k _; refine l1_start fun hag => ?_
  let a32 := (rb.readReg64 .rax).truncate 32
  let m32 := if a32.msb then 0xffffffff#32 else 0#32
  let v := m32.zeroExtend 64
  have hsh : BitVec.sshiftRight a32 31 = m32 := by
    have h := sshiftRight_msb_mask (n := 32) (by decide) a32
    have hAll : BitVec.allOnes 32 = 0xffffffff#32 := rfl
    simpa [m32, hAll] using h
  rw [show wpOps A ctx.lm ctx.envCtx ctx.v4Cfg ctx.ab ctx.onExit
      [ .pure (.trunc .w64 .w32) [vRax], .pure (.const .w32 31#32) []
      , .pure (.bin .ashr .w32) [1, 0], .pure (.zext .w32 .w64) [0] ] env k =
      k (.int .w64 v :: ([.int .w32 m32, .int .w32 31#32, .int .w32 a32] ++ env)) by
    simp only [wpOps_pure_cons, wpOps_nil_eq, CorePureOp.isDiv, envGetList, List.map, envGet_zero,
      envGet_cons_succ, x86EnvAgrees_lookup_gpr hag hRax, evalCorePureOp, evalBinOp, argAt,
      List.getD, List.getElem?_cons_zero, List.getElem?_cons_succ, Option.getD_some, Val.asInt,
      ↓reduceDIte, W.bits, show (31#32).toNat % 32 = 31 by decide, hsh, List.cons_append,
      List.nil_append, a32, v]]
  refine reaches_lift_det (X86.reaches_step_pure_det (rb' := rb.writeReg64 .rdx v) hext hpos hle15 hdec
    fun s hrun hrip hrb => by
      subst hrb
      (dsimp only [X86.execInstPure, X86.execInstWithSvc]; simp [X86.EvalResult.pure, CpuState.readReg32,
        CpuState.writeReg32, CpuState.setRip, X86Regs.ofState,
        X86Regs.readReg64, X86Regs.writeReg64, hrun, hrip, a32, m32, v,
        BitVec.truncate, BitVec.zeroExtend])
      rfl)
    (x86EnvAgrees_writeReg64 hag .rdx v) rfl

/-- L0 → L1 rule for `cqo` (`rdx := rax >>s 63`). -/
theorem l1_rule_cqo {A : V4Arch X86.SepProp} (ctx : X86L1Ctx A)
    {pc : BitVec 64} {bs : List (BitVec 8)} {locMap : X86LocMap} {vRax : VarId}
    (hext : ctx.runCfg.prog.externAt? pc = none) (hpos : 1 ≤ bs.length) (hle15 : bs.length ≤ 15)
    (hdec : X86.decode bs = some (.signExt .cqo, bs.length)) (hRax : locMap (.gpr .rax) = some vRax) :
    X86L1StepSim ctx (X86.codeAt pc bs) pc (fun pc' _ _ => pc' = pc + BitVec.ofNat 64 bs.length)
      locMap (setLocMap (shiftLocMap 2 locMap) (.gpr .rdx) 0)
      [.pure (.const .w64 63#64) [], .pure (.bin .ashr .w64) [vRax + 1, 0]] := by
  intro rb env k _; refine l1_start fun hag => ?_
  let a := rb.readReg64 .rax
  let v := if a.msb then 0xffffffffffffffff#64 else 0#64
  have hsh : BitVec.sshiftRight a 63 = v := by
    have h := sshiftRight_msb_mask (n := 64) (by decide) a
    have hAll : BitVec.allOnes 64 = 0xffffffffffffffff#64 := rfl
    simpa [v, hAll] using h
  rw [show wpOps A ctx.lm ctx.envCtx ctx.v4Cfg ctx.ab ctx.onExit
      [.pure (.const .w64 63#64) [], .pure (.bin .ashr .w64) [vRax + 1, 0]] env k =
      k (.int .w64 v :: ([.int .w64 63#64] ++ env)) by
    simp only [wpOps_pure_cons, wpOps_nil_eq, CorePureOp.isDiv, envGetList, List.map, envGet_zero,
      envGet_cons_succ, x86EnvAgrees_lookup_gpr hag hRax, evalCorePureOp, evalBinOp, argAt,
      List.getD, List.getElem?_cons_zero, List.getElem?_cons_succ, Option.getD_some, asInt_int,
      W.bits, show (63#64).toNat % 64 = 63 by decide, hsh, List.cons_append, List.nil_append, a]]
  refine reaches_lift_det (X86.reaches_step_pure_det (rb' := rb.writeReg64 .rdx v) hext hpos hle15 hdec
    fun s hrun hrip hrb => by
      subst hrb
      (dsimp only [X86.execInstPure, X86.execInstWithSvc]; simp [X86.EvalResult.pure, CpuState.readReg64,
        CpuState.writeReg64, CpuState.setRip, X86Regs.ofState, X86Regs.readReg64, X86Regs.writeReg64,
        hrun, hrip, a, v])
      rfl)
    (x86EnvAgrees_writeReg64 hag .rdx v) rfl

/-! ## 6. Zero/Sign-Extending Moves (`movzx`, `movsx`, `movsxd`) -/

/-- L0 → L1 rule for `movzx r64, r8` (low 8-bit register). -/
private theorem zext64_trunc_self {n : Nat} (hn : n ≤ 64) (v : BitVec n) : (v.zeroExtend 64).truncate n = v := by
  apply BitVec.eq_of_getLsbD_eq; intro i hi; simp [BitVec.truncate, BitVec.zeroExtend, hi, show i < 64 by omega]

private theorem zext16_trunc32_zext64 (v : BitVec 16) : ((v.zeroExtend 64).truncate 32).zeroExtend 64 = v.zeroExtend 64 := by
  apply BitVec.eq_of_getLsbD_eq; intro i hi
  simp only [BitVec.truncate, BitVec.zeroExtend, BitVec.getLsbD_setWidth, hi, decide_true, Bool.true_and]
  by_cases h16 : i < 16
  · simp [show i < 32 by omega]
  · simp [BitVec.getLsbD, Nat.testBit_lt_two_pow (Nat.lt_of_lt_of_le v.isLt (Nat.pow_le_pow_right (by decide : 1 ≤ 2) (by omega : 16 ≤ i)))]

private theorem sext64_trunc32 {n : Nat} (_hn : n ≤ 32) (v : BitVec n) : BitVec.setWidth 32 (v.signExtend 64) = v.signExtend 32 := by
  apply BitVec.eq_of_getLsbD_eq; intro i hi
  simp only [BitVec.getLsbD_setWidth, BitVec.getLsbD_signExtend, hi, decide_true, Bool.true_and, show i < 64 by omega]

theorem l1_rule_movzx_r64_r8 {A : V4Arch X86.SepProp} (ctx : X86L1Ctx A)
    {pc : BitVec 64} {bs : List (BitVec 8)} {dst : Reg64} {src : Reg8} {locMap : X86LocMap} {vSrc : VarId}
    (hext : ctx.runCfg.prog.externAt? pc = none) (hpos : 1 ≤ bs.length) (hle15 : bs.length ≤ 15)
    (hLow : src.isHigh = false) (hdec : X86.decode bs = some (.movzx .Q64 .B8 dst (.reg8 src), bs.length))
    (hSrc : locMap (.gpr src.toReg64) = some vSrc) :
    X86L1StepSim ctx (X86.codeAt pc bs) pc (fun pc' _ _ => pc' = pc + BitVec.ofNat 64 bs.length)
      locMap (setLocMap (shiftLocMap 2 locMap) (.gpr dst) 0) [.pure (.trunc .w64 .w8) [vSrc], .pure (.zext .w8 .w64) [0]] := by
  intro rb env k _; refine l1_start fun hag => ?_
  let b8 := (rb.readReg64 src.toReg64).truncate 8; let v := b8.zeroExtend 64
  rw [show wpOps A ctx.lm ctx.envCtx ctx.v4Cfg ctx.ab ctx.onExit _ env k = k (.int .w64 v :: ([.int .w8 b8] ++ env)) by
    simp only [wpOps_pure_cons, wpOps_nil_eq, CorePureOp.isDiv, envGetList, List.map, envGet_zero, x86EnvAgrees_lookup_gpr hag hSrc,
      evalCorePureOp, argAt, List.getD, List.getElem?_cons_zero, Option.getD_some, Val.asInt, ↓reduceDIte, List.cons_append, List.nil_append, b8, v]]
  refine reaches_lift_det (X86.reaches_step_pure_det (rb' := rb.writeReg64 dst v) hext hpos hle15 hdec fun s hrun hrip hrb => by
    subst hrb; (dsimp only [X86.execInstPure, X86.execInstWithSvc]; simp [X86.readRmOperand, CpuState.readReg8, hLow, extractLsb'_zero_eq_truncate,
      CpuState.writeRegSize, CpuState.writeReg64, CpuState.setRip, X86.EvalResult.pure, X86Regs.ofState, X86Regs.readReg64, X86Regs.writeReg64, hrun, hrip, b8, v]))
    (x86EnvAgrees_writeReg64 hag dst v) rfl

/-- L0 → L1 rule for `movzx r64, r16` (and `movzx r32, r16`, identical 64-bit result). -/
theorem l1_rule_movzx_r64_r16 {A : V4Arch X86.SepProp} (ctx : X86L1Ctx A)
    {pc : BitVec 64} {bs : List (BitVec 8)} {dstSz : OpSize} {dst src : Reg64} {locMap : X86LocMap} {vSrc : VarId}
    (hext : ctx.runCfg.prog.externAt? pc = none) (hpos : 1 ≤ bs.length) (hle15 : bs.length ≤ 15)
    (hSz : dstSz = .Q64 ∨ dstSz = .D32) (hdec : X86.decode bs = some (.movzx dstSz .W16 dst (.reg src), bs.length))
    (hSrc : locMap (.gpr src) = some vSrc) :
    X86L1StepSim ctx (X86.codeAt pc bs) pc (fun pc' _ _ => pc' = pc + BitVec.ofNat 64 bs.length)
      locMap (setLocMap (shiftLocMap 2 locMap) (.gpr dst) 0) [.pure (.trunc .w64 .w16) [vSrc], .pure (.zext .w16 .w64) [0]] := by
  intro rb env k _; refine l1_start fun hag => ?_
  let b16 := (rb.readReg64 src).truncate 16; let v := b16.zeroExtend 64
  rw [show wpOps A ctx.lm ctx.envCtx ctx.v4Cfg ctx.ab ctx.onExit _ env k = k (.int .w64 v :: ([.int .w16 b16] ++ env)) by
    simp only [wpOps_pure_cons, wpOps_nil_eq, CorePureOp.isDiv, envGetList, List.map, envGet_zero, x86EnvAgrees_lookup_gpr hag hSrc,
      evalCorePureOp, argAt, List.getD, List.getElem?_cons_zero, Option.getD_some, Val.asInt, ↓reduceDIte, List.cons_append, List.nil_append, b16, v]]
  refine reaches_lift_det (X86.reaches_step_pure_det (rb' := rb.writeReg64 dst v) hext hpos hle15 hdec fun s hrun hrip hrb => by
    subst hrb; rcases hSz with rfl | rfl <;> (dsimp only [X86.execInstPure, X86.execInstWithSvc]; simp [X86.readRmOperand, CpuState.readRegSize, CpuState.readReg16,
      CpuState.writeRegSize, CpuState.writeReg64, CpuState.writeReg32, CpuState.setRip, X86.EvalResult.pure, X86Regs.ofState, X86Regs.readReg64,
      X86Regs.writeReg64, hrun, hrip, b16, v, BitVec.zeroExtend]))
    (x86EnvAgrees_writeReg64 hag dst v) rfl

/-- L0 → L1 rule for `movsx r64, r8` (low 8-bit register). -/
theorem l1_rule_movsx_r64_r8 {A : V4Arch X86.SepProp} (ctx : X86L1Ctx A)
    {pc : BitVec 64} {bs : List (BitVec 8)} {dst : Reg64} {src : Reg8} {locMap : X86LocMap} {vSrc : VarId}
    (hext : ctx.runCfg.prog.externAt? pc = none) (hpos : 1 ≤ bs.length) (hle15 : bs.length ≤ 15)
    (hLow : src.isHigh = false) (hdec : X86.decode bs = some (.movsx .Q64 .B8 dst (.reg8 src), bs.length))
    (hSrc : locMap (.gpr src.toReg64) = some vSrc) :
    X86L1StepSim ctx (X86.codeAt pc bs) pc (fun pc' _ _ => pc' = pc + BitVec.ofNat 64 bs.length)
      locMap (setLocMap (shiftLocMap 2 locMap) (.gpr dst) 0) [.pure (.trunc .w64 .w8) [vSrc], .pure (.sext .w8 .w64) [0]] := by
  intro rb env k _; refine l1_start fun hag => ?_
  let b8 := (rb.readReg64 src.toReg64).truncate 8; let v := b8.signExtend 64
  rw [show wpOps A ctx.lm ctx.envCtx ctx.v4Cfg ctx.ab ctx.onExit _ env k = k (.int .w64 v :: ([.int .w8 b8] ++ env)) by
    simp only [wpOps_pure_cons, wpOps_nil_eq, CorePureOp.isDiv, envGetList, List.map, envGet_zero, x86EnvAgrees_lookup_gpr hag hSrc,
      evalCorePureOp, argAt, List.getD, List.getElem?_cons_zero, Option.getD_some, Val.asInt, ↓reduceDIte, List.cons_append, List.nil_append, b8, v]]
  refine reaches_lift_det (X86.reaches_step_pure_det (rb' := rb.writeReg64 dst v) hext hpos hle15 hdec fun s hrun hrip hrb => by
    subst hrb; (dsimp only [X86.execInstPure, X86.execInstWithSvc]; simp [X86.readRmOperand, CpuState.readReg8, hLow, extractLsb'_zero_eq_truncate, X86.sext64,
      zext64_trunc_self (by decide : 8 ≤ 64), CpuState.writeRegSize, CpuState.writeReg64, CpuState.setRip, X86.EvalResult.pure, X86Regs.ofState, X86Regs.readReg64, X86Regs.writeReg64, hrun, hrip, b8, v]))
    (x86EnvAgrees_writeReg64 hag dst v) rfl

/-- L0 → L1 rule for `movsx r64, r16`. -/
theorem l1_rule_movsx_r64_r16 {A : V4Arch X86.SepProp} (ctx : X86L1Ctx A)
    {pc : BitVec 64} {bs : List (BitVec 8)} {dst src : Reg64} {locMap : X86LocMap} {vSrc : VarId}
    (hext : ctx.runCfg.prog.externAt? pc = none) (hpos : 1 ≤ bs.length) (hle15 : bs.length ≤ 15)
    (hdec : X86.decode bs = some (.movsx .Q64 .W16 dst (.reg src), bs.length)) (hSrc : locMap (.gpr src) = some vSrc) :
    X86L1StepSim ctx (X86.codeAt pc bs) pc (fun pc' _ _ => pc' = pc + BitVec.ofNat 64 bs.length)
      locMap (setLocMap (shiftLocMap 2 locMap) (.gpr dst) 0) [.pure (.trunc .w64 .w16) [vSrc], .pure (.sext .w16 .w64) [0]] := by
  intro rb env k _; refine l1_start fun hag => ?_
  let b16 := (rb.readReg64 src).truncate 16; let v := b16.signExtend 64
  rw [show wpOps A ctx.lm ctx.envCtx ctx.v4Cfg ctx.ab ctx.onExit _ env k = k (.int .w64 v :: ([.int .w16 b16] ++ env)) by
    simp only [wpOps_pure_cons, wpOps_nil_eq, CorePureOp.isDiv, envGetList, List.map, envGet_zero, x86EnvAgrees_lookup_gpr hag hSrc,
      evalCorePureOp, argAt, List.getD, List.getElem?_cons_zero, Option.getD_some, Val.asInt, ↓reduceDIte, List.cons_append, List.nil_append, b16, v]]
  refine reaches_lift_det (X86.reaches_step_pure_det (rb' := rb.writeReg64 dst v) hext hpos hle15 hdec fun s hrun hrip hrb => by
    subst hrb; (dsimp only [X86.execInstPure, X86.execInstWithSvc]; simp [X86.readRmOperand, CpuState.readRegSize, CpuState.readReg16, X86.sext64,
      zext64_trunc_self (by decide : 16 ≤ 64), CpuState.writeRegSize, CpuState.writeReg64, CpuState.setRip, X86.EvalResult.pure, X86Regs.ofState, X86Regs.readReg64, X86Regs.writeReg64, hrun, hrip, b16, v]))
    (x86EnvAgrees_writeReg64 hag dst v) rfl

/-- L0 → L1 rule for `movsx r32, r8` (low 8-bit register, sign-extended to 32 then zero-extended to 64). -/
theorem l1_rule_movsx_r32_r8 {A : V4Arch X86.SepProp} (ctx : X86L1Ctx A)
    {pc : BitVec 64} {bs : List (BitVec 8)} {dst : Reg64} {src : Reg8} {locMap : X86LocMap} {vSrc : VarId}
    (hext : ctx.runCfg.prog.externAt? pc = none) (hpos : 1 ≤ bs.length) (hle15 : bs.length ≤ 15)
    (hLow : src.isHigh = false) (hdec : X86.decode bs = some (.movsx .D32 .B8 dst (.reg8 src), bs.length))
    (hSrc : locMap (.gpr src.toReg64) = some vSrc) :
    X86L1StepSim ctx (X86.codeAt pc bs) pc (fun pc' _ _ => pc' = pc + BitVec.ofNat 64 bs.length)
      locMap (setLocMap (shiftLocMap 3 locMap) (.gpr dst) 0) [.pure (.trunc .w64 .w8) [vSrc], .pure (.sext .w8 .w32) [0], .pure (.zext .w32 .w64) [0]] := by
  intro rb env k _; refine l1_start fun hag => ?_
  let b8 := (rb.readReg64 src.toReg64).truncate 8; let s32 := b8.signExtend 32; let v := s32.zeroExtend 64
  rw [show wpOps A ctx.lm ctx.envCtx ctx.v4Cfg ctx.ab ctx.onExit _ env k = k (.int .w64 v :: ([.int .w32 s32, .int .w8 b8] ++ env)) by
    simp only [wpOps_pure_cons, wpOps_nil_eq, CorePureOp.isDiv, envGetList, List.map, envGet_zero, x86EnvAgrees_lookup_gpr hag hSrc,
      evalCorePureOp, argAt, List.getD, List.getElem?_cons_zero, Option.getD_some, Val.asInt, ↓reduceDIte, List.cons_append, List.nil_append, b8, s32, v]]
  refine reaches_lift_det (X86.reaches_step_pure_det (rb' := rb.writeReg64 dst v) hext hpos hle15 hdec fun s hrun hrip hrb => by
    subst hrb; (dsimp only [X86.execInstPure, X86.execInstWithSvc]; simp [X86.readRmOperand, CpuState.readReg8, hLow, extractLsb'_zero_eq_truncate, X86.sext64,
      CpuState.writeRegSize, CpuState.writeReg32, CpuState.setRip, X86.EvalResult.pure, X86Regs.ofState, X86Regs.readReg64, X86Regs.writeReg64, hrun, hrip, v, s32, b8,
      BitVec.truncate, BitVec.zeroExtend, sext64_trunc32 (by decide : 8 ≤ 32)]))
    (x86EnvAgrees_writeReg64 hag dst v) rfl

/-- L0 → L1 rule for `movsx r32, r16`. -/
theorem l1_rule_movsx_r32_r16 {A : V4Arch X86.SepProp} (ctx : X86L1Ctx A)
    {pc : BitVec 64} {bs : List (BitVec 8)} {dst src : Reg64} {locMap : X86LocMap} {vSrc : VarId}
    (hext : ctx.runCfg.prog.externAt? pc = none) (hpos : 1 ≤ bs.length) (hle15 : bs.length ≤ 15)
    (hdec : X86.decode bs = some (.movsx .D32 .W16 dst (.reg src), bs.length)) (hSrc : locMap (.gpr src) = some vSrc) :
    X86L1StepSim ctx (X86.codeAt pc bs) pc (fun pc' _ _ => pc' = pc + BitVec.ofNat 64 bs.length)
      locMap (setLocMap (shiftLocMap 3 locMap) (.gpr dst) 0) [.pure (.trunc .w64 .w16) [vSrc], .pure (.sext .w16 .w32) [0], .pure (.zext .w32 .w64) [0]] := by
  intro rb env k _; refine l1_start fun hag => ?_
  let b16 := (rb.readReg64 src).truncate 16; let s32 := b16.signExtend 32; let v := s32.zeroExtend 64
  rw [show wpOps A ctx.lm ctx.envCtx ctx.v4Cfg ctx.ab ctx.onExit _ env k = k (.int .w64 v :: ([.int .w32 s32, .int .w16 b16] ++ env)) by
    simp only [wpOps_pure_cons, wpOps_nil_eq, CorePureOp.isDiv, envGetList, List.map, envGet_zero, x86EnvAgrees_lookup_gpr hag hSrc,
      evalCorePureOp, argAt, List.getD, List.getElem?_cons_zero, Option.getD_some, Val.asInt, ↓reduceDIte, List.cons_append, List.nil_append, b16, s32, v]]
  refine reaches_lift_det (X86.reaches_step_pure_det (rb' := rb.writeReg64 dst v) hext hpos hle15 hdec fun s hrun hrip hrb => by
    subst hrb; (dsimp only [X86.execInstPure, X86.execInstWithSvc]; simp [X86.readRmOperand, CpuState.readRegSize, CpuState.readReg16, X86.sext64,
      CpuState.writeRegSize, CpuState.writeReg32, CpuState.setRip, X86.EvalResult.pure, X86Regs.ofState, X86Regs.readReg64, X86Regs.writeReg64, hrun, hrip, v, s32, b16,
      BitVec.truncate, BitVec.zeroExtend, sext64_trunc32 (by decide : 16 ≤ 32)]))
    (x86EnvAgrees_writeReg64 hag dst v) rfl

/-- L0 → L1 rule for `movzx r64/r32, word ptr [base + disp]`. -/
theorem l1_rule_movzx_mem16 {A : V4Arch X86.SepProp} (ctx : X86L1Ctx A)
    {pc disp : BitVec 64} {bs : List (BitVec 8)} {dstSz : OpSize} {dst base : Reg64} {locMap : X86LocMap} {vBase : VarId}
    (hext : ctx.runCfg.prog.externAt? pc = none) (hpos : 1 ≤ bs.length) (hle15 : bs.length ≤ 15)
    (hSz : dstSz = .Q64 ∨ dstSz = .D32) (hdec : X86.decode bs = some (.movzx dstSz .W16 dst (.mem (baseDispAddr base disp)), bs.length))
    (hBase : locMap (.gpr base) = some vBase) :
    X86L1StepSim ctx (X86.codeAt pc bs) pc (fun pc' _ _ => pc' = pc + BitVec.ofNat 64 bs.length)
      locMap (setLocMap (shiftLocMap 4 locMap) (.gpr dst) 0) (baseDispOps disp vBase ++ [.load .w16 0, .pure (.zext .w16 .w64) [0]]) := by
  refine lift_baseDisp_load_step ctx (mw := .w16) (tail := [.pure (.zext .w16 .w64) [0]]) hext hpos hle15 hdec hBase fun rb env k memBs hag hlen => ?_
  let v16 := AsmCore.word16OfBytesLE memBs 0; let v64 := v16.zeroExtend 64
  refine ⟨rb.writeReg64 dst v64, (.int .w64 v64 :: ([.int .w16 v16, .int .w64 (rb.readReg64 base + disp), .int .w64 disp] ++ env)),
    fun s hrun hrip hrb hcan hread => by subst hrb; rcases hSz with rfl | rfl <;>
      (dsimp only [X86.execInstPure, X86.execInstWithSvc]; simp [X86.readRmOperand, X86.readOpSize, evalAddr_baseDisp, hcan, read16_of_memBs hlen hread,
        CpuState.writeRegSize, CpuState.writeReg64, CpuState.writeReg32, X86.EvalResult.pure, CpuState.setRip, X86Regs.ofState, X86Regs.writeReg64,
        hrun, hrip, v16, v64, BitVec.zeroExtend]),
    by simp only [wpOps_pure_cons, wpOps_nil_eq, CorePureOp.isDiv, envGetList, List.map, envGet_zero, evalCorePureOp, argAt, List.getD,
         List.getElem?_cons_zero, Option.getD_some, Val.decodeLE, Val.asInt, ↓reduceDIte, List.cons_append, v16, v64]; exact X86.Entails.rfl,
    x86EnvAgrees_writeReg64 hag dst v64⟩

/-- L0 → L1 rule for `movsx r64, byte ptr [base + disp]`. -/
theorem l1_rule_movsx_r64_mem8 {A : V4Arch X86.SepProp} (ctx : X86L1Ctx A)
    {pc disp : BitVec 64} {bs : List (BitVec 8)} {dst base : Reg64} {locMap : X86LocMap} {vBase : VarId}
    (hext : ctx.runCfg.prog.externAt? pc = none) (hpos : 1 ≤ bs.length) (hle15 : bs.length ≤ 15)
    (hdec : X86.decode bs = some (.movsx .Q64 .B8 dst (.mem (baseDispAddr base disp)), bs.length)) (hBase : locMap (.gpr base) = some vBase) :
    X86L1StepSim ctx (X86.codeAt pc bs) pc (fun pc' _ _ => pc' = pc + BitVec.ofNat 64 bs.length)
      locMap (setLocMap (shiftLocMap 4 locMap) (.gpr dst) 0) (baseDispOps disp vBase ++ [.load .w8 0, .pure (.sext .w8 .w64) [0]]) := by
  refine lift_baseDisp_load_step ctx (mw := .w8) (tail := [.pure (.sext .w8 .w64) [0]]) hext hpos hle15 hdec hBase fun rb env k memBs hag hlen => ?_
  let v8 := memBs.getD 0 0#8; let v64 := v8.signExtend 64
  refine ⟨rb.writeReg64 dst v64, (.int .w64 v64 :: ([.int .w8 v8, .int .w64 (rb.readReg64 base + disp), .int .w64 disp] ++ env)),
    fun s hrun hrip hrb hcan hread => by subst hrb; (dsimp only [X86.execInstPure, X86.execInstWithSvc]; simp [X86.readRmOperand, X86.readOpSize, evalAddr_baseDisp,
      hcan, read8_of_memBs hlen hread, X86.sext64, zext64_trunc_self (by decide : 8 ≤ 64), CpuState.writeRegSize, CpuState.writeReg64,
      X86.EvalResult.pure, CpuState.setRip, X86Regs.ofState, X86Regs.writeReg64, hrun, hrip, v8, v64]),
    by simp only [wpOps_pure_cons, wpOps_nil_eq, CorePureOp.isDiv, envGetList, List.map, envGet_zero, evalCorePureOp, argAt, List.getD,
         List.getElem?_cons_zero, Option.getD_some, Val.decodeLE, Val.asInt, ↓reduceDIte, List.cons_append, v8, v64]; exact X86.Entails.rfl,
    x86EnvAgrees_writeReg64 hag dst v64⟩

/-- L0 → L1 rule for `movsx r64, word ptr [base + disp]`. -/
theorem l1_rule_movsx_r64_mem16 {A : V4Arch X86.SepProp} (ctx : X86L1Ctx A)
    {pc disp : BitVec 64} {bs : List (BitVec 8)} {dst base : Reg64} {locMap : X86LocMap} {vBase : VarId}
    (hext : ctx.runCfg.prog.externAt? pc = none) (hpos : 1 ≤ bs.length) (hle15 : bs.length ≤ 15)
    (hdec : X86.decode bs = some (.movsx .Q64 .W16 dst (.mem (baseDispAddr base disp)), bs.length)) (hBase : locMap (.gpr base) = some vBase) :
    X86L1StepSim ctx (X86.codeAt pc bs) pc (fun pc' _ _ => pc' = pc + BitVec.ofNat 64 bs.length)
      locMap (setLocMap (shiftLocMap 4 locMap) (.gpr dst) 0) (baseDispOps disp vBase ++ [.load .w16 0, .pure (.sext .w16 .w64) [0]]) := by
  refine lift_baseDisp_load_step ctx (mw := .w16) (tail := [.pure (.sext .w16 .w64) [0]]) hext hpos hle15 hdec hBase fun rb env k memBs hag hlen => ?_
  let v16 := AsmCore.word16OfBytesLE memBs 0; let v64 := v16.signExtend 64
  refine ⟨rb.writeReg64 dst v64, (.int .w64 v64 :: ([.int .w16 v16, .int .w64 (rb.readReg64 base + disp), .int .w64 disp] ++ env)),
    fun s hrun hrip hrb hcan hread => by subst hrb; (dsimp only [X86.execInstPure, X86.execInstWithSvc]; simp [X86.readRmOperand, X86.readOpSize, evalAddr_baseDisp,
      hcan, read16_of_memBs hlen hread, X86.sext64, zext64_trunc_self (by decide : 16 ≤ 64), CpuState.writeRegSize, CpuState.writeReg64,
      X86.EvalResult.pure, CpuState.setRip, X86Regs.ofState, X86Regs.writeReg64, hrun, hrip, v16, v64]),
    by simp only [wpOps_pure_cons, wpOps_nil_eq, CorePureOp.isDiv, envGetList, List.map, envGet_zero, evalCorePureOp, argAt, List.getD,
         List.getElem?_cons_zero, Option.getD_some, Val.decodeLE, Val.asInt, ↓reduceDIte, List.cons_append, v16, v64]; exact X86.Entails.rfl,
    x86EnvAgrees_writeReg64 hag dst v64⟩

/-- L0 → L1 rule for `movsxd r64, dword ptr [base + disp]`. -/
theorem l1_rule_movsxd_r64_mem32 {A : V4Arch X86.SepProp} (ctx : X86L1Ctx A)
    {pc disp : BitVec 64} {bs : List (BitVec 8)} {dst base : Reg64} {locMap : X86LocMap} {vBase : VarId}
    (hext : ctx.runCfg.prog.externAt? pc = none) (hpos : 1 ≤ bs.length) (hle15 : bs.length ≤ 15)
    (hdec : X86.decode bs = some (.movsxd .Q64 dst (.mem (baseDispAddr base disp)), bs.length)) (hBase : locMap (.gpr base) = some vBase) :
    X86L1StepSim ctx (X86.codeAt pc bs) pc (fun pc' _ _ => pc' = pc + BitVec.ofNat 64 bs.length)
      locMap (setLocMap (shiftLocMap 4 locMap) (.gpr dst) 0) (baseDispOps disp vBase ++ [.load .w32 0, .pure (.sext .w32 .w64) [0]]) := by
  refine lift_baseDisp_load_step ctx (mw := .w32) (tail := [.pure (.sext .w32 .w64) [0]]) hext hpos hle15 hdec hBase fun rb env k memBs hag hlen => ?_
  let v32 := AsmCore.word32OfBytesLE memBs 0; let v64 := v32.signExtend 64
  refine ⟨rb.writeReg64 dst v64, (.int .w64 v64 :: ([.int .w32 v32, .int .w64 (rb.readReg64 base + disp), .int .w64 disp] ++ env)),
    fun s hrun hrip hrb hcan hread => by
      subst hrb; have hQ : (OpSize.Q64 == OpSize.W16) = false := rfl
      (dsimp only [X86.execInstPure, X86.execInstWithSvc]; simp [hQ, X86.readRmOperand, X86.readOpSize, evalAddr_baseDisp, hcan, read32_of_memBs hlen hread,
        X86.sext64, zext64_trunc_self (by decide : 32 ≤ 64), CpuState.writeRegSize, CpuState.writeReg64, X86.EvalResult.pure, CpuState.setRip,
        X86Regs.ofState, X86Regs.writeReg64, hrun, hrip, v32, v64]),
    by simp only [wpOps_pure_cons, wpOps_nil_eq, CorePureOp.isDiv, envGetList, List.map, envGet_zero, evalCorePureOp, argAt, List.getD,
         List.getElem?_cons_zero, Option.getD_some, Val.decodeLE, Val.asInt, ↓reduceDIte, List.cons_append, v32, v64]; exact X86.Entails.rfl,
    x86EnvAgrees_writeReg64 hag dst v64⟩

/-! ## 7. Bit Test & Modify (`bt`, `bts`, `btr`, `btc` 64-bit) -/

/-- Update-op suffix for `bitTestReg64Ops` after computing `bmask` at SSA slot `0`. -/
@[expose] def bitTestUpdOps (vDst : VarId) : BitTestOp → List Op
  | .bt  => []
  | .bts => [.pure (.bin .or .w64) [vDst + 6, 0]]
  | .btr => [.pure (.un .not .w64) [0], .pure (.bin .and .w64) [vDst + 7, 0]]
  | .btc => [.pure (.bin .xor .w64) [vDst + 6, 0]]

/-- L1 op sequence for `bt`/`bts`/`btr`/`btc r64, bitVar` (where `vBit` holds the 64-bit index;
    `evalBinOp .shl`/`.lshr` naturally masks `vBit % 64`). Pushes `cf` at `4` (or `5`/`6` after
    update), updated `dst` at `4` (when `op ≠ .bt`), and 4 `.undef .bool` flags (`of, sf, af, pf`)
    at `3..0`. -/
@[expose] def bitTestReg64Ops (op : BitTestOp) (vDst vBit : VarId) : List Op :=
  let core : List Op :=
    [ .pure (.const .w64 1#64) []             -- 0: 1
    , .pure (.const .w64 0#64) []             -- 0: 0, 1: 1
    , .pure (.bin .lshr .w64) [vDst + 2, vBit + 2]  -- 0: dst >>> (bit%64)
    , .pure (.bin .and .w64) [0, 2]           -- 0: (dst >>> (bit%64)) &&& 1
    , .pure (.cmp .ne .w64) [0, 2]            -- 0: cf = dst.getLsbD (bit%64)
    , .pure (.bin .shl .w64) [4, vBit + 5] ]  -- 0: bmask = 1 <<< (bit%64), 1: cf
  core ++ bitTestUpdOps vDst op ++ [.undef .bool, .undef .bool, .undef .bool, .undef .bool]

/-- Number of SSA values pushed by `bitTestReg64Ops op`. -/
@[expose] def bitTestReg64PushCount : BitTestOp → Nat
  | .bt  => 10
  | .bts => 11
  | .btr => 12
  | .btc => 11

/-- Updated `X86LocMap` for `bt`/`bts`/`btr`/`btc r64, r64`. -/
@[expose] def bitTestReg64LocMap (op : BitTestOp) (locMap : X86LocMap) (dst : Reg64) : X86LocMap :=
  let base := shiftLocMap (bitTestReg64PushCount op) locMap
  match op with
  | .bt =>
      setLocsMap base [(.flag .cf, 5), (.flag .of, 3), (.flag .sf, 2), (.flag .af, 1), (.flag .pf, 0)]
  | .bts | .btc =>
      setLocsMap base [(.gpr dst, 4), (.flag .cf, 6), (.flag .of, 3), (.flag .sf, 2), (.flag .af, 1), (.flag .pf, 0)]
  | .btr =>
      setLocsMap base [(.gpr dst, 4), (.flag .cf, 7), (.flag .of, 3), (.flag .sf, 2), (.flag .af, 1), (.flag .pf, 0)]

end

private theorem wpOps_four_undef_bool {A : V4Arch X86.SepProp} (ctx : X86L1Ctx A)
    (env : List Val) (k : List Val → X86.SepProp) (b1 b2 b3 b4 : Bool) :
    wpOps A ctx.lm ctx.envCtx ctx.v4Cfg ctx.ab ctx.onExit
      [.undef .bool, .undef .bool, .undef .bool, .undef .bool] env k ⊢
    k (.bool b4 :: .bool b3 :: .bool b2 :: .bool b1 :: env) := by
  have h1 := wpOp_undef_inst ctx.hLogic ctx.lm ctx.envCtx ctx.v4Cfg ctx.ab ctx.onExit .bool env
    (fun e1 => wpOps A ctx.lm ctx.envCtx ctx.v4Cfg ctx.ab ctx.onExit
      [.undef .bool, .undef .bool, .undef .bool] e1 k) (v := .bool b1) rfl
  have h2 := wpOp_undef_inst ctx.hLogic ctx.lm ctx.envCtx ctx.v4Cfg ctx.ab ctx.onExit .bool (.bool b1 :: env)
    (fun e2 => wpOps A ctx.lm ctx.envCtx ctx.v4Cfg ctx.ab ctx.onExit
      [.undef .bool, .undef .bool] e2 k) (v := .bool b2) rfl
  have h3 := wpOp_undef_inst ctx.hLogic ctx.lm ctx.envCtx ctx.v4Cfg ctx.ab ctx.onExit .bool
    (.bool b2 :: .bool b1 :: env)
    (fun e3 => wpOps A ctx.lm ctx.envCtx ctx.v4Cfg ctx.ab ctx.onExit [.undef .bool] e3 k)
    (v := .bool b3) rfl
  have h4 := wpOp_undef_inst ctx.hLogic ctx.lm ctx.envCtx ctx.v4Cfg ctx.ab ctx.onExit .bool
    (.bool b3 :: .bool b2 :: .bool b1 :: env) k (v := .bool b4) rfl
  exact X86.Entails.trans h1 (X86.Entails.trans h2 (X86.Entails.trans h3 h4))

private def bitTestCfIdx : BitTestOp → Nat | .bt => 1 | .bts | .btc => 2 | .btr => 3

private theorem x86EnvAgrees_bitTest {locMap : X86LocMap} {env xsBase : List Val}
    {rb rbMid rbF : X86Regs} {op : BitTestOp} {dst : Reg64} {cfVal : Bool}
    (hag : x86EnvAgrees locMap env rb) (hLen : xsBase.length + 4 = bitTestReg64PushCount op)
    (hMidGpr : ∀ g, (op = .bt ∨ g ≠ dst) → rbMid.readReg64 g = rb.readReg64 g)
    (hMidDst : op ≠ .bt → envGet (xsBase ++ env) 0 = .int .w64 (rbMid.readReg64 dst))
    (hMidXmm : ∀ x, rbMid.readXmm x = rb.readXmm x)
    (hMidCf : rbMid.rflags.cf = cfVal) (hMidZf : rbMid.rflags.zf = rb.rflags.zf)
    (hMidDf : rbMid.rflags.df = rb.rflags.df)
    (hCfEnv : envGet (xsBase ++ env) (bitTestCfIdx op) = .bool cfVal)
    (hAg : X86Regs.agreeExcept 0#16 X86.bitTestUndefFlags rbMid rbF)
    (hMidVecHi : ∀ x, rbMid.readYmmHi x = rb.readYmmHi x := by intro _; rfl) :
    x86EnvAgrees (bitTestReg64LocMap op locMap dst)
      ((.bool rbF.rflags.pf :: .bool rbF.rflags.af :: .bool rbF.rflags.sf ::
        .bool rbF.rflags.of :: xsBase) ++ env) rbF := by
  let xs := .bool rbF.rflags.pf :: .bool rbF.rflags.af :: .bool rbF.rflags.sf ::
    .bool rbF.rflags.of :: xsBase
  have hLen' : xs.length = bitTestReg64PushCount op := by simp [xs, hLen]
  have hSh : x86EnvAgrees (shiftLocMap (bitTestReg64PushCount op) locMap) (xs ++ env) rb := by
    rw [← hLen']; exact x86EnvAgrees_push_list hag xs
  have hCfEq : rbF.rflags.cf = cfVal := by
    have h := x86LocEnv_eq_of_agreeExcept hAg (l := .flag .cf)
      (by simp [agreeExceptPreservesLoc, rflagsMaskKills, X86.bitTestUndefFlags])
    simpa [x86LocEnv, hMidCf] using h
  have hZfEq : rbF.rflags.zf = rb.rflags.zf := by
    have h := x86LocEnv_eq_of_agreeExcept hAg (l := .flag .zf)
      (by simp [agreeExceptPreservesLoc, rflagsMaskKills, X86.bitTestUndefFlags])
    simpa [x86LocEnv, hMidZf] using h
  have hDfEq : rbF.rflags.df = rb.rflags.df := by
    have h := x86LocEnv_eq_of_agreeExcept hAg (l := .flag .df) rfl
    simpa [x86LocEnv, hMidDf] using h
  have hGprEq : ∀ g, rbF.readReg64 g = rbMid.readReg64 g := fun g => by
    have h := x86LocEnv_eq_of_agreeExcept hAg (l := .gpr g) (by simp [agreeExceptPreservesLoc])
    simpa [x86LocEnv] using h
  have hXmmEq : ∀ x, rbF.readXmm x = rb.readXmm x := fun x => by
    have h := x86LocEnv_eq_of_agreeExcept hAg (l := .xmm x) rfl
    simpa [x86LocEnv, hMidXmm x] using h
  have hVecHiEq : ∀ x, rbF.readYmmHi x = rb.readYmmHi x := fun x => by
    have h := x86LocEnv_eq_of_agreeExcept hAg (l := .ymmHi x) rfl
    simpa [x86LocEnv, hMidVecHi x] using h
  have h4 : envGet (xs ++ env) 4 = envGet (xsBase ++ env) 0 := rfl
  have h5 : envGet (xs ++ env) 5 = envGet (xsBase ++ env) 1 := rfl
  have h6 : envGet (xs ++ env) 6 = envGet (xsBase ++ env) 2 := rfl
  have h7 : envGet (xs ++ env) 7 = envGet (xsBase ++ env) 3 := rfl
  cases op <;> (
    dsimp only [bitTestCfIdx] at hCfEnv
    refine x86EnvAgrees_setLocs _ (fun l v hm => by
      simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at hm
      rcases hm with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | h
      · first | rfl | (change envGet (xs ++ env) 4 = _; rw [h4, hMidDst (by decide)]; simp [x86LocEnv, hGprEq dst]) |
          (change envGet (xs ++ env) 5 = _; rw [h5, hCfEnv]; simp [x86LocEnv, hCfEq])
      · first | rfl | (change envGet (xs ++ env) 6 = _; rw [h6, hCfEnv]; simp [x86LocEnv, hCfEq]) |
          (change envGet (xs ++ env) 7 = _; rw [h7, hCfEnv]; simp [x86LocEnv, hCfEq])
      · rfl
      · rfl
      · first | (rcases h with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> rfl) | (rcases h with ⟨rfl, rfl⟩; rfl))
      (fun l v hl hNot => by
        rw [x86EnvAgrees_lookup hSh hl]
        cases l with
        | gpr g =>
            first
            | simpa [x86LocEnv, hGprEq g] using congrArg (Val.int .w64) (hMidGpr g (Or.inl rfl)).symm
            | (have hne : g ≠ dst := fun h => by subst h; exact hNot 4 (by simp)
               simpa [x86LocEnv, hGprEq g] using congrArg (Val.int .w64) (hMidGpr g (Or.inr hne)).symm)
        | xmm x => simp [x86LocEnv, hXmmEq x]
        | ymmHi x => simp [x86LocEnv, hVecHiEq x]
        | flag fl => cases fl with
          | zf => simp [x86LocEnv, hZfEq] | df => simp [x86LocEnv, hDfEq]
          | cf => exfalso; first | (apply hNot 5; simp; done) | (apply hNot 6; simp; done) | (apply hNot 7; simp; done)
          | of => exact absurd (by simp) (hNot 3) | sf => exact absurd (by simp) (hNot 2)
          | af => exact absurd (by simp) (hNot 1) | pf => exact absurd (by simp) (hNot 0)))

private theorem l1_rule_bitTest_reg64_core {A : V4Arch X86.SepProp} (ctx : X86L1Ctx A)
    {pc : BitVec 64} {bs : List (BitVec 8)} {op : BitTestOp} {dst : Reg64} {bitOp : X86.Operand}
    {locMap : X86LocMap} {vDst vBit : VarId} {rb : X86Regs} {env : List Val} {k : List Val → X86.SepProp}
    {bitVal : BitVec 64}
    (hext : ctx.runCfg.prog.externAt? pc = none) (hpos : 1 ≤ bs.length) (hle15 : bs.length ≤ 15)
    (hdec : X86.decode bs = some (.bitTest op .Q64 (.reg dst) bitOp, bs.length))
    (hag : x86EnvAgrees locMap env rb) (hDst : locMap (.gpr dst) = some vDst)
    (hBitEnv : envGet env vBit = .int .w64 bitVal)
    (hReadBit : ∀ s : X86.State, X86Regs.ofState s = rb → X86.readOperand s .Q64 bitOp bs.length = .ok bitVal) :
    X86.Reaches ctx.runCfg pc
      (X86.codeAt pc bs ∗ X86.regsOwn rb ∗ A.ditInv ctx.lm ∗
        wpOps A ctx.lm ctx.envCtx ctx.v4Cfg ctx.ab ctx.onExit (bitTestReg64Ops op vDst vBit) env k)
      (fun pc' => X86.codeAt pc bs ∗
        ∃ₛ rb' : X86Regs, ∃ₛ env' : List Val,
          ⌜pc' = pc + BitVec.ofNat 64 bs.length⌝ ∗
          x86EnvMatch A ctx.lm (bitTestReg64LocMap op locMap dst) env' rb' ∗ k env') := by
  let a := rb.readReg64 dst; let kIdx := bitVal.toNat % 64; let cf := a.getLsbD kIdx; let bmask : BitVec 64 := 1#64 <<< kIdx
  let coreVs : List Val := [.int .w64 bmask, .bool cf, .int .w64 ((a >>> kIdx) &&& 1#64), .int .w64 (a >>> kIdx), .int .w64 0#64, .int .w64 1#64]
  rw [show wpOps A ctx.lm ctx.envCtx ctx.v4Cfg ctx.ab ctx.onExit (bitTestReg64Ops op vDst vBit) env k =
      wpOps A ctx.lm ctx.envCtx ctx.v4Cfg ctx.ab ctx.onExit (bitTestUpdOps vDst op ++ [.undef .bool, .undef .bool, .undef .bool, .undef .bool]) (coreVs ++ env) k by
    rw [bitTestReg64Ops, List.append_assoc, wpOps_append_eq]
    simp only [wpOps_pure_cons, wpOps_nil_eq, CorePureOp.isDiv, envGetList, List.map, envGet_cons_succ, envGet_zero,
      x86EnvAgrees_lookup_gpr hag hDst, hBitEnv, evalCorePureOp, evalBinOp, evalCmpPred, argAt, List.getD,
      List.getElem?_cons_zero, List.getElem?_cons_succ, Option.getD_some, asInt_int, lshr_and_one_ne_zero, W.bits,
      List.cons_append, List.nil_append, coreVs, a, kIdx, cf, bmask]]
  have hD6 : envGet (coreVs ++ env) (vDst + 6) = .int .w64 a := envGet_shift_gpr hag hDst (show coreVs.length = 6 from rfl)
  have hM0 : envGet (coreVs ++ env) 0 = .int .w64 bmask := rfl
  cases op with
  | bt =>
      let rb' := rb.setRFlags { rb.rflags with cf := cf }; have hIsBt : (BitTestOp.bt == BitTestOp.bt) = true := rfl
      refine reaches_lift_undef (X86.reaches_step_pure (ug := 0#16) (uf := X86.bitTestUndefFlags) (rb' := rb') hext hpos hle15 hdec fun s hrun hrip hrb => by
        have hRd := hReadBit s hrb; subst hrb
        (dsimp only [X86.execInstPure, X86.execInstWithSvc]; simp [X86.evalBitTest, hRd, CpuState.readRegSize, CpuState.readReg64,
          X86.applyBitTestOp, OpSize.bits, hIsBt, X86Regs.readReg64, X86Regs.setRFlags, CpuState.setRFlags, CpuState.setRip, X86Regs.ofState, hrun, hrip, rb', cf, a, kIdx]))
        fun rbF hAg => ⟨_, by simpa [bitTestUpdOps] using wpOps_four_undef_bool ctx (coreVs ++ env) k _ _ _ _,
          x86EnvAgrees_bitTest (rbMid := rb') hag rfl (fun _ _ => rfl) (fun h => absurd rfl h) (fun _ => rfl) rfl rfl rfl rfl hAg, rfl⟩
  | bts | btr | btc =>
      all_goals
        first
        | (let newV := a ||| bmask; let xsB := .int .w64 newV :: coreVs
           rw [show wpOps A ctx.lm ctx.envCtx ctx.v4Cfg ctx.ab ctx.onExit (bitTestUpdOps vDst .bts ++ [.undef .bool, .undef .bool, .undef .bool, .undef .bool]) (coreVs ++ env) k =
               wpOps A ctx.lm ctx.envCtx ctx.v4Cfg ctx.ab ctx.onExit [.undef .bool, .undef .bool, .undef .bool, .undef .bool] (xsB ++ env) k by
             simp only [bitTestUpdOps, List.cons_append, List.nil_append, wpOps_pure_cons, CorePureOp.isDiv, envGetList, List.map, hD6, hM0,
               evalCorePureOp, evalBinOp, argAt, List.getD, List.getElem?_cons_zero, List.getElem?_cons_succ, Option.getD_some, asInt_int, xsB, newV]]
           let rb' := (rb.writeReg64 dst newV).setRFlags { rb.rflags with cf := cf }; have hIsBt : (BitTestOp.bts == BitTestOp.bt) = false := rfl
           refine reaches_lift_undef (X86.reaches_step_pure (ug := 0#16) (uf := X86.bitTestUndefFlags) (rb' := rb') hext hpos hle15 hdec fun s hrun hrip hrb => by
             have hRd := hReadBit s hrb; subst hrb
             (dsimp only [X86.execInstPure, X86.execInstWithSvc]; simp [X86.evalBitTest, hRd, CpuState.readRegSize, CpuState.readReg64, CpuState.writeRegSize,
               X86.applyBitTestOp, OpSize.bits, hIsBt, X86Regs.readReg64, X86Regs.writeReg64, X86Regs.setRFlags, CpuState.writeReg64, CpuState.setRFlags, CpuState.setRip, X86Regs.ofState, hrun, hrip, rb', newV, cf, a, kIdx, bmask]))
             fun rbF hAg => ⟨_, wpOps_four_undef_bool ctx (xsB ++ env) k _ _ _ _,
               x86EnvAgrees_bitTest (rbMid := rb') hag rfl
                 (fun g hg => by rcases hg with h | hne; · cases h
                                 simp [rb', X86Regs.readReg64, X86Regs.setRFlags, X86Regs.writeReg64, regFile_get_set_ne _ hne])
                 (fun _ => by simp [xsB, rb', List.cons_append, X86Regs.readReg64, X86Regs.setRFlags, X86Regs.writeReg64, regFile_get_set_eq])
                 (fun _ => rfl) rfl rfl rfl rfl hAg, rfl⟩)
        | (let newV := a &&& ~~~bmask; let xsB := .int .w64 newV :: .int .w64 (~~~bmask) :: coreVs
           have hD7 : envGet (.int .w64 (~~~bmask) :: (coreVs ++ env)) (vDst + 7) = .int .w64 a := by simpa [envGet_cons_succ] using hD6
           rw [show wpOps A ctx.lm ctx.envCtx ctx.v4Cfg ctx.ab ctx.onExit (bitTestUpdOps vDst .btr ++ [.undef .bool, .undef .bool, .undef .bool, .undef .bool]) (coreVs ++ env) k =
               wpOps A ctx.lm ctx.envCtx ctx.v4Cfg ctx.ab ctx.onExit [.undef .bool, .undef .bool, .undef .bool, .undef .bool] (xsB ++ env) k by
             simp only [bitTestUpdOps, List.cons_append, List.nil_append, wpOps_pure_cons, CorePureOp.isDiv, envGetList, List.map, hM0, envGet_zero, hD7,
               evalCorePureOp, evalUnOp, evalBinOp, argAt, List.getD, List.getElem?_cons_zero, List.getElem?_cons_succ, Option.getD_some, asInt_int, xsB, newV]]
           let rb' := (rb.writeReg64 dst newV).setRFlags { rb.rflags with cf := cf }; have hIsBt : (BitTestOp.btr == BitTestOp.bt) = false := rfl
           refine reaches_lift_undef (X86.reaches_step_pure (ug := 0#16) (uf := X86.bitTestUndefFlags) (rb' := rb') hext hpos hle15 hdec fun s hrun hrip hrb => by
             have hRd := hReadBit s hrb; subst hrb
             (dsimp only [X86.execInstPure, X86.execInstWithSvc]; simp [X86.evalBitTest, hRd, CpuState.readRegSize, CpuState.readReg64, CpuState.writeRegSize,
               X86.applyBitTestOp, OpSize.bits, hIsBt, X86Regs.readReg64, X86Regs.writeReg64, X86Regs.setRFlags, CpuState.writeReg64, CpuState.setRFlags, CpuState.setRip, X86Regs.ofState, hrun, hrip, rb', newV, cf, a, kIdx, bmask]))
             fun rbF hAg => ⟨_, wpOps_four_undef_bool ctx (xsB ++ env) k _ _ _ _,
               x86EnvAgrees_bitTest (rbMid := rb') hag rfl
                 (fun g hg => by rcases hg with h | hne; · cases h
                                 simp [rb', X86Regs.readReg64, X86Regs.setRFlags, X86Regs.writeReg64, regFile_get_set_ne _ hne])
                 (fun _ => by simp [xsB, rb', List.cons_append, X86Regs.readReg64, X86Regs.setRFlags, X86Regs.writeReg64, regFile_get_set_eq])
                 (fun _ => rfl) rfl rfl rfl rfl hAg, rfl⟩)
        | (let newV := a ^^^ bmask; let xsB := .int .w64 newV :: coreVs
           rw [show wpOps A ctx.lm ctx.envCtx ctx.v4Cfg ctx.ab ctx.onExit (bitTestUpdOps vDst .btc ++ [.undef .bool, .undef .bool, .undef .bool, .undef .bool]) (coreVs ++ env) k =
               wpOps A ctx.lm ctx.envCtx ctx.v4Cfg ctx.ab ctx.onExit [.undef .bool, .undef .bool, .undef .bool, .undef .bool] (xsB ++ env) k by
             simp only [bitTestUpdOps, List.cons_append, List.nil_append, wpOps_pure_cons, CorePureOp.isDiv, envGetList, List.map, hD6, hM0,
               evalCorePureOp, evalBinOp, argAt, List.getD, List.getElem?_cons_zero, List.getElem?_cons_succ, Option.getD_some, asInt_int, xsB, newV]]
           let rb' := (rb.writeReg64 dst newV).setRFlags { rb.rflags with cf := cf }; have hIsBt : (BitTestOp.btc == BitTestOp.bt) = false := rfl
           refine reaches_lift_undef (X86.reaches_step_pure (ug := 0#16) (uf := X86.bitTestUndefFlags) (rb' := rb') hext hpos hle15 hdec fun s hrun hrip hrb => by
             have hRd := hReadBit s hrb; subst hrb
             (dsimp only [X86.execInstPure, X86.execInstWithSvc]; simp [X86.evalBitTest, hRd, CpuState.readRegSize, CpuState.readReg64, CpuState.writeRegSize,
               X86.applyBitTestOp, OpSize.bits, hIsBt, X86Regs.readReg64, X86Regs.writeReg64, X86Regs.setRFlags, CpuState.writeReg64, CpuState.setRFlags, CpuState.setRip, X86Regs.ofState, hrun, hrip, rb', newV, cf, a, kIdx, bmask]))
             fun rbF hAg => ⟨_, wpOps_four_undef_bool ctx (xsB ++ env) k _ _ _ _,
               x86EnvAgrees_bitTest (rbMid := rb') hag rfl
                 (fun g hg => by rcases hg with h | hne; · cases h
                                 simp [rb', X86Regs.readReg64, X86Regs.setRFlags, X86Regs.writeReg64, regFile_get_set_ne _ hne])
                 (fun _ => by simp [xsB, rb', List.cons_append, X86Regs.readReg64, X86Regs.setRFlags, X86Regs.writeReg64, regFile_get_set_eq])
                 (fun _ => rfl) rfl rfl rfl rfl hAg, rfl⟩)

public section

/-- L0 → L1 rule for `bt`/`bts`/`btr`/`btc r64, r64` (all 4 bit-test ops unified). -/
theorem l1_rule_bitTest_reg64_reg {A : V4Arch X86.SepProp} (ctx : X86L1Ctx A)
    {pc : BitVec 64} {bs : List (BitVec 8)} {op : BitTestOp} {dst bit : Reg64}
    {locMap : X86LocMap} {vDst vBit : VarId}
    (hext : ctx.runCfg.prog.externAt? pc = none) (hpos : 1 ≤ bs.length) (hle15 : bs.length ≤ 15)
    (hdec : X86.decode bs = some (.bitTest op .Q64 (.reg dst) (.reg bit), bs.length))
    (hDst : locMap (.gpr dst) = some vDst) (hBit : locMap (.gpr bit) = some vBit) :
    X86L1StepSim ctx (X86.codeAt pc bs) pc (fun pc' _ _ => pc' = pc + BitVec.ofNat 64 bs.length)
      locMap (bitTestReg64LocMap op locMap dst) (bitTestReg64Ops op vDst vBit) := fun rb env k _ =>
  l1_start fun hag => l1_rule_bitTest_reg64_core ctx hext hpos hle15 hdec hag hDst
    (x86EnvAgrees_lookup_gpr hag hBit) fun s hrb => by subst hrb; simp [X86.readOperand, CpuState.readRegSize, CpuState.readReg64, X86Regs.readReg64, X86Regs.ofState]

/-- L1 op sequence for `bt`/`bts`/`btr`/`btc r64, imm` (pushes `imm` then runs `bitTestReg64Ops`). -/
@[expose] def bitTestReg64ImmOps (op : BitTestOp) (imm : BitVec 64) (vDst : VarId) : List Op :=
  .pure (.const .w64 imm) [] :: bitTestReg64Ops op (vDst + 1) 0

/-- Updated `X86LocMap` for `bt`/`bts`/`btr`/`btc r64, imm`. -/
@[expose] def bitTestReg64ImmLocMap (op : BitTestOp) (locMap : X86LocMap) (dst : Reg64) : X86LocMap :=
  bitTestReg64LocMap op (shiftLocMap 1 locMap) dst

/-- L0 → L1 rule for `bt`/`bts`/`btr`/`btc r64, imm`. -/
theorem l1_rule_bitTest_reg64_imm {A : V4Arch X86.SepProp} (ctx : X86L1Ctx A)
    {pc imm : BitVec 64} {bs : List (BitVec 8)} {op : BitTestOp} {dst : Reg64}
    {locMap : X86LocMap} {vDst : VarId}
    (hext : ctx.runCfg.prog.externAt? pc = none) (hpos : 1 ≤ bs.length) (hle15 : bs.length ≤ 15)
    (hdec : X86.decode bs = some (.bitTest op .Q64 (.reg dst) (.imm imm), bs.length))
    (hDst : locMap (.gpr dst) = some vDst) :
    X86L1StepSim ctx (X86.codeAt pc bs) pc (fun pc' _ _ => pc' = pc + BitVec.ofNat 64 bs.length)
      locMap (bitTestReg64ImmLocMap op locMap dst) (bitTestReg64ImmOps op imm vDst) := fun rb env k _ =>
  l1_start fun hag => by
    rw [bitTestReg64ImmOps, wpOps_pure_cons ctx rfl]; simp only [evalCorePureOp]
    exact l1_rule_bitTest_reg64_core ctx hext hpos hle15 hdec
      (x86EnvAgrees_push_list hag [.int .w64 imm]) (by simp [shiftLocMap, hDst]) rfl
      fun s _ => by simp [X86.readOperand, X86.opSizeMask, and_allOnes64]

/-! ## 8. Double-Precision Shifts (`shld`, `shrd` 64-bit reg-reg imm) -/

/-- L1 op sequence for `shld`/`shrd r64, r64, imm` with `1 ≤ imm &&& 63 < 64`. -/
@[expose] def shldShrd64ImmOps (isLeft : Bool) (imm : BitVec 8) (vDst vSrc : VarId) : List Op :=
  let cnt := imm.toNat &&& 63
  let comp := 64 - cnt
  let cfIdx := if isLeft then comp else cnt - 1
  let op1 := if isLeft then BinOp.shl else BinOp.lshr
  let op2 := if isLeft then BinOp.lshr else BinOp.shl
  [ .pure (.const .w64 (BitVec.ofNat 64 cnt)) []     -- +0
  , .pure (.const .w64 (BitVec.ofNat 64 comp)) []    -- +1
  , .pure (.bin op1 .w64) [vDst + 2, 1]              -- +2: dst <<< cnt (or >>>)
  , .pure (.bin op2 .w64) [vSrc + 3, 1]              -- +3: src >>> comp (or <<<)
  , .pure (.bin .or .w64) [1, 0]                     -- +4: res
  , .pure (.const .w64 (BitVec.ofNat 64 cfIdx)) []   -- +5
  , .pure (.const .w64 1#64) []                      -- +6
  , .pure (.const .w64 0#64) []                      -- +7
  , .pure (.bin .lshr .w64) [vDst + 8, 2]            -- +8: dst >>> cfIdx
  , .pure (.bin .and .w64) [0, 2]                    -- +9: (dst >>> cfIdx) &&& 1
  , .pure (.cmp .ne .w64) [0, 2]                     -- +10: cf
  , .pure (.cmp .eq .w64) [6, 3]                     -- +11: zf
  , .pure (.cmp .slt .w64) [7, 4]                    -- +12: sf
  , .pure (.cmp .slt .w64) [vDst + 13, 5]            -- +13: dst.msb
  , if cnt == 1 then .pure .boolXor [1, 0] else .undef .bool  -- +14: of
  , .pure (.trunc .w64 .w8) [10]                     -- +15: res[7:0]
  , .pure .parity8 [0]                               -- +16: pf
  , .undef .bool ]                                   -- +17: af

/-- Updated `X86LocMap` for `shld`/`shrd r64, r64, imm` (`1 ≤ count`). -/
@[expose] def shldShrd64LocMap (locMap : X86LocMap) (dst : Reg64) : X86LocMap :=
  setLocsMap (shiftLocMap 18 locMap)
    [ (.gpr dst, 13), (.flag .cf, 7), (.flag .zf, 6), (.flag .sf, 5)
    , (.flag .of, 3), (.flag .pf, 1), (.flag .af, 0) ]

/-- L0 → L1 rule for `shld`/`shrd r64, r64, imm` when `imm &&& 63 = 0` (architectural no-op). -/
theorem l1_rule_shld_shrd64_reg_zero {A : V4Arch X86.SepProp} (ctx : X86L1Ctx A)
    {pc : BitVec 64} {bs : List (BitVec 8)} {isLeft : Bool} {dst src : Reg64} {imm : BitVec 8}
    {locMap : X86LocMap}
    (hext : ctx.runCfg.prog.externAt? pc = none) (hpos : 1 ≤ bs.length) (hle15 : bs.length ≤ 15)
    (hZero : (imm.toNat &&& 63) = 0)
    (hdec : X86.decode bs = some ((if isLeft then X86.Instr.shld else X86.Instr.shrd) .Q64 (.reg dst) src (.imm imm), bs.length)) :
    X86L1StepSim ctx (X86.codeAt pc bs) pc (fun pc' _ _ => pc' = pc + BitVec.ofNat 64 bs.length)
      locMap locMap [] := by
  intro rb env k _; refine l1_start fun hag => ?_
  rw [wpOps_nil_eq]
  have hId : ∀ s : X86.State, s.writeReg64 dst (s.readReg64 dst) = s := fun s => by
    cases s; cases dst <;> rfl
  have hQQ : (OpSize.Q64 == OpSize.Q64) = true := rfl
  refine reaches_lift_det (X86.reaches_step_pure_det (rb' := rb) hext hpos hle15 hdec
    (fun s hrun hrip hrb => by
      subst hrb; cases isLeft <;>
        (dsimp only [X86.execInstPure, X86.execInstWithSvc]; simp [X86.evalShldShrd, X86.readRmOperand,
          X86.writeRmOperand, X86.readShiftCount, CpuState.readRegSize, CpuState.writeRegSize,
          hQQ, hZero, hId, X86.EvalResult.pure, CpuState.setRip, X86Regs.ofState, hrun, hrip]))
    (by cases isLeft <;> rfl) (by cases isLeft <;> rfl)) hag rfl

/-- L0 → L1 rule for `shld`/`shrd r64, r64, imm` when `1 ≤ imm &&& 63` (exact `cf/zf/sf/pf`,
    exact `of` when `count = 1` and `.undef .bool` otherwise, `af` undef). -/
theorem l1_rule_shld_shrd64_reg_imm {A : V4Arch X86.SepProp} (ctx : X86L1Ctx A)
    {pc : BitVec 64} {bs : List (BitVec 8)} {isLeft : Bool} {dst src : Reg64} {imm : BitVec 8}
    {locMap : X86LocMap} {vDst vSrc : VarId}
    (hext : ctx.runCfg.prog.externAt? pc = none) (hpos : 1 ≤ bs.length) (hle15 : bs.length ≤ 15)
    (hNz : 1 ≤ (imm.toNat &&& 63))
    (hdec : X86.decode bs = some ((if isLeft then X86.Instr.shld else X86.Instr.shrd) .Q64 (.reg dst) src (.imm imm), bs.length))
    (hDst : locMap (.gpr dst) = some vDst) (hSrc : locMap (.gpr src) = some vSrc) :
    X86L1StepSim ctx (X86.codeAt pc bs) pc (fun pc' _ _ => pc' = pc + BitVec.ofNat 64 bs.length)
      locMap (shldShrd64LocMap locMap dst) (shldShrd64ImmOps isLeft imm vDst vSrc) := by
  intro rb env k _; refine l1_start fun hag => ?_
  let cnt := imm.toNat &&& 63
  have hLt64 : cnt < 64 := by
    have : imm.toNat &&& 63 < 2 ^ 6 := Nat.and_lt_two_pow imm.toNat (show 63 < 2 ^ 6 by decide)
    simpa [cnt] using this
  have hNe0 : (cnt == 0) = false := by simp [beq_eq_false_iff_ne]; omega
  have hNe64 : (cnt == 64) = false := by simp [beq_eq_false_iff_ne]; omega
  have hNotGt : ¬ (cnt > 64) := by omega
  let comp := 64 - cnt
  have hCompLt : comp < 64 := by omega
  let cfIdx := if isLeft then comp else cnt - 1
  have hCfLt : cfIdx < 64 := by cases isLeft <;> dsimp [cfIdx] <;> omega
  let a := rb.readReg64 dst
  let b := rb.readReg64 src
  let p1 := if isLeft then a <<< cnt else a >>> cnt
  let p2 := if isLeft then b >>> comp else b <<< comp
  let res := p1 ||| p2
  let cf := a.getLsbD cfIdx
  let zf := res == 0#64
  let sf := res.getLsbD 63
  let dstMsb := a.getLsbD 63
  let ofExact := sf != dstMsb
  let rf : RFlags :=
    { cf, pf := X86.parity8 (res.truncate 8), af := false, zf, sf,
      of := if cnt == 1 then ofExact else false, df := rb.rflags.df }
  let rb' := (rb.writeReg64 dst res).setRFlags rf
  let xsPre : List Val :=
    [ .bool dstMsb, .bool sf, .bool zf, .bool cf, .int .w64 ((a >>> cfIdx) &&& 1#64)
    , .int .w64 (a >>> cfIdx), .int .w64 0#64, .int .w64 1#64, .int .w64 (BitVec.ofNat 64 cfIdx)
    , .int .w64 res, .int .w64 p2, .int .w64 p1
    , .int .w64 (BitVec.ofNat 64 comp), .int .w64 (BitVec.ofNat 64 cnt) ]
  have hCntMod : (BitVec.ofNat 64 cnt).toNat % 64 = cnt := by
    simp [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (Nat.lt_trans hLt64 (show 64 < 2 ^ 64 by decide)), Nat.mod_eq_of_lt hLt64]
  have hCompMod : (BitVec.ofNat 64 comp).toNat % 64 = comp := by
    simp [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (Nat.lt_trans hCompLt (show 64 < 2 ^ 64 by decide)), Nat.mod_eq_of_lt hCompLt]
  have hSub1Mod : (BitVec.ofNat 64 (cnt - 1)).toNat % 64 = cnt - 1 := by
    have hlt : cnt - 1 < 64 := by omega
    simp [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (Nat.lt_trans hlt (show 64 < 2 ^ 64 by decide)), Nat.mod_eq_of_lt hlt]
  have hSlt : ∀ x : BitVec 64, x.slt 0#64 = x.getLsbD 63 := fun x => (getLsbD_63_eq_slt_zero x).symm
  have hPre : wpOps A ctx.lm ctx.envCtx ctx.v4Cfg ctx.ab ctx.onExit
      (shldShrd64ImmOps isLeft imm vDst vSrc) env k =
      wpOps A ctx.lm ctx.envCtx ctx.v4Cfg ctx.ab ctx.onExit
        [ if cnt == 1 then .pure .boolXor [1, 0] else .undef .bool
        , .pure (.trunc .w64 .w8) [10], .pure .parity8 [0], .undef .bool ] (xsPre ++ env) k := by
    cases isLeft <;>
      simp only [shldShrd64ImmOps, wpOps_pure_cons, CorePureOp.isDiv, envGetList, List.map,
        envGet_cons_succ, envGet_zero, x86EnvAgrees_lookup_gpr hag hDst,
        x86EnvAgrees_lookup_gpr hag hSrc, evalCorePureOp, evalBinOp, evalCmpPred, argAt,
        List.getD, List.getElem?_cons_zero, List.getElem?_cons_succ, Option.getD_some,
        asInt_int, W.bits, Bool.false_eq_true, ↓reduceIte, hCntMod, hCompMod, hSub1Mod,
        lshr_and_one_ne_zero, hSlt, List.cons_append, List.nil_append,
        xsPre, cnt, comp, cfIdx, a, b, p1, p2, res, cf, zf, sf, dstMsb]
  rw [hPre]
  have hQQ : (OpSize.Q64 == OpSize.Q64) = true := rfl
  refine reaches_lift_undef (X86.reaches_step_pure (nextPc := pc + BitVec.ofNat 64 bs.length) (ug := 0#16)
    (uf := { af := true, of := cnt != 1 }) (rb' := rb') hext hpos hle15 hdec
    (fun s hrun hrip hrb => by
      subst hrb; cases isLeft <;>
        (dsimp only [X86.execInstPure, X86.execInstWithSvc]; simp [X86.evalShldShrd, X86.readRmOperand,
          X86.writeRmOperand, X86.readShiftCount, CpuState.readRegSize, CpuState.readReg64,
          CpuState.writeRegSize, CpuState.writeReg64, CpuState.setRFlags, CpuState.setRip,
          X86.opSizeMask, and_allOnes64, OpSize.bits, hQQ, hNe0, hNe64, hNotGt, X86Regs.ofState,
          X86Regs.readReg64, X86Regs.writeReg64, X86Regs.setRFlags, hrun, hrip, rb', rf, cnt,
          comp, cfIdx, a, b, p1, p2, res, cf, zf, sf, ofExact, dstMsb]))
    (by cases isLeft <;> rfl) (by cases isLeft <;> rfl))
    fun rbF hAg => ?_
  let xsFinal : List Val :=
    .bool rbF.rflags.af :: .bool rf.pf :: .int .w8 (res.truncate 8) :: .bool rbF.rflags.of :: xsPre
  have hOfEq : cnt == 1 → rbF.rflags.of = ofExact := fun h1 => by
    have h := x86LocEnv_eq_of_agreeExcept hAg (l := .flag .of)
      (by simp [agreeExceptPreservesLoc, rflagsMaskKills, beq_iff_eq.mp h1])
    simpa [x86LocEnv, rb', rf, X86Regs.setRFlags, h1] using h
  have hTail : wpOps A ctx.lm ctx.envCtx ctx.v4Cfg ctx.ab ctx.onExit
      [ if cnt == 1 then .pure .boolXor [1, 0] else .undef .bool
      , .pure (.trunc .w64 .w8) [10], .pure .parity8 [0], .undef .bool ] (xsPre ++ env) k ⊢
      k (xsFinal ++ env) := by
    by_cases h1 : (cnt == 1) = true
    · rw [ite_eq_left h1]
      have hOf := hOfEq h1
      simp only [wpOps_pure_cons, wpOps_undef_singleton, CorePureOp.isDiv, envGetList, List.map,
        envGet_cons_succ, envGet_zero, evalCorePureOp, argAt, List.getD, List.getElem?_cons_zero,
        List.getElem?_cons_succ, Option.getD_some, Val.asBool, Val.asInt, ↓reduceDIte,
        ← parity8_eq_bvPopcnt, List.cons_append, xsPre]
      have hXor : (sf != dstMsb) = rbF.rflags.of := hOf.symm
      rw [hXor]
      simpa [xsFinal, rf, xsPre, List.cons_append] using
        wpOp_undef_inst ctx.hLogic ctx.lm ctx.envCtx ctx.v4Cfg ctx.ab ctx.onExit .bool
          (.bool rf.pf :: .int .w8 (res.truncate 8) :: .bool rbF.rflags.of :: (xsPre ++ env)) k
          (v := .bool rbF.rflags.af) rfl
    · rw [ite_eq_right h1]
      refine X86.Entails.trans (wpOp_undef_inst ctx.hLogic ctx.lm ctx.envCtx ctx.v4Cfg ctx.ab ctx.onExit
        .bool (xsPre ++ env) _ (v := .bool rbF.rflags.of) rfl) ?_
      simp only [wpOps_pure_cons, wpOps_undef_singleton, CorePureOp.isDiv, envGetList, List.map,
        envGet_cons_succ, envGet_zero, evalCorePureOp, argAt, List.getD, List.getElem?_cons_zero,
        Option.getD_some, Val.asInt, ↓reduceDIte, ← parity8_eq_bvPopcnt, List.cons_append, xsPre]
      simpa [xsFinal, rf, xsPre, List.cons_append] using
        wpOp_undef_inst ctx.hLogic ctx.lm ctx.envCtx ctx.v4Cfg ctx.ab ctx.onExit .bool
          (.bool rf.pf :: .int .w8 (res.truncate 8) :: .bool rbF.rflags.of :: (xsPre ++ env)) k
          (v := .bool rbF.rflags.af) rfl
  refine ⟨xsFinal ++ env, hTail, ?_, rfl⟩
  have hSh : x86EnvAgrees (shiftLocMap 18 locMap) (xsFinal ++ env) rb :=
    x86EnvAgrees_push_list hag xsFinal
  refine x86EnvAgrees_setLocs _ (fun l v hm => by
    simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at hm
    rcases hm with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · have h := x86LocEnv_eq_of_agreeExcept hAg (l := .gpr dst) (by simp [agreeExceptPreservesLoc])
      simpa [xsFinal, xsPre, envGet_cons_succ, x86LocEnv, rb', X86Regs.readReg64,
        X86Regs.setRFlags, X86Regs.writeReg64, regFile_get_set_eq] using h.symm
    · have h := x86LocEnv_eq_of_agreeExcept hAg (l := .flag .cf) (by simp [agreeExceptPreservesLoc, rflagsMaskKills])
      simpa [xsFinal, xsPre, envGet_cons_succ, x86LocEnv, rb', rf, X86Regs.setRFlags] using h.symm
    · have h := x86LocEnv_eq_of_agreeExcept hAg (l := .flag .zf) (by simp [agreeExceptPreservesLoc, rflagsMaskKills])
      simpa [xsFinal, xsPre, envGet_cons_succ, x86LocEnv, rb', rf, X86Regs.setRFlags] using h.symm
    · have h := x86LocEnv_eq_of_agreeExcept hAg (l := .flag .sf) (by simp [agreeExceptPreservesLoc, rflagsMaskKills])
      simpa [xsFinal, xsPre, envGet_cons_succ, x86LocEnv, rb', rf, X86Regs.setRFlags] using h.symm
    · rfl
    · have h := x86LocEnv_eq_of_agreeExcept hAg (l := .flag .pf) (by simp [agreeExceptPreservesLoc, rflagsMaskKills])
      simpa [xsFinal, xsPre, envGet_cons_succ, x86LocEnv, rb', rf, X86Regs.setRFlags] using h.symm
    · rfl) (fun l v hl hNot => by
    rw [x86EnvAgrees_lookup hSh hl]
    cases l with
    | gpr g =>
        have hne : g ≠ dst := fun h => by subst h; exact hNot 13 (by simp)
        simpa [x86LocEnv, rb', X86Regs.readReg64, X86Regs.setRFlags, X86Regs.writeReg64, regFile_get_set_ne _ hne] using
          (x86LocEnv_eq_of_agreeExcept hAg (l := .gpr g) (by simp [agreeExceptPreservesLoc])).symm
    | xmm x =>
        simpa [x86LocEnv, rb', X86Regs.readXmm, X86Regs.setRFlags, X86Regs.writeReg64] using
          (x86LocEnv_eq_of_agreeExcept hAg (l := .xmm x) rfl).symm
    | ymmHi x =>
        simpa [x86LocEnv, rb', X86Regs.readYmmHi, X86Regs.setRFlags, X86Regs.writeReg64] using
          (x86LocEnv_eq_of_agreeExcept hAg (l := .ymmHi x) rfl).symm
    | flag fl =>
        cases fl with
        | df =>
            simpa [x86LocEnv, rb', rf, X86Regs.setRFlags] using
              (x86LocEnv_eq_of_agreeExcept hAg (l := .flag .df) rfl).symm
        | cf => exact absurd (by simp) (hNot 7) | zf => exact absurd (by simp) (hNot 6)
        | sf => exact absurd (by simp) (hNot 5) | of => exact absurd (by simp) (hNot 3)
        | pf => exact absurd (by simp) (hNot 1) | af => exact absurd (by simp) (hNot 0))

/-! ## 9. Atomic & Swap Operations (`xchg`, `xadd`, `cmpxchg`, `lock*`) -/

/-- L0 → L1 rule for `xchg r64, r64` (zero IR ops: purely swaps `locMap` bindings). -/
theorem l1_rule_xchg_reg64_reg64 {A : V4Arch X86.SepProp} (ctx : X86L1Ctx A)
    {pc : BitVec 64} {bs : List (BitVec 8)} {dst src : Reg64} {locMap : X86LocMap}
    {vDst vSrc : VarId}
    (hext : ctx.runCfg.prog.externAt? pc = none) (hpos : 1 ≤ bs.length) (hle15 : bs.length ≤ 15)
    (hdec : X86.decode bs = some (.xchg .Q64 (.reg dst) (.reg src), bs.length))
    (hDst : locMap (.gpr dst) = some vDst) (hSrc : locMap (.gpr src) = some vSrc) :
    X86L1StepSim ctx (X86.codeAt pc bs) pc (fun pc' _ _ => pc' = pc + BitVec.ofNat 64 bs.length)
      locMap (setLocsMap locMap [(.gpr dst, vSrc), (.gpr src, vDst)]) [] := by
  intro rb env k _; refine l1_start fun hag => ?_
  rw [wpOps_nil_eq]
  let rb' := (rb.writeReg64 dst (rb.readReg64 src)).writeReg64 src (rb.readReg64 dst)
  have hag' : x86EnvAgrees (setLocsMap locMap [(.gpr dst, vSrc), (.gpr src, vDst)]) env rb' := by
    refine x86EnvAgrees_setLocs _ (fun l v hm => by
      simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at hm
      rcases hm with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · by_cases hEq : dst = src
        · subst hEq; rw [x86EnvAgrees_lookup_gpr hag hSrc]
          simp [rb', x86LocEnv, reg64_read_write_eq]
        · rw [x86EnvAgrees_lookup_gpr hag hSrc]
          simp [rb', x86LocEnv, reg64_read_write_ne _ hEq, reg64_read_write_eq]
      · rw [x86EnvAgrees_lookup_gpr hag hDst]
        simp [rb', x86LocEnv, reg64_read_write_eq]) (fun l v hl hNot => by
      rw [x86EnvAgrees_lookup hag hl]
      cases l with
      | gpr g =>
          have h1 : g ≠ dst := fun h => by subst h; exact hNot vSrc (by simp)
          have h2 : g ≠ src := fun h => by subst h; exact hNot vDst (by simp)
          simp [rb', x86LocEnv, reg64_read_write_ne _ h2, reg64_read_write_ne _ h1]
      | xmm _ | ymmHi _ => rfl | flag f => cases f <;> rfl)
  refine reaches_lift_det (X86.reaches_step_pure_det (rb' := rb') hext hpos hle15 hdec
    fun s hrun hrip hrb => by
      subst hrb
      (dsimp only [X86.execInstPure, X86.execInstWithSvc]; simp [X86.readRmOperand, X86.writeRmOperand,
        CpuState.readRegSize, CpuState.writeRegSize, CpuState.readReg64, CpuState.writeReg64,
        CpuState.setRip, X86.EvalResult.pure, X86Regs.ofState, X86Regs.readReg64,
        X86Regs.writeReg64, hrun, hrip, rb'])) hag' rfl

/-- L1 op sequence for atomic `xchg [base + disp], reg64` (via `Op.rmwAtm .xchg .w64 .seqCst`). -/
@[expose] def xchgMem64Ops (disp : BitVec 64) (vBase vReg : VarId) : List Op :=
  baseDispOps disp vBase ++ [.rmwAtm .xchg .w64 .seqCst 0 (vReg + 2)]

/-- L0 → L1 rule for `xchg [base + disp], r64` (covers both `.xchg` and `.xchgMem`).
    Gated on `ctx.lm = .erased` because memory `xchg` emits `.nonDit [old, reg]` in `X86.stepEffects`. -/
theorem l1_rule_xchg_mem64_reg64 {A : V4Arch X86.SepProp} (ctx : X86L1Ctx A) (hlm : ctx.lm = .erased)
    {pc disp : BitVec 64} {bs : List (BitVec 8)} {base reg : Reg64} {inst : X86.Instr}
    {locMap : X86LocMap} {vBase vReg : VarId}
    (hext : ctx.runCfg.prog.externAt? pc = none) (hpos : 1 ≤ bs.length) (hle15 : bs.length ≤ 15)
    (hInst : inst = .xchg .Q64 (.mem (baseDispAddr base disp)) (.reg reg) ∨
             inst = .xchgMem .Q64 (baseDispAddr base disp) (.reg reg))
    (hdec : X86.decode bs = some (inst, bs.length))
    (hBase : locMap (.gpr base) = some vBase) (hReg : locMap (.gpr reg) = some vReg) :
    X86L1StepSim ctx (X86.codeAt pc bs) pc (fun pc' _ _ => pc' = pc + BitVec.ofNat 64 bs.length)
      locMap (setLocMap (shiftLocMap 3 locMap) (.gpr reg) 0) (xchgMem64Ops disp vBase vReg) := by
  have _ := hlm
  intro rb env k _; refine l1_start fun hag => ?_
  let addr := rb.readReg64 base + disp
  let regVal := rb.readReg64 reg
  rw [xchgMem64Ops, wpOps_baseDisp ctx hag hBase disp, wpOps, wpOp_rmwAtm_x86]
  have hR2 : envGet (.int .w64 (rb.readReg64 base + disp) :: .int .w64 disp :: env) (vReg + 2) = .int .w64 regVal := by
    simpa [envGet_cons_succ] using x86EnvAgrees_lookup_gpr hag hReg
  simp only [envGet_zero, Val.as64, hR2, MemW.bytes, wpOps_nil_eq, Val.encodeLE, Val.decodeLE,
    evalRmwVal, evalRmwBv]
  refine reaches_lift_rmwAtm (n := 8)
    (leak1 := A.emitLeak ctx.lm (.memRead addr .w64))
    (leak2 := A.emitLeak ctx.lm (.memWrite addr .w64))
    (newBsOf := fun _ => AsmCore.leBytes64 regVal)
    (rest := fun memBs => k (.int .w64 (AsmCore.word64OfBytesLE memBs 0) :: .int .w64 addr :: .int .w64 disp :: env)) ?_
  intro memBs hlen
  let oldVal := AsmCore.word64OfBytesLE memBs 0
  let newBs := AsmCore.leBytes64 regVal
  have hNewLen : newBs.length = 8 := rfl
  refine ⟨pc + BitVec.ofNat 64 bs.length, rb.writeReg64 reg oldVal,
    (.int .w64 oldVal :: ([.int .w64 addr, .int .w64 disp] ++ env)), ?_, X86.Entails.rfl,
    x86EnvAgrees_writeReg64 hag reg oldVal, rfl⟩
  refine step_mem_write_ptsTo_writeBytes (rb' := rb.writeReg64 reg oldVal)
    hext hpos hle15 hdec (by rw [hNewLen, hlen]) (by simp [AsmCore.leBytes64])
    (fun s hrun hrip hrb hcanW hcanR hread => ?_) (by rcases hInst with rfl | rfl <;> rfl) (by rcases hInst with rfl | rfl <;> rfl) (by rcases hInst with rfl | rfl <;> rfl)
  subst hrb
  have hcanR8 : s.mem.canRead (s.regs.get base + disp) 8 = true := by rwa [hlen] at hcanR
  have hcanW8 : s.mem.canWrite (s.regs.get base + disp) 8 = true := by rwa [hNewLen] at hcanW
  have hread' : ∀ (i : Nat) (hi : i < memBs.length),
      s.mem.read8 (s.regs.get base + disp + BitVec.ofNat 64 i) = memBs[i]'hi := hread
  rcases hInst with rfl | rfl <;>
    (dsimp only [X86.execInstPure, X86.execInstWithSvc]; simp [X86.readRmOperand, X86.writeRmOperand,
      X86.readOpSize, X86.writeOpSize, evalAddr_baseDisp, CpuState.readReg64, hcanR8, hcanW8,
      read64_of_memBs hlen hread', X86.mem_write64_eq_writeBytes, CpuState.readRegSize,
      CpuState.writeRegSize, CpuState.writeReg64, CpuState.setMem, CpuState.setRip,
      X86.EvalResult.pure, X86Regs.ofState, X86Regs.readReg64, X86Regs.writeReg64, hrun, hrip,
      oldVal, regVal])

/-- L1 op sequence for `xadd`/`lockXadd [base + disp], r64`: atomic add RMW + exact 6 add flags
    (`cf, zf, sf, of, pf`, `af` killed). -/
@[expose] def xaddMem64Ops (disp : BitVec 64) (vBase vReg : VarId) : List Op :=
  baseDispOps disp vBase ++
    [ .rmwAtm .add .w64 .seqCst 0 (vReg + 2)   -- +2: old (len=3)
    , .pure (.bin .add .w64) [0, vReg + 3]     -- +3: sum (0:sum, 1:old)
    , .pure (.const .w64 0#64) []              -- +4: 0   (0:0, 1:sum, 2:old)
    , .pure (.ovf .addU .w64) [2, vReg + 5]    -- +5: cf
    , .pure (.cmp .eq .w64) [2, 1]             -- +6: zf
    , .pure (.cmp .slt .w64) [3, 2]            -- +7: sf
    , .pure (.ovf .addS .w64) [5, vReg + 8]    -- +8: of
    , .pure (.trunc .w64 .w8) [5]              -- +9: sum[7:0]
    , .pure .parity8 [0] ]                     -- +10: pf

/-- Updated `X86LocMap` for `xadd`/`lockXadd [base + disp], r64`. -/
@[expose] def xaddMem64LocMap (locMap : X86LocMap) (reg : Reg64) : X86LocMap :=
  setLocsMap (killLocMap (shiftLocMap 11 locMap) (.flag .af))
    [(.gpr reg, 8), (.flag .cf, 5), (.flag .zf, 4), (.flag .sf, 3), (.flag .of, 2), (.flag .pf, 0)]

/-- L0 → L1 rule for `xadd`/`lockXadd [base + disp], r64`.
    Gated on `ctx.lm = .erased` because `xadd`/`lockXadd` emits `.nonDit [old, reg]` in `X86.stepEffects`. -/
theorem l1_rule_xadd_mem64_reg64 {A : V4Arch X86.SepProp} (ctx : X86L1Ctx A) (hlm : ctx.lm = .erased)
    {pc disp : BitVec 64} {bs : List (BitVec 8)} {base reg : Reg64} {inst : X86.Instr}
    {locMap : X86LocMap} {vBase vReg : VarId}
    (hext : ctx.runCfg.prog.externAt? pc = none) (hpos : 1 ≤ bs.length) (hle15 : bs.length ≤ 15)
    (hInst : inst = .xadd .Q64 (.mem (baseDispAddr base disp)) (.reg reg) ∨
             inst = .lockXadd .Q64 (baseDispAddr base disp) (.reg reg))
    (hdec : X86.decode bs = some (inst, bs.length))
    (hBase : locMap (.gpr base) = some vBase) (hReg : locMap (.gpr reg) = some vReg) :
    X86L1StepSim ctx (X86.codeAt pc bs) pc (fun pc' _ _ => pc' = pc + BitVec.ofNat 64 bs.length)
      locMap (xaddMem64LocMap locMap reg) (xaddMem64Ops disp vBase vReg) := by
  have _ := hlm
  intro rb env k _; refine l1_start fun hag => ?_
  let addr := rb.readReg64 base + disp
  let regVal := rb.readReg64 reg
  rw [xaddMem64Ops, wpOps_baseDisp ctx hag hBase disp, wpOps, wpOp_rmwAtm_x86]
  have hR2 : envGet (.int .w64 (rb.readReg64 base + disp) :: .int .w64 disp :: env) (vReg + 2) = .int .w64 regVal := by
    simpa [envGet_cons_succ] using x86EnvAgrees_lookup_gpr hag hReg
  simp only [envGet_zero, Val.as64, hR2, MemW.bytes, Val.encodeLE, Val.decodeLE, evalRmwVal, evalRmwBv]
  refine reaches_lift_rmwAtm (n := 8)
    (leak1 := A.emitLeak ctx.lm (.memRead addr .w64))
    (leak2 := A.emitLeak ctx.lm (.memWrite addr .w64))
    (newBsOf := fun memBs => AsmCore.leBytes64 (AsmCore.word64OfBytesLE memBs 0 + regVal))
    (rest := fun memBs => wpOps A ctx.lm ctx.envCtx ctx.v4Cfg ctx.ab ctx.onExit
      [ .pure (.bin .add .w64) [0, vReg + 3], .pure (.const .w64 0#64) []
      , .pure (.ovf .addU .w64) [2, vReg + 5], .pure (.cmp .eq .w64) [2, 1]
      , .pure (.cmp .slt .w64) [3, 2], .pure (.ovf .addS .w64) [5, vReg + 8]
      , .pure (.trunc .w64 .w8) [5], .pure .parity8 [0] ]
      (.int .w64 (AsmCore.word64OfBytesLE memBs 0) :: .int .w64 addr :: .int .w64 disp :: env) k) ?_
  intro memBs hlen
  let oldVal := AsmCore.word64OfBytesLE memBs 0
  let sumVal := oldVal + regVal
  let rf := (X86.computeAdd .Q64 oldVal regVal false rb.rflags.df).2
  let rb' := (rb.writeReg64 reg oldVal).setRFlags rf
  let xs : List Val :=
    [ .bool (bvPopcnt (sumVal.truncate 8) % 2 == 0), .int .w8 (sumVal.truncate 8)
    , .bool (evalOvfPred .addS .w64 oldVal regVal), .bool (evalCmpPred .slt .w64 sumVal 0#64)
    , .bool (evalCmpPred .eq .w64 sumVal 0#64), .bool (evalOvfPred .addU .w64 oldVal regVal)
    , .int .w64 0#64, .int .w64 sumVal, .int .w64 oldVal, .int .w64 addr, .int .w64 disp ]
  have hWpTail : wpOps A ctx.lm ctx.envCtx ctx.v4Cfg ctx.ab ctx.onExit
      [ .pure (.bin .add .w64) [0, vReg + 3], .pure (.const .w64 0#64) []
      , .pure (.ovf .addU .w64) [2, vReg + 5], .pure (.cmp .eq .w64) [2, 1]
      , .pure (.cmp .slt .w64) [3, 2], .pure (.ovf .addS .w64) [5, vReg + 8]
      , .pure (.trunc .w64 .w8) [5], .pure .parity8 [0] ]
      (.int .w64 oldVal :: .int .w64 addr :: .int .w64 disp :: env) k = k (xs ++ env) := by
    simp only [wpOps_pure_cons, wpOps_nil_eq, CorePureOp.isDiv, envGetList, List.map,
      envGet_cons_succ, envGet_zero, x86EnvAgrees_lookup_gpr hag hReg, evalCorePureOp,
      evalBinOp, argAt, List.getD, List.getElem?_cons_zero, List.getElem?_cons_succ,
      Option.getD_some, asInt_int, List.cons_append, List.nil_append, xs, oldVal,
      regVal, sumVal]
  have hag' : x86EnvAgrees (xaddMem64LocMap locMap reg) (xs ++ env) rb' := by
    have hSK : x86EnvAgrees (killLocMap (shiftLocMap 11 locMap) (.flag .af)) (xs ++ env) rb :=
      x86EnvAgrees_kill (x86EnvAgrees_push_list hag xs) (.flag .af)
    refine x86EnvAgrees_setLocs _ (fun l v hm => by
      simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at hm
      have hShift : (1 <<< OpSize.Q64.bits) = 2 ^ 64 := rfl
      have h63 : 64 - 1 = 63 := rfl
      have hSum : BitVec.ofNat 64 (oldVal.toNat + regVal.toNat + 0) = sumVal := by
        apply BitVec.eq_of_toNat_eq; simp [sumVal]
      rcases hm with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · simp [xs, rb', x86LocEnv, X86Regs.readReg64, X86Regs.setRFlags, X86Regs.writeReg64, regFile_get_set_eq]
      · simp only [xs, rb', rf, envGet_cons_succ, envGet_zero, List.cons_append, x86LocEnv,
          X86Regs.setRFlags, X86.computeAdd, X86.opSizeMask, and_allOnes64, Bool.false_eq_true,
          ↓reduceIte, Nat.add_zero, hShift, ge_iff_le, addU_cf_eq]
      · simp only [xs, rb', rf, envGet_cons_succ, envGet_zero, List.cons_append, x86LocEnv,
          X86Regs.setRFlags, X86.computeAdd, X86.opSizeMask, and_allOnes64, Bool.false_eq_true,
          ↓reduceIte, hSum, evalCmpPred]
      · simp only [xs, rb', rf, envGet_cons_succ, envGet_zero, List.cons_append, x86LocEnv,
          X86Regs.setRFlags, X86.computeAdd, X86.opSizeMask, and_allOnes64, Bool.false_eq_true,
          ↓reduceIte, hSum, OpSize.bits, h63, getLsbD_63_eq_slt_zero]
      · simp only [xs, rb', rf, envGet_cons_succ, envGet_zero, List.cons_append, x86LocEnv,
          X86Regs.setRFlags, X86.computeAdd, X86.opSizeMask, and_allOnes64, Bool.false_eq_true,
          ↓reduceIte, hSum, OpSize.bits, h63, sumVal, addS_of_eq]
      · simp only [xs, rb', rf, envGet_zero, List.cons_append, x86LocEnv,
          X86Regs.setRFlags, X86.computeAdd, X86.opSizeMask, and_allOnes64, Bool.false_eq_true,
          ↓reduceIte, hSum, parity8_eq_bvPopcnt]) (fun l v hl hNot => by
      rw [x86EnvAgrees_lookup hSK hl]
      cases l with
      | gpr g =>
          have hne : g ≠ reg := fun h => by subst h; exact hNot 8 (by simp)
          simp [rb', x86LocEnv, X86Regs.readReg64, X86Regs.setRFlags, X86Regs.writeReg64, regFile_get_set_ne _ hne]
      | xmm _ | ymmHi _ => rfl
      | flag fl =>
          cases fl with
          | df => simp [rb', rf, x86LocEnv, X86Regs.setRFlags, X86.computeAdd]
          | af => simp [killLocMap] at hl
          | cf => exact absurd (by simp) (hNot 5) | zf => exact absurd (by simp) (hNot 4)
          | sf => exact absurd (by simp) (hNot 3) | of => exact absurd (by simp) (hNot 2)
          | pf => exact absurd (by simp) (hNot 0))
  refine ⟨pc + BitVec.ofNat 64 bs.length, rb', xs ++ env, ?_, X86.Entails.of_eq hWpTail, hag', rfl⟩
  let newBs := AsmCore.leBytes64 sumVal
  have hNewLen : newBs.length = 8 := rfl
  refine step_mem_write_ptsTo_writeBytes (rb' := rb')
    hext hpos hle15 hdec (by rw [hNewLen, hlen]) (by simp [AsmCore.leBytes64])
    (fun s hrun hrip hrb hcanW hcanR hread => ?_) (by rcases hInst with rfl | rfl <;> rfl) (by rcases hInst with rfl | rfl <;> rfl) (by rcases hInst with rfl | rfl <;> rfl)
  subst hrb
  have hcanR8 : s.mem.canRead (s.regs.get base + disp) 8 = true := by rwa [hlen] at hcanR
  have hcanW8 : s.mem.canWrite (s.regs.get base + disp) 8 = true := by rwa [hNewLen] at hcanW
  have hSumEq' : (X86.computeAdd .Q64 (AsmCore.word64OfBytesLE memBs 0) (s.regs.get reg) false s.rflags.df).1 =
      AsmCore.word64OfBytesLE memBs 0 + s.regs.get reg := by
    simp [X86.computeAdd, X86.opSizeMask, and_allOnes64]
    apply BitVec.eq_of_toNat_eq; simp
  have hread' : ∀ (i : Nat) (hi : i < memBs.length),
      s.mem.read8 (s.regs.get base + disp + BitVec.ofNat 64 i) = memBs[i]'hi := hread
  rcases hInst with rfl | rfl <;>
    (dsimp only [X86.execInstPure, X86.execInstWithSvc]; simp [X86.evalXadd, X86.readRmOperand, X86.writeRmOperand,
      X86.readOpSize, X86.writeOpSize, evalAddr_baseDisp, CpuState.readReg64, hcanR8, hcanW8,
      read64_of_memBs hlen hread', hSumEq', X86.mem_write64_eq_writeBytes, CpuState.readRegSize,
      CpuState.writeRegSize, CpuState.writeReg64, CpuState.setMem, CpuState.setRFlags,
      CpuState.setRip, X86.EvalResult.pure, X86Regs.ofState, X86Regs.readReg64, X86Regs.writeReg64,
      X86Regs.setRFlags, hrun, hrip, rb', rf, oldVal, regVal])

/-- L1 op sequence for `cmpxchg`/`lockCmpxchg [base + disp], r64`: atomic CAS (`Op.casAtm .w64`)
    updating `rax := old` (on match `rax == old` already holds, on mismatch `rax` receives `old`)
    + exact 6 sub flags (`computeSub .Q64 rax old`, `af` killed). -/
@[expose] def cmpxchgMem64Ops (disp : BitVec 64) (vBase vRax vSrc : VarId) : List Op :=
  baseDispOps disp vBase ++
    [ .casAtm .w64 .seqCst .seqCst 0 (vRax + 2) (vSrc + 2)  -- +2: old
    , .pure (.bin .sub .w64) [vRax + 3, 0]                   -- +3: diff = rax - old
    , .pure (.const .w64 0#64) []                            -- +4: 0
    , .pure (.ovf .subU .w64) [vRax + 5, 2]                  -- +5: cf
    , .pure (.cmp .eq .w64) [2, 1]                           -- +6: zf
    , .pure (.cmp .slt .w64) [3, 2]                          -- +7: sf
    , .pure (.ovf .subS .w64) [vRax + 8, 5]                  -- +8: of
    , .pure (.trunc .w64 .w8) [5]                            -- +9: diff[7:0]
    , .pure .parity8 [0] ]                                   -- +10: pf

/-- Updated `X86LocMap` for `cmpxchg`/`lockCmpxchg [base + disp], r64`. -/
@[expose] def cmpxchgMem64LocMap (locMap : X86LocMap) : X86LocMap :=
  setLocsMap (killLocMap (shiftLocMap 11 locMap) (.flag .af))
    [(.gpr .rax, 8), (.flag .cf, 5), (.flag .zf, 4), (.flag .sf, 3), (.flag .of, 2), (.flag .pf, 0)]

/-- L0 → L1 rule for `cmpxchg`/`lockCmpxchg [base + disp], r64`.
    Gated on `ctx.lm = .erased` because `cmpxchg` emits `.nonDit [rax, old, src]` in `X86.stepEffects`
    and its `.casAtm` mismatch path omits `.memWrite` relative to hardware RMW. -/
theorem l1_rule_cmpxchg_mem64_reg64 {A : V4Arch X86.SepProp} (ctx : X86L1Ctx A) (hlm : ctx.lm = .erased)
    {pc disp : BitVec 64} {bs : List (BitVec 8)} {base src : Reg64} {inst : X86.Instr}
    {locMap : X86LocMap} {vBase vRax vSrc : VarId}
    (hext : ctx.runCfg.prog.externAt? pc = none) (hpos : 1 ≤ bs.length) (hle15 : bs.length ≤ 15)
    (hInst : inst = .cmpxchg .Q64 (.mem (baseDispAddr base disp)) (.reg src) ∨
             inst = .lockCmpxchg .Q64 (baseDispAddr base disp) (.reg src))
    (hdec : X86.decode bs = some (inst, bs.length))
    (hBase : locMap (.gpr base) = some vBase) (hRax : locMap (.gpr .rax) = some vRax)
    (hSrc : locMap (.gpr src) = some vSrc) :
    X86L1StepSim ctx (X86.codeAt pc bs) pc (fun pc' _ _ => pc' = pc + BitVec.ofNat 64 bs.length)
      locMap (cmpxchgMem64LocMap locMap) (cmpxchgMem64Ops disp vBase vRax vSrc) := by
  have _ := hlm
  intro rb env k _; refine l1_start fun hag => ?_
  let addr := rb.readReg64 base + disp
  let raxVal := rb.readReg64 .rax
  let srcVal := rb.readReg64 src
  rw [cmpxchgMem64Ops, wpOps_baseDisp ctx hag hBase disp, wpOps, wpOp_casAtm_x86]
  have hA2 : envGet (.int .w64 (rb.readReg64 base + disp) :: .int .w64 disp :: env) (vRax + 2) = .int .w64 raxVal := by
    simpa [envGet_cons_succ] using x86EnvAgrees_lookup_gpr hag hRax
  have hS2 : envGet (.int .w64 (rb.readReg64 base + disp) :: .int .w64 disp :: env) (vSrc + 2) = .int .w64 srcVal := by
    simpa [envGet_cons_succ] using x86EnvAgrees_lookup_gpr hag hSrc
  simp only [envGet_zero, Val.as64, hA2, hS2, MemW.bytes, Val.encodeLE, Val.decodeLE]
  refine reaches_lift_casAtm (n := 8)
    (leak := A.emitLeak ctx.lm (.memRead addr .w64))
    (innerLeak := fun memBs =>
      if decide (Val.int .w64 (AsmCore.word64OfBytesLE memBs 0) = .int .w64 raxVal) then
        A.emitLeak ctx.lm (.memWrite addr .w64)
      else X86.emp)
    (newBsOf := fun memBs =>
      if decide (Val.int .w64 (AsmCore.word64OfBytesLE memBs 0) = .int .w64 raxVal) then
        AsmCore.leBytes64 srcVal
      else memBs)
    (rest := fun memBs => wpOps A ctx.lm ctx.envCtx ctx.v4Cfg ctx.ab ctx.onExit
      [ .pure (.bin .sub .w64) [vRax + 3, 0], .pure (.const .w64 0#64) []
      , .pure (.ovf .subU .w64) [vRax + 5, 2], .pure (.cmp .eq .w64) [2, 1]
      , .pure (.cmp .slt .w64) [3, 2], .pure (.ovf .subS .w64) [vRax + 8, 5]
      , .pure (.trunc .w64 .w8) [5], .pure .parity8 [0] ]
      (.int .w64 (AsmCore.word64OfBytesLE memBs 0) :: .int .w64 addr :: .int .w64 disp :: env) k) ?_
  intro memBs hlen
  let oldVal := AsmCore.word64OfBytesLE memBs 0
  let diffVal := raxVal - oldVal
  let rf := (X86.computeSub .Q64 raxVal oldVal false rb.rflags.df).2
  let rb' := (rb.writeReg64 .rax oldVal).setRFlags rf
  let xs : List Val :=
    [ .bool (bvPopcnt (diffVal.truncate 8) % 2 == 0), .int .w8 (diffVal.truncate 8)
    , .bool (evalOvfPred .subS .w64 raxVal oldVal), .bool (evalCmpPred .slt .w64 diffVal 0#64)
    , .bool (evalCmpPred .eq .w64 diffVal 0#64), .bool (evalOvfPred .subU .w64 raxVal oldVal)
    , .int .w64 0#64, .int .w64 diffVal, .int .w64 oldVal, .int .w64 addr, .int .w64 disp ]
  have hWpTail : wpOps A ctx.lm ctx.envCtx ctx.v4Cfg ctx.ab ctx.onExit
      [ .pure (.bin .sub .w64) [vRax + 3, 0], .pure (.const .w64 0#64) []
      , .pure (.ovf .subU .w64) [vRax + 5, 2], .pure (.cmp .eq .w64) [2, 1]
      , .pure (.cmp .slt .w64) [3, 2], .pure (.ovf .subS .w64) [vRax + 8, 5]
      , .pure (.trunc .w64 .w8) [5], .pure .parity8 [0] ]
      (.int .w64 oldVal :: .int .w64 addr :: .int .w64 disp :: env) k = k (xs ++ env) := by
    simp only [wpOps_pure_cons, wpOps_nil_eq, CorePureOp.isDiv, envGetList, List.map,
      envGet_cons_succ, envGet_zero, x86EnvAgrees_lookup_gpr hag hRax, evalCorePureOp,
      evalBinOp, argAt, List.getD, List.getElem?_cons_zero, List.getElem?_cons_succ,
      Option.getD_some, asInt_int, List.cons_append, List.nil_append, xs, oldVal,
      raxVal, diffVal]
  have hag' : x86EnvAgrees (cmpxchgMem64LocMap locMap) (xs ++ env) rb' := by
    have hSK : x86EnvAgrees (killLocMap (shiftLocMap 11 locMap) (.flag .af)) (xs ++ env) rb :=
      x86EnvAgrees_kill (x86EnvAgrees_push_list hag xs) (.flag .af)
    refine x86EnvAgrees_setLocs _ (fun l v hm => by
      simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at hm
      have h63 : 64 - 1 = 63 := rfl
      rcases hm with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · simp [xs, rb', x86LocEnv, X86Regs.readReg64, X86Regs.setRFlags, X86Regs.writeReg64, regFile_get_set_eq]
      · simp only [xs, rb', rf, envGet_cons_succ, envGet_zero, List.cons_append, x86LocEnv,
          X86Regs.setRFlags, X86.computeSub, X86.opSizeMask, and_allOnes64, Bool.false_eq_true,
          ↓reduceIte, Nat.add_zero, subU_cf_eq]
      · simp only [xs, rb', rf, envGet_cons_succ, envGet_zero, List.cons_append, x86LocEnv,
          X86Regs.setRFlags, X86.computeSub, X86.opSizeMask, and_allOnes64, Bool.false_eq_true,
          ↓reduceIte, BitVec.sub_zero, evalCmpPred, diffVal]
      · simp only [xs, rb', rf, envGet_cons_succ, envGet_zero, List.cons_append, x86LocEnv,
          X86Regs.setRFlags, X86.computeSub, X86.opSizeMask, and_allOnes64, Bool.false_eq_true,
          ↓reduceIte, BitVec.sub_zero, OpSize.bits, h63, getLsbD_63_eq_slt_zero, diffVal]
      · simp only [xs, rb', rf, envGet_cons_succ, envGet_zero, List.cons_append, x86LocEnv,
          X86Regs.setRFlags, X86.computeSub, X86.opSizeMask, and_allOnes64, Bool.false_eq_true,
          ↓reduceIte, BitVec.sub_zero, OpSize.bits, h63, subS_of_eq]
      · simp only [xs, rb', rf, envGet_zero, List.cons_append, x86LocEnv,
          X86Regs.setRFlags, X86.computeSub, X86.opSizeMask, and_allOnes64, Bool.false_eq_true,
          ↓reduceIte, BitVec.sub_zero, parity8_eq_bvPopcnt, diffVal]) (fun l v hl hNot => by
      rw [x86EnvAgrees_lookup hSK hl]
      cases l with
      | gpr g =>
          have hne : g ≠ .rax := fun h => by subst h; exact hNot 8 (by simp)
          simp [rb', x86LocEnv, X86Regs.readReg64, X86Regs.setRFlags, X86Regs.writeReg64, regFile_get_set_ne _ hne]
      | xmm _ | ymmHi _ => rfl
      | flag fl =>
          cases fl with
          | df => simp [rb', rf, x86LocEnv, X86Regs.setRFlags, X86.computeSub]
          | af => simp [killLocMap] at hl
          | cf => exact absurd (by simp) (hNot 5) | zf => exact absurd (by simp) (hNot 4)
          | sf => exact absurd (by simp) (hNot 3) | of => exact absurd (by simp) (hNot 2)
          | pf => exact absurd (by simp) (hNot 0))
  refine ⟨pc + BitVec.ofNat 64 bs.length, rb', xs ++ env, ?_, X86.Entails.of_eq hWpTail, hag', rfl⟩
  have hZfIff : rf.zf = true ↔ oldVal = raxVal := by
    simp only [rf, X86.computeSub, X86.opSizeMask, and_allOnes64, BitVec.sub_zero, Bool.false_eq_true,
      ↓reduceIte, beq_iff_eq]
    constructor
    · intro h
      have h1 : raxVal = oldVal := by
        have := congrArg (· + oldVal) h
        simpa [BitVec.sub_add_cancel] using this
      exact h1.symm
    · intro h; rw [h, BitVec.sub_self]
  by_cases hEq : oldVal = raxVal
  · have hDec : decide (Val.int .w64 oldVal = .int .w64 raxVal) = true := by simp [hEq]
    have hZf : rf.zf = true := hZfIff.mpr hEq
    have hRbEq : rb' = rb.setRFlags rf := by
      have hId : rb.writeReg64 .rax oldVal = rb := by
        rw [hEq]; cases rb; rfl
      simp [rb', hId]
    rw [ite_eq_left hDec]
    let newBs := AsmCore.leBytes64 srcVal
    refine step_mem_write_ptsTo_writeBytes (rb' := rb')
      hext hpos hle15 hdec (by rw [show newBs.length = 8 from rfl, hlen])
      (by simp [AsmCore.leBytes64]) (fun s hrun hrip hrb hcanW hcanR hread => ?_)
      (by rcases hInst with rfl | rfl <;> rfl) (by rcases hInst with rfl | rfl <;> rfl) (by rcases hInst with rfl | rfl <;> rfl)
    subst hrb
    have hcanR8 : s.mem.canRead (s.regs.get base + disp) 8 = true := by rwa [hlen] at hcanR
    have hcanW8 : s.mem.canWrite (s.regs.get base + disp) 8 = true := by rwa [show newBs.length = 8 from rfl] at hcanW
    have hread' : ∀ (i : Nat) (hi : i < memBs.length),
        s.mem.read8 (s.regs.get base + disp + BitVec.ofNat 64 i) = memBs[i]'hi := hread
    have hZf' : (X86.computeSub OpSize.Q64 (s.regs.get .rax) (AsmCore.word64OfBytesLE memBs 0) false s.rflags.df).2.zf = true := hZf
    rw [hRbEq]
    rcases hInst with rfl | rfl <;>
      (dsimp only [X86.execInstPure, X86.execInstWithSvc]; simp [X86.evalCmpxchg, X86.readRmOperand,
        X86.writeRmOperand, X86.readOpSize, X86.writeOpSize, evalAddr_baseDisp, CpuState.readReg64,
        hcanR8, hcanW8, read64_of_memBs hlen hread', hZf', X86.mem_write64_eq_writeBytes,
        CpuState.readRegSize, CpuState.setMem, CpuState.setRFlags,
        CpuState.setRip, X86.EvalResult.pure, X86Regs.ofState, X86Regs.readReg64,
        X86Regs.setRFlags, hrun, hrip, rf, oldVal, raxVal, srcVal])
  · have hNeVal : Val.int .w64 oldVal ≠ Val.int .w64 raxVal := fun h => hEq (by injection h)
    have hDec : decide (Val.int .w64 oldVal = .int .w64 raxVal) = false := decide_eq_false hNeVal
    have hZf : rf.zf = false := Bool.eq_false_iff.mpr fun h => hEq (hZfIff.mp h)
    rw [ite_eq_right (show ¬ (decide (Val.int .w64 oldVal = .int .w64 raxVal) = true) by rw [hDec]; decide)]
    refine reaches_strip_agreeExcept (X86.Reaches.step_mem_write_ptsTo (rb' := rb')
      hext hpos hle15 hdec rfl (fun s hrun hrip hrb hcanW hcanR hread => ?_)
      (by rcases hInst with rfl | rfl <;> rfl) (by rcases hInst with rfl | rfl <;> rfl) (by rcases hInst with rfl | rfl <;> rfl))
    subst hrb
    have hcanR8 : s.mem.canRead (s.regs.get base + disp) 8 = true := by rwa [hlen] at hcanR
    have hcanW8 : s.mem.canWrite (s.regs.get base + disp) 8 = true := by rwa [hlen] at hcanW
    have hread' : ∀ (i : Nat) (hi : i < memBs.length),
        s.mem.read8 (s.regs.get base + disp + BitVec.ofNat 64 i) = memBs[i]'hi := hread
    have hZf' : (X86.computeSub OpSize.Q64 (s.regs.get .rax) (AsmCore.word64OfBytesLE memBs 0) false s.rflags.df).2.zf = false := hZf
    have hlf : ∀ (i : Nat) (hi : i < memBs.length),
        s.mem.isLazyFree (s.regs.get base + disp + BitVec.ofNat 64 i) = false :=
      fun i hi => canRead_isLazyFree hcanR hi
    rcases hInst with rfl | rfl <;>
      ((dsimp only [X86.execInstPure, X86.execInstWithSvc]; simp [X86.evalCmpxchg, X86.readRmOperand,
        X86.readOpSize, evalAddr_baseDisp, CpuState.readReg64, hcanR8, hcanW8,
        read64_of_memBs hlen hread', hZf', CpuState.readRegSize, CpuState.writeRegSize,
        CpuState.writeReg64, CpuState.setRFlags, CpuState.setRip,
        X86Regs.ofState, X86Regs.readReg64, X86Regs.writeReg64, X86Regs.setRFlags,
        hrun, hrip, rb', rf, oldVal, raxVal]);
       exact fun i hi => ⟨hlf i hi, hread' i hi⟩)

end

end ProofLib.X86.Lowering
