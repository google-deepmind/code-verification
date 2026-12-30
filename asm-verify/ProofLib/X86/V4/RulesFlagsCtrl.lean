/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import ProofLib.X86.V4.L1StateRel

import ProofLib.Core.V4.Core.Eval
import ProofLib.X86.Logic.Hoare
import ProofLib.X86.Logic.SepProp
import ProofLib.X86.Sep.Tactics

/-!
# x86-64 V4 L0 → L1 Lifting Rules: Flags, Branchless Select, Control Flow, & Shifts

Kernel-checked L0 → L1 simulation rules (`Role::Proof`, `0 TCB`) for:
1. Compare & test (`cmp r64, r64`, `cmp r32, imm`, `test r64, r64`).
2. Branchless conditional move & byte set (`cmovcc r64/r32`, `setcc r8`).
3. Control flow (`jmp rel`, `jcc rel` connected directly to `l1Term_condBr` / `Term.condBr`).
4. Logical & arithmetic right shifts (`shr r64, imm`, `sar r64, imm` for `1 ≤ imm < 64`).
-/

set_option autoImplicit false

namespace ProofLib.X86.V4

open ProofLib.V4
open _root_.X86 (X86Regs Reg64 Reg8 XmmReg CondCode RFlags RFlagsMask CpuState)
open AtomSep AtomSep.IPM
open scoped X86.SepNotation

/-! ## 1. Pure BitVec, WP-Reduction, & Environment Helpers -/

private theorem and_allOnes64 (x : BitVec 64) : x &&& 0xffffffffffffffff#64 = x := BitVec.and_allOnes
private theorem evalOvfPred_subU (w : W) (a b : BitVec w.bits) : evalOvfPred .subU w a b = decide (a.toNat < b.toNat) := rfl
private theorem envGet_zero (x : Val) (env : List Val) : envGet (x :: env) 0 = x := rfl
private theorem argAt_0 (a : Val) (as : List Val) : argAt (a :: as) 0 = a := rfl
private theorem argAt_1 (a b : Val) (as : List Val) : argAt (a :: b :: as) 1 = b := rfl
private theorem asInt_int (w : W) (v : BitVec w.bits) : Val.asInt w (.int w v) = v := Val.asInt_int w v
private theorem one64_getElem : ∀ i : Fin 64, (1#64)[i.val] = decide (i.val = 0) := by decide
private theorem mask32_getElem : ∀ i : Fin 64, (0x00000000ffffffff#64)[i.val] = decide (i.val < 32) := by decide
private theorem wpOps_nil_eq {A : V4Arch X86.SepProp} (ctx : X86L1Ctx A) (env : List Val) (k : List Val → X86.SepProp) :
    wpOps A ctx.lm ctx.envCtx ctx.v4Cfg ctx.ab ctx.onExit [] env k = k env := rfl
private theorem wpOps_undef_cons {A : V4Arch X86.SepProp} (ctx : X86L1Ctx A) (ty : Ty) (rest : List Op) (env : List Val) (k : List Val → X86.SepProp) :
    wpOps A ctx.lm ctx.envCtx ctx.v4Cfg ctx.ab ctx.onExit (.undef ty :: rest) env k =
    wpOp A ctx.lm ctx.envCtx ctx.v4Cfg ctx.ab ctx.onExit (.undef ty) env (fun env1 => wpOps A ctx.lm ctx.envCtx ctx.v4Cfg ctx.ab ctx.onExit rest env1 k) := rfl
private theorem wpOps_undef_singleton {A : V4Arch X86.SepProp} (ctx : X86L1Ctx A) (ty : Ty) (env : List Val) (k : List Val → X86.SepProp) :
    wpOps A ctx.lm ctx.envCtx ctx.v4Cfg ctx.ab ctx.onExit [.undef ty] env k = wpOp A ctx.lm ctx.envCtx ctx.v4Cfg ctx.ab ctx.onExit (.undef ty) env k := rfl
private theorem wpOps_pure_cons {A : V4Arch X86.SepProp} (ctx : X86L1Ctx A) {pop : CorePureOp} (hnd : pop.isDiv = false)
    (args : List VarId) (rest : List Op) (env : List Val) (k : List Val → X86.SepProp) :
    wpOps A ctx.lm ctx.envCtx ctx.v4Cfg ctx.ab ctx.onExit (.pure pop args :: rest) env k =
    wpOps A ctx.lm ctx.envCtx ctx.v4Cfg ctx.ab ctx.onExit rest (evalCorePureOp (A.symAddr ctx.envCtx) ctx.ab (A.tlsBase ctx.v4Cfg) pop (envGetList env args) :: env) k := by
  cases pop <;> simp [wpOps, wpOp, CorePureOp.isDiv] at hnd ⊢ <;> simp [hnd]
private theorem wpOps_append_eq {A : V4Arch X86.SepProp} (ctx : X86L1Ctx A) (ops1 ops2 : List Op) (env : List Val) (k : List Val → X86.SepProp) :
    wpOps A ctx.lm ctx.envCtx ctx.v4Cfg ctx.ab ctx.onExit (ops1 ++ ops2) env k =
    wpOps A ctx.lm ctx.envCtx ctx.v4Cfg ctx.ab ctx.onExit ops1 env (fun env1 => wpOps A ctx.lm ctx.envCtx ctx.v4Cfg ctx.ab ctx.onExit ops2 env1 k) := by
  induction ops1 generalizing env with | nil => rfl | cons _ _ ih => simp only [List.cons_append, wpOps]; congr 1; funext env1; exact ih env1

private theorem parity8_bools : ∀ b0 b1 b2 b3 b4 b5 b6 b7 : Bool,
    (!(((b0 ^^ b4) ^^ (b2 ^^ b6)) ^^ ((b1 ^^ b5) ^^ (b3 ^^ b7)))) =
    (([b0, b1, b2, b3, b4, b5, b6, b7].foldl (fun acc b => if b then acc + 1 else acc) 0) % 2 == 0) := by decide
private theorem parity8_eq_bvPopcnt (v : BitVec 8) : _root_.X86.parity8 v = (bvPopcnt v % 2 == 0) := by
  simpa [_root_.X86.parity8, bvPopcnt, List.range_succ, List.range_zero, BitVec.getLsbD_xor, BitVec.getLsbD_ushiftRight, Bool.xor_assoc] using
    parity8_bools (v.getLsbD 0) (v.getLsbD 1) (v.getLsbD 2) (v.getLsbD 3) (v.getLsbD 4) (v.getLsbD 5) (v.getLsbD 6) (v.getLsbD 7)

private theorem getLsbD_last_eq_slt_zero (w : W) (v : BitVec w.bits) :
    v.getLsbD (w.bits - 1) = evalCmpPred .slt w v (BitVec.ofNat w.bits 0) := by
  have hlt := v.isLt; have h0 : (BitVec.ofNat w.bits 0).toInt = 0 := by cases w <;> decide
  rw [← BitVec.msb_eq_getLsbD_last, evalCmpPred, BitVec.slt, BitVec.toInt_eq_msb_cond, BitVec.msb_eq_decide, h0]
  by_cases h : 2 ^ (w.bits - 1) ≤ v.toNat <;> (cases w <;> simp only [W.bits] at hlt h ⊢ <;> simp [h] <;> omega)
private theorem getLsbD_63_eq_slt_zero (v : BitVec 64) : v.getLsbD 63 = evalCmpPred .slt .w64 v 0#64 := getLsbD_last_eq_slt_zero .w64 v

private theorem subS_of_eq (w : W) (a b : BitVec w.bits) :
    ((a.getLsbD (w.bits - 1) != b.getLsbD (w.bits - 1)) && ((a - b).getLsbD (w.bits - 1) != a.getLsbD (w.bits - 1))) = evalOvfPred .subS w a b := by
  have hmsb : ∀ x : BitVec w.bits, x.getLsbD (w.bits - 1) = decide (2 ^ (w.bits - 1) ≤ x.toNat) := fun x => by rw [← BitVec.msb_eq_getLsbD_last, BitVec.msb_eq_decide]
  rw [hmsb a, hmsb b, hmsb (a - b)]; have ha := a.isLt; have hb := b.isLt
  simp only [evalOvfPred, BitVec.toInt_eq_msb_cond, BitVec.msb_eq_decide, BitVec.toNat_sub]
  by_cases h1 : 2 ^ (w.bits - 1) ≤ a.toNat <;> by_cases h2 : 2 ^ (w.bits - 1) ≤ b.toNat <;>
  by_cases h3 : 2 ^ (w.bits - 1) ≤ (2 ^ w.bits - b.toNat + a.toNat) % 2 ^ w.bits <;>
    (cases w <;> simp only [W.bits] at ha hb h1 h2 h3 ⊢ <;> simp [h1, h2, h3] <;> try omega)

private theorem lshr_and_one_ne_zero (a : BitVec 64) {k : Nat} : (((a >>> k) &&& 1#64) != 0#64) = a.getLsbD k := by
  cases h : a.getLsbD k
  · have hEq : ((a >>> k) &&& 1#64) = 0#64 := by
      ext i hi; simp [BitVec.getElem_and, BitVec.getElem_ushiftRight, one64_getElem ⟨i, hi⟩]; intro ha hi0; subst hi0; simp [Nat.add_zero, h] at ha
    simp [hEq]
  · have hNe : ((a >>> k) &&& 1#64) ≠ 0#64 := fun hEq => by have h0 := congrArg (fun x => x.getLsbD 0) hEq; simp [h] at h0
    simp [hNe]

private theorem bvInsertBits_setcc_eq (old : BitVec 64) (dst8 : Reg8) (b : Bool) :
    bvInsertBits (if dst8.isHigh then 8 else 0) 8 old (if b then 1#64 else 0#64) =
      if dst8.isHigh then (old &&& 0xffffffffffff00ff#64) ||| (((if b then 1#64 else 0#64).truncate 8).zeroExtend 64 <<< 8)
      else (old &&& 0xffffffffffffff00#64) ||| ((if b then 1#64 else 0#64).truncate 8).zeroExtend 64 := by
  cases dst8.isHigh <;> cases b <;> (simp only [bvInsertBits, ↓reduceIte, Bool.false_eq_true]; congr 1 <;> first | (congr 1; decide) | decide)

private theorem mask32_eq_zext_trunc (v : BitVec 64) : v &&& 0x00000000ffffffff#64 = (v.truncate 32).zeroExtend 64 := by
  ext i hi; simp [BitVec.getElem_and, BitVec.truncate, BitVec.zeroExtend, BitVec.getElem_setWidth, mask32_getElem ⟨i, hi⟩]
  by_cases h32 : i < 32 <;> simp [h32, BitVec.getLsbD_eq_getElem, hi]
private theorem zext32_sub_mask32 (a b : BitVec 32) : (a.zeroExtend 64 - b.zeroExtend 64) &&& 0x00000000ffffffff#64 = (a - b).zeroExtend 64 := by
  rw [mask32_eq_zext_trunc]; congr 1; apply BitVec.eq_of_toNat_eq; have ha := a.isLt; have hb := b.isLt
  simp [BitVec.truncate, BitVec.zeroExtend, BitVec.toNat_setWidth, BitVec.toNat_sub]; omega
private theorem zext32_eq_zero (x : BitVec 32) : (x.zeroExtend 64 == 0#64) = (x == 0#32) := by
  by_cases h : x = 0#32
  · rw [h]; rfl
  · have h64 : x.zeroExtend 64 ≠ 0#64 := fun he => h (by simpa [trunc_zext_of_le (src := .w32) (dst := .w64) (by decide)] using congrArg (BitVec.truncate 32) he)
    rw [beq_eq_false_iff_ne.mpr h64, beq_eq_false_iff_ne.mpr h]
private theorem trunc8_zext32 (x : BitVec 32) : (x.zeroExtend 64).truncate 8 = x.truncate 8 := by
  ext i hi; simp [BitVec.truncate, BitVec.zeroExtend, BitVec.getElem_setWidth]

private theorem reg64_read_write_eq (rb : X86Regs) (r : Reg64) (v : BitVec 64) : (rb.writeReg64 r v).readReg64 r = v := by cases r <;> rfl
private theorem reg64_read_write_ne (rb : X86Regs) {r r' : Reg64} (hne : r' ≠ r) (v : BitVec 64) :
    (rb.writeReg64 r v).readReg64 r' = rb.readReg64 r' := by cases r <;> cases r' <;> first | rfl | exact absurd rfl hne
private theorem envGet_shift_gpr {locMap : X86LocMap} {env xs : List Val} {rb : X86Regs} {r : Reg64} {v n : VarId}
    (hag : x86EnvAgrees locMap env rb) (hR : locMap (.gpr r) = some v) (hLen : xs.length = n) :
    envGet (xs ++ env) (v + n) = .int .w64 (rb.readReg64 r) := by rw [← hLen, envGet_append_shift, x86EnvAgrees_lookup_gpr hag hR]

private theorem x86EnvAgrees_update_gpr {locMap : X86LocMap} {env xs : List Val} {rb : X86Regs} {n : Nat}
    (hag : x86EnvAgrees locMap env rb) (hLen : xs.length = n) (dst : Reg64) (v : BitVec 64) (hHead : envGet (xs ++ env) 0 = .int .w64 v) :
    x86EnvAgrees (setLocMap (shiftLocMap n locMap) (.gpr dst) 0) (xs ++ env) (rb.writeReg64 dst v) := by
  rw [← hLen]; exact x86EnvAgrees_update hag (xs := xs) (us := [(.gpr dst, 0)]) (rb' := rb.writeReg64 dst v)
    (fun l w hm => by simp only [List.mem_singleton, Prod.mk.injEq] at hm; rcases hm with ⟨rfl, rfl⟩; rw [hHead]; simp [x86LocEnv, reg64_read_write_eq])
    (fun l hNot _ => by cases l with
      | gpr r => have hne : r ≠ dst := fun h => by subst h; exact hNot 0 (by simp)
                 simp [x86LocEnv, reg64_read_write_ne rb hne]
      | xmm _ | ymmHi _ => rfl | flag f => cases f <;> rfl)

private theorem x86EnvAgrees_update_cmp_flags {locMap : X86LocMap} {env xs : List Val} {rb : X86Regs} {rf : RFlags} {n : Nat}
    (hag : x86EnvAgrees locMap env rb) (hLen : xs.length = n) (hDf : rf.df = rb.rflags.df)
    (hCf : envGet (xs ++ env) 5 = .bool rf.cf) (hZf : envGet (xs ++ env) 4 = .bool rf.zf) (hSf : envGet (xs ++ env) 3 = .bool rf.sf)
    (hOf : envGet (xs ++ env) 2 = .bool rf.of) (hPf : envGet (xs ++ env) 0 = .bool rf.pf) :
    x86EnvAgrees (setLocsMap (killLocMap (shiftLocMap n locMap) (.flag .af))
      [(.flag .cf, 5), (.flag .zf, 4), (.flag .sf, 3), (.flag .of, 2), (.flag .pf, 0)]) (xs ++ env) (rb.setRFlags rf) := by
  have hSK : x86EnvAgrees (killLocMap (shiftLocMap n locMap) (.flag .af)) (xs ++ env) rb := by rw [← hLen]; exact x86EnvAgrees_kill (x86EnvAgrees_push_list hag xs) (.flag .af)
  refine x86EnvAgrees_setLocs _ (fun l v hm => by simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at hm; rcases hm with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> simpa [x86LocEnv, X86Regs.setRFlags] using ‹_›) (fun l v hl hNot => by
    rw [x86EnvAgrees_lookup hSK hl]; cases l with | gpr _ | xmm _ | ymmHi _ => rfl | flag fl => cases fl with
      | df => simp [x86LocEnv, X86Regs.setRFlags, hDf] | af => simp [killLocMap] at hl
      | cf => exact absurd (by simp) (hNot 5) | zf => exact absurd (by simp) (hNot 4) | sf => exact absurd (by simp) (hNot 3) | of => exact absurd (by simp) (hNot 2) | pf => exact absurd (by simp) (hNot 0))

private theorem x86EnvAgrees_update_flags6 {locMap : X86LocMap} {env xs : List Val}
    {rb rbMid rbF : X86Regs} {rf : RFlags} {ofUndef : Bool} {n : Nat} {dstUpd : List (X86Loc × VarId)}
    (hag : x86EnvAgrees locMap env rb) (hLen : xs.length = n) (hMid : rbMid.rflags = rf)
    (hAg : X86Regs.agreeExcept 0#16 { af := true, of := ofUndef } rbMid rbF) (hDf : rf.df = rb.rflags.df)
    (hDst : ∀ l v, (l, v) ∈ dstUpd → envGet (xs ++ env) v = x86LocEnv rbF l)
    (hGpr : ∀ g, (∀ v', (.gpr g, v') ∉ dstUpd) → rbMid.readReg64 g = rb.readReg64 g) (hXmm : ∀ x, rbMid.readXmm x = rb.readXmm x)
    (hCf : envGet (xs ++ env) 6 = .bool rf.cf) (hZf : envGet (xs ++ env) 5 = .bool rf.zf) (hSf : envGet (xs ++ env) 4 = .bool rf.sf)
    (hOf : envGet (xs ++ env) 3 = .bool rbF.rflags.of) (hPf : envGet (xs ++ env) 1 = .bool rf.pf) (hAf : envGet (xs ++ env) 0 = .bool rbF.rflags.af)
    (hVecHi : ∀ x, rbMid.readYmmHi x = rb.readYmmHi x := by intro _; rfl) :
    x86EnvAgrees (setLocsMap (shiftLocMap n locMap) (dstUpd ++ [(.flag .cf, 6), (.flag .zf, 5), (.flag .sf, 4), (.flag .of, 3), (.flag .pf, 1), (.flag .af, 0)])) (xs ++ env) rbF := by
  have hSh : x86EnvAgrees (shiftLocMap n locMap) (xs ++ env) rb := by rw [← hLen]; exact x86EnvAgrees_push_list hag xs
  refine x86EnvAgrees_setLocs _ (fun l v hm => by
    simp only [List.mem_append, List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at hm
    rcases hm with hD | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · exact hDst l v hD
    · rw [hCf]; simpa [x86LocEnv, hMid] using (x86LocEnv_eq_of_agreeExcept hAg (l := .flag .cf) rfl).symm
    · rw [hZf]; simpa [x86LocEnv, hMid] using (x86LocEnv_eq_of_agreeExcept hAg (l := .flag .zf) rfl).symm
    · rw [hSf]; simpa [x86LocEnv, hMid] using (x86LocEnv_eq_of_agreeExcept hAg (l := .flag .sf) rfl).symm
    · simpa [x86LocEnv] using hOf
    · rw [hPf]; simpa [x86LocEnv, hMid] using (x86LocEnv_eq_of_agreeExcept hAg (l := .flag .pf) rfl).symm
    · simpa [x86LocEnv] using hAf) (fun l v hl hNot => by
    rw [x86EnvAgrees_lookup hSh hl]; cases l with
    | gpr g => simpa [x86LocEnv, hGpr g (fun v' hm => hNot v' (List.mem_append_left _ hm))] using (x86LocEnv_eq_of_agreeExcept hAg (l := .gpr g) (by simp [agreeExceptPreservesLoc])).symm
    | xmm x => simpa [x86LocEnv, hXmm x] using (x86LocEnv_eq_of_agreeExcept hAg (l := .xmm x) rfl).symm
    | ymmHi x => simpa [x86LocEnv, hVecHi x] using (x86LocEnv_eq_of_agreeExcept hAg (l := .ymmHi x) rfl).symm
    | flag fl => cases fl with
      | df => simpa [x86LocEnv, hMid, hDf] using (x86LocEnv_eq_of_agreeExcept hAg (l := .flag .df) rfl).symm
      | cf => exact absurd (by simp) (hNot 6) | zf => exact absurd (by simp) (hNot 5) | sf => exact absurd (by simp) (hNot 4)
      | of => exact absurd (by simp) (hNot 3) | pf => exact absurd (by simp) (hNot 1) | af => exact absurd (by simp) (hNot 0))

/-! ## 2. Exploded Condition-Code Evaluation (`condCodeEval`) -/

public section

/-- Minimum flag-binding precondition for evaluating `cc : X86.CondCode` from `locMap`. -/
@[expose] def condFlagsOk (cc : CondCode) (locMap : X86LocMap) : Prop :=
  match cc with
  | .o  | .no => (locMap (.flag .of)).isSome | .b  | .ae => (locMap (.flag .cf)).isSome
  | .e  | .ne => (locMap (.flag .zf)).isSome | .be | .a  => (locMap (.flag .cf)).isSome ∧ (locMap (.flag .zf)).isSome
  | .s  | .ns => (locMap (.flag .sf)).isSome | .p  | .np => (locMap (.flag .pf)).isSome
  | .l  | .ge => (locMap (.flag .sf)).isSome ∧ (locMap (.flag .of)).isSome
  | .le | .g  => (locMap (.flag .zf)).isSome ∧ (locMap (.flag .sf)).isSome ∧ (locMap (.flag .of)).isSome

/-- Lower any of the 16 x86-64 condition codes into pure `Bool` ops over exploded flag bindings. -/
@[expose] def condCodeEval (cc : CondCode) (locMap : X86LocMap) : List Op × VarId :=
  let vCf := (locMap (.flag .cf)).getD 0; let vZf := (locMap (.flag .zf)).getD 0
  let vSf := (locMap (.flag .sf)).getD 0; let vOf := (locMap (.flag .of)).getD 0; let vPf := (locMap (.flag .pf)).getD 0
  match cc with
  | .o  => ([], vOf) | .no => ([.pure .boolNot [vOf]], 0) | .b  => ([], vCf) | .ae => ([.pure .boolNot [vCf]], 0)
  | .e  => ([], vZf) | .ne => ([.pure .boolNot [vZf]], 0) | .be => ([.pure .boolOr [vCf, vZf]], 0)
  | .a  => ([.pure .boolOr [vCf, vZf], .pure .boolNot [0]], 0)
  | .s  => ([], vSf) | .ns => ([.pure .boolNot [vSf]], 0) | .p  => ([], vPf) | .np => ([.pure .boolNot [vPf]], 0)
  | .l  => ([.pure .boolXor [vSf, vOf]], 0) | .ge => ([.pure .boolXor [vSf, vOf], .pure .boolNot [0]], 0)
  | .le => ([.pure .boolXor [vSf, vOf], .pure .boolOr [vZf + 1, 0]], 0)
  | .g  => ([.pure .boolXor [vSf, vOf], .pure .boolOr [vZf + 1, 0], .pure .boolNot [0]], 0)

/-- Evaluating `condCodeEval cc locMap` yields `X86.evalCond cc rb.rflags` in both `.erased` and `.traced`. -/
theorem wpOps_condCodeEval {A : V4Arch X86.SepProp} (ctx : X86L1Ctx A) {cc : CondCode} {locMap : X86LocMap} {rb : X86Regs} {env : List Val}
    (hag : x86EnvAgrees locMap env rb) (hFlags : condFlagsOk cc locMap) (k : List Val → X86.SepProp) :
    ∃ xs : List Val, xs.length = (condCodeEval cc locMap).1.length ∧
      wpOps A ctx.lm ctx.envCtx ctx.v4Cfg ctx.ab ctx.onExit (condCodeEval cc locMap).1 env k = k (xs ++ env) ∧
      envGet (xs ++ env) (condCodeEval cc locMap).2 = .bool (_root_.X86.evalCond cc rb.rflags) := by
  have hF : ∀ f : X86Flag, (locMap (.flag f)).isSome → envGet env ((locMap (.flag f)).getD 0) = x86LocEnv rb (.flag f) := fun f hs => by
    cases hf : locMap (.flag f) with | none => simp [hf] at hs | some v => simpa [hf] using x86EnvAgrees_lookup hag hf
  have hNot : ∀ (f : X86Flag) (b : Bool), (locMap (.flag f)).isSome → x86LocEnv rb (.flag f) = .bool b →
      wpOps A ctx.lm ctx.envCtx ctx.v4Cfg ctx.ab ctx.onExit [.pure .boolNot [(locMap (.flag f)).getD 0]] env k = k ([.bool (!b)] ++ env) := fun f b hs hb => by
    simp only [wpOps_pure_cons, wpOps_nil_eq, CorePureOp.isDiv, envGetList, List.map, hF f hs, hb, evalCorePureOp, argAt_0, List.cons_append, List.nil_append]
  cases cc with
  | o => exact ⟨[], rfl, rfl, by simpa [condCodeEval, _root_.X86.evalCond, x86LocEnv] using hF .of hFlags⟩
  | b => exact ⟨[], rfl, rfl, by simpa [condCodeEval, _root_.X86.evalCond, x86LocEnv] using hF .cf hFlags⟩
  | e => exact ⟨[], rfl, rfl, by simpa [condCodeEval, _root_.X86.evalCond, x86LocEnv] using hF .zf hFlags⟩
  | s => exact ⟨[], rfl, rfl, by simpa [condCodeEval, _root_.X86.evalCond, x86LocEnv] using hF .sf hFlags⟩
  | p => exact ⟨[], rfl, rfl, by simpa [condCodeEval, _root_.X86.evalCond, x86LocEnv] using hF .pf hFlags⟩
  | no => exact ⟨[.bool (!rb.rflags.of)], rfl, hNot .of _ hFlags rfl, rfl⟩ | ae => exact ⟨[.bool (!rb.rflags.cf)], rfl, hNot .cf _ hFlags rfl, rfl⟩
  | ne => exact ⟨[.bool (!rb.rflags.zf)], rfl, hNot .zf _ hFlags rfl, rfl⟩ | ns => exact ⟨[.bool (!rb.rflags.sf)], rfl, hNot .sf _ hFlags rfl, rfl⟩
  | np => exact ⟨[.bool (!rb.rflags.pf)], rfl, hNot .pf _ hFlags rfl, rfl⟩
  | be => exact ⟨[.bool (rb.rflags.cf || rb.rflags.zf)], rfl, by simp only [condCodeEval, wpOps_pure_cons, wpOps_nil_eq, CorePureOp.isDiv, envGetList, List.map, hF .cf hFlags.1, hF .zf hFlags.2, x86LocEnv, evalCorePureOp, argAt_0, argAt_1, List.cons_append, List.nil_append], rfl⟩
  | a  => exact ⟨[.bool (!(rb.rflags.cf || rb.rflags.zf)), .bool (rb.rflags.cf || rb.rflags.zf)], rfl, by simp only [condCodeEval, wpOps_pure_cons, wpOps_nil_eq, CorePureOp.isDiv, envGetList, List.map, envGet_zero, hF .cf hFlags.1, hF .zf hFlags.2, x86LocEnv, evalCorePureOp, argAt_1, List.cons_append, List.nil_append], by simp [condCodeEval, _root_.X86.evalCond]⟩
  | l  => exact ⟨[.bool (rb.rflags.sf != rb.rflags.of)], rfl, by simp only [condCodeEval, wpOps_pure_cons, wpOps_nil_eq, CorePureOp.isDiv, envGetList, List.map, hF .sf hFlags.1, hF .of hFlags.2, x86LocEnv, evalCorePureOp, argAt_0, argAt_1, List.cons_append, List.nil_append], rfl⟩
  | ge => exact ⟨[.bool (!(rb.rflags.sf != rb.rflags.of)), .bool (rb.rflags.sf != rb.rflags.of)], rfl, by simp only [condCodeEval, wpOps_pure_cons, wpOps_nil_eq, CorePureOp.isDiv, envGetList, List.map, envGet_zero, hF .sf hFlags.1, hF .of hFlags.2, x86LocEnv, evalCorePureOp, argAt_1, List.cons_append, List.nil_append], by simp [condCodeEval, _root_.X86.evalCond]; cases rb.rflags.sf <;> cases rb.rflags.of <;> rfl⟩
  | le => exact ⟨[.bool (rb.rflags.zf || (rb.rflags.sf != rb.rflags.of)), .bool (rb.rflags.sf != rb.rflags.of)], rfl, by simp only [condCodeEval, wpOps_pure_cons, wpOps_nil_eq, CorePureOp.isDiv, envGetList, List.map, envGet_cons_succ, envGet_zero, hF .zf hFlags.1, hF .sf hFlags.2.1, hF .of hFlags.2.2, x86LocEnv, evalCorePureOp, List.cons_append, List.nil_append], rfl⟩
  | g  => exact ⟨[.bool (!(rb.rflags.zf || (rb.rflags.sf != rb.rflags.of))), .bool (rb.rflags.zf || (rb.rflags.sf != rb.rflags.of)), .bool (rb.rflags.sf != rb.rflags.of)], rfl, by simp only [condCodeEval, wpOps_pure_cons, wpOps_nil_eq, CorePureOp.isDiv, envGetList, List.map, envGet_cons_succ, envGet_zero, hF .zf hFlags.1, hF .sf hFlags.2.1, hF .of hFlags.2.2, x86LocEnv, evalCorePureOp, List.cons_append, List.nil_append], by simp [condCodeEval, _root_.X86.evalCond]; cases rb.rflags.zf <;> cases rb.rflags.sf <;> cases rb.rflags.of <;> rfl⟩

/-! ## 3. Compare & Test (`cmp`, `test`) -/

@[expose] def cmpReg64Reg64Ops (vDst vSrc : VarId) : List Op :=
  [ .pure (.bin .sub .w64) [vDst, vSrc], .pure (.const .w64 0#64) [], .pure (.ovf .subU .w64) [vDst + 2, vSrc + 2]
  , .pure (.cmp .eq .w64) [2, 1], .pure (.cmp .slt .w64) [3, 2], .pure (.ovf .subS .w64) [vDst + 5, vSrc + 5]
  , .pure (.trunc .w64 .w8) [5], .pure .parity8 [0] ]

@[expose] def cmpReg64Reg64LocMap (locMap : X86LocMap) : X86LocMap :=
  setLocsMap (killLocMap (shiftLocMap 8 locMap) (.flag .af)) [(.flag .cf, 5), (.flag .zf, 4), (.flag .sf, 3), (.flag .of, 2), (.flag .pf, 0)]

/-- L0 → L1 rule for `cmp r64, r64`: sets exploded `cf, zf, sf, of, pf` without modifying any GPR. -/
theorem l1_rule_cmp_reg64_reg64 {A : V4Arch X86.SepProp} (ctx : X86L1Ctx A)
    {pc : BitVec 64} {bs : List (BitVec 8)} {dst src : Reg64} {locMap : X86LocMap} {vDst vSrc : VarId}
    (hext : ctx.runCfg.prog.externAt? pc = none) (hpos : 1 ≤ bs.length) (hle15 : bs.length ≤ 15)
    (hdec : _root_.X86.decode bs = some (.alu .cmp .Q64 (.reg dst) (.reg src), bs.length))
    (hDst : locMap (.gpr dst) = some vDst) (hSrc : locMap (.gpr src) = some vSrc) :
    X86L1StepSim ctx (_root_.X86.codeAt pc bs) pc (fun pc' _ _ => pc' = pc + BitVec.ofNat 64 bs.length) locMap (cmpReg64Reg64LocMap locMap) (cmpReg64Reg64Ops vDst vSrc) := by
  intro rb env k _; refine l1_start fun hag => ?_
  let a := rb.readReg64 dst; let b := rb.readReg64 src; let res := a - b; let rf := (_root_.X86.computeSub .Q64 a b false rb.rflags.df).2
  let xs : List Val := [ .bool (bvPopcnt (res.truncate 8) % 2 == 0), .int .w8 (res.truncate 8), .bool (evalOvfPred .subS .w64 a b),
    .bool (evalCmpPred .slt .w64 res 0#64), .bool (evalCmpPred .eq .w64 res 0#64), .bool (evalOvfPred .subU .w64 a b), .int .w64 0#64, .int .w64 res ]
  have hwp : wpOps A ctx.lm ctx.envCtx ctx.v4Cfg ctx.ab ctx.onExit (cmpReg64Reg64Ops vDst vSrc) env k = k (xs ++ env) := by
    simp only [cmpReg64Reg64Ops, wpOps_pure_cons, wpOps_nil_eq, CorePureOp.isDiv, envGetList, List.map, envGet_cons_succ, envGet_zero,
      x86EnvAgrees_lookup_gpr hag hDst, x86EnvAgrees_lookup_gpr hag hSrc, evalCorePureOp, evalBinOp, asInt_int, List.cons_append, List.nil_append, xs, a, b, res]
  rw [hwp]
  refine reaches_lift_det (_root_.X86.reaches_step_pure_det (rb' := rb.setRFlags rf) hext hpos hle15 hdec fun s hRun hRip hRb => by
      (dsimp only [_root_.X86.execInstPure, _root_.X86.execInstWithSvc]; simp [_root_.X86.evalAlu, _root_.X86.readRmOperand, _root_.X86.readOperand,
        CpuState.readRegSize, CpuState.readReg64, X86Regs.readReg64, X86Regs.setRFlags, X86Regs.ofState, CpuState.setRFlags, CpuState.setRip, ← hRb, hRip, hRun, rf, a, b]))
    (x86EnvAgrees_update_cmp_flags hag (n := 8) rfl (by simp only [rf, _root_.X86.computeSub]) ?_ ?_ ?_ ?_ ?_) rfl <;>
    simp only [xs, rf, _root_.X86.computeSub, _root_.X86.opSizeMask, and_allOnes64, BitVec.sub_zero, Bool.false_eq_true, ↓reduceIte,
      Nat.add_zero, _root_.X86.OpSize.bits, envGet_cons_succ, envGet_zero, List.cons_append, evalOvfPred_subU, subS_of_eq .w64, parity8_eq_bvPopcnt, res]
  · simp only [evalCmpPred]
  · simp only [getLsbD_last_eq_slt_zero .w64]

@[expose] def cmpReg32ImmOps (imm : BitVec 64) (vDst : VarId) : List Op :=
  [ .pure (.trunc .w64 .w32) [vDst], .pure (.const .w32 (imm.truncate 32)) [], .pure (.bin .sub .w32) [1, 0], .pure (.const .w32 0#32) []
  , .pure (.ovf .subU .w32) [3, 2], .pure (.cmp .eq .w32) [2, 1], .pure (.cmp .slt .w32) [3, 2], .pure (.ovf .subS .w32) [6, 5]
  , .pure (.trunc .w32 .w8) [5], .pure .parity8 [0] ]

@[expose] def cmpReg32ImmLocMap (locMap : X86LocMap) : X86LocMap :=
  setLocsMap (killLocMap (shiftLocMap 10 locMap) (.flag .af)) [(.flag .cf, 5), (.flag .zf, 4), (.flag .sf, 3), (.flag .of, 2), (.flag .pf, 0)]

/-- L0 → L1 rule for `cmp r32, imm`: sets exploded `cf, zf, sf, of, pf` from the 32-bit compare without modifying GPRs. -/
theorem l1_rule_cmp_reg32_imm {A : V4Arch X86.SepProp} (ctx : X86L1Ctx A)
    {pc imm : BitVec 64} {bs : List (BitVec 8)} {dst : Reg64} {locMap : X86LocMap} {vDst : VarId}
    (hext : ctx.runCfg.prog.externAt? pc = none) (hpos : 1 ≤ bs.length) (hle15 : bs.length ≤ 15)
    (hdec : _root_.X86.decode bs = some (.alu .cmp .D32 (.reg dst) (.imm imm), bs.length)) (hDst : locMap (.gpr dst) = some vDst) :
    X86L1StepSim ctx (_root_.X86.codeAt pc bs) pc (fun pc' _ _ => pc' = pc + BitVec.ofNat 64 bs.length) locMap (cmpReg32ImmLocMap locMap) (cmpReg32ImmOps imm vDst) := by
  intro rb env k _; refine l1_start fun hag => ?_
  let a32 := (rb.readReg64 dst).truncate 32; let b32 := imm.truncate 32; let res32 := a32 - b32
  let rf := (_root_.X86.computeSub .D32 (a32.zeroExtend 64) (imm &&& 0x00000000ffffffff#64) false rb.rflags.df).2
  let xs : List Val := [ .bool (bvPopcnt (res32.truncate 8) % 2 == 0), .int .w8 (res32.truncate 8), .bool (evalOvfPred .subS .w32 a32 b32),
    .bool (evalCmpPred .slt .w32 res32 0#32), .bool (evalCmpPred .eq .w32 res32 0#32), .bool (evalOvfPred .subU .w32 a32 b32),
    .int .w32 0#32, .int .w32 res32, .int .w32 b32, .int .w32 a32 ]
  have hwp : wpOps A ctx.lm ctx.envCtx ctx.v4Cfg ctx.ab ctx.onExit (cmpReg32ImmOps imm vDst) env k = k (xs ++ env) := by
    simp only [cmpReg32ImmOps, wpOps_pure_cons, wpOps_nil_eq, CorePureOp.isDiv, envGetList, List.map, envGet_cons_succ, envGet_zero,
      x86EnvAgrees_lookup_gpr hag hDst, evalCorePureOp, evalBinOp, asInt_int, List.cons_append, List.nil_append, xs, a32, b32, res32]
  rw [hwp]
  have hAM : a32.zeroExtend 64 &&& 0x00000000ffffffff#64 = a32.zeroExtend 64 := by rw [mask32_eq_zext_trunc, trunc_zext_of_le (src := .w32) (dst := .w64) (by decide)]
  have hBM : (imm &&& 0x00000000ffffffff#64) &&& 0x00000000ffffffff#64 = b32.zeroExtend 64 := by rw [BitVec.and_assoc, BitVec.and_self, mask32_eq_zext_trunc]
  have hRes : (a32.zeroExtend 64 - b32.zeroExtend 64) &&& 0x00000000ffffffff#64 = res32.zeroExtend 64 := zext32_sub_mask32 a32 b32
  refine reaches_lift_det (_root_.X86.reaches_step_pure_det (rb' := rb.setRFlags rf) hext hpos hle15 hdec fun s hRun hRip hRb => by
      (dsimp only [_root_.X86.execInstPure, _root_.X86.execInstWithSvc]; simp [_root_.X86.evalAlu, _root_.X86.readRmOperand, _root_.X86.readOperand,
        CpuState.readRegSize, CpuState.readReg32, _root_.X86.opSizeMask, X86Regs.readReg64, X86Regs.setRFlags, X86Regs.ofState, CpuState.setRFlags, CpuState.setRip, ← hRb, hRip, hRun, rf, a32]))
    (x86EnvAgrees_update_cmp_flags hag (n := 10) rfl (by simp only [rf, _root_.X86.computeSub]) ?_ ?_ ?_ ?_ ?_) rfl <;>
    simp only [xs, rf, _root_.X86.computeSub, _root_.X86.opSizeMask, hAM, hBM, hRes, BitVec.sub_zero, Bool.false_eq_true, ↓reduceIte,
      Nat.add_zero, _root_.X86.OpSize.bits, envGet_cons_succ, envGet_zero, List.cons_append, evalOvfPred_subU,
      BitVec.zeroExtend, BitVec.toNat_setWidth, Nat.mod_eq_of_lt (Nat.lt_trans a32.isLt (by decide : 2 ^ 32 < 2 ^ 64)),
      Nat.mod_eq_of_lt (Nat.lt_trans b32.isLt (by decide : 2 ^ 32 < 2 ^ 64)), zext32_eq_zero, BitVec.getLsbD_setWidth,
      show (31 : Nat) < 64 by decide, decide_true, Bool.true_and, subS_of_eq .w32, trunc8_zext32, parity8_eq_bvPopcnt, res32]
  · simp only [evalCmpPred]
  · simp only [getLsbD_last_eq_slt_zero .w32]

@[expose] def testReg64Reg64Ops (vLhs vRhs : VarId) : List Op :=
  [ .pure (.bin .and .w64) [vLhs, vRhs], .pure (.const .w64 0#64) [], .pure (.constBool false) [], .pure (.cmp .eq .w64) [2, 1]
  , .pure (.cmp .slt .w64) [3, 2], .pure (.constBool false) [], .pure (.trunc .w64 .w8) [5], .pure .parity8 [0], .undef .bool ]

@[expose] def testReg64Reg64LocMap (locMap : X86LocMap) : X86LocMap :=
  setLocsMap (shiftLocMap 9 locMap) [(.flag .cf, 6), (.flag .zf, 5), (.flag .sf, 4), (.flag .of, 3), (.flag .pf, 1), (.flag .af, 0)]

/-- L0 → L1 rule for `test r64, r64`: clears `cf/of`, sets `zf, sf, pf` from `a &&& b`, preserves GPRs. -/
theorem l1_rule_test_reg64_reg64 {A : V4Arch X86.SepProp} (ctx : X86L1Ctx A)
    {pc : BitVec 64} {bs : List (BitVec 8)} {lhs rhs : Reg64} {locMap : X86LocMap} {vLhs vRhs : VarId}
    (hext : ctx.runCfg.prog.externAt? pc = none) (hpos : 1 ≤ bs.length) (hle15 : bs.length ≤ 15)
    (hdec : _root_.X86.decode bs = some (.test .Q64 (.reg lhs) (.reg rhs), bs.length))
    (hLhs : locMap (.gpr lhs) = some vLhs) (hRhs : locMap (.gpr rhs) = some vRhs) :
    X86L1StepSim ctx (_root_.X86.codeAt pc bs) pc (fun pc' _ _ => pc' = pc + BitVec.ofNat 64 bs.length) locMap (testReg64Reg64LocMap locMap) (testReg64Reg64Ops vLhs vRhs) := by
  intro rb env k _; refine l1_start fun hag => ?_
  let r := rb.readReg64 lhs &&& rb.readReg64 rhs; let rf := (_root_.X86.computeLogicFlags .Q64 r rb.rflags.df).1; let rb' := rb.setRFlags rf
  let xsB : List Val := [ .bool (bvPopcnt (r.truncate 8) % 2 == 0), .int .w8 (r.truncate 8), .bool false,
    .bool (evalCmpPred .slt .w64 r 0#64), .bool (evalCmpPred .eq .w64 r 0#64), .bool false, .int .w64 0#64, .int .w64 r ]
  have hwp : wpOps A ctx.lm ctx.envCtx ctx.v4Cfg ctx.ab ctx.onExit (testReg64Reg64Ops vLhs vRhs) env k = wpOp A ctx.lm ctx.envCtx ctx.v4Cfg ctx.ab ctx.onExit (.undef .bool) (xsB ++ env) k := by
    simp only [testReg64Reg64Ops, wpOps_pure_cons, wpOps_undef_singleton, CorePureOp.isDiv, envGetList, List.map, envGet_cons_succ, envGet_zero,
      x86EnvAgrees_lookup_gpr hag hLhs, x86EnvAgrees_lookup_gpr hag hRhs, evalCorePureOp, evalBinOp, asInt_int, List.cons_append, List.nil_append, xsB, r]
  rw [hwp]
  refine reaches_lift_undef (_root_.X86.reaches_step_pure (uf := { af := true }) (rb' := rb') hext hpos hle15 hdec fun s hRun hRip hRb => by
      (dsimp only [_root_.X86.execInstPure, _root_.X86.execInstWithSvc]; simp [_root_.X86.evalTest, _root_.X86.readRmOperand, _root_.X86.readOperand,
        CpuState.readRegSize, CpuState.readReg64, _root_.X86.opSizeMask, and_allOnes64, _root_.X86.computeLogicFlags,
        X86Regs.readReg64, X86Regs.setRFlags, X86Regs.ofState, CpuState.setRFlags, CpuState.setRip, ← hRb, hRip, hRun, rb', rf, r]))
    fun rbF hAg => ⟨(.bool rbF.rflags.af :: xsB) ++ env, wpOp_undef_inst ctx.hLogic ctx.lm ctx.envCtx ctx.v4Cfg ctx.ab ctx.onExit .bool _ k rfl,
      x86EnvAgrees_update_flags6 (dstUpd := []) (n := 9) (xs := .bool rbF.rflags.af :: xsB) (rbMid := rb') (rf := rf)
        hag rfl rfl hAg (by simp only [rf, _root_.X86.computeLogicFlags]) (by simp) (fun _ _ => rfl) (fun _ => rfl)
        (by simp only [xsB, rf, _root_.X86.computeLogicFlags, envGet_cons_succ, envGet_zero, List.cons_append])
        (by simp only [xsB, rf, _root_.X86.computeLogicFlags, _root_.X86.opSizeMask, and_allOnes64, evalCmpPred, envGet_cons_succ, envGet_zero, List.cons_append])
        (by simp only [xsB, rf, _root_.X86.computeLogicFlags, _root_.X86.opSizeMask, and_allOnes64, _root_.X86.OpSize.bits, envGet_cons_succ, envGet_zero, List.cons_append, getLsbD_last_eq_slt_zero .w64])
        (by simpa [xsB, rb', rf, _root_.X86.computeLogicFlags, x86LocEnv, X86Regs.setRFlags, envGet_cons_succ, envGet_zero] using (x86LocEnv_eq_of_agreeExcept hAg (l := .flag .of) rfl).symm)
        (by simp only [xsB, rf, _root_.X86.computeLogicFlags, _root_.X86.opSizeMask, and_allOnes64, envGet_cons_succ, envGet_zero, List.cons_append, parity8_eq_bvPopcnt]) rfl, rfl⟩

/-! ## 4. Branchless Conditional Move (`cmovcc`) & Byte Set (`setcc`) -/

@[expose] def cmovccReg64Ops (cc : CondCode) (locMap : X86LocMap) (vDst vSrc : VarId) : List Op :=
  let c := condCodeEval cc locMap; c.1 ++ [.pure (.select (.int .w64)) [c.2, vSrc + c.1.length, vDst + c.1.length]]
@[expose] def cmovccReg64LocMap (cc : CondCode) (locMap : X86LocMap) (dst : Reg64) : X86LocMap :=
  setLocMap (shiftLocMap ((condCodeEval cc locMap).1.length + 1) locMap) (.gpr dst) 0

/-- L0 → L1 rule for `cmovcc r64, r64`: branchless `select (.int .w64)` over exploded `evalCond`. -/
theorem l1_rule_cmovcc_reg64_reg64 {A : V4Arch X86.SepProp} (ctx : X86L1Ctx A) {pc : BitVec 64} {bs : List (BitVec 8)} {cc : CondCode} {dst src : Reg64} {locMap : X86LocMap} {vDst vSrc : VarId}
    (hext : ctx.runCfg.prog.externAt? pc = none) (hpos : 1 ≤ bs.length) (hle15 : bs.length ≤ 15) (hdec : _root_.X86.decode bs = some (.cmovcc cc .Q64 dst (.reg src), bs.length))
    (hFlags : condFlagsOk cc locMap) (hDst : locMap (.gpr dst) = some vDst) (hSrc : locMap (.gpr src) = some vSrc) :
    X86L1StepSim ctx (_root_.X86.codeAt pc bs) pc (fun pc' _ _ => pc' = pc + BitVec.ofNat 64 bs.length) locMap (cmovccReg64LocMap cc locMap dst) (cmovccReg64Ops cc locMap vDst vSrc) := by
  intro rb env k _; refine l1_start fun hag => ?_; rcases wpOps_condCodeEval ctx hag hFlags _ with ⟨xs, hLen, hWp1, hCond⟩
  let cond := _root_.X86.evalCond cc rb.rflags; let selVal := if cond then rb.readReg64 src else rb.readReg64 dst
  rw [show wpOps A ctx.lm ctx.envCtx ctx.v4Cfg ctx.ab ctx.onExit (cmovccReg64Ops cc locMap vDst vSrc) env k = k ((.int .w64 selVal :: xs) ++ env) by
    rw [cmovccReg64Ops, wpOps_append_eq, hWp1]
    simp only [wpOps_pure_cons, wpOps_nil_eq, CorePureOp.isDiv, envGetList, List.map, hCond, envGet_shift_gpr hag hSrc hLen, envGet_shift_gpr hag hDst hLen, evalCorePureOp, List.cons_append]
    cases hC : _root_.X86.evalCond cc rb.rflags <;> simp [cond, selVal, hC, Val.ty]]
  exact reaches_lift_det (_root_.X86.reaches_step_pure_det hext hpos hle15 hdec fun s hRun hRip hRb => by
      have hCS : _root_.X86.evalCond cc s.rflags = cond := by simp [cond, ← hRb, X86Regs.ofState]
      cases hC : cond
      · have hEq : rb.writeReg64 dst selVal = rb := by simpa [selVal, hC] using (show rb.writeReg64 dst (rb.readReg64 dst) = rb by cases dst <;> ext <;> rfl)
        have hQD : (_root_.X86.OpSize.Q64 == _root_.X86.OpSize.D32) = false := rfl
        rw [hEq]; (dsimp only [_root_.X86.execInstPure, _root_.X86.execInstWithSvc]; simp [_root_.X86.EvalResult.pure, _root_.X86.readRmOperand, CpuState.readRegSize, hCS, hC, hQD, hRip, hRun, ← hRb, X86Regs.ofState, CpuState.setRip])
      · (dsimp only [_root_.X86.execInstPure, _root_.X86.execInstWithSvc]; simp [_root_.X86.EvalResult.pure, _root_.X86.readRmOperand, CpuState.readRegSize, CpuState.writeRegSize, CpuState.readReg64, X86Regs.readReg64, hCS, hC, hRip, hRun, selVal, X86Regs.writeReg64, X86Regs.ofState, CpuState.writeReg64, CpuState.setRip, ← hRb]))
    (x86EnvAgrees_update_gpr hag (by simp [hLen]) dst selVal (xs := .int .w64 selVal :: xs) rfl) rfl

@[expose] def cmovccReg32Ops (cc : CondCode) (locMap : X86LocMap) (vDst vSrc : VarId) : List Op :=
  let c := condCodeEval cc locMap; let n := c.1.length
  c.1 ++ [.pure (.trunc .w64 .w32) [vSrc + n], .pure (.trunc .w64 .w32) [vDst + n + 1], .pure (.select (.int .w32)) [c.2 + 2, 1, 0], .pure (.zext .w32 .w64) [0]]
@[expose] def cmovccReg32LocMap (cc : CondCode) (locMap : X86LocMap) (dst : Reg64) : X86LocMap :=
  setLocMap (shiftLocMap ((condCodeEval cc locMap).1.length + 4) locMap) (.gpr dst) 0

/-- L0 → L1 rule for `cmovcc r32, r32`: zero-extends `dst` even when `cc = false`, lifting to `select` + `zext`. -/
theorem l1_rule_cmovcc_reg32_reg32 {A : V4Arch X86.SepProp} (ctx : X86L1Ctx A) {pc : BitVec 64} {bs : List (BitVec 8)} {cc : CondCode} {dst src : Reg64} {locMap : X86LocMap} {vDst vSrc : VarId}
    (hext : ctx.runCfg.prog.externAt? pc = none) (hpos : 1 ≤ bs.length) (hle15 : bs.length ≤ 15) (hdec : _root_.X86.decode bs = some (.cmovcc cc .D32 dst (.reg src), bs.length))
    (hFlags : condFlagsOk cc locMap) (hDst : locMap (.gpr dst) = some vDst) (hSrc : locMap (.gpr src) = some vSrc) :
    X86L1StepSim ctx (_root_.X86.codeAt pc bs) pc (fun pc' _ _ => pc' = pc + BitVec.ofNat 64 bs.length) locMap (cmovccReg32LocMap cc locMap dst) (cmovccReg32Ops cc locMap vDst vSrc) := by
  intro rb env k _; refine l1_start fun hag => ?_; rcases wpOps_condCodeEval ctx hag hFlags _ with ⟨xs, hLen, hWp1, hCond⟩
  let cond := _root_.X86.evalCond cc rb.rflags; let src32 := (rb.readReg64 src).truncate 32; let dst32 := (rb.readReg64 dst).truncate 32
  let sel32 := if cond then src32 else dst32; let sel64 := sel32.zeroExtend 64; let ys : List Val := [.int .w64 sel64, .int .w32 sel32, .int .w32 dst32, .int .w32 src32]
  rw [show wpOps A ctx.lm ctx.envCtx ctx.v4Cfg ctx.ab ctx.onExit (cmovccReg32Ops cc locMap vDst vSrc) env k = k ((ys ++ xs) ++ env) by
    rw [cmovccReg32Ops, wpOps_append_eq, hWp1]
    simp only [wpOps_pure_cons, wpOps_nil_eq, CorePureOp.isDiv, envGetList, List.map, envGet_cons_succ, envGet_zero, hCond, envGet_shift_gpr hag hSrc hLen, envGet_shift_gpr hag hDst hLen, evalCorePureOp, asInt_int]
    cases hC : _root_.X86.evalCond cc rb.rflags <;> simp [ys, cond, sel64, sel32, src32, dst32, hC, Val.ty, asInt_int]]
  exact reaches_lift_det (_root_.X86.reaches_step_pure_det hext hpos hle15 hdec fun s hRun hRip hRb => by
      have hCS : _root_.X86.evalCond cc s.rflags = cond := by simp [cond, ← hRb, X86Regs.ofState]
      have hD32 : (_root_.X86.OpSize.D32 == _root_.X86.OpSize.D32) = true := rfl
      cases hC : cond <;> (dsimp only [_root_.X86.execInstPure, _root_.X86.execInstWithSvc]; simp [_root_.X86.EvalResult.pure, _root_.X86.readRmOperand, CpuState.readRegSize, CpuState.writeRegSize, CpuState.writeReg32, CpuState.readReg32, X86Regs.readReg64, hCS, hC, hD32, hRip, hRun, sel64, sel32, src32, dst32, trunc_zext_of_le (src := .w32) (dst := .w64) (by decide), X86Regs.writeReg64, X86Regs.ofState, CpuState.setRip, ← hRb]))
    (x86EnvAgrees_update_gpr hag (by simp [ys, hLen]) dst sel64 (xs := ys ++ xs) rfl) rfl

@[expose] def setccReg8Ops (cc : CondCode) (dst8 : Reg8) (locMap : X86LocMap) (vBase : VarId) : List Op :=
  let c := condCodeEval cc locMap; let n := c.1.length; let lo := if dst8.isHigh then 8 else 0
  c.1 ++ [.pure (.const .w64 1#64) [], .pure (.const .w64 0#64) [], .pure (.select (.int .w64)) [c.2 + 2, 1, 0], .pure (.insertBits .w64 lo 8) [vBase + n + 3, 0]]
@[expose] def setccReg8LocMap (cc : CondCode) (dst8 : Reg8) (locMap : X86LocMap) : X86LocMap :=
  setLocMap (shiftLocMap ((condCodeEval cc locMap).1.length + 4) locMap) (.gpr dst8.toReg64) 0

/-- L0 → L1 rule for `setcc r8`: lifts to `insertBits .w64 0 8` (or `8 8` for `ah..bh`) of `select cond 1 0`. -/
theorem l1_rule_setcc_reg8 {A : V4Arch X86.SepProp} (ctx : X86L1Ctx A) {pc : BitVec 64} {bs : List (BitVec 8)} {cc : CondCode} {dst8 : Reg8} {locMap : X86LocMap} {vBase : VarId}
    (hext : ctx.runCfg.prog.externAt? pc = none) (hpos : 1 ≤ bs.length) (hle15 : bs.length ≤ 15) (hdec : _root_.X86.decode bs = some (.setcc cc (.reg8 dst8), bs.length))
    (hFlags : condFlagsOk cc locMap) (hBase : locMap (.gpr dst8.toReg64) = some vBase) :
    X86L1StepSim ctx (_root_.X86.codeAt pc bs) pc (fun pc' _ _ => pc' = pc + BitVec.ofNat 64 bs.length) locMap (setccReg8LocMap cc dst8 locMap) (setccReg8Ops cc dst8 locMap vBase) := by
  intro rb env k _; refine l1_start fun hag => ?_; let lo := if dst8.isHigh then 8 else 0
  rcases wpOps_condCodeEval ctx hag hFlags _ with ⟨xs, hLen, hWp1, hCond⟩
  let cond := _root_.X86.evalCond cc rb.rflags; let b64 : BitVec 64 := if cond then 1#64 else 0#64
  let merged := bvInsertBits lo 8 (rb.readReg64 dst8.toReg64) b64; let ys : List Val := [.int .w64 merged, .int .w64 b64, .int .w64 0#64, .int .w64 1#64]
  rw [show wpOps A ctx.lm ctx.envCtx ctx.v4Cfg ctx.ab ctx.onExit (setccReg8Ops cc dst8 locMap vBase) env k = k ((ys ++ xs) ++ env) by
    rw [setccReg8Ops, wpOps_append_eq, hWp1]
    simp only [wpOps_pure_cons, wpOps_nil_eq, CorePureOp.isDiv, envGetList, List.map, envGet_cons_succ, envGet_zero, hCond, envGet_shift_gpr hag hBase hLen, evalCorePureOp, asInt_int]
    cases hC : _root_.X86.evalCond cc rb.rflags <;> simp [ys, cond, merged, b64, lo, hC, Val.ty, asInt_int]]
  exact reaches_lift_det (_root_.X86.reaches_step_pure_det hext hpos hle15 hdec fun s hRun hRip hRb => by
      have hCS : _root_.X86.evalCond cc s.rflags = cond := by simp [cond, ← hRb, X86Regs.ofState]
      have hOld : s.regs.get dst8.toReg64 = rb.readReg64 dst8.toReg64 := by simp [← hRb, X86Regs.ofState, X86Regs.readReg64]
      (dsimp only [_root_.X86.execInstPure, _root_.X86.execInstWithSvc]; simp [_root_.X86.EvalResult.pure, _root_.X86.writeRmOperand, CpuState.writeReg8, hCS, hOld, hRip, hRun, merged, lo, b64, bvInsertBits_setcc_eq (rb.readReg64 dst8.toReg64) dst8 cond, X86Regs.writeReg64, X86Regs.ofState, CpuState.setRip, ← hRb]))
    (x86EnvAgrees_update_gpr hag (by simp [ys, hLen]) dst8.toReg64 merged (xs := ys ++ xs) rfl) rfl

/-! ## 5. Control Flow (`jmp rel`, `jcc rel`) -/

/-- L0 → L1 rule for `jmp rel`: unconditionally branches to `pc + len + disp`, preserving all registers and flags. -/
theorem l1_rule_jmp_rel {A : V4Arch X86.SepProp} (ctx : X86L1Ctx A) {pc disp : BitVec 64} {bs : List (BitVec 8)} {locMap : X86LocMap}
    (hext : ctx.runCfg.prog.externAt? pc = none) (hpos : 1 ≤ bs.length) (hle15 : bs.length ≤ 15) (hdec : _root_.X86.decode bs = some (.jmpRel disp, bs.length)) :
    X86L1StepSim ctx (_root_.X86.codeAt pc bs) pc (fun pc' _ _ => pc' = pc + BitVec.ofNat 64 bs.length + disp) locMap locMap [] := by
  intro rb env k _; refine l1_start fun hag => reaches_lift_det
    (_root_.X86.reaches_step_pure_det hext hpos hle15 hdec fun s hRun hRip hRb => by
      (dsimp only [_root_.X86.execInstPure, _root_.X86.execInstWithSvc]; simp [_root_.X86.EvalResult.pure, hRip, hRun, ← hRb, X86Regs.ofState, CpuState.setRip])) hag rfl

end

private theorem l1_rule_jcc_rel_branch {A : V4Arch X86.SepProp} (ctx : X86L1Ctx A) (taken : Bool)
    {pc disp : BitVec 64} {bs : List (BitVec 8)} {cc : CondCode} {locMap : X86LocMap}
    (hext : ctx.runCfg.prog.externAt? pc = none) (hpos : 1 ≤ bs.length) (hle15 : bs.length ≤ 15)
    (hdec : _root_.X86.decode bs = some (.jccRel cc disp, bs.length)) (hFlags : condFlagsOk cc locMap) :
    let c := condCodeEval cc locMap
    X86L1StepSimG ctx (_root_.X86.codeAt pc bs) pc (fun rb _ => _root_.X86.evalCond cc rb.rflags = taken)
      (fun pc' rb' env' => pc' = (if taken then pc + BitVec.ofNat 64 bs.length + disp else pc + BitVec.ofNat 64 bs.length) ∧
        (envGet env' c.2).asBool = taken ∧ _root_.X86.evalCond cc rb'.rflags = taken) locMap (shiftLocMap c.1.length locMap) c.1 := by
  dsimp only; intro rb env k hC; refine l1_start fun hag => ?_
  rcases wpOps_condCodeEval ctx hag hFlags k with ⟨xs, hLen, hWp, hCond⟩; rw [hWp]
  refine reaches_lift_det (_root_.X86.reaches_step_pure_det hext hpos hle15 hdec fun s hRun hRip hRb => by
      have hCS : _root_.X86.evalCond cc s.rflags = taken := by simpa [← hRb, X86Regs.ofState] using hC
      (dsimp only [_root_.X86.execInstPure, _root_.X86.execInstWithSvc]; simp [_root_.X86.EvalResult.pure, hCS, hRip, hRun, ← hRb, X86Regs.ofState, CpuState.setRip]))
    (by rw [← hLen]; exact x86EnvAgrees_push_list hag xs) ⟨rfl, by rw [hCond, hC], hC⟩

public section

/-- L0 → L1 rule for taken `jcc rel` (`X86.evalCond cc rb.rflags = true`). -/
theorem l1_rule_jcc_rel_taken {A : V4Arch X86.SepProp} (ctx : X86L1Ctx A) {pc disp : BitVec 64} {bs : List (BitVec 8)} {cc : CondCode} {locMap : X86LocMap}
    (hext : ctx.runCfg.prog.externAt? pc = none) (hpos : 1 ≤ bs.length) (hle15 : bs.length ≤ 15) (hdec : _root_.X86.decode bs = some (.jccRel cc disp, bs.length)) (hFlags : condFlagsOk cc locMap) :
    let c := condCodeEval cc locMap; X86L1StepSimG ctx (_root_.X86.codeAt pc bs) pc (fun rb _ => _root_.X86.evalCond cc rb.rflags = true)
      (fun pc' rb' env' => pc' = pc + BitVec.ofNat 64 bs.length + disp ∧ (envGet env' c.2).asBool = true ∧ _root_.X86.evalCond cc rb'.rflags = true) locMap (shiftLocMap c.1.length locMap) c.1 :=
  l1_rule_jcc_rel_branch ctx true hext hpos hle15 hdec hFlags

/-- L0 → L1 rule for fall-through `jcc rel` (`X86.evalCond cc rb.rflags = false`). -/
theorem l1_rule_jcc_rel_not_taken {A : V4Arch X86.SepProp} (ctx : X86L1Ctx A) {pc disp : BitVec 64} {bs : List (BitVec 8)} {cc : CondCode} {locMap : X86LocMap}
    (hext : ctx.runCfg.prog.externAt? pc = none) (hpos : 1 ≤ bs.length) (hle15 : bs.length ≤ 15) (hdec : _root_.X86.decode bs = some (.jccRel cc disp, bs.length)) (hFlags : condFlagsOk cc locMap) :
    let c := condCodeEval cc locMap; X86L1StepSimG ctx (_root_.X86.codeAt pc bs) pc (fun rb _ => _root_.X86.evalCond cc rb.rflags = false)
      (fun pc' rb' env' => pc' = pc + BitVec.ofNat 64 bs.length ∧ (envGet env' c.2).asBool = false ∧ _root_.X86.evalCond cc rb'.rflags = false) locMap (shiftLocMap c.1.length locMap) c.1 :=
  l1_rule_jcc_rel_branch ctx false hext hpos hle15 hdec hFlags

/-- Unified L0 → L1 rule for `jcc rel`: connects `X86.Instr.jccRel cc disp` directly to `l1Term_condBr` / `Term.condBr`. -/
theorem l1_rule_jcc_rel {A : V4Arch X86.SepProp} (ctx : X86L1Ctx A)
    {pc disp : BitVec 64} {bs : List (BitVec 8)} {cc : CondCode} {locMap : X86LocMap}
    {blkId thenBlk elseBlk : BlockId} {thenArgs elseArgs : List VarId} {jump : BlockId → List Val → X86.SepProp} {post tailPost : List Val → X86.SepProp}
    (hext : ctx.runCfg.prog.externAt? pc = none) (hpos : 1 ≤ bs.length) (hle15 : bs.length ≤ 15)
    (hdec : _root_.X86.decode bs = some (.jccRel cc disp, bs.length)) (hFlags : condFlagsOk cc locMap) (rb : X86Regs) (env : List Val) (F : X86.SepProp) :
    let c := condCodeEval cc locMap
    _root_.X86.Reaches ctx.runCfg pc
      (_root_.X86.codeAt pc bs ∗ x86StateRel A ctx.lm locMap env rb
        (wpOps A ctx.lm ctx.envCtx ctx.v4Cfg ctx.ab ctx.onExit c.1 env
          (fun env' => wpTerm A ctx.lm ctx.envCtx blkId jump post tailPost (.condBr c.2 thenBlk thenArgs elseBlk elseArgs) env')) F)
      (fun pc' => _root_.X86.codeAt pc bs ∗ ∃ₛ rb' : X86Regs, ∃ₛ env' : List Val,
        ⌜pc' = (if (envGet env' c.2).asBool then pc + BitVec.ofNat 64 bs.length + disp else pc + BitVec.ofNat 64 bs.length) ∧
         (envGet env' c.2).asBool = _root_.X86.evalCond cc rb'.rflags⌝ ∗
        x86StateRel A ctx.lm (shiftLocMap c.1.length locMap) env' rb'
          (if (envGet env' c.2).asBool then jump thenBlk (envGetList env' thenArgs) else jump elseBlk (envGetList env' elseArgs)) F) := by
  let c := condCodeEval cc locMap
  haveI := ctx.hStatic
  refine _root_.X86.reaches_conseq (_root_.X86.Entails.refl _) (fun pc' =>
    _root_.X86.sepConj_mono_right _ (_root_.X86.sepExists_mono fun rb' => _root_.X86.sepExists_mono fun env' =>
      _root_.X86.pure_sepConj_elim_left fun ⟨hpc', hBool, hRbC⟩ =>
        _root_.X86.pure_sepConj_intro_left ⟨by rw [hpc', hBool], by rw [hBool, hRbC]⟩
          (_root_.X86.sepConj_mono_right _ (_root_.X86.sepConj_mono_left _
            (l1Term_condBr ctx.hLogic ctx.lm ctx.envCtx blkId jump post tailPost c.2 thenBlk thenArgs elseBlk elseArgs env')))))
    (l1Step_frame (l1_rule_jcc_rel_branch ctx (_root_.X86.evalCond cc rb.rflags) hext hpos hle15 hdec hFlags)
      rb env (fun env' => wpTerm A ctx.lm ctx.envCtx blkId jump post tailPost (.condBr c.2 thenBlk thenArgs elseBlk elseArgs) env') F rfl)

/-! ## 6. Logical & Arithmetic Right Shifts (`shr`, `sar`) -/

@[expose] def shiftImm64LocMap (locMap : X86LocMap) (dst : Reg64) : X86LocMap :=
  setLocsMap (shiftLocMap 14 locMap) [(.gpr dst, 12), (.flag .cf, 6), (.flag .zf, 5), (.flag .sf, 4), (.flag .of, 3), (.flag .pf, 1), (.flag .af, 0)]
@[expose] def rshift64PreOps (isArith : Bool) (imm : BitVec 8) (vDst : VarId) : List Op :=
  [ .pure (.const .w64 (BitVec.ofNat 64 imm.toNat)) [], .pure (.bin (if isArith then .ashr else .lshr) .w64) [vDst + 1, 0]
  , .pure (.const .w64 (BitVec.ofNat 64 (imm.toNat - 1))) [], .pure (.bin .lshr .w64) [vDst + 3, 0], .pure (.const .w64 1#64) []
  , .pure (.bin .and .w64) [1, 0], .pure (.const .w64 0#64) [], .pure (.cmp .ne .w64) [1, 0], .pure (.cmp .eq .w64) [6, 1], .pure (.cmp .slt .w64) [7, 2] ]
@[expose] def rshift64ImmOps (isArith : Bool) (imm : BitVec 8) (vDst : VarId) : List Op :=
  rshift64PreOps isArith imm vDst ++ [if imm == 1#8 then (if isArith then .pure (.constBool false) [] else .pure (.cmp .slt .w64) [vDst + 10, 3]) else .undef .bool, .pure (.trunc .w64 .w8) [9], .pure .parity8 [0], .undef .bool]
@[expose] def shr64ImmOps (imm : BitVec 8) (vDst : VarId) : List Op := rshift64ImmOps false imm vDst
@[expose] def sar64ImmOps (imm : BitVec 8) (vDst : VarId) : List Op := rshift64ImmOps true imm vDst

end

private theorem l1_rule_rshift64_imm_aux {A : V4Arch X86.SepProp} (ctx : X86L1Ctx A) (isArith : Bool)
    {pc : BitVec 64} {bs : List (BitVec 8)} {dst : Reg64} {imm : BitVec 8} {locMap : X86LocMap} {vDst : VarId}
    (hext : ctx.runCfg.prog.externAt? pc = none) (hpos : 1 ≤ bs.length) (hle15 : bs.length ≤ 15)
    (hdec : _root_.X86.decode bs = some (.shift (if isArith then .sar else .shr) .Q64 (.reg dst) (.imm imm), bs.length))
    (hImmLo : 1 ≤ imm.toNat) (hImmHi : imm.toNat < 64) (hDst : locMap (.gpr dst) = some vDst) :
    X86L1StepSim ctx (_root_.X86.codeAt pc bs) pc (fun pc' _ _ => pc' = pc + BitVec.ofNat 64 bs.length) locMap (shiftImm64LocMap locMap dst) (rshift64ImmOps isArith imm vDst) := by
  intro rb env k _; refine l1_start fun hag => ?_
  let a := rb.readReg64 dst; let n := imm.toNat; let r : BitVec 64 := if isArith then a.sshiftRight n else a >>> n
  have hAnd : n &&& 63 = n := by rw [Nat.and_two_pow_sub_one_eq_mod n 6, Nat.mod_eq_of_lt hImmHi]
  have hMod : (BitVec.ofNat 64 n).toNat % 64 = n := by simp [BitVec.toNat_ofNat]; omega
  have hMod1 : (BitVec.ofNat 64 (n - 1)).toNat % 64 = n - 1 := by simp [BitVec.toNat_ofNat]; omega
  let of1 : Bool := if isArith then false else a.getLsbD 63
  let rf : RFlags := RFlags.mk (a.getLsbD (n - 1)) (_root_.X86.parity8 (r.truncate 8)) false (r == 0#64) (r.getLsbD 63) (if n == 1 then of1 else false) rb.rflags.df
  let rb' := (rb.writeReg64 dst r).setRFlags rf
  have hstep : _root_.X86.Reaches ctx.runCfg pc (_root_.X86.codeAt pc bs ∗ _root_.X86.regsOwn rb)
      (fun pc' => ⌜pc' = pc + BitVec.ofNat 64 bs.length⌝ ∗ ∃ₛ rbF : X86Regs, ⌜X86Regs.agreeExcept 0#16 { af := true, of := n != 1 } rb' rbF⌝ ∗ _root_.X86.regsOwn rbF) :=
    _root_.X86.reaches_step_pure hext hpos hle15 hdec fun s hRun hRip hRb => by
      have hQ64 : (_root_.X86.OpSize.Q64 == _root_.X86.OpSize.Q64) = true := rfl
      have hNe0 : (n == 0) = false := (by simp; omega); have hGe : ¬ (n ≥ 64) := (by omega); have hLe : n ≤ 64 := (by omega)
      cases isArith <;> (dsimp only [_root_.X86.execInstPure, _root_.X86.execInstWithSvc]; simp [_root_.X86.evalShift, _root_.X86.readRmOperand,
        _root_.X86.writeRmOperand, _root_.X86.readShiftCount, _root_.X86.sext64, _root_.X86.opSizeMask, and_allOnes64, hQ64,
        CpuState.readRegSize, CpuState.writeRegSize, CpuState.readReg64, CpuState.writeReg64, X86Regs.readReg64, X86Regs.writeReg64,
        X86Regs.setRFlags, X86Regs.ofState, CpuState.setRFlags, CpuState.setRip, ← hRb, hRip, hRun, hAnd, hNe0, hGe, hLe, hImmHi, rb', rf, of1, r, a, n])
  let aSh := a >>> (n - 1); let aBit := aSh &&& 1#64
  let xsPre : List Val := [ .bool (evalCmpPred .slt .w64 r 0#64), .bool (evalCmpPred .eq .w64 r 0#64), .bool (evalCmpPred .ne .w64 aBit 0#64),
    .int .w64 0#64, .int .w64 aBit, .int .w64 1#64, .int .w64 aSh, .int .w64 (BitVec.ofNat 64 (n - 1)), .int .w64 r, .int .w64 (BitVec.ofNat 64 n) ]
  have hPre : ∀ k1, wpOps A ctx.lm ctx.envCtx ctx.v4Cfg ctx.ab ctx.onExit (rshift64PreOps isArith imm vDst) env k1 = k1 (xsPre ++ env) := fun k1 => by
    cases isArith <;> simp only [rshift64PreOps, Bool.false_eq_true, ↓reduceIte, wpOps_pure_cons, wpOps_nil_eq, CorePureOp.isDiv, envGetList, List.map,
      envGet_cons_succ, envGet_zero, x86EnvAgrees_lookup_gpr hag hDst, evalCorePureOp, evalBinOp, asInt_int, List.cons_append, List.nil_append, hMod, hMod1, xsPre, r, aSh, aBit, a, n]
  have hCfEq : evalCmpPred .ne .w64 aBit 0#64 = rf.cf := by simpa [evalCmpPred, aBit, aSh, rf] using lshr_and_one_ne_zero a (k := n - 1)
  have hMkAg : ∀ (rbF : X86Regs) (hAg : X86Regs.agreeExcept 0#16 { af := true, of := n != 1 } rb' rbF) (ofV : Bool), ofV = rbF.rflags.of →
      x86EnvAgrees (shiftImm64LocMap locMap dst) (.bool rbF.rflags.af :: .bool (bvPopcnt (r.truncate 8) % 2 == 0) :: .int .w8 (r.truncate 8) :: .bool ofV :: (xsPre ++ env)) rbF :=
    fun rbF hAg ofV hOf => x86EnvAgrees_update_flags6 (dstUpd := [(.gpr dst, 12)]) (n := 14)
      (xs := .bool rbF.rflags.af :: .bool (bvPopcnt (r.truncate 8) % 2 == 0) :: .int .w8 (r.truncate 8) :: .bool ofV :: xsPre) (rbMid := rb') (rf := rf) hag (by simp [xsPre]) rfl hAg rfl
      (fun l v hm => by
        simp only [List.mem_singleton, Prod.mk.injEq] at hm; rcases hm with ⟨rfl, rfl⟩; have hRd : rb'.readReg64 dst = r := reg64_read_write_eq rb dst r
        simpa [xsPre, x86LocEnv, hRd, envGet_cons_succ, envGet_zero] using (x86LocEnv_eq_of_agreeExcept hAg (l := .gpr dst) (by simp [agreeExceptPreservesLoc])).symm)
      (fun g hnd => reg64_read_write_ne rb (fun h => by subst h; exact hnd 12 (by simp)) r) (fun _ => rfl)
      (by simp only [xsPre, envGet_cons_succ, envGet_zero, List.cons_append, hCfEq]) (by simp only [xsPre, envGet_cons_succ, envGet_zero, List.cons_append, evalCmpPred, rf])
      (by simp only [xsPre, envGet_cons_succ, envGet_zero, List.cons_append, rf, (getLsbD_63_eq_slt_zero r).symm]) (by simp only [envGet_cons_succ, envGet_zero, List.cons_append, hOf])
      (by simp only [envGet_cons_succ, envGet_zero, List.cons_append, rf, (parity8_eq_bvPopcnt (r.truncate 8)).symm]) rfl
  rw [rshift64ImmOps, wpOps_append_eq, hPre]
  by_cases h1 : imm = 1#8
  · have hN1 : n = 1 := (by simp [n, h1]); let ofE : Bool := if isArith then false else evalCmpPred .slt .w64 a 0#64
    rw [show wpOps A ctx.lm ctx.envCtx ctx.v4Cfg ctx.ab ctx.onExit [if imm == 1#8 then (if isArith then .pure (.constBool false) [] else .pure (.cmp .slt .w64) [vDst + 10, 3]) else .undef .bool, .pure (.trunc .w64 .w8) [9], .pure .parity8 [0], .undef .bool] (xsPre ++ env) k =
        wpOp A ctx.lm ctx.envCtx ctx.v4Cfg ctx.ab ctx.onExit (.undef .bool) (.bool (bvPopcnt (r.truncate 8) % 2 == 0) :: .int .w8 (r.truncate 8) :: .bool ofE :: (xsPre ++ env)) k by
      cases isArith <;> simp only [h1, BEq.refl, ↓reduceIte, Bool.false_eq_true, wpOps_pure_cons, wpOps_undef_singleton, CorePureOp.isDiv,
        envGetList, List.map, envGet_cons_succ, envGet_zero, List.nil_append, x86EnvAgrees_lookup_gpr hag hDst, evalCorePureOp, asInt_int, List.cons_append, xsPre, ofE, a]]
    refine reaches_lift_undef hstep fun rbF hAg => ?_
    have hOfF : ofE = rbF.rflags.of := by
      rw [show rbF.rflags.of = rf.of by simpa [rb', x86LocEnv, X86Regs.setRFlags] using x86LocEnv_eq_of_agreeExcept hAg (l := .flag .of) (by simp [agreeExceptPreservesLoc, rflagsMaskKills, hN1])]
      cases isArith <;> simp only [rf, of1, ofE, hN1, BEq.refl, ↓reduceIte, Bool.false_eq_true, getLsbD_63_eq_slt_zero]
    exact ⟨_, wpOp_undef_inst ctx.hLogic ctx.lm ctx.envCtx ctx.v4Cfg ctx.ab ctx.onExit .bool _ k rfl, hMkAg rbF hAg ofE hOfF, rfl⟩
  · have hNe1 : (imm == 1#8) = false := by simp [h1]
    rw [show wpOps A ctx.lm ctx.envCtx ctx.v4Cfg ctx.ab ctx.onExit [if imm == 1#8 then (if isArith then .pure (.constBool false) [] else .pure (.cmp .slt .w64) [vDst + 10, 3]) else .undef .bool, .pure (.trunc .w64 .w8) [9], .pure .parity8 [0], .undef .bool] (xsPre ++ env) k =
        wpOp A ctx.lm ctx.envCtx ctx.v4Cfg ctx.ab ctx.onExit (.undef .bool) (xsPre ++ env) (fun env1 => wpOps A ctx.lm ctx.envCtx ctx.v4Cfg ctx.ab ctx.onExit [.pure (.trunc .w64 .w8) [9], .pure .parity8 [0], .undef .bool] env1 k)
      by simp only [hNe1, Bool.false_eq_true, ↓reduceIte, wpOps_undef_cons]]
    refine reaches_lift_undef hstep fun rbF hAg => ?_
    have hMid : wpOps A ctx.lm ctx.envCtx ctx.v4Cfg ctx.ab ctx.onExit [.pure (.trunc .w64 .w8) [9], .pure .parity8 [0], .undef .bool] (.bool rbF.rflags.of :: (xsPre ++ env)) k =
        wpOp A ctx.lm ctx.envCtx ctx.v4Cfg ctx.ab ctx.onExit (.undef .bool) (.bool (bvPopcnt (r.truncate 8) % 2 == 0) :: .int .w8 (r.truncate 8) :: .bool rbF.rflags.of :: (xsPre ++ env)) k := by
      simp only [wpOps_pure_cons, wpOps_undef_singleton, CorePureOp.isDiv, envGetList, List.map, envGet_cons_succ, envGet_zero, evalCorePureOp, asInt_int, List.cons_append, xsPre]
    exact ⟨_, (wpOp_undef_inst ctx.hLogic ctx.lm ctx.envCtx ctx.v4Cfg ctx.ab ctx.onExit .bool (xsPre ++ env) _ (v := .bool rbF.rflags.of) rfl).trans
      (by rw [hMid]; exact wpOp_undef_inst ctx.hLogic ctx.lm ctx.envCtx ctx.v4Cfg ctx.ab ctx.onExit .bool _ k (v := .bool rbF.rflags.af) rfl), hMkAg rbF hAg rbF.rflags.of rfl, rfl⟩

public section

/-- L0 → L1 rule for `shr r64, imm` (`1 ≤ imm.toNat < 64`). -/
theorem l1_rule_shr64_imm {A : V4Arch X86.SepProp} (ctx : X86L1Ctx A) {pc : BitVec 64} {bs : List (BitVec 8)} {dst : Reg64} {imm : BitVec 8} {locMap : X86LocMap} {vDst : VarId}
    (hext : ctx.runCfg.prog.externAt? pc = none) (hpos : 1 ≤ bs.length) (hle15 : bs.length ≤ 15) (hdec : _root_.X86.decode bs = some (.shift .shr .Q64 (.reg dst) (.imm imm), bs.length))
    (hImmLo : 1 ≤ imm.toNat) (hImmHi : imm.toNat < 64) (hDst : locMap (.gpr dst) = some vDst) :
    X86L1StepSim ctx (_root_.X86.codeAt pc bs) pc (fun pc' _ _ => pc' = pc + BitVec.ofNat 64 bs.length) locMap (shiftImm64LocMap locMap dst) (shr64ImmOps imm vDst) :=
  l1_rule_rshift64_imm_aux ctx false hext hpos hle15 hdec hImmLo hImmHi hDst

/-- L0 → L1 rule for `sar r64, imm` (`1 ≤ imm.toNat < 64`). -/
theorem l1_rule_sar64_imm {A : V4Arch X86.SepProp} (ctx : X86L1Ctx A) {pc : BitVec 64} {bs : List (BitVec 8)} {dst : Reg64} {imm : BitVec 8} {locMap : X86LocMap} {vDst : VarId}
    (hext : ctx.runCfg.prog.externAt? pc = none) (hpos : 1 ≤ bs.length) (hle15 : bs.length ≤ 15) (hdec : _root_.X86.decode bs = some (.shift .sar .Q64 (.reg dst) (.imm imm), bs.length))
    (hImmLo : 1 ≤ imm.toNat) (hImmHi : imm.toNat < 64) (hDst : locMap (.gpr dst) = some vDst) :
    X86L1StepSim ctx (_root_.X86.codeAt pc bs) pc (fun pc' _ _ => pc' = pc + BitVec.ofNat 64 bs.length) locMap (shiftImm64LocMap locMap dst) (sar64ImmOps imm vDst) :=
  l1_rule_rshift64_imm_aux ctx true hext hpos hle15 hdec hImmLo hImmHi hDst

end

end ProofLib.X86.V4
