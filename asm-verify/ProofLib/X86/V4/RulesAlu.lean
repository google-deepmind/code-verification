/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import ProofLib.X86.V4.L1StateRel
public import ProofLib.X86.SymExec.StepShapes

import ProofLib.X86.Logic.Hoare
import ProofLib.Core.V4.WP.Refinement

/-!
# x86-64 General-Purpose ALU, Bitwise, Carry, Move, Extension, & `LEA` L0 → L1 Lifting Rules

Modular `X86L1StepSim` rules grounded in `X86.execInstPure`, `X86.reaches_step_pure{_det}`, and
`ProofLib.X86.V4.L1StateRel`: 64/32-bit ALU (`add`, `sub`, `and`, `or`, `xor`, `xor r32, r32`, imm),
fixed-polarity carry/borrow (`adc`, `sbb`), unary (`not`, `neg`), moves/partial-16/extensions
(`mov`, `movabs`, `movzx`, `movsxd`), and memory-free, flag-preserving `lea [base + disp]`.
-/

open X86
open ProofLib.V4

namespace ProofLib.X86.V4

/-! ## Private Bitvector & Flag Equivalence Lemmas -/

private theorem parity8_nibbles :
    ∀ hi lo : Fin 16, let b := BitVec.ofNat 8 (hi.val * 16 + lo.val); X86.parity8 b = (bvPopcnt b % 2 == 0) := by decide
private theorem parity8_eq_bvPopcnt (b : BitVec 8) : X86.parity8 b = (bvPopcnt b % 2 == 0) := by
  have hlt := b.isLt
  have heq : BitVec.ofNat 8 (b.toNat / 16 * 16 + b.toNat % 16) = b :=
    BitVec.eq_of_toNat_eq (by simp only [BitVec.toNat_ofNat]; omega)
  simpa [heq] using parity8_nibbles ⟨b.toNat / 16, by omega⟩ ⟨b.toNat % 16, by omega⟩
private theorem bv_slt_zero_eq_getLsbD {w : Nat} (v : BitVec w) : v.slt (0#w) = v.getLsbD (w - 1) := by
  apply Bool.eq_iff_iff.mpr
  rw [BitVec.slt_iff_toInt_lt, BitVec.toInt_zero, ← BitVec.msb_eq_getLsbD_last (x := v), BitVec.msb_eq_toInt]; simp
private theorem bv_msb_iff {w : Nat} (hw : 0 < w) (v : BitVec w) : v.getLsbD (w - 1) = decide (2 ^ (w - 1) ≤ v.toNat) := by
  rw [← bv_slt_zero_eq_getLsbD]; apply Bool.eq_iff_iff.mpr
  rw [BitVec.slt_iff_toInt_lt, BitVec.toInt_zero, BitVec.toInt_eq_toNat_cond]; have hlt := v.isLt
  have hpow : 2 ^ w = 2 * 2 ^ (w - 1) := by conv => lhs; rw [show w = (w - 1) + 1 by omega, Nat.pow_succ, Nat.mul_comm]
  simp only [decide_eq_true_eq]; split <;> omega
private theorem bv64_and_allOnes (v : BitVec 64) : v &&& 0xffffffffffffffff#64 = v := BitVec.and_allOnes (x := v)
private theorem bv_trunc_zext {m n : Nat} (h : m ≤ n) (x : BitVec m) : (x.zeroExtend n).truncate m = x :=
  BitVec.eq_of_getLsbD_eq fun i hi => by simp [BitVec.zeroExtend, BitVec.truncate, hi, show i < n by omega]
private theorem bv_setWidth_32_64 (x : BitVec 32) :
    BitVec.setWidth 64 (BitVec.setWidth 32 (BitVec.setWidth 64 x)) = BitVec.setWidth 64 x := by simp
private theorem bv64_and_mask32 (v : BitVec 64) : v &&& 0x00000000ffffffff#64 = (v.truncate 32).zeroExtend 64 :=
  BitVec.eq_of_getLsbD_eq fun i hi => by
    rw [show (0x00000000ffffffff#64) = BitVec.ofNat 64 (2 ^ 32 - 1) by rfl]
    simp only [BitVec.getLsbD_and, BitVec.getLsbD_ofNat, BitVec.zeroExtend, BitVec.truncate,
      BitVec.getLsbD_setWidth, Nat.testBit_two_pow_sub_one, hi, decide_true, Bool.true_and]
    by_cases h32 : i < 32 <;> simp [h32]
private theorem bvInsertBits_low16_eq (base : BitVec 64) (v : BitVec 16) :
    bvInsertBits 0 16 base (v.zeroExtend 64) = (base &&& 0xffffffffffff0000#64) ||| v.zeroExtend 64 := by
  unfold bvInsertBits; apply BitVec.eq_of_getLsbD_eq; intro i hi
  rw [show (0xffffffffffff0000#64) = ~~~(BitVec.ofNat 64 (2 ^ 16 - 1)) by decide]
  simp only [BitVec.getLsbD_or, BitVec.getLsbD_and, BitVec.getLsbD_not, BitVec.getLsbD_shiftLeft,
    BitVec.getLsbD_ofNat, BitVec.zeroExtend, BitVec.getLsbD_setWidth, Nat.testBit_two_pow_sub_one,
    hi, Nat.sub_zero, decide_true, Bool.true_and]
  by_cases h16 : i < 16
  · simp [h16]
  · simp [h16, BitVec.getLsbD_of_ge v i (by omega)]

local macro "bv_of_finish" w:term "," m:term "," a:term "," b:term "with" "[" ls:Lean.Parser.Tactic.simpLemma,* "]" : tactic =>
  `(tactic| (
    rw [show $w - 1 = $m by rfl, bv_msb_iff (by omega) $a, bv_msb_iff (by omega) $b, bv_msb_iff (by omega),
      BitVec.toInt_eq_toNat_cond $a, BitVec.toInt_eq_toNat_cond $b]
    simp only [show $w - 1 = $m by rfl, $ls,*]; apply Bool.eq_iff_iff.mpr
    by_cases h1 : 2 ^ $m ≤ ($a).toNat <;> by_cases h2 : 2 ^ $m ≤ ($b).toNat <;> simp [h1, h2] <;> omega))

private theorem adc64_of_eq (a b : BitVec 64) (cin : Bool) :
    ((a.getLsbD 63 == b.getLsbD 63) && ((evalAdc .w64 a b cin).getLsbD 63 != a.getLsbD 63)) = evalAdcOvf .w64 a b cin := by
  have ha := a.isLt; have hb := b.isLt
  cases cin <;> (dsimp only [evalAdc, evalAdcOvf, W.bits]; simp only [Bool.false_eq_true, ↓reduceIte]; bv_of_finish 64, 63, a, b with [BitVec.toNat_add, BitVec.toNat_ofNat, Nat.mod_add_mod])
private theorem sbb64_of_eq (a b : BitVec 64) (bin : Bool) :
    ((a.getLsbD 63 != b.getLsbD 63) && ((evalSbb .w64 a b bin).getLsbD 63 != a.getLsbD 63)) = evalSbbOvf .w64 a b bin := by
  have ha := a.isLt; have hb := b.isLt
  have hsub : (a - b).toNat = (2 ^ 64 + a.toNat - b.toNat) % 2 ^ 64 := by simp [BitVec.toNat_sub]; omega
  cases bin <;> (dsimp only [evalSbb, evalSbbOvf, W.bits]; simp only [Bool.false_eq_true, ↓reduceIte]; bv_of_finish 64, 63, a, b with [BitVec.toNat_sub, BitVec.toNat_ofNat, hsub])
private theorem add32_of_eq (a b : BitVec 32) :
    ((a.getLsbD 31 == b.getLsbD 31) && ((a + b).getLsbD 31 != a.getLsbD 31)) = evalOvfPred .addS .w32 a b := by
  have ha := a.isLt; have hb := b.isLt; dsimp only [evalOvfPred, W.bits]; bv_of_finish 32, 31, a, b with [BitVec.toNat_add]
private theorem sub32_of_eq (a b : BitVec 32) :
    ((a.getLsbD 31 != b.getLsbD 31) && ((a - b).getLsbD 31 != a.getLsbD 31)) = evalOvfPred .subS .w32 a b := by
  have ha := a.isLt; have hb := b.isLt; dsimp only [evalOvfPred, W.bits]; bv_of_finish 32, 31, a, b with [BitVec.toNat_sub]
private theorem neg64_of_eq (a : BitVec 64) : evalSbbOvf .w64 0#64 a false = evalOvfPred .negS .w64 a 0#64 := by
  dsimp only [evalSbbOvf, evalOvfPred, W.bits]
  have hB : -(2 ^ 63 : Int) ≤ a.toInt ∧ a.toInt < (2 ^ 63 : Int) := by rw [BitVec.toInt_eq_toNat_cond]; have := a.isLt; split <;> omega
  rw [BitVec.toInt_zero, show 64 - 1 = 63 by rfl]; apply Bool.eq_iff_iff.mpr; simp only [Bool.false_eq_true, ↓reduceIte, decide_eq_true_eq]; omega

private theorem computeAdd64_spec (a b : BitVec 64) (cin df : Bool) :
    let rr := X86.computeAdd .Q64 a b cin df
    rr.1 = evalAdc .w64 a b cin ∧ rr.2.cf = evalAdcCarry .w64 a b cin ∧ rr.2.pf = (bvPopcnt (rr.1.truncate 8) % 2 == 0) ∧
    rr.2.zf = (rr.1 == 0#64) ∧ rr.2.sf = rr.1.slt 0#64 ∧ rr.2.of = evalAdcOvf .w64 a b cin ∧ rr.2.df = df := by
  simp only [X86.computeAdd, OpSize.bits, opSizeMask, bv64_and_allOnes]
  have hres : BitVec.ofNat 64 (a.toNat + b.toNat + if cin then 1 else 0) = evalAdc .w64 a b cin :=
    BitVec.eq_of_toNat_eq (by cases cin <;> simp [evalAdc, BitVec.toNat_add])
  refine ⟨hres, by simp [evalAdcCarry, W.bits, Nat.shiftLeft_eq], parity8_eq_bvPopcnt _, trivial,
    (bv_slt_zero_eq_getLsbD _).symm, by rw [hres]; exact adc64_of_eq a b cin, trivial⟩
private theorem computeSub64_spec (a b : BitVec 64) (bin df : Bool) :
    let rr := X86.computeSub .Q64 a b bin df
    rr.1 = evalSbb .w64 a b bin ∧ rr.2.cf = evalSbbBorrow .w64 a b bin ∧ rr.2.pf = (bvPopcnt (rr.1.truncate 8) % 2 == 0) ∧
    rr.2.zf = (rr.1 == 0#64) ∧ rr.2.sf = rr.1.slt 0#64 ∧ rr.2.of = evalSbbOvf .w64 a b bin ∧ rr.2.df = df := by
  simp only [X86.computeSub, OpSize.bits, opSizeMask, bv64_and_allOnes]
  have hres : a - b - (if bin then 1#64 else 0#64) = evalSbb .w64 a b bin := by cases bin <;> rfl
  refine ⟨hres, by simp [evalSbbBorrow], parity8_eq_bvPopcnt _, trivial,
    (bv_slt_zero_eq_getLsbD _).symm, by rw [hres]; exact sbb64_of_eq a b bin, trivial⟩
private theorem bv32_zext_mask (x : BitVec 32) : x.zeroExtend 64 &&& 0x00000000ffffffff#64 = x.zeroExtend 64 := by
  rw [bv64_and_mask32, bv_trunc_zext (by omega)]
private theorem bv32_zext_trunc8 (x : BitVec 32) : (x.zeroExtend 64).truncate 8 = x.truncate 8 :=
  BitVec.eq_of_getLsbD_eq fun i hi => by simp [BitVec.zeroExtend, BitVec.truncate, hi]
private theorem bv32_zext_toNat (x : BitVec 32) : (x.zeroExtend 64).toNat = x.toNat := by
  have hx := x.isLt; simp only [BitVec.zeroExtend, BitVec.toNat_setWidth]; omega
private theorem bv32_zext_msb31 (x : BitVec 32) : (x.zeroExtend 64).getLsbD 31 = x.getLsbD 31 := by simp
private theorem bv32_zext_eq_zero (x : BitVec 32) : (x.zeroExtend 64 == 0#64) = (x == 0#32) := by
  apply Bool.eq_iff_iff.mpr; simp only [beq_iff_eq]
  refine ⟨fun h => BitVec.eq_of_toNat_eq ?_, fun h => by subst h; decide⟩
  have h' := congrArg BitVec.toNat h; rw [bv32_zext_toNat] at h'; simpa using h'
private theorem computeAdd32_spec (a b : BitVec 32) (df : Bool) :
    let rr := X86.computeAdd .D32 (a.zeroExtend 64) (b.zeroExtend 64) false df
    rr.1 = (a + b).zeroExtend 64 ∧ rr.2.cf = evalOvfPred .addU .w32 a b ∧ rr.2.pf = (bvPopcnt ((a + b).truncate 8) % 2 == 0) ∧
    rr.2.zf = ((a + b) == 0#32) ∧ rr.2.sf = (a + b).slt 0#32 ∧ rr.2.of = evalOvfPred .addS .w32 a b ∧ rr.2.df = df := by
  simp only [X86.computeAdd, OpSize.bits, opSizeMask, bv32_zext_mask, bv32_zext_toNat, Bool.false_eq_true, ↓reduceIte]
  have hres : BitVec.ofNat 64 (a.toNat + b.toNat + 0) &&& 0x00000000ffffffff#64 = (a + b).zeroExtend 64 := by
    rw [bv64_and_mask32]; congr 1; exact BitVec.eq_of_toNat_eq (by simp [BitVec.toNat_add])
  refine ⟨hres, by simp [evalOvfPred, W.bits, Nat.shiftLeft_eq], by rw [hres, bv32_zext_trunc8, parity8_eq_bvPopcnt],
    by rw [hres, bv32_zext_eq_zero], by rw [hres, bv32_zext_msb31, bv_slt_zero_eq_getLsbD],
    by rw [hres, bv32_zext_msb31, bv32_zext_msb31, bv32_zext_msb31]; exact add32_of_eq a b, trivial⟩
private theorem computeSub32_spec (a b : BitVec 32) (df : Bool) :
    let rr := X86.computeSub .D32 (a.zeroExtend 64) (b.zeroExtend 64) false df
    rr.1 = (a - b).zeroExtend 64 ∧ rr.2.cf = evalOvfPred .subU .w32 a b ∧ rr.2.pf = (bvPopcnt ((a - b).truncate 8) % 2 == 0) ∧
    rr.2.zf = ((a - b) == 0#32) ∧ rr.2.sf = (a - b).slt 0#32 ∧ rr.2.of = evalOvfPred .subS .w32 a b ∧ rr.2.df = df := by
  simp only [X86.computeSub, OpSize.bits, opSizeMask, bv32_zext_mask, bv32_zext_toNat, Bool.false_eq_true, ↓reduceIte]
  have hres : (a.zeroExtend 64 - b.zeroExtend 64 - 0#64) &&& 0x00000000ffffffff#64 = (a - b).zeroExtend 64 := by
    rw [bv64_and_mask32]; congr 1; apply BitVec.eq_of_toNat_eq; have ha := a.isLt; have hb := b.isLt
    simp only [BitVec.sub_zero, BitVec.truncate, BitVec.toNat_setWidth, BitVec.toNat_sub]; omega
  refine ⟨hres, by simp [evalOvfPred], by rw [hres, bv32_zext_trunc8, parity8_eq_bvPopcnt],
    by rw [hres, bv32_zext_eq_zero], by rw [hres, bv32_zext_msb31, bv_slt_zero_eq_getLsbD],
    by rw [hres, bv32_zext_msb31, bv32_zext_msb31, bv32_zext_msb31]; exact sub32_of_eq a b, trivial⟩
private theorem computeLogic64_spec (r : BitVec 64) (df : Bool) :
    let fl := X86.computeLogicFlags .Q64 r df
    fl.1.cf = false ∧ fl.1.pf = (bvPopcnt (r.truncate 8) % 2 == 0) ∧ fl.1.zf = (r == 0#64) ∧
    fl.1.sf = r.slt 0#64 ∧ fl.1.of = false ∧ fl.1.df = df ∧ fl.2 = { af := true } := by
  simp only [X86.computeLogicFlags, OpSize.bits, opSizeMask, bv64_and_allOnes]
  exact ⟨trivial, parity8_eq_bvPopcnt _, trivial, (bv_slt_zero_eq_getLsbD r).symm, trivial, trivial, trivial⟩

/-! ## Private Pure-Op Evaluator & `X86L1StepSim` Combinators -/

private def opsAllNonDivPure : List Op → Bool
  | [] => true
  | .pure pop _ :: rest => !pop.isDiv && opsAllNonDivPure rest
  | _ :: _ => false
private def evalPureOps {A : V4Arch X86.SepProp} (ctx : X86L1Ctx A) : List Op → List Val → List Val
  | [], env => env
  | .pure pop args :: rest, env =>
      evalPureOps ctx rest (evalCorePureOp (A.symAddr ctx.envCtx) ctx.ab (A.tlsBase ctx.v4Cfg) pop (envGetList env args) :: env)
  | _ :: rest, env => evalPureOps ctx rest env
private theorem wpOps_pure_eq {A : V4Arch X86.SepProp} (ctx : X86L1Ctx A) (ops : List Op)
    (hPure : opsAllNonDivPure ops = true) (env : List Val) (k : List Val → X86.SepProp) :
    wpOps A ctx.lm ctx.envCtx ctx.v4Cfg ctx.ab ctx.onExit ops env k = k (evalPureOps ctx ops env) := by
  induction ops generalizing env with
  | nil => rfl
  | cons op rest ih => cases op with
    | pure pop args =>
        simp only [opsAllNonDivPure, Bool.and_eq_true, Bool.not_eq_true'] at hPure
        simp only [wpOps, wpOp_pure_nonDiv_eq A ctx.lm ctx.envCtx ctx.v4Cfg ctx.ab ctx.onExit pop args env _ hPure.1, evalPureOps]
        exact ih hPure.2 _
    | _ => simp [opsAllNonDivPure] at hPure
private theorem evalPureOps_append {A : V4Arch X86.SepProp} (ctx : X86L1Ctx A) (ops : List Op)
    (hPure : opsAllNonDivPure ops = true) (env : List Val) :
    ∃ xs : List Val, xs.length = ops.length ∧ evalPureOps ctx ops env = xs ++ env := by
  induction ops generalizing env with
  | nil => exact ⟨[], rfl, rfl⟩
  | cons op rest ih => cases op with
    | pure pop args =>
        simp only [opsAllNonDivPure, Bool.and_eq_true] at hPure
        let v := evalCorePureOp (A.symAddr ctx.envCtx) ctx.ab (A.tlsBase ctx.v4Cfg) pop (envGetList env args)
        rcases ih hPure.2 (v :: env) with ⟨xs, hlen, heq⟩
        exact ⟨xs ++ [v], by simp [hlen], by simpa [evalPureOps, v, List.append_assoc] using heq⟩
    | _ => simp [opsAllNonDivPure] at hPure
private theorem envGet_0 (a : Val) (xs : List Val) : envGet (a :: xs) 0 = a := rfl
private theorem envGet_1 (a b : Val) (xs : List Val) : envGet (a :: b :: xs) 1 = b := rfl
private theorem envGet_2 (a b c : Val) (xs : List Val) : envGet (a :: b :: c :: xs) 2 = c := rfl
private theorem envGet_3 (a b c d : Val) (xs : List Val) : envGet (a :: b :: c :: d :: xs) 3 = d := rfl
private theorem envGet_4 (a b c d e : Val) (xs : List Val) : envGet (a :: b :: c :: d :: e :: xs) 4 = e := rfl
private theorem envGet_5 (a b c d e f : Val) (xs : List Val) : envGet (a :: b :: c :: d :: e :: f :: xs) 5 = f := rfl
private theorem envGet_6 (a b c d e f g : Val) (xs : List Val) : envGet (a :: b :: c :: d :: e :: f :: g :: xs) 6 = g := rfl
private theorem envGet_7 (a b c d e f g h : Val) (xs : List Val) : envGet (a :: b :: c :: d :: e :: f :: g :: h :: xs) 7 = h := rfl
private theorem envGet_8 (a b c d e f g h i : Val) (xs : List Val) : envGet (a :: b :: c :: d :: e :: f :: g :: h :: i :: xs) 8 = i := rfl
private theorem envGet_9 (a b c d e f g h i j : Val) (xs : List Val) : envGet (a :: b :: c :: d :: e :: f :: g :: h :: i :: j :: xs) 9 = j := rfl
private theorem x86LocEnv_writeReg64_eq (rb : X86Regs) (dst : Reg64) (v : BitVec 64) :
    x86LocEnv (rb.writeReg64 dst v) (.gpr dst) = .int .w64 v := by simp only [x86LocEnv, X86Regs.readReg64, X86Regs.writeReg64]; cases dst <;> rfl
private theorem x86LocEnv_writeReg64_ne (rb : X86Regs) (dst : Reg64) (v : BitVec 64) (l : X86Loc) (hne : l ≠ .gpr dst) :
    x86LocEnv (rb.writeReg64 dst v) l = x86LocEnv rb l := by
  cases l with
  | gpr r => have hr : r ≠ dst := fun h => hne (by subst h; rfl)
             simp only [x86LocEnv, X86Regs.readReg64, X86Regs.writeReg64]; cases r <;> cases dst <;> first | exact absurd rfl hr | rfl
  | xmm _ | ymmHi _ => rfl | flag f => cases f <;> rfl
private theorem x86LocEnv_setRFlags_preserves_nonArith (rb : X86Regs) (rf : RFlags) (hdf : rf.df = rb.rflags.df)
    (l : X86Loc) (h : l ≠ .flag .cf ∧ l ≠ .flag .pf ∧ l ≠ .flag .af ∧ l ≠ .flag .zf ∧ l ≠ .flag .sf ∧ l ≠ .flag .of) :
    x86LocEnv (rb.setRFlags rf) l = x86LocEnv rb l := by
  cases l with | gpr _ | xmm _ | ymmHi _ => rfl | flag f => cases f <;> simp_all [x86LocEnv, X86Regs.setRFlags]
private theorem x86EnvAgrees_agreeExcept_af {locMap : X86LocMap} {env : List Val} {rb' rbF : X86Regs}
    (hag : x86EnvAgrees (killLocMap locMap (.flag .af)) env rb') (hAgr : X86Regs.agreeExcept 0#16 { af := true } rb' rbF) :
    x86EnvAgrees (killLocMap locMap (.flag .af)) env rbF := by
  apply x86EnvAgrees_of_eq_on hag; intro l hSome; apply x86LocEnv_eq_of_agreeExcept hAgr
  cases l with | gpr _ => simp [agreeExceptPreservesLoc] | xmm _ | ymmHi _ => rfl | flag f => cases f with | af => simp [killLocMap] at hSome | _ => rfl

local macro "simp_pure" "[" ls:Lean.Parser.Tactic.simpLemma,* "]" : tactic =>
  `(tactic| simp only [evalPureOps, evalCorePureOp, evalBinOp, evalUnOp, evalCmpPred, envGetList,
    envGet_0, envGet_1, envGet_2, envGet_3, envGet_4, envGet_5, envGet_6, envGet_7, envGet_8, envGet_9,
    envGet_cons_succ, Val.asInt, Val.asBool, argAt, List.getD, List.map, List.getElem?_cons_zero,
    List.getElem?_cons_succ, List.getElem?_nil, Option.getD_some, Option.getD_none, W.bits, ↓reduceDIte, and_self, $ls,*])
local macro "simp_x86" "[" ls:Lean.Parser.Tactic.simpLemma,* "]" : tactic =>
  `(tactic| (dsimp only [X86.execInstPure, X86.execInstWithSvc]; simp [evalAlu, evalUnary, evalEffectiveOffset,
    readRmOperand, readOperand, writeRmOperand, CpuState.readRegSize, CpuState.writeRegSize,
    CpuState.readReg64, CpuState.writeReg64, CpuState.readReg32, CpuState.writeReg32,
    CpuState.readReg16, CpuState.writeReg16, CpuState.setRFlags, CpuState.setRip,
    X86Regs.ofState, X86Regs.readReg64, X86Regs.writeReg64, X86Regs.readReg32, X86Regs.setRFlags,
    EvalResult.pure, opSizeMask, bv64_and_allOnes, $ls,*]))

public section
/-! ## 1. Shared Op-List & Location-Map Builders -/

/-- Update `dst` and exploded flags (`cf, pf, zf, sf, of`) after pushing `n` values, killing `af`. -/
@[expose] def aluFlagsLocMap (locMap : X86LocMap) (dst : Reg64) (n : Nat) (vRes vCf vPf vZf vSf vOf : VarId) : X86LocMap :=
  killLocMap (setLocsMap (shiftLocMap n locMap)
    [(.gpr dst, vRes), (.flag .cf, vCf), (.flag .pf, vPf), (.flag .zf, vZf), (.flag .sf, vSf), (.flag .of, vOf)]) (.flag .af)
/-- L1 ops for 64-bit reg-reg arithmetic (`add` / `sub`). -/
@[expose] def alu64ArithOps (bop : BinOp) (uOvf sOvf : OvfPred) (vDst vSrc : VarId) : List Op :=
  [.pure (.bin bop .w64) [vDst, vSrc], .pure (.const .w64 0#64) [], .pure (.cmp .eq .w64) [1, 0], .pure (.cmp .slt .w64) [2, 1],
   .pure (.trunc .w64 .w8) [3], .pure .parity8 [0], .pure (.ovf uOvf .w64) [vDst + 6, vSrc + 6], .pure (.ovf sOvf .w64) [vDst + 7, vSrc + 7]]
/-- L1 ops for 64-bit reg-imm arithmetic (`add` / `sub`). -/
@[expose] def alu64ImmArithOps (bop : BinOp) (uOvf sOvf : OvfPred) (vDst : VarId) (imm : BitVec 64) : List Op :=
  [.pure (.const .w64 imm) [], .pure (.bin bop .w64) [vDst + 1, 0], .pure (.const .w64 0#64) [], .pure (.cmp .eq .w64) [1, 0],
   .pure (.cmp .slt .w64) [2, 1], .pure (.trunc .w64 .w8) [3], .pure .parity8 [0], .pure (.ovf uOvf .w64) [vDst + 7, 6], .pure (.ovf sOvf .w64) [vDst + 8, 7]]
/-- L1 ops for 64-bit reg-reg bitwise logic (`and` / `or` / `xor`). -/
@[expose] def alu64LogicOps (bop : BinOp) (vDst vSrc : VarId) : List Op :=
  [.pure (.bin bop .w64) [vDst, vSrc], .pure (.const .w64 0#64) [], .pure (.cmp .eq .w64) [1, 0], .pure (.cmp .slt .w64) [2, 1],
   .pure (.trunc .w64 .w8) [3], .pure .parity8 [0], .pure (.constBool false) []]
/-- L1 ops for the 32-bit zeroing idiom `xor r32, r32`. -/
@[expose] def xor32SelfOps : List Op := [.pure (.const .w64 0#64) [], .pure (.constBool false) [], .pure (.constBool true) []]
/-- L1 ops for 32-bit reg-reg arithmetic (`add` / `sub`), zero-extending to 64b. -/
@[expose] def alu32ArithOps (bop : BinOp) (uOvf sOvf : OvfPred) (vDst vSrc : VarId) : List Op :=
  [.pure (.trunc .w64 .w32) [vDst], .pure (.trunc .w64 .w32) [vSrc + 1], .pure (.bin bop .w32) [1, 0], .pure (.zext .w32 .w64) [0],
   .pure (.const .w32 0#32) [], .pure (.cmp .eq .w32) [2, 0], .pure (.cmp .slt .w32) [3, 1], .pure (.trunc .w32 .w8) [4],
   .pure .parity8 [0], .pure (.ovf uOvf .w32) [8, 7], .pure (.ovf sOvf .w32) [9, 8]]
/-- L1 ops for 32-bit reg-imm arithmetic (`add` / `sub`), zero-extending to 64b. -/
@[expose] def alu32ImmArithOps (bop : BinOp) (uOvf sOvf : OvfPred) (vDst : VarId) (imm : BitVec 32) : List Op :=
  [.pure (.trunc .w64 .w32) [vDst], .pure (.const .w32 imm) [], .pure (.bin bop .w32) [1, 0], .pure (.zext .w32 .w64) [0],
   .pure (.const .w32 0#32) [], .pure (.cmp .eq .w32) [2, 0], .pure (.cmp .slt .w32) [3, 1], .pure (.trunc .w32 .w8) [4],
   .pure .parity8 [0], .pure (.ovf uOvf .w32) [8, 7], .pure (.ovf sOvf .w32) [9, 8]]
/-- L1 ops for 64-bit `adc dst, src` (fixed-polarity `Bool` carry-in). -/
@[expose] def adc64Ops (vDst vSrc vCf : VarId) : List Op :=
  [.pure (.adc .w64) [vDst, vSrc, vCf], .pure (.adcCarry .w64) [vDst + 1, vSrc + 1, vCf + 1], .pure (.adcOvf .w64) [vDst + 2, vSrc + 2, vCf + 2],
   .pure (.const .w64 0#64) [], .pure (.cmp .eq .w64) [3, 0], .pure (.cmp .slt .w64) [4, 1], .pure (.trunc .w64 .w8) [5], .pure .parity8 [0]]
/-- L1 ops for 64-bit `sbb dst, src` (fixed-polarity `Bool` borrow-in). -/
@[expose] def sbb64Ops (vDst vSrc vCf : VarId) : List Op :=
  [.pure (.sbb .w64) [vDst, vSrc, vCf], .pure (.sbbBorrow .w64) [vDst + 1, vSrc + 1, vCf + 1], .pure (.sbbOvf .w64) [vDst + 2, vSrc + 2, vCf + 2],
   .pure (.const .w64 0#64) [], .pure (.cmp .eq .w64) [3, 0], .pure (.cmp .slt .w64) [4, 1], .pure (.trunc .w64 .w8) [5], .pure .parity8 [0]]
/-- L1 ops for 64-bit `neg dst`. -/
@[expose] def neg64Ops (vDst : VarId) : List Op :=
  [.pure (.un .neg .w64) [vDst], .pure (.const .w64 0#64) [], .pure (.cmp .eq .w64) [1, 0], .pure (.cmp .slt .w64) [2, 1],
   .pure (.trunc .w64 .w8) [3], .pure .parity8 [0], .pure (.cmp .ne .w64) [vDst + 6, 4], .pure (.ovf .negS .w64) [vDst + 7]]
/-- L1 ops for 16-bit partial-register `mov dst16, src16` via `insertBits .w64 0 16`. -/
@[expose] def mov16Ops (vDst vSrc : VarId) : List Op :=
  [.pure (.trunc .w64 .w16) [vSrc], .pure (.zext .w16 .w64) [0], .pure (.insertBits .w64 0 16) [vDst + 2, 0]]
end

private theorem x86EnvAgrees_aluFlags_pure {A : V4Arch X86.SepProp} (ctx : X86L1Ctx A)
    {locMap : X86LocMap} {env : List Val} {rb : X86Regs} (ops : List Op) (hPure : opsAllNonDivPure ops = true)
    (hag : x86EnvAgrees locMap env rb) (dst : Reg64) (res : BitVec 64) (rf : RFlags) (hdf : rf.df = rb.rflags.df)
    (vRes vCf vPf vZf vSf vOf : VarId)
    (hRes : envGet (evalPureOps ctx ops env) vRes = .int .w64 res) (hCf : envGet (evalPureOps ctx ops env) vCf = .bool rf.cf)
    (hPf : envGet (evalPureOps ctx ops env) vPf = .bool rf.pf) (hZf : envGet (evalPureOps ctx ops env) vZf = .bool rf.zf)
    (hSf : envGet (evalPureOps ctx ops env) vSf = .bool rf.sf) (hOf : envGet (evalPureOps ctx ops env) vOf = .bool rf.of) :
    x86EnvAgrees (aluFlagsLocMap locMap dst ops.length vRes vCf vPf vZf vSf vOf) (evalPureOps ctx ops env) ((rb.writeReg64 dst res).setRFlags rf) := by
  rcases evalPureOps_append ctx ops hPure env with ⟨xs, hlen, heq⟩; rw [heq] at hRes hCf hPf hZf hSf hOf ⊢; rw [← hlen]
  have hKill := x86EnvAgrees_kill hag (.flag .af)
  have hEq : aluFlagsLocMap locMap dst xs.length vRes vCf vPf vZf vSf vOf = setLocsMap (shiftLocMap xs.length (killLocMap locMap (.flag .af)))
      [(.gpr dst, vRes), (.flag .cf, vCf), (.flag .pf, vPf), (.flag .zf, vZf), (.flag .sf, vSf), (.flag .of, vOf)] := by
    funext l; cases l with
    | gpr _ | xmm _ | ymmHi _ => simp [aluFlagsLocMap, killLocMap, setLocsMap, setLocMap, shiftLocMap]
    | flag f => cases f <;> simp [aluFlagsLocMap, killLocMap, setLocsMap, setLocMap, shiftLocMap]
  rw [hEq]; apply x86EnvAgrees_update hKill
  · intro l v hmem; simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at hmem
    rcases hmem with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;>
      first | (rw [hRes]; exact (x86LocEnv_writeReg64_eq rb dst res).symm) | assumption
  · intro l hnotin hSome
    rw [x86LocEnv_setRFlags_preserves_nonArith (rb.writeReg64 dst res) rf hdf l
      ⟨fun h => hnotin vCf (by simp [h]), fun h => hnotin vPf (by simp [h]), fun h => by subst h; simp [killLocMap] at hSome,
       fun h => hnotin vZf (by simp [h]), fun h => hnotin vSf (by simp [h]), fun h => hnotin vOf (by simp [h])⟩]
    exact x86LocEnv_writeReg64_ne rb dst res l (fun h => hnotin vRes (by simp [h]))

private theorem l1_rule_alu {A : V4Arch X86.SepProp} (ctx : X86L1Ctx A) {pc : BitVec 64} {bs : List (BitVec 8)}
    {inst : Instr} {dst : Reg64} {locMap : X86LocMap} {ops : List Op} {n : Nat} {vRes vCf vPf vZf vSf vOf : VarId}
    (uf : RFlagsMask) (hUf : uf = RFlagsMask.none ∨ uf = { af := true })
    (hext : ctx.runCfg.prog.externAt? pc = none) (hpos : 1 ≤ bs.length) (hle15 : bs.length ≤ 15)
    (hdec : X86.decode bs = some (inst, bs.length)) (hPure : opsAllNonDivPure ops = true) (hn : ops.length = n) (f : X86Regs → BitVec 64 × RFlags)
    (heval : ∀ (rb : X86Regs) (s : X86.State), s.status = .Running → s.rip = pc → X86Regs.ofState s = rb →
      let res := X86.execInstPure inst bs.length s; res.state.status = .Running ∧ res.state.rip = pc + BitVec.ofNat 64 bs.length ∧
      X86Regs.ofState res.state = (rb.writeReg64 dst (f rb).1).setRFlags (f rb).2 ∧ res.state.mem = s.mem ∧
      res.state.fsBase = s.fsBase ∧ res.state.gsBase = s.gsBase ∧ res.state.os = s.os ∧ res.undefGpr = 0#16 ∧ res.undefFlags = uf)
    (hFlags : ∀ (rb : X86Regs) (env : List Val), x86EnvAgrees locMap env rb → let e := evalPureOps ctx ops env
      (f rb).2.df = rb.rflags.df ∧ envGet e vRes = .int .w64 (f rb).1 ∧ envGet e vCf = .bool (f rb).2.cf ∧
      envGet e vPf = .bool (f rb).2.pf ∧ envGet e vZf = .bool (f rb).2.zf ∧ envGet e vSf = .bool (f rb).2.sf ∧ envGet e vOf = .bool (f rb).2.of)
    (hdet : inst.isNondetHw = false := by rfl)
    (hnoHi32 : inst.mayUndefGprHi32 = false := by rfl) :
    X86L1StepSim ctx (X86.codeAt pc bs) pc (fun pc' _ _ => pc' = pc + BitVec.ofNat 64 bs.length)
      locMap (aluFlagsLocMap locMap dst n vRes vCf vPf vZf vSf vOf) ops := by
  subst hn; intro rb env k _; apply l1_start; intro hag; rcases hFlags rb env hag with ⟨hdf, hR, hC, hP, hZ, hS, hO⟩
  have hAg := x86EnvAgrees_aluFlags_pure ctx ops hPure hag dst (f rb).1 (f rb).2 hdf vRes vCf vPf vZf vSf vOf hR hC hP hZ hS hO
  rw [wpOps_pure_eq ctx ops hPure env k]; rcases hUf with rfl | rfl
  · exact reaches_lift_det (reaches_step_pure_det hext hpos hle15 hdec (heval rb) hdet hnoHi32) hAg rfl
  · exact reaches_lift_undef (reaches_step_pure hext hpos hle15 hdec (heval rb) hdet hnoHi32) fun _ h => ⟨_, X86.Entails.rfl, x86EnvAgrees_agreeExcept_af hAg h, rfl⟩

private theorem l1_rule_gpr_det {A : V4Arch X86.SepProp} (ctx : X86L1Ctx A) {pc : BitVec 64} {bs : List (BitVec 8)}
    {inst : Instr} {dst : Reg64} {locMap : X86LocMap} {ops : List Op} {n : Nat} {vRes : VarId}
    (hext : ctx.runCfg.prog.externAt? pc = none) (hpos : 1 ≤ bs.length) (hle15 : bs.length ≤ 15)
    (hdec : X86.decode bs = some (inst, bs.length)) (hPure : opsAllNonDivPure ops = true) (hn : ops.length = n) (f : X86Regs → BitVec 64)
    (heval : ∀ (rb : X86Regs) (s : X86.State), s.status = .Running → s.rip = pc → X86Regs.ofState s = rb →
      let res := X86.execInstPure inst bs.length s; res.state.status = .Running ∧ res.state.rip = pc + BitVec.ofNat 64 bs.length ∧
      X86Regs.ofState res.state = rb.writeReg64 dst (f rb) ∧ res.state.mem = s.mem ∧ res.state.fsBase = s.fsBase ∧
      res.state.gsBase = s.gsBase ∧ res.state.os = s.os ∧ res.undefGpr = 0#16 ∧ res.undefFlags = RFlagsMask.none)
    (hRes : ∀ (rb : X86Regs) (env : List Val), x86EnvAgrees locMap env rb → envGet (evalPureOps ctx ops env) vRes = .int .w64 (f rb))
    (hdet : inst.isNondetHw = false := by rfl)
    (hnoHi32 : inst.mayUndefGprHi32 = false := by rfl) :
    X86L1StepSim ctx (X86.codeAt pc bs) pc (fun pc' _ _ => pc' = pc + BitVec.ofNat 64 bs.length)
      locMap (setLocMap (shiftLocMap n locMap) (.gpr dst) vRes) ops := by
  subst hn; intro rb env k _; apply l1_start; intro hag; rw [wpOps_pure_eq ctx ops hPure env k]
  refine reaches_lift_det (reaches_step_pure_det hext hpos hle15 hdec (heval rb) hdet hnoHi32) ?_ rfl
  rcases evalPureOps_append ctx ops hPure env with ⟨xs, hlen, heq⟩
  have hr := hRes rb env hag; rw [heq] at hr ⊢; rw [← hlen]; have h1 := x86EnvAgrees_push_list hag xs; intro l id hl
  by_cases hEq : l = .gpr dst
  · subst hEq; simp only [setLocMap, ↓reduceIte, Option.some.injEq] at hl; subst hl; rw [hr, x86LocEnv_writeReg64_eq]
  · simp only [setLocMap, hEq, ↓reduceIte] at hl; rw [h1 l id hl, x86LocEnv_writeReg64_ne rb dst (f rb) l hEq]

private theorem l1_rule_logic64_gen {A : V4Arch X86.SepProp} (ctx : X86L1Ctx A)
    {pc : BitVec 64} {bs : List (BitVec 8)} {dst src : Reg64} {locMap : X86LocMap} {vDst vSrc : VarId} (aluOp : AluOp) (bop : BinOp)
    (hM : (aluOp = .and ∧ bop = .and) ∨ (aluOp = .or ∧ bop = .or) ∨ (aluOp = .xor ∧ bop = .xor))
    (hext : ctx.runCfg.prog.externAt? pc = none) (hpos : 1 ≤ bs.length) (hle15 : bs.length ≤ 15)
    (hdec : X86.decode bs = some (.alu aluOp .Q64 (.reg dst) (.reg src), bs.length))
    (hDst : locMap (.gpr dst) = some vDst) (hSrc : locMap (.gpr src) = some vSrc) :
    X86L1StepSim ctx (X86.codeAt pc bs) pc (fun pc' _ _ => pc' = pc + BitVec.ofNat 64 bs.length)
      locMap (aluFlagsLocMap locMap dst 7 6 0 1 4 3 0) (alu64LogicOps bop vDst vSrc) := by
  refine l1_rule_alu ctx { af := true } (Or.inr rfl) hext hpos hle15 hdec (by rcases hM with ⟨_, rfl⟩ | ⟨_, rfl⟩ | ⟨_, rfl⟩ <;> rfl) rfl
    (fun rb => let r := evalBinOp bop .w64 (rb.readReg64 dst) (rb.readReg64 src); (r, (X86.computeLogicFlags .Q64 r rb.rflags.df).1))
    (fun rb s hrun hrip hrb => by subst hrb; rcases hM with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> simp_x86 [evalBinOp, computeLogicFlags, hrun, hrip])
    fun rb env hag => ?_
  have ha := x86EnvAgrees_lookup_gpr hag hDst; have hb := x86EnvAgrees_lookup_gpr hag hSrc
  rcases computeLogic64_spec (evalBinOp bop .w64 (rb.readReg64 dst) (rb.readReg64 src)) rb.rflags.df with ⟨hcf, hpf, hzf, hsf, hof, hdf, _⟩
  simp only [hcf, hpf, hzf, hsf, hof, hdf]; simp_pure [alu64LogicOps, ha, hb]

public section
variable {A : V4Arch X86.SepProp} (ctx : X86L1Ctx A) {pc : BitVec 64} {bs : List (BitVec 8)}
  {locMap : X86LocMap} (hext : ctx.runCfg.prog.externAt? pc = none) (hpos : 1 ≤ bs.length) (hle15 : bs.length ≤ 15)
include hext hpos hle15

/-! ## 2. 64-bit & 32-bit Register-Register & Register-Immediate ALU Rules -/

/-- L0 → L1 rule for 64-bit `add dst, src`. -/
theorem l1_rule_add_reg64_reg64 {dst src : Reg64} {vDst vSrc : VarId}
    (hdec : X86.decode bs = some (.alu .add .Q64 (.reg dst) (.reg src), bs.length)) (hDst : locMap (.gpr dst) = some vDst) (hSrc : locMap (.gpr src) = some vSrc) :
    X86L1StepSim ctx (X86.codeAt pc bs) pc (fun pc' _ _ => pc' = pc + BitVec.ofNat 64 bs.length) locMap (aluFlagsLocMap locMap dst 8 7 1 2 5 4 0) (alu64ArithOps .add .addU .addS vDst vSrc) :=
  l1_rule_alu ctx RFlagsMask.none (Or.inl rfl) hext hpos hle15 hdec rfl rfl
    (fun rb => X86.computeAdd .Q64 (rb.readReg64 dst) (rb.readReg64 src) false rb.rflags.df) (fun _ _ hrun hrip hrb => by subst hrb; simp_x86 [hrun, hrip]) fun rb _ hag => by
      have ha := x86EnvAgrees_lookup_gpr hag hDst; have hb := x86EnvAgrees_lookup_gpr hag hSrc
      rcases computeAdd64_spec (rb.readReg64 dst) (rb.readReg64 src) false rb.rflags.df with ⟨h1, h2, h3, h4, h5, h6, h7⟩
      simp_pure [alu64ArithOps, ha, hb, h1, h2, h3, h4, h5, h6, h7, evalAdc, evalAdcCarry, evalAdcOvf, evalOvfPred, BitVec.add_zero, Nat.add_zero, Int.add_zero, Bool.false_eq_true, ↓reduceIte]
/-- L0 → L1 rule for 64-bit `sub dst, src`. -/
theorem l1_rule_sub_reg64_reg64 {dst src : Reg64} {vDst vSrc : VarId}
    (hdec : X86.decode bs = some (.alu .sub .Q64 (.reg dst) (.reg src), bs.length)) (hDst : locMap (.gpr dst) = some vDst) (hSrc : locMap (.gpr src) = some vSrc) :
    X86L1StepSim ctx (X86.codeAt pc bs) pc (fun pc' _ _ => pc' = pc + BitVec.ofNat 64 bs.length) locMap (aluFlagsLocMap locMap dst 8 7 1 2 5 4 0) (alu64ArithOps .sub .subU .subS vDst vSrc) :=
  l1_rule_alu ctx RFlagsMask.none (Or.inl rfl) hext hpos hle15 hdec rfl rfl
    (fun rb => X86.computeSub .Q64 (rb.readReg64 dst) (rb.readReg64 src) false rb.rflags.df) (fun _ _ hrun hrip hrb => by subst hrb; simp_x86 [hrun, hrip]) fun rb _ hag => by
      have ha := x86EnvAgrees_lookup_gpr hag hDst; have hb := x86EnvAgrees_lookup_gpr hag hSrc
      rcases computeSub64_spec (rb.readReg64 dst) (rb.readReg64 src) false rb.rflags.df with ⟨h1, h2, h3, h4, h5, h6, h7⟩
      simp_pure [alu64ArithOps, ha, hb, h1, h2, h3, h4, h5, h6, h7, evalSbb, evalSbbBorrow, evalSbbOvf, evalOvfPred, BitVec.sub_zero, Nat.add_zero, Int.sub_zero, Bool.false_eq_true, ↓reduceIte]
/-- L0 → L1 rule for 64-bit `and dst, src` (clears `cf`, `of`; kills `af`). -/
theorem l1_rule_and_reg64_reg64 {dst src : Reg64} {vDst vSrc : VarId}
    (hdec : X86.decode bs = some (.alu .and .Q64 (.reg dst) (.reg src), bs.length)) (hDst : locMap (.gpr dst) = some vDst) (hSrc : locMap (.gpr src) = some vSrc) :
    X86L1StepSim ctx (X86.codeAt pc bs) pc (fun pc' _ _ => pc' = pc + BitVec.ofNat 64 bs.length) locMap (aluFlagsLocMap locMap dst 7 6 0 1 4 3 0) (alu64LogicOps .and vDst vSrc) :=
  l1_rule_logic64_gen ctx .and .and (Or.inl ⟨rfl, rfl⟩) hext hpos hle15 hdec hDst hSrc
/-- L0 → L1 rule for 64-bit `or dst, src` (clears `cf`, `of`; kills `af`). -/
theorem l1_rule_or_reg64_reg64 {dst src : Reg64} {vDst vSrc : VarId}
    (hdec : X86.decode bs = some (.alu .or .Q64 (.reg dst) (.reg src), bs.length)) (hDst : locMap (.gpr dst) = some vDst) (hSrc : locMap (.gpr src) = some vSrc) :
    X86L1StepSim ctx (X86.codeAt pc bs) pc (fun pc' _ _ => pc' = pc + BitVec.ofNat 64 bs.length) locMap (aluFlagsLocMap locMap dst 7 6 0 1 4 3 0) (alu64LogicOps .or vDst vSrc) :=
  l1_rule_logic64_gen ctx .or .or (Or.inr (Or.inl ⟨rfl, rfl⟩)) hext hpos hle15 hdec hDst hSrc
/-- L0 → L1 rule for 64-bit `xor dst, src` (clears `cf`, `of`; kills `af`). -/
theorem l1_rule_xor_reg64_reg64 {dst src : Reg64} {vDst vSrc : VarId}
    (hdec : X86.decode bs = some (.alu .xor .Q64 (.reg dst) (.reg src), bs.length)) (hDst : locMap (.gpr dst) = some vDst) (hSrc : locMap (.gpr src) = some vSrc) :
    X86L1StepSim ctx (X86.codeAt pc bs) pc (fun pc' _ _ => pc' = pc + BitVec.ofNat 64 bs.length) locMap (aluFlagsLocMap locMap dst 7 6 0 1 4 3 0) (alu64LogicOps .xor vDst vSrc) :=
  l1_rule_logic64_gen ctx .xor .xor (Or.inr (Or.inr ⟨rfl, rfl⟩)) hext hpos hle15 hdec hDst hSrc
/-- L0 → L1 rule for `xor r32, r32` (zero-extends `0#64`, clears `cf, of, sf`, sets `zf, pf`, kills `af`). -/
theorem l1_rule_xor_reg32_self {dst : Reg64} (hdec : X86.decode bs = some (.alu .xor .D32 (.reg dst) (.reg dst), bs.length)) :
    X86L1StepSim ctx (X86.codeAt pc bs) pc (fun pc' _ _ => pc' = pc + BitVec.ofNat 64 bs.length) locMap (aluFlagsLocMap locMap dst 3 2 1 0 0 1 1) xor32SelfOps :=
  l1_rule_alu ctx { af := true } (Or.inr rfl) hext hpos hle15 hdec rfl rfl
    (fun rb => (0#64, ⟨false, true, false, true, false, false, rb.rflags.df⟩))
    (fun _ s hrun hrip hrb => by
      subst hrb; have hz : ((s.readRegSize .D32 dst ^^^ s.readRegSize .D32 dst) &&& opSizeMask .D32) = 0#64 := by simp
      simp_x86 [hz, computeLogicFlags, parity8, OpSize.bits, hrun, hrip]) (fun _ _ _ => ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩)
/-- L0 → L1 rule for 64-bit `add dst, imm`. -/
theorem l1_rule_add_reg64_imm {imm : BitVec 64} {dst : Reg64} {vDst : VarId}
    (hdec : X86.decode bs = some (.alu .add .Q64 (.reg dst) (.imm imm), bs.length)) (hDst : locMap (.gpr dst) = some vDst) :
    X86L1StepSim ctx (X86.codeAt pc bs) pc (fun pc' _ _ => pc' = pc + BitVec.ofNat 64 bs.length) locMap (aluFlagsLocMap locMap dst 9 7 1 2 5 4 0) (alu64ImmArithOps .add .addU .addS vDst imm) :=
  l1_rule_alu ctx RFlagsMask.none (Or.inl rfl) hext hpos hle15 hdec rfl rfl
    (fun rb => X86.computeAdd .Q64 (rb.readReg64 dst) imm false rb.rflags.df) (fun _ _ hrun hrip hrb => by subst hrb; simp_x86 [hrun, hrip]) fun rb _ hag => by
      have ha := x86EnvAgrees_lookup_gpr hag hDst; rcases computeAdd64_spec (rb.readReg64 dst) imm false rb.rflags.df with ⟨h1, h2, h3, h4, h5, h6, h7⟩
      simp_pure [alu64ImmArithOps, ha, h1, h2, h3, h4, h5, h6, h7, evalAdc, evalAdcCarry, evalAdcOvf, evalOvfPred, BitVec.add_zero, Nat.add_zero, Int.add_zero, Bool.false_eq_true, ↓reduceIte]
/-- L0 → L1 rule for 64-bit `sub dst, imm`. -/
theorem l1_rule_sub_reg64_imm {imm : BitVec 64} {dst : Reg64} {vDst : VarId}
    (hdec : X86.decode bs = some (.alu .sub .Q64 (.reg dst) (.imm imm), bs.length)) (hDst : locMap (.gpr dst) = some vDst) :
    X86L1StepSim ctx (X86.codeAt pc bs) pc (fun pc' _ _ => pc' = pc + BitVec.ofNat 64 bs.length) locMap (aluFlagsLocMap locMap dst 9 7 1 2 5 4 0) (alu64ImmArithOps .sub .subU .subS vDst imm) :=
  l1_rule_alu ctx RFlagsMask.none (Or.inl rfl) hext hpos hle15 hdec rfl rfl
    (fun rb => X86.computeSub .Q64 (rb.readReg64 dst) imm false rb.rflags.df) (fun _ _ hrun hrip hrb => by subst hrb; simp_x86 [hrun, hrip]) fun rb _ hag => by
      have ha := x86EnvAgrees_lookup_gpr hag hDst; rcases computeSub64_spec (rb.readReg64 dst) imm false rb.rflags.df with ⟨h1, h2, h3, h4, h5, h6, h7⟩
      simp_pure [alu64ImmArithOps, ha, h1, h2, h3, h4, h5, h6, h7, evalSbb, evalSbbBorrow, evalSbbOvf, evalOvfPred, BitVec.sub_zero, Nat.add_zero, Int.sub_zero, Bool.false_eq_true, ↓reduceIte]
/-- L0 → L1 rule for 32-bit `add dst32, src32` (zero-extending result to 64 bits). -/
theorem l1_rule_add_reg32_reg32 {dst src : Reg64} {vDst vSrc : VarId}
    (hdec : X86.decode bs = some (.alu .add .D32 (.reg dst) (.reg src), bs.length)) (hDst : locMap (.gpr dst) = some vDst) (hSrc : locMap (.gpr src) = some vSrc) :
    X86L1StepSim ctx (X86.codeAt pc bs) pc (fun pc' _ _ => pc' = pc + BitVec.ofNat 64 bs.length) locMap (aluFlagsLocMap locMap dst 11 7 1 2 5 4 0) (alu32ArithOps .add .addU .addS vDst vSrc) :=
  l1_rule_alu ctx RFlagsMask.none (Or.inl rfl) hext hpos hle15 hdec rfl rfl
    (fun rb => X86.computeAdd .D32 ((rb.readReg32 dst).zeroExtend 64) ((rb.readReg32 src).zeroExtend 64) false rb.rflags.df)
    (fun _ s hrun hrip hrb => by subst hrb; have hS1 := (computeAdd32_spec (s.readReg32 dst) (s.readReg32 src) s.rflags.df).1; simp only [CpuState.readReg32, BitVec.zeroExtend, BitVec.truncate] at hS1; simp_x86 [hrun, hrip, hS1, bv_setWidth_32_64])
    fun rb _ hag => by
      have ha := x86EnvAgrees_lookup_gpr hag hDst; have hb := x86EnvAgrees_lookup_gpr hag hSrc
      rcases computeAdd32_spec (rb.readReg32 dst) (rb.readReg32 src) rb.rflags.df with ⟨h1, h2, h3, h4, h5, h6, h7⟩
      simp only [h1, h2, h3, h4, h5, h6, h7]; simp_pure [alu32ArithOps, ha, hb, X86Regs.readReg32, X86Regs.readReg64]
/-- L0 → L1 rule for 32-bit `sub dst32, imm` (e.g. `sub edx, imm8`, zero-extending to 64b). -/
theorem l1_rule_sub_reg32_imm {imm : BitVec 64} {dst : Reg64} {vDst : VarId}
    (hdec : X86.decode bs = some (.alu .sub .D32 (.reg dst) (.imm imm), bs.length)) (hDst : locMap (.gpr dst) = some vDst) :
    X86L1StepSim ctx (X86.codeAt pc bs) pc (fun pc' _ _ => pc' = pc + BitVec.ofNat 64 bs.length) locMap (aluFlagsLocMap locMap dst 11 7 1 2 5 4 0) (alu32ImmArithOps .sub .subU .subS vDst (imm.truncate 32)) :=
  l1_rule_alu ctx RFlagsMask.none (Or.inl rfl) hext hpos hle15 hdec rfl rfl
    (fun rb => X86.computeSub .D32 ((rb.readReg32 dst).zeroExtend 64) ((imm.truncate 32).zeroExtend 64) false rb.rflags.df)
    (fun _ s hrun hrip hrb => by subst hrb; have hS1 := (computeSub32_spec (s.readReg32 dst) (imm.truncate 32) s.rflags.df).1; simp only [CpuState.readReg32, BitVec.zeroExtend, BitVec.truncate] at hS1; simp_x86 [bv64_and_mask32, hrun, hrip, hS1, bv_setWidth_32_64])
    fun rb _ hag => by
      have ha := x86EnvAgrees_lookup_gpr hag hDst; rcases computeSub32_spec (rb.readReg32 dst) (imm.truncate 32) rb.rflags.df with ⟨h1, h2, h3, h4, h5, h6, h7⟩
      simp only [h1, h2, h3, h4, h5, h6, h7]; simp_pure [alu32ImmArithOps, ha, X86Regs.readReg32, X86Regs.readReg64]

/-! ## 3. Fixed-Polarity Carry / Borrow (`adc`, `sbb`) -/

/-- L0 → L1 rule for 64-bit `adc dst, src` (`CorePureOp.{adc,adcCarry,adcOvf}`). -/
theorem l1_rule_adc_reg64_reg64 {dst src : Reg64} {vDst vSrc vCf : VarId}
    (hdec : X86.decode bs = some (.alu .adc .Q64 (.reg dst) (.reg src), bs.length)) (hDst : locMap (.gpr dst) = some vDst) (hSrc : locMap (.gpr src) = some vSrc) (hCf : locMap (.flag .cf) = some vCf) :
    X86L1StepSim ctx (X86.codeAt pc bs) pc (fun pc' _ _ => pc' = pc + BitVec.ofNat 64 bs.length) locMap (aluFlagsLocMap locMap dst 8 7 6 0 3 2 5) (adc64Ops vDst vSrc vCf) :=
  l1_rule_alu ctx RFlagsMask.none (Or.inl rfl) hext hpos hle15 hdec rfl rfl
    (fun rb => X86.computeAdd .Q64 (rb.readReg64 dst) (rb.readReg64 src) rb.rflags.cf rb.rflags.df) (fun _ _ hrun hrip hrb => by subst hrb; simp_x86 [hrun, hrip]) fun rb env hag => by
      have ha := x86EnvAgrees_lookup_gpr hag hDst; have hb := x86EnvAgrees_lookup_gpr hag hSrc; have hc : envGet env vCf = .bool rb.rflags.cf := x86EnvAgrees_lookup hag hCf
      rcases computeAdd64_spec (rb.readReg64 dst) (rb.readReg64 src) rb.rflags.cf rb.rflags.df with ⟨h1, h2, h3, h4, h5, h6, h7⟩
      simp_pure [adc64Ops, ha, hb, hc, h1, h2, h3, h4, h5, h6, h7]
/-- L0 → L1 rule for 64-bit `sbb dst, src` (`CorePureOp.{sbb,sbbBorrow,sbbOvf}`). -/
theorem l1_rule_sbb_reg64_reg64 {dst src : Reg64} {vDst vSrc vCf : VarId}
    (hdec : X86.decode bs = some (.alu .sbb .Q64 (.reg dst) (.reg src), bs.length)) (hDst : locMap (.gpr dst) = some vDst) (hSrc : locMap (.gpr src) = some vSrc) (hCf : locMap (.flag .cf) = some vCf) :
    X86L1StepSim ctx (X86.codeAt pc bs) pc (fun pc' _ _ => pc' = pc + BitVec.ofNat 64 bs.length) locMap (aluFlagsLocMap locMap dst 8 7 6 0 3 2 5) (sbb64Ops vDst vSrc vCf) :=
  l1_rule_alu ctx RFlagsMask.none (Or.inl rfl) hext hpos hle15 hdec rfl rfl
    (fun rb => X86.computeSub .Q64 (rb.readReg64 dst) (rb.readReg64 src) rb.rflags.cf rb.rflags.df) (fun _ _ hrun hrip hrb => by subst hrb; simp_x86 [hrun, hrip]) fun rb env hag => by
      have ha := x86EnvAgrees_lookup_gpr hag hDst; have hb := x86EnvAgrees_lookup_gpr hag hSrc; have hc : envGet env vCf = .bool rb.rflags.cf := x86EnvAgrees_lookup hag hCf
      rcases computeSub64_spec (rb.readReg64 dst) (rb.readReg64 src) rb.rflags.cf rb.rflags.df with ⟨h1, h2, h3, h4, h5, h6, h7⟩
      simp_pure [sbb64Ops, ha, hb, hc, h1, h2, h3, h4, h5, h6, h7]

/-! ## 4. Unary Operations (`not`, `neg`) -/

/-- L0 → L1 rule for 64-bit `not dst` (preserves all flags, lifts to `CorePureOp.un .not .w64`). -/
theorem l1_rule_not_reg64 {dst : Reg64} {vDst : VarId}
    (hdec : X86.decode bs = some (.unary .not .Q64 (.reg dst), bs.length)) (hDst : locMap (.gpr dst) = some vDst) :
    X86L1StepSim ctx (X86.codeAt pc bs) pc (fun pc' _ _ => pc' = pc + BitVec.ofNat 64 bs.length) locMap (setLocMap (shiftLocMap 1 locMap) (.gpr dst) 0) [.pure (.un .not .w64) [vDst]] :=
  l1_rule_gpr_det ctx hext hpos hle15 hdec rfl rfl (fun rb => ~~~rb.readReg64 dst)
    (fun _ _ hrun hrip hrb => by subst hrb; simp_x86 [hrun, hrip]) (fun _ _ hag => by have ha := x86EnvAgrees_lookup_gpr hag hDst; simp_pure [ha])
/-- L0 → L1 rule for 64-bit `neg dst` (lifts to `CorePureOp.un .neg .w64` + exploded flags). -/
theorem l1_rule_neg_reg64 {dst : Reg64} {vDst : VarId}
    (hdec : X86.decode bs = some (.unary .neg .Q64 (.reg dst), bs.length)) (hDst : locMap (.gpr dst) = some vDst) :
    X86L1StepSim ctx (X86.codeAt pc bs) pc (fun pc' _ _ => pc' = pc + BitVec.ofNat 64 bs.length) locMap (aluFlagsLocMap locMap dst 8 7 1 2 5 4 0) (neg64Ops vDst) :=
  l1_rule_alu ctx RFlagsMask.none (Or.inl rfl) hext hpos hle15 hdec rfl rfl
    (fun rb => X86.computeSub .Q64 0#64 (rb.readReg64 dst) false rb.rflags.df) (fun _ _ hrun hrip hrb => by subst hrb; simp_x86 [hrun, hrip]) fun rb _ hag => by
      let a := rb.readReg64 dst; have ha := x86EnvAgrees_lookup_gpr hag hDst
      rcases computeSub64_spec 0#64 a false rb.rflags.df with ⟨h1, h2, h3, h4, h5, h6, h7⟩
      have hRes : (X86.computeSub .Q64 0#64 a false rb.rflags.df).1 = -a := by simpa [evalSbb] using h1
      have hCf : (X86.computeSub .Q64 0#64 a false rb.rflags.df).2.cf = (a != 0#64) := by
        rw [h2]; simp only [evalSbbBorrow, BitVec.toNat_zero, Bool.false_eq_true, ↓reduceIte, Nat.add_zero]
        apply Bool.eq_iff_iff.mpr; simp only [decide_eq_true_eq, bne_iff_ne]
        exact ⟨fun h hz => by rw [hz] at h; simp at h, fun h => Nat.pos_of_ne_zero fun hz => h (BitVec.eq_of_toNat_eq hz)⟩
      have hOf : (X86.computeSub .Q64 0#64 a false rb.rflags.df).2.of = evalOvfPred .negS .w64 a 0#64 := by rw [h6]; exact neg64_of_eq a
      simp_pure [neg64Ops, ha, hRes, hCf, hOf, h3, h4, h5, h7, a]

/-! ## 5. Register Moves, Partial-16, Zero/Sign Extensions, & `LEA` -/

/-- L0 → L1 rule for 64-bit `mov dst, src` (zero L1 ops: pure SSA register renaming). -/
theorem l1_rule_mov_reg64_reg64 {dst src : Reg64} {vSrc : VarId}
    (hdec : X86.decode bs = some (.mov .Q64 (.reg dst) (.reg src), bs.length)) (hSrc : locMap (.gpr src) = some vSrc) :
    X86L1StepSim ctx (X86.codeAt pc bs) pc (fun pc' _ _ => pc' = pc + BitVec.ofNat 64 bs.length) locMap (setLocMap locMap (.gpr dst) vSrc) [] := by
  have hShift : shiftLocMap 0 locMap = locMap := by funext l; simp [shiftLocMap]
  have h := l1_rule_gpr_det ctx (dst := dst) (ops := []) (n := 0) (vRes := vSrc) hext hpos hle15 hdec rfl rfl
    (fun rb => rb.readReg64 src) (fun _ _ hrun hrip hrb => by subst hrb; simp_x86 [hrun, hrip]) (fun _ _ hag => x86EnvAgrees_lookup_gpr hag hSrc)
  rwa [hShift] at h
/-- L0 → L1 rule for 32-bit `mov dst32, src32` (zero-extends low 32 bits to 64 bits). -/
theorem l1_rule_mov_reg32_reg32 {dst src : Reg64} {vSrc : VarId}
    (hdec : X86.decode bs = some (.mov .D32 (.reg dst) (.reg src), bs.length)) (hSrc : locMap (.gpr src) = some vSrc) :
    X86L1StepSim ctx (X86.codeAt pc bs) pc (fun pc' _ _ => pc' = pc + BitVec.ofNat 64 bs.length) locMap (setLocMap (shiftLocMap 2 locMap) (.gpr dst) 0) [.pure (.trunc .w64 .w32) [vSrc], .pure (.zext .w32 .w64) [0]] :=
  l1_rule_gpr_det ctx hext hpos hle15 hdec rfl rfl (fun rb => ((rb.readReg64 src).truncate 32).zeroExtend 64)
    (fun _ _ hrun hrip hrb => by subst hrb; simp_x86 [bv_trunc_zext (by omega : 32 ≤ 64), hrun, hrip]) (fun _ _ hag => by have hs := x86EnvAgrees_lookup_gpr hag hSrc; simp_pure [hs])
/-- L0 → L1 rule for 64-bit `mov dst, imm`. -/
theorem l1_rule_mov_reg64_imm {imm : BitVec 64} {dst : Reg64} (hdec : X86.decode bs = some (.mov .Q64 (.reg dst) (.imm imm), bs.length)) :
    X86L1StepSim ctx (X86.codeAt pc bs) pc (fun pc' _ _ => pc' = pc + BitVec.ofNat 64 bs.length) locMap (setLocMap (shiftLocMap 1 locMap) (.gpr dst) 0) [.pure (.const .w64 imm) []] :=
  l1_rule_gpr_det ctx hext hpos hle15 hdec rfl rfl (fun _ => imm) (fun _ _ hrun hrip hrb => by subst hrb; simp_x86 [hrun, hrip]) (fun _ _ _ => rfl)
/-- L0 → L1 rule for 64-bit `movabs dst, imm64`. -/
theorem l1_rule_movabs_reg64_imm {imm : BitVec 64} {dst : Reg64} (hdec : X86.decode bs = some (.movabs dst imm, bs.length)) :
    X86L1StepSim ctx (X86.codeAt pc bs) pc (fun pc' _ _ => pc' = pc + BitVec.ofNat 64 bs.length) locMap (setLocMap (shiftLocMap 1 locMap) (.gpr dst) 0) [.pure (.const .w64 imm) []] :=
  l1_rule_gpr_det ctx hext hpos hle15 hdec rfl rfl (fun _ => imm) (fun _ _ hrun hrip hrb => by subst hrb; simp_x86 [hrun, hrip]) (fun _ _ _ => rfl)
/-- L0 → L1 rule for 16-bit partial-register `mov dst16, src16` via `insertBits .w64 0 16`. -/
theorem l1_rule_mov_reg16_reg16 {dst src : Reg64} {vDst vSrc : VarId}
    (hdec : X86.decode bs = some (.mov .W16 (.reg dst) (.reg src), bs.length)) (hDst : locMap (.gpr dst) = some vDst) (hSrc : locMap (.gpr src) = some vSrc) :
    X86L1StepSim ctx (X86.codeAt pc bs) pc (fun pc' _ _ => pc' = pc + BitVec.ofNat 64 bs.length) locMap (setLocMap (shiftLocMap 3 locMap) (.gpr dst) 0) (mov16Ops vDst vSrc) :=
  l1_rule_gpr_det ctx hext hpos hle15 hdec rfl rfl (fun rb => bvInsertBits 0 16 (rb.readReg64 dst) (((rb.readReg64 src).truncate 16).zeroExtend 64))
    (fun _ _ hrun hrip hrb => by subst hrb; simp_x86 [bv_trunc_zext (by omega : 16 ≤ 64), bvInsertBits_low16_eq, hrun, hrip])
    (fun _ _ hag => by have hd := x86EnvAgrees_lookup_gpr hag hDst; have hs := x86EnvAgrees_lookup_gpr hag hSrc; simp_pure [mov16Ops, hd, hs])
/-- L0 → L1 rule for `movzx r32, r8` (low-byte register source), zero-extending 8 → 64 bits. -/
theorem l1_rule_movzx_r32_r8 {dst : Reg64} {src : Reg8} {vSrc : VarId}
    (hLow : src.isHigh = false) (hdec : X86.decode bs = some (.movzx .D32 .B8 dst (.reg8 src), bs.length)) (hSrc : locMap (.gpr src.toReg64) = some vSrc) :
    X86L1StepSim ctx (X86.codeAt pc bs) pc (fun pc' _ _ => pc' = pc + BitVec.ofNat 64 bs.length) locMap (setLocMap (shiftLocMap 2 locMap) (.gpr dst) 0) [.pure (.trunc .w64 .w8) [vSrc], .pure (.zext .w8 .w64) [0]] := by
  have hExt8 : ∀ x : BitVec 64, x.extractLsb' 0 8 = x.truncate 8 := fun _ => BitVec.eq_of_getLsbD_eq fun i hi => by simp [BitVec.truncate, hi]
  have hZext : ∀ b : BitVec 8, ((b.zeroExtend 64).truncate 32).zeroExtend 64 = b.zeroExtend 64 := fun b =>
    BitVec.eq_of_getLsbD_eq fun i hi => by
      simp only [BitVec.zeroExtend, BitVec.truncate, BitVec.getLsbD_setWidth, hi, decide_true, Bool.true_and]
      by_cases h32 : i < 32
      · simp [h32]
      · simp [h32, BitVec.getLsbD_of_ge b i (by omega)]
  exact l1_rule_gpr_det ctx hext hpos hle15 hdec rfl rfl (fun rb => ((rb.readReg64 src.toReg64).truncate 8).zeroExtend 64)
    (fun _ _ hrun hrip hrb => by subst hrb; simp_x86 [CpuState.readReg8, hLow, hExt8, hZext, hrun, hrip]) (fun _ _ hag => by have hs := x86EnvAgrees_lookup_gpr hag hSrc; simp_pure [hs])
/-- L0 → L1 rule for `movsxd r64, r32` (sign-extending low 32 bits to 64 bits). -/
theorem l1_rule_movsxd_r64_r32 {dst src : Reg64} {vSrc : VarId}
    (hdec : X86.decode bs = some (.movsxd .Q64 dst (.reg src), bs.length)) (hSrc : locMap (.gpr src) = some vSrc) :
    X86L1StepSim ctx (X86.codeAt pc bs) pc (fun pc' _ _ => pc' = pc + BitVec.ofNat 64 bs.length) locMap (setLocMap (shiftLocMap 2 locMap) (.gpr dst) 0) [.pure (.trunc .w64 .w32) [vSrc], .pure (.sext .w32 .w64) [0]] :=
  l1_rule_gpr_det ctx hext hpos hle15 hdec rfl rfl (fun rb => ((rb.readReg64 src).truncate 32).signExtend 64)
    (fun _ _ hrun hrip hrb => by subst hrb; simp_x86 [sext64, show (OpSize.Q64 == OpSize.W16) = false by rfl, bv_trunc_zext (by omega : 32 ≤ 64), hrun, hrip])
    (fun _ _ hag => by have hs := x86EnvAgrees_lookup_gpr hag hSrc; simp_pure [hs])
/-- L0 → L1 rule for 64-bit `lea dst, [base + disp]` (zero memory access, preserves all flags). -/
theorem l1_rule_lea_base_disp {disp : BitVec 64} {dst base : Reg64} {vBase : VarId}
    (hdec : X86.decode bs = some (.lea .Q64 dst (baseDispAddr base disp), bs.length)) (hBase : locMap (.gpr base) = some vBase) :
    X86L1StepSim ctx (X86.codeAt pc bs) pc (fun pc' _ _ => pc' = pc + BitVec.ofNat 64 bs.length) locMap (setLocMap (shiftLocMap 2 locMap) (.gpr dst) 0) [.pure (.const .w64 disp) [], .pure (.bin .add .w64) [vBase + 1, 0]] :=
  l1_rule_gpr_det ctx hext hpos hle15 hdec rfl rfl (fun rb => rb.readReg64 base + disp)
    (fun _ _ hrun hrip hrb => by subst hrb; simp_x86 [baseDispAddr, hrun, hrip]) (fun _ _ hag => by have hb := x86EnvAgrees_lookup_gpr hag hBase; simp_pure [hb])
/-- L0 → L1 rule for 32-bit `lea dst32, [base + disp]` (zero-extends to 64b, preserves all flags). -/
theorem l1_rule_lea32_base_disp {disp : BitVec 64} {dst base : Reg64} {vBase : VarId}
    (hdec : X86.decode bs = some (.lea .D32 dst (baseDispAddr base disp), bs.length)) (hBase : locMap (.gpr base) = some vBase) :
    X86L1StepSim ctx (X86.codeAt pc bs) pc (fun pc' _ _ => pc' = pc + BitVec.ofNat 64 bs.length) locMap (setLocMap (shiftLocMap 4 locMap) (.gpr dst) 0)
      [.pure (.const .w64 disp) [], .pure (.bin .add .w64) [vBase + 1, 0], .pure (.trunc .w64 .w32) [0], .pure (.zext .w32 .w64) [0]] :=
  l1_rule_gpr_det ctx hext hpos hle15 hdec rfl rfl (fun rb => ((rb.readReg64 base + disp).truncate 32).zeroExtend 64)
    (fun _ _ hrun hrip hrb => by subst hrb; simp_x86 [baseDispAddr, hrun, hrip]) (fun _ _ hag => by have hb := x86EnvAgrees_lookup_gpr hag hBase; simp_pure [hb])

end

end ProofLib.X86.V4
